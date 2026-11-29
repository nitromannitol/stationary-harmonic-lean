#!/usr/bin/env bash
# Run every comparator pair under StationaryHarmonicAudit/. A missing pair, a missing tool or a
# failed check is fatal.
set -euo pipefail
repository_root=$(cd "$(dirname "$0")/.." && pwd)
cd "$repository_root"
case "${1:-}" in
  '') ;;
  --help) cat <<'USAGE'
Usage: scripts/run_comparators.sh

Runs leanprover/comparator on every pair StationaryHarmonicAudit/<Pair>/comparator.json, with the
Lean kernel and the external kernels NanoDa and (if given) con-ron. Linux only: the comparator
sandboxes every build and every kernel with landrun (Landlock).

Executables, by environment variable (defaults in parentheses):
  COMPARATOR_BIN          leanprover/comparator   ($HOME/tools/comparator/.lake/build/bin/comparator)
  COMPARATOR_LANDRUN      landrun                 ($HOME/tools/bin/landrun)
  COMPARATOR_LEAN4EXPORT  lean4export, built for this project's Lean version
                                                  ($HOME/tools/lean4export/.lake/build/bin/lean4export)
  COMPARATOR_NANODA       nanoda_bin              ($HOME/tools/bin/nanoda_bin)
  COMPARATOR_CONRON       con-ron                 (optional; not used if unset)

The script builds the library, deletes any compiled audit modules so that the comparator
compiles each challenge and solution itself, and writes logs to .lake/comparator-logs/.
USAGE
    exit 0 ;;
  *) echo "Unknown option: $1" >&2; exit 2 ;;
esac
for command_name in lake lean python3; do
  command -v "$command_name" >/dev/null || { echo "Missing command: $command_name" >&2; exit 1; }
done

: "${COMPARATOR_BIN:=$HOME/tools/comparator/.lake/build/bin/comparator}"
: "${COMPARATOR_LANDRUN:=$HOME/tools/bin/landrun}"
: "${COMPARATOR_LEAN4EXPORT:=$HOME/tools/lean4export/.lake/build/bin/lean4export}"
: "${COMPARATOR_NANODA:=$HOME/tools/bin/nanoda_bin}"
: "${COMPARATOR_CONRON:=}"
export COMPARATOR_LANDRUN COMPARATOR_LEAN4EXPORT COMPARATOR_NANODA
tools=("$COMPARATOR_BIN" "$COMPARATOR_LANDRUN" "$COMPARATOR_LEAN4EXPORT" "$COMPARATOR_NANODA")
[ -z "$COMPARATOR_CONRON" ] || tools+=("$COMPARATOR_CONRON")
for tool_path in "${tools[@]}"; do
  [ -x "$tool_path" ] || { echo "Missing executable: $tool_path" >&2; exit 1; }
done

log_dir="$repository_root/.lake/comparator-logs"
mkdir -p "$log_dir"
config_dir=$(mktemp -d "${TMPDIR:-/tmp}/stationary-harmonic-comparators.XXXXXXXX")
trap 'rm -rf "$config_dir"' EXIT

# A denied write alone is insufficient: also prove that the sandbox can execute.
probe_dir=$(mktemp -d "${TMPDIR:-/tmp}/stationary-harmonic-landrun.XXXXXXXX")
probe="$probe_dir/escape"
if ! "$COMPARATOR_LANDRUN" --best-effort --ro / --rw /dev -ldd -add-exec -- /bin/true; then
  rm -rf "$probe_dir"
  echo 'landrun could not execute the permitted sandbox probe' >&2
  exit 1
fi
"$COMPARATOR_LANDRUN" --best-effort --ro / --rw /dev -ldd -add-exec \
  -- /bin/sh -c 'printf escaped > "$1"' sh "$probe" || true
if [ -e "$probe" ]; then
  rm -rf "$probe_dir"
  echo 'landrun allowed an out-of-sandbox write' >&2
  exit 1
fi
rm -rf "$probe_dir"
echo 'landrun sandbox probe: execution allowed, out-of-sandbox write denied.'

# Validate every pair, and write protected copies of the configurations that fix the external
# kernels. The configurations in the repository are not changed.
python3 - "$repository_root" "$config_dir" "$COMPARATOR_NANODA" "$COMPARATOR_CONRON" <<'PY'
import json
import pathlib
import re
import sys

root, destination, nanoda, conron = sys.argv[1:]
root, destination = pathlib.Path(root), pathlib.Path(destination)
audit = root / 'StationaryHarmonicAudit'
required = {'Paper'}
paths = sorted(audit.rglob('comparator.json'))
missing = required - {p.parent.name for p in paths}
if missing:
    raise SystemExit('Missing required comparator pairs: ' + ', '.join(sorted(missing)))
allowed_keys = {'challenge_module', 'solution_module', 'theorem_names', 'permitted_axioms',
                'enable_nanoda'}
standard_axioms = {'propext', 'Classical.choice', 'Quot.sound'}
def unique_keys(items):
    result = {}
    for key, value in items:
        if key in result:
            raise ValueError('Duplicate configuration key: ' + key)
        result[key] = value
    return result
manifest = []
for index, path in enumerate(paths):
    pair = path.parent.name
    config = json.loads(path.read_text(), object_pairs_hook=unique_keys)
    if not isinstance(config, dict) or set(config) - allowed_keys:
        raise SystemExit(f'{path}: unsupported configuration fields')
    axioms = config.get('permitted_axioms')
    if not isinstance(axioms, list) or len(axioms) != 3 or set(axioms) != standard_axioms:
        raise SystemExit(f'{path}: permitted_axioms must be exactly the three standard axioms')
    names = config.get('theorem_names')
    if (not isinstance(names, list) or not names
            or any(not isinstance(n, str) or not n.startswith(f'StationaryHarmonicAudit.{pair}.')
                   for n in names)):
        raise SystemExit(f'{path}: theorem_names must be a nonempty list of names in '
                         f'StationaryHarmonicAudit.{pair}')
    for key, kind in [('challenge_module', 'Challenge'), ('solution_module', 'Solution')]:
        module = config.get(key)
        if module != f'StationaryHarmonicAudit.{pair}.{kind}':
            raise SystemExit(f'{path}: {key} must be StationaryHarmonicAudit.{pair}.{kind}')
        if not root.joinpath(*module.split('.')).with_suffix('.lean').is_file():
            raise SystemExit(f'{path}: missing {key} source')
    # The submitted configuration cannot choose the kernels: they are fixed here.
    config.pop('enable_nanoda', None)
    kernels = {'nanoda': [nanoda]}
    if conron:
        kernels['con-ron'] = [conron]
    config['external_kernels'] = kernels
    output = destination / f'{index:03d}.json'
    output.write_text(json.dumps(config, indent=2) + '\n')
    manifest.append(f'{pair}\t{path.relative_to(root)}\t{output}')
(destination / 'pairs.tsv').write_text('\n'.join(manifest) + '\n')
print(f'Validated {len(paths)} comparator pairs.')
PY

lake build 2>&1 | tee "$log_dir/library-build.log"
# The comparator compiles each challenge and then its solution itself, inside its sandbox; it
# must not find compiled audit modules from an earlier run.
rm -rf .lake/build/lib/lean/StationaryHarmonicAudit .lake/build/ir/StationaryHarmonicAudit
# Avoid inheriting an unrelated Lean search path; `lake env` supplies this project's.
unset LEAN_PATH

kernels='nanoda Lean'
[ -z "$COMPARATOR_CONRON" ] || kernels='nanoda con-ron Lean'
failed=0
checked=0
while IFS=$'\t' read -r pair source_config protected_config; do
  printf '\nChecking %s\n' "$source_config"
  log="$log_dir/$pair.log"
  if lake env "$COMPARATOR_BIN" "$protected_config" 2>&1 | tee "$log"; then
    result=0
  else
    result=1
  fi
  for kernel in $kernels; do
    if [ "$kernel" = Lean ]; then line='Lean default kernel accepts the solution'
    else line="$kernel kernel accepts the solution"; fi
    grep -Fxq "$line" "$log" || { printf '%s: no acceptance by %s\n' "$pair" "$kernel" >&2; result=1; }
  done
  if [ "$result" -eq 0 ] && grep -Fxq 'Your solution is okay!' "$log"; then
    printf '%s: OK (%s)\n' "$source_config" "$kernels"
  else
    printf '%s: FAILED\n' "$source_config" >&2
    failed=1
  fi
  checked=$((checked + 1))
done < "$config_dir/pairs.tsv"
[ "$checked" -ge 1 ] || { echo 'No comparator pair ran' >&2; exit 1; }
[ "$failed" -eq 0 ] || exit 1
printf '\nAll %s comparator pairs passed (kernels: %s). Logs: %s\n' "$checked" "$kernels" "$log_dir"
