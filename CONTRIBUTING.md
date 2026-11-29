# Contributing and building

This repository is the formalization of a finished paper, but issues and pull requests are welcome,
in particular reports of a statement that does not say what the paper says.

## Building

```bash
lake exe cache get   # the compiled Mathlib
lake build           # the library
```

The toolchain is pinned in `lean-toolchain` and managed by
[elan](https://github.com/leanprover/elan); Mathlib is pinned in `lake-manifest.json`. The library
must build with **no warnings**. The only files with a `sorry` are the comparator challenge
`StationaryHarmonicAudit/Paper/Challenge.lean`, with exactly one in each restated theorem.

`lake build StationaryHarmonic` builds the library alone, and `lake build StationaryHarmonicAudit`
builds the comparator files. Do not build the comparator files before running the comparator,
which compiles the challenge and the solution itself (`scripts/run_comparators.sh` deletes the
compiled audit modules first).

## The axiom audit

The statements of the paper and the steps of their proofs are listed in
[`CORRESPONDENCE.md`](CORRESPONDENCE.md). Their axiom reports must be exactly `propext`,
`Classical.choice` and `Quot.sound`:

```bash
lake env lean StationaryHarmonic/Meta/AxiomsAudit.lean > axioms.log
python3 scripts/check_axioms.py axioms.log
```

`StationaryHarmonic/Meta/AxiomsAudit.lean` is not imported by the library root, because a
`#print axioms` command runs again whenever its module is rebuilt. The check script fails on
`sorryAx`, on any other axiom, on a warning or an error, and on a missing, unexpected or duplicate
report. A new step must be added to both files.

## Conventions for Lean files

- No `sorry`, `admit`, `native_decide`, new `axiom`, `implemented_by`, `extern` or `unsafe`, and no
  `set_option maxHeartbeats 0`.
- Statements follow the paper. Refer to the paper by its numbering and its `\label`s, to a step of
  a proof by the paragraph that contains it, and never by a line number.
- The vocabulary of the statements is in `StationaryHarmonic/Defs.lean` and the `Defs.lean` file of
  each folder. A change to one of these definitions must be copied verbatim into the comparator
  challenge if it contains it, or the comparator fails.
- A new module goes under `StationaryHarmonic/`, into the default library in `lakefile.lean` and
  into the aggregate file of its folder.
- To rebuild only this project, delete its own build output under
  `.lake/build/lib/lean/StationaryHarmonic` and run `lake build` again; `lake clean` also deletes
  the Mathlib build.

## The comparator

`StationaryHarmonicAudit/Paper/` has a Mathlib-only `Challenge.lean`, a `Solution.lean` that proves
the same statements from the library, and a `comparator.json` that permits exactly `propext`,
`Classical.choice` and `Quot.sound`. The challenge contains the library's definitions, copied
verbatim under their own names, and the theorems in the namespace `StationaryHarmonicAudit.Paper`.
Do not add a declaration to the challenge that the statements do not need, and do not change the
challenge without checking it against the paper. `scripts/run_comparators.sh` runs the pair (Linux
only, because of the landrun sandbox); `--help` lists the tools it needs. Logs are kept under
`.lake/comparator-logs/`.

## Continuous integration

`.github/workflows/build.yml` builds the library from a fresh checkout, rejects any warning and runs
the axiom audit. `.github/workflows/comparator.yml` builds the pinned comparator, lean4export and
landrun, and runs the pair with the Lean kernel, NanoDa and con-ron. Both run on manual dispatch.
