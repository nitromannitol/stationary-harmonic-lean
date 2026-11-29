import Lake
open Lake DSL

package «stationary-harmonic» where
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩
  ]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "81a5d257c8e410db227a6665ed08f64fea08e997"

-- The library: every module of `StationaryHarmonic/`. `lake build` builds it with no warning and
-- no `sorry`. A new module under one of the folders is included automatically.
@[default_target]
lean_lib «StationaryHarmonic» where
  globs := #[
    .one `StationaryHarmonic,
    .one `StationaryHarmonic.Defs,
    .one `StationaryHarmonic.Determinant,
    .one `StationaryHarmonic.Mask,
    .one `StationaryHarmonic.Operator,
    .one `StationaryHarmonic.PolyDeg,
    .submodules `StationaryHarmonic.LSA,
    .submodules `StationaryHarmonic.Meta,
    -- Sections 1–4 and Appendix A, and the extensions to planar periodic graphs and nonplanar
    -- Cayley graphs.
    .andSubmodules `StationaryHarmonic.Lattice,
    -- Section 5.
    .andSubmodules `StationaryHarmonic.Elliptic,
    -- Results that these use.
    .andSubmodules `StationaryHarmonic.Homogenization,
    .andSubmodules `StationaryHarmonic.Planarity
  ]

-- The comparator challenge and its solution (`StationaryHarmonicAudit/Paper/`). Not a default
-- target: `Challenge.lean` contains an intentional `sorry`. Build with
-- `lake build StationaryHarmonicAudit`.
lean_lib «StationaryHarmonicAudit» where
  globs := #[.submodules `StationaryHarmonicAudit]
