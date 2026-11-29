import StationaryHarmonic.Lattice.Defs
import StationaryHarmonic.Lattice.Analyticity
import StationaryHarmonic.Lattice.Growth
import StationaryHarmonic.Lattice.Coercive
import StationaryHarmonic.Lattice.ExtraDim
import StationaryHarmonic.Lattice.Periodic
import StationaryHarmonic.Lattice.Signs
import StationaryHarmonic.Lattice.Superlevel
import StationaryHarmonic.Lattice.Polygon
import StationaryHarmonic.Lattice.Affine
import StationaryHarmonic.Lattice.Correction
import StationaryHarmonic.Lattice.Levels
import StationaryHarmonic.Lattice.Theorem16
import StationaryHarmonic.Lattice.Appendix
import StationaryHarmonic.Lattice.Nonplanar
import StationaryHarmonic.Lattice.PlanarPeriodic
import StationaryHarmonic.Lattice.PlanarReduction
import StationaryHarmonic.Lattice.PlanarMultigraph

/-!
# Sections 1–4 and Appendix A, and two extensions

Namespace `StationaryHarmonic.Lattice`. Results whose statement and proof are those of
`StationaryHarmonic/Homogenization/` are reused from there. Each file begins with a table from its
declarations to the paper.

| Paper | File |
| --- | --- |
| Theorem 1.1 and its proof from Theorem 1.2; Theorem 1.2; Section 3 (Lemma 3.1, (3.1), (3.2), Steps 1–2) | `Lattice/Growth.lean` |
| Theorem 1.3, Corollary 1.4 | `Lattice/Periodic.lean` |
| Section 2: Lemma 2.1, Lemma 2.2, (2.1), (2.2), Steps 1–3 | `Lattice/Analyticity.lean` |
| Section 4: Lemma 4.1, Steps 1–3 | `Lattice/Coercive.lean` |
| Section 4: Lemma 4.2, Steps 1–3 | `Lattice/ExtraDim.lean` |
| Appendix A: Lemma A.1, (A.1) | `Lattice/Appendix.lean` |
| Section 1.6, first extension: Theorem 1.5(a) on planar periodic graphs, with loops and multiple edges | `Lattice/PlanarMultigraph.lean`, `Lattice/PlanarReduction.lean`, `Lattice/PlanarPeriodic.lean` |
| Section 1.6, second extension: nonplanar Cayley graphs of `ℤ²` | `Lattice/Nonplanar.lean` |
| Another proof of Theorem 1.5(a), through signs, superlevel sets, polygons and an affine relation, which the first extension follows on the graph | `Lattice/Signs.lean`, `Lattice/Superlevel.lean`, `Lattice/Polygon.lean`, `Lattice/Affine.lean` |
| The construction of Theorem 1.6 (Section 5.3), restated in `Elliptic/Higher.lean` | `Lattice/Correction.lean`, `Lattice/Levels.lean`, `Lattice/Theorem16.lean` |
-/
