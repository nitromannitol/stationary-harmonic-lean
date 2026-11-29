import StationaryHarmonic.Homogenization.Defs
import StationaryHarmonic.Homogenization.Interior
import StationaryHarmonic.Homogenization.Harnack
import StationaryHarmonic.Homogenization.Analyticity
import StationaryHarmonic.Homogenization.Products
import StationaryHarmonic.Homogenization.Growth
import StationaryHarmonic.Homogenization.Lattice
import StationaryHarmonic.Homogenization.ThomeeWestergren
import StationaryHarmonic.Homogenization.Periodic
import StationaryHarmonic.Homogenization.Operators
import StationaryHarmonic.Homogenization.Stationary
import StationaryHarmonic.Homogenization.Planar
import StationaryHarmonic.Homogenization.Correctors
import StationaryHarmonic.Homogenization.FaceGraph
import StationaryHarmonic.Homogenization.SquareLattice
import StationaryHarmonic.Homogenization.Correction
import StationaryHarmonic.Homogenization.Construction
import StationaryHarmonic.Homogenization.Counterexample
import StationaryHarmonic.Homogenization.Edges

/-!
# Tools, the corrector, and two extensions

Namespace `StationaryHarmonic.Homogenization`. These files contain results that the formalization
of the paper uses, a further proof of Theorem 1.5(a) through the corrector of stochastic
homogenization, and the extensions of Section 1.6 on difference equations and on deterministic or
independent conductances. The lemma numbers in the names of this namespace (for example
`lemma_6_2`) are those of the text that this proof was first written from, not of the paper.

| Content | File |
| --- | --- |
| Theorem 1.1 from Theorem 1.2 | `Homogenization/Lattice.lean` |
| Interior estimates (Delmotte, BDCKY, Sobolev inequalities) | `Homogenization/Interior.lean` |
| Large-scale analyticity, the Chebyshev extension (Lemma A.1) | `Homogenization/Analyticity.lean` |
| Products with polynomials | `Homogenization/Products.lean` |
| The growth estimate for the edges in one direction | `Homogenization/Growth.lean` |
| Thomée–Westergren | `Homogenization/ThomeeWestergren.lean` |
| Periodic networks (Section 4) | `Homogenization/Periodic.lean` |
| Theorems 1.2 and 1.3 for all the edges of the cube | `Homogenization/Edges.lean` |
| Other operators and powers of the Laplacian (Section 1.6, third extension) | `Homogenization/Operators.lean` |
| The symbol criterion, Markov chains, deterministic or independent conductances (Section 1.6, third and fourth extensions) | `Homogenization/Stationary.lean` |
| Sign changes on the square lattice | `Homogenization/Planar.lean` |
| Delmotte's Harnack inequality | `Homogenization/Harnack.lean` |
| Joint stationarity and the corrector | `Homogenization/Correctors.lean` |
| The enlarged planar graph | `Homogenization/FaceGraph.lean` |
| Theorem 1.5(a), through the corrector; the Liouville theorem by recurrence | `Homogenization/SquareLattice.lean` |
| The correction of the conductances | `Homogenization/Correction.lean` |
| A construction for Theorem 1.6 | `Homogenization/Construction.lean`, `Homogenization/Counterexample.lean` |
-/
