import StationaryHarmonic.Planarity.Defs
import StationaryHarmonic.Planarity.Jordan
import StationaryHarmonic.Planarity.Euler
import StationaryHarmonic.Planarity.LevelSets
import StationaryHarmonic.Planarity.Rectangles
import StationaryHarmonic.Planarity.Theorem15Geom
import StationaryHarmonic.Planarity.Theorem15
import StationaryHarmonic.Planarity.Higher

/-!
# Planarity of the square lattice

Namespace `StationaryHarmonic.Planarity`: the Jordan curve theorem and Euler's formula for sets of
sites of `ℤ²`, used in Lemma 5.1, and another proof of Theorem 1.5(a), through connected level
sets and the rectangles of Brooks, Smith, Stone and Tutte. `Planarity/Higher.lean` states the
results of Section 5.3, restated in `Elliptic/Higher.lean`.

| Content | File |
| --- | --- |
| The Jordan curve theorem for circuits of `ℤ²` | `Planarity/Jordan.lean` |
| Euler's formula for the planar bipartite graph of contracted connected sets (Diestel, Theorem 4.2.9) | `Planarity/Euler.lean` |
| Connected level sets | `Planarity/LevelSets.lean` |
| Rectangles | `Planarity/Rectangles.lean` |
| Theorem 1.5(a), through rectangles | `Planarity/Theorem15Geom.lean`, `Planarity/Theorem15.lean` |
| Section 5.3: Lemma 5.3 and Theorem 1.6 | `Planarity/Higher.lean` |
-/
