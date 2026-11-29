# The paper: Theorems 1.1–1.6, Corollary 1.4 and the extensions

This pair checks the main results of the paper, with its numbering, and the four extensions listed
in its Formalization section (Section 1.6).

| Challenge | Library theorem | File |
| --- | --- | --- |
| `theorem_1_1` | `Lattice.theorem_1_1` | `StationaryHarmonic/Lattice/Growth.lean` |
| `theorem_1_2` | `Lattice.theorem_1_2` | `StationaryHarmonic/Lattice/Growth.lean` |
| `theorem_1_3` | `Lattice.theorem_1_3` | `StationaryHarmonic/Lattice/Periodic.lean` |
| `corollary_1_4` | `Lattice.corollary_1_4` | `StationaryHarmonic/Lattice/Periodic.lean` |
| `theorem_1_5_a` | `Elliptic.theorem_1_5_a` | `StationaryHarmonic/Elliptic/Theorem15.lean` |
| `theorem_1_6` | `Elliptic.theorem_1_6` | `StationaryHarmonic/Elliptic/Higher.lean` |
| `theorem_1_5_b_le_one` | `Elliptic.theorem_1_5_b_le_one` | `StationaryHarmonic/Elliptic/Sharp.lean` |
| `theorem_1_5_b_one_le` | `Elliptic.theorem_1_5_b_one_le` | `StationaryHarmonic/Elliptic/Sharp.lean` |
| `theorem_1_5_planar` | `Lattice.theorem_1_5_planar_embedded` | `StationaryHarmonic/Lattice/PlanarReduction.lean` |
| `theorem_1_5_planar_multigraph` | `Lattice.theorem_1_5_planar_multigraph` | `StationaryHarmonic/Lattice/PlanarMultigraph.lean` |
| `theorem_1_5_planar_multigraph_total` | `Lattice.theorem_1_5_planar_multigraph_total` | `StationaryHarmonic/Lattice/PlanarMultigraph.lean` |
| `theorem_1_5_fails_nonplanar` | `Lattice.theorem_1_5_fails_nonplanar` | `StationaryHarmonic/Lattice/Nonplanar.lean` |
| `symbol_criterion` | `Homogenization.symbol_criterion` | `StationaryHarmonic/Homogenization/Stationary.lean` |
| `theorem_1_1_laplacian_powers` | `Homogenization.theorem_1_1_laplacian_powers` | `StationaryHarmonic/Homogenization/Operators.lean` |
| `theorem_1_2_laplacian_powers` | `Homogenization.theorem_1_2_laplacian_powers` with `Homogenization.exists_dir_of_allEdgesIn` | `StationaryHarmonic/Homogenization/Operators.lean`, `Edges.lean` |
| `theorem_1_5_deterministic` | `Homogenization.theorem_1_5_deterministic` | `StationaryHarmonic/Homogenization/Stationary.lean` |
| `theorem_1_5_independent` | `Homogenization.theorem_1_5_independent` | `StationaryHarmonic/Homogenization/Stationary.lean` |

**What `Challenge.lean` states.**

* Theorem 1.1. Let `d ≥ 1` and let `h : Ω → ℤ^d → ℝ` be a random function with measurable values,
  whose law is invariant under every translation of `ℤ^d` and which almost surely satisfies
  `Δh = 0`. Then almost surely `h(x) = h(0)` for every `x`.
* Theorem 1.2. There are `ρ, b > 0` such that for every `p ∈ (0, 1]` there are `κ > 0` and `N₀`
  such that, for `N ≥ N₀` and every harmonic `u` on `ℤ^d`: if at least a fraction `p` of the
  nearest-neighbour edges of `Q_{ρN}` (every direction) satisfy `u(x) u(y) < 0` and
  `|u(x)|, |u(y)| ≥ 1`, then `|u| > e^{bpN}` on at least a fraction `κ` of `Q_{3N}`.
* Theorem 1.3. The same for a harmonic function `u` on a connected periodic network, for the
  function `x ↦ u(o.1 + x, o.2)` on `ℤ^d`, for any vertex `o`.
* Corollary 1.4. On a connected periodic network, a random function whose law is invariant under
  the action and which is almost surely harmonic is almost surely constant.
* Theorem 1.5(a). A random function on `ℤ²` whose law is invariant under translations and which is
  almost surely harmonic for random conductances `c` with `Λ⁻¹ ≤ c ≤ Λ`, measurable in the
  randomness, is almost surely constant. Only the law of `h` is assumed invariant.
* Theorem 1.6. For `d ≥ 3` and `Λ > 1` there are random conductances with values in `(Λ⁻¹, Λ)` and
  a random function `h`, with jointly invariant law, such that `h` is almost surely `c`-harmonic and
  almost surely not constant.
* Theorem 1.5(b). On `ℤ²` there are random conductances with values in `(0, 1]` and a
  random function `h`, with jointly invariant law, such that `h` is almost surely `c`-harmonic and
  almost surely not constant (`theorem_1_5_b_le_one`); and the same holds with conductances `≥ 1`,
  and then also `|h| < 1/2` (`theorem_1_5_b_one_le`).
* Planar periodic graphs. Let `G` be a connected, locally finite graph, `τ` an action of `ℤ²` on its
  vertices by automorphisms with finitely many orbits, and suppose `G` has a plane embedding on which
  `τ_z` is the translation by `z₁a + z₂b` for linearly independent `a, b`. Then a random function on
  the vertices whose law is invariant under `τ` and which is almost surely harmonic for conductances
  in `[Λ⁻¹, Λ]`, measurable in the randomness, is almost surely constant.
* Planar periodic multigraphs (`theorem_1_5_planar_multigraph`). The same for a connected, locally
  finite multigraph, with loops and multiple edges: `τ` maps the vertices and `σ` the edges, and the
  graph has a plane embedding (a simple arc for each edge that is not a loop, arcs of distinct edges
  meeting only at common endpoints) on which `τ_z` and `σ_z` are the translation by `z₁a + z₂b`;
  finitely many vertex orbits. Each edge has a conductance in `[Λ⁻¹, Λ]`, and harmonicity sums over
  the edges at each vertex. In `theorem_1_5_planar_multigraph_total` the bound is instead on the total
  conductance `a(v, w)` of the edges between any two distinct vertices joined by an edge, with no
  condition on a single edge.
* Nonplanar Cayley graphs. For a finite generating set `S` of `ℤ²` whose Cayley graph is not planar,
  there are `λ > 1`, random symmetric conductances in `[λ⁻¹, λ]` on its edges and a random function,
  jointly stationary, almost surely harmonic and not constant.
* The symbol criterion. For a difference operator `S` with constant coefficients on `ℤ^d`, every
  stationary solution of `Sh = 0` is almost surely constant if and only if every zero `θ` of the
  symbol `Σ_b S_b e^{ib·θ}` has `e^{iθ_j} = 1` for every `j`. Theorems 1.1 and 1.2 hold for `Δ^s`,
  `s ≥ 1` (with `ρ`, `b`, `κ` independent of `s`).
* Deterministic or independent conductances. In every dimension, for positive deterministic
  conductances, or random positive conductances independent of `h`, a stationary `c`-harmonic `h`
  is almost surely constant.

The definitions `Pt`, `cube`, `unitVec`, `Network` (with `Adj`, `Connected`, `lap`, `weight`,
`normLap`), `Op` (with `apply`, `csymbol`), `discreteLaplacian`, `SignPair`, `allEdgesIn`,
`edgesIn`, `AtLeastFraction`, `condLap`, `CHarmonic`, `shiftF`, `shiftC`, `CondBounds`, `Plane`,
`PlaneEmbedding`, `Planar`, `IsPeriodicAction`, `PeriodicPlaneEmbedding`, `GraphHarmonic`, `GraphCondBounds`, `cayleySteps`, `cayleyGraph`, `CayleyHarmonic` and `Multigraph` (with `graph`, `LocallyFinite`, `Harmonic`, `totalCond`, `PlaneEmbedding`, `PeriodicPlaneEmbedding`)
are copied verbatim from `StationaryHarmonic/Defs.lean`, `StationaryHarmonic/LSA/Defs.lean`,
`StationaryHarmonic/Homogenization/Defs.lean`, `StationaryHarmonic/Homogenization/Edges.lean`,
`StationaryHarmonic/Lattice/Defs.lean`, `StationaryHarmonic/Lattice/PlanarReduction.lean` and
`StationaryHarmonic/Lattice/PlanarMultigraph.lean`. The solution applies the library theorems without adding a
hypothesis or dropping a conclusion. The permitted axioms are `propext`, `Classical.choice` and
`Quot.sound`.
