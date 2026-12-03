# Paper–Lean correspondence

This document maps the statements of the paper *Stationary harmonic functions on lattices are
constant* to their Lean declarations, so that a reader of the paper can find where each statement
and each step of its proofs is proved and what the Lean statement says. References to the paper use
its numbering and its `\label`s.

**Conventions.**

- Lean names are relative to the namespace `StationaryHarmonic`, and files to
  [`StationaryHarmonic/`](StationaryHarmonic/). Each file begins with a table from its declarations
  to the paper.
- A row names the declaration that formalizes a statement or a step. That a declaration compiles
  does not by itself show that it says what the paper says. The main results and the extensions are
  checked separately by the comparator pair
  [`StationaryHarmonicAudit/Paper/`](StationaryHarmonicAudit/Paper/), which restates them with
  Mathlib alone.
- Every declaration in the tables has an axiom report, printed by
  [`Meta/AxiomsAudit.lean`](StationaryHarmonic/Meta/AxiomsAudit.lean) and checked by
  [`scripts/check_axioms.py`](scripts/check_axioms.py): each depends exactly on `propext`,
  `Classical.choice` and `Quot.sound`.

**Vocabulary.** `Pt d = Fin d → ℤ` is `ℤ^d`; `cube d n` is `Q_n = [-n, n]^d ∩ ℤ^d`, and the paper's
`Q_t` for real `t ≥ 0` is `cube d ⌊t⌋₊`; `unitVec j` is `e_j`. `LSA.discreteLaplacian` is `Δ`.
`Homogenization.SignPair u j x` is (1.1) (`e.pair`) on the edge `{x, x + e_j}`,
`Homogenization.allEdgesIn Q` the nearest-neighbour edges in `Q`, and
`Homogenization.AtLeastFraction Q P κ` says that at least a fraction `κ` of `Q` satisfy `P`.
`Network d ι` is a periodic network with vertices `(x, i) ∈ ℤ^d × ι`, and `Network.normLap` is its
Laplacian. Conductances on `ℤ^d` are `c x j` on the edge `{x, x + e_j}`:
`Homogenization.CondBounds Λ c` is `λ⁻¹ ≤ a ≤ λ`, `Homogenization.condLap` the weighted Laplacian
and `Homogenization.CHarmonic c u` says that `u` is `a`-harmonic. Stationarity is an equality of
pushforward measures, `P.map (fun ω x => h ω (x + y)) = P.map h`.

## Sections 1–4 and Appendix A: `StationaryHarmonic/Lattice/`

Names in the namespace `Lattice`, files in [`StationaryHarmonic/Lattice/`](StationaryHarmonic/Lattice/).

| Paper | Lean | File | Steps of the proof |
| --- | --- | --- | --- |
| Theorem 1.1 (`t.Zd`) | `theorem_1_1` | `Growth.lean` | `deduction_edges` (the proof from Theorem 1.2, averaged over the `d` directions) |
| Theorem 1.2 (`t.growth`) | `theorem_1_2` | `Growth.lean` | `growth_of_approx` (Section 3, for every operator with the conclusion of Lemma 2.2), `growth_step_1` (Step 1, (3.1), (3.2)), `growth_step_2` (Step 2) |
| Theorem 1.3 (`t.periodic`) | `theorem_1_3` | `Periodic.lean` | `growth_of_approx` with `lemma_4_2` |
| Corollary 1.4 (`c.periodic`) | `corollary_1_4` | `Periodic.lean` | `deduction_edges`, `LSA.harmonic_const_of_irreducible` (Levin–Peres, Lemma 1.16) |
| Theorem 1.3 and Corollary 1.4 on the periodic multigraph of Section 1.2 | `StationaryHarmonic.theorem_1_3_of_multigraph_action`, `StationaryHarmonic.corollary_1_4_of_multigraph_action` | `StationaryHarmonic/PeriodicMultigraph.lean` | Coordinate transport gives the growth bound on the orbit of any vertex and almost-sure constancy of the stationary field on all vertices. |
| Lemma 2.1 (`l.remezBLMS`) | `lemma_2_1` | `Analyticity.lean` | `LSA.remez` (Buhovsky–Logunov–Malinnikova–Sodin, Lemma 2.1) |
| Lemma 2.2 (`l.analyticity`), (2.1), (2.2) | `lemma_2_2`, `Homogenization.eq_3_2`, `eq_2_2` | `Analyticity.lean` | Step 1: `Homogenization.chebExt_harmonic`, `chebExt_eq`; Step 2: `phi_poly`, `phi_contraction`, `phi_remez`, `eq_2_2`; Step 3: `step_3_approx` |
| Lemma 3.1 (`l.remez`) | `lemma_3_1` | `Growth.lean` | from `Homogenization.lemma_4_1`, the Remez inequality one direction at a time |
| Lemma 4.1 (`l.scalar`) | `lemma_4_1` | `Coercive.lean` | `lemma_4_1_step_1`, `lemma_4_1_step_2`, `lemma_4_1_step_3` (with `fhat_transl`, `fhat_D`, `parseval_torus`) |
| Lemma 4.1 on the periodic multigraph of Section 1.2 | `StationaryHarmonic.lemma_4_1_of_multigraph_action` | `StationaryHarmonic/Lemma41OfAction.lean` | The free action gives orbit coordinates and finite conductance rows. The determinant is self-adjoint on real lattice ℓ² and coercive on each finitely supported lattice function. |
| Lemma 4.2 (`l.analyticityS`) | `lemma_4_2` | `ExtraDim.lean` | Step 1: `extra_step_1`; Step 2: `extra_step_2_harmonic`, `extra_step_2_bound`; Step 3: `lemma_4_2_of_coercive` (with `lemma_2_2_avg`) |
| Lemma A.1 (`l.harmonic`), (A.1) | `lemma_A_1`, `eq_A_1` | `Appendix.lean` | `Homogenization.lemma_2_1`, `Homogenization.eq_2_2` |

## Section 5.1, Theorem 1.5(a): `StationaryHarmonic/Elliptic/`

Names in the namespace `Elliptic`, files in [`StationaryHarmonic/Elliptic/`](StationaryHarmonic/Elliptic/).

**Symbols.** `supNorm x` is `|x|_∞`; `boxAt x s` is `Q_s(x)` for real `s`; `outerBoundary A` is
`∂A`; `Adjacent U W` says that `U` and `W` are adjacent, that is, a site of one is a neighbour of a
site of the other; `superSet h t`, `subSet h t` and `bigSet h t` are `A₊ = {h > t}`,
`A₋ = {h < -t}` and `A = {|h| > t}`. `NoTwoSidedTriple h` is the conclusion of Lemma 5.1.
`FamilyIn h t Q B U` says that the finite set `Q` contains the family `B, U₁, U₂, U₃` of Lemma 5.1,
with a site of `{h > t}` and a site of `{h < -t}` in `Q` adjacent to each `U_i`, and
`familySet B U = B ∪ U₁ ∪ U₂ ∪ U₃`. `SubharmonicOn c w D` says that `w` is `a`-subharmonic on `D`.
In the proof of Theorem 1.5(a), `tMax h n` is `t_n = max_{Q_{2n}} |h|`; `annulus w n j` is the
annulus `n + jn/3 < |z - w|_∞ < n + (j+1)n/3` and `midThird w n j` its middle third;
`connSet h n w j` is the annulus minus `Q_n ∪ A`; `Connection h n w j x₀ x₁` is an arc from `Q_n`
to `A` in the middle third; `U` is `compOf (connSet h n w j) x₀`; `OneSidedConnection h n` is the
conclusion of Step 1. The random walk with conductances `a`, used for Lemma 5.2, enters through
first-step analysis: `walkMean c f y = Σ_z p(y, z) f(z)` with `p(y, z) = a(y, z)/a(y)`;
`stopProb c D T y` is the probability that the walk started at `y`, stopped when it first leaves
`D`, is stopped in `T`; `hitBefore c S Q y = stopProb c (Q ∖ S) (S ∩ Q) y`.

| Paper | Lean | File | Steps of the proof |
| --- | --- | --- | --- |
| Lemma 5.1 (`l.planar`) | `lemma_5_1` | `Planar.lean` | Step 1: `lemma_5_1_step_1` (at most `16n` disjoint families in `Q_n`, by the maximum principle `comps_infinite` and Euler's formula `9m ≤ 2(4m + 8n)`, `PlanarAux.card_families_le`); Step 2: `lemma_5_1_step_2` (`Q_ℓ` contains a family with probability `0`) |
| Lemma 5.2 (`l.hitting`) | `lemma_5_2` | `Hitting.lean` | `HittingAux.one_scale`, `HittingAux.iterate_decay`, `HittingAux.decay_exponent` (from `crossing_estimate`, see below) |
| Theorem 1.5(a) (`t.random`) | `theorem_1_5_a` | `Theorem15.lean` | "We may suppose that `h` is almost surely not constant": `Planarity.theorem_1_5_reduction`; "`t_n` tends to infinity": `theorem_1_5_a_tmax`; "by stationarity, it suffices": `theorem_1_5_a_suffices`; Step 1: `theorem_1_5_a_step_1_w`, `theorem_1_5_a_step_1_arc`, `theorem_1_5_a_step_1` (`Step1.lean`); Step 2: `theorem_1_5_a_step_2_w`, `theorem_1_5_a_step_2` (`Step2.lean`) |
| The stopped walk and the minimum principle | `condSum_pos`, `walkMean_eq_iff`, `stopProb_mem_Icc`, `stopProb_of_notMem`, `stopProb_harmonic`, `min_principle` | `Walk.lean` | |

## Section 5.2, Theorem 1.5(b): `StationaryHarmonic/Elliptic/Sharp.lean`

| Paper | Lean | File | Steps of the proof |
| --- | --- | --- | --- |
| Theorem 1.5(b), the example with `a ≤ 1` | `theorem_1_5_b_le_one` | `Sharp.lean`, `Sharp/Basic.lean`, `Sharp/Prob.lean` | Step 1: `theorem_1_5_b_step_1_mono` (the larger label of a block does not decrease along arrows), `theorem_1_5_b_step_1` (`𝒟(x) < ∞`); Step 2: `theorem_1_5_b_step_2_signs` (same sign exactly for a parent and its child), `theorem_1_5_b_step_2_acyclic` (no cycles), `theorem_1_5_b_step_2_current` (the current `J`), `theorem_1_5_b_step_2_count` (`𝒟(x) = 1 + Σ_{p(y)=x} 𝒟(y)`), `theorem_1_5_b_step_2_bounds` (`0 < a ≤ 1`), `theorem_1_5_b_step_2_opp` (`3 - k` neighbours of the other sign), `theorem_1_5_b_step_2` (`h = σ𝒟²` is `a`-harmonic); Step 3: `theorem_1_5_b_step_3_stationary`, `theorem_1_5_b_step_3_nonconst` |
| Theorem 1.5(b), the example with `a ≥ 1` | `theorem_1_5_b_one_le` (it also gives `\|h\| < 1/2`) | `Sharp.lean`, `Sharp/Bounded.lean` | Step 4: `theorem_1_5_b_step_4_phi` (`φ` is strictly increasing with values in `(-1/2, 1/2)`), `theorem_1_5_b_step_4` (`ã > \|J\| ≥ 1` and `Σ ã(h̃(y) - h̃(x)) = Σ J = 0`), `theorem_1_5_b_step_4_stationary` |

**Symbols** (namespace `Elliptic.Sharp`). `blk x` is the block `z` with `x ∈ 2z + {0,1}²`. The
labels are `L : Fin 2 × ℤ → unitInterval` with law `PL`, independent and uniform on `[0, 1]`;
`L (0, i)` is the label of the column `i` and `L (1, j)` that of the row `j` of blocks. `patOf L b`
says that the row label of the block `b` exceeds its column label; ties get the vertical pattern,
as in the paper ("in the other blocks"). `par`, `sgn`, `desc`, `N` and `hgt` are `p`, `σ`, the
descendants, `𝒟` and `h = σ𝒟²`; `edgeA` is the conductance of Step 2 and `curr` the current `J`;
`phi`, `hgt2` and `edgeA2` are `φ`, `h̃` and `ã` of Step 4.

## Section 5.3, Theorem 1.6: `StationaryHarmonic/Elliptic/Higher.lean`

`Elliptic/Higher.lean` states the results of Section 5.3; each is proved by the corresponding
statement of `Planarity/Higher.lean`, which collects the construction of `Lattice/Correction.lean`,
`Lattice/Levels.lean` and `Lattice/Theorem16.lean`.

**Symbols.** The paper's `β` is the Lean `K`; `3 + 2√2` is `mu`; the Lean indices `0, 1, 2` stand
for the paper's `1, 2, 3`, and a plane `{x_{i+1} + x_{i+2} = s}` is a level set of `uLin i`; the
residues `(U_k)` are a point of `OmegaU` with law `PU`; the last round in which `x` is marked is
`level U x`; `▱x` is `piece U x`; `ℓ_j` is `ellMin U x j`; `𝒩(x)` is `starY x`; `h` is `hLev K U`;
`p(x)` is `parent dir h x`; the harmonic function `u` of Step 2 is the `g` of
`Lattice.levels_step_3`.

| Paper | Lean (`Elliptic`) | Steps of the proof |
| --- | --- | --- |
| Lemma 5.3 (`l.correction`), (5.1) (`e.growth`) | `lemma_5_3` | `lemma_5_3_step_1`, `lemma_5_3_step_2` |
| (5.2) (`e.planefns`) | `eq_5_2` | `Homogenization.plane_harmonic` |
| (a)–(c), (5.3) (`e.hdef`) | `theorem_1_6_item_a`, `eq_5_3` | the Borel–Cantelli lemma |
| Stationarity of `h` | `theorem_1_6_stationary` | |
| Theorem 1.6, Step 1, (5.4) (`e.separation`) | `theorem_1_6_step_1`, `eq_5_4` | |
| Theorem 1.6, Step 2 | `theorem_1_6_step_2` | `Lattice.levels_step_3` |
| Theorem 1.6, Step 3 | `theorem_1_6_step_3`, `theorem_1_6_three` | Lemma 5.3 |
| Theorem 1.6 (`t.counter`) | `theorem_1_6` | `Homogenization.extend_dim` (from `ℤ³` to `ℤ^d`, "stacking copies") |

## Extensions (Section 1.6)

| Extension | Lean | File |
| --- | --- | --- |
| Theorem 1.5(a) on connected, locally finite planar graphs invariant under a lattice of translations isomorphic to `ℤ²`, with finitely many vertex orbits, with loops and multiple edges allowed | `Lattice.theorem_1_5_planar_multigraph` (a conductance in `[λ⁻¹, λ]` on each edge) and `Lattice.theorem_1_5_planar_multigraph_total` (`λ⁻¹ ≤ a(v, w) ≤ λ` for the total conductances), from `Lattice.theorem_1_5_planar_embedded` (simple graphs), `Lattice.periodicPlaneGraph_of_embedding` and `Lattice.theorem_1_5_planar` | `Lattice/PlanarMultigraph.lean`, `Lattice/PlanarReduction.lean`, `Lattice/PlanarPeriodic.lean` |
| Theorem 1.5(a) fails, for some `λ`, on every nonplanar Cayley graph of `ℤ²` with a finite generating set | `Lattice.theorem_1_5_fails_nonplanar` | `Lattice/Nonplanar.lean` |
| The symbol criterion for stationary solutions of difference equations with constant coefficients; Theorems 1.1 and 1.2 for powers of the Laplacian | `Homogenization.symbol_criterion`; `Homogenization.theorem_1_1_laplacian_powers`, `Homogenization.theorem_1_2_laplacian_powers` | `Homogenization/Stationary.lean`, `Homogenization/Operators.lean` |
| Theorem 1.5(a) in every dimension for deterministic conductances, not necessarily periodic, or random conductances independent of `h` | `Homogenization.theorem_1_5_deterministic`, `Homogenization.theorem_1_5_independent` | `Homogenization/Stationary.lean` |
| Further extensions: Theorem 1.2 for other operators `S^s`; Corollary 1.4 for Markov chains | `Homogenization.theorem_1_2_operator`; `Homogenization.corollary_1_4_markov` | `Homogenization/Operators.lean`, `Homogenization/Stationary.lean` |

As in Section 1.2, the planar graph may have loops and multiple edges: `Lattice.Multigraph` has a
type of edges, and the edge `e` joins `src e` and `tgt e`. A plane embedding
(`Lattice.Multigraph.PlaneEmbedding`) has distinct points for the vertices and a simple arc for each
edge that is not a loop, and the arcs of distinct edges meet only at common endpoints; loops are not
constrained. `Lattice.Multigraph.Harmonic` sums over the edges at each vertex. The bound
`λ⁻¹ ≤ a ≤ λ` of Theorem 1.5(a) is read in two ways: on the conductance of each edge
(`Lattice.theorem_1_5_planar_multigraph`), or on the total conductance `a(v, w)`
(`Lattice.Multigraph.totalCond`) of the edges between two distinct vertices joined by an edge, with
no condition on a single edge (`Lattice.theorem_1_5_planar_multigraph_total`). The proof of the
second drops the loops, merges the edges between two vertices into one edge of conductance
`a(v, w)`, and draws each merged edge by the arc of one of them, chosen in each orbit of the action.
This gives a simple graph with a plane embedding (`Lattice.PlaneEmbedding`), the case of
`Lattice.theorem_1_5_planar_embedded`. The first follows, because `a(v, w)` then lies in
`[λ⁻¹, Kλ]` for a uniform bound `K` on the number of edges between two vertices. In the
deterministic and independent cases the conductances need only be positive; independence is
`ProbabilityTheory.IndepFun`.

**Planar periodic graphs: the route.** The paper does not prove this extension. The Lean proof
redraws the embedding polygonally with uniform face bounds (`periodicPlaneGraph_of_embedding`,
`Lattice/PlanarReduction/`) and then follows, on the graph, the other proof of Theorem 1.5(a) in
`Lattice/Signs.lean`, `Superlevel.lean`, `Polygon.lean` and `Affine.lean`. In the namespace
`Lattice.PlanarPeriodic`: joint stationarity (`planar_joint_reduction`); harmonic coordinates
(`planar_harmonic_coordinates`, an `L²` corrector on the edge orbits, sublinear in `L²`, and in the
maximum norm by a two-dimensional Courant–Lebesgue argument instead of a Harnack inequality); the
rotation system of the drawing (`drawingRotation_separatesCycles`, genus `0` by the crossing parity
of polygons, and `drawingRotation_faceLength`); the combinatorics of rotation systems
(`RotationSystem.genus0_of_separatesCycles`, `no_K33_subdivision`, `no_K33_face`, `menger_three`);
the 3-connected core with reduced conductances (`core_reduction`); and the argument on the core
(`reduced_superlevel`, `reduced_noncollinear`, `reduced_no_alt`, `reduced_polygon`,
`reduced_propagate`, `reduced_affine`, `planar_step_2`, `planar_affine`).

## Cited results

Each is stated in the instance the paper uses and proved in Lean.

| Result | Lean | File |
| --- | --- | --- |
| Buhovsky–Logunov–Malinnikova–Sodin, Lemma 2.1 (the Remez inequality; Lemma 2.1 of the paper) | `LSA.remez`, `LSA.remez_discrete` | `LSA/Remez.lean` |
| Levin–Peres, Lemma 1.16 (a harmonic function of an irreducible finite chain is constant; Corollary 1.4) | `LSA.harmonic_const_of_irreducible` | `LSA/Quotient.lean` |
| Lyons–Peres, Section 2.5 and Exercise 2.43 (the Liouville theorem in the proof of Theorem 1.5(a)) | `Homogenization.recurrence_liouville` | `Homogenization/SquareLattice.lean` |
| Diestel, Theorem 4.2.9 (Euler's formula, for the planar bipartite graph of contracted sets; Step 1 of Lemma 5.1) | `Planarity.planar_bipartite_bound` | `Planarity/Euler.lean` |
| Chelkak, Lemma 2.11 (Lemma 5.2 of the paper), from Chelkak, Lemma 2.10 (crossings of annuli) | `Elliptic.lemma_5_2`, `Elliptic.crossing_estimate` | `Elliptic/Hitting.lean`, `Elliptic/Crossing.lean` |
| The second Borel–Cantelli lemma (Theorem 1.5(b), Step 1) | `ProbabilityTheory.measure_limsup_eq_one` (Mathlib), applied in `Sharp.ae_frequently` | `Elliptic/Sharp/Prob.lean` |

## Where the Lean proof argues differently

In the following places the Lean proof argues differently from the paper or from the cited
source, mostly because Mathlib lacks a tool.

**The random walk** (`Elliptic/Defs.lean`, `Elliptic/Walk.lean`). Mathlib has no random walks on
graphs, so the walk with conductances `a` enters through first-step analysis: `stopWithin c D T k y`
is the probability that the walk started at `y`, stopped when it first leaves `D`, is stopped in `T`
within `k` steps, and `stopProb` is its increasing limit. `stopProb_harmonic` is first-step analysis
on `D`, and `min_principle`, the minimum principle for superharmonic functions on a finite set,
replaces optional stopping.

**Lemma 5.2** (`Elliptic.lemma_5_2`). The paper cites it from Chelkak, Lemma 2.11. The Lean proof
derives it from the crossing estimate below: if `S` meets `Q_r(x)` and leaves `Q_{Kr}(x)`, the walk
from `Q_r(x)` hits `S` before leaving `Q_{Kr}(x)` with probability at least `δ' = min(δ, 1/2)`, and
the minimum principle for `M(1 - P(hit)) - w` on `Q_{Kr}(x) ∖ S` gives
`max_{Q_r(x)} w ≤ (1 - δ') max_{Q_{Kr+1}(x)} w`. Iterating over the radii `r_0 = s`,
`r_{i+1} = K r_i + 1` as long as `(K+1)^k s ≤ R` gives `w ≤ C(s/R)^β` with `C = 1/(1 - δ')` and
`β = log_{K+1}(1/(1 - δ'))`.

**The crossing estimate** (`Elliptic.crossing_estimate`, Chelkak, Lemma 2.10). It is proved by an
energy argument instead of discrete complex analysis. Let `u` be the probability of leaving
`Q_{Rr}(x)` before hitting `γ`. Testing its equation against `η²u` for a cutoff `η` gives
`Σ a (∇(ηu))² ≤ 98λ`, a Caccioppoli inequality. On each perimeter `∂Q_j(x)` with `⌈r⌉ ≤ j ≤ n`, the
path `γ` has a site where `u = 0` and the maximum principle gives a site where `u ≥ u(y)`, so the
Cauchy–Schwarz inequality along the perimeter gives an energy at least `u(y)²/(32λj)`. Summing,
`u(y)² Σ 1/j ≤ 3136λ²`. The constants are `δ = 1/2` and `R = ⌈8 exp(12544 λ²)⌉`.

**Lemma 5.1** (`Elliptic.lemma_5_1`). Step 1 is as in the paper, with the components of
`{h > t} ∩ Q_n` and `{h < -t} ∩ Q_n` counted through the `8n` sites of `Q_n` with a neighbour outside
`Q_n`. Step 2 counts differently: instead of `(n/3ℓ)²` translates of `Q_ℓ` in `Q_n`, it tiles
`Q_{kℓ'}` exactly by `k²` translates of a square of side `ℓ' = 2ℓ + 1`, so that `k²p ≤ 16kℓ'` for
every `k` and hence `p = 0`. The reduction "if the lemma fails, then there are `t > 0` and `ℓ ≥ 1`
such that …" is a countable union: a family at a real level `t` is one at every rational level
slightly above `t`, since it has finitely many contacts, and its sets and contacts lie in some
square.

**Theorem 1.5(a), Step 1** (`theorem_1_5_a_step_1_arc`). The circuit at distance `r` from `w` is
used only through its connectivity: a minimal arc from `Q_n` to `A` is extracted from a path in the
circuit from a site of `Q_n` to a site of the infinite component of `w`. "Some `x ∈ ∂Q_{2n}` lies in
`A`" is the strong maximum principle on `Q_{2n}`, which needs `|h| ≤ t_n` only on `Q_{2n}` and its
neighbours. "Let `n` be large" is `n ≥ 9` with `h` not constant on `Q_{2n}`.

**Theorem 1.5(a), Step 2** (`theorem_1_5_a_step_2`). The statement is the case "say to `A₊`": `U`
is not adjacent to `A₋`. The proof of Theorem 1.5(a) applies it to `h` or to `-h`, which keeps
`t_n`, `A`, the annuli and the arc and exchanges `A₊` and `A₋`. Lemma 5.2 is applied with
`s = ⌊δn⌋`, the distance from `v` to `A`, and `R = n/12`, and the square is `Q_m(v)` with
`m = ⌊⌊δn⌋/2⌋`. The constants are `δ ≤ 1/24` with `C(12δ)^β < 1/4`, `c = δ²/4` and
`n₀ = ⌈2/δ⌉ + 37`.

**Theorem 1.5(a), the reduction** (`theorem_1_5_a_suffices`). The fraction of the sites of `Q_{4n}`
with `|h| > M` is an average of indicators; by stationarity its expectation is `P(|h(0)| > M)`.
Fatou's lemma (`lintegral_liminf_le`) gives `P(|h(0)| > M) ≥ c`, and continuity from above gives a
contradiction as `M → ∞`. The `cn²` sites of Step 2 are a fraction `c/81` of `Q_{4n}`.

**The Liouville theorem** (`Homogenization.recurrence_liouville`). The paper uses recurrence of
the random walk with conductances `a ≤ λ`. The Lean proof has no random walk: a Caccioppoli
inequality for a bounded subharmonic `f` with the test function `η²(f + B)` and a logarithmic cutoff
`η`, whose energy tends to zero, shows that `f` is constant.

**Theorem 1.5(b)** (`theorem_1_5_b_le_one`, `theorem_1_5_b_one_le`). The deterministic steps are
proved for every assignment of the two arrow patterns to the blocks; "two neighbours have the same
sign exactly when one is the parent of the other" is a case check over the patterns of the two
blocks of an edge, and "no cycles" is the potential `σ(x)(x₁ + x₂)`, which increases by one along
each arrow (`Sharp.pot_iter`). In Step 1, the threshold `m` is random, so the second Borel–Cantelli
lemma is applied to the countably many thresholds `1 - 1/(n + 2)`, together with `m < 1` almost
surely. `𝒟` is `Set.ncard`, which is `0` for an infinite set, and the conductances are set to `1`
where the formula leaves `(0, 1]` (first example) or falls below `1` (second example); this happens
only on the null event of Step 1, so the bounds hold for every `ω`. In Step 3 the shift is uniform
on `Fin 2 → Bool`; writing `z + s = 2t + s'`, the translation by `z` is the map
`(L, s) ↦ (L shifted by t blocks, s')` of the sample space, which preserves the law
(`Sharp.P_map_Tz`). The second example uses the same probability space and shift.

**The Chebyshev contraction** (`Homogenization.cheb_contraction`, Lemma 2.2). The paper reads
`‖𝒯_n(I + sL)‖ ≤ 1` off the spectrum of `I + sL` on `ℓ²(ℤ^d)`. The Lean proof uses only
`⟨h, (I ± A)h⟩ ≥ 0` for finitely supported `h` and the Pell identity
`𝒯_n² + (1 - X²)𝒰_{n-1}² = 1`, which gives `2(I - 𝒯_n(A)²) = B₊(I - A)B₊ + B₋(I + A)B₋`. In
Section 4 (`cheb_contraction_S`) the same bound comes from the discrete Fourier transform on a
finite torus.

**The symbol criterion, the growth estimate** (`Homogenization.StationaryAux.growth_main`). The
size of the inner box must depend on `p`. The Lean proof sets `N' = 2N/3` and finds, by double
counting, a translate `x₀ + Q_{ρ(p)N'}` with centre `x₀ ∈ Q_N` on which a fraction at least
`p/(2·3^d)` of the edges satisfy (1.1). The core estimate then gives a positive fraction of sites
with `|u| > G` in `x₀ + Q_{3N'} ⊆ Q_{3N}`, for every `1 ≤ G ≤ e^{ηN'}`.

**Planarity of `ℤ²`** (`Homogenization.face_graph_no_K33`, used through `Planarity/Jordan.lean`
and `Planarity/Euler.lean`). Mathlib has no planarity, so Euler's formula for the contracted graph
is proved from the fact that `ℤ²` has no `K_{3,3}` minor, by a mod 2 crossing-parity argument.

## Other proofs in the library

The library contains three other complete proofs of Theorem 1.5(a). The extension to planar
periodic graphs and the results above reuse their lemmas. Their files have their own numbering,
which is not the paper's.

- `Homogenization.theorem_1_5_a_corrector` (`Homogenization/SquareLattice.lean`), through the
  corrector of stochastic homogenization, Delmotte's Harnack inequality and a count of sign changes.
- `Lattice.theorem_1_5_a_polygons` (`Lattice/Affine.lean`), through signs, superlevel sets, polygons
  and an affine relation between harmonic coordinates.
- `Planarity.theorem_1_5_a_rectangles` (`Planarity/Theorem15.lean`), through connected level sets,
  the Jordan curve theorem and the rectangles of Brooks, Smith, Stone and Tutte.

`Homogenization.theorem_1_6_construction` (`Homogenization/Counterexample.lean`) is another
construction for Theorem 1.6.
