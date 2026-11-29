import Mathlib

/-!
# The main results of the paper and its four extensions, stated with Mathlib alone

Paper: *Stationary harmonic functions on lattices are constant*, with its numbering.

* **Theorem 1.1.** Let `d ≥ 1` and let `h` be a stationary random harmonic function on `ℤ^d`.
  Then almost surely `h(x) = h(0)` for every `x`.
* **Theorem 1.2.** There are `ρ, b > 0` such that for every `p ∈ (0, 1]` there are `κ > 0` and
  `N₀` with the following property. If `N ≥ N₀`, `u` is harmonic on `ℤ^d`, and at least a
  fraction `p` of the edges `{x, y} ⊂ Q_{ρN}` satisfy (1.1), then `|u| > e^{bpN}` on at least a
  fraction `κ` of `Q_{3N}`.
* **Theorem 1.3.** The same for a harmonic function `u` on a connected periodic network and a
  vertex `o`, for the function `x ↦ u(τ_x o) = u(o.1 + x, o.2)` on `ℤ^d`.
* **Corollary 1.4.** On a connected periodic network, a harmonic function whose law is invariant
  under the translations `(x, i) ↦ (x + a, i)` is almost surely constant.
* **Theorem 1.5(a).** On `ℤ²` with conductances in `[Λ⁻¹, Λ]` that depend measurably on the
  randomness, a stationary random function that is almost surely `c`-harmonic is almost surely
  constant.
* **Theorem 1.6.** For `d ≥ 3` and `Λ > 1` there are random conductances in `(Λ⁻¹, Λ)` and a
  random function `h`, jointly stationary, with `h` almost surely `c`-harmonic and not constant.
* **Theorem 1.5(b)** (`theorem_1_5_b_le_one`, `theorem_1_5_b_one_le`). On `ℤ²` there are random
  conductances `0 < c ≤ 1` and a random function `h`, jointly stationary, with `h` almost surely
  `c`-harmonic and not constant; and the same holds with `c ≥ 1`, and then also `|h| < 1/2`.

The four extensions listed in the paper's Formalization section (Section 1.6):

* **Planar periodic graphs** (`theorem_1_5_planar`). Theorem 1.5(a) holds on every connected, locally
  finite planar graph `G` invariant under a lattice of translations isomorphic to `ℤ²`, with finitely
  many vertex orbits: `τ` is an action of `ℤ²` by automorphisms with finitely many orbits, and `G`
  has a plane embedding on which `τ_z` is the translation by `z₁a + z₂b` (`a, b` independent).
  The same holds for multigraphs (`theorem_1_5_planar_multigraph`), with loops and multiple edges
  and a conductance in `[Λ⁻¹, Λ]` on each edge: `σ` maps the edges, and `τ_z`, `σ_z` are the
  translation by `z₁a + z₂b` of a plane embedding in which every edge that is not a loop is a simple
  arc. With the bound read on the total conductances `a(v, w)` of the edges between two distinct
  vertices joined by an edge, and no condition on a single edge, it is
  `theorem_1_5_planar_multigraph_total`.

* **Nonplanar Cayley graphs** (`theorem_1_5_fails_nonplanar`). For every finite generating set
  `S` of `ℤ²` with `Cay(ℤ², S)` not planar, Theorem 1.5(a) fails for some `λ`.
* **The symbol criterion** (`symbol_criterion`). Every stationary solution of a difference
  equation `Sh = 0` with constant coefficients on `ℤ^d` is constant if and only if the symbol of
  `S` has no zero on the unit torus other than `(1, …, 1)` (`θ` with `e^{iθ_j} = 1` for all `j`).
  Theorems 1.1 and 1.2 hold for powers of the Laplacian
  (`theorem_1_1_laplacian_powers`, `theorem_1_2_laplacian_powers`).
* **Deterministic or independent conductances** (`theorem_1_5_deterministic`,
  `theorem_1_5_independent`). In every dimension, for positive deterministic conductances, not
  necessarily periodic, or random conductances independent of `h`, a stationary `c`-harmonic
  function is almost surely constant (no ellipticity bound is needed).

How the objects are specified:

* `ℤ^d` is `Pt d = Fin d → ℤ`, `unitVec j` is `e_j` and `cube d n` is `Q_n = [-n, n]^d ∩ ℤ^d`;
  the paper's `Q_t` for real `t ≥ 0` is `cube d ⌊t⌋₊`.
* `discreteLaplacian u x = (2d)⁻¹ Σ_j ((u(x + e_j) - u(x)) + (u(x - e_j) - u(x)))`, and `Δ^s` is the
  `s`-fold iterate `(discreteLaplacian)^[s]`.
* `SignPair u j x` is condition (1.1) on the edge `{x, x + e_j}`: `u(x) u(x + e_j) < 0` and
  `|u(x)|, |u(x + e_j)| ≥ 1`. `allEdgesIn Q` lists the nearest-neighbour edges `{x, x + e_j} ⊂ Q`,
  in every direction `j`, as the pairs `(x, j)`, and `AtLeastFraction Q P κ` is
  `κ |Q| ≤ |{x ∈ Q : P x}|`.
* A periodic network `Network d ι` has vertices `(x, i) ∈ ℤ^d × ι` and conductances
  `c i j b ≥ 0` between `(x, i)` and `(x + b, j)`; `normLap` is the Laplacian
  `Δu(v) = c(v)⁻¹ Σ_w c(v, w) (u(w) - u(v))`, and `Connected` is reachability along positive
  conductances.
* Conductances on `ℤ^d` are `c x j` on the edge `{x, x + e_j}`; `CondBounds Λ c` is
  `Λ⁻¹ ≤ c ≤ Λ`, `CHarmonic c u` is `Σ_{y ∼ x} c(x, y) (u(y) - u(x)) = 0` for every `x`, and
  `shiftF`, `shiftC` are translates. Stationarity is an equality of pushforward measures.
  Independence is `ProbabilityTheory.IndepFun`.
* A difference operator with constant coefficients is `S : Op d`, a finitely supported
  `ℝ[ℤ^d]`; `S.apply f x = Σ_b S_b f(x + b)` and `S.csymbol θ = Σ_b S_b e^{i b·θ}`.
* `Cay(ℤ², S)` is `cayleyGraph S` (`x ∼ y` iff `y - x = ±s ≠ 0`, `s ∈ S`); planarity is the
  existence of a plane embedding (`PlaneEmbedding`: distinct vertex points, simple arcs that meet
  only at common endpoints); `GraphCondBounds` are symmetric conductances in `[Λ⁻¹, Λ]` on the edges
  and `CayleyHarmonic` is harmonicity on `Cay(ℤ², S)`. `IsPeriodicAction` and
  `PeriodicPlaneEmbedding` are the periodic action and the periodic plane embedding;
  `GraphHarmonic` is harmonicity on a locally finite graph.
* A multigraph `Multigraph V E` has edges `e : E` joining `src e` and `tgt e` (loops and multiple
  edges allowed); `graph` is its underlying simple graph and `LocallyFinite` says that every vertex
  is an endpoint of finitely many edges. `Harmonic c h` is `Σ c(e) (h(w) - h(v)) = 0` at every
  vertex `v`, over the edges `e` at `v` with other endpoint `w`, and `totalCond c v w` is the total
  conductance `a(v, w) = Σ c(e)` over the edges `e` with endpoints `v` and `w`. `PlaneEmbedding`
  draws each edge that is not a loop as a simple arc, arcs of distinct edges meeting only at common
  endpoints, and `PeriodicPlaneEmbedding τ σ` says that the translation by `z₁a + z₂b` maps each
  vertex `v` to `τ z v` and each edge `e`, endpoints and arc, to `σ z e`.

The definitions are copied verbatim from `StationaryHarmonic/Defs.lean`,
`StationaryHarmonic/LSA/Defs.lean`, `StationaryHarmonic/Homogenization/Defs.lean`,
`StationaryHarmonic/Homogenization/Edges.lean` (for `allEdgesIn`),
`StationaryHarmonic/Lattice/Defs.lean`, `StationaryHarmonic/Lattice/PlanarReduction.lean` and
`StationaryHarmonic/Lattice/PlanarMultigraph.lean`, in their namespaces, so that the comparator
checks them against the library's declarations of the same names. Only Mathlib is imported. Each
theorem has one intentional `sorry`, its proof; `Solution.lean` proves the same statements from the
library.
-/

noncomputable section

open Finset MeasureTheory

namespace StationaryHarmonic

/-- The lattice `ℤ^d`. -/
abbrev Pt (d : ℕ) := Fin d → ℤ

/-- The box `Q_n = [-n, n]^d ∩ ℤ^d`. -/
def cube (d n : ℕ) : Finset (Pt d) :=
  Fintype.piFinset fun _ => Finset.Icc (-(n : ℤ)) n

/-- The coordinate vector `e_j`. -/
def unitVec {d : ℕ} (j : Fin d) : Pt d := Pi.single j 1

/-- A `ℤ^d`-periodic network whose vertex orbits are indexed by `ι`: `c i j b` is the total
conductance between `(0, i)` and `(b, j)`, hence between `(x, i)` and `(x + b, j)`. -/
structure Network (d : ℕ) (ι : Type) where
  /-- The conductance between `(0, i)` and `(b, j)`. -/
  c : ι → ι → Pt d → ℝ
  /-- A range: every neighbour of `(x, i)` has the form `(x + b, j)` with `b ∈ Q_R`. -/
  R : ℕ
  nonneg : ∀ i j b, 0 ≤ c i j b
  /-- The graph is undirected: the edge from `(0, i)` to `(b, j)` is the edge from `(0, j)` to
  `(-b, i)`, translated. -/
  symm : ∀ i j b, c i j b = c j i (-b)
  finiteRange : ∀ i j b, c i j b ≠ 0 → b ∈ cube d R

namespace Network

variable {d : ℕ} {ι : Type} (G : Network d ι)

/-- Adjacency: positive conductance. -/
def Adj (u v : Pt d × ι) : Prop := 0 < G.c u.2 v.2 (v.1 - u.1)

/-- The network is connected. -/
def Connected : Prop := ∀ u v, Relation.ReflTransGen G.Adj u v

/-- The weighted Laplacian `Σ_w c(v, w) (h(w) - h(v))`. -/
def lap [Fintype ι] (h : Pt d × ι → ℝ) (v : Pt d × ι) : ℝ :=
  ∑ j, ∑ b ∈ cube d G.R, G.c v.2 j b * (h (v.1 + b, j) - h v)

end Network

end StationaryHarmonic

namespace StationaryHarmonic.Network

variable {d : ℕ} {ι : Type} [Fintype ι] (G : Network d ι)

/-- `c(v) = Σ_w c(v, w)` for `v = (x, i)`; it depends only on the orbit `i`. -/
def weight (i : ι) : ℝ := ∑ j, ∑ b ∈ cube d G.R, G.c i j b

/-- The Laplacian of the paper, `Δu(v) = c(v)⁻¹ Σ_w c(v, w) (u(w) - u(v))`. -/
def normLap (u : Pt d × ι → ℝ) (v : Pt d × ι) : ℝ := (G.weight v.2)⁻¹ * G.lap u v

end StationaryHarmonic.Network

namespace StationaryHarmonic

/-- Finitely supported translation-invariant operators on functions `ℤ^d → ℝ`: the group algebra
`ℝ[ℤ^d]`, in which `single b s` stands for `s T^b`, where `T^b f (x) = f (x + b)`. -/
abbrev Op (d : ℕ) := AddMonoidAlgebra ℝ (Pt d)

namespace Op

variable {d : ℕ}

/-- The action `(S f)(x) = Σ_b S_b f(x + b)`. -/
def apply (S : Op d) (f : Pt d → ℝ) (x : Pt d) : ℝ :=
  ∑ b ∈ S.coeff.support, S.coeff b * f (x + b)

/-- The complex symbol `θ ↦ Σ_b S_b e^{i b·θ}`. -/
def csymbol (S : Op d) (θ : Fin d → ℝ) : ℂ :=
  ∑ b ∈ S.coeff.support,
    (S.coeff b : ℂ) * Complex.exp (Complex.I * ((∑ k, (b k : ℝ) * θ k : ℝ) : ℂ))

end Op

end StationaryHarmonic

namespace StationaryHarmonic.LSA

variable {d : ℕ}

/-- The discrete Laplacian of `ℤ^d`, `Δu(x) = (2d)⁻¹ Σ_{|y - x| = 1} (u(y) - u(x))`. -/
def discreteLaplacian (u : Pt d → ℝ) (x : Pt d) : ℝ :=
  (2 * (d : ℝ))⁻¹ * ∑ j : Fin d, ((u (x + unitVec j) - u x) + (u (x - unitVec j) - u x))

end StationaryHarmonic.LSA

namespace StationaryHarmonic.Homogenization

open LSA

variable {d : ℕ}

/-- Condition (1.1) on the edge `{x, x + e_j}`: `u(x) u(x + e_j) < 0` and
`|u(x)|, |u(x + e_j)| ≥ 1`. -/
def SignPair (u : Pt d → ℝ) (j : Fin d) (x : Pt d) : Prop :=
  u x * u (x + unitVec j) < 0 ∧ 1 ≤ |u x| ∧ 1 ≤ |u (x + unitVec j)|

/-- The nearest-neighbour edges `{x, x + e_j} ⊂ Q`, in every direction `e_j`, each represented by
the pair `(x, j)` of its lower endpoint and its direction. -/
def allEdgesIn (Q : Finset (Pt d)) : Finset (Pt d × Fin d) :=
  (Q ×ˢ Finset.univ).filter fun e => e.1 + unitVec e.2 ∈ Q

/-- The edges `{x, x + e_j} ⊂ Q` in direction `e_j`, each represented by its lower endpoint `x`. -/
def edgesIn (Q : Finset (Pt d)) (j : Fin d) : Finset (Pt d) := Q.filter fun x => x + unitVec j ∈ Q

open Classical in
/-- At least a fraction `κ` of the elements of the finite set `Q` satisfy `P`:
`κ |Q| ≤ |{x ∈ Q : P x}|`. -/
def AtLeastFraction {α : Type*} (Q : Finset α) (P : α → Prop) (κ : ℝ) : Prop :=
  κ * (Q.card : ℝ) ≤ ((Q.filter P).card : ℝ)

/-- The weighted Laplacian `Σ_{y ∼ x} c(x, y) (u(y) - u(x))`; `c x j` is the conductance of the
edge `{x, x + e_j}`. -/
def condLap (c : Pt d → Fin d → ℝ) (u : Pt d → ℝ) (x : Pt d) : ℝ :=
  ∑ j, (c x j * (u (x + unitVec j) - u x) + c (x - unitVec j) j * (u (x - unitVec j) - u x))

/-- `u` is `c`-harmonic: `Σ_{y ∼ x} c(x, y) (u(y) - u(x)) = 0` for every `x`. -/
def CHarmonic (c : Pt d → Fin d → ℝ) (u : Pt d → ℝ) : Prop := ∀ x, condLap c u x = 0

/-- The translate `x ↦ f(x + z)`. -/
def shiftF (z : Pt d) (f : Pt d → ℝ) : Pt d → ℝ := fun x => f (x + z)

/-- The translate `(x, j) ↦ c(x + z, j)` of conductances. -/
def shiftC (z : Pt d) (c : Pt d → Fin d → ℝ) : Pt d → Fin d → ℝ := fun x j => c (x + z) j

/-- Conductances with `Λ⁻¹ ≤ c ≤ Λ` on every edge. -/
def CondBounds (Λ : ℝ) (c : Pt d → Fin d → ℝ) : Prop := ∀ x j, Λ⁻¹ ≤ c x j ∧ c x j ≤ Λ

end StationaryHarmonic.Homogenization

namespace StationaryHarmonic.Lattice

/-- The coordinate plane `ℝ²`. -/
abbrev Plane := Fin 2 → ℝ

/-- A plane embedding of a simple graph: the vertices are distinct points; each edge is a simple arc
between its endpoints, the same set of points in both directions; an arc contains no other vertex;
and the arcs of two distinct edges meet only at common endpoints. -/
structure PlaneEmbedding {V : Type*} (G : SimpleGraph V) where
  /-- The position of a vertex. -/
  pos : V → Plane
  pos_injective : Function.Injective pos
  /-- The arc of an edge. -/
  edge : ∀ {x y}, G.Adj x y → Path (pos x) (pos y)
  edge_injective : ∀ {x y} (h : G.Adj x y), Function.Injective (edge h)
  edge_symm : ∀ {x y} (h : G.Adj x y), Set.range (edge h) = Set.range (edge h.symm)
  vertex_on_edge : ∀ {x y} (h : G.Adj x y) z, pos z ∈ Set.range (edge h) → z = x ∨ z = y
  edge_inter : ∀ {x y u v} (h : G.Adj x y) (k : G.Adj u v),
    ¬ ((x = u ∧ y = v) ∨ (x = v ∧ y = u)) →
    Set.range (edge h) ∩ Set.range (edge k) ⊆ ({pos x, pos y} : Set Plane) ∩ {pos u, pos v}

/-- `G` is planar: it has a plane embedding. -/
def Planar {V : Type*} (G : SimpleGraph V) : Prop := Nonempty (PlaneEmbedding G)

/-- `τ` is an action of `ℤ²` on the vertices of `G` by graph automorphisms with finitely many
orbits. -/
structure IsPeriodicAction {V : Type*} (G : SimpleGraph V) (τ : Pt 2 → V → V) : Prop where
  zero : ∀ v, τ 0 v = v
  add : ∀ z z' v, τ (z + z') v = τ z (τ z' v)
  adj : ∀ z v w, G.Adj (τ z v) (τ z w) ↔ G.Adj v w
  finite_orbits : ∃ F : Finset V, ∀ v, ∃ z, ∃ f ∈ F, v = τ z f

/-- A plane embedding of `G` invariant under the lattice of translations `ℤa + ℤb` (`a, b` linearly
independent), acting as `τ`: `τ_z` moves every vertex, and the arc of every edge, by `z₁a + z₂b`. -/
structure PeriodicPlaneEmbedding {V : Type*} (G : SimpleGraph V) (τ : Pt 2 → V → V)
    extends PlaneEmbedding G where
  /-- The first period. -/
  a : Plane
  /-- The second period. -/
  b : Plane
  indep : LinearIndependent ℝ ![a, b]
  pos_shift : ∀ z v, pos (τ z v) = pos v + ((z 0 : ℝ) • a + (z 1 : ℝ) • b)
  edge_shift : ∀ z x y (h : G.Adj x y) (h' : G.Adj (τ z x) (τ z y)),
    Set.range (edge h') = (fun p => p + ((z 0 : ℝ) • a + (z 1 : ℝ) • b)) '' Set.range (edge h)

/-- `h` is harmonic on the locally finite graph `G` for the conductances `c`:
`Σ_{w ∼ v} c(v, w) (h(w) - h(v)) = 0` for every vertex `v`. -/
def GraphHarmonic {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] (c : V → V → ℝ) (h : V → ℝ) :
    Prop :=
  ∀ v, ∑ w ∈ G.neighborFinset v, c v w * (h w - h v) = 0

/-- Symmetric conductances in `[Λ⁻¹, Λ]` on the edges of `G`. -/
def GraphCondBounds {V : Type*} (G : SimpleGraph V) (Λ : ℝ) (c : V → V → ℝ) : Prop :=
  ∀ v w, G.Adj v w → c v w = c w v ∧ Λ⁻¹ ≤ c v w ∧ c v w ≤ Λ

/-- The nonzero steps `±s`, `s ∈ S`, of the Cayley graph of `ℤ²` with generating set `S`. -/
def cayleySteps (S : Finset (Pt 2)) : Finset (Pt 2) := (S ∪ S.image Neg.neg).erase 0

/-- The Cayley graph `Cay(ℤ², S)` as a simple graph: `x ∼ y` if `x ≠ y` and `y - x = ±s` with
`s ∈ S`. -/
def cayleyGraph (S : Finset (Pt 2)) : SimpleGraph (Pt 2) :=
  SimpleGraph.fromRel fun x y => y - x ∈ cayleySteps S

/-- `h` is harmonic on `Cay(ℤ², S)` for the conductances `c` (`c x y` on the edge `{x, y}`). -/
def CayleyHarmonic (S : Finset (Pt 2)) (c : Pt 2 → Pt 2 → ℝ) (h : Pt 2 → ℝ) : Prop :=
  ∀ x, ∑ s ∈ cayleySteps S, c x (x + s) * (h (x + s) - h x) = 0

/-- A multigraph with vertices `V` and edges `E`: the edge `e` joins `src e` and `tgt e`. Loops
(`src e = tgt e`) and several edges between the same two vertices are allowed. The graph is
undirected: the order of the two endpoints of an edge is only a labelling. -/
structure Multigraph (V E : Type*) where
  /-- One endpoint of an edge. -/
  src : E → V
  /-- The other endpoint of an edge. -/
  tgt : E → V

namespace Multigraph

variable {V E : Type*} (M : Multigraph V E)

/-- The simple graph underlying `M`: `v ∼ w` if `v ≠ w` and some edge joins `v` and `w`. -/
def graph : SimpleGraph V := SimpleGraph.fromRel fun v w => ∃ e, M.src e = v ∧ M.tgt e = w

/-- `M` is locally finite: every vertex is an endpoint of finitely many edges. -/
def LocallyFinite : Prop := ∀ v, {e | M.src e = v ∨ M.tgt e = v}.Finite

/-- `h` is harmonic on `M` for the conductances `c` of the edges: at every vertex `v`, the sum over
the edges `e` at `v` of `c(e) (h(w) - h(v))`, where `w` is the other endpoint of `e`, is `0`. A loop
at `v` appears in both sums, with the term `0`. -/
def Harmonic (c : E → ℝ) (h : V → ℝ) : Prop :=
  ∀ v, (∑ᶠ e ∈ {e | M.src e = v}, c e * (h (M.tgt e) - h v)) +
    ∑ᶠ e ∈ {e | M.tgt e = v}, c e * (h (M.src e) - h v) = 0

/-- The total conductance `a(v, w)` of the edges between `v` and `w`: the sum of `c e` over the
edges `e` whose endpoints are `v` and `w`. -/
def totalCond (c : E → ℝ) (v w : V) : ℝ := ∑ᶠ e ∈ {e | s(M.src e, M.tgt e) = s(v, w)}, c e

/-- A plane embedding of `M`: the vertices are distinct points, and the edge `e` is a path from
the point of `src e` to the point of `tgt e`. The path of an edge that is not a loop is a simple arc
that contains no other vertex, and the arcs of two distinct edges that are not loops meet only at
common endpoints. Loops are not constrained. -/
structure PlaneEmbedding where
  /-- The position of a vertex. -/
  pos : V → Plane
  pos_injective : Function.Injective pos
  /-- The path of an edge. -/
  arc : ∀ e, Path (pos (M.src e)) (pos (M.tgt e))
  arc_injective : ∀ e, M.src e ≠ M.tgt e → Function.Injective (arc e)
  vertex_on_arc : ∀ e v, M.src e ≠ M.tgt e → pos v ∈ Set.range (arc e) →
    v = M.src e ∨ v = M.tgt e
  arc_inter : ∀ e e', e ≠ e' → M.src e ≠ M.tgt e → M.src e' ≠ M.tgt e' →
    Set.range (arc e) ∩ Set.range (arc e') ⊆
      ({pos (M.src e), pos (M.tgt e)} : Set Plane) ∩ {pos (M.src e'), pos (M.tgt e')}

/-- A plane embedding of `M` invariant under the lattice of translations `ℤa + ℤb` (`a, b` linearly
independent): the translation by `z₁a + z₂b` maps the vertex `v` to the vertex `τ z v`, and the edge
`e`, with its endpoints and its arc, to the edge `σ z e`. -/
structure PeriodicPlaneEmbedding (τ : Pt 2 → V → V) (σ : Pt 2 → E → E)
    extends M.PlaneEmbedding where
  /-- The first period. -/
  a : Plane
  /-- The second period. -/
  b : Plane
  indep : LinearIndependent ℝ ![a, b]
  pos_shift : ∀ z v, pos (τ z v) = pos v + ((z 0 : ℝ) • a + (z 1 : ℝ) • b)
  ends_shift : ∀ z e, s(M.src (σ z e), M.tgt (σ z e)) = s(τ z (M.src e), τ z (M.tgt e))
  arc_shift : ∀ z e, Set.range (arc (σ z e)) =
    (fun p => p + ((z 0 : ℝ) • a + (z 1 : ℝ) • b)) '' Set.range (arc e)

end Multigraph

end StationaryHarmonic.Lattice

namespace StationaryHarmonicAudit.Paper

open StationaryHarmonic StationaryHarmonic.LSA StationaryHarmonic.Homogenization StationaryHarmonic.Lattice

/-- Theorem 1.1. -/
theorem theorem_1_1 {d : ℕ} (hd : 1 ≤ d) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (h : Ω → Pt d → ℝ) (hmeas : ∀ x, Measurable fun ω => h ω x)
    (hstat : ∀ y : Pt d, P.map (fun ω x => h ω (x + y)) = P.map h)
    (hharm : ∀ᵐ ω ∂P, ∀ x, discreteLaplacian (h ω) x = 0) :
    ∀ᵐ ω ∂P, ∀ x, h ω x = h ω 0 := by
  sorry

/-- Theorem 1.2. -/
theorem theorem_1_2 {d : ℕ} (hd : 1 ≤ d) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ b : ℝ, 0 < b ∧ ∀ p : ℝ, 0 < p → p ≤ 1 →
      ∃ κ : ℝ, 0 < κ ∧ ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
        ∀ u : Pt d → ℝ, (∀ x, discreteLaplacian u x = 0) →
          AtLeastFraction (allEdgesIn (cube d ⌊ρ * N⌋₊)) (fun e => SignPair u e.2 e.1) p →
          AtLeastFraction (cube d ⌊3 * N⌋₊) (fun x => Real.exp (b * p * N) < |u x|) κ := by
  sorry

/-- Theorem 1.3. -/
theorem theorem_1_3 {d : ℕ} (hd : 1 ≤ d) {ι : Type} [Fintype ι] (G : Network d ι)
    (hG : G.Connected) (o : Pt d × ι) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ b : ℝ, 0 < b ∧ ∀ p : ℝ, 0 < p → p ≤ 1 →
      ∃ κ : ℝ, 0 < κ ∧ ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
        ∀ u : Pt d × ι → ℝ, (∀ v, G.normLap u v = 0) →
          AtLeastFraction (allEdgesIn (cube d ⌊ρ * N⌋₊))
            (fun e => SignPair (fun x => u (o.1 + x, o.2)) e.2 e.1) p →
          AtLeastFraction (cube d ⌊3 * N⌋₊) (fun x => Real.exp (b * p * N) < |u (o.1 + x, o.2)|)
            κ := by
  sorry

/-- Corollary 1.4. -/
theorem corollary_1_4 {d : ℕ} (hd : 1 ≤ d) {ι : Type} [Fintype ι] [Nonempty ι] (G : Network d ι)
    (hG : G.Connected)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → Pt d × ι → ℝ) (hmeas : ∀ v, Measurable fun ω => h ω v)
    (hstat : ∀ a : Pt d, P.map (fun ω v => h ω (v.1 + a, v.2)) = P.map h)
    (hharm : ∀ᵐ ω ∂P, ∀ v, G.normLap (h ω) v = 0) :
    ∀ᵐ ω ∂P, ∀ v w, h ω v = h ω w := by
  sorry

/-- Theorem 1.5(a). -/
theorem theorem_1_5_a {Λ : ℝ} (hΛ : 1 ≤ Λ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (c : Ω → Pt 2 → Fin 2 → ℝ) (hcm : ∀ x j, Measurable fun ω => c ω x j)
    (h : Ω → Pt 2 → ℝ) (hmeas : ∀ x, Measurable fun ω => h ω x)
    (hstat : ∀ y : Pt 2, P.map (fun ω x => h ω (x + y)) = P.map h)
    (hch : ∀ᵐ ω ∂P, CondBounds Λ (c ω) ∧ CHarmonic (c ω) (h ω)) :
    ∀ᵐ ω ∂P, ∀ x, h ω x = h ω 0 := by
  sorry

/-- Theorem 1.6. -/
theorem theorem_1_6 {d : ℕ} (hd : 3 ≤ d) {Λ : ℝ} (hΛ : 1 < Λ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (c : Ω → Pt d → Fin d → ℝ) (h : Ω → Pt d → ℝ),
      (∀ x j, Measurable fun ω => c ω x j) ∧ (∀ x, Measurable fun ω => h ω x) ∧
      (∀ z : Pt d, P.map (fun ω => (shiftC z (c ω), shiftF z (h ω))) =
        P.map (fun ω => (c ω, h ω))) ∧
      (∀ ω x j, Λ⁻¹ < c ω x j ∧ c ω x j < Λ) ∧ (∀ᵐ ω ∂P, CHarmonic (c ω) (h ω)) ∧
      ∀ᵐ ω ∂P, ∃ x, h ω x ≠ h ω 0 := by
  sorry

/-- Theorem 1.5(b), first example: the lower bound
on the conductances cannot be removed. There are random conductances `0 < c ≤ 1` and a random
function `h` on `ℤ²`, jointly stationary, with `h` almost surely `c`-harmonic and not constant. -/
theorem theorem_1_5_b_le_one :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (c : Ω → Pt 2 → Fin 2 → ℝ) (h : Ω → Pt 2 → ℝ),
      (∀ x j, Measurable fun ω => c ω x j) ∧ (∀ x, Measurable fun ω => h ω x) ∧
      (∀ z : Pt 2, P.map (fun ω => (shiftC z (c ω), shiftF z (h ω))) =
        P.map (fun ω => (c ω, h ω))) ∧
      (∀ ω x j, 0 < c ω x j ∧ c ω x j ≤ 1) ∧ (∀ᵐ ω ∂P, CHarmonic (c ω) (h ω)) ∧
      ∀ᵐ ω ∂P, ∃ x, h ω x ≠ h ω 0 := by
  sorry

/-- Theorem 1.5(b), second example: the upper
bound on the conductances cannot be removed. There are random conductances `c ≥ 1` and a random
function `h` on `ℤ²` with values in `(-1/2, 1/2)`, jointly stationary, with `h` almost surely
`c`-harmonic and not constant. -/
theorem theorem_1_5_b_one_le :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (c : Ω → Pt 2 → Fin 2 → ℝ) (h : Ω → Pt 2 → ℝ),
      (∀ x j, Measurable fun ω => c ω x j) ∧ (∀ x, Measurable fun ω => h ω x) ∧
      (∀ z : Pt 2, P.map (fun ω => (shiftC z (c ω), shiftF z (h ω))) =
        P.map (fun ω => (c ω, h ω))) ∧
      (∀ ω x j, 1 ≤ c ω x j) ∧ (∀ ω x, |h ω x| < 1 / 2) ∧
      (∀ᵐ ω ∂P, CHarmonic (c ω) (h ω)) ∧ ∀ᵐ ω ∂P, ∃ x, h ω x ≠ h ω 0 := by
  sorry

/-- Extension: Theorem 1.5 holds on every connected, locally finite planar graph that is invariant
under a lattice of translations isomorphic to `ℤ²`, with finitely many vertex orbits. -/
theorem theorem_1_5_planar {V : Type} (G : SimpleGraph V) [hlf : G.LocallyFinite]
    (hconn : G.Connected) (τ : Pt 2 → V → V) (hτ : IsPeriodicAction G τ)
    (hpl : Nonempty (PeriodicPlaneEmbedding G τ))
    {Λ : ℝ} (hΛ : 1 ≤ Λ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (c : Ω → V → V → ℝ) (hcm : ∀ v w, Measurable fun ω => c ω v w)
    (h : Ω → V → ℝ) (hmeas : ∀ v, Measurable fun ω => h ω v)
    (hstat : ∀ z : Pt 2, P.map (fun ω v => h ω (τ z v)) = P.map h)
    (hch : ∀ᵐ ω ∂P, GraphCondBounds G Λ (c ω) ∧ GraphHarmonic G (c ω) (h ω)) :
    ∀ᵐ ω ∂P, ∀ v w, h ω v = h ω w := by
  sorry

/-- Extension: Theorem 1.5 holds on every connected, locally finite planar multigraph (loops and
multiple edges allowed, a conductance in `[Λ⁻¹, Λ]` on each edge) that is invariant under a lattice
of translations isomorphic to `ℤ²`, with finitely many vertex orbits. -/
theorem theorem_1_5_planar_multigraph {V : Type} {E : Type*} (M : Multigraph V E)
    (hlf : M.LocallyFinite) (hconn : M.graph.Connected) (τ : Pt 2 → V → V) (σ : Pt 2 → E → E)
    (hfin : ∃ F : Finset V, ∀ v, ∃ z, ∃ f ∈ F, v = τ z f)
    (hpl : Nonempty (M.PeriodicPlaneEmbedding τ σ))
    {Λ : ℝ} (hΛ : 1 ≤ Λ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (c : Ω → E → ℝ) (hcm : ∀ e, Measurable fun ω => c ω e)
    (h : Ω → V → ℝ) (hmeas : ∀ v, Measurable fun ω => h ω v)
    (hstat : ∀ z : Pt 2, P.map (fun ω v => h ω (τ z v)) = P.map h)
    (hch : ∀ᵐ ω ∂P, (∀ e, Λ⁻¹ ≤ c ω e ∧ c ω e ≤ Λ) ∧ M.Harmonic (c ω) (h ω)) :
    ∀ᵐ ω ∂P, ∀ v w, h ω v = h ω w := by
  sorry

/-- Extension: Theorem 1.5 holds on every connected, locally finite planar multigraph (loops and
multiple edges allowed) that is invariant under a lattice of translations isomorphic to `ℤ²`, with
finitely many vertex orbits, when the total conductance `a(v, w)` of the edges between any two
distinct vertices joined by an edge lies in `[Λ⁻¹, Λ]`; no condition on a single edge. -/
theorem theorem_1_5_planar_multigraph_total {V : Type} {E : Type*} (M : Multigraph V E)
    (hlf : M.LocallyFinite) (hconn : M.graph.Connected) (τ : Pt 2 → V → V) (σ : Pt 2 → E → E)
    (hfin : ∃ F : Finset V, ∀ v, ∃ z, ∃ f ∈ F, v = τ z f)
    (hpl : Nonempty (M.PeriodicPlaneEmbedding τ σ))
    {Λ : ℝ} (hΛ : 1 ≤ Λ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (c : Ω → E → ℝ) (hcm : ∀ e, Measurable fun ω => c ω e)
    (h : Ω → V → ℝ) (hmeas : ∀ v, Measurable fun ω => h ω v)
    (hstat : ∀ z : Pt 2, P.map (fun ω v => h ω (τ z v)) = P.map h)
    (hch : ∀ᵐ ω ∂P, (∀ v w, v ≠ w → (∃ e, s(M.src e, M.tgt e) = s(v, w)) →
        Λ⁻¹ ≤ M.totalCond (c ω) v w ∧ M.totalCond (c ω) v w ≤ Λ) ∧ M.Harmonic (c ω) (h ω)) :
    ∀ᵐ ω ∂P, ∀ v w, h ω v = h ω w := by
  sorry

/-- Extension: Theorem 1.5 fails on every nonplanar Cayley graph of `ℤ²` with a finite generating
set, for some `λ`. -/
theorem theorem_1_5_fails_nonplanar (S : Finset (Pt 2))
    (hgen : AddSubgroup.closure (S : Set (Pt 2)) = ⊤) (hnp : ¬ Planar (cayleyGraph S)) :
    ∃ Λ : ℝ, 1 < Λ ∧ ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (c : Ω → Pt 2 → Pt 2 → ℝ) (h : Ω → Pt 2 → ℝ),
      (∀ x y, Measurable fun ω => c ω x y) ∧ (∀ x, Measurable fun ω => h ω x) ∧
      (∀ z : Pt 2, P.map (fun ω => ((fun x y => c ω (x + z) (y + z)), shiftF z (h ω))) =
        P.map (fun ω => (c ω, h ω))) ∧
      (∀ ω, GraphCondBounds (cayleyGraph S) Λ (c ω)) ∧
      (∀ᵐ ω ∂P, CayleyHarmonic S (c ω) (h ω)) ∧ ∀ᵐ ω ∂P, ∃ x, h ω x ≠ h ω 0 := by
  sorry

/-- Extension: every stationary solution of `Sh = 0` is constant iff the symbol of `S` has no zero
on the unit torus other than `(1, …, 1)`. -/
theorem symbol_criterion {d : ℕ} (hd : 1 ≤ d) (S : Op d) :
    (∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (h : Ω → Pt d → ℝ), (∀ x, Measurable fun ω => h ω x) →
        (∀ y : Pt d, P.map (fun ω x => h ω (x + y)) = P.map h) →
        (∀ᵐ ω ∂P, ∀ x, S.apply (h ω) x = 0) → ∀ᵐ ω ∂P, ∀ x, h ω x = h ω 0) ↔
      ∀ θ : Fin d → ℝ, S.csymbol θ = 0 → ∀ j, Complex.exp ((θ j : ℂ) * Complex.I) = 1 := by
  sorry

/-- Extension: Theorem 1.1 for powers of the Laplacian. -/
theorem theorem_1_1_laplacian_powers {d : ℕ} (hd : 1 ≤ d) (s : ℕ) (hs : 1 ≤ s) {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Pt d → ℝ)
    (hmeas : ∀ x, Measurable fun ω => h ω x)
    (hstat : ∀ y : Pt d, P.map (fun ω x => h ω (x + y)) = P.map h)
    (hharm : ∀ᵐ ω ∂P, ∀ x, (discreteLaplacian)^[s] (h ω) x = 0) :
    ∀ᵐ ω ∂P, ∀ x, h ω x = h ω 0 := by
  sorry

/-- Extension: Theorem 1.2 for powers of the Laplacian (`ρ`, `b` and `κ` do not depend on `s`). -/
theorem theorem_1_2_laplacian_powers {d : ℕ} (hd : 1 ≤ d) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ b : ℝ, 0 < b ∧ ∀ p : ℝ, 0 < p → p ≤ 1 →
      ∃ κ : ℝ, 0 < κ ∧ ∀ s : ℕ, 1 ≤ s → ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
        ∀ u : Pt d → ℝ, (∀ x, (discreteLaplacian)^[s] u x = 0) →
          AtLeastFraction (allEdgesIn (cube d ⌊ρ * N⌋₊)) (fun e => SignPair u e.2 e.1) p →
          AtLeastFraction (cube d ⌊3 * N⌋₊) (fun x => Real.exp (b * p * N) < |u x|) κ := by
  sorry

/-- Extension: Theorem 1.5 in every dimension for positive deterministic conductances, not
necessarily periodic. -/
theorem theorem_1_5_deterministic {d : ℕ} (hd : 1 ≤ d) (c : Pt d → Fin d → ℝ)
    (hc : ∀ x j, 0 < c x j) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (h : Ω → Pt d → ℝ) (hmeas : ∀ x, Measurable fun ω => h ω x)
    (hstat : ∀ y : Pt d, P.map (fun ω x => h ω (x + y)) = P.map h)
    (hharm : ∀ᵐ ω ∂P, CHarmonic c (h ω)) :
    ∀ᵐ ω ∂P, ∀ x, h ω x = h ω 0 := by
  sorry

/-- Extension: Theorem 1.5 in every dimension for positive random conductances independent of
`h`. -/
theorem theorem_1_5_independent {d : ℕ} (hd : 1 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (c : Ω → Pt d → Fin d → ℝ)
    (hcm : ∀ x j, Measurable fun ω => c ω x j) (hc : ∀ ω x j, 0 < c ω x j) (h : Ω → Pt d → ℝ)
    (hmeas : ∀ x, Measurable fun ω => h ω x) (hindep : ProbabilityTheory.IndepFun c h P)
    (hstat : ∀ y : Pt d, P.map (fun ω x => h ω (x + y)) = P.map h)
    (hharm : ∀ᵐ ω ∂P, CHarmonic (c ω) (h ω)) :
    ∀ᵐ ω ∂P, ∀ x, h ω x = h ω 0 := by
  sorry

end StationaryHarmonicAudit.Paper
