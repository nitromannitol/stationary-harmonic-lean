import StationaryHarmonic.Lattice.PlanarReduction

/-!
# Formalization, first extension, for multigraphs

Paper: Section 1.6 (`s.formalization`), first extension: "Theorem 1.5(a) holds on every connected,
locally finite planar graph that is invariant under a lattice of translations isomorphic to `ℤ²`,
with finitely many vertex orbits", with the convention of Section 1.2 (`s.periodic-results`): the
graph may have loops and multiple edges, each edge carries a conductance, and `a(v, w)` is the total
conductance of the edges between `v` and `w`.

`Lattice/PlanarReduction.lean` proves the extension for simple graphs
(`theorem_1_5_planar_embedded`). This file states it for multigraphs and reduces it to that case.

**The hypothesis.** `M` is a multigraph (`Multigraph`: the edge `e` joins `src e` and `tgt e`;
loops and parallel edges are allowed), locally finite (`Multigraph.LocallyFinite`), whose underlying
simple graph (`Multigraph.graph`) is connected. It has a plane embedding
(`Multigraph.PlaneEmbedding`: distinct points for the vertices, a simple arc for every edge that is
not a loop, containing no other vertex, and arcs of distinct edges meeting only at common endpoints;
loops are not constrained) that is invariant under the lattice of translations `ℤa + ℤb`
(`Multigraph.PeriodicPlaneEmbedding`): the translation by `z₁a + z₂b` maps the vertex `v` to `τ z v`
and the edge `e` to `σ z e`. Every vertex is `τ z f` for `f` in a finite set. The maps `τ z` and
`σ z` are not assumed to form an action of `ℤ²`: the proof uses only that the translations map
vertices to vertices and edges to edges (for `τ`, the action laws follow from the injectivity of the
embedding). Harmonicity (`Multigraph.Harmonic`) is the vanishing at every vertex of the sum over
the edges at it. The bound `λ⁻¹ ≤ a ≤ λ` of Theorem 1.5(a) is read in two ways: as a bound on the
conductance of every edge (`theorem_1_5_planar_multigraph`), or as a bound on the total conductance
`a(v, w)` (`Multigraph.totalCond`) between two distinct vertices joined by an edge, with no
condition on a single edge (`theorem_1_5_planar_multigraph_total`).

| Lean | Paper |
| --- | --- |
| `Multigraph`, `Multigraph.graph`, `Multigraph.LocallyFinite`, `Multigraph.Harmonic` | Section 1.2: a connected, locally finite graph with loops and multiple edges, and harmonicity for the conductances of its edges |
| `Multigraph.PlaneEmbedding`, `Multigraph.PeriodicPlaneEmbedding` | "planar graph that is invariant under a lattice of translations isomorphic to `ℤ²`" |
| `Multigraph.totalCond` | Section 1.2: the total conductance `a(v, w)` of the edges between `v` and `w` |
| `theorem_1_5_planar_multigraph_total` | **Section 1.6, first extension**, for multigraphs, with `λ⁻¹ ≤ a(v, w) ≤ λ` for the total conductances (from `theorem_1_5_planar_embedded`) |
| `theorem_1_5_planar_multigraph` | **Section 1.6, first extension**, for multigraphs, with a conductance in `[λ⁻¹, λ]` on each edge (from `theorem_1_5_planar_multigraph_total`) |

**Proof** (helpers in `StationaryHarmonic.Lattice.PlanarMultigraphAux`). For the totals, the
underlying simple graph `M.graph`, with the conductance `a(v, w)`, satisfies the hypotheses of
`theorem_1_5_planar_embedded`:

* `τ` is an action of `ℤ²` by automorphisms of `M.graph` (`isPeriodicAction`), because the embedding
  is injective on the vertices;
* `h` is `a`-harmonic (`harmonic_graph`): grouping the edges at `v` by their other endpoint, loops
  contribute `0`;
* the bounds on `a(v, w)` are those of `GraphCondBounds` (`graphCondBounds_of_total`);
* one edge is chosen in each orbit of the pairs of adjacent vertices, and the translates of its arc
  draw the edges of `M.graph` (`pick`, `toPeriodicPlaneEmbedding`).

For a conductance in `[λ⁻¹, λ]` on each edge, `a(v, w) ∈ [λ⁻¹, (K + 1)λ]` (`total_bounds`), where
`K` bounds the number of edges between two distinct vertices (`card_between_le`): `σ_{-z}` maps the
edges between `τ_z f` and `w` to the edges at `f`, which are finitely many for `f` in the finite
set, and injectively, since distinct edges that are not loops have distinct arcs
(`eq_of_shift_eq`).
-/

noncomputable section

open Finset MeasureTheory

namespace StationaryHarmonic.Lattice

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

namespace PlanarMultigraphAux

variable {V E : Type*} {M : Multigraph V E} {τ : Pt 2 → V → V} {σ : Pt 2 → E → E}

/-! ### The underlying simple graph -/

theorem graph_adj {v w : V} :
    M.graph.Adj v w ↔ v ≠ w ∧ ∃ e, s(M.src e, M.tgt e) = s(v, w) := by
  simp only [Multigraph.graph, SimpleGraph.fromRel_adj, Sym2.eq_iff]
  constructor
  · rintro ⟨hne, ⟨e, h1, h2⟩ | ⟨e, h1, h2⟩⟩
    · exact ⟨hne, e, Or.inl ⟨h1, h2⟩⟩
    · exact ⟨hne, e, Or.inr ⟨h1, h2⟩⟩
  · rintro ⟨hne, e, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact ⟨hne, Or.inl ⟨e, h1, h2⟩⟩
    · exact ⟨hne, Or.inr ⟨e, h1, h2⟩⟩

/-- An edge whose endpoints are two distinct vertices is not a loop. -/
theorem src_ne_tgt {e : E} {v w : V} (he : s(M.src e, M.tgt e) = s(v, w)) (hvw : v ≠ w) :
    M.src e ≠ M.tgt e := by
  intro h
  rw [h] at he
  rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hvw (h1.symm.trans h2)
  · exact hvw (h2.symm.trans h1)

theorem finite_neighborSet (hlf : M.LocallyFinite) (v : V) : (M.graph.neighborSet v).Finite := by
  classical
  refine ((hlf v).image fun e => if M.src e = v then M.tgt e else M.src e).subset ?_
  intro w hw
  obtain ⟨hne, e, he⟩ := graph_adj.mp hw
  rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨e, Or.inl h1, by simp [h1, h2]⟩
  · have : M.src e ≠ v := by rw [h1]; exact hne.symm
    exact ⟨e, Or.inr h2, by simp only [if_neg this]; exact h1⟩

/-- The underlying simple graph of a locally finite multigraph is locally finite. -/
abbrev lf (hlf : M.LocallyFinite) : M.graph.LocallyFinite :=
  fun v => (finite_neighborSet hlf v).fintype

/-! ### Total conductances -/

/-- The edges between `v` and `w`. -/
def between (M : Multigraph V E) (v w : V) : Set E := {e | s(M.src e, M.tgt e) = s(v, w)}

theorem between_subset (v w : V) : between M v w ⊆ {e | M.src e = v ∨ M.tgt e = v} := by
  intro e he
  rcases Sym2.eq_iff.mp he with ⟨h1, -⟩ | ⟨-, h2⟩
  · exact Or.inl h1
  · exact Or.inr h2

theorem finite_between (hlf : M.LocallyFinite) (v w : V) : (between M v w).Finite :=
  (hlf v).subset (between_subset v w)

theorem between_symm (v w : V) : between M v w = between M w v := by
  ext e
  exact ⟨fun h => h.trans Sym2.eq_swap, fun h => h.trans Sym2.eq_swap⟩

theorem totalCond_eq_sum (hlf : M.LocallyFinite) (c : E → ℝ) (v w : V) :
    M.totalCond c v w = ∑ e ∈ (finite_between hlf v w).toFinset, c e :=
  finsum_mem_eq_finite_toFinset_sum c (finite_between hlf v w)

theorem totalCond_symm (c : E → ℝ) (v w : V) : M.totalCond c v w = M.totalCond c w v := by
  show ∑ᶠ e ∈ between M v w, c e = ∑ᶠ e ∈ between M w v, c e
  rw [between_symm]

theorem measurable_totalCond {Ω : Type*} [MeasurableSpace Ω] (hlf : M.LocallyFinite)
    {c : Ω → E → ℝ} (hcm : ∀ e, Measurable fun ω => c ω e) (v w : V) :
    Measurable fun ω => M.totalCond (c ω) v w := by
  simp only [totalCond_eq_sum hlf]
  exact Finset.measurable_sum _ fun e _ => hcm e

/-- Bounds on the total conductances between distinct vertices joined by an edge are bounds on
the conductances of the underlying simple graph. -/
theorem graphCondBounds_of_total {Λ : ℝ} {c : E → ℝ}
    (hc : ∀ v w, v ≠ w → (∃ e, s(M.src e, M.tgt e) = s(v, w)) →
      Λ⁻¹ ≤ M.totalCond c v w ∧ M.totalCond c v w ≤ Λ) :
    GraphCondBounds M.graph Λ (M.totalCond c) := fun v w hvw => by
  obtain ⟨hne, he⟩ := graph_adj.mp hvw
  exact ⟨totalCond_symm c v w, hc v w hne he⟩

/-- Harmonicity on `M` is harmonicity on `M.graph` for the total conductances: group the edges at
`v` by their other endpoint; loops contribute `0`. -/
theorem harmonic_graph [M.graph.LocallyFinite] (hlf : M.LocallyFinite) {c : E → ℝ} {h : V → ℝ}
    (hh : M.Harmonic c h) : GraphHarmonic M.graph (M.totalCond c) h := by
  classical
  intro v
  have hA : {e | M.src e = v}.Finite := (hlf v).subset fun e he => Or.inl he
  have hB : {e | M.tgt e = v}.Finite := (hlf v).subset fun e he => Or.inr he
  have hvN : v ∉ M.graph.neighborFinset v := by simp
  have hcond : ∀ w ∈ M.graph.neighborFinset v, M.totalCond c v w =
      (∑ e ∈ hA.toFinset with M.tgt e = w, c e) + ∑ e ∈ hB.toFinset with M.src e = w, c e := by
    intro w hw
    have hvw : v ≠ w := ((M.graph.mem_neighborFinset v w).mp hw).ne
    rw [totalCond_eq_sum hlf, ← Finset.sum_union]
    · congr 1
      ext e
      simp only [Set.Finite.mem_toFinset, Finset.mem_union, Finset.mem_filter, between,
        Set.mem_setOf_eq, Sym2.eq_iff]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨h2, h1⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨h2, h1⟩
    · rw [Finset.disjoint_left]
      intro e he he'
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_setOf_eq] at he he'
      exact hvw (he.1.symm.trans he'.2)
  have hadj : ∀ e, M.src e = v → M.tgt e ≠ v → M.tgt e ∈ M.graph.neighborFinset v := by
    intro e h1 h2
    rw [SimpleGraph.mem_neighborFinset]
    exact graph_adj.mpr ⟨fun h' => h2 h'.symm, e, by rw [h1]⟩
  have hadj' : ∀ e, M.tgt e = v → M.src e ≠ v → M.src e ∈ M.graph.neighborFinset v := by
    intro e h1 h2
    rw [SimpleGraph.mem_neighborFinset]
    exact graph_adj.mpr ⟨fun h' => h2 h'.symm, e, by rw [h1, Sym2.eq_swap]⟩
  have hmapA : ∀ e ∈ hA.toFinset, M.tgt e ∈ insert v (M.graph.neighborFinset v) := by
    intro e he
    rw [Set.Finite.mem_toFinset] at he
    by_cases ht : M.tgt e = v
    · rw [ht]; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (hadj e he ht)
  have hmapB : ∀ e ∈ hB.toFinset, M.src e ∈ insert v (M.graph.neighborFinset v) := by
    intro e he
    rw [Set.Finite.mem_toFinset] at he
    by_cases hs : M.src e = v
    · rw [hs]; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (hadj' e he hs)
  have hsplitA : ∑ e ∈ hA.toFinset, c e * (h (M.tgt e) - h v) =
      ∑ w ∈ M.graph.neighborFinset v, (∑ e ∈ hA.toFinset with M.tgt e = w, c e) * (h w - h v) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmapA, Finset.sum_insert hvN,
      Finset.sum_eq_zero (s := {e ∈ hA.toFinset | M.tgt e = v})
        fun e he => by rw [(Finset.mem_filter.mp he).2, sub_self, mul_zero], zero_add]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun e he => by rw [(Finset.mem_filter.mp he).2]
  have hsplitB : ∑ e ∈ hB.toFinset, c e * (h (M.src e) - h v) =
      ∑ w ∈ M.graph.neighborFinset v, (∑ e ∈ hB.toFinset with M.src e = w, c e) * (h w - h v) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmapB, Finset.sum_insert hvN,
      Finset.sum_eq_zero (s := {e ∈ hB.toFinset | M.src e = v})
        fun e he => by rw [(Finset.mem_filter.mp he).2, sub_self, mul_zero], zero_add]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun e he => by rw [(Finset.mem_filter.mp he).2]
  have H := hh v
  rw [finsum_mem_eq_finite_toFinset_sum _ hA, finsum_mem_eq_finite_toFinset_sum _ hB, hsplitA,
    hsplitB, ← Finset.sum_add_distrib] at H
  rw [← H]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [hcond w hw]
  ring

/-! ### The translations -/

variable (P : M.PeriodicPlaneEmbedding τ σ)
include P

/-- The translation vector `z₁a + z₂b`. -/
def tv (z : Pt 2) : Plane := (z 0 : ℝ) • P.a + (z 1 : ℝ) • P.b

theorem tv_zero : tv P 0 = 0 := by simp [tv]

theorem tv_add (z z' : Pt 2) : tv P (z + z') = tv P z + tv P z' := by
  simp only [tv, Pi.add_apply, Int.cast_add, add_smul]
  abel

theorem pos_shift' (z : Pt 2) (v : V) : P.pos (τ z v) = P.pos v + tv P z := P.pos_shift z v

theorem tau_zero (v : V) : τ 0 v = v :=
  P.pos_injective (by rw [pos_shift', tv_zero, add_zero])

theorem tau_add (z z' : Pt 2) (v : V) : τ (z + z') v = τ z (τ z' v) :=
  P.pos_injective (by rw [pos_shift', pos_shift', pos_shift', tv_add]; abel)

theorem tau_injective (z : Pt 2) : Function.Injective (τ z) := fun v w hvw => by
  have := congrArg P.pos hvw
  rw [pos_shift', pos_shift', add_left_inj] at this
  exact P.pos_injective this

theorem tau_neg (z : Pt 2) (v : V) : τ (-z) (τ z v) = v := by
  rw [← tau_add P, neg_add_cancel, tau_zero P]

theorem ends_shift' (z : Pt 2) (e : E) :
    s(M.src (σ z e), M.tgt (σ z e)) = s(M.src e, M.tgt e).map (τ z) := by
  rw [P.ends_shift, Sym2.map_mk]

theorem map_tau_add (q : Sym2 V) (z z' : Pt 2) : q.map (τ (z + z')) = (q.map (τ z')).map (τ z) := by
  rw [Sym2.map_map]
  congr 1
  funext v
  exact tau_add P z z' v

theorem map_tau_neg (q : Sym2 V) (z : Pt 2) : (q.map (τ z)).map (τ (-z)) = q := by
  rw [← map_tau_add P, neg_add_cancel, show τ 0 = id from funext (tau_zero P), Sym2.map_id]
  rfl

theorem adj_shift (z : Pt 2) {v w : V} (h : M.graph.Adj v w) : M.graph.Adj (τ z v) (τ z w) := by
  obtain ⟨hne, e, he⟩ := graph_adj.mp h
  refine graph_adj.mpr ⟨fun h' => hne (tau_injective P z h'), σ z e, ?_⟩
  rw [ends_shift' P, he, Sym2.map_mk]

/-- `τ` is an action of `ℤ²` by automorphisms of the underlying simple graph. -/
theorem isPeriodicAction (hfin : ∃ F : Finset V, ∀ v, ∃ z, ∃ f ∈ F, v = τ z f) :
    IsPeriodicAction M.graph τ where
  zero := tau_zero P
  add := tau_add P
  adj z v w := ⟨fun h => by simpa only [tau_neg P] using adj_shift P (-z) h, adj_shift P z⟩
  finite_orbits := hfin

/-! ### The number of edges between two vertices -/

/-- Two distinct edges that are not loops are not mapped to the same edge: their arcs would be
translates of the same arc, hence equal, and the midpoint of the first would be an endpoint. -/
theorem eq_of_shift_eq {z : Pt 2} {e₁ e₂ : E} (h₁ : M.src e₁ ≠ M.tgt e₁)
    (h₂ : M.src e₂ ≠ M.tgt e₂) (h : σ z e₁ = σ z e₂) : e₁ = e₂ := by
  by_contra hne
  have hr : Set.range (P.arc e₁) = Set.range (P.arc e₂) := by
    have h1 := P.arc_shift z e₁
    have h2 := P.arc_shift z e₂
    rw [← h] at h2
    exact Set.image_injective.mpr (add_left_injective _) (h1.symm.trans h2)
  let t : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hq := P.arc_inter e₁ e₂ hne h₁ h₂ ⟨⟨t, rfl⟩, hr ▸ ⟨t, rfl⟩⟩
  simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
  have hinj := P.arc_injective e₁ h₁
  rcases hq.1 with hq | hq
  · have := congrArg Subtype.val (hinj (hq.trans (P.arc e₁).source.symm))
    norm_num [t] at this
  · have := congrArg Subtype.val (hinj (hq.trans (P.arc e₁).target.symm))
    norm_num [t] at this

/-- The number of edges between two distinct vertices is bounded uniformly. -/
theorem card_between_le (hlf : M.LocallyFinite) (F : Finset V)
    (hF : ∀ v, ∃ z, ∃ f ∈ F, v = τ z f) {v w : V} (hvw : v ≠ w) :
    (between M v w).ncard ≤ F.sup fun f => (hlf f).toFinset.card := by
  obtain ⟨z, f, hf, rfl⟩ := hF v
  calc (between M (τ z f) w).ncard ≤ {e | M.src e = f ∨ M.tgt e = f}.ncard := by
        refine Set.ncard_le_ncard_of_injOn (σ (-z)) ?_ ?_ (hlf f)
        · intro e he
          have h' := ends_shift' P (-z) e
          rw [show s(M.src e, M.tgt e) = s(τ z f, w) from he, Sym2.map_mk, tau_neg P] at h'
          exact between_subset (M := M) f _ h'
        · intro e₁ he₁ e₂ he₂ h
          exact eq_of_shift_eq P (src_ne_tgt he₁ hvw) (src_ne_tgt he₂ hvw) h
    _ = (hlf f).toFinset.card := Set.ncard_eq_toFinset_card _ (hlf f)
    _ ≤ _ := Finset.le_sup (f := fun f => (hlf f).toFinset.card) hf

omit P in
/-- With a conductance in `[λ⁻¹, λ]` on each edge, the total conductance between two distinct
vertices joined by an edge lies in `[λ⁻¹, (K + 1)λ]`. -/
theorem total_bounds (hlf : M.LocallyFinite) {Λ : ℝ} (hΛ : 1 ≤ Λ) {K : ℕ}
    (hK : ∀ v w, v ≠ w → (between M v w).ncard ≤ K) {c : E → ℝ}
    (hc : ∀ e, Λ⁻¹ ≤ c e ∧ c e ≤ Λ) (v w : V) (hne : v ≠ w)
    (hvw : ∃ e, s(M.src e, M.tgt e) = s(v, w)) :
    (Λ * (K + 1))⁻¹ ≤ M.totalCond c v w ∧ M.totalCond c v w ≤ Λ * (K + 1) := by
  obtain ⟨e₀, he₀⟩ := hvw
  have hfin := finite_between hlf v w
  have hsum := totalCond_eq_sum hlf c v w
  have hΛ0 : 0 < Λ := by linarith
  have hK0 : (0 : ℝ) ≤ K := K.cast_nonneg
  refine ⟨?_, ?_⟩
  · calc (Λ * (K + 1))⁻¹ ≤ Λ⁻¹ := inv_anti₀ hΛ0 (by nlinarith)
      _ ≤ c e₀ := (hc e₀).1
      _ ≤ M.totalCond c v w := by
          rw [hsum]
          exact Finset.single_le_sum (fun e _ => (inv_pos.mpr hΛ0).le.trans (hc e).1)
            (hfin.mem_toFinset.mpr he₀)
  · calc M.totalCond c v w ≤ hfin.toFinset.card • Λ := by
          rw [hsum]
          exact Finset.sum_le_card_nsmul _ _ _ fun e _ => (hc e).2
      _ = (between M v w).ncard * Λ := by rw [nsmul_eq_mul, Set.ncard_eq_toFinset_card _ hfin]
      _ ≤ K * Λ := by gcongr; exact_mod_cast hK v w hne
      _ ≤ Λ * (K + 1) := by nlinarith

/-! ### An equivariant choice of one edge for each pair of adjacent vertices -/

/-- The orbits of `ℤ²` on the unordered pairs of vertices. -/
def pairSetoid : Setoid (Sym2 V) where
  r p q := ∃ z, q = p.map (τ z)
  iseqv := {
    refl := fun p => ⟨0, by rw [show τ 0 = id from funext (tau_zero P), Sym2.map_id]; rfl⟩
    symm := fun {p q} ⟨z, hz⟩ => ⟨-z, by rw [hz, map_tau_neg P]⟩
    trans := fun {p q r} ⟨z, hz⟩ ⟨z', hz'⟩ => ⟨z' + z, by rw [hz', hz, map_tau_add P]⟩ }

/-- The representative of the orbit of a pair. -/
def rep (p : Sym2 V) : Sym2 V := (Quotient.mk (pairSetoid P) p).out

theorem exists_rep (p : Sym2 V) : ∃ z, p = (rep P p).map (τ z) :=
  Quotient.mk_out (s := pairSetoid P) p

/-- The translation from the representative of the orbit of `p` to `p`. -/
def zrep (p : Sym2 V) : Pt 2 := (exists_rep P p).choose

theorem zrep_spec (p : Sym2 V) : p = (rep P p).map (τ (zrep P p)) := (exists_rep P p).choose_spec

theorem rep_map (p : Sym2 V) (z : Pt 2) : rep P (p.map (τ z)) = rep P p := by
  unfold rep
  rw [Quotient.sound (s := pairSetoid P) (a := p) (b := p.map (τ z)) ⟨z, rfl⟩]

/-- Two translates of a pair are equal only for the same translation vector. -/
theorem tv_eq_of_map_eq {q : Sym2 V} {z₁ z₂ : Pt 2} (h : q.map (τ z₁) = q.map (τ z₂)) :
    tv P z₁ = tv P z₂ := by
  revert h
  refine Sym2.ind (fun x y => ?_) q
  intro h
  rw [Sym2.map_mk, Sym2.map_mk, Sym2.eq_iff] at h
  rcases h with ⟨h1, -⟩ | ⟨h1, h2⟩
  · have := congrArg P.pos h1
    rwa [pos_shift', pos_shift', add_right_inj] at this
  · have e1 := congrArg P.pos h1
    have e2 := congrArg P.pos h2
    rw [pos_shift', pos_shift'] at e1 e2
    funext i
    have f1 := congrFun e1 i
    have f2 := congrFun e2 i
    simp only [Pi.add_apply] at f1 f2
    linarith

open Classical in
/-- The arc of the edge `e` as a path from `x` to `y`, where `{x, y}` are the endpoints of `e`. -/
def pathOf (e : E) {x y : V} (hxy : s(M.src e, M.tgt e) = s(x, y)) : Path (P.pos x) (P.pos y) :=
  if h : M.src e = x ∧ M.tgt e = y then (P.arc e).cast (by rw [h.1]) (by rw [h.2])
  else
    have h' : M.src e = y ∧ M.tgt e = x := (Sym2.eq_iff.mp hxy).resolve_left h
    (P.arc e).symm.cast (by rw [h'.2]) (by rw [h'.1])

theorem range_pathOf (e : E) {x y : V} (hxy : s(M.src e, M.tgt e) = s(x, y)) :
    Set.range (pathOf P e hxy) = Set.range (P.arc e) := by
  unfold pathOf
  split_ifs
  · rw [Path.cast_coe]
  · rw [Path.cast_coe, Path.symm_range]

theorem pathOf_injective (e : E) {x y : V} (hxy : s(M.src e, M.tgt e) = s(x, y))
    (hne : M.src e ≠ M.tgt e) : Function.Injective (pathOf P e hxy) := by
  unfold pathOf
  split_ifs
  · rw [Path.cast_coe]
    exact P.arc_injective e hne
  · rw [Path.cast_coe]
    intro s t hst
    simp only [Path.symm_apply] at hst
    exact unitInterval.symm_inj.mp (P.arc_injective e hne hst)

theorem pair_pos {e : E} {x y : V} (hxy : s(M.src e, M.tgt e) = s(x, y)) :
    ({P.pos (M.src e), P.pos (M.tgt e)} : Set Plane) = {P.pos x, P.pos y} := by
  rcases Sym2.eq_iff.mp hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, Set.pair_comm]

variable [Nonempty E]

/-- An edge with the given endpoints, if there is one. -/
def edgeOf (M : Multigraph V E) (q : Sym2 V) : E :=
  Classical.epsilon fun e => s(M.src e, M.tgt e) = q

/-- The edge chosen for the pair `p`: the translate of the edge chosen for its representative. -/
def pick (p : Sym2 V) : E := σ (zrep P p) (edgeOf M (rep P p))

theorem pick_ends {p : Sym2 V} (hp : ∃ e, s(M.src e, M.tgt e) = p) :
    s(M.src (pick P p), M.tgt (pick P p)) = p := by
  have hr : ∃ e, s(M.src e, M.tgt e) = rep P p := by
    obtain ⟨e, he⟩ := hp
    refine ⟨σ (-zrep P p) e, ?_⟩
    rw [ends_shift' P, he]
    calc p.map (τ (-zrep P p)) = ((rep P p).map (τ (zrep P p))).map (τ (-zrep P p)) := by
          rw [← zrep_spec P p]
      _ = rep P p := map_tau_neg P _ _
  rw [pick, ends_shift' P, edgeOf, Classical.epsilon_spec hr]
  exact (zrep_spec P p).symm

theorem pick_ends_of_adj {x y : V} (h : M.graph.Adj x y) :
    s(M.src (pick P s(x, y)), M.tgt (pick P s(x, y))) = s(x, y) :=
  pick_ends P (graph_adj.mp h).2

theorem range_pick (p : Sym2 V) :
    Set.range (P.arc (pick P p)) =
      (fun q => q + tv P (zrep P p)) '' Set.range (P.arc (edgeOf M (rep P p))) :=
  P.arc_shift _ _

/-- The arcs of the chosen edges are translated by the action. -/
theorem range_pick_map (p : Sym2 V) (z : Pt 2) :
    Set.range (P.arc (pick P (p.map (τ z)))) =
      (fun q => q + tv P z) '' Set.range (P.arc (pick P p)) := by
  have hrep := rep_map P p z
  have h1 : (rep P p).map (τ (zrep P (p.map (τ z)))) = p.map (τ z) := by
    conv_lhs => rw [← hrep]
    exact (zrep_spec P _).symm
  have h2 : (rep P p).map (τ (z + zrep P p)) = p.map (τ z) := by
    rw [map_tau_add P, ← zrep_spec P p]
  have key : tv P (zrep P (p.map (τ z))) = tv P z + tv P (zrep P p) := by
    rw [← tv_add]
    exact tv_eq_of_map_eq P (h1.trans h2.symm)
  rw [range_pick, range_pick, hrep, key, Set.image_image]
  congr 1
  funext q
  abel

/-- The plane embedding of the underlying simple graph by the arcs of the chosen edges. -/
def toPlaneEmbedding : Lattice.PlaneEmbedding M.graph where
  pos := P.pos
  pos_injective := P.pos_injective
  edge h := pathOf P (pick P _) (pick_ends_of_adj P h)
  edge_injective h :=
    pathOf_injective P _ _ (src_ne_tgt (pick_ends_of_adj P h) (graph_adj.mp h).1)
  edge_symm {x y} h := by
    rw [range_pathOf, range_pathOf, Sym2.eq_swap]
  vertex_on_edge {x y} h z hz := by
    rw [range_pathOf] at hz
    have hxy := pick_ends_of_adj P h
    rcases P.vertex_on_arc _ z (src_ne_tgt hxy (graph_adj.mp h).1) hz with hz | hz <;>
      rcases Sym2.eq_iff.mp hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl (hz.trans h1)
    · exact Or.inr (hz.trans h1)
    · exact Or.inr (hz.trans h2)
    · exact Or.inl (hz.trans h2)
  edge_inter {x y u v} h k hne := by
    rw [range_pathOf, range_pathOf]
    have hxy := pick_ends_of_adj P h
    have huv := pick_ends_of_adj P k
    have hne' : pick P s(x, y) ≠ pick P s(u, v) := by
      intro heq
      apply hne
      have := hxy
      rw [heq, huv, Sym2.eq_iff] at this
      rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1.symm, h2.symm⟩
      · exact Or.inr ⟨h2.symm, h1.symm⟩
    refine (P.arc_inter _ _ hne' (src_ne_tgt hxy (graph_adj.mp h).1)
      (src_ne_tgt huv (graph_adj.mp k).1)).trans ?_
    rw [pair_pos P hxy, pair_pos P huv]

theorem range_edge {x y : V} (h : M.graph.Adj x y) :
    Set.range ((toPlaneEmbedding P).edge h) = Set.range (P.arc (pick P s(x, y))) :=
  range_pathOf P _ (pick_ends_of_adj P h)

/-- The periodic plane embedding of the underlying simple graph. -/
def toPeriodicPlaneEmbedding : Lattice.PeriodicPlaneEmbedding M.graph τ where
  toPlaneEmbedding := toPlaneEmbedding P
  a := P.a
  b := P.b
  indep := P.indep
  pos_shift := P.pos_shift
  edge_shift z x y h h' := by
    rw [range_edge, range_edge]
    have := range_pick_map P s(x, y) z
    rw [Sym2.map_mk] at this
    exact this

end PlanarMultigraphAux

open PlanarMultigraphAux in
/-- **Theorem 1.5(a) on planar periodic multigraphs, with bounds on the total conductances**
(Section 1.6, first extension, with the convention of Section 1.2: loops and multiple edges are
allowed, and `a(v, w)` is the total conductance of the edges between `v` and `w`). Let `M` be a
connected, locally finite multigraph with a plane embedding invariant under a lattice of
translations isomorphic to `ℤ²` (acting by `τ` on the vertices and by `σ` on the edges), with
finitely many vertex orbits. A random function on the vertices whose law is invariant under the
lattice, and which is almost surely harmonic for conductances on the edges that depend measurably
on the randomness and whose totals `a(v, w)` between distinct vertices joined by an edge lie in
`[λ⁻¹, λ]`, is almost surely constant. No condition is imposed on a single edge. -/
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
  obtain ⟨Q⟩ := hpl
  rcases isEmpty_or_nonempty E with hE | hE
  · -- Without edges, the connected graph has one vertex.
    refine Filter.Eventually.of_forall fun ω v w => ?_
    obtain ⟨p⟩ := hconn.preconnected v w
    cases p with
    | nil => rfl
    | cons hadj _ => exact (graph_adj.mp hadj).2.elim fun e _ => hE.elim e
  · letI : M.graph.LocallyFinite := lf hlf
    exact theorem_1_5_planar_embedded M.graph hconn τ (isPeriodicAction Q hfin)
      ⟨toPeriodicPlaneEmbedding Q⟩ hΛ P (fun ω => M.totalCond (c ω))
      (fun v w => measurable_totalCond hlf hcm v w) h hmeas hstat
      (hch.mono fun ω hω => ⟨graphCondBounds_of_total hω.1, harmonic_graph hlf hω.2⟩)

open PlanarMultigraphAux in
/-- **Theorem 1.5(a) on planar periodic multigraphs** (Section 1.6, first extension, with the
convention of Section 1.2 that loops and multiple edges are allowed). Let `M` be a connected,
locally finite multigraph with a plane embedding invariant under a lattice of translations
isomorphic to `ℤ²` (acting by `τ` on the vertices and by `σ` on the edges), with finitely many
vertex orbits. A random function on the vertices whose law is invariant under the lattice, and
which is almost surely harmonic for conductances in `[λ⁻¹, λ]` on the edges that depend measurably
on the randomness, is almost surely constant. -/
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
  obtain ⟨Q⟩ := hpl
  obtain ⟨F, hF⟩ := hfin
  have hK : ∀ v w, v ≠ w →
      (between M v w).ncard ≤ F.sup fun f => (hlf f).toFinset.card :=
    fun v w hvw => card_between_le Q hlf F hF hvw
  have hΛ' : 1 ≤ Λ * ((F.sup fun f => (hlf f).toFinset.card : ℕ) + 1) := by
    have : (0 : ℝ) ≤ (F.sup fun f => (hlf f).toFinset.card : ℕ) := Nat.cast_nonneg _
    nlinarith
  exact theorem_1_5_planar_multigraph_total M hlf hconn τ σ ⟨F, hF⟩ ⟨Q⟩ hΛ' P c hcm h hmeas
    hstat (hch.mono fun ω hω => ⟨total_bounds hlf hΛ hK hω.1, hω.2⟩)

end StationaryHarmonic.Lattice
