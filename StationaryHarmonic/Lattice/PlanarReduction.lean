import StationaryHarmonic.Lattice.PlanarPeriodic
import StationaryHarmonic.Lattice.PlanarReduction.Redraw
import StationaryHarmonic.Lattice.PlanarReduction.Winding

/-!
# Formalization, first extension, as stated: the reduction to periodic plane graphs

Paper: Section 1.6 (`s.formalization`), first extension: "Theorem 1.5(a)
on every connected, locally finite planar graph that is invariant under a lattice of translations
isomorphic to `ℤ²`, with finitely many vertex orbits."

`Lattice/PlanarPeriodic.lean` proves Theorem 1.5 for a `PeriodicPlaneGraph` (adapted from the formalization
of BCG, `UCPlanar.PeriodicPlaneGraph`): a polygonal translation-invariant drawing with uniform face
bounds. This file states the extension with the topological hypothesis and reduces it to that setting.

**The hypothesis.** `G` is a connected, locally finite simple graph; `τ : ℤ² → V → V` is an action of
`ℤ²` by graph automorphisms with finitely many orbits (`IsPeriodicAction`); and `G` has a plane
embedding (`PlaneEmbedding`: points and simple arcs meeting only at common endpoints) on which `τ_z`
is the translation by `z₁a + z₂b`, for linearly independent `a, b ∈ ℝ²`: it moves every vertex and the
arc of every edge (as a set) by that vector (`PeriodicPlaneEmbedding`). So the lattice `ℤa + ℤb` maps
the drawing to itself, vertices to vertices and edges to edges.

| Lean | Paper |
| --- | --- |
| `IsPeriodicAction`, `PeriodicPlaneEmbedding` | "planar graph that is invariant under a lattice of translations isomorphic to `ℤ²`, with finitely many vertex orbits" |
| `periodicPlaneGraph_of_embedding` | the reduction: such a graph carries a `PeriodicPlaneGraph` structure with the same graph and the same action (polygonal drawing, uniform face bounds) |
| `theorem_1_5_planar_embedded` | **Section 1.6, first extension**, as stated (from the reduction and `theorem_1_5_planar`) |

**Proof of the reduction** (helpers in `StationaryHarmonic.Lattice.PlanarReductionAux`): a linear change of
coordinates makes the periods `e₁, e₂` (`stdEmb_of_periodic`); the arcs are redrawn polygonally and
equivariantly (`Lattice/PlanarReduction/Redraw.lean`, with the chains of `Lattice/PlanarReduction/Chains.lean`);
properness follows from periodicity and finitely many orbits (`Lattice/PlanarReduction/Basic.lean`); the
faces are uniformly bounded by a winding-number argument (`Lattice/PlanarReduction/Winding.lean`).
-/

noncomputable section

open Finset MeasureTheory

namespace StationaryHarmonic.Lattice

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

namespace PlanarReductionAux

variable {V : Type*} {G : SimpleGraph V} {τ : Pt 2 → V → V}

/-- Normalisation: the linear change of coordinates sending the periods `a, b` to `e₁, e₂`. -/
theorem stdEmb_of_periodic (E : PeriodicPlaneEmbedding G τ) : Nonempty (StdEmb G τ) := by
  classical
  have hcard : Fintype.card (Fin 2) = Module.finrank ℝ Plane := by simp
  let B : Module.Basis (Fin 2) ℝ Plane := basisOfLinearIndependentOfCardEqFinrank E.indep hcard
  let A : Plane ≃L[ℝ] Plane := B.equivFun.toContinuousLinearEquiv
  have hA : ∀ z : Pt 2, A ((z 0 : ℝ) • E.a + (z 1 : ℝ) • E.b) = zv z := by
    intro z
    have : (z 0 : ℝ) • E.a + (z 1 : ℝ) • E.b = ∑ i, zv z i • B i := by
      simp [Fin.sum_univ_two, B, zv]
    change B.equivFun _ = _
    rw [this, ← B.equivFun_symm_apply, LinearEquiv.apply_symm_apply]
  have hrange : ∀ {x y : V} (h : G.Adj x y),
      Set.range ((E.edge h).map A.continuous) = A '' Set.range (E.edge h) := fun h => by
    rw [Path.map_coe, Set.range_comp]
  exact ⟨{
    pos := fun v => A (E.pos v)
    pos_injective := A.injective.comp E.pos_injective
    edge := fun h => (E.edge h).map A.continuous
    edge_injective := fun h => by rw [Path.map_coe]; exact A.injective.comp (E.edge_injective h)
    edge_symm := fun h => by rw [hrange, hrange, E.edge_symm h]
    vertex_on_edge := fun h z hz => by
      rw [hrange, A.injective.mem_set_image] at hz
      exact E.vertex_on_edge h z hz
    edge_inter := fun h k hne => by
      rw [hrange, hrange, ← Set.image_inter A.injective]
      rintro _ ⟨q, hq, rfl⟩
      have := E.edge_inter h k hne hq
      simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at this ⊢
      exact ⟨by rcases this.1 with h1 | h1 <;> simp [h1],
        by rcases this.2 with h2 | h2 <;> simp [h2]⟩
    pos_shift := fun z v => by
      rw [E.pos_shift, map_add, hA]
    edge_shift := fun z x y h h' => by
      rw [hrange, hrange, E.edge_shift z x y h h', Set.image_image, Set.image_image]
      congr 1
      ext p
      rw [map_add, hA] }⟩

/-- A walk of `G` is drawn as a path inside the drawing. -/
theorem exists_walk_path (E : PlaneEmbedding G) {v w : V} (p : G.Walk v w) :
    ∃ γ : Path (E.pos v) (E.pos w), Set.range γ ⊆ E.trace := by
  induction p with
  | nil =>
    exact ⟨Path.refl _, by
      rw [Path.refl_range]; exact Set.singleton_subset_iff.mpr (Or.inl ⟨_, rfl⟩)⟩
  | cons h p ih =>
    obtain ⟨γ, hγ⟩ := ih
    refine ⟨(E.edge h).trans γ, ?_⟩
    rw [Path.trans_range]
    exact Set.union_subset (fun q hq => Or.inr ⟨_, _, h, hq⟩) hγ

/-- The faces of the drawing lie in balls of a uniform radius. -/
theorem face_radius (hconn : G.Connected) (hτ : PAct G τ) (E : StdEmb G τ) :
    ∃ R : ℝ, ∀ p ∉ E.trace, ∃ c : Plane,
      connectedComponentIn E.traceᶜ p ⊆ Metric.closedBall c R := by
  obtain ⟨v⟩ := hconn.nonempty
  have hpath : ∀ z : Pt 2, ∃ γ : Path (E.pos v) (E.pos v + zv z),
      Set.range γ ⊆ E.trace := fun z => by
    obtain ⟨γ, hγ⟩ := exists_walk_path E.toPlaneEmbedding (hconn.preconnected v (τ z v)).some
    exact ⟨γ.cast rfl (E.pos_shift z v).symm, hγ⟩
  obtain ⟨γ₁, h₁⟩ := hpath (Pi.single 0 1)
  obtain ⟨γ₂, h₂⟩ := hpath (Pi.single 1 1)
  exact face_bound E.trace (fun z p hp => E.trace_shift hτ z hp) (E.pos v) γ₁ γ₂ h₁ h₂

/-- Balls of a locally finite graph are finite. -/
theorem finite_walk_le [G.LocallyFinite] (x : V) :
    ∀ n : ℕ, {v | ∃ p : G.Walk v x, p.length ≤ n}.Finite
  | 0 => (Set.finite_singleton x).subset fun v ⟨p, hp⟩ => by
      cases p with
      | nil => rfl
      | cons h q => simp at hp
  | n + 1 => by
    classical
    refine ((finite_walk_le x n).biUnion fun w _ =>
      ((G.neighborFinset w).finite_toSet.insert w)).subset ?_
    rintro v ⟨p, hp⟩
    cases p with
    | nil => exact Set.mem_biUnion (x := x) ⟨SimpleGraph.Walk.nil, by simp⟩ (Set.mem_insert _ _)
    | cons h q =>
      refine Set.mem_biUnion ⟨q, by simp at hp; omega⟩ (Set.mem_insert_of_mem _ ?_)
      simpa using h.symm

theorem finite_edist_le [G.LocallyFinite] (x : V) (n : ℕ) : {v | G.edist v x ≤ n}.Finite := by
  refine (finite_walk_le (G := G) x n).subset fun v hv => ?_
  have hr : G.Reachable v x :=
    SimpleGraph.reachable_of_edist_ne_top (ne_top_of_le_ne_top (ENat.coe_ne_top n) hv)
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_edist
  have hv' : G.edist v x ≤ n := hv
  exact ⟨p, by rw [← hp] at hv'; exact_mod_cast hv'⟩

/-- The vertices incident to a face are uniformly few. -/
theorem face_bound_card (hconn : G.Connected) (hτ : PAct G τ) (E : StdEmb G τ) :
    ∃ L, E.FaceBound L := by
  classical
  obtain ⟨R, hR⟩ := face_radius hconn hτ E
  let B₀ := {v | E.pos v ∈ Metric.closedBall 0 (R + 1)}
  have hB₀ : B₀.Finite := E.finite_pos hτ 0 (R + 1)
  refine ⟨B₀.ncard, fun F ⟨p, hp, hF⟩ => ?_⟩
  obtain ⟨c, hc⟩ := hR p hp
  rw [← hF] at hc
  let z : Pt 2 := fun i => ⌊c i⌋
  have hcz : ‖c - zv z‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
    simp only [Pi.sub_apply, zv_apply, Real.norm_eq_abs, z]
    rw [abs_le]
    constructor <;> linarith [Int.floor_le (c i), Int.lt_floor_add_one (c i)]
  have hmaps : Set.MapsTo (τ (-z)) {x | E.Incident F x} B₀ := by
    intro x hx
    have h1 : E.pos x ∈ Metric.closedBall c R :=
      (closure_minimal hc Metric.isClosed_closedBall) (frontier_subset_closure hx)
    rw [Metric.mem_closedBall, dist_eq_norm] at h1
    show E.pos (τ (-z) x) ∈ Metric.closedBall 0 (R + 1)
    rw [Metric.mem_closedBall, dist_zero_right, E.pos_shift, zv_neg, ← sub_eq_add_neg]
    calc ‖E.pos x - zv z‖ = ‖(E.pos x - c) + (c - zv z)‖ := by congr 1; abel
      _ ≤ ‖E.pos x - c‖ + ‖c - zv z‖ := norm_add_le _ _
      _ ≤ R + 1 := by linarith
  have hinj : Set.InjOn (τ (-z)) {x | E.Incident F x} := (hτ.injective _).injOn
  exact ⟨Set.Finite.of_finite_image (hB₀.subset (Set.mapsTo_iff_image_subset.mp hmaps)) hinj,
    Set.ncard_le_ncard_of_injOn _ hmaps hinj hB₀⟩

/-- Bounded sets meet finitely many arcs (in the form of `PeriodicPlaneGraph.proper_edges`). -/
theorem proper_edges [G.LocallyFinite] (hτ : PAct G τ) (E : StdEmb G τ) (R : ℝ) :
    {x | ∃ y, ∃ h : G.Adj x y, ∃ p ∈ Set.range (E.edge h), ∀ i, |p i| ≤ R}.Finite := by
  obtain ⟨K, hK⟩ := E.arc_bound hτ
  refine (E.finite_pos hτ 0 (R + K)).subset ?_
  rintro x ⟨y, h, p, hp, hpR⟩
  have h1 := hK x y h hp
  have h2 : ‖p‖ ≤ R := (pi_norm_le_iff_of_nonneg ((abs_nonneg _).trans (hpR 0))).mpr
    fun i => by rw [Real.norm_eq_abs]; exact hpR i
  rw [Metric.mem_closedBall, dist_eq_norm] at h1
  show E.pos x ∈ Metric.closedBall 0 (R + K)
  rw [Metric.mem_closedBall, dist_zero_right]
  calc ‖E.pos x‖ = ‖p - (p - E.pos x)‖ := by congr 1; abel
    _ ≤ ‖p‖ + ‖p - E.pos x‖ := norm_sub_le _ _
    _ ≤ R + K := by linarith

/-- The periodic plane graph built from a polygonal standard embedding. -/
def toPPG [G.LocallyFinite] (hconn : G.Connected) (hτ : PAct G τ) (E : StdEmb G τ)
    (hpoly : ∀ x y (h : G.Adj x y), IsPolygonal (Set.range (E.edge h))) :
    PeriodicPlaneGraph V where
  graph := G
  locallyFinite := inferInstance
  connected := hconn
  pos := E.pos
  pos_injective := E.pos_injective
  period := LinearEquiv.refl ℝ Plane
  shift := τ
  shift_zero := hτ.zero
  shift_add := hτ.add
  shift_adj := hτ.adj
  pos_shift := fun a x => E.pos_shift a x
  representatives := hτ.finite_orbits.choose
  covers := fun x => by
    obtain ⟨z, f, hf, rfl⟩ := hτ.finite_orbits.choose_spec x
    exact ⟨f, hf, z, rfl⟩
  finite_squares := fun R => by
    refine (E.finite_pos hτ 0 R).subset fun x hx => ?_
    simp only [Set.mem_setOf_eq, mem_closedBall_zero_iff] at hx ⊢
    exact (pi_norm_le_iff_of_nonneg ((abs_nonneg _).trans (hx 0))).mpr
      fun i => by rw [Real.norm_eq_abs]; exact hx i
  finite_balls := finite_edist_le
  embedding := ⟨E.toPlaneEmbedding, fun h => hpoly _ _ h⟩
  embedding_pos := rfl
  edge_shift := fun a x y h => E.edge_shift a x y h _
  proper_edges := proper_edges hτ E
  bounded_faces := face_bound_card hconn hτ E
  face_diameter := by
    obtain ⟨R, hR⟩ := face_radius hconn hτ E
    refine ⟨2 * R, fun F ⟨p, hp, hF⟩ q hq q' hq' => ?_⟩
    obtain ⟨c, hc⟩ := hR p hp
    subst hF
    have h1 := hc hq
    have h2 := hc hq'
    rw [Metric.mem_closedBall] at h1 h2
    calc dist q q' ≤ dist q c + dist q' c := dist_triangle_right _ _ _
      _ ≤ 2 * R := by linarith

end PlanarReductionAux

/-- **The reduction.** A connected, locally finite graph with a plane embedding invariant under a
lattice of translations isomorphic to `ℤ²`, with finitely many vertex orbits, is a periodic plane
graph (`PeriodicPlaneGraph`: polygonal translation-invariant drawing, finitely many vertices and edges
meeting each bounded set, uniform bounds on the number of vertices and the diameter of a face), with
the same graph and the same action of `ℤ²`; the drawing may change. -/
theorem periodicPlaneGraph_of_embedding {V : Type} (G : SimpleGraph V) [G.LocallyFinite]
    (hconn : G.Connected) (τ : Pt 2 → V → V) (hτ : IsPeriodicAction G τ)
    (E : PeriodicPlaneEmbedding G τ) :
    ∃ P : PeriodicPlaneGraph V, P.graph = G ∧ P.shift = τ := by
  have hτ' : PlanarReductionAux.PAct G τ := ⟨hτ.zero, hτ.add, hτ.adj, hτ.finite_orbits⟩
  obtain ⟨E₀⟩ := PlanarReductionAux.stdEmb_of_periodic E
  obtain ⟨E₁, -, hpoly⟩ := PlanarReductionAux.exists_polygonal_redraw hτ' E₀
  exact ⟨PlanarReductionAux.toPPG hconn hτ' E₁ hpoly, rfl, rfl⟩

/-- **Theorem 1.5(a) on planar periodic graphs** (Section 1.6, first extension, as stated). Let `G` be a
connected, locally finite planar graph invariant under a lattice of translations isomorphic to `ℤ²`
(acting by `τ`), with finitely many vertex orbits. A random function on the vertices whose law is
invariant under the lattice, and which is almost surely harmonic for some conductances in `[λ⁻¹, λ]`
that depend measurably on the randomness, is almost surely constant. -/
theorem theorem_1_5_planar_embedded {V : Type} (G : SimpleGraph V) [hlf : G.LocallyFinite]
    (hconn : G.Connected) (τ : Pt 2 → V → V) (hτ : IsPeriodicAction G τ)
    (hpl : Nonempty (PeriodicPlaneEmbedding G τ))
    {Λ : ℝ} (hΛ : 1 ≤ Λ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (c : Ω → V → V → ℝ) (hcm : ∀ v w, Measurable fun ω => c ω v w)
    (h : Ω → V → ℝ) (hmeas : ∀ v, Measurable fun ω => h ω v)
    (hstat : ∀ z : Pt 2, P.map (fun ω v => h ω (τ z v)) = P.map h)
    (hch : ∀ᵐ ω ∂P, GraphCondBounds G Λ (c ω) ∧ GraphHarmonic G (c ω) (h ω)) :
    ∀ᵐ ω ∂P, ∀ v w, h ω v = h ω w := by
  obtain ⟨E⟩ := hpl
  obtain ⟨Q, hQG, hQτ⟩ := periodicPlaneGraph_of_embedding G hconn τ hτ E
  subst hQG hQτ
  have hinst : hlf = Q.locallyFinite := Subsingleton.elim _ _
  subst hinst
  exact theorem_1_5_planar Q hΛ P c hcm h hmeas hstat hch

end StationaryHarmonic.Lattice
