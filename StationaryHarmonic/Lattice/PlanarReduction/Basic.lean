import StationaryHarmonic.Lattice.Defs

/-!
# Periodic plane embeddings with the standard lattice (helpers for `Lattice/PlanarReduction.lean`)

`StdEmb G τ`: a plane embedding of `G` on which `τ_z` is the translation by `z ∈ ℤ² ⊆ ℝ²`
(`Lattice/PlanarReduction.lean` reduces a `PeriodicPlaneEmbedding` to this case by a linear change of
coordinates). `PAct G τ` repeats the fields of `IsPeriodicAction` (defined in
`Lattice/PlanarReduction.lean`, which imports this file). Facts: the action is free; every arc lies
within a uniform distance of its first endpoint; bounded sets meet finitely many vertices and arcs.
-/

noncomputable section

open Set Metric

namespace StationaryHarmonic.Lattice.PlanarReductionAux

/-- The point `z ∈ ℤ²` of the plane. -/
def zv (z : Pt 2) : Plane := fun i => (z i : ℝ)

@[simp] theorem zv_apply (z : Pt 2) (i : Fin 2) : zv z i = (z i : ℝ) := rfl

@[simp] theorem zv_zero : zv 0 = 0 := by ext i; simp [zv]

@[simp] theorem zv_add (z z' : Pt 2) : zv (z + z') = zv z + zv z' := by ext i; simp [zv]

@[simp] theorem zv_neg (z : Pt 2) : zv (-z) = -zv z := by ext i; simp [zv]

@[simp] theorem zv_sub (z z' : Pt 2) : zv (z - z') = zv z - zv z' := by ext i; simp [zv]

theorem zv_injective : Function.Injective zv := by
  intro z z' h
  ext i
  have := congrFun h i
  simp only [zv_apply, Int.cast_inj] at this
  exact this

/-- The fields of `IsPeriodicAction`: an action of `ℤ²` by automorphisms of `G` with finitely many
orbits. -/
structure PAct {V : Type*} (G : SimpleGraph V) (τ : Pt 2 → V → V) : Prop where
  zero : ∀ v, τ 0 v = v
  add : ∀ z z' v, τ (z + z') v = τ z (τ z' v)
  adj : ∀ z v w, G.Adj (τ z v) (τ z w) ↔ G.Adj v w
  finite_orbits : ∃ F : Finset V, ∀ v, ∃ z, ∃ f ∈ F, v = τ z f

/-- A plane embedding on which `τ_z` is the translation by `z`. -/
structure StdEmb {V : Type*} (G : SimpleGraph V) (τ : Pt 2 → V → V) extends PlaneEmbedding G where
  pos_shift : ∀ z v, pos (τ z v) = pos v + zv z
  edge_shift : ∀ z x y (h : G.Adj x y) (h' : G.Adj (τ z x) (τ z y)),
    Set.range (edge h') = (· + zv z) '' Set.range (edge h)

/-- Bounded sets contain finitely many points of `ℤ²`. -/
theorem finite_zv_ball (w : Plane) (R : ℝ) : {z : Pt 2 | zv z ∈ closedBall w R}.Finite := by
  refine (Set.Finite.pi (t := fun i => Icc (⌈w i - R⌉) (⌊w i + R⌋))
    fun i => Set.finite_Icc _ _).subset ?_
  intro z hz i _
  have h := (dist_le_pi_dist (zv z) w i).trans hz
  rw [Real.dist_eq, abs_le] at h
  simp only [zv_apply] at h
  exact ⟨Int.ceil_le.mpr (by linarith), Int.le_floor.mpr (by linarith)⟩

namespace PAct

variable {V : Type*} {G : SimpleGraph V} {τ : Pt 2 → V → V}

theorem neg_cancel (hτ : PAct G τ) (z : Pt 2) (v : V) : τ (-z) (τ z v) = v := by
  rw [← hτ.add, neg_add_cancel, hτ.zero]

theorem cancel_neg (hτ : PAct G τ) (z : Pt 2) (v : V) : τ z (τ (-z) v) = v := by
  rw [← hτ.add, add_neg_cancel, hτ.zero]

theorem injective (hτ : PAct G τ) (z : Pt 2) : Function.Injective (τ z) := fun v w h => by
  rw [← hτ.neg_cancel z v, h, hτ.neg_cancel]

end PAct

namespace StdEmb

variable {V : Type*} {G : SimpleGraph V} {τ : Pt 2 → V → V}

/-- The action is free. -/
theorem free (E : StdEmb G τ) {z : Pt 2} {v : V} (h : τ z v = v) : z = 0 := by
  have := E.pos_shift z v
  rw [h, left_eq_add] at this
  exact zv_injective (this.trans zv_zero.symm)

/-- Translating an arc. -/
theorem arc_shift (E : StdEmb G τ) (hτ : PAct G τ) (z : Pt 2) {x y : V} (h : G.Adj x y) :
    Set.range (E.edge ((hτ.adj z x y).mpr h)) = (· + zv z) '' Set.range (E.edge h) :=
  E.edge_shift z x y h _

/-- Bounded sets contain finitely many vertices. -/
theorem finite_pos (E : StdEmb G τ) (hτ : PAct G τ) (c : Plane) (R : ℝ) :
    {v | E.pos v ∈ closedBall c R}.Finite := by
  classical
  obtain ⟨F, hF⟩ := hτ.finite_orbits
  refine (F.finite_toSet.biUnion fun f _ =>
    (finite_zv_ball (c - E.pos f) R).image (fun z => τ z f)).subset ?_
  intro v hv
  obtain ⟨z, f, hf, rfl⟩ := hF v
  refine mem_biUnion hf ⟨z, ?_, rfl⟩
  simp only [mem_setOf_eq, mem_closedBall] at hv ⊢
  rw [E.pos_shift, dist_eq_norm] at hv
  rw [dist_eq_norm]
  convert hv using 2
  abel

/-- Every arc lies within a uniform distance of its first endpoint. -/
theorem arc_bound [G.LocallyFinite] (E : StdEmb G τ) (hτ : PAct G τ) :
    ∃ K, ∀ x y (h : G.Adj x y), Set.range (E.edge h) ⊆ closedBall (E.pos x) K := by
  classical
  obtain ⟨F, hF⟩ := hτ.finite_orbits
  have hb : ∀ f y (h : G.Adj f y), ∃ K, Set.range (E.edge h) ⊆ closedBall (E.pos f) K :=
    fun f y h => (isCompact_range (E.edge h).continuous).isBounded.subset_closedBall _
  choose K hK using hb
  let Kf : V → V → ℝ := fun f y => if h : G.Adj f y then |K f y h| else 0
  refine ⟨∑ f ∈ F, ∑ y ∈ G.neighborFinset f, Kf f y, fun x y h => ?_⟩
  obtain ⟨z, f, hf, rfl⟩ := hF x
  obtain ⟨y', rfl⟩ : ∃ y', y = τ z y' := ⟨τ (-z) y, (hτ.cancel_neg z y).symm⟩
  have h' : G.Adj f y' := (hτ.adj z f y').mp h
  have hle : K f y' h' ≤ ∑ f ∈ F, ∑ y ∈ G.neighborFinset f, Kf f y := by
    have h1 : K f y' h' ≤ Kf f y' := by
      simp only [Kf, dif_pos h']; exact le_abs_self _
    have hnn : ∀ f y, 0 ≤ Kf f y := fun f y => by
      simp only [Kf]; split_ifs <;> simp
    refine h1.trans ((Finset.single_le_sum (f := fun y => Kf f y) (fun y _ => hnn f y)
      ((G.mem_neighborFinset f y').mpr h')).trans ?_)
    exact Finset.single_le_sum (f := fun f => ∑ y ∈ G.neighborFinset f, Kf f y)
      (fun f _ => Finset.sum_nonneg fun y _ => hnn f y) hf
  rw [E.edge_shift z f y' h' h, E.pos_shift]
  rintro _ ⟨q, hq, rfl⟩
  have := (closedBall_subset_closedBall hle) (hK f y' h' hq)
  show q + zv z ∈ closedBall (E.pos f + zv z) _
  rw [mem_closedBall, dist_eq_norm] at this ⊢
  rwa [add_sub_add_right_eq_sub]

/-- Bounded sets meet finitely many arcs. -/
theorem finite_arcs [G.LocallyFinite] (E : StdEmb G τ) (hτ : PAct G τ) (c : Plane) (R : ℝ) :
    {p : V × V | ∃ h : G.Adj p.1 p.2, (Set.range (E.edge h) ∩ closedBall c R).Nonempty}.Finite := by
  classical
  obtain ⟨K, hK⟩ := E.arc_bound hτ
  refine ((E.finite_pos hτ c (R + K)).biUnion fun x _ =>
    (G.neighborFinset x).finite_toSet.image (fun y => (x, y))).subset ?_
  rintro ⟨x, y⟩ ⟨h, q, hq, hqc⟩
  refine mem_biUnion (x := x) ?_ ⟨y, (G.mem_neighborFinset x y).mpr h, rfl⟩
  have h1 := hK x y h hq
  rw [mem_closedBall] at h1 hqc
  rw [mem_setOf_eq, mem_closedBall]
  calc dist (E.pos x) c ≤ dist q (E.pos x) + dist q c := dist_triangle_left _ _ _
    _ ≤ R + K := by linarith

/-- The drawing is invariant under the lattice. -/
theorem trace_shift (E : StdEmb G τ) (hτ : PAct G τ) (z : Pt 2) {p : Plane}
    (hp : p ∈ E.trace) : p + zv z ∈ E.trace := by
  rcases hp with ⟨v, rfl⟩ | ⟨x, y, h, hp⟩
  · exact Or.inl ⟨τ z v, E.pos_shift z v⟩
  · refine Or.inr ⟨τ z x, τ z y, (hτ.adj z x y).mpr h, ?_⟩
    rw [E.edge_shift z x y h]
    exact ⟨p, hp, rfl⟩

end StdEmb

end StationaryHarmonic.Lattice.PlanarReductionAux
