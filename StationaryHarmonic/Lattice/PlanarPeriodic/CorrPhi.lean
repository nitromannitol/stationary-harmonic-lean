import StationaryHarmonic.Lattice.PlanarPeriodic.CorrHilbert

/-!
# Harmonic coordinates on a periodic graph: path sums

On the environments where the corrector sums to zero around closed walks, its sums along walks
depend only on the ends; the harmonic coordinates are the positions plus these sums.
-/

noncomputable section

open Finset MeasureTheory Filter Topology

namespace StationaryHarmonic.Lattice.PlanarPeriodic.CorrAux

variable {V : Type} {G : PeriodicPlaneGraph V}

theorem pos_shift_sub (z : Pt 2) (x y : V) (k : Fin 2) :
    G.pos (G.shift z y) k - G.pos (G.shift z x) k = G.pos y k - G.pos x k := by
  rw [G.pos_shift, G.pos_shift]; simp only [Pi.add_apply]; ring

/-- The field `e_k` at any dart is the increment of the `k`-th coordinate. -/
theorem fieldAt_unitF (k : Fin 2) (a : Cond V) {x y : V} (h : G.graph.Adj x y) :
    fieldAt G (unitF G k) a x y = G.pos y k - G.pos x k := by
  simp only [fieldAt, dif_pos h, unitF, dartRep]
  rw [← shift_neg_zc G x, pos_shift_sub]

theorem wsum_unitF (k : Fin 2) (a : Cond V) {x y : V} (p : G.graph.Walk x y) :
    wsum G (unitF G k) a p = G.pos y k - G.pos x k := by
  induction p with
  | nil => rw [wsum_nil, sub_self]
  | cons h p ih => rw [wsum_cons, ih, fieldAt_unitF k a h]; ring

/-- The environments where a field sums to zero around every closed walk. -/
def Cyc (F : Cond V × Dart0 G → ℝ) (a : Cond V) : Prop :=
  ∀ x (p : G.graph.Walk x x), wsum G F a p = 0

theorem cyc_antisymm {F : Cond V × Dart0 G → ℝ} {a : Cond V} (h : Cyc F a) {x y : V}
    (hxy : G.graph.Adj x y) : fieldAt G F a y x = -fieldAt G F a x y := by
  have := h x (SimpleGraph.Walk.cons hxy (SimpleGraph.Walk.cons hxy.symm SimpleGraph.Walk.nil))
  rw [wsum_cons, wsum_cons, wsum_nil] at this
  linarith

theorem wsum_append (F : Cond V × Dart0 G → ℝ) (a : Cond V) {x y z : V} (p : G.graph.Walk x y)
    (q : G.graph.Walk y z) : wsum G F a (p.append q) = wsum G F a p + wsum G F a q := by
  simp [wsum, SimpleGraph.Walk.darts_append]

theorem wsum_reverse {F : Cond V × Dart0 G → ℝ} {a : Cond V} (h : Cyc F a) {x y : V}
    (p : G.graph.Walk x y) : wsum G F a p.reverse = -wsum G F a p := by
  induction p with
  | nil => simp [wsum]
  | cons hxy p ih =>
    rw [SimpleGraph.Walk.reverse_cons, wsum_append, ih, wsum_cons, wsum_cons, wsum_nil,
      cyc_antisymm h hxy]
    ring

/-- **Path independence.** -/
theorem wsum_indep {F : Cond V × Dart0 G → ℝ} {a : Cond V} (h : Cyc F a) {x y : V}
    (p q : G.graph.Walk x y) : wsum G F a p = wsum G F a q := by
  have := h x (p.append q.reverse)
  rw [wsum_append, wsum_reverse h] at this
  linarith

/-! ### Fluxes at a representative -/

section Flux

variable {Λ : ℝ} {ν : Measure (Cond V)} [IsProbabilityMeasure ν]

variable (G Λ ν) in
/-- The full field `e_k + g^k`. -/
def fullF (k : Fin 2) (p : Cond V × Dart0 G) : ℝ := unitF G k p + cg Λ ν k p

theorem flux_eq (k : Fin 2) (d : Dart0 G) (a : Cond V) :
    flux Λ ν k d a = wt G Λ d a * fullF G Λ ν k (a, d) := rfl

theorem bounds_shift {a : Cond V} (h : GraphCondBounds G.graph Λ a) (z : Pt 2) :
    GraphCondBounds G.graph Λ (shiftCond G z a) :=
  fun v w hvw => h _ _ ((G.shift_adj z v w).2 hvw)

open Classical in
/-- The outgoing fluxes at a representative. -/
theorem out_sum (k : Fin 2) {r : V} (hr : r ∈ R₀ G) {a : Cond V}
    (ha : GraphCondBounds G.graph Λ a) :
    (∑ d : Dart0 G, if d.1.1 = r then flux Λ ν k d a else 0) =
      ∑ w ∈ G.graph.neighborFinset r, a r w * fieldAt G (fullF G Λ ν k) a r w := by
  classical
  rw [← Finset.sum_filter]
  refine Finset.sum_bij' (fun d _ => d.1.2)
    (fun w hw => ⟨(r, w), (mem_D0 G).2 ⟨hr, (SimpleGraph.mem_neighborFinset _ _ _).1 hw⟩⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
    rw [SimpleGraph.mem_neighborFinset, ← hd]; exact ((mem_D0 G).1 d.2).2
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
    exact Subtype.ext (Prod.ext hd.symm rfl)
  · intro w hw; rfl
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
    have hadj : G.graph.Adj r d.1.2 := hd ▸ ((mem_D0 G).1 d.2).2
    rw [flux_eq, wt_eq G ha, fieldAt, dif_pos hadj]
    have hd' : (⟨dartRep G r d.1.2, dartRep_mem G hadj⟩ : Dart0 G) = d := by
      refine Subtype.ext ?_
      show dartRep G r d.1.2 = (d : V × V)
      rw [← hd]; exact dartRep_of_mem G d.2
    rw [hd', zc_of_mem_R₀ G hr, shiftCond_zero, ← hd]

open Classical in
/-- The incoming fluxes at a representative. -/
theorem in_sum (k : Fin 2) {r : V} (hr : r ∈ R₀ G) {a : Cond V}
    (ha : GraphCondBounds G.graph Λ a) :
    (∑ d : Dart0 G, if rep G d.1.2 = r then
        flux Λ ν k d (shiftCond G (-(zc G d.1.2)) a) else 0) =
      ∑ u ∈ G.graph.neighborFinset r, a u r * fieldAt G (fullF G Λ ν k) a u r := by
  classical
  rw [← Finset.sum_filter]
  have hadj : ∀ d : Dart0 G, rep G d.1.2 = r →
      G.graph.Adj r (G.shift (-(zc G d.1.2)) d.1.1) := by
    intro d hd
    have h1 : G.graph.Adj (G.shift (-(zc G d.1.2)) d.1.1) (G.shift (-(zc G d.1.2)) d.1.2) :=
      (G.shift_adj _ _ _).2 ((mem_D0 G).1 d.2).2
    rw [shift_neg_zc, hd] at h1
    exact h1.symm
  have hinv : ∀ d : Dart0 G, rep G d.1.2 = r →
      dartRep G (G.shift (-(zc G d.1.2)) d.1.1) r = d := by
    intro d hd
    have hd1 := ((mem_D0 G).1 d.2).1
    simp only [dartRep, rep_shift, rep_of_mem_R₀ G hd1, zc_shift, zc_of_mem_R₀ G hd1, add_zero,
      neg_neg]
    rw [← hd, shift_zc]
  refine Finset.sum_bij' (fun d _ => G.shift (-(zc G d.1.2)) d.1.1)
    (fun u hu => ⟨dartRep G u r, dartRep_mem G
      ((SimpleGraph.mem_neighborFinset _ _ _).1 hu).symm⟩) ?_ ?_ ?_ ?_ ?_
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
    rw [SimpleGraph.mem_neighborFinset]; exact hadj d hd
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    show rep G (G.shift (-(zc G u)) r) = r
    rw [rep_shift, rep_of_mem_R₀ G hr]
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
    exact Subtype.ext (hinv d hd)
  · intro u hu
    show G.shift (-(zc G (G.shift (-(zc G u)) r))) (rep G u) = u
    rw [zc_shift, zc_of_mem_R₀ G hr, add_zero, neg_neg, shift_zc]
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
    have hu := hadj d hd
    have hd1 := ((mem_D0 G).1 d.2).1
    rw [flux_eq, wt_eq G (bounds_shift ha _), fieldAt, dif_pos hu.symm]
    have hd' : (⟨dartRep G (G.shift (-(zc G d.1.2)) d.1.1) r, dartRep_mem G hu.symm⟩ :
        Dart0 G) = d := Subtype.ext (hinv d hd)
    rw [hd', zc_shift, zc_of_mem_R₀ G hd1, add_zero]
    simp only [shiftCond]
    rw [shift_neg_zc, hd]

theorem fieldAt_add (F H : Cond V × Dart0 G → ℝ) (a : Cond V) (x y : V) :
    fieldAt G (fun p => F p + H p) a x y = fieldAt G F a x y + fieldAt G H a x y := by
  unfold fieldAt; split_ifs <;> simp

theorem wsum_add (F H : Cond V × Dart0 G → ℝ) (a : Cond V) {x y : V} (p : G.graph.Walk x y) :
    wsum G (fun p => F p + H p) a p = wsum G F a p + wsum G H a p := by
  induction p with
  | nil => simp [wsum_nil]
  | cons h p ih => rw [wsum_cons, wsum_cons, wsum_cons, ih, fieldAt_add]; ring

theorem cyc_fullF (k : Fin 2) {a : Cond V} (h : Cyc (cg (G := G) Λ ν k) a) :
    Cyc (fullF G Λ ν k) a := by
  intro x p
  have := wsum_add (unitF G k) (cg Λ ν k) a p
  rw [show (fun p => unitF G k p + cg Λ ν k p) = fullF G Λ ν k from rfl] at this
  rw [this, wsum_unitF, h x p, sub_self, add_zero]

/-- **The fluxes balance at a representative.** -/
theorem rep_harmonic (k : Fin 2) {r : V} (hr : r ∈ R₀ G) {a : Cond V}
    (ha : GraphCondBounds G.graph Λ a) (hc : Cyc (fullF G Λ ν k) a)
    (hd : divF G Λ ν k r a = 0) :
    ∑ w ∈ G.graph.neighborFinset r, a r w * fieldAt G (fullF G Λ ν k) a r w = 0 := by
  classical
  have hdiv : divF G Λ ν k r a = (∑ u ∈ G.graph.neighborFinset r,
      a u r * fieldAt G (fullF G Λ ν k) a u r) -
      ∑ w ∈ G.graph.neighborFinset r, a r w * fieldAt G (fullF G Λ ν k) a r w := by
    rw [divF, Finset.sum_sub_distrib, in_sum k hr ha, out_sum k hr ha]
  have hin : (∑ u ∈ G.graph.neighborFinset r, a u r * fieldAt G (fullF G Λ ν k) a u r) =
      -∑ w ∈ G.graph.neighborFinset r, a r w * fieldAt G (fullF G Λ ν k) a r w := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hadj := (SimpleGraph.mem_neighborFinset _ _ _).1 hu
    rw [cyc_antisymm hc hadj, (ha r u hadj).1]; ring
  rw [hdiv, hin] at hd
  linarith

/-- **The fluxes balance at every vertex**, by translation to its representative. -/
theorem vertex_harmonic (k : Fin 2) {a : Cond V} (ha : GraphCondBounds G.graph Λ a)
    (hc : ∀ z, Cyc (fullF G Λ ν k) (shiftCond G z a))
    (hd : ∀ z, ∀ r ∈ R₀ G, divF G Λ ν k r (shiftCond G z a) = 0) (v : V) :
    ∑ w ∈ G.graph.neighborFinset v, a v w * fieldAt G (fullF G Λ ν k) a v w = 0 := by
  set z := zc G v
  have h := rep_harmonic k (rep_mem_R₀ G v) (bounds_shift ha z) (hc z) (hd z _ (rep_mem_R₀ G v))
  rw [← h]
  refine Finset.sum_nbij' (fun w => G.shift (-z) w) (fun w => G.shift z w) ?_ ?_ ?_ ?_ ?_
  · intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw ⊢
    rw [← shift_neg_zc G v, G.shift_adj]; exact hw
  · intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw ⊢
    rw [← shift_zc G v, G.shift_adj]; exact hw
  · intro w _; exact shift_shift_neg G z w
  · intro w _; exact shift_neg_shift G z w
  · intro w _
    rw [← fieldAt_shift, shift_zc, shift_shift_neg]
    simp only [shiftCond, shift_shift_neg]
    rw [show G.shift z (rep G v) = v from shift_zc G v]

end Flux

/-! ### The harmonic coordinates of an environment -/

section Phi

variable {Λ : ℝ} {ν : Measure (Cond V)} [IsProbabilityMeasure ν]

variable (G) in
/-- A walk between two vertices (the graph is connected). -/
def walkFrom (x y : V) : G.graph.Walk x y := Classical.choice (G.connected.preconnected x y)

variable (G Λ ν) in
/-- The harmonic coordinates in the environment `a`, normalized at `o`. -/
def PhiE (o : V) (a : Cond V) (x : V) : Fin 2 → ℝ := fun k =>
  (G.pos x k - G.pos o k) + wsum G (cg Λ ν k) a (walkFrom G o x) -
    wsum G (cg Λ ν k) a (walkFrom G o o)

theorem PhiE_o (o : V) (a : Cond V) : PhiE G Λ ν o a o = 0 := by
  funext k; simp [PhiE]

/-- On cycle-free environments, the increments of the coordinates are the sums of `e_k + g^k`. -/
theorem PhiE_sub {o : V} {a : Cond V} (k : Fin 2) (hc : Cyc (cg (G := G) Λ ν k) a) {x y : V}
    (p : G.graph.Walk x y) :
    PhiE G Λ ν o a y k - PhiE G Λ ν o a x k = wsum G (fullF G Λ ν k) a p := by
  have h1 := wsum_indep hc (walkFrom G o y) ((walkFrom G o x).append p)
  rw [wsum_append] at h1
  have h2 := wsum_add (unitF G k) (cg Λ ν k) a p
  rw [show (fun p => unitF G k p + cg Λ ν k p) = fullF G Λ ν k from rfl, wsum_unitF] at h2
  simp only [PhiE]
  rw [h2, h1]; ring

theorem PhiE_adj {o : V} {a : Cond V} (k : Fin 2) (hc : Cyc (cg (G := G) Λ ν k) a) {x y : V}
    (h : G.graph.Adj x y) :
    PhiE G Λ ν o a y k - PhiE G Λ ν o a x k = fieldAt G (fullF G Λ ν k) a x y := by
  rw [PhiE_sub k hc (SimpleGraph.Walk.cons h SimpleGraph.Walk.nil), wsum_cons, wsum_nil,
    add_zero]

/-- **The coordinates are harmonic** on the environments with the almost sure properties. -/
theorem PhiE_harmonic {o : V} {a : Cond V} (ha : GraphCondBounds G.graph Λ a) (k : Fin 2)
    (hc : ∀ z, Cyc (cg (G := G) Λ ν k) (shiftCond G z a))
    (hd : ∀ z, ∀ r ∈ R₀ G, divF G Λ ν k r (shiftCond G z a) = 0) :
    GraphHarmonic G.graph a (fun v => PhiE G Λ ν o a v k) := by
  intro v
  rw [← vertex_harmonic k ha (fun z => cyc_fullF k (hc z)) hd v]
  refine Finset.sum_congr rfl fun w hw => ?_
  have hc0 := hc 0
  rw [shiftCond_zero] at hc0
  rw [PhiE_adj k hc0 ((SimpleGraph.mem_neighborFinset _ _ _).1 hw)]

variable (G) in
/-- The translation by `z` as a graph homomorphism. -/
def shiftHom (z : Pt 2) : G.graph →g G.graph := ⟨G.shift z, fun h => (G.shift_adj z _ _).2 h⟩

theorem wsum_map (F : Cond V × Dart0 G → ℝ) (a : Cond V) (z : Pt 2) {x y : V}
    (p : G.graph.Walk x y) : wsum G F a (p.map (shiftHom G z)) = wsum G F (shiftCond G z a) p := by
  induction p with
  | nil => simp [wsum_nil]
  | cons h p ih =>
    rw [SimpleGraph.Walk.map_cons, wsum_cons, wsum_cons, ih]
    congr 1
    exact fieldAt_shift G F z a _ _

/-- The increments of the coordinates are equivariant. -/
theorem PhiE_incr_shift {o : V} {a : Cond V} (k : Fin 2) (z : Pt 2)
    (hc : Cyc (cg (G := G) Λ ν k) a) (hc' : Cyc (cg (G := G) Λ ν k) (shiftCond G z a)) (v w : V) :
    PhiE G Λ ν o a (G.shift z w) k - PhiE G Λ ν o a (G.shift z v) k =
      PhiE G Λ ν o (shiftCond G z a) w k - PhiE G Λ ν o (shiftCond G z a) v k := by
  have h1 : PhiE G Λ ν o a (G.shift z w) k - PhiE G Λ ν o a (G.shift z v) k =
      wsum G (fullF G Λ ν k) a ((walkFrom G v w).map (shiftHom G z)) := PhiE_sub k hc _
  rw [h1, PhiE_sub k hc' (walkFrom G v w), wsum_map]

theorem measurable_fieldAt {F : Cond V × Dart0 G → ℝ} (hF : Measurable F) (x y : V) :
    Measurable fun a => fieldAt G F a x y := by
  unfold fieldAt
  split_ifs
  · exact hF.comp ((measurable_shiftCond G _).prodMk measurable_const)
  · exact measurable_const

theorem measurable_wsum {F : Cond V × Dart0 G → ℝ} (hF : Measurable F) {x y : V}
    (p : G.graph.Walk x y) : Measurable fun a => wsum G F a p := by
  induction p with
  | nil => simp only [wsum_nil]; exact measurable_const
  | cons h p ih => simp only [wsum_cons]; exact (measurable_fieldAt hF _ _).add ih

theorem measurable_PhiE (o x : V) (k : Fin 2) :
    Measurable fun a => PhiE G Λ ν o a x k := by
  simp only [PhiE]
  exact (measurable_const.add (measurable_wsum (measurable_cg k) _)).sub
    (measurable_wsum (measurable_cg k) _)

/-- **The almost sure properties of the corrector**, at all translates of the environment. -/
theorem good_ae (hΛ : 1 ≤ Λ) (hν : ∀ z, ν.map (shiftCond G z) = ν) :
    ∀ᵐ a ∂ν, ∀ k : Fin 2, ∀ z : Pt 2, Cyc (cg (G := G) Λ ν k) (shiftCond G z a) ∧
      ∀ r : V, divF G Λ ν k r (shiftCond G z a) = 0 := by
  haveI := countable_vertices G
  rw [ae_all_iff]; intro k
  rw [ae_all_iff]; intro z
  refine (((mp_shift hν z).quasiMeasurePreserving.ae (corr_cycle hΛ hν k)).and ?_)
  rw [ae_all_iff]; intro r
  exact (mp_shift hν z).quasiMeasurePreserving.ae (div_ae hΛ hν k r)

end Phi

end StationaryHarmonic.Lattice.PlanarPeriodic.CorrAux
