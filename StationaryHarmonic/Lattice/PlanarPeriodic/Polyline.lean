import StationaryHarmonic.Lattice.Defs

/-!
# Polygonal arcs are chains of segments

A simple arc whose range is a finite union of segments runs along a segment between any two
consecutive parameters at which it meets a break point (an end of a segment, or a point where two
segments meet in a single point): `PolyAux.piece_image`. Used for the sides of an edge arc
(`drawingRotation_separatesCycles`, `drawingRotation_faceLength`).
-/

noncomputable section

namespace StationaryHarmonic.Lattice.PlanarPeriodic.PolyAux

open Metric Set

/-- The determinant of two vectors of the plane. -/
def det (d v : Plane) : ℝ := d 0 * v 1 - d 1 * v 0

theorem det_sub (d v w : Plane) : det d (v - w) = det d v - det d w := by
  simp only [det, Pi.sub_apply]; ring

theorem det_add (d v w : Plane) : det d (v + w) = det d v + det d w := by
  simp only [det, Pi.add_apply]; ring

theorem det_smul (d v : Plane) (c : ℝ) : det d (c • v) = c * det d v := by
  simp only [det, Pi.smul_apply, smul_eq_mul]; ring

theorem det_swap (a b : Plane) : det a b = - det b a := by simp only [det]; ring

theorem det_self (a : Plane) : det a a = 0 := by simp only [det]; ring

/-- The identity `det(a, b) c + det(b, c) a + det(c, a) b = 0` of the plane. -/
theorem det_cycle (a b c : Plane) : det a b • c + det b c • a + det c a • b = 0 := by
  funext i; fin_cases i <;> simp [det] <;> ring

/-- Two vectors parallel to a nonzero vector are parallel. -/
theorem det_zero_of {a b c : Plane} (ha : a ≠ 0) (hab : det a b = 0) (hca : det c a = 0) :
    det b c = 0 := by
  have h := det_cycle a b c
  rw [hab, hca, zero_smul, zero_smul, zero_add, add_zero] at h
  exact (smul_eq_zero.1 h).resolve_right ha

theorem seg_det {a b z : Plane} (hz : z ∈ segment ℝ a b) : det (b - a) (z - a) = 0 := by
  rw [segment_eq_image'] at hz
  obtain ⟨θ, -, rfl⟩ := hz
  simp only [det, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem det_three {a b z w y : Plane} (hz : z ∈ segment ℝ a b) (hw : w ∈ segment ℝ a b)
    (hy : y ∈ segment ℝ a b) : det (w - z) (y - z) = 0 := by
  rw [segment_eq_image'] at hz hw hy
  obtain ⟨θ, -, rfl⟩ := hz
  obtain ⟨θ', -, rfl⟩ := hw
  obtain ⟨θ'', -, rfl⟩ := hy
  simp only [det, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem isClosed_seg (a b : Plane) : IsClosed (segment ℝ a b) := by
  have : IsCompact (segment ℝ a b) := by
    rw [segment_eq_image']; exact isCompact_Icc.image (by fun_prop)
  exact this.isClosed

/-- The union of a list of segments. -/
def poly (L : List (Plane × Plane)) : Set Plane := ⋃ p ∈ L, segment ℝ p.1 p.2

/-- The break points of a list of segments: their ends, and the points where two of them meet in
a single point. -/
def brk (L : List (Plane × Plane)) : Set Plane :=
  (⋃ p ∈ L, {p.1, p.2}) ∪ ⋃ p ∈ L, ⋃ q ∈ L, {z | segment ℝ p.1 p.2 ∩ segment ℝ q.1 q.2 = {z}}

theorem brk_finite (L : List (Plane × Plane)) : (brk L).Finite := by
  refine Set.Finite.union ?_ ?_
  · exact L.finite_toSet.biUnion fun p _ => Set.toFinite _
  · refine L.finite_toSet.biUnion fun p _ => L.finite_toSet.biUnion fun q _ => ?_
    refine Set.Subsingleton.finite ?_
    intro z hz z' hz'
    have h1 : segment ℝ p.1 p.2 ∩ segment ℝ q.1 q.2 = {z} := hz
    have h2 : segment ℝ p.1 p.2 ∩ segment ℝ q.1 q.2 = {z'} := hz'
    exact Set.singleton_eq_singleton_iff.1 (h1.symm.trans h2)

/-- **Near a point that is not a break point, a polygonal set lies on a line.** -/
theorem local_line {L : List (Plane × Plane)} {z : Plane} (hz : z ∈ poly L) (hzb : z ∉ brk L) :
    ∃ ε > 0, ∃ d : Plane, d ≠ 0 ∧ ∀ y ∈ poly L, dist y z < ε → det d (y - z) = 0 := by
  classical
  simp only [poly, Set.mem_iUnion] at hz
  obtain ⟨σ, hσ, hzσ⟩ := hz
  have hnotend : ∀ p ∈ L, z ≠ p.1 ∧ z ≠ p.2 := fun p hp => by
    refine ⟨fun h => hzb (Or.inl ?_), fun h => hzb (Or.inl ?_)⟩ <;>
      simp only [Set.mem_iUnion] <;> exact ⟨p, hp, by simp [h]⟩
  have hnotone : ∀ p ∈ L, ∀ q ∈ L, segment ℝ p.1 p.2 ∩ segment ℝ q.1 q.2 ≠ {z} :=
    fun p hp q hq h => hzb (Or.inr (by simp only [Set.mem_iUnion]; exact ⟨p, hp, q, hq, h⟩))
  have hd : σ.2 - σ.1 ≠ 0 := by
    intro h
    have : σ.2 = σ.1 := sub_eq_zero.1 h
    rw [this, segment_same] at hzσ
    exact (hnotend σ hσ).1 hzσ
  -- the segments not through `z` are far
  set C := ⋃ p ∈ {p | p ∈ L ∧ z ∉ segment ℝ p.1 p.2}, segment ℝ p.1 p.2
  have hC : IsClosed C :=
    (L.finite_toSet.subset fun p hp => hp.1).isClosed_biUnion fun p _ => isClosed_seg _ _
  have hzC : z ∉ C := by
    simp only [C, Set.mem_iUnion]; rintro ⟨p, ⟨-, hp⟩, hzp⟩; exact hp hzp
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hC.isOpen_compl z hzC
  refine ⟨ε, hε, σ.2 - σ.1, hd, fun y hy hyz => ?_⟩
  simp only [poly, Set.mem_iUnion] at hy
  obtain ⟨τ, hτ, hyτ⟩ := hy
  by_cases hzτ : z ∈ segment ℝ τ.1 τ.2
  · -- a second common point of `σ` and `τ`
    obtain ⟨w, ⟨hwσ, hwτ⟩, hwz⟩ : ∃ w ∈ segment ℝ σ.1 σ.2 ∩ segment ℝ τ.1 τ.2, w ≠ z := by
      by_contra hno
      push Not at hno
      apply hnotone σ hσ τ hτ
      ext w; constructor
      · intro hw; exact hno w hw
      · rintro rfl; exact ⟨hzσ, hzτ⟩
    have h1 : det (w - z) (y - z) = 0 := det_three hzτ hwτ hyτ
    have h2 : det (σ.2 - σ.1) (w - z) = 0 := by
      rw [show w - z = (w - σ.1) - (z - σ.1) by abel, det_sub, seg_det hwσ, seg_det hzσ, sub_zero]
    have h3 := det_zero_of (sub_ne_zero.2 hwz) h1 h2
    rw [det_swap, h3, neg_zero]
  · exact absurd (show y ∈ C by simp only [C, Set.mem_iUnion]; exact ⟨τ, ⟨hτ, hzτ⟩, hyτ⟩)
      (hball (by rw [mem_ball]; exact hyz))

/-- A vector parallel to `d` is a multiple of `d`, read off a nonzero coordinate. -/
theorem eq_smul_of_det {d v : Plane} {i : Fin 2} (hdi : d i ≠ 0) (h : det d v = 0) :
    v = (v i / d i) • d := by
  simp only [det] at h
  funext j
  simp only [Pi.smul_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp at hdi ⊢ <;> field_simp <;> linarith

theorem image_line_uIcc (z₀ d : Plane) (a b : ℝ) :
    (fun c : ℝ => z₀ + c • d) '' uIcc a b = segment ℝ (z₀ + a • d) (z₀ + b • d) := by
  rw [← segment_eq_uIcc, segment_eq_image', segment_eq_image', Set.image_image]
  congr 1; funext θ; funext j
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring

/-- The points of the curve near `γ s` lie on the line through `z₀` with direction `d`. -/
def OnLine (γ : ℝ → Plane) (t t' : ℝ) (z₀ d : Plane) (s : ℝ) : Prop :=
  ∃ ε > 0, ∀ s' ∈ Ioo t t', dist (γ s') (γ s) < ε → det d (γ s' - z₀) = 0

theorem exists_near {γ : ℝ → Plane} (hγ : Continuous γ) {t t' s : ℝ} (hs : s ∈ Ioo t t')
    {ε : ℝ} (hε : 0 < ε) : ∃ s'' ∈ Ioo t t', s'' ≠ s ∧ dist (γ s'') (γ s) < ε := by
  obtain ⟨δ, hδ, hδb⟩ := Metric.continuous_iff.1 hγ s ε hε
  obtain ⟨δ', hδ', hδ'b⟩ := Metric.isOpen_iff.1 isOpen_Ioo s hs
  set η := min δ δ' / 2
  have hη : 0 < η := by positivity
  have hηd : dist (s + η) s < min δ δ' := by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hη]; simp only [η]; linarith [lt_min hδ hδ']
  refine ⟨s + η, hδ'b (lt_of_lt_of_le hηd (min_le_right _ _)), by linarith,
    hδb _ (lt_of_lt_of_le hηd (min_le_left _ _))⟩

/-- **A simple polygonal arc runs along a segment between consecutive break parameters.** -/
theorem piece_image {L : List (Plane × Plane)} {γ : ℝ → Plane} (hγ : Continuous γ) {t t' : ℝ}
    (htt : t < t') (hinj : InjOn γ (Icc t t')) (hA : ∀ s ∈ Ioo t t', γ s ∈ poly L)
    (hbrk : ∀ s ∈ Ioo t t', γ s ∉ brk L) : γ '' Icc t t' = segment ℝ (γ t) (γ t') := by
  have hm : (t + t') / 2 ∈ Ioo t t' := ⟨by linarith, by linarith⟩
  set z₀ := γ ((t + t') / 2)
  obtain ⟨ε₀, hε₀, d, hd, hline⟩ := local_line (hA _ hm) (hbrk _ hm)
  set U := {s | s ∈ Ioo t t' ∧ OnLine γ t t' z₀ d s}
  have hUo : IsOpen U := by
    rw [Metric.isOpen_iff]
    rintro s ⟨hs, ε, hε, hsε⟩
    obtain ⟨δ, hδ, hδb⟩ := Metric.continuous_iff.1 hγ s (ε / 2) (by positivity)
    obtain ⟨δ', hδ', hδ'b⟩ := Metric.isOpen_iff.1 isOpen_Ioo s hs
    refine ⟨min δ δ', lt_min hδ hδ', fun s'' hs'' => ⟨hδ'b (ball_subset_ball (min_le_right _ _)
      hs''), ε / 2, by positivity, fun s' hs' hd' => hsε s' hs' ?_⟩⟩
    have := hδb s'' (lt_of_lt_of_le hs'' (min_le_left _ _))
    linarith [dist_triangle (γ s') (γ s'') (γ s)]
  have hmU : (t + t') / 2 ∈ U :=
    ⟨hm, ε₀, hε₀, fun s' hs' hd' => hline _ (hA s' hs') hd'⟩
  have hcl : closure U ∩ Ioo t t' ⊆ U := by
    rintro s ⟨hsU, hs⟩
    obtain ⟨ε₁, hε₁, d₁, hd₁, hline₁⟩ := local_line (hA s hs) (hbrk s hs)
    obtain ⟨δ, hδ, hδb⟩ := Metric.continuous_iff.1 hγ s (ε₁ / 2) (by positivity)
    obtain ⟨s', ⟨hs', ε', hε', hs'ε⟩, hss'⟩ := Metric.mem_closure_iff.1 hsU δ hδ
    have h1 : dist (γ s') (γ s) < ε₁ / 2 := hδb s' (by rw [dist_comm]; exact hss')
    obtain ⟨s'', hs'', hne, hd''⟩ := exists_near hγ hs' (lt_min hε' (half_pos hε₁))
    have hv : γ s'' - γ s' ≠ 0 := sub_ne_zero.2 fun h =>
      hne (hinj (Ioo_subset_Icc_self hs'') (Ioo_subset_Icc_self hs') h)
    have e1 : det d (γ s' - z₀) = 0 := hs'ε s' hs' (by rw [dist_self]; exact hε')
    have e2 : det d (γ s'' - z₀) = 0 := hs'ε s'' hs'' (lt_of_lt_of_le hd'' (min_le_left _ _))
    have e3 : det d₁ (γ s' - γ s) = 0 := hline₁ _ (hA s' hs') (by linarith)
    have e4 : det d₁ (γ s'' - γ s) = 0 := hline₁ _ (hA s'' hs'') (by
      linarith [dist_triangle (γ s'') (γ s') (γ s), min_le_right ε' (ε₁ / 2)])
    have f1 : det d (γ s'' - γ s') = 0 := by
      rw [show γ s'' - γ s' = (γ s'' - z₀) - (γ s' - z₀) by abel, det_sub, e1, e2, sub_zero]
    have f2 : det d₁ (γ s'' - γ s') = 0 := by
      rw [show γ s'' - γ s' = (γ s'' - γ s) - (γ s' - γ s) by abel, det_sub, e3, e4, sub_zero]
    have f3 : det d d₁ = 0 := det_zero_of hv (by rw [det_swap, f1, neg_zero]) f2
    refine ⟨hs, ε₁, hε₁, fun y hy hyd => ?_⟩
    have g1 : det d₁ (γ y - γ s') = 0 := by
      rw [show γ y - γ s' = (γ y - γ s) - (γ s' - γ s) by abel, det_sub, e3,
        hline₁ _ (hA y hy) hyd, sub_zero]
    have g2 := det_zero_of hd₁ g1 f3
    rw [show γ y - z₀ = (γ y - γ s') + (γ s' - z₀) by abel, det_add, e1, det_swap, g2]; simp
  have hsub : Ioo t t' ⊆ U :=
    isPreconnected_Ioo.subset_of_closure_inter_subset hUo ⟨_, hm, hmU⟩ hcl
  -- the whole closed piece lies on the line
  have hIoo : ∀ s ∈ Ioo t t', det d (γ s - z₀) = 0 := fun s hs => by
    obtain ⟨-, ε, hε, h⟩ := hsub hs
    exact h s hs (by rw [dist_self]; exact hε)
  have hIcc : ∀ s ∈ Icc t t', det d (γ s - z₀) = 0 := by
    have hc : IsClosed {s | det d (γ s - z₀) = 0} :=
      isClosed_eq (by simp only [det]; fun_prop) continuous_const
    intro s hs
    rw [← closure_Ioo htt.ne] at hs
    exact (hc.closure_subset_iff.2 hIoo) hs
  -- a coordinate along the line
  obtain ⟨i, hdi⟩ : ∃ i, d i ≠ 0 := by
    by_contra h; push Not at h; exact hd (funext h)
  set lam : ℝ → ℝ := fun s => (γ s - z₀) i / d i
  have heq : EqOn γ (fun s => z₀ + lam s • d) (Icc t t') := fun s hs => by
    have := eq_smul_of_det hdi (hIcc s hs)
    simp only [lam]; rw [← this]; abel
  have hlc : ContinuousOn lam (Icc t t') :=
    ((continuous_apply i).comp (hγ.sub continuous_const)).div_const _ |>.continuousOn
  have hli : InjOn lam (Icc t t') := fun s hs s' hs' h =>
    hinj hs hs' (by rw [heq hs, heq hs']; simp only [h])
  have huIcc : uIcc t t' = Icc t t' := uIcc_of_le htt.le
  have himg : lam '' Icc t t' = uIcc (lam t) (lam t') := by
    rw [← huIcc]
    rcases hlc.strictMonoOn_of_injOn_Icc' htt.le hli with h | h
    · exact (huIcc ▸ hlc).image_uIcc_of_monotoneOn (huIcc ▸ h.monotoneOn)
    · exact (huIcc ▸ hlc).image_uIcc_of_antitoneOn (huIcc ▸ h.antitoneOn)
  rw [heq.image_eq, show (fun s => z₀ + lam s • d) = (fun c => z₀ + c • d) ∘ lam from rfl,
    Set.image_comp, himg, image_line_uIcc]
  exact congrArg₂ _ (heq ⟨le_rfl, htt.le⟩).symm (heq ⟨htt.le, le_rfl⟩).symm

/-- **A simple polygonal arc is a chain of segments.** -/
theorem chain_exists {L : List (Plane × Plane)} {Γ : ℝ → Plane} (hΓ : Continuous Γ)
    (hinj : InjOn Γ (Icc 0 1)) (hA : Γ '' Icc 0 1 = poly L) :
    ∃ m : ℕ, ∃ t : ℕ → ℝ, 0 < m ∧ t 0 = 0 ∧ t m = 1 ∧ (∀ j < m, t j < t (j + 1)) ∧
      ∀ j < m, Γ '' Icc (t j) (t (j + 1)) = segment ℝ (Γ (t j)) (Γ (t (j + 1))) := by
  classical
  set S := {s | s ∈ Icc (0 : ℝ) 1 ∧ Γ s ∈ brk L} ∪ {0, 1}
  have hSf : S.Finite := by
    refine Set.Finite.union ?_ (Set.toFinite _)
    refine Set.Finite.of_finite_image ((brk_finite L).subset ?_) (hinj.mono fun s hs => hs.1)
    rintro _ ⟨s, hs, rfl⟩; exact hs.2
  set T := hSf.toFinset
  have hT : ∀ s, s ∈ T ↔ s ∈ S := fun s => Set.Finite.mem_toFinset _
  have h0 : (0 : ℝ) ∈ T := (hT 0).2 (Or.inr (by simp))
  have h1 : (1 : ℝ) ∈ T := (hT 1).2 (Or.inr (by simp))
  have hTI : ∀ s ∈ T, s ∈ Icc (0 : ℝ) 1 := by
    intro s hs; rcases (hT s).1 hs with h | h
    · exact h.1
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
      rcases h with rfl | rfl <;> simp
  have hcard : 2 ≤ T.card := by
    have : ({0, 1} : Finset ℝ) ⊆ T := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl; exacts [h0, h1]
    calc 2 = ({0, 1} : Finset ℝ).card := by rw [Finset.card_pair (by norm_num)]
      _ ≤ T.card := Finset.card_le_card this
  set f := T.orderEmbOfFin rfl
  set t : ℕ → ℝ := fun j => if h : j < T.card then f ⟨j, h⟩ else 1
  have htf : ∀ j (h : j < T.card), t j = f ⟨j, h⟩ := fun j h => by simp only [t, dif_pos h]
  have hfT : ∀ i, f i ∈ T := fun i => Finset.orderEmbOfFin_mem T rfl i
  refine ⟨T.card - 1, t, by omega, ?_, ?_, ?_, ?_⟩
  · rw [htf 0 (by omega), Finset.orderEmbOfFin_zero rfl (by omega)]
    exact le_antisymm (Finset.min'_le _ _ h0) (Finset.le_min' _ _ _ fun y hy => (hTI y hy).1)
  · rw [htf _ (by omega), Finset.orderEmbOfFin_last rfl (by omega)]
    exact le_antisymm (Finset.max'_le _ _ _ fun y hy => (hTI y hy).2) (Finset.le_max' _ _ h1)
  · intro j hj
    rw [htf j (by omega), htf (j + 1) (by omega)]
    exact f.strictMono (Fin.mk_lt_mk.2 (by omega))
  · intro j hj
    rw [htf j (by omega), htf (j + 1) (by omega)]
    have hlt : f ⟨j, by omega⟩ < f ⟨j + 1, by omega⟩ := f.strictMono (Fin.mk_lt_mk.2 (by omega))
    have hI1 := hTI _ (hfT ⟨j, by omega⟩)
    have hI2 := hTI _ (hfT ⟨j + 1, by omega⟩)
    refine piece_image (L := L) hΓ hlt (hinj.mono (Icc_subset_Icc hI1.1 hI2.2)) ?_ ?_
    · intro s hs; rw [← hA]; exact ⟨s, ⟨hI1.1.trans hs.1.le, hs.2.le.trans hI2.2⟩, rfl⟩
    · intro s hs hb
      have hsT : s ∈ T := (hT s).2 (Or.inl ⟨⟨hI1.1.trans hs.1.le, hs.2.le.trans hI2.2⟩, hb⟩)
      obtain ⟨i, hi⟩ : ∃ i, f i = s := by
        have : s ∈ Set.range f := by rw [Finset.range_orderEmbOfFin]; exact hsT
        exact this
      have ha : (⟨j, by omega⟩ : Fin T.card) < i := by
        have := hs.1; rw [← hi] at this; exact f.lt_iff_lt.1 this
      have hb' : i < (⟨j + 1, by omega⟩ : Fin T.card) := by
        have := hs.2; rw [← hi] at this; exact f.lt_iff_lt.1 this
      rw [Fin.lt_def] at ha hb'
      simp only at ha hb'
      omega

end StationaryHarmonic.Lattice.PlanarPeriodic.PolyAux
