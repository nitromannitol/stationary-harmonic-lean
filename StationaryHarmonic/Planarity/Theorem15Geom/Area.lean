import StationaryHarmonic.Planarity.Theorem15Geom.Sides

/-!
# Theorem 1.5, Step 2: the areas of the rectangles

Paper, in the numbering of `Planarity/Defs.lean`: proof of Theorem 1.5, Step 2: "If `ℓ_e > 0`, a side of
`T_e` meets `B_{2R}` in a segment of length `ℓ_e ≤ 4R`. The side lengths of `T_e` have ratio
`a(e) ∈ [λ⁻¹, λ]`, so `T_e` contains a rectangle of area `ℓ_e²/λ` inside `B_{6R}`. Since the
rectangles `T_e` have disjoint interiors, `Σ_e ℓ_e² ≤ λ(12R)²`." The rectangle is open and lies in
the interior of `T_e`; Lebesgue measure on `ℝ × ℝ` gives the sum.

| Lean | Paper |
| --- | --- |
| `exists_sub_interval` | a segment of length `m ≤ 4R` across `T_e`, starting from a side meeting `B_{2R}`, stays in `B_{6R}` |
| `core_intervals` | the two sides of that rectangle: the segment of length `ℓ_e` and a segment of length `≥ ℓ_e/λ` across `T_e` (side ratio `a(e) ∈ [λ⁻¹, λ]`) |
| `exists_subrect` | `T_e` contains a rectangle of area `ℓ_e²/λ` inside `B_{6R}` |
| `sum_sideLen_sq_le` | `Σ_e ℓ_e² ≤ λ(12R)²` |
-/

noncomputable section

open Finset MeasureTheory

namespace StationaryHarmonic.Planarity.Theorem15GeomAux

open StationaryHarmonic.Homogenization

/-- A segment of length `m ≤ min (δ - γ) (2r)` inside `[γ, δ]`, next to `t ∈ [γ, δ]` with
`|t - o| ≤ r`, lies in `[o - 3r, o + 3r]`. -/
theorem exists_sub_interval {γ δ t o r m : ℝ} (ht : t ∈ Set.Icc γ δ) (hto : |t - o| ≤ r)
    (hm0 : 0 ≤ m) (hm : m ≤ δ - γ) (hmr : m ≤ 2 * r) :
    ∃ c', γ ≤ c' ∧ c' + m ≤ δ ∧ o - 3 * r ≤ c' ∧ c' + m ≤ o + 3 * r := by
  obtain ⟨h1, h2⟩ := abs_le.1 hto
  refine ⟨min t (δ - m), le_min ht.1 (by linarith), by linarith [min_le_right t (δ - m)],
    le_min (by linarith) (by linarith [ht.2]), by linarith [min_le_left t (δ - m)]⟩

theorem interior_rect (h g : Pt 2 → ℝ) (x y : Pt 2) :
    interior (rect h g x y) =
      Set.Ioo (min (h x) (h y)) (max (h x) (h y)) ×ˢ
        Set.Ioo (min (g (rightFace x y)) (g (leftFace x y)))
          (max (g (rightFace x y)) (g (leftFace x y))) := by
  rw [rect, interior_prod_eq, Set.uIcc, Set.uIcc, interior_Icc, interior_Icc]

theorem volume_Ioo_prod (a b c d : ℝ) :
    volume (Set.Ioo a b ×ˢ Set.Ioo c d) = ENNReal.ofReal (b - a) * ENNReal.ofReal (d - c) := by
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]

/-- The one-dimensional core of `exists_subrect`: a side `[α, β]` meeting `[o₁ - r, o₁ + r]` in a
segment of length `ℓ`, at a position `t ∈ [γ, δ]` with `|t - o₂| ≤ r`, gives intervals `(p, q)` along
the side and `(c', c' + m)` across it, inside the rectangle and the square of half-side `3r`, with
`ℓ²/λ ≤ (q - p) m`. -/
theorem core_intervals {Λ α β γ δ t o₁ o₂ r : ℝ} (hΛ : 1 ≤ Λ) (hr : 0 ≤ r) (hab : α ≤ β)
    (ht : t ∈ Set.Icc γ δ) (hto : |t - o₂| ≤ r) (hrat : β - α ≤ Λ * (δ - γ)) :
    ∃ p q c' m : ℝ, Set.Ioo p q ⊆ Set.Ioo α β ∧ Set.Ioo p q ⊆ Set.Icc (o₁ - 3 * r) (o₁ + 3 * r) ∧
      Set.Ioo c' (c' + m) ⊆ Set.Ioo γ δ ∧ Set.Ioo c' (c' + m) ⊆ Set.Icc (o₂ - 3 * r) (o₂ + 3 * r) ∧
      0 ≤ q - p ∧ 0 ≤ m ∧ (clampTo o₁ r β - clampTo o₁ r α) ^ 2 / Λ ≤ (q - p) * m := by
  set p := clampTo o₁ r α
  set q := clampTo o₁ r β
  have hpm := clampTo_mem (o := o₁) hr α
  have hqm := clampTo_mem (o := o₁) hr β
  have hℓ0 : 0 ≤ q - p := sub_nonneg.2 (clampTo_mono hab)
  have hℓW : q - p ≤ β - α := (le_abs_self _).trans
    (abs_clampTo_sub_le.trans (abs_of_nonneg (sub_nonneg.2 hab)).le)
  have hΛ0 : 0 < Λ := by linarith
  set m := min (δ - γ) (q - p)
  have hγδ : γ ≤ δ := ht.1.trans ht.2
  have hm0 : 0 ≤ m := le_min (by linarith) hℓ0
  obtain ⟨c', h1, h2, h3, h4⟩ := exists_sub_interval ht hto hm0 (min_le_left _ _)
    ((min_le_right _ _).trans (by linarith))
  refine ⟨p, q, c', m, fun u hu => ?_, fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩,
    fun w hw => ⟨by linarith [hw.1], by linarith [hw.2]⟩,
    fun w hw => ⟨by linarith [hw.1], by linarith [hw.2]⟩, hℓ0, hm0, ?_⟩
  · obtain ⟨hαp, hqβ⟩ := clampTo_bounds hab (hu.1.trans hu.2)
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  · have hle : (q - p) / Λ ≤ m := le_min
      ((div_le_iff₀ hΛ0).2 (by nlinarith)) (div_le_self hℓ0 hΛ)
    calc (q - p) ^ 2 / Λ = (q - p) * ((q - p) / Λ) := by ring
      _ ≤ (q - p) * m := mul_le_mul_of_nonneg_left hle hℓ0

theorem abs_clampTo_sub_eq (o r a b : ℝ) :
    |clampTo o r b - clampTo o r a| = clampTo o r (max a b) - clampTo o r (min a b) := by
  rcases le_total a b with hab | hab
  · rw [max_eq_right hab, min_eq_left hab, abs_of_nonneg (sub_nonneg.2 (clampTo_mono hab))]
  · rw [max_eq_left hab, min_eq_right hab, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.2 (clampTo_mono hab))]

/-- **Areas.** `T_e` contains an open rectangle of area at least `ℓ_e²/λ` inside `B_{6R}`. -/
theorem exists_subrect {Λ : ℝ} (hΛ : 1 ≤ Λ) {c : Pt 2 → Fin 2 → ℝ} {h g : Pt 2 → ℝ}
    (hc : CondBounds Λ c) (hd : DualEq c h g) (s : ℝ) {R : ℝ} (hR : 0 ≤ R) (x : Pt 2) (j : Fin 2) :
    ∃ O : Set (ℝ × ℝ), MeasurableSet O ∧ O ⊆ interior (rect h g x (x + unitVec j)) ∧
      O ⊆ boxB s (6 * R) ∧ ENNReal.ofReal (sideLen h g s R x j ^ 2 / Λ) ≤ volume O := by
  have hrat := abs_g_sub_eq hΛ hc hd x j
  have hcb := hc x j
  have hΛ0 : 0 < Λ := by linarith
  have h2R : (0 : ℝ) ≤ 2 * R := by linarith
  unfold sideLen
  rw [interior_rect]
  generalize g (rightFace x (x + unitVec j)) = gR at hrat ⊢
  generalize g (leftFace x (x + unitVec j)) = gL at hrat ⊢
  generalize h x = a at hrat ⊢
  generalize h (x + unitVec j) = b at hrat ⊢
  generalize c x j = κ at hrat hcb
  have hκ : 1 ≤ Λ * κ := by rw [mul_comm]; exact (inv_le_iff_one_le_mul₀ hΛ0).1 hcb.1
  have hW : max a b - min a b = |b - a| := max_sub_min_eq_abs a b
  have hH : max gR gL - min gR gL = |gL - gR| := max_sub_min_eq_abs gR gL
  have hWH : max a b - min a b ≤ Λ * (max gR gL - min gR gL) := by
    rw [hW, hH, hrat]; nlinarith [abs_nonneg (b - a)]
  have hHW : max gR gL - min gR gL ≤ Λ * (max a b - min a b) := by
    rw [hW, hH, hrat]; exact mul_le_mul_of_nonneg_right hcb.2 (abs_nonneg _)
  have hempty : ENNReal.ofReal ((0 : ℝ) ^ 2 / Λ) ≤ volume (∅ : Set (ℝ × ℝ)) := by simp
  have horiz : ∀ t ∈ Set.Icc (min gR gL) (max gR gL), ∃ O : Set (ℝ × ℝ), MeasurableSet O ∧
      O ⊆ Set.Ioo (min a b) (max a b) ×ˢ Set.Ioo (min gR gL) (max gR gL) ∧
      O ⊆ boxB s (6 * R) ∧ ENNReal.ofReal (segLen 0 (2 * R) |t - s| a b ^ 2 / Λ) ≤ volume O := by
    intro t ht
    unfold segLen
    split_ifs with hts
    · rw [abs_clampTo_sub_eq]
      obtain ⟨p, q, c', m, hpq1, hpq2, hc1, hc2, hℓ0, -, hA⟩ :=
        core_intervals (o₁ := 0) hΛ h2R min_le_max ht hts hWH
      refine ⟨Set.Ioo p q ×ˢ Set.Ioo c' (c' + m), measurableSet_Ioo.prod measurableSet_Ioo,
        Set.prod_mono hpq1 hc1, ?_, ?_⟩
      · rintro ⟨u, w⟩ ⟨hu, hw⟩
        obtain ⟨hu1, hu2⟩ := hpq2 hu
        obtain ⟨hw1, hw2⟩ := hc2 hw
        exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
      · rw [volume_Ioo_prod, ← ENNReal.ofReal_mul hℓ0, add_sub_cancel_left]
        exact ENNReal.ofReal_le_ofReal hA
    · exact ⟨∅, MeasurableSet.empty, Set.empty_subset _, Set.empty_subset _, hempty⟩
  have vert : ∀ t ∈ Set.Icc (min a b) (max a b), ∃ O : Set (ℝ × ℝ), MeasurableSet O ∧
      O ⊆ Set.Ioo (min a b) (max a b) ×ˢ Set.Ioo (min gR gL) (max gR gL) ∧
      O ⊆ boxB s (6 * R) ∧ ENNReal.ofReal (segLen s (2 * R) |t| gR gL ^ 2 / Λ) ≤ volume O := by
    intro t ht
    unfold segLen
    split_ifs with hts
    · rw [abs_clampTo_sub_eq]
      obtain ⟨p, q, c', m, hpq1, hpq2, hc1, hc2, -, hm0, hA⟩ :=
        core_intervals (o₁ := s) (o₂ := 0) hΛ h2R min_le_max ht (by rwa [sub_zero]) hHW
      refine ⟨Set.Ioo c' (c' + m) ×ˢ Set.Ioo p q, measurableSet_Ioo.prod measurableSet_Ioo,
        Set.prod_mono hc1 hpq1, ?_, ?_⟩
      · rintro ⟨u, w⟩ ⟨hu, hw⟩
        obtain ⟨hu1, hu2⟩ := hc2 hu
        obtain ⟨hw1, hw2⟩ := hpq2 hw
        exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
      · rw [volume_Ioo_prod, ← ENNReal.ofReal_mul (by rwa [add_sub_cancel_left]),
          add_sub_cancel_left, mul_comm m]
        exact ENNReal.ofReal_le_ofReal hA
    · exact ⟨∅, MeasurableSet.empty, Set.empty_subset _, Set.empty_subset _, hempty⟩
  rcases max_choice (max (segLen 0 (2 * R) |gR - s| a b) (segLen 0 (2 * R) |gL - s| a b))
    (max (segLen s (2 * R) |a| gR gL) (segLen s (2 * R) |b| gR gL)) with h1 | h1 <;> rw [h1]
  · rcases max_choice (segLen 0 (2 * R) |gR - s| a b) (segLen 0 (2 * R) |gL - s| a b)
      with h2 | h2 <;> rw [h2]
    · exact horiz _ ⟨min_le_left _ _, le_max_left _ _⟩
    · exact horiz _ ⟨min_le_right _ _, le_max_right _ _⟩
  · rcases max_choice (segLen s (2 * R) |a| gR gL) (segLen s (2 * R) |b| gR gL)
      with h2 | h2 <;> rw [h2]
    · exact vert _ ⟨min_le_left _ _, le_max_left _ _⟩
    · exact vert _ ⟨min_le_right _ _, le_max_right _ _⟩

theorem sym2_edge_ne {e e' : Pt 2 × Fin 2} (hne : e ≠ e') :
    s(e.1, e.1 + unitVec e.2) ≠ s(e'.1, e'.1 + unitVec e'.2) := by
  intro heq
  have hself : unitVec e.2 e.2 = 1 := by simp [unitVec]
  have hmem := unitVec_apply_mem e'.2 e.2
  rcases Sym2.eq_iff.1 heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · apply hne
    rw [h1] at h2
    have h3 := congrFun (add_left_cancel h2) e.2
    have h4 : e.2 = e'.2 := by
      by_contra hj
      rw [hself] at h3
      simp [unitVec, Ne.symm hj] at h3
    exact Prod.ext h1 h4
  · rw [h1] at h2
    have h3 := congrFun h2 e.2
    simp only [Pi.add_apply, hself] at h3
    omega

theorem volume_boxB (s : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    volume (boxB s r) = ENNReal.ofReal ((2 * r) ^ 2) := by
  rw [boxB, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
    ← ENNReal.ofReal_mul (by linarith)]
  congr 1; ring

/-- **Areas.** `Σ_e ℓ_e² ≤ λ(12R)²`, the rectangles having disjoint interiors. -/
theorem sum_sideLen_sq_le {Λ : ℝ} (hΛ : 1 ≤ Λ) {c : Pt 2 → Fin 2 → ℝ} {h g : Pt 2 → ℝ}
    (hc : CondBounds Λ c) (hd : DualEq c h g) (hdisj : RectDisjoint h g) (s : ℝ) {R : ℝ}
    (hR : 0 ≤ R) (E : Finset (Pt 2 × Fin 2)) :
    ∑ e ∈ E, sideLen h g s R e.1 e.2 ^ 2 ≤ Λ * (12 * R) ^ 2 := by
  have hΛ0 : 0 < Λ := by linarith
  choose O hOm hOi hOB hOv using fun e : Pt 2 × Fin 2 => exists_subrect hΛ hc hd s hR e.1 e.2
  have hdisjO : Set.PairwiseDisjoint (↑E) O := fun e _ e' _ hne =>
    (hdisj e.1 _ e'.1 _ ⟨e.2, Or.inl rfl⟩ ⟨e'.2, Or.inl rfl⟩ (sym2_edge_ne hne)).mono
      (hOi e) (hOi e')
  have key : ENNReal.ofReal (∑ e ∈ E, sideLen h g s R e.1 e.2 ^ 2 / Λ) ≤
      ENNReal.ofReal ((2 * (6 * R)) ^ 2) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun e _ => by positivity)]
    calc ∑ e ∈ E, ENNReal.ofReal (sideLen h g s R e.1 e.2 ^ 2 / Λ) ≤ ∑ e ∈ E, volume (O e) :=
          sum_le_sum fun e _ => hOv e
      _ = volume (⋃ e ∈ E, O e) := (measure_biUnion_finset hdisjO fun e _ => hOm e).symm
      _ ≤ volume (boxB s (6 * R)) := measure_mono (Set.iUnion₂_subset fun e _ => hOB e)
      _ = _ := volume_boxB s (by linarith)
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity), ← sum_div, div_le_iff₀ hΛ0] at key
  calc _ ≤ _ := key
    _ = _ := by ring

end StationaryHarmonic.Planarity.Theorem15GeomAux
