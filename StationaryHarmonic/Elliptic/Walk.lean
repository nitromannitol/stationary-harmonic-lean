import StationaryHarmonic.Elliptic.Defs

/-!
# Section 5.1: the random walk with conductances `a`, stopped on leaving a set

Paper: Section 5.1 (Lemma 5.2 and Step 2 of the proof of
Theorem 1.5 use the random walk with conductances `a`, stopped when it first hits a set or leaves a
square, and optional stopping). These are the facts about the stopped walk that the Lean proofs use,
in the form of first-step analysis: the probability `stopProb c D T` of being stopped in `T` is
between `0` and `1`, equals `1_T` off `D`, and is `a`-harmonic on `D`; and the minimum principle on
a finite set, which replaces optional stopping ("the equivalent discrete harmonic-measure
argument").

| Lean | Paper |
| --- | --- |
| `condSum_pos` | `a(x) > 0` |
| `walkMean_eq_iff` | `h` is `a`-harmonic at `x` iff `h(x) = Σ_y p(x, y) h(y)` |
| `stopProb_mem_Icc` | the stopping probability is in `[0, 1]` |
| `stopProb_of_notMem` | a walk started outside `D` is stopped at once |
| `stopProb_harmonic` | first-step analysis: the stopping probability is `a`-harmonic on `D` |
| `min_principle` | the minimum principle on a finite set (optional stopping) |
-/

noncomputable section

open Finset

namespace StationaryHarmonic.Elliptic

open StationaryHarmonic.Homogenization StationaryHarmonic.Lattice StationaryHarmonic.Planarity

/-- `a(x) > 0` for positive conductances. -/
theorem condSum_pos (c : Pt 2 → Fin 2 → ℝ) (hc : ∀ x j, 0 < c x j) (x : Pt 2) :
    0 < condSum c x := by
  exact Finset.sum_pos (fun j _ => add_pos (hc x j) (hc _ j)) Finset.univ_nonempty

/-- `f` is `a`-harmonic at `x` iff `f(x) = Σ_y p(x, y) f(y)`. -/
theorem walkMean_eq_iff (c : Pt 2 → Fin 2 → ℝ) (hc : ∀ x j, 0 < c x j) (f : Pt 2 → ℝ)
    (x : Pt 2) : walkMean c f x = f x ↔ condLap c f x = 0 := by
  have hpos := condSum_pos c hc x
  have key : condLap c f x = (∑ j, (c x j * f (x + unitVec j) +
      c (x - unitVec j) j * f (x - unitVec j))) - condSum c x * f x := by
    simp only [condLap, condSum, Fin.sum_univ_two]; ring
  rw [walkMean, div_eq_iff hpos.ne', key, sub_eq_zero, mul_comm]

namespace WalkAux

/-- `a(y) (Σ_z p(y, z) f(z) - m) = Σ_z a(y, z) (f(z) - m)`. -/
theorem condSum_mul_walkMean_sub (c : Pt 2 → Fin 2 → ℝ) (hc : ∀ x j, 0 < c x j) (f : Pt 2 → ℝ)
    (y : Pt 2) (m : ℝ) : condSum c y * (walkMean c f y - m) =
      ∑ j, (c y j * (f (y + unitVec j) - m) + c (y - unitVec j) j * (f (y - unitVec j) - m)) := by
  rw [mul_sub, walkMean, mul_div_cancel₀ _ (condSum_pos c hc y).ne']
  simp only [condSum, Fin.sum_univ_two]; ring

/-- The walk mean is linear: `Σ p (a f + b g + e) = a Σ p f + b Σ p g + e`. -/
theorem walkMean_affine (c : Pt 2 → Fin 2 → ℝ) (hc : ∀ x j, 0 < c x j) (f g : Pt 2 → ℝ)
    (a b e : ℝ) (y : Pt 2) : walkMean c (fun z => a * f z + b * g z + e) y =
      a * walkMean c f y + b * walkMean c g y + e := by
  have hne := (condSum_pos c hc y).ne'
  simp only [walkMean]
  field_simp
  simp only [condSum, Fin.sum_univ_two]; ring

/-- The walk mean is monotone in the values at the four neighbours. -/
theorem walkMean_mono (c : Pt 2 → Fin 2 → ℝ) (hc : ∀ x j, 0 < c x j) {f g : Pt 2 → ℝ}
    (y : Pt 2) (hfg : ∀ z, ZAdj y z → f z ≤ g z) : walkMean c f y ≤ walkMean c g y := by
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ => add_le_add ?_ ?_)
    (condSum_pos c hc y).le
  · exact mul_le_mul_of_nonneg_left (hfg _ ⟨j, Or.inl rfl⟩) (hc _ _).le
  · exact mul_le_mul_of_nonneg_left (hfg _ ⟨j, Or.inr rfl⟩) (hc _ _).le

/-- The walk mean of a function with values in `[0, 1]` at the neighbours is in `[0, 1]`. -/
theorem walkMean_mem_Icc (c : Pt 2 → Fin 2 → ℝ) (hc : ∀ x j, 0 < c x j) {f : Pt 2 → ℝ}
    (y : Pt 2) (hf : ∀ z, 0 ≤ f z ∧ f z ≤ 1) : 0 ≤ walkMean c f y ∧ walkMean c f y ≤ 1 := by
  have hpos := condSum_pos c hc y
  refine ⟨div_nonneg (Finset.sum_nonneg fun j _ => add_nonneg ?_ ?_) hpos.le,
    (div_le_one hpos).2 (Finset.sum_le_sum fun j _ => add_le_add ?_ ?_)⟩
  · exact mul_nonneg (hc _ _).le (hf _).1
  · exact mul_nonneg (hc _ _).le (hf _).1
  · exact mul_le_of_le_one_right (hc _ _).le (hf _).2
  · exact mul_le_of_le_one_right (hc _ _).le (hf _).2

/-- The walk mean is continuous under pointwise convergence. -/
theorem walkMean_tendsto (c : Pt 2 → Fin 2 → ℝ) {F : ℕ → Pt 2 → ℝ} {f : Pt 2 → ℝ}
    (hF : ∀ z, Filter.Tendsto (fun k => F k z) Filter.atTop (nhds (f z))) (y : Pt 2) :
    Filter.Tendsto (fun k => walkMean c (F k) y) Filter.atTop (nhds (walkMean c f y)) := by
  simp only [walkMean]
  refine Filter.Tendsto.div_const (tendsto_finsetSum _ fun j _ => ?_) _
  exact ((hF _).const_mul _).add ((hF _).const_mul _)

/-- `0 ≤ stopWithin c D T k y ≤ 1`. -/
theorem stopWithin_mem_Icc (c : Pt 2 → Fin 2 → ℝ) (hc : ∀ x j, 0 < c x j) (D T : Set (Pt 2))
    (k : ℕ) (y : Pt 2) : 0 ≤ stopWithin c D T k y ∧ stopWithin c D T k y ≤ 1 := by
  induction k generalizing y with
  | zero => simp only [stopWithin]; split_ifs <;> norm_num
  | succ k ih =>
    simp only [stopWithin]
    split_ifs
    · exact walkMean_mem_Icc c hc y ih
    all_goals norm_num

/-- `stopWithin c D T k` increases with `k`. -/
theorem stopWithin_mono (c : Pt 2 → Fin 2 → ℝ) (hc : ∀ x j, 0 < c x j) (D T : Set (Pt 2))
    (k : ℕ) (y : Pt 2) : stopWithin c D T k y ≤ stopWithin c D T (k + 1) y := by
  induction k generalizing y with
  | zero =>
    by_cases hy : y ∈ D
    · simp only [stopWithin, hy, not_true_eq_false, false_and, if_false, if_true]
      exact walkMean_mem_Icc c hc y (stopWithin_mem_Icc c hc D T 0) |>.1
    · by_cases hT : y ∈ T <;> simp [stopWithin, hy, hT]
  | succ k ih =>
    by_cases hy : y ∈ D
    · simp only [stopWithin, hy, if_true]
      exact walkMean_mono c hc y fun z _ => ih z
    · simp [stopWithin, hy]

/-- `stopWithin c D T k y → stopProb c D T y` (monotone convergence). -/
theorem tendsto_stopWithin (c : Pt 2 → Fin 2 → ℝ) (hc : ∀ x j, 0 < c x j) (D T : Set (Pt 2))
    (y : Pt 2) : Filter.Tendsto (fun k => stopWithin c D T k y) Filter.atTop
      (nhds (stopProb c D T y)) := by
  exact tendsto_atTop_ciSup (monotone_nat_of_le_succ fun k => stopWithin_mono c hc D T k y)
      ⟨1, by rintro _ ⟨k, rfl⟩; exact (stopWithin_mem_Icc c hc D T k y).2⟩

/-- If `f ≥ m` at the neighbours of `y` and `Σ p(y, ·) f ≤ m`, then `f(y + e₁) ≤ m`. -/
theorem le_of_walkMean_le (c : Pt 2 → Fin 2 → ℝ) (hc : ∀ x j, 0 < c x j) (f : Pt 2 → ℝ)
    (y : Pt 2) (m : ℝ) (hm : ∀ z, ZAdj y z → m ≤ f z) (hw : walkMean c f y ≤ m) :
    f (y + unitVec 0) ≤ m := by
  have hle : condSum c y * (walkMean c f y - m) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (condSum_pos c hc y).le (by linarith)
  rw [condSum_mul_walkMean_sub c hc f y m, Fin.sum_univ_two] at hle
  have t1 := mul_nonneg (hc y 1).le (sub_nonneg.2 (hm _ ⟨1, Or.inl rfl⟩))
  have t2 := mul_nonneg (hc (y - unitVec 0) 0).le (sub_nonneg.2 (hm _ ⟨0, Or.inr rfl⟩))
  have t3 := mul_nonneg (hc (y - unitVec 1) 1).le (sub_nonneg.2 (hm _ ⟨1, Or.inr rfl⟩))
  by_contra hcon
  have := mul_pos (hc y 0) (sub_pos.2 (not_le.1 hcon))
  linarith

end WalkAux

open WalkAux

/-- The probability that the walk is stopped in `T` is in `[0, 1]`. -/
theorem stopProb_mem_Icc (c : Pt 2 → Fin 2 → ℝ) (hc : ∀ x j, 0 < c x j) (D T : Set (Pt 2))
    (y : Pt 2) : 0 ≤ stopProb c D T y ∧ stopProb c D T y ≤ 1 := by
  have hb : BddAbove (Set.range fun k => stopWithin c D T k y) :=
    ⟨1, by rintro _ ⟨k, rfl⟩; exact (stopWithin_mem_Icc c hc D T k y).2⟩
  exact ⟨(stopWithin_mem_Icc c hc D T 0 y).1.trans (le_ciSup hb 0),
    ciSup_le fun k => (stopWithin_mem_Icc c hc D T k y).2⟩

open Classical in
/-- A walk started outside `D` is stopped at once. -/
theorem stopProb_of_notMem (c : Pt 2 → Fin 2 → ℝ) (D T : Set (Pt 2)) {y : Pt 2} (hy : y ∉ D) :
    stopProb c D T y = if y ∈ T then 1 else 0 := by
  have : ∀ k, stopWithin c D T k y = if y ∈ T then 1 else 0 := by
    intro k; cases k <;> simp [stopWithin, hy]
  simp only [stopProb, this, ciSup_const]

/-- First-step analysis: on `D`, the probability of being stopped in `T` is `a`-harmonic. -/
theorem stopProb_harmonic (c : Pt 2 → Fin 2 → ℝ) (hc : ∀ x j, 0 < c x j) (D T : Set (Pt 2))
    {y : Pt 2} (hy : y ∈ D) : walkMean c (stopProb c D T) y = stopProb c D T y := by
  have hlim := tendsto_stopWithin c hc D T
  have h2 := (hlim y).comp (Filter.tendsto_add_atTop_nat 1)
  have heq : ((fun k => stopWithin c D T k y) ∘ fun k => k + 1) =
      fun k => walkMean c (stopWithin c D T k) y := by
    funext k; simp [stopWithin, hy]
  rw [heq] at h2
  exact tendsto_nhds_unique (walkMean_tendsto c hlim y) h2

/-- The minimum principle on a finite set `D`: a function that is `a`-superharmonic on `D` and
nonnegative at the sites outside `D` adjacent to `D` is nonnegative on `D` (in the paper, optional
stopping). -/
theorem min_principle (c : Pt 2 → Fin 2 → ℝ) (hc : ∀ x j, 0 < c x j) (D : Set (Pt 2))
    (hD : D.Finite) (g : Pt 2 → ℝ) (hg : ∀ y ∈ D, walkMean c g y ≤ g y)
    (hbd : ∀ z, z ∉ D → (∃ y ∈ D, ZAdj y z) → 0 ≤ g z) : ∀ y ∈ D, 0 ≤ g y := by
  classical
  intro y0 hy0
  by_contra hneg
  obtain ⟨y1, hy1, hmin⟩ := hD.toFinset.exists_min_image g ⟨y0, hD.mem_toFinset.2 hy0⟩
  have hm0 : g y1 < 0 := lt_of_le_of_lt (hmin y0 (hD.mem_toFinset.2 hy0)) (not_le.1 hneg)
  obtain ⟨y2, hy2, hmax⟩ := (hD.toFinset.filter fun y => g y = g y1).exists_max_image
    (fun y => y 0) ⟨y1, by simp [hy1]⟩
  simp only [Finset.mem_filter, Set.Finite.mem_toFinset] at hy2
  have hnb : ∀ z, ZAdj y2 z → g y1 ≤ g z := by
    intro z hz
    by_cases hzD : z ∈ D
    · exact hmin z (hD.mem_toFinset.2 hzD)
    · exact hm0.le.trans (hbd z hzD ⟨y2, hy2.1, hz⟩)
  have hle := le_of_walkMean_le c hc g y2 (g y1) hnb (hy2.2 ▸ hg y2 hy2.1)
  have hzD : y2 + unitVec 0 ∈ D := by
    by_contra hzD
    have := hbd _ hzD ⟨y2, hy2.1, ⟨0, Or.inl rfl⟩⟩
    linarith
  have hzm : g (y2 + unitVec 0) = g y1 := le_antisymm hle (hmin _ (hD.mem_toFinset.2 hzD))
  have := hmax (y2 + unitVec 0) (by
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset]; exact ⟨hzD, hzm⟩)
  simp [unitVec] at this

end StationaryHarmonic.Elliptic
