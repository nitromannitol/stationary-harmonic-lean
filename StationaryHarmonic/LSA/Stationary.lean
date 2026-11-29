import StationaryHarmonic.LSA.Core

/-!
# Steps 1 and 5 of the proof of the theorems

The numbers in this file (Section 4, Lemma 3.1, (4.1)) are those of the text this proof was first written from, not of the paper.

Section 4, Step 1 and the first part of Step 5. Let `S f = 0` almost surely for the
stationary field `f = g - t` (`S 1 = 0`), let `p` be the probability of (4.1) at the pair
`{0, e_j}` (`pairCond`), and suppose `p > 0`.

* Step 1 (`crossing_prob_zero`): fix the constants `K` and `c = c(G, 1/2)` of Lemma 3.1
  (`analyticity`), `q = ⌊cN⌋` and `n = 2q + 1`. Let `X` be the fraction of the `(n - 1) n^{d-1}` pairs
  `{x, x + e_j} ⊂ Q_q` satisfying (4.1), `Y` the fraction of the sites of `Q_{3N}` with
  `|f| > e^{√N}`, and `δ_N = P(|f(0)| > e^{√N}) → 0` (`Prob.tendsto_large`). By stationarity
  `E X = p` and `E Y = δ_N`; since `0 ≤ X ≤ 1`, `p ≤ p/2 + P(X ≥ p/2)`; by Markov's inequality
  `P(Y > ε_N) ≤ √δ_N` for `ε_N = √δ_N + 1/N`. For `N` large `√δ_N < p/2`, so with positive
  probability `S f = 0`, `X ≥ p/2` and `Y ≤ ε_N`. For such an outcome, Steps 2–4
  (`steps_2_to_4`, applied with the sequence `ε_N`) give `X < p/2`, a contradiction; so `p = 0`.
* Step 5, first part (`stationary_const`): if `g(x) ≠ g(x + e_j)`, then (4.1) holds for `g - t`
  with rational `t` and `a > 0`; by Steps 1–4 and stationarity this has probability zero, and
  there are countably many sites, directions, levels and margins.

The probabilistic helpers are in `Prob`.
-/

noncomputable section

open MeasureTheory Filter Topology

namespace StationaryHarmonic.LSA

variable {d : ℕ}

namespace Prob

open Finset Filter Topology

/-! ### Deterministic facts -/

/-- A function on `ℤ^d` invariant under every unit translation is constant. -/
theorem const_of_unit_invariant {d : ℕ} (h : Pt d → ℝ)
    (hu : ∀ x j, h (x + unitVec j) = h x) : ∀ x, h x = h 0 := by
  let H : AddSubgroup (Pt d) :=
    { carrier := {b | ∀ x, h (x + b) = h x}
      zero_mem' := fun x => by simp
      add_mem' := fun {b c} hb hc x => by
        simp only [Set.mem_setOf_eq] at hb hc ⊢
        rw [← add_assoc, hc, hb]
      neg_mem' := fun {b} hb x => by
        simp only [Set.mem_setOf_eq] at hb ⊢
        rw [← hb (x + -b), neg_add_cancel_right] }
  have hall : ∀ b, b ∈ H := by
    intro b
    rw [← Finset.univ_sum_single b]
    refine AddSubgroup.sum_mem H fun j _ => ?_
    have e : Pi.single j (b j) = (b j) • unitVec j := by
      ext k
      by_cases hk : k = j
      · subst hk; simp [unitVec]
      · simp [unitVec, hk]
    rw [e]
    exact AddSubgroup.zsmul_mem H (fun x => hu x j) _
  intro x
  simpa using hall x 0

/-- The number of sites of the box `Q_n`. -/
theorem card_cube (d n : ℕ) : ((cube d n).card : ℝ) = (2 * (n : ℝ) + 1) ^ d := by
  rw [cube, Fintype.card_piFinset]
  simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have : ((n : ℤ) + 1 - -(n : ℤ)).toNat = 2 * n + 1 := by omega
  rw [this]
  push_cast
  ring

/-- The number of `e_j`-edges inside the box `Q_n`. -/
theorem card_edges {d : ℕ} (j : Fin d) (n : ℕ) :
    (((cube d n).filter fun x => x + unitVec j ∈ cube d n).card : ℝ) =
      2 * (n : ℝ) * (2 * (n : ℝ) + 1) ^ (d - 1) := by
  have e : ((cube d n).filter fun x => x + unitVec j ∈ cube d n) =
      Fintype.piFinset fun i =>
        if i = j then Finset.Icc (-(n : ℤ)) (n - 1) else Finset.Icc (-(n : ℤ)) n := by
    ext x
    simp only [cube, Finset.mem_filter, Fintype.mem_piFinset, ← forall_and]
    refine forall_congr' fun i => ?_
    by_cases hi : i = j
    · subst hi
      simp only [Pi.add_apply, unitVec, Pi.single_eq_same, if_true, Finset.mem_Icc]
      omega
    · simp only [Pi.add_apply, unitVec, Pi.single_eq_of_ne hi, add_zero, if_neg hi, and_self]
  rw [e, Fintype.card_piFinset, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), if_pos rfl]
  have h2 : ∀ i ∈ (Finset.univ : Finset (Fin d)).erase j,
      (if i = j then Finset.Icc (-(n : ℤ)) (n - 1) else Finset.Icc (-(n : ℤ)) n).card =
        2 * n + 1 := by
    intro i hi
    rw [if_neg (Finset.ne_of_mem_erase hi), Int.card_Icc]
    omega
  rw [Finset.prod_congr rfl h2, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j),
    Finset.card_univ, Fintype.card_fin, Int.card_Icc]
  have : ((n : ℤ) - 1 + 1 - -(n : ℤ)).toNat = 2 * n := by omega
  rw [this]
  push_cast
  ring

/-! ### Measurability and stationarity of events -/

theorem measurableSet_pairCond {α : Type*} [MeasurableSpace α] (F : α → Pt d → ℝ)
    (hF : ∀ x, Measurable fun ω => F ω x) (a : ℝ) (j : Fin d) (x : Pt d) :
    MeasurableSet {ω | pairCond a (F ω) j x} := by
  have e : {ω | pairCond a (F ω) j x} =
      {ω | min (F ω x) (F ω (x + unitVec j)) ≤ -a} ∩
        {ω | a ≤ max (F ω x) (F ω (x + unitVec j))} := rfl
  rw [e]
  exact (measurableSet_le ((hF x).min (hF _)) measurable_const).inter
    (measurableSet_le measurable_const ((hF x).max (hF _)))

theorem measurableSet_large {α : Type*} [MeasurableSpace α] (F : α → Pt d → ℝ)
    (hF : ∀ x, Measurable fun ω => F ω x) (B : ℝ) (x : Pt d) :
    MeasurableSet {ω | B < |F ω x|} :=
  measurableSet_lt measurable_const (hF x).abs

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Stationarity: the probability of an event of the field is unchanged by translation. -/
theorem measure_shift (g : Ω → Pt d → ℝ) (hmeas : ∀ x, Measurable fun ω => g ω x)
    (hstat : ∀ a : Pt d, P.map (fun ω x => g ω (x + a)) = P.map g) (a : Pt d)
    {A : Set (Pt d → ℝ)} (hA : MeasurableSet A) :
    P {ω | (fun x => g ω (x + a)) ∈ A} = P {ω | g ω ∈ A} := by
  have h1 := congrArg (fun μ : Measure (Pt d → ℝ) => μ A) (hstat a)
  rwa [Measure.map_apply (measurable_pi_lambda _ fun x => hmeas (x + a)) hA,
    Measure.map_apply (measurable_pi_lambda _ hmeas) hA] at h1

/-- By stationarity, (4.1) has the same probability at every pair `{x, x + e_j}`. -/
theorem measure_pairCond_shift (g : Ω → Pt d → ℝ) (hmeas : ∀ x, Measurable fun ω => g ω x)
    (hstat : ∀ a : Pt d, P.map (fun ω x => g ω (x + a)) = P.map g) (a t : ℝ) (j : Fin d)
    (x : Pt d) :
    P {ω | pairCond a (fun y => g ω y - t) j x} =
      P {ω | pairCond a (fun y => g ω y - t) j 0} := by
  have hA : MeasurableSet {h : Pt d → ℝ | pairCond a (fun y => h y - t) j 0} :=
    measurableSet_pairCond (fun (h : Pt d → ℝ) y => h y - t) (fun y => by fun_prop) a j 0
  have e : {ω | pairCond a (fun y => g ω y - t) j x} =
      {ω | (fun y => g ω (y + x)) ∈ {h : Pt d → ℝ | pairCond a (fun y => h y - t) j 0}} := by
    ext ω
    simp only [Set.mem_setOf_eq, pairCond, zero_add]
    rw [add_comm (unitVec j) x]
  rw [e, measure_shift g hmeas hstat x hA]
  rfl

/-- By stationarity, `P(|f(x)| > B)` does not depend on the site `x`. -/
theorem measure_large_shift (g : Ω → Pt d → ℝ) (hmeas : ∀ x, Measurable fun ω => g ω x)
    (hstat : ∀ a : Pt d, P.map (fun ω x => g ω (x + a)) = P.map g) (B t : ℝ) (x : Pt d) :
    P {ω | B < |g ω x - t|} = P {ω | B < |g ω 0 - t|} := by
  have hA : MeasurableSet {h : Pt d → ℝ | B < |h 0 - t|} :=
    measurableSet_large (fun (h : Pt d → ℝ) y => h y - t) (fun y => by fun_prop) B 0
  have e : {ω | B < |g ω x - t|} =
      {ω | (fun y => g ω (y + x)) ∈ {h : Pt d → ℝ | B < |h 0 - t|}} := by
    ext ω
    simp only [Set.mem_setOf_eq, zero_add]
  rw [e, measure_shift g hmeas hstat x hA]
  rfl

/-! ### `δ_N → 0` -/

/-- `δ_N = P(|f(0)| > e^{√N}) → 0` for `f = g - t`. -/
theorem tendsto_large [IsFiniteMeasure P] (g : Ω → Pt d → ℝ)
    (hmeas : ∀ x, Measurable fun ω => g ω x) (t : ℝ) :
    Tendsto (fun n : ℕ => P.real {ω | Real.exp (Real.sqrt n) < |g ω 0 - t|}) atTop (𝓝 0) := by
  set A : ℕ → Set Ω := fun n => {ω | Real.exp (Real.sqrt n) < |g ω 0 - t|} with hA
  have hAmeas : ∀ n, MeasurableSet (A n) := fun n =>
    measurableSet_large (fun ω y => g ω y - t) (fun y => (hmeas y).sub_const t) _ 0
  have hAanti : Antitone A := by
    intro n m hnm ω hω
    simp only [hA, Set.mem_setOf_eq] at hω ⊢
    exact lt_of_le_of_lt (Real.exp_le_exp.2 (Real.sqrt_le_sqrt (by exact_mod_cast hnm))) hω
  have hAinter : ⋂ n, A n = ∅ := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall]
    obtain ⟨n, hn⟩ := exists_nat_ge (|g ω 0 - t| ^ 2)
    refine ⟨n, ?_⟩
    simp only [hA, Set.mem_setOf_eq, not_lt]
    calc |g ω 0 - t| = |(|g ω 0 - t|)| := (abs_abs _).symm
      _ ≤ Real.sqrt n := Real.abs_le_sqrt hn
      _ ≤ Real.sqrt n + 1 := by linarith
      _ ≤ Real.exp (Real.sqrt n) := Real.add_one_le_exp _
  have h1 := tendsto_measure_iInter_atTop (μ := P) (fun n => (hAmeas n).nullMeasurableSet)
    hAanti ⟨0, measure_ne_top _ _⟩
  rw [hAinter, measure_empty] at h1
  have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
  simpa [Function.comp_def, Measure.real] using h2

end Prob

/-- Section 4, Steps 1–4: if `S g = 0` almost surely for a stationary `g` and `t, a` are real with
`a > 0`, then (4.1) for `f = g - t` at the pair `{0, e_j}` has probability zero. Step 1 chooses, for
each large `N`, an outcome with `X ≥ p/2` and `Y ≤ ε_N = √δ_N + 1/N`, where `X` is the fraction of the
pairs `{x, x + e_j} ⊂ Q_q` satisfying (4.1), `Y` the fraction of the sites of `Q_{3N}` with
`|f| > e^{√N}` and `δ_N = P(|f(0)| > e^{√N})` (stationarity, `p ≤ p/2 + P(X ≥ p/2)`, and Markov's
inequality); Steps 2–4 (`steps_2_to_4`) contradict `X ≥ p/2`. -/
theorem crossing_prob_zero (hd : 0 < d) (S : Op d) {R : ℕ} (hR1 : 1 ≤ R)
    (hR : S.coeff.support ⊆ cube d R) (hsymm : S.IsSymm) {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hE : EnergyBound S C₀) (htot : S.apply (fun _ => (1 : ℝ)) = 0)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (g : Ω → Pt d → ℝ) (hmeas : ∀ x, Measurable fun ω => g ω x)
    (hstat : ∀ a : Pt d, P.map (fun ω x => g ω (x + a)) = P.map g)
    (hharm : ∀ᵐ ω ∂P, S.apply (g ω) = 0) (j : Fin d) (t a : ℝ) (ha : 0 < a) :
    P {ω | pairCond a (fun y => g ω y - t) j 0} = 0 := by
  -- `f = g - t` satisfies `S f = 0` almost surely, because `S 1 = 0`
  have hf : ∀ᵐ ω ∂P, S.apply (fun y => g ω y - t) = 0 := by
    filter_upwards [hharm] with ω hω
    have e : (fun y => g ω y - t) = g ω - fun _ => t := rfl
    have e1 : S.apply (fun _ => t) = t • S.apply (fun _ => (1 : ℝ)) := by
      rw [← Op.apply_fsmul]
      congr 1
      funext x
      simp
    rw [e, Op.apply_fsub, hω, e1, htot, smul_zero, sub_zero]
  -- suppose that `p > 0`
  by_contra hp0
  set p := P.real {ω | pairCond a (fun y => g ω y - t) j 0} with hp_def
  have hp : 0 < p := ENNReal.toReal_pos hp0 (measure_ne_top _ _)
  have hp1 : p ≤ 1 := measureReal_le_one
  -- the constants `K` of Lemma 3.1 and `c = c(G, 1/2)`
  obtain ⟨K, hK, hα⟩ := analyticity S hR1 hR hsymm hC₀ hE
  obtain ⟨c, hc, hc2, hA⟩ := hα (1 / 2) (by norm_num) (by norm_num)
  -- `δ_N = P(|f(0)| > e^{√N}) → 0`, hence `ε_N = √δ_N + 1/N → 0`
  set δ : ℕ → ℝ := fun N => P.real {ω | Real.exp (Real.sqrt N) < |g ω 0 - t|} with hδ
  have hδlim : Tendsto δ atTop (𝓝 0) := Prob.tendsto_large (P := P) g hmeas t
  have hsqrt : Tendsto (fun N => Real.sqrt (δ N)) atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp hδlim
    rw [Real.sqrt_zero] at h
    exact h
  set ε : ℕ → ℝ := fun N => Real.sqrt (δ N) + 1 / N with hε
  have hεlim : Tendsto ε atTop (𝓝 0) := by
    have h := hsqrt.add tendsto_one_div_atTop_nhds_zero_nat
    rw [add_zero] at h
    exact h
  obtain ⟨N₀, hN₀⟩ := steps_2_to_4 hd S hK hc hc2 hA p a hp hp1 ha ε hεlim
  -- `N` large: `N ≥ N₀`, `N ≥ 1`, `q = ⌊cN⌋ ≥ 1` and `√δ_N < p/2`
  obtain ⟨N, hNδ, hNN₀, hN1, hNc⟩ := (((tendsto_order.1 hsqrt).2 (p / 2) (by positivity)).and
    ((eventually_ge_atTop N₀).and ((eventually_ge_atTop 1).and
      (eventually_ge_atTop ⌈1 / c⌉₊)))).exists
  set q := ⌊c * N⌋₊ with hq_def
  have hq1 : 1 ≤ q := by
    refine Nat.le_floor ?_
    have h1 : 1 / c ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hNc)
    rw [div_le_iff₀ hc] at h1
    push_cast
    linarith
  -- the events (4.1) at the pairs and `|f| > e^{√N}` at the sites
  set A : Pt d → Set Ω := fun x => {ω | pairCond a (fun y => g ω y - t) j x} with hA
  set B : Pt d → Set Ω := fun y => {ω | Real.exp (Real.sqrt N) < |g ω y - t|} with hB
  have hAm : ∀ x, MeasurableSet (A x) := fun x =>
    Prob.measurableSet_pairCond (fun ω y => g ω y - t) (fun y => (hmeas y).sub_const t) a j x
  have hBm : ∀ y, MeasurableSet (B y) := fun y =>
    Prob.measurableSet_large (fun ω y => g ω y - t) (fun y => (hmeas y).sub_const t) _ y
  have hAp : ∀ x, P.real (A x) = p := fun x => by
    simp only [hA, hp_def, Measure.real, Prob.measure_pairCond_shift g hmeas hstat a t j x]
  have hBδ : ∀ y, P.real (B y) = δ N := fun y => by
    simp only [hB, hδ, Measure.real, Prob.measure_large_shift g hmeas hstat _ t y]
  -- the `(n - 1) n^{d-1}` pairs `{x, x + e_j} ⊂ Q_q` and the `(6N + 1)^d` sites of `Q_{3N}`
  set Pairs := (cube d q).filter fun x => x + unitVec j ∈ cube d q with hPairs
  set M : ℝ := (((2 * q) * (2 * q + 1) ^ (d - 1) : ℕ) : ℝ) with hM
  set V : ℝ := (6 * (N : ℝ) + 1) ^ d with hV
  have hPcard : (Pairs.card : ℝ) = M := by rw [Prob.card_edges j q, hM]; push_cast; ring
  have hQcard : ((cube d (3 * N)).card : ℝ) = V := by rw [Prob.card_cube]; push_cast; ring
  have hMpos : 0 < M := Nat.cast_pos.2 (Nat.mul_pos (by omega) (pow_pos (by omega) _))
  have hVpos : 0 < V := by positivity
  -- `X` and `Y`
  set X : Ω → ℝ := fun ω => (∑ x ∈ Pairs, (A x).indicator 1 ω) / M with hX
  set Y : Ω → ℝ := fun ω => (∑ y ∈ cube d (3 * N), (B y).indicator 1 ω) / V with hY
  have hAi : ∀ x ∈ Pairs, Integrable ((A x).indicator (1 : Ω → ℝ)) P := fun x _ =>
    (integrable_const (1 : ℝ)).indicator (hAm x)
  have hBi : ∀ y ∈ cube d (3 * N), Integrable ((B y).indicator (1 : Ω → ℝ)) P := fun y _ =>
    (integrable_const (1 : ℝ)).indicator (hBm y)
  have hXint : Integrable X P := (integrable_finsetSum _ hAi).div_const M
  have hYint : Integrable Y P := (integrable_finsetSum _ hBi).div_const V
  have hXm : Measurable X :=
    (Finset.measurable_sum _ fun x _ => measurable_const.indicator (hAm x)).div_const M
  have hind : ∀ (C : Set Ω) ω, 0 ≤ C.indicator (1 : Ω → ℝ) ω ∧ C.indicator (1 : Ω → ℝ) ω ≤ 1 :=
    fun C ω => by by_cases h : ω ∈ C <;> simp [h]
  have hX1 : ∀ ω, X ω ≤ 1 := fun ω => by
    rw [hX, div_le_one hMpos, ← hPcard]
    calc ∑ x ∈ Pairs, (A x).indicator 1 ω ≤ ∑ x ∈ Pairs, (1 : ℝ) :=
          Finset.sum_le_sum fun x _ => (hind _ ω).2
      _ = Pairs.card := by simp
  have hY0 : ∀ ω, 0 ≤ Y ω := fun ω =>
    div_nonneg (Finset.sum_nonneg fun y _ => (hind _ ω).1) hVpos.le
  -- by stationarity, `E X = p` and `E Y = δ_N`
  have hEX : ∫ ω, X ω ∂P = p := by
    rw [hX, integral_div, integral_finsetSum _ hAi]
    simp only [integral_indicator_one (hAm _), hAp, Finset.sum_const, nsmul_eq_mul, hPcard]
    field_simp
  have hEY : ∫ ω, Y ω ∂P = δ N := by
    rw [hY, integral_div, integral_finsetSum _ hBi]
    simp only [integral_indicator_one (hBm _), hBδ, Finset.sum_const, nsmul_eq_mul, hQcard]
    field_simp
  -- since `0 ≤ X ≤ 1`, `p ≤ p/2 + P(X ≥ p/2)`
  have hXp : p ≤ p / 2 + P.real {ω | p / 2 ≤ X ω} := by
    have hmX : MeasurableSet {ω | p / 2 ≤ X ω} := measurableSet_le measurable_const hXm
    have hpt : ∀ ω, X ω ≤ p / 2 + {ω | p / 2 ≤ X ω}.indicator 1 ω := fun ω => by
      by_cases h : p / 2 ≤ X ω
      · rw [Set.indicator_of_mem (show ω ∈ {ω | p / 2 ≤ X ω} from h), Pi.one_apply]
        linarith [hX1 ω]
      · rw [Set.indicator_of_notMem (show ω ∉ {ω | p / 2 ≤ X ω} from h)]
        linarith [not_le.1 h]
    have hI : Integrable ({ω | p / 2 ≤ X ω}.indicator (1 : Ω → ℝ)) P :=
      (integrable_const (1 : ℝ)).indicator hmX
    have hint : Integrable (fun ω => p / 2 + {ω | p / 2 ≤ X ω}.indicator 1 ω) P :=
      (integrable_const _).add hI
    have h2 : ∫ ω, (p / 2 + {ω | p / 2 ≤ X ω}.indicator 1 ω) ∂P =
        p / 2 + P.real {ω | p / 2 ≤ X ω} := by
      rw [integral_add (integrable_const _) hI, integral_const, integral_indicator_one hmX]
      simp
    have h := integral_mono hXint hint hpt
    rw [h2, hEX] at h
    exact h
  -- Markov's inequality: `P(Y > ε_N) ≤ δ_N / ε_N ≤ √δ_N`
  have hεpos : 0 < ε N := by
    have : (0 : ℝ) < 1 / N := by
      have : (1 : ℝ) ≤ N := by exact_mod_cast hN1
      positivity
    exact add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) this
  have hMarkov : P.real {ω | ε N < Y ω} ≤ Real.sqrt (δ N) := by
    have h1 := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall hY0) hYint (ε N)
    rw [hEY] at h1
    have h2 : P.real {ω | ε N < Y ω} ≤ P.real {ω | ε N ≤ Y ω} :=
      measureReal_mono (fun ω hω => by simp only [Set.mem_setOf_eq] at hω ⊢; exact hω.le)
    have h3 : δ N ≤ ε N * Real.sqrt (δ N) := by
      have hδ0 : 0 ≤ δ N := measureReal_nonneg
      have hle : Real.sqrt (δ N) ≤ ε N := by
        have : (0 : ℝ) ≤ 1 / N := by positivity
        simp only [hε]
        linarith
      calc δ N = Real.sqrt (δ N) * Real.sqrt (δ N) := (Real.mul_self_sqrt hδ0).symm
        _ ≤ ε N * Real.sqrt (δ N) := mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg _)
    refine le_of_mul_le_mul_left ?_ hεpos
    nlinarith
  -- with positive probability `X ≥ p/2` and `Y ≤ ε_N`, since `√δ_N < p/2`
  have hpos : 0 < P.real ({ω | p / 2 ≤ X ω} ∩ {ω | Y ω ≤ ε N}) := by
    have hsub : {ω | p / 2 ≤ X ω} ⊆
        ({ω | p / 2 ≤ X ω} ∩ {ω | Y ω ≤ ε N}) ∪ {ω | ε N < Y ω} := by
      intro ω hω
      by_cases h : Y ω ≤ ε N
      · exact Or.inl ⟨hω, h⟩
      · exact Or.inr (not_le.1 h)
    have := (measureReal_mono (μ := P) hsub (measure_ne_top P _)).trans
      (measureReal_union_le _ _)
    linarith
  have hne : P ({ω | p / 2 ≤ X ω} ∩ {ω | Y ω ≤ ε N}) ≠ 0 := fun h0 => by
    rw [Measure.real, h0, ENNReal.toReal_zero] at hpos
    exact lt_irrefl _ hpos
  -- fix such an outcome with `S f = 0`
  obtain ⟨ω, ⟨hXω, hYω⟩, hfω⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hne (ae_restrict_of_ae hf)
  simp only [Set.mem_setOf_eq] at hXω hYω
  -- the set `E = {x ∈ Q_{3N} : |f(x)| > e^{√N}}` has at most `ε_N (6N + 1)^d` elements
  have hYc : (∑ y ∈ cube d (3 * N), (B y).indicator (1 : Ω → ℝ) ω) =
      (((cube d (3 * N)).filter fun x => Real.exp (Real.sqrt N) < |g ω x - t|).card : ℝ) := by
    rw [Finset.natCast_card_filter]
    simp only [Set.indicator_apply, hB, Set.mem_setOf_eq, Pi.one_apply]
  have hXc : (∑ x ∈ Pairs, (A x).indicator (1 : Ω → ℝ) ω) =
      (((cube d q).filter fun x =>
        x + unitVec j ∈ cube d q ∧ pairCond a (fun y => g ω y - t) j x).card : ℝ) := by
    rw [← Finset.filter_filter, Finset.natCast_card_filter]
    simp only [hPairs, Set.indicator_apply, hA, Set.mem_setOf_eq, Pi.one_apply]
  have hEcard : (((cube d (3 * N)).filter fun x =>
      Real.exp (Real.sqrt N) < |(fun y => g ω y - t) x|).card : ℝ) ≤
        ε N * (6 * (N : ℝ) + 1) ^ d := by
    have h := hYω
    rw [hY, div_le_iff₀ hVpos, hYc] at h
    exact h
  -- Steps 2–4 give `X < p/2`, a contradiction
  have key := hN₀ N hNN₀ j _ hfω hEcard
  have h := hXω
  rw [hX, le_div_iff₀ hMpos, hXc] at h
  linarith

/-- Section 4, Step 5 (first part): a stationary field annihilated by `S` is almost surely constant,
by `crossing_prob_zero` and a countable union over rational levels `t` and margins `a > 0`, sites
and directions. -/
theorem stationary_const (S : Op d) {R : ℕ} (hR1 : 1 ≤ R) (hR : S.coeff.support ⊆ cube d R)
    (hsymm : S.IsSymm) {C₀ : ℝ} (hC₀ : 0 < C₀) (hE : EnergyBound S C₀)
    (htot : S.apply (fun _ => (1 : ℝ)) = 0)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (g : Ω → Pt d → ℝ) (hmeas : ∀ x, Measurable fun ω => g ω x)
    (hstat : ∀ a : Pt d, P.map (fun ω x => g ω (x + a)) = P.map g)
    (hharm : ∀ᵐ ω ∂P, S.apply (g ω) = 0) :
    ∀ᵐ ω ∂P, ∀ x, g ω x = g ω 0 := by
  -- dimension zero: `Pt 0` has a single point
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    exact Filter.Eventually.of_forall fun ω x => by rw [Subsingleton.elim x 0]
  -- by Steps 1–4 and stationarity, (4.1) has probability zero at every pair
  have hzero : ∀ (x : Pt d) (j : Fin d) (t a : ℝ), 0 < a →
      P {ω | pairCond a (fun y => g ω y - t) j x} = 0 := fun x j t a ha => by
    rw [Prob.measure_pairCond_shift g hmeas hstat a t j x]
    exact crossing_prob_zero hd S hR1 hR hsymm hC₀ hE htot P g hmeas hstat hharm j t a ha
  -- countably many sites, directions, rational levels and margins
  have hae : ∀ᵐ ω ∂P, ∀ (x : Pt d) (j : Fin d) (t a : ℚ), 0 < a →
      ¬ pairCond (a : ℝ) (fun y => g ω y - t) j x := by
    simp only [ae_all_iff]
    intro x j t a ha
    have h := hzero x j t a (by exact_mod_cast ha)
    rw [measure_eq_zero_iff_ae_notMem] at h
    exact h
  filter_upwards [hae] with ω hω
  refine Prob.const_of_unit_invariant (g ω) fun x j => ?_
  -- if `g(x) ≠ g(x + e_j)`, then (4.1) holds for `g - t` with rational `t` and `a > 0`
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · obtain ⟨t, ht1, ht2⟩ := exists_rat_btwn hlt
    obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (lt_min (sub_pos.2 ht1) (sub_pos.2 ht2))
    refine hω x j t a (by exact_mod_cast ha1) ⟨?_, ?_⟩
    · refine min_le_of_right_le ?_
      linarith [min_le_left ((t : ℝ) - g ω (x + unitVec j)) (g ω x - t)]
    · refine le_max_of_le_left ?_
      linarith [min_le_right ((t : ℝ) - g ω (x + unitVec j)) (g ω x - t)]
  · obtain ⟨t, ht1, ht2⟩ := exists_rat_btwn hlt
    obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (lt_min (sub_pos.2 ht1) (sub_pos.2 ht2))
    refine hω x j t a (by exact_mod_cast ha1) ⟨?_, ?_⟩
    · refine min_le_of_left_le ?_
      linarith [min_le_left ((t : ℝ) - g ω x) (g ω (x + unitVec j) - t)]
    · refine le_max_of_le_right ?_
      linarith [min_le_right ((t : ℝ) - g ω x) (g ω (x + unitVec j) - t)]

end StationaryHarmonic.LSA
