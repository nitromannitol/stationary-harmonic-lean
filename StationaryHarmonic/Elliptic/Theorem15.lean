import StationaryHarmonic.Elliptic.Planar
import StationaryHarmonic.Elliptic.Step1
import StationaryHarmonic.Elliptic.Step2
import StationaryHarmonic.Planarity.Theorem15
import StationaryHarmonic.Homogenization.SquareLattice

/-!
# Section 5.1: the proof of Theorem 1.5(a)

Paper: Section 5.1, proof of Theorem 1.5(a): "We may suppose
that `h` is almost surely not constant. Then `t_n := max_{Q_{2n}} |h|` tends to infinity by the
Liouville theorem [Lyons–Peres, Section 2.5 and Exercise 2.43]. So, by stationarity, it suffices to
show that `|h| > t_n/2` on at least `c(λ)n²` sites of `Q_{4n}` for all large `n`. We fix a
realization of `h` and `a` for which `h` is not constant and the conclusion of Lemma 5.1 holds, let
`n` be large, …" (Steps 1–2), and Theorem 1.5(a) (Section 1.3, `\label{t.random}`).

"We may suppose" is `Planarity.theorem_1_5_reduction` (conditioning on the translation-invariant event that
`h` is not constant); the cited Liouville theorem is `Homogenization.recurrence_liouville` (recurrence of the
walk with conductances `a ≤ λ` on `ℤ²`).

| Lean | Paper |
| --- | --- |
| `theorem_1_5_a_tmax` | "`t_n` tends to infinity by the Liouville theorem" |
| `theorem_1_5_a_suffices` | "by stationarity, it suffices to show that `\|h\| > t_n/2` on at least `c(λ)n²` sites of `Q_{4n}` for all large `n`" (Fatou's lemma) |
| `theorem_1_5_a_step_1` | Step 1 (`Elliptic/Step1.lean`) |
| `theorem_1_5_a_step_2` | Step 2 (`Elliptic/Step2.lean`) |
| `theorem_1_5_a` | **Theorem 1.5(a)** |
-/

noncomputable section

open Finset MeasureTheory Filter

namespace StationaryHarmonic.Elliptic

open StationaryHarmonic.Homogenization StationaryHarmonic.Lattice StationaryHarmonic.Planarity

namespace TMaxAux

/-- `|h(x)| ≤ t_n` for `x ∈ Q_{2n}`. -/
theorem abs_le_tMax (h : Pt 2 → ℝ) {n : ℕ} {x : Pt 2} (hx : x ∈ cube 2 (2 * n)) :
    |h x| ≤ tMax h n := by
  exact le_csSup (((cube 2 (2 * n) : Set (Pt 2)).toFinite.image _).bddAbove)
    (Set.mem_image_of_mem _ (Finset.mem_coe.2 hx))

/-- `t_n` increases with `n`. -/
theorem tMax_mono (h : Pt 2 → ℝ) : Monotone (tMax h) := by
  intro n m hnm
  refine csSup_le_csSup (((cube 2 (2 * m) : Set (Pt 2)).toFinite.image _).bddAbove)
    ⟨_, Set.mem_image_of_mem _ (show (0 : Pt 2) ∈ (cube 2 (2 * n) : Set (Pt 2)) by
      rw [Finset.mem_coe, cube, Fintype.mem_piFinset]; intro i; simp)⟩ (Set.image_mono fun z hz => ?_)
  simp only [Finset.mem_coe, cube, Fintype.mem_piFinset, Finset.mem_Icc] at hz ⊢
  intro i
  have := hz i
  omega

/-- Every site lies in `Q_{2n}` for some `n`. -/
theorem exists_mem_cube (x : Pt 2) : ∃ n : ℕ, x ∈ cube 2 (2 * n) := by
  refine ⟨(x 0).natAbs + (x 1).natAbs + 1, ?_⟩
  simp only [cube, Fintype.mem_piFinset, Finset.mem_Icc]
  intro i
  have h1 : (x i).natAbs ≤ (x 0).natAbs + (x 1).natAbs := by fin_cases i <;> simp
  omega

end TMaxAux

/-- "`t_n := max_{Q_{2n}} |h|` tends to infinity by the Liouville theorem": the walk with
conductances `a ≤ λ` on `ℤ²` is recurrent, so every bounded `a`-harmonic function is constant. -/
theorem theorem_1_5_a_tmax {Λ : ℝ} (hΛ : 1 ≤ Λ) (c : Pt 2 → Fin 2 → ℝ) (hc : CondBounds Λ c)
    (h : Pt 2 → ℝ) (hh : CHarmonic c h) (hnc : ∃ x, h x ≠ h 0) :
    Tendsto (tMax h) atTop atTop := by
  refine tendsto_atTop_atTop_of_monotone (TMaxAux.tMax_mono h) fun b => ?_
  by_contra hb
  simp only [not_exists, not_le] at hb
  obtain ⟨x, hx⟩ := hnc
  refine hx (recurrence_liouville hΛ c hc h ⟨b, fun y => ?_⟩ (fun y => (hh y).ge) x)
  obtain ⟨n, hn⟩ := TMaxAux.exists_mem_cube y
  exact (TMaxAux.abs_le_tMax h hn).trans (hb n).le

namespace Step3Aux

/-- By stationarity, `P(|h(x)| > M) = P(|h(0)| > M)`. -/
theorem prob_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → Pt 2 → ℝ)
    (hmeas : ∀ x, Measurable fun ω => h ω x)
    (hstat : ∀ y : Pt 2, P.map (fun ω x => h ω (x + y)) = P.map h) (M : ℝ) (x : Pt 2) :
    P {ω | M < |h ω x|} = P {ω | M < |h ω 0|} := by
  have hS : MeasurableSet {f : Pt 2 → ℝ | M < |f 0|} :=
    measurableSet_lt measurable_const (by fun_prop)
  have := Planarity.Theorem15Aux.prob_shift P h hmeas hstat x hS
  simp only [Set.mem_setOf_eq, zero_add] at this
  exact this

/-- By stationarity and Fatou's lemma, `P(|h(0)| > M) ≥ c`. -/
theorem fatou_bound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → Pt 2 → ℝ) (hmeas : ∀ x, Measurable fun ω => h ω x)
    (hstat : ∀ y : Pt 2, P.map (fun ω x => h ω (x + y)) = P.map h) {c₀ M : ℝ}
    (hfrac : ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      c₀ * ((cube 2 (4 * n)).card : ℝ) ≤
        (((cube 2 (4 * n)).filter fun x => M < |h ω x|).card : ℝ)) :
    ENNReal.ofReal c₀ ≤ P {ω | M < |h ω 0|} := by
  classical
  have hAm : ∀ x, MeasurableSet {ω | M < |h ω x|} := fun x =>
    measurableSet_lt measurable_const (hmeas x).abs
  -- the fraction `f n` of the sites `x ∈ Q_{4n}` with `|h(x)| > M`
  set f : ℕ → Ω → ENNReal := fun n ω => ((cube 2 (4 * n)).card : ENNReal)⁻¹ *
    ∑ x ∈ cube 2 (4 * n), {ω | M < |h ω x|}.indicator 1 ω with hf
  have hfm : ∀ n, Measurable (f n) := fun n =>
    (Finset.measurable_sum _ fun x _ => measurable_one.indicator (hAm x)).const_mul _
  have hQ0 : ∀ n, ((cube 2 (4 * n)).card : ENNReal) ≠ 0 := fun n => by
    simp only [ne_eq, Nat.cast_eq_zero, Finset.card_eq_zero]
    exact Finset.nonempty_iff_ne_empty.1 ⟨0, by rw [cube, Fintype.mem_piFinset]; intro i; simp⟩
  -- by stationarity, `E f n = P(|h(0)| > M)`
  have hint : ∀ n, ∫⁻ ω, f n ω ∂P = P {ω | M < |h ω 0|} := fun n => by
    rw [lintegral_const_mul _ (Finset.measurable_sum _ fun x _ => measurable_one.indicator (hAm x)),
      lintegral_finsetSum _ fun x _ => measurable_one.indicator (hAm x)]
    simp only [lintegral_indicator_one (hAm _), prob_eq P h hmeas hstat M, Finset.sum_const,
      nsmul_eq_mul]
    exact ENNReal.inv_mul_cancel_left (hQ0 n) (ENNReal.natCast_ne_top _)
  -- almost surely, `f n ≥ c` for all large `n`
  have hlow : ∀ᵐ ω ∂P, ENNReal.ofReal c₀ ≤ liminf (fun n => f n ω) atTop := by
    filter_upwards [hfrac] with ω hω
    refine le_liminf_of_le (by isBoundedDefault) (hω.mono fun n hn => ?_)
    have hsum : ∑ x ∈ cube 2 (4 * n), {ω | M < |h ω x|}.indicator (1 : Ω → ENNReal) ω =
        (((cube 2 (4 * n)).filter fun x => M < |h ω x|).card : ENNReal) := by
      simp only [Set.indicator_apply, Set.mem_setOf_eq, Pi.one_apply, Finset.sum_boole]
    simp only [hf, hsum]
    rw [← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (Or.inl (hQ0 n)) (Or.inl (ENNReal.natCast_ne_top _)),
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul' (by positivity)]
    exact ENNReal.ofReal_le_ofReal hn
  -- Fatou's lemma
  calc ENNReal.ofReal c₀ = ∫⁻ _, ENNReal.ofReal c₀ ∂P := by simp
    _ ≤ ∫⁻ ω, liminf (fun n => f n ω) atTop ∂P := lintegral_mono_ae hlow
    _ ≤ liminf (fun n => ∫⁻ ω, f n ω ∂P) atTop := lintegral_liminf_le hfm
    _ = P {ω | M < |h ω 0|} := by simp only [hint, liminf_const]

/-- `P(|h(0)| > M) → 0` as `M → ∞` (continuity from above). -/
theorem tail_tendsto {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → Pt 2 → ℝ) (hmeas : ∀ x, Measurable fun ω => h ω x) :
    Tendsto (fun n : ℕ => P {ω | (n : ℝ) < |h ω 0|}) atTop (nhds 0) := by
  set s : ℕ → Set Ω := fun n => {ω | (n : ℝ) < |h ω 0|} with hs
  have hsm : ∀ n, MeasurableSet (s n) := fun n => measurableSet_lt measurable_const (hmeas 0).abs
  have hanti : Antitone s := fun n m hnm ω (hω : (m : ℝ) < |h ω 0|) =>
    show (n : ℝ) < |h ω 0| from lt_of_le_of_lt (by exact_mod_cast hnm) hω
  have hinter : ⋂ n, s n = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun ω hω => ?_
    obtain ⟨n, hn⟩ := exists_nat_ge |h ω 0|
    exact absurd (Set.mem_iInter.1 hω n) (not_lt.2 hn)
  have := tendsto_measure_iInter_atTop (μ := P) (fun n => (hsm n).nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  rwa [hinter, measure_empty] at this

end Step3Aux

/-- "By stationarity, it suffices to show that `|h| > t_n/2` on at least `c(λ)n²` sites of `Q_{4n}`
for all large `n`": if, for every `M > 0`, almost surely the fraction of the sites `x ∈ Q_{4n}` with
`|h(x)| > M` is at least `c` for all large `n`, then (by stationarity and Fatou's lemma)
`P(|h(0)| > M) ≥ c` for every `M`, which is impossible. -/
theorem theorem_1_5_a_suffices {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (h : Ω → Pt 2 → ℝ) (hmeas : ∀ x, Measurable fun ω => h ω x)
    (hstat : ∀ y : Pt 2, P.map (fun ω x => h ω (x + y)) = P.map h) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hfrac : ∀ M : ℝ, 0 < M → ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      c₀ * ((cube 2 (4 * n)).card : ℝ) ≤
        (((cube 2 (4 * n)).filter fun x => M < |h ω x|).card : ℝ)) :
    False := by
  -- `P(|h(0)| > n) ≥ c` for every `n ≥ 1`, but it tends to `0`
  have hlow : ∀ᶠ n : ℕ in atTop, ENNReal.ofReal c₀ ≤ P {ω | (n : ℝ) < |h ω 0|} :=
    (eventually_ge_atTop 1).mono fun n hn =>
      Step3Aux.fatou_bound P h hmeas hstat (hfrac n (by exact_mod_cast hn))
  have := ge_of_tendsto (Step3Aux.tail_tendsto P h hmeas) hlow
  rw [nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at this
  linarith

namespace Theorem15Aux

theorem tMax_neg (h : Pt 2 → ℝ) (n : ℕ) : tMax (-h) n = tMax h n := by
  simp only [tMax, Pi.neg_apply, abs_neg]

theorem bigSet_neg (h : Pt 2 → ℝ) (t : ℝ) : bigSet (-h) t = bigSet h t := by
  simp only [bigSet, Pi.neg_apply, abs_neg]

theorem connSet_neg (h : Pt 2 → ℝ) (n : ℕ) (w : Pt 2) (j : Fin 3) :
    connSet (-h) n w j = connSet h n w j := by
  simp only [connSet, tMax_neg, bigSet_neg]

theorem connection_neg {h : Pt 2 → ℝ} {n : ℕ} {w : Pt 2} {j : Fin 3} {x₀ x₁ : Pt 2}
    (hc : Connection h n w j x₀ x₁) : Connection (-h) n w j x₀ x₁ := by
  simpa only [Connection, connSet_neg, tMax_neg, bigSet_neg] using hc

theorem subSet_neg (h : Pt 2 → ℝ) (t : ℝ) : subSet (-h) t = superSet h t := by
  ext x
  simp only [subSet, superSet, Set.mem_setOf_eq, Pi.neg_apply, neg_lt_neg_iff]

theorem charmonic_neg {c : Pt 2 → Fin 2 → ℝ} {h : Pt 2 → ℝ} (hh : CHarmonic c h) :
    CHarmonic c (-h) := by
  intro x
  have h1 : condLap c (-h) x = -condLap c h x := by
    simp only [condLap, Pi.neg_apply, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h1, hh x, neg_zero]

/-- `Q_s(x)` is finite. -/
theorem boxAt_finite (x : Pt 2) (s : ℝ) : (boxAt x s).Finite := by
  refine ((cube 2 ⌊s⌋₊ : Set (Pt 2)).toFinite.image (· + x)).subset fun z hz => ?_
  refine ⟨z - x, ?_, by simp⟩
  have h : supNorm (z - x) ≤ ⌊s⌋₊ := Nat.le_floor hz
  simp only [supNorm, max_le_iff, Pi.sub_apply] at h
  rw [Finset.mem_coe, cube, Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_Icc]
  fin_cases i <;> simp <;> omega

/-- A nonconstant `f` is nonconstant on `Q_{2n}` for all large `n`. -/
theorem eventually_nonconst (f : Pt 2 → ℝ) (hnc : ∃ x, f x ≠ f 0) :
    ∀ᶠ n in atTop, ∃ x ∈ cube 2 (2 * n), f x ≠ f 0 := by
  obtain ⟨x, hx⟩ := hnc
  refine eventually_atTop.2 ⟨(x 0).natAbs + (x 1).natAbs + 1, fun n hn => ⟨x, ?_, hx⟩⟩
  simp only [cube, Fintype.mem_piFinset, Finset.mem_Icc]
  intro i
  fin_cases i <;> simp <;> omega

/-- `|Q_{4n}| = (8n + 1)² ≤ 81 n²` for `n ≥ 1`. -/
theorem card_cube_le (n : ℕ) (hn : 1 ≤ n) : ((cube 2 (4 * n)).card : ℝ) ≤ 81 * (n : ℝ) ^ 2 := by
  rw [Planarity.Theorem15Aux.card_cube2]
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  push_cast
  nlinarith

end Theorem15Aux

set_option linter.unusedVariables false in
/-- **Theorem 1.5(a).** Let `λ ≥ 1`, and let `h` be a stationary random function on `ℤ²` that is
almost surely `a`-harmonic for some conductances `a` with `λ⁻¹ ≤ a ≤ λ` that depend measurably on
the randomness. Then almost surely `h(x) = h(0)` for every `x ∈ ℤ²`. -/
theorem theorem_1_5_a {Λ : ℝ} (hΛ : 1 ≤ Λ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (c : Ω → Pt 2 → Fin 2 → ℝ) (hcm : ∀ x j, Measurable fun ω => c ω x j)
    (h : Ω → Pt 2 → ℝ) (hmeas : ∀ x, Measurable fun ω => h ω x)
    (hstat : ∀ y : Pt 2, P.map (fun ω x => h ω (x + y)) = P.map h)
    (hch : ∀ᵐ ω ∂P, CondBounds Λ (c ω) ∧ CHarmonic (c ω) (h ω)) :
    ∀ᵐ ω ∂P, ∀ x, h ω x = h ω 0 := by
  by_cases h0 : P {ω | ∃ x, h ω x ≠ h ω 0} = 0
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with ω hω x
    by_contra hx
    exact hω ⟨x, hx⟩
  · exfalso
    -- we may suppose that `h` is almost surely not constant
    obtain ⟨hprob, hstat', hch', hnc'⟩ :=
      Planarity.theorem_1_5_reduction P c h hmeas hstat hch (pos_iff_ne_zero.2 h0)
    haveI := hprob
    -- Lemma 5.1, and the constants of Step 2
    have hpl := lemma_5_1 hΛ _ c h hmeas hstat' hch'
    obtain ⟨c₀, hc₀, n₀, hstep2⟩ := theorem_1_5_a_step_2 hΛ
    -- it suffices to show `|h| > t_n/2` on `c₀ n²` sites of `Q_{4n}`, a fraction `c₀/81`
    refine theorem_1_5_a_suffices _ h hmeas hstat' (c₀ := c₀ / 81) (by positivity) fun M hM => ?_
    filter_upwards [hch', hnc', hpl] with ω hω hn hp
    have ht := theorem_1_5_a_tmax hΛ (c ω) hω.1 (h ω) hω.2 hn
    filter_upwards [ht.eventually_ge_atTop (2 * M), Theorem15Aux.eventually_nonconst (h ω) hn,
      eventually_ge_atTop (max 9 n₀)] with n h1 h2 h3
    have hn9 : 9 ≤ n := le_of_max_le_left h3
    have hcp : ∀ x j, 0 < c ω x j := fun x j =>
      lt_of_lt_of_le (inv_pos.2 (by linarith)) (hω.1 x j).1
    -- Step 1: the region `U`, adjacent to only one of `A₊` and `A₋`
    obtain ⟨w, hw, hwA, j, x₀, x₁, hconn, hxor⟩ :=
      theorem_1_5_a_step_1 hΛ (c ω) hω.1 (h ω) hω.2 hp n hn9 h2
    -- Step 2 for `h` (if `U` is not adjacent to `A₋`) or for `-h` (if it is not adjacent to `A₊`)
    obtain ⟨v, r, -, hsq, hcard, hpos⟩ : ∃ (v : Pt 2) (r : ℝ),
        boxAt v r ⊆ compOf (connSet (h ω) n w j) x₀ ∧ boxAt v r ⊆ (cube 2 (4 * n) : Set (Pt 2)) ∧
          c₀ * (n : ℝ) ^ 2 ≤ ((boxAt v r).ncard : ℝ) ∧ ∀ y ∈ boxAt v r, tMax (h ω) n / 2 < |h ω y| := by
      rcases hxor with ⟨-, hnot⟩ | ⟨-, hnot⟩
      · obtain ⟨v, r, h1, h2, h3, h4⟩ := hstep2 (c ω) hω.1 (h ω) hω.2 n (le_of_max_le_right h3) h2
          w j x₀ x₁ hw hwA hconn hnot
        exact ⟨v, r, h1, h2, h3, fun y hy => lt_of_lt_of_le (h4 y hy) (le_abs_self _)⟩
      · have hh' : CHarmonic (c ω) (-h ω) := Theorem15Aux.charmonic_neg hω.2
        obtain ⟨v, r, h1, h2, h3, h4⟩ := hstep2 (c ω) hω.1 (-h ω) hh' n (le_of_max_le_right h3)
          (by obtain ⟨x, hx, hne⟩ := h2; exact ⟨x, hx, by simpa using hne⟩) w j x₀ x₁ hw
          (by simpa [bigSet, Theorem15Aux.tMax_neg] using hwA)
          (Theorem15Aux.connection_neg hconn)
          (by rwa [Theorem15Aux.connSet_neg, Theorem15Aux.tMax_neg, Theorem15Aux.subSet_neg])
        refine ⟨v, r, by rwa [Theorem15Aux.connSet_neg] at h1, h2, h3, fun y hy => ?_⟩
        have := h4 y hy
        rw [Theorem15Aux.tMax_neg] at this
        exact lt_of_lt_of_le this (neg_le_abs _)
    -- count
    have hfin : (boxAt v r).Finite := Theorem15Aux.boxAt_finite v r
    have hsub : hfin.toFinset ⊆ (cube 2 (4 * n)).filter fun x => M < |h ω x| := by
      intro y hy
      rw [Set.Finite.mem_toFinset] at hy
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_coe.1 (hsq hy), by linarith [hpos y hy]⟩
    have hcard' := Finset.card_le_card hsub
    rw [← Set.ncard_eq_toFinset_card _ hfin] at hcard'
    have hQ := Theorem15Aux.card_cube_le n (by omega)
    calc c₀ / 81 * ((cube 2 (4 * n)).card : ℝ) ≤ c₀ / 81 * (81 * (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hQ (by positivity)
      _ = c₀ * (n : ℝ) ^ 2 := by ring
      _ ≤ _ := hcard
      _ ≤ _ := by exact_mod_cast hcard'

end StationaryHarmonic.Elliptic
