import StationaryHarmonic.Homogenization.Growth
import StationaryHarmonic.LSA.Stationary

/-!
# Section 1.1: Theorem 1.1 from Theorem 1.2

Paper: Section 1.1: Theorem 1.1, "Proof of Theorem 1.1, assuming
Theorem 1.2", and the paragraph after it ("The proof uses only that ... any lower bound that tends to
infinity with `N` would do in place of `e^{bpN}`").

`deduction` is that proof for any class `𝒰` of functions on `ℤ^d` that is closed under
`u ↦ (u - t)/a` and satisfies the conclusion of Theorem 1.2 with some threshold `g(N) → ∞`, under
the only stationarity it uses: for each `j`, the law of `(h(x), h(x + e_j))` does not depend on `x`.
It is used again for Corollary 1.4 (with Theorem 1.3) and for the extensions of Section 1.6. The
measure-theoretic formulation of a stationary random function (`theorem_1_1`) is that of
`LSA.theorem_1_1`: `h : Ω → ℤ^d → ℝ` with measurable values and
`P.map (fun ω x => h ω (x + y)) = P.map h` for every `y`; `theorem_1_1` applies `deduction`. The proofs must
follow the paper (from Theorem 1.2), not cite `LSA.theorem_1_1` or `LSA.stationary_const`.

| Lean | Paper |
| --- | --- |
| `deduction` | the proof of Theorem 1.1 assuming Theorem 1.2, in the generality of the paragraph after it (pair laws, any threshold `g(N) → ∞`) |
| `theorem_1_1` | **Theorem 1.1** |

Private helpers (namespace `LatticeAux`): `crossing_null` is the paragraph's main step (with `2p` the
probability of (1.1) for `u = (h - t)/a` at `{0, e_j}`, `E X_N = 2p`, `P(X_N ≥ p) ≥ p`, and
`E Y_N = P(|u(0)| > g(N)) → 0` against `E Y_N ≥ pκ`); `measure_pair_eq` is the use of the pair laws
(every event used is an event of `(h(x), h(x + e_j))`); the rest is the countable union over `j`,
`x`, rational `t` and `a > 0`, with `LSA.Prob.const_of_unit_invariant`. `theorem_1_1` applies
`deduction` to the harmonic functions with `g(N) = e^{bpN}`; stationarity gives the pair laws.
-/

noncomputable section

open Finset MeasureTheory Filter

namespace StationaryHarmonic.Homogenization

open LSA

variable {d : ℕ}

namespace LatticeAux

/-- The pairs `(h(x), h(x + e_j))` at which (1.1) holds for `u = (h - t)/a`. -/
private def pairSet (t a : ℝ) : Set (ℝ × ℝ) :=
  {z | (z.1 - t) / a * ((z.2 - t) / a) < 0 ∧ 1 ≤ |(z.1 - t) / a| ∧ 1 ≤ |(z.2 - t) / a|}

private lemma measurableSet_pairSet (t a : ℝ) : MeasurableSet (pairSet t a) := by
  have h1 : Measurable fun z : ℝ × ℝ => (z.1 - t) / a := (measurable_fst.sub_const t).div_const a
  have h2 : Measurable fun z : ℝ × ℝ => (z.2 - t) / a := (measurable_snd.sub_const t).div_const a
  exact (measurableSet_lt (h1.mul h2) measurable_const).inter
    ((measurableSet_le measurable_const h1.abs).inter (measurableSet_le measurable_const h2.abs))

/-- The pairs `(h(x), h(x + e_j))` with `|u(x)| > c` for `u = (h - t)/a`. -/
private lemma measurableSet_large (t a c : ℝ) :
    MeasurableSet {z : ℝ × ℝ | c < |(z.1 - t) / a|} :=
  measurableSet_lt measurable_const ((measurable_fst.sub_const t).div_const a).abs

variable {Ω : Type*} [MeasurableSpace Ω]

/-- By the pair laws, an event of `(h(x), h(x + e_j))` has the probability of the same event of
`(h(0), h(e_j))`. -/
private lemma measure_pair_eq (P : Measure Ω) (h : Ω → Pt d → ℝ)
    (hmeas : ∀ x, Measurable fun ω => h ω x)
    (hpair : ∀ (j : Fin d) (x : Pt d),
      P.map (fun ω => (h ω x, h ω (x + unitVec j))) =
        P.map (fun ω => (h ω 0, h ω (unitVec j))))
    (j : Fin d) (x : Pt d) {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) :
    P ((fun ω => (h ω x, h ω (x + unitVec j))) ⁻¹' S) =
      P ((fun ω => (h ω 0, h ω (0 + unitVec j))) ⁻¹' S) := by
  rw [← Measure.map_apply ((hmeas x).prodMk (hmeas _)) hS, hpair j x,
    Measure.map_apply ((hmeas 0).prodMk (hmeas _)) hS, zero_add]

/-- `P(|u(0)| > M)` is small for `M` large. -/
private lemma exists_large_small (P : Measure Ω) [IsProbabilityMeasure P] (f : Ω → ℝ)
    (hf : Measurable f) {ε : ℝ} (hε : 0 < ε) : ∃ M : ℝ, P.real {ω | M < |f ω|} < ε := by
  set D : ℕ → Set Ω := fun n => {ω | (n : ℝ) < |f ω|} with hD
  have hDm : ∀ n, MeasurableSet (D n) := fun n => measurableSet_lt measurable_const hf.abs
  have hDanti : Antitone D := fun n m hnm ω hω =>
    show (n : ℝ) < |f ω| from lt_of_le_of_lt (by exact_mod_cast hnm) hω
  have hDinter : ⋂ n, D n = ∅ := by
    ext ω
    simp only [hD, Set.mem_iInter, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false,
      not_forall, not_lt]
    exact exists_nat_ge _
  have h1 := tendsto_measure_iInter_atTop (μ := P) (fun n => (hDm n).nullMeasurableSet) hDanti
    ⟨0, measure_ne_top _ _⟩
  rw [hDinter, measure_empty] at h1
  obtain ⟨n, hn⟩ := (h1.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))).exists
  exact ⟨n, ENNReal.toReal_lt_of_lt_ofReal hn⟩

/-- **The proof of Theorem 1.1 assuming Theorem 1.2**, the main step: for each `j`, rational or
not `t` and `a > 0`, (1.1) holds for `u = (h - t)/a` on the edge `{0, e_j}` with probability zero.
Otherwise, with `2p` this probability, `X_N` the fraction of the edges of `Q_{ρN}` in direction
`e_j` satisfying (1.1) and `Y_N` the fraction of the sites of `Q_{3N}` with `|u| > g(N)`: by
stationarity `E X_N = 2p` and `E Y_N = P(|u(0)| > g(N)) → 0`; since `X_N ≤ 1`, `P(X_N ≥ p) ≥ p`, and
on this event the growth estimate gives `Y_N ≥ κ`; hence `E Y_N ≥ pκ`. -/
private lemma crossing_null (𝒰 : Set (Pt d → ℝ))
    (h𝒰 : ∀ u ∈ 𝒰, ∀ t a : ℝ, 0 < a → (fun x => (u x - t) / a) ∈ 𝒰) {ρ : ℝ} (hρ : 0 < ρ)
    (hgrowth : ∀ p : ℝ, 0 < p → p ≤ 1 → ∃ κ : ℝ, 0 < κ ∧ ∃ g : ℝ → ℝ, Tendsto g atTop atTop ∧
      ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → ∀ u ∈ 𝒰, ∀ j : Fin d,
        AtLeastFraction (edgesIn (cube d ⌊ρ * N⌋₊) j) (SignPair u j) p →
        AtLeastFraction (cube d ⌊3 * N⌋₊) (fun x => g N < |u x|) κ)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → Pt d → ℝ) (hmeas : ∀ x, Measurable fun ω => h ω x)
    (hpair : ∀ (j : Fin d) (x : Pt d),
      P.map (fun ω => (h ω x, h ω (x + unitVec j))) =
        P.map (fun ω => (h ω 0, h ω (unitVec j))))
    (hU : ∀ᵐ ω ∂P, h ω ∈ 𝒰) (j : Fin d) (t a : ℝ) (ha : 0 < a) :
    P {ω | SignPair (fun x => (h ω x - t) / a) j 0} = 0 := by
  classical
  set u : Ω → Pt d → ℝ := fun ω x => (h ω x - t) / a with hu
  have hum : ∀ x, Measurable fun ω => u ω x := fun x => ((hmeas x).sub_const t).div_const a
  -- the events (1.1) at the edges and `|u| > c` at the sites, and their probabilities
  set A : Pt d → Set Ω := fun x => {ω | SignPair (u ω) j x} with hA
  have hAeq : ∀ x, A x = (fun ω => (h ω x, h ω (x + unitVec j))) ⁻¹' pairSet t a :=
    fun x => rfl
  have hAm : ∀ x, MeasurableSet (A x) := fun x => by
    rw [hAeq]
    exact ((hmeas x).prodMk (hmeas _)) (measurableSet_pairSet t a)
  have hAP : ∀ x, P.real (A x) = P.real (A 0) := fun x => by
    simp only [Measure.real, hAeq, measure_pair_eq P h hmeas hpair j x (measurableSet_pairSet t a)]
  have hLeq : ∀ (c : ℝ) (y : Pt d), {ω | c < |u ω y|} =
      (fun ω => (h ω y, h ω (y + unitVec j))) ⁻¹' {z : ℝ × ℝ | c < |(z.1 - t) / a|} :=
    fun c y => rfl
  have hLm : ∀ (c : ℝ) (y : Pt d), MeasurableSet {ω | c < |u ω y|} :=
    fun c y => measurableSet_lt measurable_const (hum y).abs
  have hLP : ∀ (c : ℝ) (y : Pt d), P.real {ω | c < |u ω y|} = P.real {ω | c < |u ω 0|} :=
    fun c y => by
      simp only [Measure.real, hLeq, measure_pair_eq P h hmeas hpair j y (measurableSet_large t a c)]
  -- suppose that the probability `2p` of (1.1) at `{0, e_j}` is positive
  by_contra hne
  set p := P.real (A 0) / 2 with hp_def
  have hA0 : 0 < P.real (A 0) := ENNReal.toReal_pos hne (measure_ne_top _ _)
  have hp : 0 < p := by positivity
  have hp1 : p ≤ 1 := by
    have : P.real (A 0) ≤ 1 := measureReal_le_one
    linarith
  obtain ⟨κ, hκ, g, hg, N₀, hN₀⟩ := hgrowth p hp hp1
  -- `P(|u(0)| > M) < pκ`, and `N ≥ N₀` with `ρN ≥ 1` and `g(N) ≥ M`
  obtain ⟨M, hM⟩ := exists_large_small P (fun ω => u ω 0) (hum 0) (mul_pos hp hκ)
  obtain ⟨N, hNN₀, hNρ, hgN⟩ := ((eventually_ge_atTop N₀).and
    ((eventually_ge_atTop (1 / ρ)).and (hg.eventually_ge_atTop M))).exists
  set q := ⌊ρ * N⌋₊ with hq
  have hq1 : 1 ≤ q := by
    refine Nat.le_floor ?_
    rw [div_le_iff₀ hρ] at hNρ
    push_cast
    linarith
  -- `X_N` (counted) and `Y_N` (counted)
  set Mc : ℝ := ((edgesIn (cube d q) j).card : ℝ) with hMc
  have hMcpos : 0 < Mc := by
    rw [hMc, edgesIn, Prob.card_edges]
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq1
    positivity
  set V : ℝ := ((cube d ⌊3 * N⌋₊).card : ℝ) with hV
  have hVpos : 0 < V := by rw [hV, Prob.card_cube]; positivity
  set X : Ω → ℝ := fun ω => ∑ x ∈ edgesIn (cube d q) j, (A x).indicator 1 ω with hX
  set Y : Ω → ℝ := fun ω => ∑ y ∈ cube d ⌊3 * N⌋₊, {ω | g N < |u ω y|}.indicator 1 ω with hY
  have hAi : ∀ x ∈ edgesIn (cube d q) j, Integrable ((A x).indicator (1 : Ω → ℝ)) P :=
    fun x _ => (integrable_const (1 : ℝ)).indicator (hAm x)
  have hLi : ∀ y ∈ cube d ⌊3 * N⌋₊,
      Integrable ({ω | g N < |u ω y|}.indicator (1 : Ω → ℝ)) P :=
    fun y _ => (integrable_const (1 : ℝ)).indicator (hLm _ y)
  have hXint : Integrable X P := integrable_finsetSum _ hAi
  have hYint : Integrable Y P := integrable_finsetSum _ hLi
  have hXm : Measurable X := Finset.measurable_sum _ fun x _ => measurable_const.indicator (hAm x)
  have hind : ∀ (C : Set Ω) ω, 0 ≤ C.indicator (1 : Ω → ℝ) ω ∧ C.indicator (1 : Ω → ℝ) ω ≤ 1 :=
    fun C ω => by by_cases h : ω ∈ C <;> simp [h]
  have hX1 : ∀ ω, X ω ≤ Mc := fun ω => by
    calc X ω ≤ ∑ x ∈ edgesIn (cube d q) j, (1 : ℝ) :=
          Finset.sum_le_sum fun x _ => (hind _ ω).2
      _ = Mc := by simp [hMc]
  have hY0 : ∀ ω, 0 ≤ Y ω := fun ω => Finset.sum_nonneg fun y _ => (hind _ ω).1
  have hXc : ∀ ω, X ω = (((edgesIn (cube d q) j).filter (SignPair (u ω) j)).card : ℝ) := by
    intro ω
    rw [Finset.natCast_card_filter]
    simp only [hX, Set.indicator_apply, hA, Set.mem_setOf_eq, Pi.one_apply]
  have hYc : ∀ ω, Y ω = (((cube d ⌊3 * N⌋₊).filter fun y => g N < |u ω y|).card : ℝ) := by
    intro ω
    rw [Finset.natCast_card_filter]
    simp only [hY, Set.indicator_apply, Set.mem_setOf_eq, Pi.one_apply]
  -- by stationarity, `E X = 2p Mc` and `E Y = V P(|u(0)| > g(N))`
  have hEX : ∫ ω, X ω ∂P = Mc * (2 * p) := by
    rw [hX, integral_finsetSum _ hAi]
    simp only [integral_indicator_one (hAm _), hAP, Finset.sum_const, nsmul_eq_mul, hMc]
    ring
  have hEY : ∫ ω, Y ω ∂P = V * P.real {ω | g N < |u ω 0|} := by
    rw [hY, integral_finsetSum _ hLi]
    simp only [integral_indicator_one (hLm _ _), hLP, Finset.sum_const, nsmul_eq_mul, hV]
  -- since `X ≤ Mc`, `P(X ≥ p Mc) ≥ p`
  set G := {ω | p * Mc ≤ X ω} with hG
  have hGm : MeasurableSet G := measurableSet_le measurable_const hXm
  have hGi : Integrable (G.indicator (1 : Ω → ℝ)) P := (integrable_const (1 : ℝ)).indicator hGm
  have hPG : p ≤ P.real G := by
    have hpt : ∀ ω, X ω ≤ p * Mc + Mc * G.indicator 1 ω := fun ω => by
      by_cases hω : ω ∈ G
      · rw [Set.indicator_of_mem hω, Pi.one_apply]
        nlinarith [hX1 ω, hp]
      · rw [Set.indicator_of_notMem hω]
        simp only [hG, Set.mem_setOf_eq, not_le] at hω
        linarith
    have hint : Integrable (fun ω => p * Mc + Mc * G.indicator 1 ω) P :=
      (integrable_const _).add (hGi.const_mul Mc)
    have h2 : ∫ ω, (p * Mc + Mc * G.indicator 1 ω) ∂P = p * Mc + Mc * P.real G := by
      rw [integral_add (integrable_const _) (hGi.const_mul Mc), integral_const,
        integral_const_mul, integral_indicator_one hGm]
      simp
    have h := integral_mono hXint hint hpt
    rw [h2, hEX] at h
    nlinarith
  -- on `{X ≥ p Mc}`, the growth estimate gives `Y ≥ κ V`, so `E Y ≥ κ V p`
  have hYG : ∀ᵐ ω ∂P, κ * V * G.indicator 1 ω ≤ Y ω := by
    filter_upwards [hU] with ω hω
    by_cases hωG : ω ∈ G
    · rw [Set.indicator_of_mem hωG, Pi.one_apply, mul_one, hYc]
      have hfrac : AtLeastFraction (edgesIn (cube d ⌊ρ * N⌋₊) j) (SignPair (u ω) j) p := by
        unfold AtLeastFraction
        rw [← hXc]
        exact hωG
      have h := hN₀ N hNN₀ (u ω) (h𝒰 _ hω t a ha) j hfrac
      unfold AtLeastFraction at h
      convert h using 3
    · rw [Set.indicator_of_notMem hωG, mul_zero]
      exact hY0 ω
  have hEYG : κ * V * P.real G ≤ ∫ ω, Y ω ∂P := by
    have h := integral_mono_ae (hGi.const_mul (κ * V)) hYint hYG
    rwa [integral_const_mul, integral_indicator_one hGm] at h
  -- but `P(|u(0)| > g(N)) ≤ P(|u(0)| > M) < pκ`
  have hsub : P.real {ω | g N < |u ω 0|} ≤ P.real {ω | M < |u ω 0|} :=
    measureReal_mono (fun ω hω => lt_of_le_of_lt hgN hω)
  rw [hEY] at hEYG
  have h1 : κ * V * p ≤ V * P.real {ω | g N < |u ω 0|} :=
    (mul_le_mul_of_nonneg_left hPG (by positivity)).trans hEYG
  have h2 : V * P.real {ω | g N < |u ω 0|} < V * (p * κ) :=
    mul_lt_mul_of_pos_left (hsub.trans_lt hM) hVpos
  nlinarith

end LatticeAux

open LatticeAux

/-- **Proof of Theorem 1.1, assuming Theorem 1.2**, in the generality of the paragraph after it,
for a class `𝒰` of functions closed under `u ↦ (u - t)/a` (`a > 0`) that satisfies the conclusion of
Theorem 1.2 with a threshold `g(N)` tending to infinity in place of `e^{bpN}`: every random function
that lies in `𝒰` almost surely, and for which, for each `j`, the law of `(h(x), h(x + e_j))` does
not depend on `x` (`hpair`), is almost surely constant. -/
theorem deduction (𝒰 : Set (Pt d → ℝ))
    (h𝒰 : ∀ u ∈ 𝒰, ∀ t a : ℝ, 0 < a → (fun x => (u x - t) / a) ∈ 𝒰) {ρ : ℝ} (hρ : 0 < ρ)
    (hgrowth : ∀ p : ℝ, 0 < p → p ≤ 1 → ∃ κ : ℝ, 0 < κ ∧ ∃ g : ℝ → ℝ, Tendsto g atTop atTop ∧
      ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → ∀ u ∈ 𝒰, ∀ j : Fin d,
        AtLeastFraction (edgesIn (cube d ⌊ρ * N⌋₊) j) (SignPair u j) p →
        AtLeastFraction (cube d ⌊3 * N⌋₊) (fun x => g N < |u x|) κ)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → Pt d → ℝ) (hmeas : ∀ x, Measurable fun ω => h ω x)
    (hpair : ∀ (j : Fin d) (x : Pt d),
      P.map (fun ω => (h ω x, h ω (x + unitVec j))) =
        P.map (fun ω => (h ω 0, h ω (unitVec j))))
    (hU : ∀ᵐ ω ∂P, h ω ∈ 𝒰) :
    ∀ᵐ ω ∂P, ∀ x, h ω x = h ω 0 := by
  -- by the main step and the pair laws, (1.1) for `(h - t)/a` has probability zero at every edge
  have hzero : ∀ (x : Pt d) (j : Fin d) (t a : ℝ), 0 < a →
      P {ω | SignPair (fun y => (h ω y - t) / a) j x} = 0 := fun x j t a ha => by
    have e : ∀ x, {ω | SignPair (fun y => (h ω y - t) / a) j x} =
        (fun ω => (h ω x, h ω (x + unitVec j))) ⁻¹' pairSet t a := fun x => rfl
    rw [e, measure_pair_eq P h hmeas hpair j x (measurableSet_pairSet t a), ← e 0]
    exact crossing_null 𝒰 h𝒰 hρ hgrowth P h hmeas hpair hU j t a ha
  -- countably many sites, directions, rational levels `t` and margins `a > 0`
  have hae : ∀ᵐ ω ∂P, ∀ (x : Pt d) (j : Fin d) (t a : ℚ), 0 < a →
      ¬ SignPair (fun y => (h ω y - t) / a) j x := by
    simp only [ae_all_iff]
    intro x j t a ha
    have h0 := hzero x j t a (by exact_mod_cast ha)
    rw [measure_eq_zero_iff_ae_notMem] at h0
    exact h0
  filter_upwards [hae] with ω hω
  refine Prob.const_of_unit_invariant (h ω) fun x j => ?_
  -- two distinct reals lie on opposite sides of `[t - a, t + a]` for rational `t` and `a > 0`
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · obtain ⟨t, ht1, ht2⟩ := exists_rat_btwn hlt
    obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (lt_min (sub_pos.2 ht1) (sub_pos.2 ht2))
    have ha0 : (0 : ℝ) < a := ha1
    have hm1 := min_le_left ((t : ℝ) - h ω (x + unitVec j)) (h ω x - t)
    have hm2 := min_le_right ((t : ℝ) - h ω (x + unitVec j)) (h ω x - t)
    have hu1 : 1 ≤ (h ω x - t) / a := by
      rw [le_div_iff₀ ha0]; linarith
    have hu2 : (h ω (x + unitVec j) - t) / a ≤ -1 := by
      rw [div_le_iff₀ ha0]; linarith
    refine hω x j t a (by exact_mod_cast ha1) ⟨?_, ?_, ?_⟩
    · exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
    · rw [abs_of_pos (by linarith)]; exact hu1
    · rw [abs_of_neg (by linarith)]; linarith
  · obtain ⟨t, ht1, ht2⟩ := exists_rat_btwn hlt
    obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (lt_min (sub_pos.2 ht1) (sub_pos.2 ht2))
    have ha0 : (0 : ℝ) < a := ha1
    have hm1 := min_le_left ((t : ℝ) - h ω x) (h ω (x + unitVec j) - t)
    have hm2 := min_le_right ((t : ℝ) - h ω x) (h ω (x + unitVec j) - t)
    have hu1 : 1 ≤ (h ω (x + unitVec j) - t) / a := by
      rw [le_div_iff₀ ha0]; linarith
    have hu2 : (h ω x - t) / a ≤ -1 := by
      rw [div_le_iff₀ ha0]; linarith
    refine hω x j t a (by exact_mod_cast ha1) ⟨?_, ?_, ?_⟩
    · exact mul_neg_of_neg_of_pos (by linarith) (by linarith)
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; exact hu1

/-- **Theorem 1.1.** Let `d ≥ 1` and let `h` be a stationary random harmonic function on `ℤ^d`. Then
almost surely `h(x) = h(0)` for every `x ∈ ℤ^d`. -/
theorem theorem_1_1 (hd : 1 ≤ d) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (h : Ω → Pt d → ℝ) (hmeas : ∀ x, Measurable fun ω => h ω x)
    (hstat : ∀ y : Pt d, P.map (fun ω x => h ω (x + y)) = P.map h)
    (hharm : ∀ᵐ ω ∂P, ∀ x, discreteLaplacian (h ω) x = 0) :
    ∀ᵐ ω ∂P, ∀ x, h ω x = h ω 0 := by
  -- Theorem 1.2 for the class of harmonic functions, with the threshold `g(N) = e^{bpN}`
  obtain ⟨ρ, hρ, b, hb, hgrowth⟩ := theorem_1_2 hd
  refine deduction {u | ∀ x, discreteLaplacian u x = 0} ?_ hρ ?_ P h hmeas ?_ hharm
  · -- `(u - t)/a` is harmonic if `u` is
    intro u hu t a ha
    show ∀ x, discreteLaplacian (fun x => (u x - t) / a) x = 0
    intro x
    have h0 : discreteLaplacian u x = 0 := hu x
    simp only [discreteLaplacian] at h0 ⊢
    have e : ∑ j : Fin d, (((u (x + unitVec j) - t) / a - (u x - t) / a) +
        ((u (x - unitVec j) - t) / a - (u x - t) / a)) =
          a⁻¹ * ∑ j : Fin d, ((u (x + unitVec j) - u x) + (u (x - unitVec j) - u x)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by field_simp; ring
    rw [e, mul_left_comm, h0, mul_zero]
  · -- `e^{bpN} → ∞`
    intro p hp hp1
    obtain ⟨κ, hκ, N₀, hN₀⟩ := hgrowth p hp hp1
    exact ⟨κ, hκ, fun N => Real.exp (b * p * N),
      Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (mul_pos hb hp)), N₀,
      fun N hN u hu j hfrac => hN₀ N hN u hu j hfrac⟩
  · -- stationarity gives the pair laws: `(h(x), h(x + e_j))` is `(h(0), h(e_j))` of the translate
    intro j x
    have hφ : Measurable fun f : Pt d → ℝ => (f 0, f (unitVec j)) :=
      (measurable_pi_apply 0).prodMk (measurable_pi_apply _)
    have e1 : (fun ω => (h ω x, h ω (x + unitVec j))) =
        (fun f : Pt d → ℝ => (f 0, f (unitVec j))) ∘ fun ω y => h ω (y + x) := by
      funext ω
      simp [add_comm]
    have e2 : (fun ω => (h ω 0, h ω (unitVec j))) =
        (fun f : Pt d → ℝ => (f 0, f (unitVec j))) ∘ h := rfl
    rw [e1, e2, ← Measure.map_map hφ (measurable_pi_lambda _ fun y => hmeas (y + x)), hstat x,
      Measure.map_map hφ (measurable_pi_lambda _ hmeas)]

end StationaryHarmonic.Homogenization
