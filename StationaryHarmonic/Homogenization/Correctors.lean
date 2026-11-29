import StationaryHarmonic.Homogenization.Harnack

/-!
# Section 6.1: joint stationarity, harmonic coordinates and (6.3)

Paper: Section 6.1, the two paragraphs between Lemma 6.1 and
Lemma 6.2: the reduction to a jointly stationary pair `(c, h)` (tightness and weak limits), the
harmonic coordinates `Φ` (the discrete analogue of Armstrong–Kuusi, *Elliptic homogenization from
qualitative to quantitative*, arXiv:2210.06488v2, Proposition 1.14 and (1.124)), the upgrade from
`L²` to `L^∞` sublinearity by Delmotte, Propositions 5.3 and 6.2 (as in Armstrong–Kuusi,
Exercise 1.19), and (6.3). The numbers in this file (Section 6.1, Lemma 6.1, Lemma 6.2, (6.3)) are those of the text this proof was first written from, not of the paper.

Random conductances are `c : Ω → ℤ² → Fin 2 → ℝ`; `(c, h)` is jointly stationary when
`P.map (fun ω => (shiftC z (c ω), shiftF z (h ω))) = P.map (fun ω => (c ω, h ω))` for every `z`.
The harmonic coordinates are `Φ : Ω → ℤ² → ℝ²`, their increments `incrField (Φ ω)`.

| Lean | Paper |
| --- | --- |
| `joint_stationary_reduction` | "We first reduce to the case where `(c, h)` is jointly stationary" |
| `corrector` | the discrete analogue of AK, Proposition 1.14 and (1.124): `Φ` with `Φ(0) = 0`, `c`-harmonic coordinates, increments stationary jointly with `(c, h)`, and the root-mean-square of `Φ(x) - x - a_n` over `Q_{2n}` is `o(n)` |
| `sublinear_upgrade` | Delmotte, Props. 5.3 and 6.2 (AK, Exercise 1.19): `max_{Q_n} |Φ(x) - x - a_n| = o(n)`, hence (6.3) |
| `eq_6_3` | (6.3) for the harmonic coordinates |

## Proofs

* `joint_stationary_reduction`: the averages `P_n` are tight (Prokhorov,
  `isCompact_closure_of_isTightMeasureSet`); a cluster point inherits the closed conditions that the
  `P_n` satisfy (second marginal, support by the portmanteau theorem) and, by the Følner property of
  the boxes, translation invariance.
* `corrector`: on the space of conductances with `ν = law(c)`, the corrector field `g^k` is minus the
  orthogonal projection of `e_k` onto the closure of the gradients of bounded functions, in `L²` with
  the weights `c(0, e_i)` (the variational proof of AK, Proposition 1.14; only stationarity is used).
  Orthogonality gives the divergence equation and the closure gives `curl g = 0`, almost surely; `Φ`
  is the path sum of `e_k + g^k`. For (1.124), `g^k` is approximated by gradients `∇ψ` of bounded
  `ψ`; the path sums of the residual are bounded by maximal functions along the axes, and Garsia's
  maximal ergodic lemma (the weak `(1,1)` and strong `(2,2)` maximal inequalities) shows that the
  limsup of `corrRms² / n²` exceeds any `λ > 0` with probability `O(‖g - ∇ψ‖²)`, hence zero. This
  replaces the pointwise ergodic theorem, which Mathlib does not have.
* `sublinear_upgrade`: Delmotte, Proposition 5.3 bounds `Φ - a_n` by `Cn` on `Q_{3n/2}`, and
  Proposition 6.2 then gives a common modulus of continuity at scale `n`; a large value of
  `|Φ(x) - x - a_n|` would persist on a box of size comparable to `n`, against the root-mean-square
  bound. At `x = 0` this bounds `a_n`.
-/

noncomputable section

open Finset MeasureTheory Filter Topology

namespace StationaryHarmonic.Homogenization

/-! ### Boxes and translations; the reduction to joint stationarity (helpers) -/

namespace Correctors

theorem mem_cube_iff_norm {d n : ℕ} {x : Pt d} : x ∈ cube d n ↔ ‖x‖ ≤ (n : ℝ) := by
  rw [pi_norm_le_iff_of_nonneg (Nat.cast_nonneg n)]
  simp only [cube, Fintype.mem_piFinset, Finset.mem_Icc, Int.norm_eq_abs, abs_le]
  refine forall_congr' fun k => ?_
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

theorem card_cube (d n : ℕ) : ((cube d n).card : ℝ) = (2 * (n : ℝ) + 1) ^ d := by
  simp only [cube, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  push_cast
  congr 1
  have : ((n : ℤ) + 1 - -(n : ℤ)).toNat = 2 * n + 1 := by omega
  rw [this]; push_cast; ring

/-! ### Translations -/

theorem shiftC_shiftC {d : ℕ} (y z : Pt d) (a : Pt d → Fin d → ℝ) :
    shiftC y (shiftC z a) = shiftC (y + z) a := by
  ext x j; simp [shiftC, add_assoc]

theorem shiftF_shiftF {d : ℕ} (y z : Pt d) (f : Pt d → ℝ) :
    shiftF y (shiftF z f) = shiftF (y + z) f := by
  ext x; simp [shiftF, add_assoc]

theorem condBounds_shiftC {d : ℕ} {Λ : ℝ} {a : Pt d → Fin d → ℝ} (h : CondBounds Λ a) (z : Pt d) :
    CondBounds Λ (shiftC z a) := fun x j => h (x + z) j

theorem condLap_shift {d : ℕ} (a : Pt d → Fin d → ℝ) (f : Pt d → ℝ) (z x : Pt d) :
    condLap (shiftC z a) (shiftF z f) x = condLap a f (x + z) := by
  unfold condLap shiftC shiftF
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [add_right_comm x, sub_add_eq_add_sub]

theorem cHarmonic_shift {d : ℕ} {a : Pt d → Fin d → ℝ} {f : Pt d → ℝ} (h : CHarmonic a f)
    (z : Pt d) : CHarmonic (shiftC z a) (shiftF z f) := fun x => by
  rw [condLap_shift]; exact h _

theorem continuous_shiftC {d : ℕ} (z : Pt d) :
    Continuous (shiftC z : (Pt d → Fin d → ℝ) → Pt d → Fin d → ℝ) :=
  continuous_pi fun x => continuous_pi fun j =>
    (continuous_apply j).comp (continuous_apply (x + z))

theorem continuous_shiftF {d : ℕ} (z : Pt d) : Continuous (shiftF z : (Pt d → ℝ) → Pt d → ℝ) :=
  continuous_pi fun x => continuous_apply (x + z)

theorem measurable_shiftC {d : ℕ} (z : Pt d) :
    Measurable (shiftC z : (Pt d → Fin d → ℝ) → Pt d → Fin d → ℝ) :=
  measurable_pi_iff.2 fun x => measurable_pi_iff.2 fun j =>
    (measurable_pi_apply j).comp (measurable_pi_apply (x + z))

theorem measurable_shiftF {d : ℕ} (z : Pt d) : Measurable (shiftF z : (Pt d → ℝ) → Pt d → ℝ) :=
  measurable_pi_iff.2 fun x => measurable_pi_apply (x + z)

/-- The translation of pairs. -/
def shiftP (z : Pt 2) (q : (Pt 2 → Fin 2 → ℝ) × (Pt 2 → ℝ)) :
    (Pt 2 → Fin 2 → ℝ) × (Pt 2 → ℝ) := (shiftC z q.1, shiftF z q.2)

theorem shiftP_shiftP (y z : Pt 2) (q : (Pt 2 → Fin 2 → ℝ) × (Pt 2 → ℝ)) :
    shiftP y (shiftP z q) = shiftP (y + z) q := by
  simp [shiftP, shiftC_shiftC, shiftF_shiftF]

theorem continuous_shiftP (z : Pt 2) : Continuous (shiftP z) :=
  ((continuous_shiftC z).comp continuous_fst).prodMk ((continuous_shiftF z).comp continuous_snd)

theorem measurable_shiftP (z : Pt 2) : Measurable (shiftP z) :=
  ((measurable_shiftC z).comp measurable_fst).prodMk ((measurable_shiftF z).comp measurable_snd)

/-- The closed set of pairs `(c, h)` with `Λ⁻¹ ≤ c ≤ Λ` and `h` `c`-harmonic. -/
theorem isClosed_harmonicPairs (Λ : ℝ) :
    IsClosed {q : (Pt 2 → Fin 2 → ℝ) × (Pt 2 → ℝ) | CondBounds Λ q.1 ∧ CHarmonic q.1 q.2} := by
  simp only [CondBounds, CHarmonic, Set.setOf_and, Set.setOf_forall]
  refine IsClosed.inter (isClosed_iInter fun x => isClosed_iInter fun j => IsClosed.inter ?_ ?_)
    (isClosed_iInter fun x => ?_)
  · exact isClosed_le continuous_const (by fun_prop)
  · exact isClosed_le (by fun_prop) continuous_const
  · refine isClosed_eq ?_ continuous_const
    unfold condLap
    fun_prop

/-- `|Σ_T I - Σ_U I| ≤ M (|T \ U| + |U \ T|)` when `|I| ≤ M`. -/
theorem abs_sum_sub_sum_le {α : Type*} [DecidableEq α] (T U : Finset α) (I : α → ℝ) {M : ℝ}
    (hI : ∀ a, |I a| ≤ M) :
    |∑ a ∈ T, I a - ∑ a ∈ U, I a| ≤ M * ((T \ U).card + (U \ T).card) := by
  have h1 := Finset.sum_sdiff (s₁ := T ∩ U) (s₂ := T) (f := I) Finset.inter_subset_left
  have h2 := Finset.sum_sdiff (s₁ := T ∩ U) (s₂ := U) (f := I) Finset.inter_subset_right
  have e1 : T \ (T ∩ U) = T \ U := by ext; simp
  have e2 : U \ (T ∩ U) = U \ T := by ext; simp
  rw [e1] at h1; rw [e2] at h2
  have : ∑ a ∈ T, I a - ∑ a ∈ U, I a = ∑ a ∈ T \ U, I a - ∑ a ∈ U \ T, I a := by linarith
  rw [this]
  have b1 : |∑ a ∈ T \ U, I a| ≤ M * (T \ U).card := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ a ∈ T \ U, |I a| ≤ ∑ a ∈ T \ U, M := Finset.sum_le_sum fun a _ => hI a
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  have b2 : |∑ a ∈ U \ T, I a| ≤ M * (U \ T).card := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ a ∈ U \ T, |I a| ≤ ∑ a ∈ U \ T, M := Finset.sum_le_sum fun a _ => hI a
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  calc _ ≤ |∑ a ∈ T \ U, I a| + |∑ a ∈ U \ T, I a| := abs_sub _ _
    _ ≤ _ := by rw [mul_add]; exact add_le_add b1 b2

/-- The Følner property of the boxes: `|(Q_n + y) \ Q_n| + |Q_n \ (Q_n + y)| ≤ 8 ‖y‖ (2n + 1)`. -/
theorem card_sdiff_translate_le (y : Pt 2) (m n : ℕ) (hm : ‖y‖ ≤ m) (hmn : m ≤ n) :
    ((((cube 2 n).image (· + y)) \ cube 2 n).card : ℝ) +
      ((cube 2 n \ (cube 2 n).image (· + y)).card : ℝ) ≤ 8 * m * (2 * n + 1) := by
  have hsub1 : cube 2 (n - m) ⊆ cube 2 n := by
    intro w hw; rw [mem_cube_iff_norm] at hw ⊢
    have : ((n - m : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n m
    linarith
  have hsub2 : cube 2 (n - m) ⊆ (cube 2 n).image (· + y) := by
    intro w hw
    rw [Finset.mem_image]
    refine ⟨w - y, ?_, by simp⟩
    rw [mem_cube_iff_norm] at hw ⊢
    have : ((n - m : ℕ) : ℝ) = n - m := by push_cast [Nat.cast_sub hmn]; ring
    calc ‖w - y‖ ≤ ‖w‖ + ‖y‖ := norm_sub_le _ _
      _ ≤ n := by linarith
  have hcardT : ((cube 2 n).image (· + y)).card = (cube 2 n).card :=
    Finset.card_image_of_injective _ (add_left_injective y)
  have c1 : ((((cube 2 n).image (· + y)) \ cube 2 n).card : ℝ) ≤
      (cube 2 n).card - (cube 2 (n - m)).card := by
    have h := Finset.card_le_card (Finset.sdiff_subset_sdiff (le_refl ((cube 2 n).image (· + y)))
      hsub1)
    rw [Finset.card_sdiff_of_subset hsub2, hcardT] at h
    have := Finset.card_le_card hsub1
    have h' : ((((cube 2 n).image (· + y)) \ cube 2 n).card : ℝ) ≤
        (((cube 2 n).card - (cube 2 (n - m)).card : ℕ) : ℝ) := by exact_mod_cast h
    rwa [Nat.cast_sub this] at h'
  have c2 : ((cube 2 n \ (cube 2 n).image (· + y)).card : ℝ) ≤
      (cube 2 n).card - (cube 2 (n - m)).card := by
    have h := Finset.card_le_card (Finset.sdiff_subset_sdiff (le_refl (cube 2 n)) hsub2)
    rw [Finset.card_sdiff_of_subset hsub1] at h
    have := Finset.card_le_card hsub1
    have h' : ((cube 2 n \ (cube 2 n).image (· + y)).card : ℝ) ≤
        (((cube 2 n).card - (cube 2 (n - m)).card : ℕ) : ℝ) := by exact_mod_cast h
    rwa [Nat.cast_sub this] at h'
  have : ((cube 2 n).card : ℝ) - (cube 2 (n - m)).card ≤ 4 * m * (2 * n + 1) := by
    rw [card_cube, card_cube]
    have : ((n - m : ℕ) : ℝ) = n - m := by push_cast [Nat.cast_sub hmn]; ring
    rw [this]
    have : (m : ℝ) ≤ n := by exact_mod_cast hmn
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith
  linarith

/-- The average of the integrals over translates by `z ∈ Q_n` changes by at most
`8 m M / (2n + 1)` when translated by `y`, `‖y‖ ≤ m ≤ n`, if `|I| ≤ M`. -/
theorem avg_shift_bound (I : Pt 2 → ℝ) {M : ℝ} (hI : ∀ w, |I w| ≤ M) (y : Pt 2) (m n : ℕ)
    (hm : ‖y‖ ≤ m) (hmn : m ≤ n) :
    |((cube 2 n).card : ℝ)⁻¹ * ∑ z ∈ cube 2 n, I (y + z) -
      ((cube 2 n).card : ℝ)⁻¹ * ∑ z ∈ cube 2 n, I z| ≤ 8 * m * M / (2 * n + 1) := by
  classical
  have hsum : ∑ z ∈ cube 2 n, I (y + z) = ∑ w ∈ (cube 2 n).image (· + y), I w := by
    rw [Finset.sum_image (fun a _ b _ hab => add_right_cancel hab)]
    exact Finset.sum_congr rfl fun z _ => by rw [add_comm]
  have hM : 0 ≤ M := (abs_nonneg _).trans (hI 0)
  have h1 := abs_sum_sub_sum_le ((cube 2 n).image (· + y)) (cube 2 n) I hI
  have h2 := card_sdiff_translate_le y m n hm hmn
  have hpos : (0 : ℝ) < (cube 2 n).card := by rw [card_cube]; positivity
  rw [← mul_sub, abs_mul, abs_inv, abs_of_pos hpos, hsum, inv_mul_le_iff₀ hpos, card_cube]
  have h3 : M * ((((cube 2 n).image (· + y)) \ cube 2 n).card +
      (cube 2 n \ (cube 2 n).image (· + y)).card : ℝ) ≤ M * (8 * m * (2 * n + 1)) :=
    mul_le_mul_of_nonneg_left h2 hM
  have h4 : (2 * (n : ℝ) + 1) ^ 2 * (8 * m * M / (2 * n + 1)) = M * (8 * m * (2 * n + 1)) := by
    field_simp
  linarith

/-- The integral against an average of measures. -/
theorem integral_avg {α : Type*} [MeasurableSpace α] (μs : Pt 2 → Measure α)
    [∀ z, IsFiniteMeasure (μs z)] (n : ℕ) (g : α → ℝ) (hg : ∀ z, Integrable g (μs z)) :
    ∫ q, g q ∂(((cube 2 n).card : ENNReal)⁻¹ • ∑ z ∈ cube 2 n, μs z) =
      ((cube 2 n).card : ℝ)⁻¹ * ∑ z ∈ cube 2 n, ∫ q, g q ∂(μs z) := by
  rw [integral_smul_measure, integral_finsetSum_measure (fun z _ => hg z), smul_eq_mul,
    ENNReal.toReal_inv, ENNReal.toReal_natCast]

end Correctors

open Correctors in
/-- **The reduction to joint stationarity** (proof of Theorem 1.5(a), first paragraph): if `h` is
stationary and almost surely `c`-harmonic for random conductances with `Λ⁻¹ ≤ c ≤ Λ`, then there
is a translation-invariant probability measure on pairs `(c', h')`, carried by the pairs with
`Λ⁻¹ ≤ c' ≤ Λ` and `h'` `c'`-harmonic, whose second marginal is the law of `h` (any weak limit
point of the averages `P_n` over `z ∈ Q_n` of the laws of the translated pairs). -/
theorem joint_stationary_reduction {Λ : ℝ} (hΛ : 1 ≤ Λ) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (c : Ω → Pt 2 → Fin 2 → ℝ)
    (hcm : ∀ x j, Measurable fun ω => c ω x j) (h : Ω → Pt 2 → ℝ)
    (hmeas : ∀ x, Measurable fun ω => h ω x)
    (hstat : ∀ y : Pt 2, P.map (fun ω x => h ω (x + y)) = P.map h)
    (hch : ∀ᵐ ω ∂P, CondBounds Λ (c ω) ∧ CHarmonic (c ω) (h ω)) :
    ∃ Q : Measure ((Pt 2 → Fin 2 → ℝ) × (Pt 2 → ℝ)), IsProbabilityMeasure Q ∧
      (∀ z : Pt 2, Q.map (fun q => (shiftC z q.1, shiftF z q.2)) = Q) ∧
      (∀ᵐ q ∂Q, CondBounds Λ q.1 ∧ CHarmonic q.1 q.2) ∧ Q.map Prod.snd = P.map h := by
  classical
  -- `1 ≤ Λ` is not needed for the reduction
  have _ := hΛ
  have hcmeas : Measurable c := measurable_pi_iff.2 fun x => measurable_pi_iff.2 fun j => hcm x j
  have hhmeas : Measurable h := measurable_pi_iff.2 hmeas
  have hpair : ∀ z, Measurable fun ω => shiftP z (c ω, h ω) := fun z =>
    (measurable_shiftP z).comp (hcmeas.prodMk hhmeas)
  set L : Pt 2 → Measure ((Pt 2 → Fin 2 → ℝ) × (Pt 2 → ℝ)) :=
    fun z => P.map fun ω => shiftP z (c ω, h ω) with hL
  have hLprob : ∀ z, IsProbabilityMeasure (L z) := fun z =>
    Measure.isProbabilityMeasure_map (hpair z).aemeasurable
  set Pn : ℕ → Measure ((Pt 2 → Fin 2 → ℝ) × (Pt 2 → ℝ)) :=
    fun n => ((cube 2 n).card : ENNReal)⁻¹ • ∑ z ∈ cube 2 n, L z with hPn
  have hcard0 : ∀ n, ((cube 2 n).card : ENNReal) ≠ 0 := fun n => by
    have : (0 : ℝ) < (cube 2 n).card := by rw [card_cube]; positivity
    exact_mod_cast (Nat.cast_pos.1 this).ne'
  have hPn_apply : ∀ n A, Pn n A = ((cube 2 n).card : ENNReal)⁻¹ * ∑ z ∈ cube 2 n, L z A := by
    intro n A
    simp only [hPn, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply, smul_eq_mul]
  have hPnprob : ∀ n, IsProbabilityMeasure (Pn n) := fun n => ⟨by
    rw [hPn_apply]
    simp only [measure_univ, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact ENNReal.inv_mul_cancel (hcard0 n) (ENNReal.natCast_ne_top _)⟩
  set Pn' : ℕ → ProbabilityMeasure ((Pt 2 → Fin 2 → ℝ) × (Pt 2 → ℝ)) :=
    fun n => ⟨Pn n, hPnprob n⟩ with hPn'
  -- the closed set of admissible pairs
  set F := {q : (Pt 2 → Fin 2 → ℝ) × (Pt 2 → ℝ) | CondBounds Λ q.1 ∧ CHarmonic q.1 q.2} with hF
  have hFc : IsClosed F := isClosed_harmonicPairs Λ
  have hLF : ∀ z, L z Fᶜ = 0 := by
    intro z
    rw [hL, Measure.map_apply (hpair z) hFc.measurableSet.compl]
    refine measure_mono_null ?_ (ae_iff.1 hch)
    intro ω hω hgood
    exact hω ⟨condBounds_shiftC hgood.1 z, cHarmonic_shift hgood.2 z⟩
  have hPnF : ∀ n, Pn n Fᶜ = 0 := fun n => by simp [hPn_apply, hLF]
  -- the second marginals
  have hLsnd : ∀ z, (L z).map Prod.snd = P.map h := by
    intro z
    rw [hL, Measure.map_map measurable_snd (hpair z)]
    exact hstat z
  have hPnsnd : ∀ n, (Pn n).map Prod.snd = P.map h := by
    intro n
    ext A hA
    rw [Measure.map_apply measurable_snd hA, hPn_apply]
    have : ∀ z, L z (Prod.snd ⁻¹' A) = (P.map h) A := fun z => by
      rw [← Measure.map_apply measurable_snd hA, hLsnd]
    simp only [this, Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
    rw [ENNReal.inv_mul_cancel (hcard0 n) (ENNReal.natCast_ne_top _), one_mul]
  -- tightness
  have hK₁ : IsCompact (Set.pi Set.univ fun _ : Pt 2 =>
      Set.pi Set.univ fun _ : Fin 2 => Set.Icc Λ⁻¹ Λ) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have htight : IsTightMeasureSet
      {x | ∃ μ ∈ Set.range Pn', (μ : Measure ((Pt 2 → Fin 2 → ℝ) × (Pt 2 → ℝ))) = x} := by
    apply IsTightMeasureSet.prodMk
    · rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
      intro ε _
      refine ⟨_, hK₁, ?_⟩
      rintro μ ⟨ν, ⟨μ', ⟨n, rfl⟩, rfl⟩, rfl⟩
      rw [Measure.fst_apply hK₁.isClosed.measurableSet.compl]
      refine le_of_eq_of_le ?_ bot_le
      refine measure_mono_null ?_ (hPnF n)
      intro q hq hqF
      exact hq fun x _ j _ => hqF.1 x j
    · refine (isTightMeasureSet_singleton (μ := P.map h)).subset ?_
      rintro μ ⟨ν, ⟨μ', ⟨n, rfl⟩, rfl⟩, rfl⟩
      exact Set.mem_singleton_iff.2 (hPnsnd n)
  -- a cluster point
  have hK := isCompact_closure_of_isTightMeasureSet htight
  obtain ⟨Q, -, hQ⟩ := hK.exists_clusterPt (f := map Pn' atTop)
    (le_principal_iff.2 (mem_map.2 (univ_mem' fun n => subset_closure ⟨n, rfl⟩)))
  have hQ' : MapClusterPt Q atTop Pn' := hQ
  have key : ∀ C : Set (ProbabilityMeasure ((Pt 2 → Fin 2 → ℝ) × (Pt 2 → ℝ))), IsClosed C →
      ∀ N, (∀ n, N ≤ n → Pn' n ∈ C) → Q ∈ C := by
    intro C hC N hN
    exact closure_minimal (by rintro _ ⟨n, hn, rfl⟩; exact hN n hn) hC
      ((mapClusterPt_atTop_iff_forall_mem_closure.1 hQ') N)
  refine ⟨Q, inferInstance, ?_, ?_, ?_⟩
  · -- invariance under translations
    intro y
    change (Q : Measure _).map (shiftP y) = Q
    have hint : ∀ f : BoundedContinuousFunction ((Pt 2 → Fin 2 → ℝ) × (Pt 2 → ℝ)) ℝ,
        ∫ q, f (shiftP y q) ∂(Q : Measure _) = ∫ q, f q ∂(Q : Measure _) := by
      intro f
      refine eq_of_forall_dist_le fun ε hε => ?_
      set fy := f.compContinuous ⟨shiftP y, continuous_shiftP y⟩ with hfy
      set m := ⌈‖y‖⌉₊ with hm
      set N := max m ⌈8 * m * ‖f‖ / ε⌉₊ with hNdef
      have hC : IsClosed {μ : ProbabilityMeasure ((Pt 2 → Fin 2 → ℝ) × (Pt 2 → ℝ)) |
          |∫ q, fy q ∂(μ : Measure _) - ∫ q, f q ∂(μ : Measure _)| ≤ ε} :=
        isClosed_le (continuous_abs.comp
          ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction fy).sub
            (ProbabilityMeasure.continuous_integral_boundedContinuousFunction f)))
          continuous_const
      have hmem := key _ hC N (fun n hn => by
        simp only [Set.mem_setOf_eq, hPn']
        change |∫ q, fy q ∂(Pn n) - ∫ q, f q ∂(Pn n)| ≤ ε
        rw [hPn, integral_avg _ _ _ (fun z => fy.integrable _),
          integral_avg _ _ _ (fun z => f.integrable _)]
        have hI : ∀ z, ∫ q, fy q ∂(L z) = ∫ ω, f (shiftP (y + z) (c ω, h ω)) ∂P := fun z => by
          rw [hL, integral_map (hpair z).aemeasurable fy.continuous.aestronglyMeasurable]
          simp [hfy, shiftP_shiftP]
        have hI' : ∀ z, ∫ q, f q ∂(L z) = ∫ ω, f (shiftP z (c ω, h ω)) ∂P := fun z => by
          rw [hL, integral_map (hpair z).aemeasurable f.continuous.aestronglyMeasurable]
        simp only [hI, hI']
        have hbd : ∀ w, |∫ ω, f (shiftP w (c ω, h ω)) ∂P| ≤ ‖f‖ := fun w => by
          rw [← Real.norm_eq_abs]
          refine (norm_integral_le_of_norm_le_const (C := ‖f‖)
            (Eventually.of_forall fun ω => f.norm_coe_le_norm _)).trans ?_
          simp
        have hmn : m ≤ n := (le_max_left _ _).trans hn
        refine (avg_shift_bound _ hbd y m n (Nat.le_ceil _) hmn).trans ?_
        rw [div_le_iff₀ (by positivity)]
        have h1 : 8 * (m : ℝ) * ‖f‖ / ε ≤ n := by
          refine (Nat.le_ceil _).trans ?_
          exact_mod_cast (le_max_right _ _).trans hn
        rw [div_le_iff₀ hε] at h1
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        nlinarith)
      rw [Real.dist_eq]
      exact hmem
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
    rw [integral_map (measurable_shiftP y).aemeasurable f.continuous.aestronglyMeasurable]
    exact hint f
  · -- the support
    have hLf : Tendsto (id : ProbabilityMeasure ((Pt 2 → Fin 2 → ℝ) × (Pt 2 → ℝ)) → _)
        (𝓝 Q ⊓ map Pn' atTop) (𝓝 Q) := tendsto_id.mono_left inf_le_left
    haveI : NeBot (𝓝 Q ⊓ map Pn' atTop) := hQ
    have h1 := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hLf hFc.isOpen_compl
    have h2 : (𝓝 Q ⊓ map Pn' atTop).liminf
        (fun μ => ((id μ : ProbabilityMeasure _) : Measure _) Fᶜ) = 0 := by
      have : ∀ᶠ μ in 𝓝 Q ⊓ map Pn' atTop,
          ((id μ : ProbabilityMeasure ((Pt 2 → Fin 2 → ℝ) × (Pt 2 → ℝ))) : Measure _) Fᶜ = 0 :=
        Filter.mem_inf_of_right (mem_map.2 (univ_mem' fun n => hPnF n))
      rw [Filter.liminf_congr this, liminf_const]
    rw [h2, nonpos_iff_eq_zero] at h1
    exact ae_iff.2 h1
  · -- the second marginal
    set μh : ProbabilityMeasure (Pt 2 → ℝ) :=
      ⟨P.map h, Measure.isProbabilityMeasure_map hhmeas.aemeasurable⟩ with hμh
    have hC : IsClosed {μ : ProbabilityMeasure ((Pt 2 → Fin 2 → ℝ) × (Pt 2 → ℝ)) |
        μ.map measurable_snd.aemeasurable = μh} :=
      isClosed_eq (ProbabilityMeasure.continuous_map continuous_snd) continuous_const
    have hmem := key _ hC 0 (fun n _ => by
      apply Subtype.ext
      change (Pn n).map Prod.snd = P.map h
      exact hPnsnd n)
    have := congrArg (fun μ : ProbabilityMeasure (Pt 2 → ℝ) => (μ : Measure (Pt 2 → ℝ))) hmem
    simpa [hμh] using this


/-! ### The maximal ergodic theorem

Garsia's proof of the maximal ergodic lemma, and the weak `(1,1)` and strong `(2,2)` maximal
inequalities for a measure-preserving map. These replace the pointwise ergodic theorem (not in
Mathlib) in the proof of the sublinearity of the corrector. -/

namespace Correctors

section Ergodic

variable {α : Type*} [MeasurableSpace α] {ν : Measure α} {T : α → α}

/-- `max_{0 ≤ k ≤ n} S_k f(x)`, where `S_k f = Σ_{t < k} f ∘ T^t` and `S_0 f = 0`. -/
def maxSum (T : α → α) (f : α → ℝ) (n : ℕ) (x : α) : ℝ :=
  (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fun k => birkhoffSum T f k x

omit [MeasurableSpace α] in
theorem birkhoffSum_le_maxSum (f : α → ℝ) {n k : ℕ} (hk : k ≤ n) (x : α) :
    birkhoffSum T f k x ≤ maxSum T f n x :=
  Finset.le_sup' (fun k => birkhoffSum T f k x) (Finset.mem_range.2 (Nat.lt_succ_of_le hk))

omit [MeasurableSpace α] in
theorem maxSum_nonneg (f : α → ℝ) (n : ℕ) (x : α) : 0 ≤ maxSum T f n x := by
  have := birkhoffSum_le_maxSum (T := T) f (Nat.zero_le n) x
  rwa [birkhoffSum_zero] at this

omit [MeasurableSpace α] in
theorem maxSum_le_of_pos {f : α → ℝ} {n : ℕ} {x : α} (hpos : 0 < maxSum T f n x) :
    maxSum T f n x ≤ f x + maxSum T f n (T x) := by
  obtain ⟨k, hk, hkeq⟩ := Finset.exists_mem_eq_sup' Finset.nonempty_range_add_one
    (fun k => birkhoffSum T f k x)
  have hkeq' : maxSum T f n x = birkhoffSum T f k x := hkeq
  rcases k with _ | j
  · rw [hkeq', birkhoffSum_zero] at hpos; exact absurd hpos (lt_irrefl 0)
  · rw [hkeq', birkhoffSum_succ']
    have hj : j ≤ n := by have := Finset.mem_range.1 hk; omega
    have := birkhoffSum_le_maxSum (T := T) f hj (T x)
    linarith

theorem integrable_comp_mp (hT : MeasurePreserving T ν ν) {f : α → ℝ} (hf : Integrable f ν) :
    Integrable (fun x => f (T x)) ν := by
  have : Integrable f (ν.map T) := by rw [hT.map_eq]; exact hf
  exact this.comp_measurable hT.measurable

theorem measurable_birkhoffSum (hT : Measurable T) {f : α → ℝ} (hf : Measurable f) (k : ℕ) :
    Measurable (birkhoffSum T f k) := by
  unfold birkhoffSum
  exact Finset.measurable_sum _ fun t _ => hf.comp (hT.iterate t)

theorem measurable_maxSum (hT : Measurable T) {f : α → ℝ} (hf : Measurable f) (n : ℕ) :
    Measurable (maxSum T f n) := by
  have := Finset.measurable_sup' (s := Finset.range (n + 1)) Finset.nonempty_range_add_one
    (f := fun k => birkhoffSum T f k) fun k _ => measurable_birkhoffSum hT hf k
  convert this using 1
  ext x
  simp [maxSum, Finset.sup'_apply]

theorem integrable_birkhoffSum (hT : MeasurePreserving T ν ν) {f : α → ℝ} (hf : Integrable f ν)
    (k : ℕ) : Integrable (birkhoffSum T f k) ν := by
  unfold birkhoffSum
  exact integrable_finsetSum _ fun t _ => integrable_comp_mp (hT.iterate t) hf

omit [MeasurableSpace α] in
theorem abs_maxSum_le (f : α → ℝ) (n : ℕ) (x : α) :
    |maxSum T f n x| ≤ ∑ k ∈ Finset.range (n + 1), |birkhoffSum T f k x| := by
  rw [abs_of_nonneg (maxSum_nonneg f n x)]
  obtain ⟨k, hk, hkeq⟩ := Finset.exists_mem_eq_sup' Finset.nonempty_range_add_one
    (fun k => birkhoffSum T f k x)
  have hkeq' : maxSum T f n x = birkhoffSum T f k x := hkeq
  rw [hkeq']
  exact (le_abs_self _).trans (Finset.single_le_sum (f := fun k => |birkhoffSum T f k x|)
    (fun _ _ => abs_nonneg _) hk)

theorem integrable_maxSum (hT : MeasurePreserving T ν ν) {f : α → ℝ} (hfm : Measurable f)
    (hf : Integrable f ν) (n : ℕ) : Integrable (maxSum T f n) ν := by
  refine Integrable.mono' (integrable_finsetSum (Finset.range (n + 1))
    fun k _ => (integrable_birkhoffSum hT hf k).abs)
    (measurable_maxSum hT.measurable hfm n).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  exact abs_maxSum_le f n x

/-- **Garsia's maximal ergodic lemma**: `∫_{max_{k ≤ n} S_k f > 0} f ≥ 0`. -/
theorem garsia [IsFiniteMeasure ν] (hT : MeasurePreserving T ν ν) {f : α → ℝ} (hfm : Measurable f)
    (hf : Integrable f ν) (n : ℕ) : 0 ≤ ∫ x in {x | 0 < maxSum T f n x}, f x ∂ν := by
  set M := maxSum T f n with hM
  have hMm : Measurable M := measurable_maxSum hT.measurable hfm n
  have hMi : Integrable M ν := integrable_maxSum hT hfm hf n
  have hMTi : Integrable (fun x => M (T x)) ν := integrable_comp_mp hT hMi
  set E := {x | 0 < M x} with hE
  have hEm : MeasurableSet E := measurableSet_lt measurable_const hMm
  have h1 : ∫ x in E, (M x - M (T x)) ∂ν ≤ ∫ x in E, f x ∂ν :=
    setIntegral_mono_on (hMi.sub hMTi).integrableOn hf.integrableOn hEm fun x hx => by
      have := maxSum_le_of_pos (T := T) (f := f) (n := n) (x := x) hx
      simp only [hM] at this ⊢
      linarith
  have h3 : ∫ x in E, M x ∂ν = ∫ x, M x ∂ν :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      have := maxSum_nonneg (T := T) f n x
      simp only [hE, Set.mem_setOf_eq, not_lt] at hx
      simp only [hM]; linarith
  have h4 : ∫ x in E, M (T x) ∂ν ≤ ∫ x, M (T x) ∂ν :=
    setIntegral_le_integral hMTi (Eventually.of_forall fun x => maxSum_nonneg f n (T x))
  have h5 : ∫ x, M (T x) ∂ν = ∫ x, M x ∂ν := by
    rw [← integral_map hT.measurable.aemeasurable hMm.aestronglyMeasurable, hT.map_eq]
  rw [integral_sub hMi.integrableOn hMTi.integrableOn, h3] at h1
  linarith

omit [MeasurableSpace α] in
theorem birkhoffSum_sub_const (f : α → ℝ) (t : ℝ) (k : ℕ) (x : α) :
    birkhoffSum T (fun y => f y - t) k x = birkhoffSum T f k x - k * t := by
  simp [birkhoffSum, Finset.sum_sub_distrib]

/-- **The maximal ergodic inequality** (real form, from Garsia's lemma):
`t ν(E) ≤ ∫_E f` for `E = {x : (k + 1) t < S_{k+1} f(x) for some k < n}`. -/
theorem maximal_weak_real [IsFiniteMeasure ν] (hT : MeasurePreserving T ν ν) {f : α → ℝ}
    (hfm : Measurable f) (hf : Integrable f ν) (t : ℝ) (n : ℕ) :
    t * ν.real {x | ∃ k ∈ Finset.range n, ((k : ℝ) + 1) * t < birkhoffSum T f (k + 1) x} ≤
      ∫ x in {x | ∃ k ∈ Finset.range n, ((k : ℝ) + 1) * t < birkhoffSum T f (k + 1) x},
        f x ∂ν := by
  set E := {x | ∃ k ∈ Finset.range n, ((k : ℝ) + 1) * t < birkhoffSum T f (k + 1) x} with hE
  have hset : {x | 0 < maxSum T (fun y => f y - t) n x} = E := by
    ext x
    simp only [maxSum, Set.mem_setOf_eq, Finset.lt_sup'_iff, birkhoffSum_sub_const, hE]
    constructor
    · rintro ⟨k, hk, hlt⟩
      rcases k with _ | j
      · simp at hlt
      · refine ⟨j, Finset.mem_range.2 (by have := Finset.mem_range.1 hk; omega), ?_⟩
        push_cast at hlt; linarith
    · rintro ⟨j, hj, hlt⟩
      refine ⟨j + 1, Finset.mem_range.2 (by have := Finset.mem_range.1 hj; omega), ?_⟩
      push_cast; linarith
  have hg := garsia (f := fun y => f y - t) hT (hfm.sub measurable_const)
    (hf.sub (integrable_const t)) n
  rw [hset, integral_sub hf.integrableOn (integrable_const t).integrableOn, setIntegral_const,
    smul_eq_mul] at hg
  linarith

theorem iSup_min_natCast (a : ENNReal) : ⨆ N : ℕ, min a (N : ENNReal) = a := by
  rw [← inf_iSup_eq, ENNReal.iSup_natCast]
  exact inf_top_eq a

/-- The truncation `min (f y) N`, as a real function. -/
def trunc (f : α → ENNReal) (N : ℕ) (y : α) : ℝ := (min (f y) N).toReal

omit [MeasurableSpace α] in
theorem trunc_nonneg (f : α → ENNReal) (N : ℕ) (y : α) : 0 ≤ trunc f N y := ENNReal.toReal_nonneg

omit [MeasurableSpace α] in
theorem trunc_le (f : α → ENNReal) (N : ℕ) (y : α) : trunc f N y ≤ N := by
  unfold trunc
  have : min (f y) N ≤ (N : ENNReal) := min_le_right _ _
  have h := ENNReal.toReal_mono (ENNReal.natCast_ne_top N) this
  simpa using h

omit [MeasurableSpace α] in
theorem ofReal_trunc (f : α → ENNReal) (N : ℕ) (y : α) :
    ENNReal.ofReal (trunc f N y) = min (f y) N :=
  ENNReal.ofReal_toReal (ne_top_of_le_ne_top (ENNReal.natCast_ne_top N) (min_le_right _ _))

omit [MeasurableSpace α] in
theorem trunc_mono (f : α → ENNReal) {N N' : ℕ} (h : N ≤ N') (y : α) :
    trunc f N y ≤ trunc f N' y := by
  unfold trunc
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top (ENNReal.natCast_ne_top N') (min_le_right _ _)) ?_
  exact min_le_min_left _ (by exact_mod_cast h)

theorem measurable_trunc {f : α → ENNReal} (hf : Measurable f) (N : ℕ) :
    Measurable (trunc f N) := (hf.min measurable_const).ennreal_toReal

theorem integrable_trunc [IsFiniteMeasure ν] {f : α → ENNReal} (hf : Measurable f) (N : ℕ) :
    Integrable (trunc f N) ν :=
  Integrable.of_bound (measurable_trunc hf N).aestronglyMeasurable N
    (Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (trunc_nonneg f N y)]; exact trunc_le f N y)

omit [MeasurableSpace α] in
/-- The truncated sums increase to the sums. -/
theorem iSup_sum_trunc (f : α → ENNReal) (k : ℕ) (x : α) :
    ⨆ N : ℕ, ∑ s ∈ Finset.range k, ENNReal.ofReal (trunc f N (T^[s] x)) =
      ∑ s ∈ Finset.range k, f (T^[s] x) := by
  simp only [ofReal_trunc]
  rw [← ENNReal.finsetSum_iSup_of_monotone]
  · exact Finset.sum_congr rfl fun s _ => iSup_min_natCast _
  · intro s N N' h
    exact min_le_min_left _ (by exact_mod_cast h)

omit [MeasurableSpace α] in
theorem ofReal_birkhoffSum_trunc (f : α → ENNReal) (N k : ℕ) (x : α) :
    ENNReal.ofReal (birkhoffSum T (trunc f N) k x) =
      ∑ s ∈ Finset.range k, ENNReal.ofReal (trunc f N (T^[s] x)) := by
  unfold birkhoffSum
  exact ENNReal.ofReal_sum_of_nonneg fun s _ => trunc_nonneg f N _

/-- **The maximal ergodic inequality** (weak type `(1,1)`), for `[0, ∞]`-valued functions. -/
theorem maximal_weak [IsFiniteMeasure ν] (hT : MeasurePreserving T ν ν) {f : α → ENNReal}
    (hf : Measurable f) (μ : ENNReal) :
    μ * ν {x | ∃ k : ℕ, ((k : ENNReal) + 1) * μ < ∑ s ∈ Finset.range (k + 1), f (T^[s] x)} ≤
      ∫⁻ x, f x ∂ν := by
  rcases eq_or_ne μ ⊤ with rfl | hμtop
  · have : {x | ∃ k : ℕ, ((k : ENNReal) + 1) * ⊤ < ∑ s ∈ Finset.range (k + 1), f (T^[s] x)} = ∅ := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_lt]
      intro k
      rw [ENNReal.mul_top (by positivity)]
      exact le_top
    rw [this]; simp
  rcases eq_or_ne μ 0 with rfl | hμ0
  · simp
  set t := μ.toReal with ht
  have ht0 : 0 < t := ENNReal.toReal_pos hμ0 hμtop
  set E : ℕ → Set α := fun N =>
    {x | ∃ k ∈ Finset.range N, ((k : ℝ) + 1) * t < birkhoffSum T (trunc f N) (k + 1) x} with hE
  have hEb : ∀ N, μ * ν (E N) ≤ ∫⁻ x, f x ∂ν := by
    intro N
    have h1 := maximal_weak_real hT (measurable_trunc hf N) (integrable_trunc hf N) t N
    have h2 : ∫ x in E N, trunc f N x ∂ν ≤ ∫ x, trunc f N x ∂ν :=
      setIntegral_le_integral (integrable_trunc hf N)
        (Eventually.of_forall fun y => trunc_nonneg f N y)
    have h3 : ENNReal.ofReal (∫ x, trunc f N x ∂ν) ≤ ∫⁻ x, f x ∂ν := by
      rw [ofReal_integral_eq_lintegral_ofReal (integrable_trunc hf N)
        (Eventually.of_forall fun y => trunc_nonneg f N y)]
      exact lintegral_mono fun y => by rw [ofReal_trunc]; exact min_le_left _ _
    calc μ * ν (E N) = ENNReal.ofReal (t * ν.real (E N)) := by
          rw [ENNReal.ofReal_mul ht0.le, ht, ENNReal.ofReal_toReal hμtop, measureReal_def,
            ENNReal.ofReal_toReal (measure_ne_top _ _)]
      _ ≤ ENNReal.ofReal (∫ x, trunc f N x ∂ν) := ENNReal.ofReal_le_ofReal (h1.trans h2)
      _ ≤ _ := h3
  have hmono : Monotone E := by
    intro N N' hNN' x hx
    obtain ⟨k, hk, hlt⟩ := hx
    refine ⟨k, Finset.mem_range.2 ((Finset.mem_range.1 hk).trans_le hNN'), hlt.trans_le ?_⟩
    unfold birkhoffSum
    exact Finset.sum_le_sum fun s _ => trunc_mono f hNN' _
  have hsub : {x | ∃ k : ℕ, ((k : ENNReal) + 1) * μ < ∑ s ∈ Finset.range (k + 1), f (T^[s] x)} ⊆
      ⋃ N, E N := by
    rintro x ⟨k, hk⟩
    rw [← iSup_sum_trunc (T := T) f (k + 1) x, lt_iSup_iff] at hk
    obtain ⟨N₀, hN₀⟩ := hk
    set N := max N₀ (k + 1)
    have hmono' : ∑ s ∈ Finset.range (k + 1), ENNReal.ofReal (trunc f N₀ (T^[s] x)) ≤
        ∑ s ∈ Finset.range (k + 1), ENNReal.ofReal (trunc f N (T^[s] x)) :=
      Finset.sum_le_sum fun s _ => ENNReal.ofReal_le_ofReal (trunc_mono f (le_max_left _ _) _)
    have hlt := hN₀.trans_le hmono'
    rw [← ofReal_birkhoffSum_trunc] at hlt
    refine Set.mem_iUnion.2 ⟨N, k, Finset.mem_range.2 (by omega), ?_⟩
    have hfin : ((k : ENNReal) + 1) * μ ≠ ⊤ := ENNReal.mul_ne_top (by simp) hμtop
    have := (ENNReal.lt_ofReal_iff_toReal_lt hfin).1 hlt
    have e : ((k : ENNReal) + 1).toReal = (k : ℝ) + 1 := by
      rw [ENNReal.toReal_add (by simp) (by simp)]; simp
    rw [ENNReal.toReal_mul, e, ← ht] at this
    exact this
  calc μ * ν {x | ∃ k : ℕ, ((k : ENNReal) + 1) * μ < ∑ s ∈ Finset.range (k + 1), f (T^[s] x)}
      ≤ μ * ν (⋃ N, E N) := mul_le_mul_right (measure_mono hsub) _
    _ = μ * ⨆ N, ν (E N) := by rw [hmono.measure_iUnion]
    _ = ⨆ N, μ * ν (E N) := ENNReal.mul_iSup _ _
    _ ≤ _ := iSup_le hEb

/-- `max_{k ≤ n} S_{k+1} g(x) / (k + 1)`. -/
def maxAvg (T : α → α) (g : α → ℝ) (n : ℕ) (x : α) : ℝ :=
  (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
    fun k => birkhoffSum T g (k + 1) x / ((k : ℝ) + 1)

theorem measurable_maxAvg (hT : Measurable T) {g : α → ℝ} (hg : Measurable g) (n : ℕ) :
    Measurable (maxAvg T g n) := by
  have := Finset.measurable_sup' (s := Finset.range (n + 1)) Finset.nonempty_range_add_one
    (f := fun k x => birkhoffSum T g (k + 1) x / ((k : ℝ) + 1))
    fun k _ => (measurable_birkhoffSum hT hg (k + 1)).div_const _
  convert this using 1
  ext x
  simp [maxAvg, Finset.sup'_apply]

omit [MeasurableSpace α] in
theorem avg_le_maxAvg (g : α → ℝ) {n k : ℕ} (hk : k ≤ n) (x : α) :
    birkhoffSum T g (k + 1) x / ((k : ℝ) + 1) ≤ maxAvg T g n x :=
  Finset.le_sup' (fun k => birkhoffSum T g (k + 1) x / ((k : ℝ) + 1))
    (Finset.mem_range.2 (Nat.lt_succ_of_le hk))

omit [MeasurableSpace α] in
theorem maxAvg_nonneg {g : α → ℝ} (hg : ∀ x, 0 ≤ g x) (n : ℕ) (x : α) : 0 ≤ maxAvg T g n x := by
  refine le_trans ?_ (avg_le_maxAvg (T := T) g (Nat.zero_le n) x)
  refine div_nonneg ?_ (by positivity)
  unfold birkhoffSum
  exact Finset.sum_nonneg fun _ _ => hg _

omit [MeasurableSpace α] in
theorem maxAvg_le {g : α → ℝ} {B : ℝ} (hg : ∀ x, g x ≤ B) (n : ℕ) (x : α) :
    maxAvg T g n x ≤ B := by
  unfold maxAvg
  refine Finset.sup'_le _ _ fun k _ => ?_
  rw [div_le_iff₀ (by positivity)]
  unfold birkhoffSum
  calc ∑ s ∈ Finset.range (k + 1), g (T^[s] x) ≤ ∑ s ∈ Finset.range (k + 1), B :=
        Finset.sum_le_sum fun _ _ => hg _
    _ = B * ((k : ℝ) + 1) := by simp; ring

theorem two_mul_le_amgm {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    2 * (ENNReal.ofReal u * ENNReal.ofReal v) ≤
      2 * ENNReal.ofReal u ^ 2 + ENNReal.ofReal v ^ 2 / 2 := by
  have h1 : 2 * (ENNReal.ofReal u * ENNReal.ofReal v) = ENNReal.ofReal (2 * (u * v)) := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul hu]; simp
  have h2 : 2 * ENNReal.ofReal u ^ 2 + ENNReal.ofReal v ^ 2 / 2 =
      ENNReal.ofReal (2 * u ^ 2 + v ^ 2 / 2) := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_pow hu, ENNReal.ofReal_pow hv]
    simp
  rw [h1, h2]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (2 * u - v)])

/-- **The maximal ergodic inequality** (strong type `(2,2)`), for bounded nonnegative functions:
`∫ (max_{k ≤ n} S_{k+1} g / (k+1))² ≤ 4 ∫ g²`, by the layer-cake formula. -/
theorem maximal_strong_real [IsFiniteMeasure ν] (hT : MeasurePreserving T ν ν) {g : α → ℝ}
    (hgm : Measurable g) (hg0 : ∀ x, 0 ≤ g x) {B : ℝ} (hgB : ∀ x, g x ≤ B) (n : ℕ) :
    ∫⁻ x, ENNReal.ofReal (maxAvg T g n x) ^ 2 ∂ν ≤ 4 * ∫⁻ x, ENNReal.ofReal (g x) ^ 2 ∂ν := by
  set M := maxAvg T g n with hM
  have hMm : Measurable M := measurable_maxAvg hT.measurable hgm n
  have hM0 : ∀ x, 0 ≤ M x := maxAvg_nonneg hg0 n
  have hMB : ∀ x, M x ≤ B := maxAvg_le hgB n
  have hgi : Integrable g ν := Integrable.of_bound hgm.aestronglyMeasurable B
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hg0 x)]; exact hgB x)
  -- the weak-type inequality for `M`
  have hweak : ∀ t : ℝ, 0 < t → ENNReal.ofReal t * ν {x | t < M x} ≤
      ∫⁻ x in {x | t < M x}, ENNReal.ofReal (g x) ∂ν := by
    intro t ht
    have hset : {x | t < M x} =
        {x | ∃ k ∈ Finset.range (n + 1), ((k : ℝ) + 1) * t < birkhoffSum T g (k + 1) x} := by
      ext x
      simp only [hM, maxAvg, Set.mem_setOf_eq, Finset.lt_sup'_iff]
      refine exists_congr fun k => and_congr_right fun _ => ?_
      rw [lt_div_iff₀ (by positivity), mul_comm]
    have h1 := maximal_weak_real hT hgm hgi t (n + 1)
    rw [← hset] at h1
    have hSm : MeasurableSet {x | t < M x} := measurableSet_lt measurable_const hMm
    calc ENNReal.ofReal t * ν {x | t < M x} = ENNReal.ofReal (t * ν.real {x | t < M x}) := by
          rw [ENNReal.ofReal_mul ht.le, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      _ ≤ ENNReal.ofReal (∫ x in {x | t < M x}, g x ∂ν) := ENNReal.ofReal_le_ofReal h1
      _ = _ := ofReal_integral_eq_lintegral_ofReal hgi.integrableOn
          (Eventually.of_forall fun x => hg0 x)
  -- the layer-cake formula, twice
  set νg := ν.withDensity fun x => ENNReal.ofReal (g x) with hνg
  have hlc1 : ∫⁻ x, ENNReal.ofReal (M x) ^ 2 ∂ν =
      ∫⁻ t in Set.Ioi 0, ν {x | t < M x} * ENNReal.ofReal (2 * t) := by
    have := lintegral_comp_eq_lintegral_meas_lt_mul ν (f := M) (g := fun t => 2 * t)
      (Eventually.of_forall hM0) hMm.aemeasurable
      (fun t _ => (continuous_const.mul continuous_id).intervalIntegrable _ _)
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => by
        simp only [Set.mem_Ioi] at ht; positivity))
    rw [← this]
    refine lintegral_congr fun x => ?_
    rw [intervalIntegral.integral_const_mul, integral_id, ← ENNReal.ofReal_pow (hM0 x)]
    congr 1; ring
  have hlc2 : ∫⁻ x, ENNReal.ofReal (M x) ∂νg = ∫⁻ t in Set.Ioi 0, νg {x | t < M x} :=
    lintegral_eq_lintegral_meas_lt _ (Eventually.of_forall hM0) hMm.aemeasurable
  have hstep : ∫⁻ t in Set.Ioi 0, ν {x | t < M x} * ENNReal.ofReal (2 * t) ≤
      2 * ∫⁻ t in Set.Ioi 0, νg {x | t < M x} := by
    rw [← lintegral_const_mul' _ _ (by norm_num)]
    refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
    calc ν {x | t < M x} * ENNReal.ofReal (2 * t)
        = 2 * (ENNReal.ofReal t * ν {x | t < M x}) := by
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]; ring
      _ ≤ 2 * ∫⁻ x in {x | t < M x}, ENNReal.ofReal (g x) ∂ν := by gcongr; exact hweak t ht
      _ = 2 * νg {x | t < M x} := by
          rw [hνg, withDensity_apply _ (measurableSet_lt measurable_const hMm)]
  have hprod : ∫⁻ x, ENNReal.ofReal (M x) ∂νg =
      ∫⁻ x, ENNReal.ofReal (g x) * ENNReal.ofReal (M x) ∂ν :=
    lintegral_withDensity_eq_lintegral_mul _ hgm.ennreal_ofReal hMm.ennreal_ofReal
  set X := ∫⁻ x, ENNReal.ofReal (M x) ^ 2 ∂ν with hX
  set Y := ∫⁻ x, ENNReal.ofReal (g x) ^ 2 ∂ν with hY
  have hXfin : X ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal B ^ 2 * ν Set.univ) ?_ ?_
    · exact ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)
    · rw [← lintegral_const]
      exact lintegral_mono fun x => pow_le_pow_left₀ (zero_le)
        (ENNReal.ofReal_le_ofReal (hMB x)) 2
  have hkey : X ≤ 2 * Y + X / 2 := by
    calc X ≤ 2 * ∫⁻ x, ENNReal.ofReal (g x) * ENNReal.ofReal (M x) ∂ν := by
          rw [hlc1, ← hprod, hlc2]; exact hstep
      _ = ∫⁻ x, 2 * (ENNReal.ofReal (g x) * ENNReal.ofReal (M x)) ∂ν :=
          (lintegral_const_mul' _ _ (by norm_num)).symm
      _ ≤ ∫⁻ x, (2 * ENNReal.ofReal (g x) ^ 2 + ENNReal.ofReal (M x) ^ 2 / 2) ∂ν :=
          lintegral_mono fun x => two_mul_le_amgm (hg0 x) (hM0 x)
      _ = 2 * Y + X / 2 := by
          rw [lintegral_add_left ((hgm.ennreal_ofReal.pow_const 2).const_mul 2),
            lintegral_const_mul' _ _ (by norm_num)]
          congr 1
          simp only [div_eq_mul_inv]
          rw [lintegral_mul_const' _ _ (by simp)]
  have h1 : X - X / 2 ≤ 2 * Y := tsub_le_iff_right.2 hkey
  rw [ENNReal.sub_half hXfin, ENNReal.div_le_iff (by norm_num) (by norm_num)] at h1
  calc X ≤ 2 * Y * 2 := h1
    _ = 4 * Y := by ring

/-- The maximal function `sup_k S_{k+1} f / (k + 1)` of a `[0, ∞]`-valued function. -/
def maxAvgE (T : α → α) (f : α → ENNReal) (x : α) : ENNReal :=
  ⨆ k : ℕ, (∑ s ∈ Finset.range (k + 1), f (T^[s] x)) / ((k : ENNReal) + 1)

omit [MeasurableSpace α] in
theorem avg_le_maxAvgE (f : α → ENNReal) (k : ℕ) (x : α) :
    (∑ s ∈ Finset.range (k + 1), f (T^[s] x)) / ((k : ENNReal) + 1) ≤ maxAvgE T f x :=
  le_iSup (fun k : ℕ => (∑ s ∈ Finset.range (k + 1), f (T^[s] x)) / ((k : ENNReal) + 1)) k

omit [MeasurableSpace α] in
theorem maxAvg_trunc_mono (f : α → ENNReal) {N N' : ℕ} (h : N ≤ N') (x : α) :
    maxAvg T (trunc f N) N x ≤ maxAvg T (trunc f N') N' x := by
  refine Finset.sup'_le _ _ fun k hk => le_trans ?_ (avg_le_maxAvg (T := T) (trunc f N')
    ((Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)).trans h) x)
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  unfold birkhoffSum
  exact Finset.sum_le_sum fun s _ => trunc_mono f h _

/-- **The maximal ergodic inequality** (strong type `(2,2)`), for `[0, ∞]`-valued functions. -/
theorem maximal_strong [IsFiniteMeasure ν] (hT : MeasurePreserving T ν ν) {f : α → ENNReal}
    (hf : Measurable f) : ∫⁻ x, maxAvgE T f x ^ 2 ∂ν ≤ 4 * ∫⁻ x, f x ^ 2 ∂ν := by
  set F : ℕ → α → ENNReal := fun N x => ENNReal.ofReal (maxAvg T (trunc f N) N x) ^ 2 with hFdef
  have hFm : ∀ N, Measurable (F N) := fun N =>
    ((measurable_maxAvg hT.measurable (measurable_trunc hf N) N).ennreal_ofReal).pow_const 2
  have hF : ∀ N, ∫⁻ x, F N x ∂ν ≤ 4 * ∫⁻ x, f x ^ 2 ∂ν := fun N =>
    (maximal_strong_real hT (measurable_trunc hf N) (trunc_nonneg f N) (trunc_le f N) N).trans
      (by
        gcongr with y
        rw [ofReal_trunc]
        exact min_le_left _ _)
  have hmono : Monotone F := fun N N' h x =>
    pow_le_pow_left₀ (zero_le) (ENNReal.ofReal_le_ofReal (maxAvg_trunc_mono f h x)) 2
  have hpt : ∀ x, maxAvgE T f x ^ 2 ≤ ⨆ N, F N x := by
    intro x
    have hW : maxAvgE T f x ≤ ⨆ N : ℕ, ENNReal.ofReal (maxAvg T (trunc f N) N x) := by
      refine iSup_le fun k => ?_
      rw [← iSup_sum_trunc (T := T) f (k + 1) x, ENNReal.iSup_div]
      refine iSup_le fun N => le_iSup_of_le (max N k) ?_
      rw [← ofReal_birkhoffSum_trunc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_add (by positivity) (by norm_num),
        ← ENNReal.ofReal_div_of_pos (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      refine le_trans ?_ (avg_le_maxAvg (T := T) (trunc f (max N k)) (le_max_right N k) x)
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      unfold birkhoffSum
      exact Finset.sum_le_sum fun s _ => trunc_mono f (le_max_left N k) _
    calc maxAvgE T f x ^ 2 ≤ (⨆ N : ℕ, ENNReal.ofReal (maxAvg T (trunc f N) N x)) ^ 2 :=
          pow_le_pow_left₀ (zero_le) hW 2
      _ = ⨆ N, F N x := ENNReal.iSup_pow _ _
  calc ∫⁻ x, maxAvgE T f x ^ 2 ∂ν ≤ ∫⁻ x, ⨆ N, F N x ∂ν := lintegral_mono hpt
    _ = ⨆ N, ∫⁻ x, F N x ∂ν := lintegral_iSup hFm hmono
    _ ≤ _ := iSup_le hF

end Ergodic

end Correctors

namespace Correctors

/-! ### Path sums on `ℤ` and `ℤ²` -/

/-- The signed sum `Σ_{t=0}^{m-1} F t` (for `m ≥ 0`), `-Σ_{t=m}^{-1} F t` (for `m < 0`). -/
def psum (F : ℤ → ℝ) (m : ℤ) : ℝ := ∑ t ∈ Finset.Ico 0 m, F t - ∑ t ∈ Finset.Ico m 0, F t

@[simp] theorem psum_zero (F : ℤ → ℝ) : psum F 0 = 0 := by simp [psum]

theorem psum_succ (F : ℤ → ℝ) (m : ℤ) : psum F (m + 1) = psum F m + F m := by
  unfold psum
  rcases le_or_gt 0 m with h | h
  · have h1 : Finset.Ico (0 : ℤ) (m + 1) = insert m (Finset.Ico 0 m) := by
      ext t; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have h2 : Finset.Ico (m + 1) (0 : ℤ) = ∅ := Finset.Ico_eq_empty_of_le (by omega)
    have h3 : Finset.Ico m (0 : ℤ) = ∅ := Finset.Ico_eq_empty_of_le h
    rw [h1, h2, h3, Finset.sum_insert (by simp)]
    simp; ring
  · have h1 : Finset.Ico (0 : ℤ) (m + 1) = ∅ := Finset.Ico_eq_empty_of_le (by omega)
    have h2 : Finset.Ico (0 : ℤ) m = ∅ := Finset.Ico_eq_empty_of_le (by omega)
    have h3 : Finset.Ico m 0 = insert m (Finset.Ico (m + 1) 0) := by
      ext t; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [h1, h2, h3, Finset.sum_insert (by simp)]
    ring

theorem psum_telescope (H : ℤ → ℝ) (m : ℤ) : psum (fun t => H (t + 1) - H t) m = H m - H 0 := by
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih => rw [psum_succ, ih]; ring
  | pred k ih =>
    have := psum_succ (fun t => H (t + 1) - H t) (-(k : ℤ) - 1)
    simp only [sub_add_cancel] at this
    linarith

theorem psum_congr {F G : ℤ → ℝ} (h : ∀ t, F t = G t) (m : ℤ) : psum F m = psum G m := by
  have : F = G := funext h
  rw [this]

theorem psum_telescope' (F H : ℤ → ℝ) (hF : ∀ t, F t = H (t + 1) - H t) (m : ℤ) :
    psum F m = H m - H 0 := by
  rw [psum_congr hF]; exact psum_telescope H m

theorem psum_add (F G : ℤ → ℝ) (m : ℤ) : psum (fun t => F t + G t) m = psum F m + psum G m := by
  unfold psum; rw [Finset.sum_add_distrib, Finset.sum_add_distrib]; ring

theorem psum_sub (F G : ℤ → ℝ) (m : ℤ) : psum (fun t => F t - G t) m = psum F m - psum G m := by
  unfold psum; rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]; ring

theorem psum_const (c : ℝ) (m : ℤ) : psum (fun _ => c) m = m * c := by
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih => rw [psum_succ, ih]; push_cast; ring
  | pred k ih =>
    have := psum_succ (fun _ => c) (-(k : ℤ) - 1)
    simp only [sub_add_cancel] at this
    push_cast at this ih ⊢
    linarith

theorem abs_psum_le (F : ℤ → ℝ) {m : ℤ} {N : ℕ} (hm : |m| ≤ N) :
    |psum F m| ≤ ∑ t ∈ Finset.Icc (-(N : ℤ)) N, |F t| := by
  unfold psum
  have hd : Disjoint (Finset.Ico 0 m) (Finset.Ico m 0) := by
    rw [Finset.disjoint_left]; intro t h1 h2; simp only [Finset.mem_Ico] at h1 h2; omega
  have hsub : Finset.Ico 0 m ∪ Finset.Ico m 0 ⊆ Finset.Icc (-(N : ℤ)) N := by
    intro t ht
    simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_Icc] at ht ⊢
    rw [abs_le] at hm
    omega
  calc |∑ t ∈ Finset.Ico 0 m, F t - ∑ t ∈ Finset.Ico m 0, F t|
      ≤ |∑ t ∈ Finset.Ico 0 m, F t| + |∑ t ∈ Finset.Ico m 0, F t| := abs_sub _ _
    _ ≤ ∑ t ∈ Finset.Ico 0 m, |F t| + ∑ t ∈ Finset.Ico m 0, |F t| :=
        add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)
    _ = ∑ t ∈ Finset.Ico 0 m ∪ Finset.Ico m 0, |F t| := (Finset.sum_union hd).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _

/-- The path sum of a field `F` of increments along `0 → x₀ e₁ → x`. -/
def pathInt (F : Pt 2 → Fin 2 → ℝ) (x : Pt 2) : ℝ :=
  psum (fun t => F (t • e₁) 0) (x 0) + psum (fun s => F (x 0 • e₁ + s • e₂) 1) (x 1)

theorem pt_decomp (x : Pt 2) : x = x 0 • e₁ + x 1 • e₂ := by
  ext i; fin_cases i <;> simp [unitVec]

@[simp] theorem add_e₁_zero (x : Pt 2) : (x + e₁) 0 = x 0 + 1 := by simp [unitVec]
@[simp] theorem add_e₁_one (x : Pt 2) : (x + e₁) 1 = x 1 := by simp [unitVec]
@[simp] theorem add_e₂_zero (x : Pt 2) : (x + e₂) 0 = x 0 := by simp [unitVec]
@[simp] theorem add_e₂_one (x : Pt 2) : (x + e₂) 1 = x 1 + 1 := by simp [unitVec]

@[simp] theorem pathInt_zero (F : Pt 2 → Fin 2 → ℝ) : pathInt F 0 = 0 := by simp [pathInt]

/-- A curl-free field is the gradient of its path sum. -/
theorem pathInt_incr (F : Pt 2 → Fin 2 → ℝ)
    (hcurl : ∀ x, F x 0 + F (x + e₁) 1 = F x 1 + F (x + e₂) 0) (x : Pt 2) (i : Fin 2) :
    pathInt F (x + unitVec i) - pathInt F x = F x i := by
  fin_cases i
  · change pathInt F (x + e₁) - pathInt F x = F x 0
    unfold pathInt
    rw [add_e₁_zero, add_e₁_one, psum_succ]
    have h : ∀ s : ℤ, F ((x 0 + 1) • e₁ + s • e₂) 1 = F (x 0 • e₁ + s • e₂) 1 +
        (F (x 0 • e₁ + (s + 1) • e₂) 0 - F (x 0 • e₁ + s • e₂) 0) := by
      intro s
      have := hcurl (x 0 • e₁ + s • e₂)
      have e1 : x 0 • e₁ + s • e₂ + e₁ = (x 0 + 1) • e₁ + s • e₂ := by rw [add_smul, one_smul]; abel
      have e2 : x 0 • e₁ + s • e₂ + e₂ = x 0 • e₁ + (s + 1) • e₂ := by rw [add_smul, one_smul]; abel
      rw [e1, e2] at this
      linarith
    rw [psum_congr h, psum_add,
      psum_telescope (fun s => F (x 0 • e₁ + s • e₂) 0) (x 1)]
    simp only [zero_smul, add_zero]
    rw [← pt_decomp]
    ring
  · change pathInt F (x + e₂) - pathInt F x = F x 1
    unfold pathInt
    rw [add_e₂_zero, add_e₂_one, psum_succ, ← pt_decomp]
    ring

/-- The path sum of a gradient. -/
theorem pathInt_grad (h : Pt 2 → ℝ) (x : Pt 2) :
    pathInt (fun y i => h (y + unitVec i) - h y) x = h x - h 0 := by
  unfold pathInt
  rw [psum_telescope' _ (fun t => h (t • e₁)) (fun t => by simp [add_smul]),
    psum_telescope' _ (fun s => h (x 0 • e₁ + s • e₂)) (fun s => by simp [add_smul, add_assoc])]
  simp only [zero_smul, add_zero]
  rw [← pt_decomp]
  ring

theorem pathInt_add (F G : Pt 2 → Fin 2 → ℝ) (x : Pt 2) :
    pathInt (fun y i => F y i + G y i) x = pathInt F x + pathInt G x := by
  unfold pathInt; rw [psum_add, psum_add]; ring

theorem pathInt_sub (F G : Pt 2 → Fin 2 → ℝ) (x : Pt 2) :
    pathInt (fun y i => F y i - G y i) x = pathInt F x - pathInt G x := by
  unfold pathInt; rw [psum_sub, psum_sub]; ring

theorem abs_pathInt_le (F : Pt 2 → Fin 2 → ℝ) {x : Pt 2} {N : ℕ} (hx : x ∈ cube 2 N) :
    |pathInt F x| ≤ ∑ t ∈ Finset.Icc (-(N : ℤ)) N, |F (t • e₁) 0| +
      ∑ s ∈ Finset.Icc (-(N : ℤ)) N, |F (x 0 • e₁ + s • e₂) 1| := by
  have hx' : ∀ i, -(N : ℤ) ≤ x i ∧ x i ≤ N := by
    simpa [cube, Fintype.mem_piFinset] using hx
  unfold pathInt
  refine (abs_add_le _ _).trans (add_le_add (abs_psum_le _ ?_) (abs_psum_le _ ?_))
  · rw [abs_le]; exact hx' 0
  · rw [abs_le]; exact hx' 1

end Correctors

namespace Correctors

/-! ### The weighted `L²` space of fields on `X × {0, 1}` -/

/-- The space of conductances. -/
abbrev Cond := Pt 2 → Fin 2 → ℝ

/-- The clamped weight `w_i(a) = max Λ⁻¹ (min (a 0 i) Λ)`, equal to `a 0 i` when
`Λ⁻¹ ≤ a ≤ Λ`. -/
def wt (Λ : ℝ) (i : Fin 2) (a : Cond) : ℝ := max Λ⁻¹ (min (a 0 i) Λ)

theorem wt_ge (Λ : ℝ) (i : Fin 2) (a : Cond) : Λ⁻¹ ≤ wt Λ i a := le_max_left _ _

theorem wt_le {Λ : ℝ} (hΛ : 1 ≤ Λ) (i : Fin 2) (a : Cond) : wt Λ i a ≤ Λ := by
  unfold wt
  refine max_le ?_ (min_le_right _ _)
  rw [inv_le_comm₀ (by linarith) (by linarith)]
  calc Λ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hΛ
    _ ≤ Λ := hΛ

theorem wt_pos {Λ : ℝ} (hΛ : 1 ≤ Λ) (i : Fin 2) (a : Cond) : 0 < wt Λ i a :=
  (inv_pos.2 (by linarith)).trans_le (wt_ge Λ i a)

theorem wt_eq {Λ : ℝ} {a : Cond} (h : CondBounds Λ a) (i : Fin 2) : wt Λ i a = a 0 i := by
  unfold wt
  rw [min_eq_left (h 0 i).2, max_eq_right (h 0 i).1]

theorem measurable_wt (Λ : ℝ) (i : Fin 2) : Measurable (wt Λ i) :=
  measurable_const.max (((measurable_pi_apply i).comp (measurable_pi_apply 0)).min
    measurable_const)

/-- The weight as a nonnegative real. -/
def wtN (Λ : ℝ) (i : Fin 2) (a : Cond) : NNReal := Real.toNNReal (wt Λ i a)

theorem measurable_wtN (Λ : ℝ) (i : Fin 2) : Measurable (wtN Λ i) :=
  (measurable_wt Λ i).real_toNNReal

theorem coe_wtN {Λ : ℝ} (hΛ : 1 ≤ Λ) (i : Fin 2) (a : Cond) : (wtN Λ i a : ℝ) = wt Λ i a :=
  Real.coe_toNNReal _ (wt_pos hΛ i a).le

/-- The weighted measure `Σ_i (w_i ν) ⊗ δ_i` on `X × {0, 1}`. -/
def wmeas (Λ : ℝ) (ν : Measure Cond) : Measure (Cond × Fin 2) :=
  ∑ i : Fin 2, (ν.withDensity fun a => (wtN Λ i a : ENNReal)).map fun a => (a, i)

theorem measurable_pairWith (i : Fin 2) : Measurable fun a : Cond => (a, i) :=
  measurable_id.prodMk measurable_const

instance isFiniteMeasure_wmeas (Λ : ℝ) (ν : Measure Cond) [IsFiniteMeasure ν] :
    IsFiniteMeasure (wmeas Λ ν) := by
  unfold wmeas
  refine ⟨?_⟩
  rw [Measure.coe_finsetSum, Finset.sum_apply]
  refine ENNReal.sum_lt_top.2 fun i _ => ?_
  rw [Measure.map_apply (measurable_pairWith i) MeasurableSet.univ, Set.preimage_univ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  refine lt_of_le_of_lt (lintegral_mono (g := fun _ => ((Real.toNNReal (max Λ⁻¹ Λ)) : ENNReal))
    fun a => ?_) ?_
  · exact ENNReal.coe_le_coe.2 (Real.toNNReal_le_toNNReal
      (max_le_max le_rfl (min_le_right _ _)))
  · rw [lintegral_const]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top _ _)

theorem integrable_wmeas_iff {Λ : ℝ} (hΛ : 1 ≤ Λ) {ν : Measure Cond}
    {F : Cond × Fin 2 → ℝ} (hF : Measurable F) :
    Integrable F (wmeas Λ ν) ↔ ∀ i, Integrable (fun a => wt Λ i a * F (a, i)) ν := by
  unfold wmeas
  rw [integrable_finsetSum_measure]
  simp only [Finset.mem_univ, true_implies]
  refine forall_congr' fun i => ?_
  rw [integrable_map_measure hF.aestronglyMeasurable (measurable_pairWith i).aemeasurable,
    integrable_withDensity_iff_integrable_smul (measurable_wtN Λ i)]
  simp only [Function.comp_def, NNReal.smul_def, coe_wtN hΛ, smul_eq_mul]

theorem integral_wmeas {Λ : ℝ} (hΛ : 1 ≤ Λ) {ν : Measure Cond} {F : Cond × Fin 2 → ℝ}
    (hF : Measurable F) (hi : Integrable F (wmeas Λ ν)) :
    ∫ p, F p ∂(wmeas Λ ν) = ∑ i, ∫ a, wt Λ i a * F (a, i) ∂ν := by
  have hi' := hi
  unfold wmeas at hi' ⊢
  rw [integral_finsetSum_measure fun i _ => (integrable_finsetSum_measure.1 hi') i
    (Finset.mem_univ i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_map (measurable_pairWith i).aemeasurable hF.aestronglyMeasurable,
    integral_withDensity_eq_integral_smul (measurable_wtN Λ i)]
  simp only [NNReal.smul_def, coe_wtN hΛ, smul_eq_mul]

theorem real_inner_L2 {α : Type*} [MeasurableSpace α] {m : Measure α} (u v : Lp ℝ 2 m) :
    inner ℝ u v = ∫ a, u a * v a ∂m := by
  rw [L2.inner_def]; simp [mul_comm]

theorem integrable_mul_L2 {α : Type*} [MeasurableSpace α] {m : Measure α} (u v : Lp ℝ 2 m) :
    Integrable (fun a => u a * v a) m := by
  have := L2.integrable_inner (𝕜 := ℝ) u v
  simpa [mul_comm] using this

/-- The inner product in the weighted space, computed with measurable representatives. -/
theorem inner_wmeas {Λ : ℝ} (hΛ : 1 ≤ Λ) {ν : Measure Cond} (u v : Lp ℝ 2 (wmeas Λ ν))
    {U V : Cond × Fin 2 → ℝ} (hU : Measurable U) (hV : Measurable V)
    (hu : (u : Cond × Fin 2 → ℝ) =ᵐ[wmeas Λ ν] U) (hv : (v : Cond × Fin 2 → ℝ) =ᵐ[wmeas Λ ν] V) :
    inner ℝ u v = ∑ i, ∫ a, wt Λ i a * (U (a, i) * V (a, i)) ∂ν := by
  have hcongr : (fun p => u p * v p) =ᵐ[wmeas Λ ν] fun p => U p * V p := by
    filter_upwards [hu, hv] with p h1 h2; rw [h1, h2]
  rw [real_inner_L2, integral_congr_ae hcongr]
  exact integral_wmeas hΛ (hU.mul hV) ((integrable_mul_L2 u v).congr hcongr)

/-- A measurable representative. -/
def rep {α : Type*} [MeasurableSpace α] {m : Measure α} (u : Lp ℝ 2 m) : α → ℝ :=
  (Lp.aestronglyMeasurable u).mk u

theorem measurable_rep {α : Type*} [MeasurableSpace α] {m : Measure α} (u : Lp ℝ 2 m) :
    Measurable (rep u) := (Lp.aestronglyMeasurable u).stronglyMeasurable_mk.measurable

theorem coeFn_eq_rep {α : Type*} [MeasurableSpace α] {m : Measure α} (u : Lp ℝ 2 m) :
    (u : α → ℝ) =ᵐ[m] rep u := (Lp.aestronglyMeasurable u).ae_eq_mk

/-- The components of an element of the weighted space are square integrable, with
`∫ U(·, i)² ≤ Λ ‖u‖²`. -/
theorem component_sq {Λ : ℝ} (hΛ : 1 ≤ Λ) {ν : Measure Cond} (u : Lp ℝ 2 (wmeas Λ ν))
    {U : Cond × Fin 2 → ℝ} (hU : Measurable U) (hu : (u : Cond × Fin 2 → ℝ) =ᵐ[wmeas Λ ν] U)
    (i : Fin 2) :
    Integrable (fun a => U (a, i) ^ 2) ν ∧ ∫ a, U (a, i) ^ 2 ∂ν ≤ Λ * ‖u‖ ^ 2 := by
  have hcongr : (fun p => u p * u p) =ᵐ[wmeas Λ ν] fun p => U p * U p := by
    filter_upwards [hu] with p h1; rw [h1]
  have hint := (integrable_wmeas_iff hΛ (hU.mul hU)).1 ((integrable_mul_L2 u u).congr hcongr)
  have hΛ0 : 0 < Λ := by linarith
  have hi : ∀ j, Integrable (fun a => U (a, j) ^ 2) ν := by
    intro j
    have := (hint j).bdd_mul (f := fun a => (wt Λ j a)⁻¹) (c := Λ)
      ((measurable_wt Λ j).inv.aestronglyMeasurable)
      (Eventually.of_forall fun a => by
        rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 (wt_pos hΛ j a))]
        exact (inv_le_comm₀ hΛ0 (wt_pos hΛ j a)).1 (wt_ge Λ j a))
    refine this.congr (Eventually.of_forall fun a => ?_)
    simp only [Pi.mul_apply]
    field_simp [(wt_pos hΛ j a).ne']
  refine ⟨hi i, ?_⟩
  have hnorm : ‖u‖ ^ 2 = ∑ j, ∫ a, wt Λ j a * (U (a, j) * U (a, j)) ∂ν := by
    rw [← real_inner_self_eq_norm_sq, inner_wmeas hΛ u u hU hU hu hu]
  have hle : ∫ a, U (a, i) ^ 2 ∂ν ≤ Λ * ∫ a, wt Λ i a * (U (a, i) * U (a, i)) ∂ν := by
    rw [← integral_const_mul]
    refine integral_mono (hi i) ((hint i).const_mul Λ) fun a => ?_
    have h1 : 1 ≤ Λ * wt Λ i a := by
      have := mul_le_mul_of_nonneg_left (wt_ge Λ i a) hΛ0.le
      rwa [mul_inv_cancel₀ hΛ0.ne'] at this
    nlinarith [sq_nonneg (U (a, i))]
  have hsingle : ∫ a, wt Λ i a * (U (a, i) * U (a, i)) ∂ν ≤
      ∑ j, ∫ a, wt Λ j a * (U (a, j) * U (a, j)) ∂ν :=
    Finset.single_le_sum (f := fun j => ∫ a, wt Λ j a * (U (a, j) * U (a, j)) ∂ν)
      (fun j _ => integral_nonneg fun a =>
        mul_nonneg (wt_pos hΛ j a).le (mul_self_nonneg _)) (Finset.mem_univ i)
  rw [hnorm]
  exact hle.trans (mul_le_mul_of_nonneg_left hsingle hΛ0.le)

end Correctors

namespace Correctors

/-! ### Shifts on the space of conductances -/

@[simp] theorem shiftC_zero {d : ℕ} (a : Pt d → Fin d → ℝ) : shiftC 0 a = a := by
  ext x j; simp [shiftC]

/-- The shift `T_z` as a measurable equivalence. -/
def shiftCE (z : Pt 2) : Cond ≃ᵐ Cond where
  toFun := shiftC z
  invFun := shiftC (-z)
  left_inv a := by simp [shiftC_shiftC]
  right_inv a := by simp [shiftC_shiftC]
  measurable_toFun := measurable_shiftC z
  measurable_invFun := measurable_shiftC (-z)

@[simp] theorem coe_shiftCE (z : Pt 2) : (shiftCE z : Cond → Cond) = shiftC z := rfl

theorem measurePreserving_shiftCE {ν : Measure Cond} (hν : ∀ z, ν.map (shiftC z) = ν)
    (z : Pt 2) : MeasurePreserving (shiftCE z) ν ν := ⟨measurable_shiftC z, hν z⟩

/-- The change of variables `∫ F(T_z a) G(T_w a) = ∫ F(a) G(T_{w - z} a)`. -/
theorem integral_shift_mul {ν : Measure Cond} (hν : ∀ z, ν.map (shiftC z) = ν)
    (F G : Cond → ℝ) (z w : Pt 2) :
    ∫ a, F (shiftC z a) * G (shiftC w a) ∂ν = ∫ a, F a * G (shiftC (w - z) a) ∂ν := by
  rw [← (measurePreserving_shiftCE hν (-z)).integral_comp' (fun a => F (shiftC z a) *
    G (shiftC w a))]
  simp [shiftC_shiftC, sub_eq_add_neg]

/-! ### Gradients and the corrector field -/

/-- The gradient `(a, i) ↦ ψ(T_{e_i} a) - ψ(a)` of a function on conductances. -/
def gradF (ψ : Cond → ℝ) (p : Cond × Fin 2) : ℝ := ψ (shiftC (unitVec p.2) p.1) - ψ p.1

theorem measurable_gradF {ψ : Cond → ℝ} (hψ : Measurable ψ) : Measurable (gradF ψ) :=
  measurable_from_prod_countable_left fun i =>
    (hψ.comp (measurable_shiftC (unitVec i))).sub hψ

/-- Bounded measurable functions. -/
def IsBdd (ψ : Cond → ℝ) : Prop := Measurable ψ ∧ ∃ C, ∀ a, |ψ a| ≤ C

theorem memLp_of_bdd {α : Type*} [MeasurableSpace α] {m : Measure α} [IsFiniteMeasure m]
    {F : α → ℝ} (hF : Measurable F) {C : ℝ} (hC : ∀ p, |F p| ≤ C) : MemLp F 2 m :=
  MemLp.of_bound hF.aestronglyMeasurable C (Eventually.of_forall fun p => by
    rw [Real.norm_eq_abs]; exact hC p)

/-- The gradients of bounded measurable functions. -/
def gradSub (Λ : ℝ) (ν : Measure Cond) : Submodule ℝ (Lp ℝ 2 (wmeas Λ ν)) where
  carrier := {u | ∃ ψ, IsBdd ψ ∧ (u : Cond × Fin 2 → ℝ) =ᵐ[wmeas Λ ν] gradF ψ}
  zero_mem' := ⟨0, ⟨measurable_const, 0, fun _ => by simp⟩, by
    filter_upwards [Lp.coeFn_zero ℝ 2 (wmeas Λ ν)] with p hp
    rw [hp]; simp [gradF]⟩
  add_mem' := by
    rintro u v ⟨ψ, ⟨hψm, C, hC⟩, hu⟩ ⟨φ, ⟨hφm, D, hD⟩, hv⟩
    refine ⟨ψ + φ, ⟨hψm.add hφm, C + D, fun a => (abs_add_le _ _).trans (add_le_add (hC a)
      (hD a))⟩, ?_⟩
    filter_upwards [Lp.coeFn_add u v, hu, hv] with p h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3]; simp only [gradF, Pi.add_apply]; ring
  smul_mem' := by
    rintro c u ⟨ψ, ⟨hψm, C, hC⟩, hu⟩
    refine ⟨c • ψ, ⟨hψm.const_smul c, |c| * C, fun a => by
      rw [Pi.smul_apply, smul_eq_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (hC a) (abs_nonneg c)⟩, ?_⟩
    filter_upwards [Lp.coeFn_smul c u, hu] with p h1 h2
    rw [h1, Pi.smul_apply, h2]; simp only [gradF, Pi.smul_apply, smul_eq_mul]; ring

/-- The constant field `e_k`. -/
def unitF (k : Fin 2) (p : Cond × Fin 2) : ℝ := if p.2 = k then 1 else 0

theorem measurable_unitF (k : Fin 2) : Measurable (unitF k) :=
  measurable_from_prod_countable_left fun i => by
    simp only [unitF]; split_ifs <;> exact measurable_const

theorem abs_unitF_le (k : Fin 2) (p : Cond × Fin 2) : |unitF k p| ≤ 1 := by
  unfold unitF; split_ifs <;> simp

/-- `e_k` in the weighted space. -/
def unitL (Λ : ℝ) (ν : Measure Cond) [IsFiniteMeasure ν] (k : Fin 2) : Lp ℝ 2 (wmeas Λ ν) :=
  (memLp_of_bdd (measurable_unitF k) (abs_unitF_le k)).toLp _

/-- The corrector field `g^k = -P_V e_k`, `V` the closure of the gradients
(Armstrong–Kuusi, Proposition 1.14). -/
def corrL (Λ : ℝ) (ν : Measure Cond) [IsFiniteMeasure ν] (k : Fin 2) : Lp ℝ 2 (wmeas Λ ν) :=
  -((gradSub Λ ν).topologicalClosure.starProjection (unitL Λ ν k))

variable {Λ : ℝ} {ν : Measure Cond} [IsFiniteMeasure ν]

theorem corrL_mem (k : Fin 2) : corrL Λ ν k ∈ (gradSub Λ ν).topologicalClosure := by
  unfold corrL
  refine Submodule.neg_mem _ ?_
  rw [Submodule.starProjection_apply]
  exact Submodule.coe_mem _

theorem corrL_orth (k : Fin 2) {u : Lp ℝ 2 (wmeas Λ ν)}
    (hu : u ∈ (gradSub Λ ν).topologicalClosure) : inner ℝ (unitL Λ ν k + corrL Λ ν k) u = 0 := by
  refine Submodule.inner_left_of_mem_orthogonal hu ?_
  rw [corrL, ← sub_eq_add_neg]
  exact Submodule.sub_starProjection_mem_orthogonal _

/-- The gradient of a bounded measurable function, in the weighted space. -/
def gradL (Λ : ℝ) (ν : Measure Cond) [IsFiniteMeasure ν] {ψ : Cond → ℝ} (hψ : IsBdd ψ) :
    Lp ℝ 2 (wmeas Λ ν) :=
  (memLp_of_bdd (C := 2 * hψ.2.choose) (measurable_gradF hψ.1) fun p => by
    unfold gradF
    refine (abs_sub _ _).trans ?_
    linarith [hψ.2.choose_spec (shiftC (unitVec p.2) p.1), hψ.2.choose_spec p.1]).toLp _

theorem gradL_mem {ψ : Cond → ℝ} (hψ : IsBdd ψ) : gradL Λ ν hψ ∈ gradSub Λ ν :=
  ⟨ψ, hψ, MemLp.coeFn_toLp _⟩

/-- The corrector field is approximated by gradients of bounded functions. -/
theorem corrL_approx (hΛ : 1 ≤ Λ) (k : Fin 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ, IsBdd ψ ∧ ∀ i, Integrable (fun a => (rep (corrL Λ ν k) (a, i) - gradF ψ (a, i)) ^ 2) ν ∧
      ∫ a, (rep (corrL Λ ν k) (a, i) - gradF ψ (a, i)) ^ 2 ∂ν ≤ Λ * ε ^ 2 := by
  have hmem := corrL_mem (Λ := Λ) (ν := ν) k
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff] at hmem
  obtain ⟨u, ⟨ψ, hψ, hu⟩, hdist⟩ := hmem ε hε
  refine ⟨ψ, hψ, fun i => ?_⟩
  have hU : Measurable fun p => rep (corrL Λ ν k) p - gradF ψ p :=
    (measurable_rep _).sub (measurable_gradF hψ.1)
  have hae : ((corrL Λ ν k - u : Lp ℝ 2 (wmeas Λ ν)) : Cond × Fin 2 → ℝ) =ᵐ[wmeas Λ ν]
      fun p => rep (corrL Λ ν k) p - gradF ψ p := by
    filter_upwards [Lp.coeFn_sub (corrL Λ ν k) u, coeFn_eq_rep (corrL Λ ν k), hu] with p h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
  obtain ⟨h1, h2⟩ := component_sq hΛ _ hU hae i
  refine ⟨h1, h2.trans ?_⟩
  have : ‖corrL Λ ν k - u‖ ^ 2 ≤ ε ^ 2 := by
    rw [← dist_eq_norm]
    exact pow_le_pow_left₀ dist_nonneg hdist.le 2
  exact mul_le_mul_of_nonneg_left this (by linarith)

end Correctors

namespace Correctors

variable {Λ : ℝ} {ν : Measure Cond} [IsProbabilityMeasure ν]

/-- The components `ĝ^k_i(a) = g^k(a, i)` of the corrector field. -/
def cg (Λ : ℝ) (ν : Measure Cond) [IsFiniteMeasure ν] (k i : Fin 2) (a : Cond) : ℝ :=
  rep (corrL Λ ν k) (a, i)

theorem measurable_cg (k i : Fin 2) : Measurable (cg Λ ν k i) :=
  (measurable_rep _).comp (measurable_id.prodMk measurable_const)

theorem integrable_cg_sq (hΛ : 1 ≤ Λ) (k i : Fin 2) :
    Integrable (fun a => cg Λ ν k i a ^ 2) ν :=
  (component_sq hΛ _ (measurable_rep _) (coeFn_eq_rep (corrL Λ ν k)) i).1

theorem memLp_cg (hΛ : 1 ≤ Λ) (k i : Fin 2) : MemLp (cg Λ ν k i) 2 ν :=
  (memLp_two_iff_integrable_sq (measurable_cg k i).aestronglyMeasurable).2
    (integrable_cg_sq hΛ k i)

theorem integrable_cg (hΛ : 1 ≤ Λ) (k i : Fin 2) : Integrable (cg Λ ν k i) ν :=
  (memLp_cg hΛ k i).integrable one_le_two

omit [IsProbabilityMeasure ν] in
theorem integrable_comp_shift (hν : ∀ z, ν.map (shiftC z) = ν) {G : Cond → ℝ}
    (hG : Integrable G ν) (z : Pt 2) : Integrable (fun a => G (shiftC z a)) ν :=
  integrable_comp_mp (T := shiftC z) ⟨measurable_shiftC z, hν z⟩ hG

omit [IsProbabilityMeasure ν] in
theorem integrable_mul_bdd {G : Cond → ℝ} (hG : Integrable G ν) {ψ : Cond → ℝ} (hψ : IsBdd ψ)
    (z : Pt 2) : Integrable (fun a => G a * ψ (shiftC z a)) ν := by
  obtain ⟨hψm, C, hC⟩ := hψ
  have := hG.bdd_mul (f := fun a => ψ (shiftC z a)) (c := C)
    (hψm.comp (measurable_shiftC z)).aestronglyMeasurable
    (Eventually.of_forall fun a => by rw [Real.norm_eq_abs]; exact hC _)
  simpa [mul_comm] using this

/-- The flux `w_i (δ_{ik} + ĝ^k_i)` of the harmonic coordinate `k` in direction `i`. -/
def divF (Λ : ℝ) (ν : Measure Cond) [IsFiniteMeasure ν] (k i : Fin 2) (a : Cond) : ℝ :=
  wt Λ i a * (unitF k (a, i) + cg Λ ν k i a)

theorem measurable_divF (k i : Fin 2) : Measurable (divF Λ ν k i) :=
  (measurable_wt Λ i).mul (((measurable_unitF k).comp (measurable_id.prodMk measurable_const)).add
    (measurable_cg k i))

theorem integrable_divF (hΛ : 1 ≤ Λ) (k i : Fin 2) : Integrable (divF Λ ν k i) ν := by
  have h1 : Integrable (fun a => unitF k (a, i) + cg Λ ν k i a) ν := by
    refine Integrable.add ?_ (integrable_cg hΛ k i)
    exact Integrable.of_bound ((measurable_unitF k).comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable 1
      (Eventually.of_forall fun a => by rw [Real.norm_eq_abs]; exact abs_unitF_le k _)
  exact h1.bdd_mul (measurable_wt Λ i).aestronglyMeasurable (Eventually.of_forall fun a => by
    rw [Real.norm_eq_abs, abs_of_pos (wt_pos hΛ i a)]; exact wt_le hΛ i a)

omit [IsProbabilityMeasure ν] in
theorem integrable_mul_bdd0 {G : Cond → ℝ} (hG : Integrable G ν) {ψ : Cond → ℝ} (hψ : IsBdd ψ) :
    Integrable (fun a => G a * ψ a) ν := by
  simpa using integrable_mul_bdd hG hψ 0

theorem coeFn_unitL_add (k : Fin 2) :
    ((unitL Λ ν k + corrL Λ ν k : Lp ℝ 2 (wmeas Λ ν)) : Cond × Fin 2 → ℝ) =ᵐ[wmeas Λ ν]
      fun p => unitF k p + rep (corrL Λ ν k) p := by
  have h2 : (unitL Λ ν k : Cond × Fin 2 → ℝ) =ᵐ[wmeas Λ ν] unitF k := MemLp.coeFn_toLp _
  filter_upwards [Lp.coeFn_add (unitL Λ ν k) (corrL Λ ν k), h2, coeFn_eq_rep (corrL Λ ν k)]
    with p h1 h2 h3
  rw [h1, Pi.add_apply, h2, h3]

theorem coeFn_gradL {ψ : Cond → ℝ} (hψ : IsBdd ψ) :
    (gradL Λ ν hψ : Cond × Fin 2 → ℝ) =ᵐ[wmeas Λ ν] gradF ψ := MemLp.coeFn_toLp _

/-- The weak divergence equation tested against a bounded function. -/
theorem div_test (hΛ : 1 ≤ Λ) (hν : ∀ z, ν.map (shiftC z) = ν) (k : Fin 2) {ψ : Cond → ℝ}
    (hψ : IsBdd ψ) :
    ∫ a, (∑ i, (divF Λ ν k i (shiftC (-unitVec i) a) - divF Λ ν k i a)) * ψ a ∂ν = 0 := by
  have hinner := corrL_orth (Λ := Λ) (ν := ν) k
    (Submodule.le_topologicalClosure _ (gradL_mem (Λ := Λ) (ν := ν) hψ))
  rw [inner_wmeas hΛ _ _ ((measurable_unitF k).add (measurable_rep _)) (measurable_gradF hψ.1)
    (coeFn_unitL_add k) (coeFn_gradL hψ)] at hinner
  have hF := fun i => integrable_divF (Λ := Λ) (ν := ν) hΛ k i
  have hterm : ∀ i, ∫ a, wt Λ i a * ((unitF k (a, i) + rep (corrL Λ ν k) (a, i)) *
      gradF ψ (a, i)) ∂ν = ∫ a, divF Λ ν k i (shiftC (-unitVec i) a) * ψ a ∂ν -
        ∫ a, divF Λ ν k i a * ψ a ∂ν := by
    intro i
    have e : ∀ a, wt Λ i a * ((unitF k (a, i) + rep (corrL Λ ν k) (a, i)) * gradF ψ (a, i)) =
        divF Λ ν k i a * ψ (shiftC (unitVec i) a) - divF Λ ν k i a * ψ a := by
      intro a; simp only [divF, cg, gradF]; ring
    rw [integral_congr_ae (Eventually.of_forall e),
      integral_sub (integrable_mul_bdd (hF i) hψ _) (integrable_mul_bdd0 (hF i) hψ)]
    have hJ := integral_shift_mul hν (divF Λ ν k i) ψ (-unitVec i) 0
    simp only [shiftC_zero, zero_sub, neg_neg] at hJ
    rw [hJ]
  simp only [Pi.add_apply] at hinner
  rw [Finset.sum_congr rfl fun i _ => hterm i] at hinner
  refine Eq.trans ?_ hinner
  have e2 : (fun a => (∑ i, (divF Λ ν k i (shiftC (-unitVec i) a) - divF Λ ν k i a)) * ψ a) =
      fun a => ∑ i, (divF Λ ν k i (shiftC (-unitVec i) a) * ψ a - divF Λ ν k i a * ψ a) := by
    ext a; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [e2, integral_finsetSum]
  swap
  · exact fun i _ => (integrable_mul_bdd0
      (integrable_comp_shift hν (hF i) _) hψ).sub (integrable_mul_bdd0 (hF i) hψ)
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_sub (integrable_mul_bdd0 (integrable_comp_shift hν (hF i) _) hψ)
    (integrable_mul_bdd0 (hF i) hψ)]

omit [IsProbabilityMeasure ν] in
theorem isBdd_indicator {s : Set Cond} (hs : MeasurableSet s) : IsBdd (s.indicator 1) :=
  ⟨measurable_one.indicator hs, 1, fun a => by
    by_cases h : a ∈ s <;> simp [Set.indicator, h]⟩

omit [IsProbabilityMeasure ν] in
/-- A function orthogonal to all bounded functions vanishes almost everywhere. -/
theorem ae_zero_of_test {D : Cond → ℝ} (hD : Integrable D ν)
    (h : ∀ ψ, IsBdd ψ → ∫ a, D a * ψ a ∂ν = 0) : ∀ᵐ a ∂ν, D a = 0 := by
  have := hD.ae_eq_zero_of_forall_setIntegral_eq_zero fun s hs _ => by
    have h1 := h _ (isBdd_indicator hs)
    rw [← integral_indicator hs]
    refine Eq.trans ?_ h1
    refine integral_congr_ae (Eventually.of_forall fun a => ?_)
    by_cases ha : a ∈ s <;> simp [Set.indicator, ha]
  filter_upwards [this] with a ha
  exact ha

/-- The divergence equation `Σ_i (F_i(T_{-e_i} a) - F_i(a)) = 0` holds almost everywhere. -/
theorem div_ae (hΛ : 1 ≤ Λ) (hν : ∀ z, ν.map (shiftC z) = ν) (k : Fin 2) :
    ∀ᵐ a ∂ν, ∑ i, (divF Λ ν k i (shiftC (-unitVec i) a) - divF Λ ν k i a) = 0 :=
  ae_zero_of_test (integrable_finsetSum _ fun i _ =>
    (integrable_comp_shift hν (integrable_divF hΛ k i) _).sub (integrable_divF hΛ k i))
    fun _ hψ => div_test hΛ hν k hψ

end Correctors

namespace Correctors

variable {Λ : ℝ} {ν : Measure Cond} [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure ν] in
theorem integral_sub_mul_sub {f₁ f₂ g₁ g₂ : Cond → ℝ}
    (h11 : Integrable (fun a => f₁ a * g₁ a) ν) (h12 : Integrable (fun a => f₁ a * g₂ a) ν)
    (h21 : Integrable (fun a => f₂ a * g₁ a) ν) (h22 : Integrable (fun a => f₂ a * g₂ a) ν) :
    ∫ a, (f₁ a - f₂ a) * (g₁ a - g₂ a) ∂ν = ∫ a, f₁ a * g₁ a ∂ν - ∫ a, f₁ a * g₂ a ∂ν -
      ∫ a, f₂ a * g₁ a ∂ν + ∫ a, f₂ a * g₂ a ∂ν := by
  have e : (fun a => (f₁ a - f₂ a) * (g₁ a - g₂ a)) =
      fun a => (f₁ a * g₁ a - f₁ a * g₂ a) - (f₂ a * g₁ a - f₂ a * g₂ a) := by ext a; ring
  have ha : Integrable (fun a => f₁ a * g₁ a - f₁ a * g₂ a) ν := h11.sub h12
  have hb : Integrable (fun a => f₂ a * g₁ a - f₂ a * g₂ a) ν := h21.sub h22
  rw [e, integral_sub ha hb, integral_sub h11 h12, integral_sub h21 h22]
  ring

theorem integrable_bdd_shift {φ ψ : Cond → ℝ} (hφ : IsBdd φ) (hψ : IsBdd ψ) (z w : Pt 2) :
    Integrable (fun a => φ (shiftC z a) * ψ (shiftC w a)) ν := by
  obtain ⟨hφm, C, hC⟩ := hφ
  obtain ⟨hψm, D, hD⟩ := hψ
  refine Integrable.of_bound ((hφm.comp (measurable_shiftC z)).mul
    (hψm.comp (measurable_shiftC w))).aestronglyMeasurable (C * D)
    (Eventually.of_forall fun a => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hC _) (hD _) (abs_nonneg _) ((abs_nonneg _).trans (hC a))

/-- The test field `η_φ` dual to the curl: `η(a, 0) = (φ(a) - φ(T_{-e₂} a)) / w₀(a)`,
`η(a, 1) = (φ(T_{-e₁} a) - φ(a)) / w₁(a)`. -/
def etaF (Λ : ℝ) (φ : Cond → ℝ) (p : Cond × Fin 2) : ℝ :=
  if p.2 = 0 then (φ p.1 - φ (shiftC (-e₂) p.1)) / wt Λ 0 p.1
  else (φ (shiftC (-e₁) p.1) - φ p.1) / wt Λ 1 p.1

omit [IsProbabilityMeasure ν] in
theorem measurable_etaF {φ : Cond → ℝ} (hφ : Measurable φ) : Measurable (etaF Λ φ) := by
  refine measurable_from_prod_countable_left fun i => ?_
  simp only [etaF]
  split_ifs
  · exact (hφ.sub (hφ.comp (measurable_shiftC _))).div (measurable_wt Λ 0)
  · exact ((hφ.comp (measurable_shiftC _)).sub hφ).div (measurable_wt Λ 1)

omit [IsProbabilityMeasure ν] in
theorem abs_etaF_le (hΛ : 1 ≤ Λ) {φ : Cond → ℝ} {C : ℝ} (hC : ∀ a, |φ a| ≤ C)
    (p : Cond × Fin 2) : |etaF Λ φ p| ≤ 2 * C * Λ := by
  have hΛ0 : 0 < Λ := by linarith
  have key : ∀ (u v : Cond) (i : Fin 2), |(φ u - φ v) / wt Λ i p.1| ≤ 2 * C * Λ := by
    intro u v i
    rw [abs_div, abs_of_pos (wt_pos hΛ i p.1), div_le_iff₀ (wt_pos hΛ i p.1)]
    have h1 : |φ u - φ v| ≤ 2 * C := (abs_sub _ _).trans (by linarith [hC u, hC v])
    have h2 : 1 ≤ Λ * wt Λ i p.1 := by
      have := mul_le_mul_of_nonneg_left (wt_ge Λ i p.1) hΛ0.le
      rwa [mul_inv_cancel₀ hΛ0.ne'] at this
    have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC u)
    nlinarith
  unfold etaF
  split_ifs
  · exact key _ _ 0
  · exact key _ _ 1

/-- Gradients are orthogonal to `η_φ` (the integrated form of `curl ∇ψ = 0`). -/
theorem eta_grad (hΛ : 1 ≤ Λ) (hν : ∀ z, ν.map (shiftC z) = ν) {φ ψ : Cond → ℝ} (hφ : IsBdd φ)
    (hψ : IsBdd ψ) : ∑ i, ∫ a, wt Λ i a * (etaF Λ φ (a, i) * gradF ψ (a, i)) ∂ν = 0 := by
  have hI : ∀ z w, Integrable (fun a => φ (shiftC z a) * ψ (shiftC w a)) ν :=
    integrable_bdd_shift hφ hψ
  set K : Pt 2 → ℝ := fun v => ∫ a, φ a * ψ (shiftC v a) ∂ν with hK
  have hJ : ∀ z w, ∫ a, φ (shiftC z a) * ψ (shiftC w a) ∂ν = K (w - z) := fun z w =>
    integral_shift_mul hν φ ψ z w
  have hJ0 : ∀ z, ∫ a, φ (shiftC z a) * ψ a ∂ν = K (-z) := fun z => by
    have := hJ z 0; simpa using this
  have hK0 : ∫ a, φ a * ψ a ∂ν = K 0 := by simp [hK]
  have e0 : ∀ a, wt Λ 0 a * (etaF Λ φ (a, 0) * gradF ψ (a, 0)) =
      (φ a - φ (shiftC (-e₂) a)) * (ψ (shiftC e₁ a) - ψ a) := by
    intro a; simp only [etaF, gradF, if_true]; field_simp [(wt_pos hΛ 0 a).ne']
  have e1 : ∀ a, wt Λ 1 a * (etaF Λ φ (a, 1) * gradF ψ (a, 1)) =
      (φ (shiftC (-e₁) a) - φ a) * (ψ (shiftC e₂ a) - ψ a) := by
    intro a
    simp only [etaF, gradF, show (1 : Fin 2) ≠ 0 by decide, if_false]
    field_simp [(wt_pos hΛ 1 a).ne']
  rw [Fin.sum_univ_two, integral_congr_ae (Eventually.of_forall e0),
    integral_congr_ae (Eventually.of_forall e1)]
  rw [integral_sub_mul_sub (by simpa using hI 0 e₁) (by simpa using hI 0 0) (hI (-e₂) e₁)
      (by simpa using hI (-e₂) 0),
    integral_sub_mul_sub (hI (-e₁) e₂) (by simpa using hI (-e₁) 0) (by simpa using hI 0 e₂)
      (by simpa using hI 0 0)]
  rw [hJ, hJ, hJ0, hJ0, hK0]
  have h1 : e₁ - -e₂ = e₂ - -e₁ := by abel
  rw [h1, neg_neg, neg_neg]
  simp only [hK]
  ring

/-- `η_φ` in the weighted space. -/
def etaL (hΛ : 1 ≤ Λ) (ν : Measure Cond) [IsFiniteMeasure ν] {φ : Cond → ℝ} (hφ : IsBdd φ) :
    Lp ℝ 2 (wmeas Λ ν) :=
  (memLp_of_bdd (measurable_etaF hφ.1) (abs_etaF_le hΛ hφ.2.choose_spec)).toLp _

theorem coeFn_etaL (hΛ : 1 ≤ Λ) {φ : Cond → ℝ} (hφ : IsBdd φ) :
    (etaL hΛ ν hφ : Cond × Fin 2 → ℝ) =ᵐ[wmeas Λ ν] etaF Λ φ := MemLp.coeFn_toLp _

/-- The corrector field is orthogonal to `η_φ`, since it lies in the closure of the gradients. -/
theorem eta_corr (hΛ : 1 ≤ Λ) (hν : ∀ z, ν.map (shiftC z) = ν) (k : Fin 2) {φ : Cond → ℝ}
    (hφ : IsBdd φ) : ∑ i, ∫ a, wt Λ i a * (etaF Λ φ (a, i) * cg Λ ν k i a) ∂ν = 0 := by
  have horth : gradSub Λ ν ≤ (ℝ ∙ etaL hΛ ν hφ)ᗮ := by
    rintro u ⟨ψ, hψ, hu⟩
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right,
      inner_wmeas hΛ _ _ (measurable_etaF hφ.1) (measurable_gradF hψ.1) (coeFn_etaL hΛ hφ) hu]
    exact eta_grad hΛ hν hφ hψ
  have hmem := Submodule.topologicalClosure_minimal _ horth (Submodule.isClosed_orthogonal _)
    (corrL_mem k)
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_wmeas hΛ _ _
    (measurable_etaF hφ.1) (measurable_rep _) (coeFn_etaL hΛ hφ) (coeFn_eq_rep _)] at hmem
  exact hmem

/-- The curl `ĝ_0 + ĝ_1 ∘ T_{e₁} - ĝ_1 - ĝ_0 ∘ T_{e₂}` of the corrector field. -/
def curlF (Λ : ℝ) (ν : Measure Cond) [IsFiniteMeasure ν] (k : Fin 2) (a : Cond) : ℝ :=
  cg Λ ν k 0 a + cg Λ ν k 1 (shiftC e₁ a) - cg Λ ν k 1 a - cg Λ ν k 0 (shiftC e₂ a)

theorem curl_test (hΛ : 1 ≤ Λ) (hν : ∀ z, ν.map (shiftC z) = ν) (k : Fin 2) {φ : Cond → ℝ}
    (hφ : IsBdd φ) : ∫ a, curlF Λ ν k a * φ a ∂ν = 0 := by
  have h := eta_corr hΛ hν k hφ
  have hg := fun i => integrable_cg (Λ := Λ) (ν := ν) hΛ k i
  have hgs := fun i z => integrable_comp_shift hν (hg i) z
  have e0 : ∀ a, wt Λ 0 a * (etaF Λ φ (a, 0) * cg Λ ν k 0 a) =
      cg Λ ν k 0 a * φ a - φ (shiftC (-e₂) a) * cg Λ ν k 0 (shiftC 0 a) := by
    intro a; simp only [etaF, if_true, shiftC_zero]; field_simp [(wt_pos hΛ 0 a).ne']
  have e1 : ∀ a, wt Λ 1 a * (etaF Λ φ (a, 1) * cg Λ ν k 1 a) =
      φ (shiftC (-e₁) a) * cg Λ ν k 1 (shiftC 0 a) - cg Λ ν k 1 a * φ a := by
    intro a
    simp only [etaF, show (1 : Fin 2) ≠ 0 by decide, if_false, shiftC_zero]
    field_simp [(wt_pos hΛ 1 a).ne']
  have i0 : Integrable (fun a => φ (shiftC (-e₂) a) * cg Λ ν k 0 (shiftC 0 a)) ν := by
    simpa [mul_comm] using integrable_mul_bdd (hg 0) hφ (-e₂)
  have i1 : Integrable (fun a => φ (shiftC (-e₁) a) * cg Λ ν k 1 (shiftC 0 a)) ν := by
    simpa [mul_comm] using integrable_mul_bdd (hg 1) hφ (-e₁)
  rw [Fin.sum_univ_two, integral_congr_ae (Eventually.of_forall e0),
    integral_congr_ae (Eventually.of_forall e1), integral_sub (integrable_mul_bdd0 (hg 0) hφ) i0,
    integral_sub i1 (integrable_mul_bdd0 (hg 1) hφ), integral_shift_mul hν,
    integral_shift_mul hν] at h
  simp only [zero_sub, neg_neg] at h
  have e2 : ∀ a, curlF Λ ν k a * φ a = (cg Λ ν k 0 a * φ a + cg Λ ν k 1 (shiftC e₁ a) * φ a) -
      (cg Λ ν k 1 a * φ a + cg Λ ν k 0 (shiftC e₂ a) * φ a) := by
    intro a; simp only [curlF]; ring
  have ia : Integrable (fun a => cg Λ ν k 0 a * φ a + cg Λ ν k 1 (shiftC e₁ a) * φ a) ν :=
    (integrable_mul_bdd0 (hg 0) hφ).add (integrable_mul_bdd0 (hgs 1 e₁) hφ)
  have ib : Integrable (fun a => cg Λ ν k 1 a * φ a + cg Λ ν k 0 (shiftC e₂ a) * φ a) ν :=
    (integrable_mul_bdd0 (hg 1) hφ).add (integrable_mul_bdd0 (hgs 0 e₂) hφ)
  rw [integral_congr_ae (Eventually.of_forall e2), integral_sub ia ib,
    integral_add (integrable_mul_bdd0 (hg 0) hφ) (integrable_mul_bdd0 (hgs 1 e₁) hφ),
    integral_add (integrable_mul_bdd0 (hg 1) hφ) (integrable_mul_bdd0 (hgs 0 e₂) hφ)]
  have c1 : ∫ a, cg Λ ν k 1 (shiftC e₁ a) * φ a ∂ν = ∫ a, φ a * cg Λ ν k 1 (shiftC e₁ a) ∂ν := by
    congr 1; ext a; ring
  have c2 : ∫ a, cg Λ ν k 0 (shiftC e₂ a) * φ a ∂ν = ∫ a, φ a * cg Λ ν k 0 (shiftC e₂ a) ∂ν := by
    congr 1; ext a; ring
  rw [c1, c2]
  linarith

/-- The corrector field is curl-free almost everywhere. -/
theorem curl_ae (hΛ : 1 ≤ Λ) (hν : ∀ z, ν.map (shiftC z) = ν) (k : Fin 2) :
    ∀ᵐ a ∂ν, curlF Λ ν k a = 0 := by
  have hg := fun i => integrable_cg (Λ := Λ) (ν := ν) hΛ k i
  have hI : Integrable (curlF Λ ν k) ν :=
    (((hg 0).add (integrable_comp_shift hν (hg 1) e₁)).sub (hg 1)).sub
      (integrable_comp_shift hν (hg 0) e₂)
  exact ae_zero_of_test hI fun _ hψ => curl_test hΛ hν k hψ

end Correctors

namespace Correctors

variable {Λ : ℝ} {ν : Measure Cond} [IsProbabilityMeasure ν]

/-! ### The harmonic coordinates on the space of conductances -/

/-- The harmonic coordinates `Φ_k(x) = x_k + Σ_{path} ĝ^k_i(T_y a)`. -/
def PhiC (Λ : ℝ) (ν : Measure Cond) [IsFiniteMeasure ν] (a : Cond) (x : Pt 2) (k : Fin 2) : ℝ :=
  (x k : ℝ) + pathInt (fun y i => cg Λ ν k i (shiftC y a)) x

/-- The field of increments `δ_{ik} + ĝ^k_i(T_x a)`. -/
def Gfun (Λ : ℝ) (ν : Measure Cond) [IsFiniteMeasure ν] (a : Cond) :
    Pt 2 → Fin 2 → Fin 2 → ℝ :=
  fun x i k => (unitVec i k : ℝ) + cg Λ ν k i (shiftC x a)

theorem PhiC_zero (a : Cond) : PhiC Λ ν a 0 = 0 := by
  ext k; simp [PhiC]

theorem Gfun_shift (a : Cond) (z : Pt 2) : Gfun Λ ν (shiftC z a) = shiftI z (Gfun Λ ν a) := by
  ext x i k; simp [Gfun, shiftI, shiftC_shiftC]

/-- The good conductances: bounded, with curl-free and divergence-free corrector fields at every
translate. -/
def Good (Λ : ℝ) (ν : Measure Cond) [IsFiniteMeasure ν] (a : Cond) : Prop :=
  CondBounds Λ a ∧ ∀ x : Pt 2, ∀ k, curlF Λ ν k (shiftC x a) = 0 ∧
    ∑ i, (divF Λ ν k i (shiftC (-unitVec i) (shiftC x a)) - divF Λ ν k i (shiftC x a)) = 0

theorem ae_good (hΛ : 1 ≤ Λ) (hν : ∀ z, ν.map (shiftC z) = ν)
    (hbd : ∀ᵐ a ∂ν, CondBounds Λ a) : ∀ᵐ a ∂ν, Good Λ ν a := by
  have h1 : ∀ x : Pt 2, ∀ k, ∀ᵐ a ∂ν, curlF Λ ν k (shiftC x a) = 0 := fun x k =>
    (measurePreserving_shiftCE hν x).quasiMeasurePreserving.ae (curl_ae hΛ hν k)
  have h2 : ∀ x : Pt 2, ∀ k, ∀ᵐ a ∂ν, ∑ i, (divF Λ ν k i (shiftC (-unitVec i) (shiftC x a)) -
      divF Λ ν k i (shiftC x a)) = 0 := fun x k =>
    (measurePreserving_shiftCE hν x).quasiMeasurePreserving.ae (div_ae hΛ hν k)
  filter_upwards [hbd, ae_all_iff.2 fun x => ae_all_iff.2 (h1 x),
    ae_all_iff.2 fun x => ae_all_iff.2 (h2 x)] with a ha h1a h2a
  exact ⟨ha, fun x k => ⟨h1a x k, h2a x k⟩⟩

theorem incrField_PhiC {a : Cond} (ha : Good Λ ν a) : incrField (PhiC Λ ν a) = Gfun Λ ν a := by
  ext x i k
  simp only [incrField, PhiC, Gfun]
  have hc : ∀ y : Pt 2, cg Λ ν k 0 (shiftC y a) + cg Λ ν k 1 (shiftC (y + e₁) a) =
      cg Λ ν k 1 (shiftC y a) + cg Λ ν k 0 (shiftC (y + e₂) a) := by
    intro y
    have := (ha.2 y k).1
    simp only [curlF, shiftC_shiftC] at this
    rw [add_comm y e₁, add_comm y e₂]
    linarith
  have := pathInt_incr (fun y i => cg Λ ν k i (shiftC y a)) hc x i
  have e : ((x + unitVec i) k : ℝ) = (x k : ℝ) + (unitVec i k : ℝ) := by
    rw [Pi.add_apply]; push_cast; ring
  rw [e]
  linarith

theorem unitVec_apply_real (j k : Fin 2) : ((unitVec j k : ℤ) : ℝ) = unitF k (0, j) := by
  simp only [unitVec, unitF, Pi.single_apply]
  by_cases h : j = k
  · subst h; simp
  · simp [h, Ne.symm h]

theorem mul_Gfun {a : Cond} (ha : CondBounds Λ a) (y : Pt 2) (j k : Fin 2) :
    a y j * Gfun Λ ν a y j k = divF Λ ν k j (shiftC y a) := by
  have hw : a y j = wt Λ j (shiftC y a) := by
    rw [wt_eq (condBounds_shiftC ha y)]; simp [shiftC]
  rw [hw, Gfun, divF, unitVec_apply_real]
  simp [unitF]

/-- The harmonic coordinates are `c`-harmonic. -/
theorem harmonic_PhiC {a : Cond} (ha : Good Λ ν a) (k : Fin 2) :
    CHarmonic a (fun x => PhiC Λ ν a x k) := by
  intro x
  have hG := incrField_PhiC ha
  have hinc : ∀ y j, PhiC Λ ν a (y + unitVec j) k - PhiC Λ ν a y k = Gfun Λ ν a y j k :=
    fun y j => congrFun (congrFun (congrFun hG y) j) k
  have hdec : ∀ j, PhiC Λ ν a (x - unitVec j) k - PhiC Λ ν a x k =
      -Gfun Λ ν a (x - unitVec j) j k := by
    intro j; have := hinc (x - unitVec j) j; rw [sub_add_cancel] at this; linarith
  have hdiv := (ha.2 x k).2
  simp only [shiftC_shiftC, neg_add_eq_sub] at hdiv
  unfold condLap
  simp only [hinc, hdec, mul_neg, ← sub_eq_add_neg, mul_Gfun ha.1]
  rw [Finset.sum_sub_distrib] at hdiv ⊢
  linarith

end Correctors

namespace Correctors

/-! ### Sums along lines and the maximal functions -/

theorem iterate_shiftC (v : Pt 2) (t : ℕ) (a : Cond) :
    (shiftC v)^[t] a = shiftC ((t : ℤ) • v) a := by
  induction t generalizing a with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply, ih, shiftC_shiftC]
    congr 1; push_cast; rw [add_smul, one_smul]

theorem sum_range_le_maxAvgE (T : Cond → Cond) (F : Cond → ENNReal) (m : ℕ) (a : Cond) :
    ∑ t ∈ Finset.range (m + 1), F (T^[t] a) ≤ ((m : ENNReal) + 1) * maxAvgE T F a := by
  have h := avg_le_maxAvgE (T := T) F m a
  rw [ENNReal.div_le_iff (by positivity) (by simp)] at h
  rw [mul_comm]; exact h

theorem sum_Icc_le (F : ℤ → ENNReal) (m : ℕ) :
    ∑ t ∈ Finset.Icc (-(m : ℤ)) m, F t ≤
      ∑ t ∈ Finset.range (m + 1), F t + ∑ t ∈ Finset.range (m + 1), F (-(t : ℤ)) := by
  classical
  have hsub : Finset.Icc (-(m : ℤ)) m ⊆ (Finset.range (m + 1)).image (fun t : ℕ => (t : ℤ)) ∪
      (Finset.range (m + 1)).image (fun t : ℕ => -(t : ℤ)) := by
    intro t ht
    rw [Finset.mem_Icc] at ht
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
    rcases le_or_gt 0 t with h | h
    · exact Or.inl ⟨t.toNat, Finset.mem_range.2 (by omega), by omega⟩
    · exact Or.inr ⟨(-t).toNat, Finset.mem_range.2 (by omega), by omega⟩
  calc ∑ t ∈ Finset.Icc (-(m : ℤ)) m, F t
      ≤ ∑ t ∈ (Finset.range (m + 1)).image (fun t : ℕ => (t : ℤ)) ∪
          (Finset.range (m + 1)).image (fun t : ℕ => -(t : ℤ)), F t :=
        Finset.sum_le_sum_of_subset hsub
    _ ≤ ∑ t ∈ (Finset.range (m + 1)).image (fun t : ℕ => (t : ℤ)), F t +
          ∑ t ∈ (Finset.range (m + 1)).image (fun t : ℕ => -(t : ℤ)), F t := by
        rw [← Finset.sum_union_inter]; exact le_self_add
    _ = _ := by
        rw [Finset.sum_image (fun a _ b _ h => by exact_mod_cast h),
          Finset.sum_image (fun a _ b _ h => by simpa using h)]

/-- `Σ_{|t| ≤ m} F(T_{t v} a) ≤ (m + 1) (M_v F(a) + M_{-v} F(a))`. -/
theorem sum_Icc_shift_le (F : Cond → ENNReal) (v : Pt 2) (m : ℕ) (a : Cond) :
    ∑ t ∈ Finset.Icc (-(m : ℤ)) m, F (shiftC (t • v) a) ≤
      ((m : ENNReal) + 1) * (maxAvgE (shiftC v) F a + maxAvgE (shiftC (-v)) F a) := by
  refine (sum_Icc_le (fun t => F (shiftC (t • v) a)) m).trans ?_
  rw [mul_add]
  refine add_le_add ?_ ?_
  · refine le_of_eq_of_le ?_ (sum_range_le_maxAvgE (shiftC v) F m a)
    exact Finset.sum_congr rfl fun t _ => by rw [iterate_shiftC]
  · refine le_of_eq_of_le ?_ (sum_range_le_maxAvgE (shiftC (-v)) F m a)
    exact Finset.sum_congr rfl fun t _ => by rw [iterate_shiftC, smul_neg, neg_smul]

theorem sum_cube_fst (h : ℤ → ℝ) (m : ℕ) :
    ∑ x ∈ cube 2 m, h (x 0) = (2 * (m : ℝ) + 1) * ∑ t ∈ Finset.Icc (-(m : ℤ)) m, h t := by
  have := Finset.prod_univ_sum (t := fun _ : Fin 2 => Finset.Icc (-(m : ℤ)) m)
    (f := fun i j => if i = 0 then h j else 1)
  simp only [Fin.prod_univ_two, if_true, show (1 : Fin 2) ≠ 0 by decide, if_false, mul_one,
    Finset.sum_const, nsmul_eq_mul, Int.card_Icc] at this
  unfold cube
  rw [← this, mul_comm]
  congr 1
  have : ((m : ℤ) + 1 - -(m : ℤ)).toNat = 2 * m + 1 := by omega
  rw [this]; push_cast; ring

/-- The residual `r_i = ĝ_i - ∇_i ψ`. -/
def resid (G : Fin 2 → Cond → ℝ) (ψ : Cond → ℝ) (i : Fin 2) (b : Cond) : ℝ :=
  G i b - gradF ψ (b, i)

/-- The path sum of `ĝ` is the path sum of `∇ψ` plus that of the residual. -/
theorem abs_pathInt_split (G : Fin 2 → Cond → ℝ) {ψ : Cond → ℝ} {C : ℝ} (hC : ∀ a, |ψ a| ≤ C)
    (a : Cond) {N : ℕ} {x : Pt 2} (hx : x ∈ cube 2 N) :
    |pathInt (fun y i => G i (shiftC y a)) x| ≤ 2 * C +
      ∑ t ∈ Finset.Icc (-(N : ℤ)) N, |resid G ψ 0 (shiftC (t • e₁) a)| +
      ∑ s ∈ Finset.Icc (-(N : ℤ)) N, |resid G ψ 1 (shiftC (s • e₂) (shiftC (x 0 • e₁) a))| := by
  have hsplit : pathInt (fun y i => G i (shiftC y a)) x =
      pathInt (fun y i => ψ (shiftC (y + unitVec i) a) - ψ (shiftC y a)) x +
        pathInt (fun y i => resid G ψ i (shiftC y a)) x := by
    rw [← pathInt_add]
    congr 1; ext y i
    simp only [resid, gradF, shiftC_shiftC, add_comm (unitVec i) y]
    ring
  rw [hsplit, pathInt_grad (fun y => ψ (shiftC y a))]
  have h1 : |ψ (shiftC x a) - ψ (shiftC 0 a)| ≤ 2 * C :=
    (abs_sub _ _).trans (by linarith [hC (shiftC x a), hC (shiftC 0 a)])
  have h2 := abs_pathInt_le (fun y i => resid G ψ i (shiftC y a)) hx
  simp only [shiftC_shiftC] at h2 ⊢
  have e : ∀ s : ℤ, x 0 • e₁ + s • e₂ = s • e₂ + x 0 • e₁ := fun s => add_comm _ _
  simp only [e] at h2
  calc _ ≤ |ψ (shiftC x a) - ψ (shiftC 0 a)| +
        |pathInt (fun y i => resid G ψ i (shiftC y a)) x| := abs_add_le _ _
    _ ≤ _ := by linarith

end Correctors

namespace Correctors

/-- The mean square of the corrector over `Q_N`. -/
def Vavg (G : Fin 2 → Cond → ℝ) (a : Cond) (N : ℕ) : ℝ :=
  ((cube 2 N).card : ℝ)⁻¹ * ∑ x ∈ cube 2 N, (pathInt (fun y i => G i (shiftC y a)) x) ^ 2

/-- The sum of `|r_0|` along the horizontal segment through `a`. -/
def lineA (G : Fin 2 → Cond → ℝ) (ψ : Cond → ℝ) (N : ℕ) (a : Cond) : ℝ :=
  ∑ t ∈ Finset.Icc (-(N : ℤ)) N, |resid G ψ 0 (shiftC (t • e₁) a)|

/-- The sum of `|r_1|` along the vertical segment through `b`. -/
def lineB (G : Fin 2 → Cond → ℝ) (ψ : Cond → ℝ) (N : ℕ) (b : Cond) : ℝ :=
  ∑ s ∈ Finset.Icc (-(N : ℤ)) N, |resid G ψ 1 (shiftC (s • e₂) b)|

theorem lineA_nonneg (G : Fin 2 → Cond → ℝ) (ψ : Cond → ℝ) (N : ℕ) (a : Cond) :
    0 ≤ lineA G ψ N a := Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem lineB_nonneg (G : Fin 2 → Cond → ℝ) (ψ : Cond → ℝ) (N : ℕ) (b : Cond) :
    0 ≤ lineB G ψ N b := Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem Vavg_le (G : Fin 2 → Cond → ℝ) {ψ : Cond → ℝ} {C : ℝ} (hC : ∀ a, |ψ a| ≤ C)
    (a : Cond) (N : ℕ) :
    Vavg G a N ≤ 12 * C ^ 2 + 3 * lineA G ψ N a ^ 2 + 3 * (2 * (N : ℝ) + 1)⁻¹ *
      ∑ t ∈ Finset.Icc (-(N : ℤ)) N, lineB G ψ N (shiftC (t • e₁) a) ^ 2 := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC a)
  have hpt : ∀ x ∈ cube 2 N, (pathInt (fun y i => G i (shiftC y a)) x) ^ 2 ≤
      12 * C ^ 2 + 3 * lineA G ψ N a ^ 2 + 3 * lineB G ψ N (shiftC (x 0 • e₁) a) ^ 2 := by
    intro x hx
    have h := abs_pathInt_split G hC a hx
    have hA := lineA_nonneg G ψ N a
    have hB := lineB_nonneg G ψ N (shiftC (x 0 • e₁) a)
    change _ ≤ 2 * C + lineA G ψ N a + lineB G ψ N (shiftC (x 0 • e₁) a) at h
    have h2 : (pathInt (fun y i => G i (shiftC y a)) x) ^ 2 ≤
        (2 * C + lineA G ψ N a + lineB G ψ N (shiftC (x 0 • e₁) a)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
    nlinarith [sq_nonneg (2 * C - lineA G ψ N a), sq_nonneg (2 * C - lineB G ψ N
      (shiftC (x 0 • e₁) a)), sq_nonneg (lineA G ψ N a - lineB G ψ N (shiftC (x 0 • e₁) a))]
  have hQ : ((cube 2 N).card : ℝ) = (2 * (N : ℝ) + 1) ^ 2 := card_cube 2 N
  have hpos : (0 : ℝ) < 2 * (N : ℝ) + 1 := by positivity
  unfold Vavg
  rw [hQ, inv_mul_le_iff₀ (by positivity)]
  calc ∑ x ∈ cube 2 N, (pathInt (fun y i => G i (shiftC y a)) x) ^ 2
      ≤ ∑ x ∈ cube 2 N, (12 * C ^ 2 + 3 * lineA G ψ N a ^ 2 +
          3 * lineB G ψ N (shiftC (x 0 • e₁) a) ^ 2) := Finset.sum_le_sum hpt
    _ = (2 * (N : ℝ) + 1) ^ 2 * (12 * C ^ 2 + 3 * lineA G ψ N a ^ 2) +
          3 * ((2 * (N : ℝ) + 1) * ∑ t ∈ Finset.Icc (-(N : ℤ)) N,
            lineB G ψ N (shiftC (t • e₁) a) ^ 2) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hQ, ← Finset.mul_sum,
          sum_cube_fst (fun t => lineB G ψ N (shiftC (t • e₁) a) ^ 2)]
    _ = _ := by field_simp

/-- `|r_i|` as a `[0, ∞]`-valued function. -/
def fr (G : Fin 2 → Cond → ℝ) (ψ : Cond → ℝ) (i : Fin 2) (b : Cond) : ENNReal :=
  ENNReal.ofReal |resid G ψ i b|

/-- The two-sided maximal function of `|r_i|` along `e_i`. -/
def Mx (G : Fin 2 → Cond → ℝ) (ψ : Cond → ℝ) (i : Fin 2) (b : Cond) : ENNReal :=
  maxAvgE (shiftC (unitVec i)) (fr G ψ i) b + maxAvgE (shiftC (-unitVec i)) (fr G ψ i) b

theorem ofReal_lineA_le (G : Fin 2 → Cond → ℝ) (ψ : Cond → ℝ) (N : ℕ) (a : Cond) :
    ENNReal.ofReal (lineA G ψ N a) ≤ ((N : ENNReal) + 1) * Mx G ψ 0 a := by
  unfold lineA
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _]
  exact sum_Icc_shift_le (fr G ψ 0) e₁ N a

theorem ofReal_lineB_le (G : Fin 2 → Cond → ℝ) (ψ : Cond → ℝ) (N : ℕ) (b : Cond) :
    ENNReal.ofReal (lineB G ψ N b) ≤ ((N : ENNReal) + 1) * Mx G ψ 1 b := by
  unfold lineB
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _]
  exact sum_Icc_shift_le (fr G ψ 1) e₂ N b

/-- `ofReal (L / n) ≤ 3 M` from `ofReal L ≤ (2n + 1) M`, for `n ≥ 1`. -/
theorem ofReal_div_le_three {L : ℝ} {M : ENNReal} {n : ℕ} (hn : 1 ≤ n)
    (h : ENNReal.ofReal L ≤ (((2 * n : ℕ) : ENNReal) + 1) * M) :
    ENNReal.ofReal (L / n) ≤ 3 * M := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [ENNReal.ofReal_div_of_pos hn0, ENNReal.ofReal_natCast,
    ENNReal.div_le_iff (by exact_mod_cast (by omega : n ≠ 0)) (ENNReal.natCast_ne_top n)]
  refine h.trans ?_
  have : ((2 * n : ℕ) : ENNReal) + 1 ≤ 3 * n := by
    have : ((2 * n + 1 : ℕ) : ENNReal) ≤ ((3 * n : ℕ) : ENNReal) := by
      exact_mod_cast (by omega : 2 * n + 1 ≤ 3 * n)
    simpa using this
  calc (((2 * n : ℕ) : ENNReal) + 1) * M ≤ (3 * n) * M := by gcongr
    _ = 3 * M * n := by ring

/-- `W = (M_1)²`. -/
def Wf (G : Fin 2 → Cond → ℝ) (ψ : Cond → ℝ) (b : Cond) : ENNReal := Mx G ψ 1 b ^ 2

/-- The bound `Z(a)` for `limsup_n Vavg / n²`, independent of `n`. -/
def Zf (G : Fin 2 → Cond → ℝ) (ψ : Cond → ℝ) (a : Cond) : ENNReal :=
  27 * Mx G ψ 0 a ^ 2 +
    27 * (maxAvgE (shiftC e₁) (Wf G ψ) a + maxAvgE (shiftC (-e₁)) (Wf G ψ) a)

theorem Vavg_div_le (G : Fin 2 → Cond → ℝ) {ψ : Cond → ℝ} {C : ℝ} (hC : ∀ a, |ψ a| ≤ C)
    (a : Cond) {n : ℕ} (hn : 1 ≤ n) :
    Vavg G a (2 * n) / (n : ℝ) ^ 2 ≤ 12 * C ^ 2 / (n : ℝ) ^ 2 +
      3 * (lineA G ψ (2 * n) a / n) ^ 2 + 3 * (2 * ((2 * n : ℕ) : ℝ) + 1)⁻¹ *
        ∑ t ∈ Finset.Icc (-((2 * n : ℕ) : ℤ)) (2 * n : ℕ),
          (lineB G ψ (2 * n) (shiftC (t • e₁) a) / n) ^ 2 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have h := div_le_div_of_nonneg_right (Vavg_le G hC a (2 * n)) hn0.le
  refine h.trans (le_of_eq ?_)
  simp only [div_pow, ← Finset.sum_div]
  field_simp

theorem inv_mul_mul_le {c d X : ENNReal} (hc0 : c ≠ 0) (hct : c ≠ ⊤) (hdc : d ≤ c) :
    c⁻¹ * (d * X) ≤ X := by
  rw [← mul_assoc]
  calc c⁻¹ * d * X ≤ c⁻¹ * c * X := by gcongr
    _ = X := by rw [ENNReal.inv_mul_cancel hc0 hct, one_mul]

theorem Vavg_ennreal (G : Fin 2 → Cond → ℝ) {ψ : Cond → ℝ} {C : ℝ} (hC : ∀ a, |ψ a| ≤ C)
    (a : Cond) {n : ℕ} (hn : 1 ≤ n) :
    ENNReal.ofReal (Vavg G a (2 * n) / (n : ℝ) ^ 2) ≤
      ENNReal.ofReal (12 * C ^ 2 / (n : ℝ) ^ 2) + Zf G ψ a := by
  set N := 2 * n with hN
  set A := lineA G ψ N a / n with hAdef
  set B : ℤ → ℝ := fun t => lineB G ψ N (shiftC (t • e₁) a) / n with hBdef
  have hA0 : 0 ≤ A := div_nonneg (lineA_nonneg _ _ _ _) (Nat.cast_nonneg n)
  have hB0 : ∀ t, 0 ≤ B t := fun t => div_nonneg (lineB_nonneg _ _ _ _) (Nat.cast_nonneg n)
  have hAn : ENNReal.ofReal A ≤ 3 * Mx G ψ 0 a := ofReal_div_le_three hn (ofReal_lineA_le _ _ _ _)
  have hBn : ∀ t, ENNReal.ofReal (B t) ≤ 3 * Mx G ψ 1 (shiftC (t • e₁) a) := fun t =>
    ofReal_div_le_three hn (ofReal_lineB_le _ _ _ _)
  have h1 := Vavg_div_le G hC a hn
  have hc : (0 : ℝ) < 2 * (N : ℝ) + 1 := by positivity
  have hcE : ENNReal.ofReal (2 * (N : ℝ) + 1) = 2 * (N : ENNReal) + 1 := by
    rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_mul (by norm_num)]; simp
  have e1 : ENNReal.ofReal (3 * A ^ 2) = 3 * ENNReal.ofReal A ^ 2 := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow hA0]; simp
  have e2 : ENNReal.ofReal (3 * (2 * (N : ℝ) + 1)⁻¹ * ∑ t ∈ Finset.Icc (-(N : ℤ)) N, B t ^ 2) =
      3 * (2 * (N : ENNReal) + 1)⁻¹ * ∑ t ∈ Finset.Icc (-(N : ℤ)) N, ENNReal.ofReal (B t) ^ 2 := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_inv_of_pos hc, hcE, ENNReal.ofReal_sum_of_nonneg fun t _ => sq_nonneg _]
    simp only [ENNReal.ofReal_pow (hB0 _), ENNReal.ofReal_ofNat]
  have hsum : ∑ t ∈ Finset.Icc (-(N : ℤ)) N, ENNReal.ofReal (B t) ^ 2 ≤
      9 * (((N : ENNReal) + 1) * (maxAvgE (shiftC e₁) (Wf G ψ) a +
        maxAvgE (shiftC (-e₁)) (Wf G ψ) a)) := by
    refine le_trans ?_ (mul_le_mul_right (sum_Icc_shift_le (Wf G ψ) e₁ N a) 9)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ => ?_
    calc ENNReal.ofReal (B t) ^ 2 ≤ (3 * Mx G ψ 1 (shiftC (t • e₁) a)) ^ 2 := by gcongr; exact hBn t
      _ = 9 * Wf G ψ (shiftC (t • e₁) a) := by rw [Wf]; ring
  calc ENNReal.ofReal (Vavg G a (2 * n) / (n : ℝ) ^ 2)
      ≤ ENNReal.ofReal (12 * C ^ 2 / (n : ℝ) ^ 2 + 3 * A ^ 2 +
          3 * (2 * (N : ℝ) + 1)⁻¹ * ∑ t ∈ Finset.Icc (-(N : ℤ)) N, B t ^ 2) :=
        ENNReal.ofReal_le_ofReal h1
    _ = ENNReal.ofReal (12 * C ^ 2 / (n : ℝ) ^ 2) + 3 * ENNReal.ofReal A ^ 2 +
          3 * (2 * (N : ENNReal) + 1)⁻¹ *
            ∑ t ∈ Finset.Icc (-(N : ℤ)) N, ENNReal.ofReal (B t) ^ 2 := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity), e1, e2]
    _ ≤ ENNReal.ofReal (12 * C ^ 2 / (n : ℝ) ^ 2) + 3 * (3 * Mx G ψ 0 a) ^ 2 +
          3 * (2 * (N : ENNReal) + 1)⁻¹ * (9 * (((N : ENNReal) + 1) *
            (maxAvgE (shiftC e₁) (Wf G ψ) a + maxAvgE (shiftC (-e₁)) (Wf G ψ) a))) := by
        gcongr
    _ ≤ ENNReal.ofReal (12 * C ^ 2 / (n : ℝ) ^ 2) + Zf G ψ a := by
        rw [Zf, ← add_assoc]
        refine add_le_add (add_le_add_right (le_of_eq (by ring)) _) ?_
        have hle : (N : ENNReal) + 1 ≤ 2 * (N : ENNReal) + 1 := by
          gcongr; exact le_mul_of_one_le_left (zero_le) (by norm_num)
        calc 3 * (2 * (N : ENNReal) + 1)⁻¹ * (9 * (((N : ENNReal) + 1) *
              (maxAvgE (shiftC e₁) (Wf G ψ) a + maxAvgE (shiftC (-e₁)) (Wf G ψ) a)))
            = 27 * ((2 * (N : ENNReal) + 1)⁻¹ * (((N : ENNReal) + 1) *
              (maxAvgE (shiftC e₁) (Wf G ψ) a + maxAvgE (shiftC (-e₁)) (Wf G ψ) a))) := by ring
          _ ≤ _ := by
            gcongr
            exact inv_mul_mul_le (by positivity)
              (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by simp) (by simp), by simp⟩) hle

end Correctors

namespace Correctors

theorem ennreal_add_sq_le (a b : ENNReal) : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  rcases eq_or_ne a ⊤ with rfl | ha
  · simp
  rcases eq_or_ne b ⊤ with rfl | hb
  · simp
  lift a to NNReal using ha
  lift b to NNReal using hb
  exact_mod_cast add_sq_le (a := a) (b := b)

theorem measurable_maxAvgE {T : Cond → Cond} (hT : Measurable T) {f : Cond → ENNReal}
    (hf : Measurable f) : Measurable (maxAvgE T f) := by
  unfold maxAvgE
  exact Measurable.iSup fun k => (Finset.measurable_sum _ fun s _ =>
    hf.comp (hT.iterate s)).div_const _

theorem measurable_fr {G : Fin 2 → Cond → ℝ} (hG : ∀ i, Measurable (G i)) {ψ : Cond → ℝ}
    (hψ : Measurable ψ) (i : Fin 2) : Measurable (fr G ψ i) := by
  unfold fr resid
  exact (((hG i).sub ((measurable_gradF hψ).comp (measurable_id.prodMk measurable_const))).abs
    ).ennreal_ofReal

theorem measurable_Mx {G : Fin 2 → Cond → ℝ} (hG : ∀ i, Measurable (G i)) {ψ : Cond → ℝ}
    (hψ : Measurable ψ) (i : Fin 2) : Measurable (Mx G ψ i) :=
  (measurable_maxAvgE (measurable_shiftC _) (measurable_fr hG hψ i)).add
    (measurable_maxAvgE (measurable_shiftC _) (measurable_fr hG hψ i))

variable {ν : Measure Cond} [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure ν] in
theorem lintegral_fr_sq {G : Fin 2 → Cond → ℝ} {ψ : Cond → ℝ} {i : Fin 2}
    (hi : Integrable (fun a => resid G ψ i a ^ 2) ν) :
    ∫⁻ b, fr G ψ i b ^ 2 ∂ν = ENNReal.ofReal (∫ a, resid G ψ i a ^ 2 ∂ν) := by
  rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun a => sq_nonneg _)]
  refine lintegral_congr fun b => ?_
  rw [fr, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

/-- `∫ (M_i)² ≤ 16 ∫ r_i²`, by the strong `(2,2)` maximal inequality along `±e_i`. -/
theorem lintegral_Mx_sq (hν : ∀ z, ν.map (shiftC z) = ν) {G : Fin 2 → Cond → ℝ}
    (hG : ∀ i, Measurable (G i)) {ψ : Cond → ℝ} (hψ : Measurable ψ) (i : Fin 2) :
    ∫⁻ b, Mx G ψ i b ^ 2 ∂ν ≤ 16 * ∫⁻ b, fr G ψ i b ^ 2 ∂ν := by
  have hp := maximal_strong (T := shiftC (unitVec i)) ⟨measurable_shiftC _, hν _⟩
    (measurable_fr hG hψ i)
  have hm := maximal_strong (T := shiftC (-unitVec i)) ⟨measurable_shiftC _, hν _⟩
    (measurable_fr hG hψ i)
  calc ∫⁻ b, Mx G ψ i b ^ 2 ∂ν
      ≤ ∫⁻ b, 2 * (maxAvgE (shiftC (unitVec i)) (fr G ψ i) b ^ 2 +
          maxAvgE (shiftC (-unitVec i)) (fr G ψ i) b ^ 2) ∂ν :=
        lintegral_mono fun b => ennreal_add_sq_le _ _
    _ = 2 * (∫⁻ b, maxAvgE (shiftC (unitVec i)) (fr G ψ i) b ^ 2 ∂ν +
          ∫⁻ b, maxAvgE (shiftC (-unitVec i)) (fr G ψ i) b ^ 2 ∂ν) := by
        rw [lintegral_const_mul' _ _ (by norm_num), lintegral_add_left
          ((measurable_maxAvgE (measurable_shiftC _) (measurable_fr hG hψ i)).pow_const 2)]
    _ ≤ 2 * (4 * ∫⁻ b, fr G ψ i b ^ 2 ∂ν + 4 * ∫⁻ b, fr G ψ i b ^ 2 ∂ν) := by gcongr
    _ = 16 * ∫⁻ b, fr G ψ i b ^ 2 ∂ν := by ring

/-- `ν{μ ≤ M_T W} ≤ ∫ W / (μ/2)`, from the weak `(1,1)` maximal inequality. -/
theorem meas_le_maxAvgE {T : Cond → Cond} (hT : MeasurePreserving T ν ν) {W : Cond → ENNReal}
    (hW : Measurable W) {μ : ENNReal} (hμ0 : μ ≠ 0) (hμt : μ ≠ ⊤) :
    ν {a | μ ≤ maxAvgE T W a} ≤ (∫⁻ b, W b ∂ν) / (μ / 2) := by
  have hsub : {a | μ ≤ maxAvgE T W a} ⊆
      {x | ∃ k : ℕ, ((k : ENNReal) + 1) * (μ / 2) < ∑ s ∈ Finset.range (k + 1), W (T^[s] x)} := by
    intro a ha
    have hlt : μ / 2 < maxAvgE T W a := lt_of_lt_of_le (ENNReal.half_lt_self hμ0 hμt) ha
    unfold maxAvgE at hlt
    rw [lt_iSup_iff] at hlt
    obtain ⟨k, hk⟩ := hlt
    refine ⟨k, ?_⟩
    rw [ENNReal.lt_div_iff_mul_lt (Or.inl (by positivity)) (Or.inl (by simp))] at hk
    rwa [mul_comm]
  have hw := maximal_weak hT hW (μ / 2)
  have h2 : μ / 2 ≠ 0 := by simp [hμ0]
  have h3 : μ / 2 ≠ ⊤ := ENNReal.div_ne_top hμt (by norm_num)
  refine (measure_mono hsub).trans ?_
  rw [ENNReal.le_div_iff_mul_le (Or.inl h2) (Or.inl h3), mul_comm]
  exact hw

/-- The probability that `Z ≥ c` is at most `K_c (∫ r_0² + ∫ r_1²)`. -/
theorem meas_Zf_le (hν : ∀ z, ν.map (shiftC z) = ν) {G : Fin 2 → Cond → ℝ}
    (hG : ∀ i, Measurable (G i)) {ψ : Cond → ℝ} (hψ : Measurable ψ) {c : ENNReal} (hc0 : c ≠ 0)
    (hct : c ≠ ⊤) :
    ν {a | c ≤ Zf G ψ a} ≤ (432 * (c / 3)⁻¹ + 32 * (c / 81 / 2)⁻¹) *
      (∫⁻ b, fr G ψ 0 b ^ 2 ∂ν + ∫⁻ b, fr G ψ 1 b ^ 2 ∂ν) := by
  set X := fun a => Mx G ψ 0 a ^ 2
  set Y₁ := maxAvgE (shiftC e₁) (Wf G ψ)
  set Y₂ := maxAvgE (shiftC (-e₁)) (Wf G ψ)
  have hX : Measurable X := (measurable_Mx hG hψ 0).pow_const 2
  have hW : Measurable (Wf G ψ) := (measurable_Mx hG hψ 1).pow_const 2
  have hsub : {a | c ≤ Zf G ψ a} ⊆ {a | c / 3 ≤ 27 * X a} ∪ {a | c / 81 ≤ Y₁ a} ∪
      {a | c / 81 ≤ Y₂ a} := by
    intro a ha
    by_contra hcon
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_le] at hcon
    obtain ⟨⟨h1, h2⟩, h3⟩ := hcon
    have h2' : 27 * Y₁ a < c / 3 := by
      rw [ENNReal.lt_div_iff_mul_lt (Or.inl (by norm_num)) (Or.inl (by norm_num))] at h2 ⊢
      calc 27 * Y₁ a * 3 = Y₁ a * 81 := by ring
        _ < c := h2
    have h3' : 27 * Y₂ a < c / 3 := by
      rw [ENNReal.lt_div_iff_mul_lt (Or.inl (by norm_num)) (Or.inl (by norm_num))] at h3 ⊢
      calc 27 * Y₂ a * 3 = Y₂ a * 81 := by ring
        _ < c := h3
    have : Zf G ψ a < c := by
      calc Zf G ψ a = 27 * X a + 27 * Y₁ a + 27 * Y₂ a := by simp only [Zf, X, Y₁, Y₂]; ring
        _ < c / 3 + c / 3 + c / 3 := ENNReal.add_lt_add (ENNReal.add_lt_add h1 h2') h3'
        _ = c := ENNReal.add_thirds c
    exact absurd ha (not_le.2 this)
  set D₀ := ∫⁻ b, fr G ψ 0 b ^ 2 ∂ν
  set D₁ := ∫⁻ b, fr G ψ 1 b ^ 2 ∂ν
  have hc3 : c / 3 ≠ 0 := by simp [ENNReal.div_eq_zero_iff, hc0]
  have hc3t : c / 3 ≠ ⊤ := ENNReal.div_ne_top hct (by norm_num)
  have hc81 : c / 81 ≠ 0 := by simp [ENNReal.div_eq_zero_iff, hc0]
  have hc81t : c / 81 ≠ ⊤ := ENNReal.div_ne_top hct (by norm_num)
  have hmX : ν {a | c / 3 ≤ 27 * X a} ≤ (∫⁻ a, 27 * X a ∂ν) / (c / 3) :=
    meas_ge_le_lintegral_div (hX.const_mul 27).aemeasurable hc3 hc3t
  have hmY1 := meas_le_maxAvgE (ν := ν) ⟨measurable_shiftC e₁, hν e₁⟩ hW hc81 hc81t
  have hmY2 := meas_le_maxAvgE (ν := ν) ⟨measurable_shiftC (-e₁), hν (-e₁)⟩ hW hc81 hc81t
  have hIX : ∫⁻ a, 27 * X a ∂ν ≤ 432 * D₀ := by
    rw [lintegral_const_mul _ hX]
    calc 27 * ∫⁻ a, X a ∂ν ≤ 27 * (16 * D₀) := by gcongr; exact lintegral_Mx_sq hν hG hψ 0
      _ = 432 * D₀ := by ring
  have hIW : ∫⁻ b, Wf G ψ b ∂ν ≤ 16 * D₁ := lintegral_Mx_sq hν hG hψ 1
  calc ν {a | c ≤ Zf G ψ a}
      ≤ ν ({a | c / 3 ≤ 27 * X a} ∪ {a | c / 81 ≤ Y₁ a} ∪ {a | c / 81 ≤ Y₂ a}) :=
        measure_mono hsub
    _ ≤ ν {a | c / 3 ≤ 27 * X a} + ν {a | c / 81 ≤ Y₁ a} + ν {a | c / 81 ≤ Y₂ a} :=
        (measure_union_le _ _).trans (by gcongr; exact measure_union_le _ _)
    _ ≤ 432 * D₀ / (c / 3) + 16 * D₁ / (c / 81 / 2) + 16 * D₁ / (c / 81 / 2) := by
        gcongr
        · exact hmX.trans (by gcongr)
        · exact hmY1.trans (by gcongr)
        · exact hmY2.trans (by gcongr)
    _ = 432 * (c / 3)⁻¹ * D₀ + 32 * (c / 81 / 2)⁻¹ * D₁ := by
        simp only [div_eq_mul_inv]; ring
    _ ≤ 432 * (c / 3)⁻¹ * (D₀ + D₁) + 32 * (c / 81 / 2)⁻¹ * (D₀ + D₁) := by
        gcongr
        · exact le_self_add
        · exact le_add_self
    _ = _ := by ring

end Correctors

namespace Correctors

variable {ν : Measure Cond} [IsProbabilityMeasure ν]

theorem Vavg_nonneg (G : Fin 2 → Cond → ℝ) (a : Cond) (N : ℕ) : 0 ≤ Vavg G a N := by
  unfold Vavg; positivity

/-- For each `λ > 0`, almost surely `Vavg/n² ≤ λ` for all large `n`. -/
theorem sublin_level (hν : ∀ z, ν.map (shiftC z) = ν) {G : Fin 2 → Cond → ℝ}
    (hG : ∀ i, Measurable (G i))
    (happrox : ∀ δ : ℝ, 0 < δ → ∃ ψ, IsBdd ψ ∧ ∀ i, Integrable (fun a => resid G ψ i a ^ 2) ν ∧
      ∫ a, resid G ψ i a ^ 2 ∂ν ≤ δ) {l : ℝ} (hl : 0 < l) :
    ν {a | ¬ ∀ᶠ n : ℕ in atTop, Vavg G a (2 * n) / (n : ℝ) ^ 2 ≤ l} = 0 := by
  set c := ENNReal.ofReal (l / 2) with hc
  have hc0 : c ≠ 0 := by simp [hc]; linarith
  have hct : c ≠ ⊤ := ENNReal.ofReal_ne_top
  set K := 432 * (c / 3)⁻¹ + 32 * (c / 81 / 2)⁻¹ with hK
  have hKt : K ≠ ⊤ := by
    have h1 : c / 3 ≠ 0 := by simp [ENNReal.div_eq_zero_iff, hc0]
    have h2 : c / 81 / 2 ≠ 0 := by simp [ENNReal.div_eq_zero_iff, hc0]
    exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by norm_num) (ENNReal.inv_ne_top.2 h1),
      ENNReal.mul_ne_top (by norm_num) (ENNReal.inv_ne_top.2 h2)⟩
  have hbound : ∀ δ : ℝ, 0 < δ →
      ν {a | ¬ ∀ᶠ n : ℕ in atTop, Vavg G a (2 * n) / (n : ℝ) ^ 2 ≤ l} ≤
        K * (2 * ENNReal.ofReal δ) := by
    intro δ hδ
    obtain ⟨ψ, ⟨hψm, C, hC⟩, hr⟩ := happrox δ hδ
    have hsub : {a | ¬ ∀ᶠ n : ℕ in atTop, Vavg G a (2 * n) / (n : ℝ) ^ 2 ≤ l} ⊆
        {a | c ≤ Zf G ψ a} := by
      intro a ha
      by_contra hZ
      replace hZ : Zf G ψ a < c := not_le.1 hZ
      apply ha
      have hlim : Tendsto (fun n : ℕ => 12 * C ^ 2 / (n : ℝ) ^ 2) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_pow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop)
      filter_upwards [hlim.eventually (ge_mem_nhds (half_pos hl)), eventually_ge_atTop 1]
        with n hn hn1
      have h1 := Vavg_ennreal G hC a hn1
      have h2 : ENNReal.ofReal (12 * C ^ 2 / (n : ℝ) ^ 2) ≤ c := ENNReal.ofReal_le_ofReal hn
      have h3 : ENNReal.ofReal (Vavg G a (2 * n) / (n : ℝ) ^ 2) < ENNReal.ofReal l := by
        calc _ ≤ ENNReal.ofReal (12 * C ^ 2 / (n : ℝ) ^ 2) + Zf G ψ a := h1
          _ ≤ c + Zf G ψ a := by gcongr
          _ < c + c := ENNReal.add_lt_add_left hct hZ
          _ = ENNReal.ofReal l := by
              rw [hc, ← ENNReal.ofReal_add (by linarith) (by linarith)]; congr 1; ring
      exact ((ENNReal.ofReal_lt_ofReal_iff hl).1 h3).le
    refine (measure_mono hsub).trans ((meas_Zf_le hν hG hψm hc0 hct).trans ?_)
    gcongr
    rw [two_mul]
    gcongr
    · rw [lintegral_fr_sq (hr 0).1]; exact ENNReal.ofReal_le_ofReal (hr 0).2
    · rw [lintegral_fr_sq (hr 1).1]; exact ENNReal.ofReal_le_ofReal (hr 1).2
  have hT : Tendsto (fun j : ℕ => K * (2 * ENNReal.ofReal (1 / ((j : ℝ) + 1)))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun j : ℕ => ENNReal.ofReal (1 / ((j : ℝ) + 1))) atTop (𝓝 0) := by
      have := ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat)
      simpa using this
    have := ENNReal.Tendsto.const_mul (a := K)
      (ENNReal.Tendsto.const_mul (a := 2) h0 (Or.inr (by norm_num))) (Or.inr hKt)
    simpa using this
  exact le_antisymm (ge_of_tendsto' hT fun j => hbound _ (by positivity)) bot_le

/-- **Sublinearity of the corrector** in mean square: `|Q_{2n}|⁻¹ Σ_{Q_{2n}} χ² / n² → 0`
almost surely, for a field approximable by gradients of bounded functions. -/
theorem sublin_main (hν : ∀ z, ν.map (shiftC z) = ν) {G : Fin 2 → Cond → ℝ}
    (hG : ∀ i, Measurable (G i))
    (happrox : ∀ δ : ℝ, 0 < δ → ∃ ψ, IsBdd ψ ∧ ∀ i, Integrable (fun a => resid G ψ i a ^ 2) ν ∧
      ∫ a, resid G ψ i a ^ 2 ∂ν ≤ δ) :
    ∀ᵐ a ∂ν, Tendsto (fun n : ℕ => Vavg G a (2 * n) / (n : ℝ) ^ 2) atTop (𝓝 0) := by
  have h : ∀ j : ℕ, ∀ᵐ a ∂ν, ∀ᶠ n : ℕ in atTop,
      Vavg G a (2 * n) / (n : ℝ) ^ 2 ≤ 1 / ((j : ℝ) + 1) := fun j =>
    ae_iff.2 (sublin_level hν hG happrox (by positivity))
  filter_upwards [ae_all_iff.2 h] with a ha
  rw [tendsto_order]
  refine ⟨fun ε hε => Eventually.of_forall fun n =>
    lt_of_lt_of_le hε (div_nonneg (Vavg_nonneg _ _ _) (sq_nonneg _)), fun ε hε => ?_⟩
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
  filter_upwards [ha j] with n hn
  exact lt_of_le_of_lt hn hj

end Correctors

namespace Correctors

theorem measurable_psum {α : Type*} [MeasurableSpace α] {F : α → ℤ → ℝ}
    (hF : ∀ t, Measurable fun a => F a t) (m : ℤ) : Measurable fun a => psum (F a) m := by
  unfold psum
  exact (Finset.measurable_sum _ fun t _ => hF t).sub (Finset.measurable_sum _ fun t _ => hF t)

theorem measurable_pathInt {α : Type*} [MeasurableSpace α] {F : α → Pt 2 → Fin 2 → ℝ}
    (hF : ∀ y i, Measurable fun a => F a y i) (x : Pt 2) :
    Measurable fun a => pathInt (F a) x := by
  unfold pathInt
  exact (measurable_psum (fun t => hF _ 0) _).add (measurable_psum (fun s => hF _ 1) _)

variable {Λ : ℝ} {ν : Measure Cond} [IsProbabilityMeasure ν]

theorem measurable_PhiC (x : Pt 2) (k : Fin 2) : Measurable fun a => PhiC Λ ν a x k :=
  measurable_const.add (measurable_pathInt (fun y i => (measurable_cg k i).comp
    (measurable_shiftC y)) x)

theorem measurable_Gfun : Measurable (Gfun Λ ν) :=
  measurable_pi_iff.2 fun x => measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun k =>
    measurable_const.add ((measurable_cg k i).comp (measurable_shiftC x))

theorem measurableSet_condBounds (Λ : ℝ) : MeasurableSet {a : Cond | CondBounds Λ a} := by
  have : {a : Cond | CondBounds Λ a} =
      ⋂ x : Pt 2, ⋂ j : Fin 2, ({a : Cond | Λ⁻¹ ≤ a x j} ∩ {a | a x j ≤ Λ}) := by
    ext a; simp [CondBounds]
  rw [this]
  refine MeasurableSet.iInter fun x => MeasurableSet.iInter fun j => ?_
  have hm : Measurable fun a : Cond => a x j := by fun_prop
  exact (measurableSet_le measurable_const hm).inter (measurableSet_le hm measurable_const)

/-- Variance is at most the second moment. -/
theorem sum_sq_sub_avg_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ∑ x ∈ s, (f x - (s.card : ℝ)⁻¹ * ∑ y ∈ s, f y) ^ 2 ≤ ∑ x ∈ s, f x ^ 2 := by
  obtain ⟨m, hm⟩ : ∃ m, m = (s.card : ℝ)⁻¹ * ∑ y ∈ s, f y := ⟨_, rfl⟩
  rw [← hm]
  rcases Nat.eq_zero_or_pos s.card with h | h
  · rw [Finset.card_eq_zero.1 h]; simp
  have hc : (s.card : ℝ) ≠ 0 := by exact_mod_cast h.ne'
  have hsum : ∑ y ∈ s, f y = s.card * m := by
    rw [hm, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  have : ∑ x ∈ s, (f x - m) ^ 2 = ∑ x ∈ s, f x ^ 2 - s.card * m ^ 2 := by
    have e : ∀ x, (f x - m) ^ 2 = f x ^ 2 - 2 * m * f x + m ^ 2 := fun x => by ring
    rw [Finset.sum_congr rfl (fun x _ => e x), Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hsum, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [this]
  have : 0 ≤ (s.card : ℝ) * m ^ 2 := mul_nonneg (Nat.cast_nonneg _) (sq_nonneg m)
  linarith

theorem corrRms_sq_le (Φ : Pt 2 → Fin 2 → ℝ) (n : ℕ) :
    corrRms Φ n ^ 2 ≤ ∑ k, ((cube 2 (2 * n)).card : ℝ)⁻¹ *
      ∑ x ∈ cube 2 (2 * n), (Φ x k - (x k : ℝ)) ^ 2 := by
  have hnn : 0 ≤ ((cube 2 (2 * n)).card : ℝ)⁻¹ * ∑ x ∈ cube 2 (2 * n),
      ∑ k, (Φ x k - (x k : ℝ) - corrAvg Φ n k) ^ 2 := by positivity
  rw [corrRms, Real.sq_sqrt hnn, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact sum_sq_sub_avg_le (cube 2 (2 * n)) fun x => Φ x k - (x k : ℝ)

theorem tendsto_corrRms {Φ : Pt 2 → Fin 2 → ℝ} {V : Fin 2 → ℕ → ℝ}
    (hV : ∀ n, corrRms Φ n ^ 2 ≤ ∑ k, V k n)
    (hT : ∀ k, Tendsto (fun n : ℕ => V k n / (n : ℝ) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => corrRms Φ n / n) atTop (𝓝 0) := by
  have hS : Tendsto (fun n : ℕ => Real.sqrt (∑ k, V k n / (n : ℝ) ^ 2)) atTop (𝓝 0) := by
    have := (tendsto_finsetSum Finset.univ fun k _ => hT k).sqrt
    simpa using this
  refine squeeze_zero (fun n => div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg n))
    (fun n => ?_) hS
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn1 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (n : ℝ) ^ 2 := pow_pos hn1 2
  refine Real.le_sqrt_of_sq_le ?_
  rw [div_pow, ← Finset.sum_div]
  exact div_le_div_of_nonneg_right (hV n) hn0.le

/-- **(1.124)** on the space of conductances: the root-mean-square of `Φ(x) - x - a_n` over
`Q_{2n}` is `o(n)` almost surely. -/
theorem sublin_PhiC (hΛ : 1 ≤ Λ) (hν : ∀ z, ν.map (shiftC z) = ν) :
    ∀ᵐ a ∂ν, Tendsto (fun n : ℕ => corrRms (PhiC Λ ν a) n / n) atTop (𝓝 0) := by
  have hk : ∀ k, ∀ᵐ a ∂ν, Tendsto (fun n : ℕ =>
      Vavg (fun i => cg Λ ν k i) a (2 * n) / (n : ℝ) ^ 2) atTop (𝓝 0) := by
    intro k
    refine sublin_main hν (fun i => measurable_cg k i) fun δ hδ => ?_
    have hΛ0 : 0 < Λ := by linarith
    obtain ⟨ψ, hψ, h⟩ := corrL_approx (Λ := Λ) (ν := ν) hΛ k
      (ε := Real.sqrt (δ / Λ)) (Real.sqrt_pos.2 (by positivity))
    refine ⟨ψ, hψ, fun i => ⟨(h i).1, (h i).2.trans (le_of_eq ?_)⟩⟩
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  filter_upwards [ae_all_iff.2 hk] with a ha
  refine tendsto_corrRms (V := fun k n => Vavg (fun i => cg Λ ν k i) a (2 * n))
    (fun n => ?_) ha
  refine (corrRms_sq_le _ n).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Vavg, PhiC, add_sub_cancel_left]

end Correctors

open Correctors in
/-- **The harmonic coordinates**: the discrete analogue of Armstrong–Kuusi, Proposition 1.14 (whose
variational proof uses only stationarity) and (1.124). For a jointly stationary pair `(c, h)` with
`Λ⁻¹ ≤ c ≤ Λ` there is a random map `Φ : ℤ² → ℝ²` with `Φ(0) = 0` whose coordinates are
`c`-harmonic, whose increments `Φ(x + e_i) - Φ(x)` are stationary jointly with `(c, h)`, and such
that almost surely the root-mean-square of `Φ(x) - x - a_n` over `Q_{2n}` is `o(n)`, where `a_n` is
the average of the corrector `Φ(x) - x` over `Q_{2n}`. -/
theorem corrector {Λ : ℝ} (hΛ : 1 ≤ Λ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (c : Ω → Pt 2 → Fin 2 → ℝ) (hcm : ∀ x j, Measurable fun ω => c ω x j)
    (h : Ω → Pt 2 → ℝ) (hmeas : ∀ x, Measurable fun ω => h ω x)
    (hjoint : ∀ z : Pt 2, P.map (fun ω => (shiftC z (c ω), shiftF z (h ω))) =
      P.map (fun ω => (c ω, h ω)))
    (hbd : ∀ᵐ ω ∂P, CondBounds Λ (c ω)) :
    ∃ Φ : Ω → Pt 2 → Fin 2 → ℝ, (∀ x k, Measurable fun ω => Φ ω x k) ∧ (∀ ω, Φ ω 0 = 0) ∧
      (∀ᵐ ω ∂P, ∀ k, CHarmonic (c ω) (fun x => Φ ω x k)) ∧
      (∀ z : Pt 2, P.map (fun ω => (shiftC z (c ω), shiftF z (h ω), shiftI z (incrField (Φ ω)))) =
        P.map (fun ω => (c ω, h ω, incrField (Φ ω)))) ∧
      ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => corrRms (Φ ω) n / n) atTop (nhds 0) := by
  have hcmeas : Measurable c := measurable_pi_iff.2 fun x => measurable_pi_iff.2 fun j => hcm x j
  have hhmeas : Measurable h := measurable_pi_iff.2 hmeas
  have hpair : Measurable fun ω => (c ω, h ω) := hcmeas.prodMk hhmeas
  have hspair : ∀ z, Measurable fun ω => (shiftC z (c ω), shiftF z (h ω)) := fun z =>
    ((measurable_shiftC z).comp hcmeas).prodMk ((measurable_shiftF z).comp hhmeas)
  set ν : Measure Cond := P.map c with hνdef
  haveI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hcmeas.aemeasurable
  have hν : ∀ z, ν.map (shiftC z) = ν := by
    intro z
    have := congrArg (fun μ => μ.map Prod.fst) (hjoint z)
    rw [Measure.map_map measurable_fst (hspair z), Measure.map_map measurable_fst hpair] at this
    rw [hνdef, Measure.map_map (measurable_shiftC z) hcmeas]
    exact this
  have hbdν : ∀ᵐ a ∂ν, CondBounds Λ a :=
    (ae_map_iff hcmeas.aemeasurable (measurableSet_condBounds Λ)).2 hbd
  have hgoodP : ∀ᵐ ω ∂P, Good Λ ν (c ω) :=
    ae_of_ae_map hcmeas.aemeasurable (ae_good hΛ hν hbdν)
  have hsubP := ae_of_ae_map hcmeas.aemeasurable (sublin_PhiC hΛ hν)
  refine ⟨fun ω => PhiC Λ ν (c ω), fun x k => (measurable_PhiC x k).comp hcmeas,
    fun ω => PhiC_zero _, ?_, ?_, hsubP⟩
  · filter_upwards [hgoodP] with ω hω k
    exact harmonic_PhiC hω k
  · intro z
    have hG : Measurable fun q : Cond × (Pt 2 → ℝ) => (q.1, q.2, Gfun Λ ν q.1) :=
      measurable_fst.prodMk (measurable_snd.prodMk (measurable_Gfun.comp measurable_fst))
    have hincr : (fun ω => incrField (PhiC Λ ν (c ω))) =ᵐ[P] fun ω => Gfun Λ ν (c ω) := by
      filter_upwards [hgoodP] with ω hω
      exact incrField_PhiC hω
    calc P.map (fun ω => (shiftC z (c ω), shiftF z (h ω),
          shiftI z (incrField (PhiC Λ ν (c ω)))))
        = P.map (fun ω => (shiftC z (c ω), shiftF z (h ω), Gfun Λ ν (shiftC z (c ω)))) := by
          refine Measure.map_congr ?_
          filter_upwards [hincr] with ω hω
          rw [hω, Gfun_shift]
      _ = (P.map fun ω => (shiftC z (c ω), shiftF z (h ω))).map
            fun q => (q.1, q.2, Gfun Λ ν q.1) := by
          rw [Measure.map_map hG (hspair z)]; rfl
      _ = (P.map fun ω => (c ω, h ω)).map fun q => (q.1, q.2, Gfun Λ ν q.1) := by
          rw [hjoint z]
      _ = P.map (fun ω => (c ω, h ω, Gfun Λ ν (c ω))) := by
          rw [Measure.map_map hG hpair]; rfl
      _ = _ := by
          refine Measure.map_congr ?_
          filter_upwards [hincr] with ω hω
          rw [hω]


/-! ### The upgrade from `L²` to `L^∞` sublinearity (helpers) -/

namespace Correctors

theorem mem_boxAt {d n : ℕ} {x₀ y : Pt d} : y ∈ boxAt x₀ n ↔ ‖y - x₀‖ ≤ (n : ℝ) := by
  rw [← mem_cube_iff_norm]
  simp only [boxAt, Finset.mem_image]
  constructor
  · rintro ⟨z, hz, rfl⟩; simpa using hz
  · intro h; exact ⟨y - x₀, h, by abel⟩

theorem card_boxAt {d n : ℕ} (x₀ : Pt d) : (boxAt x₀ n).card = (cube d n).card :=
  Finset.card_image_of_injective _ (add_right_injective x₀)

theorem norm_le_of_mem_boxAt {d n : ℕ} {x₀ y : Pt d} (h : y ∈ boxAt x₀ n) :
    ‖y‖ ≤ ‖x₀‖ + n := by
  have := mem_boxAt.1 h
  calc ‖y‖ = ‖x₀ + (y - x₀)‖ := by rw [add_sub_cancel]
    _ ≤ ‖x₀‖ + ‖y - x₀‖ := norm_add_le _ _
    _ ≤ ‖x₀‖ + n := by linarith

theorem boxAt_subset_cube {d m M : ℕ} {x₀ : Pt d} {r : ℝ} (hx : ‖x₀‖ ≤ r)
    (h : r + m ≤ M) : boxAt x₀ m ⊆ cube d M := by
  intro y hy
  rw [mem_cube_iff_norm]
  have := norm_le_of_mem_boxAt hy
  linarith

theorem linfNorm_le {d : ℕ} {Q : Finset (Pt d)} {f : Pt d → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ y ∈ Q, |f y| ≤ B) : linfNorm Q f ≤ B := by
  unfold linfNorm
  have : (Q.sup fun x => ‖f x‖₊) ≤ B.toNNReal := Finset.sup_le fun y hy => by
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal B hB, Real.norm_eq_abs]; exact h y hy
  calc _ ≤ ((B.toNNReal : NNReal) : ℝ) := NNReal.coe_le_coe.mpr this
    _ = B := Real.coe_toNNReal B hB

theorem condLap_sub_const {d : ℕ} (c : Pt d → Fin d → ℝ) (u : Pt d → ℝ) (b : ℝ) (x : Pt d) :
    condLap c (fun y => u y - b) x = condLap c u x := by
  unfold condLap
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem abs_coord_le {x : Pt 2} {r : ℝ} (h : ‖x‖ ≤ r) (k : Fin 2) : |(x k : ℝ)| ≤ r := by
  have := norm_le_pi_norm x k
  rw [Int.norm_eq_abs] at this
  exact_mod_cast (this.trans h)

/-- The sum of `(Φ_k - a_k)²` over `Q_{2n}` is at most `10 n² |Q_{2n}|` when the
root-mean-square `R` of `Φ - x - a` there is at most `n`. -/
theorem sum_sq_shift_le (Φ : Pt 2 → Fin 2 → ℝ) (a : Fin 2 → ℝ) (n : ℕ) (R : ℝ)
    (hsum : ∑ y ∈ cube 2 (2 * n), ∑ j, (Φ y j - (y j : ℝ) - a j) ^ 2 =
      (cube 2 (2 * n)).card * R ^ 2) (hR0 : 0 ≤ R) (hR1 : R ≤ n) (k : Fin 2) :
    ∑ z ∈ cube 2 (2 * n), |Φ z k - a k| ^ 2 ≤ 10 * (n : ℝ) ^ 2 * (cube 2 (2 * n)).card := by
  have hpt : ∀ z ∈ cube 2 (2 * n), |Φ z k - a k| ^ 2 ≤
      2 * ∑ j, (Φ z j - (z j : ℝ) - a j) ^ 2 + 8 * (n : ℝ) ^ 2 := by
    intro z hz
    have hzn : ‖z‖ ≤ 2 * (n : ℝ) := by
      have := mem_cube_iff_norm.1 hz; push_cast at this; exact this
    have hzk := abs_coord_le hzn k
    have hzk2 : (z k : ℝ) ^ 2 ≤ 4 * (n : ℝ) ^ 2 := by
      have := sq_le_sq' (abs_le.1 hzk).1 (abs_le.1 hzk).2; nlinarith
    have hψk : (Φ z k - (z k : ℝ) - a k) ^ 2 ≤ ∑ j, (Φ z j - (z j : ℝ) - a j) ^ 2 :=
      Finset.single_le_sum (f := fun j => (Φ z j - (z j : ℝ) - a j) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
    have : Φ z k - a k = (Φ z k - (z k : ℝ) - a k) + z k := by ring
    rw [sq_abs, this]
    nlinarith [sq_nonneg ((Φ z k - (z k : ℝ) - a k) - z k)]
  calc ∑ z ∈ cube 2 (2 * n), |Φ z k - a k| ^ 2
      ≤ ∑ z ∈ cube 2 (2 * n), (2 * ∑ j, (Φ z j - (z j : ℝ) - a j) ^ 2 + 8 * (n : ℝ) ^ 2) :=
        Finset.sum_le_sum hpt
    _ = 2 * ((cube 2 (2 * n)).card * R ^ 2) + 8 * (n : ℝ) ^ 2 * (cube 2 (2 * n)).card := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum, Finset.sum_const, nsmul_eq_mul]
        ring
    _ ≤ 10 * (n : ℝ) ^ 2 * (cube 2 (2 * n)).card := by
        have : R ^ 2 ≤ (n : ℝ) ^ 2 := by nlinarith
        have : (0 : ℝ) ≤ (cube 2 (2 * n)).card := by positivity
        nlinarith

/-- Claim A of the upgrade: the `L^∞` bound `|Φ_k - a_k| ≤ C₅ √810 n` on `Q_{n + 2ρ}`, from the
local maximum bound of Delmotte, Proposition 5.3, on boxes of radius `ρ = ⌊n/4⌋`. -/
theorem linf_bound (c : Pt 2 → Fin 2 → ℝ) (hc0 : ∀ x j, 0 ≤ c x j)
    {C₅ : ℝ} (hC₅ : 0 < C₅)
    (h53 : ∀ (x₀ : Pt 2) (n : ℕ), 1 ≤ n → ∀ v : Pt 2 → ℝ, (∀ y ∈ boxAt x₀ (2 * n + 1), 0 ≤ v y) →
      (∀ x ∈ boxAt x₀ (2 * n), 0 ≤ condLap c v x) →
      ∀ x ∈ boxAt x₀ n, v x ≤
        C₅ * Real.sqrt ((((boxAt x₀ (2 * n)).card : ℝ))⁻¹ * ∑ y ∈ boxAt x₀ (2 * n), v y ^ 2))
    (Φ : Pt 2 → Fin 2 → ℝ) (a : Fin 2 → ℝ) (hharm : ∀ k x, condLap c (fun y => Φ y k - a k) x = 0)
    (n ρ : ℕ) (hρpos : 1 ≤ ρ) (hρ1 : 4 * ρ ≤ n) (hρ2 : n ≤ 4 * ρ + 3) (R : ℝ)
    (hsum : ∑ y ∈ cube 2 (2 * n), ∑ j, (Φ y j - (y j : ℝ) - a j) ^ 2 =
      (cube 2 (2 * n)).card * R ^ 2) (hR0 : 0 ≤ R) (hR1 : R ≤ n)
    (y : Pt 2) (hy : ‖y‖ ≤ n + 2 * ρ) (k : Fin 2) :
    |Φ y k - a k| ≤ C₅ * Real.sqrt 810 * n := by
  have hρ1r : 4 * (ρ : ℝ) ≤ n := by exact_mod_cast hρ1
  have hρ2r : (n : ℝ) ≤ 4 * ρ + 3 := by exact_mod_cast hρ2
  have hv := h53 y ρ hρpos (fun z => |Φ z k - a k|) (fun _ _ => abs_nonneg _)
    (fun z _ => abs_subsolution c hc0 _ z (hharm k z)) y (by rw [mem_boxAt]; simp)
  refine hv.trans ?_
  have hsub : boxAt y (2 * ρ) ⊆ cube 2 (2 * n) := boxAt_subset_cube hy (by push_cast; linarith)
  have hcardB : ((boxAt y (2 * ρ)).card : ℝ) = (4 * (ρ : ℝ) + 1) ^ 2 := by
    rw [card_boxAt, card_cube]; push_cast; ring
  have hS1 : ∑ z ∈ boxAt y (2 * ρ), |Φ z k - a k| ^ 2 ≤ ∑ z ∈ cube 2 (2 * n), |Φ z k - a k| ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have hS2 := sum_sq_shift_le Φ a n R hsum hR0 hR1 k
  have hratio : ((cube 2 (2 * n)).card : ℝ) ≤ 81 * (4 * (ρ : ℝ) + 1) ^ 2 := by
    rw [card_cube]
    have hρr : (1 : ℝ) ≤ ρ := by exact_mod_cast hρpos
    have : 2 * ((2 * n : ℕ) : ℝ) + 1 ≤ 9 * (4 * ρ + 1) := by push_cast; linarith
    have h0 : (0 : ℝ) ≤ 2 * ((2 * n : ℕ) : ℝ) + 1 := by positivity
    nlinarith
  have hBpos : (0 : ℝ) < (4 * (ρ : ℝ) + 1) ^ 2 := by positivity
  have hin : ((boxAt y (2 * ρ)).card : ℝ)⁻¹ * ∑ z ∈ boxAt y (2 * ρ), |Φ z k - a k| ^ 2 ≤
      810 * (n : ℝ) ^ 2 := by
    rw [hcardB, inv_mul_le_iff₀ hBpos]
    calc _ ≤ 10 * (n : ℝ) ^ 2 * (cube 2 (2 * n)).card := hS1.trans hS2
      _ ≤ 10 * (n : ℝ) ^ 2 * (81 * (4 * (ρ : ℝ) + 1) ^ 2) :=
          mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = _ := by ring
  calc C₅ * Real.sqrt (((boxAt y (2 * ρ)).card : ℝ)⁻¹ *
        ∑ z ∈ boxAt y (2 * ρ), |Φ z k - a k| ^ 2)
      ≤ C₅ * Real.sqrt (810 * (n : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hin) hC₅.le
    _ = C₅ * Real.sqrt 810 * n := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (Nat.cast_nonneg n)]; ring

/-- Claim B of the upgrade: the Hölder bound of Delmotte, Proposition 6.2, on the box `x + Q_{2ρ}`,
with the `L^∞` bound of Claim A. -/
theorem holder_bound (c : Pt 2 → Fin 2 → ℝ) {α C₆ : ℝ} (hα : 0 < α) (hC₆ : 0 < C₆)
    (h62 : ∀ (x₀ : Pt 2) (n : ℕ), 1 ≤ n → ∀ u : Pt 2 → ℝ,
      (∀ x ∈ boxAt x₀ (2 * n), condLap c u x = 0) →
      ∀ x ∈ boxAt x₀ n, ∀ y ∈ boxAt x₀ n,
        |u y - u x| ≤ C₆ * (‖x - y‖ / (n : ℝ)) ^ α * linfNorm (boxAt x₀ (2 * n)) u)
    (Φ : Pt 2 → Fin 2 → ℝ) (a : Fin 2 → ℝ) (hharm : ∀ k x, condLap c (fun y => Φ y k - a k) x = 0)
    {K : ℝ} (hK : 0 < K) (n ρ ρ' : ℕ) (hρpos : 1 ≤ ρ) (hρ8 : (n : ℝ) / 8 ≤ ρ)
    (hA : ∀ y : Pt 2, ‖y‖ ≤ n + 2 * ρ → ∀ k, |Φ y k - a k| ≤ K * n)
    {η : ℝ} (hη : 0 < η) (hρ'η : (ρ' : ℝ) ≤ η * n) (hρ'ρ : ρ' ≤ ρ)
    (x : Pt 2) (hx : ‖x‖ ≤ n) (y : Pt 2) (hy : y ∈ boxAt x ρ') (k : Fin 2) :
    |Φ y k - Φ x k| ≤ C₆ * K * (8 * η) ^ α * n := by
  have hyx : ‖y - x‖ ≤ (ρ' : ℝ) := mem_boxAt.1 hy
  have hyρ : y ∈ boxAt x ρ := mem_boxAt.2 (hyx.trans (by exact_mod_cast hρ'ρ))
  have h := h62 x ρ hρpos (fun z => Φ z k - a k) (fun z _ => hharm k z) x
    (by rw [mem_boxAt]; simp) y hyρ
  have hlinf : linfNorm (boxAt x (2 * ρ)) (fun z => Φ z k - a k) ≤ K * n :=
    linfNorm_le (by positivity) fun z hz => hA z (by
      have := norm_le_of_mem_boxAt hz; push_cast at this; linarith) k
  have hρr : (0 : ℝ) < ρ := by exact_mod_cast hρpos
  have hratio : ‖x - y‖ / (ρ : ℝ) ≤ 8 * η := by
    rw [div_le_iff₀ hρr, norm_sub_rev]
    nlinarith
  have hpow : (‖x - y‖ / (ρ : ℝ)) ^ α ≤ (8 * η) ^ α :=
    Real.rpow_le_rpow (by positivity) hratio hα.le
  simp only [sub_sub_sub_cancel_right] at h
  calc |Φ y k - Φ x k| ≤ C₆ * (‖x - y‖ / (ρ : ℝ)) ^ α *
        linfNorm (boxAt x (2 * ρ)) (fun z => Φ z k - a k) := h
    _ ≤ C₆ * (8 * η) ^ α * (K * n) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hpow hC₆.le) hlinf
          (by unfold linfNorm; positivity) (by positivity)
    _ = C₆ * K * (8 * η) ^ α * n := by ring

/-- Claim C of the upgrade: if `|Φ_k - x_k - a_k| > ε' n` at a site of `Q_n`, then it exceeds
`ε' n / 2` on the box of radius `⌊ηn⌋` around it, which contradicts the root-mean-square bound. -/
theorem psi_bound (Φ : Pt 2 → Fin 2 → ℝ) (a : Fin 2 → ℝ) (n ρ' : ℕ) (hn : 1 ≤ n) (R : ℝ)
    (hsum : ∑ y ∈ cube 2 (2 * n), ∑ j, (Φ y j - (y j : ℝ) - a j) ^ 2 =
      (cube 2 (2 * n)).card * R ^ 2) (hR0 : 0 ≤ R) {η ε' : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hηε : η ≤ ε' / 4) (hR2 : R < η * ε' / 20 * n) (hρ' : ρ' = ⌊η * n⌋₊)
    (x : Pt 2) (hx : ‖x‖ ≤ n)
    (hB : ∀ y ∈ boxAt x ρ', ∀ k, |Φ y k - Φ x k| ≤ ε' / 4 * n) (k : Fin 2) :
    |Φ x k - (x k : ℝ) - a k| ≤ ε' * n := by
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hε' : 0 < ε' := by linarith
  by_contra hcon
  replace hcon := not_le.1 hcon
  have hρ'η : (ρ' : ℝ) ≤ η * n := by rw [hρ']; exact Nat.floor_le (by positivity)
  have hρ'lt : η * n < ρ' + 1 := by rw [hρ']; exact Nat.lt_floor_add_one _
  have hbig : ∀ y ∈ boxAt x ρ', (ε' * n / 2) ^ 2 ≤ (Φ y k - (y k : ℝ) - a k) ^ 2 := by
    intro y hy
    have h1 := hB y hy k
    have h2 : |((y k : ℝ) - x k)| ≤ η * n := by
      have := abs_coord_le (mem_boxAt.1 hy) k
      simp only [Pi.sub_apply, Int.cast_sub] at this
      linarith
    have h3 : ε' * n / 2 ≤ |Φ y k - (y k : ℝ) - a k| := by
      have : Φ x k - (x k : ℝ) - a k =
          (Φ y k - (y k : ℝ) - a k) - (Φ y k - Φ x k) + ((y k : ℝ) - x k) := by ring
      have h4 := abs_add_le ((Φ y k - (y k : ℝ) - a k) - (Φ y k - Φ x k)) ((y k : ℝ) - x k)
      have h5 := abs_sub (Φ y k - (y k : ℝ) - a k) (Φ y k - Φ x k)
      rw [← this] at h4
      have : η * n ≤ ε' / 4 * n := mul_le_mul_of_nonneg_right hηε (by linarith)
      linarith
    have h6 : 0 ≤ ε' * n / 2 := by positivity
    calc (ε' * n / 2) ^ 2 ≤ |Φ y k - (y k : ℝ) - a k| ^ 2 := pow_le_pow_left₀ h6 h3 2
      _ = _ := sq_abs _
  have hsub : boxAt x ρ' ⊆ cube 2 (2 * n) := boxAt_subset_cube hx (by push_cast; nlinarith)
  have hlow : ((boxAt x ρ').card : ℝ) * (ε' * n / 2) ^ 2 ≤
      ∑ y ∈ cube 2 (2 * n), ∑ j, (Φ y j - (y j : ℝ) - a j) ^ 2 := by
    calc ((boxAt x ρ').card : ℝ) * (ε' * n / 2) ^ 2
        = ∑ y ∈ boxAt x ρ', (ε' * n / 2) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ y ∈ boxAt x ρ', (Φ y k - (y k : ℝ) - a k) ^ 2 := Finset.sum_le_sum hbig
      _ ≤ ∑ y ∈ boxAt x ρ', ∑ j, (Φ y j - (y j : ℝ) - a j) ^ 2 :=
          Finset.sum_le_sum fun y _ =>
            Finset.single_le_sum (f := fun j => (Φ y j - (y j : ℝ) - a j) ^ 2)
              (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  rw [hsum, card_boxAt, card_cube, card_cube] at hlow
  have hc1 : η * n ≤ 2 * (ρ' : ℝ) + 1 := by
    rcases le_or_gt (η * n) 1 with h | h
    · have : (0 : ℝ) ≤ ρ' := Nat.cast_nonneg _
      linarith
    · linarith
  have hc2 : 2 * ((2 * n : ℕ) : ℝ) + 1 ≤ 5 * n := by push_cast; linarith
  have hηn : 0 ≤ η * n := by positivity
  have hA1 : (η * n) ^ 2 ≤ (2 * (ρ' : ℝ) + 1) ^ 2 := pow_le_pow_left₀ hηn hc1 2
  have hA2 : (2 * ((2 * n : ℕ) : ℝ) + 1) ^ 2 ≤ (5 * n) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hc2 2
  have hA3 : R ^ 2 ≤ (η * ε' / 20 * n) ^ 2 := pow_le_pow_left₀ hR0 hR2.le 2
  have hA4 : 0 < (η * ε' / 20 * n) ^ 2 := by positivity
  have key : (η * n) ^ 2 * (ε' * n / 2) ^ 2 ≤ (5 * n) ^ 2 * (η * ε' / 20 * n) ^ 2 := by
    calc (η * n) ^ 2 * (ε' * n / 2) ^ 2 ≤ (2 * (ρ' : ℝ) + 1) ^ 2 * (ε' * n / 2) ^ 2 :=
          mul_le_mul_of_nonneg_right hA1 (by positivity)
      _ ≤ (2 * ((2 * n : ℕ) : ℝ) + 1) ^ 2 * R ^ 2 := by simpa using hlow
      _ ≤ (5 * n) ^ 2 * (η * ε' / 20 * n) ^ 2 :=
          mul_le_mul hA2 hA3 (sq_nonneg _) (by positivity)
  have : (5 * (n : ℝ)) ^ 2 * (η * ε' / 20 * n) ^ 2 = (η * n) ^ 2 * (ε' * n / 2) ^ 2 / 4 := by ring
  rw [this] at key
  have hpos : 0 < (η * n) ^ 2 * (ε' * n / 2) ^ 2 := by positivity
  linarith

/-- The choice of `η` in the upgrade. -/
theorem exists_eta {α C K ε' : ℝ} (hα : 0 < α) (hC : 0 < C) (hK : 0 < K) (hε' : 0 < ε') :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 8 ∧ η ≤ ε' / 4 ∧ C * K * (8 * η) ^ α ≤ ε' / 4 := by
  set t : ℝ := (ε' / (4 * (C * K))) ^ α⁻¹ with ht
  have ht0 : 0 < t := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨min (1 / 8) (min (ε' / 4) (t / 8)), by positivity, min_le_left _ _,
    (min_le_right _ _).trans (min_le_left _ _), ?_⟩
  have h8 : 8 * min (1 / 8) (min (ε' / 4) (t / 8)) ≤ t := by
    have := (min_le_right (1/8 : ℝ) _).trans (min_le_right (ε' / 4) (t / 8)); linarith
  have hpow : (8 * min (1 / 8) (min (ε' / 4) (t / 8))) ^ α ≤ t ^ α :=
    Real.rpow_le_rpow (by positivity) h8 hα.le
  have htα : t ^ α = ε' / (4 * (C * K)) := by
    rw [ht, Real.rpow_inv_rpow (by positivity) hα.ne']
  calc C * K * (8 * min (1 / 8) (min (ε' / 4) (t / 8))) ^ α ≤ C * K * t ^ α :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = ε' / 4 := by rw [htα]; field_simp

end Correctors


open Correctors in
/-- **From `L²` to `L^∞` sublinearity** (Section 6.1, after the corrector): for conductances in
`[Λ⁻¹, Λ]`, the local maximum bound in the proof of Delmotte, Proposition 5.3, and the Hölder estimate
of Delmotte, Proposition 6.2, give the rescaled harmonic coordinates a common modulus of continuity;
so if the root-mean-square of `Φ(x) - x - a_n` over `Q_{2n}` is `o(n)` and `Φ(0) = 0`, then (6.3)
holds. A deterministic statement. -/
theorem sublinear_upgrade {Λ : ℝ} (hΛ : 1 ≤ Λ) (c : Pt 2 → Fin 2 → ℝ) (hc : CondBounds Λ c)
    (Φ : Pt 2 → Fin 2 → ℝ) (hΦ : ∀ k, CHarmonic c (fun x => Φ x k)) (h0 : Φ 0 = 0)
    (hrms : Tendsto (fun n : ℕ => corrRms Φ n / n) atTop (nhds 0)) : Sublinear Φ := by
  obtain ⟨C₅, hC₅, h53⟩ := delmotte_5_3 (d := 2) (by norm_num) hΛ
  obtain ⟨α, hα, C₆, hC₆, h62⟩ := delmotte_6_2 (d := 2) (by norm_num) hΛ
  have hc0 : ∀ x j, 0 ≤ c x j := fun x j =>
    le_trans (inv_nonneg.2 (by linarith)) (hc x j).1
  intro ε hε
  have hK0 : 0 < C₅ * Real.sqrt 810 := mul_pos hC₅ (Real.sqrt_pos.2 (by norm_num))
  have hε'0 : 0 < ε / 3 := by positivity
  obtain ⟨η, hη0, hη1, hηε, hηb⟩ := exists_eta hα hC₆ hK0 hε'0
  have hpos : (0 : ℝ) < min 1 (η * (ε / 3) / 20) := by positivity
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1 (hrms.eventually (gt_mem_nhds hpos))
  rw [Filter.eventually_atTop]
  refine ⟨max N₁ 8, fun n hn x hx => ?_⟩
  have hnN : N₁ ≤ n := le_of_max_le_left hn
  have hn8 : 8 ≤ n := le_of_max_le_right hn
  have hn8r : (8 : ℝ) ≤ n := by exact_mod_cast hn8
  have hnpos : (0 : ℝ) < n := by linarith
  have hRn := hN₁ n hnN
  have hR0 : 0 ≤ corrRms Φ n := Real.sqrt_nonneg _
  have hR1 : corrRms Φ n ≤ n := by
    have := (div_lt_iff₀ hnpos).1 (hRn.trans_le (min_le_left _ _)); linarith
  have hR2 : corrRms Φ n < η * (ε / 3) / 20 * n :=
    (div_lt_iff₀ hnpos).1 (hRn.trans_le (min_le_right _ _))
  have hQpos : (0 : ℝ) < (cube 2 (2 * n)).card := by rw [card_cube]; positivity
  have hsum : ∑ y ∈ cube 2 (2 * n), ∑ j, (Φ y j - (y j : ℝ) - corrAvg Φ n j) ^ 2 =
      (cube 2 (2 * n)).card * corrRms Φ n ^ 2 := by
    have hnn : 0 ≤ ((cube 2 (2 * n)).card : ℝ)⁻¹ *
        ∑ y ∈ cube 2 (2 * n), ∑ j, (Φ y j - (y j : ℝ) - corrAvg Φ n j) ^ 2 := by positivity
    rw [corrRms, Real.sq_sqrt hnn, ← mul_assoc, mul_inv_cancel₀ hQpos.ne', one_mul]
  have hharm : ∀ k x, condLap c (fun y => Φ y k - corrAvg Φ n k) x = 0 := fun k x => by
    rw [condLap_sub_const]; exact hΦ k x
  have hρpos : 1 ≤ n / 4 := by omega
  have hρ1 : 4 * (n / 4) ≤ n := by omega
  have hρ2 : n ≤ 4 * (n / 4) + 3 := by omega
  have hρ8 : (n : ℝ) / 8 ≤ ((n / 4 : ℕ) : ℝ) := by
    have : (n : ℝ) ≤ 4 * ((n / 4 : ℕ) : ℝ) + 3 := by exact_mod_cast hρ2
    linarith
  have hA := linf_bound c hc0 hC₅ (h53 c hc) Φ (corrAvg Φ n) hharm n (n / 4) hρpos hρ1 hρ2 _
    hsum hR0 hR1
  have hρ'η : ((⌊η * n⌋₊ : ℕ) : ℝ) ≤ η * n := Nat.floor_le (by positivity)
  have hρ'ρ : ⌊η * n⌋₊ ≤ n / 4 := by
    have : ((⌊η * n⌋₊ : ℕ) : ℝ) ≤ ((n / 4 : ℕ) : ℝ) := by nlinarith
    exact_mod_cast this
  have hψ : ∀ z ∈ cube 2 n, ∀ k, |Φ z k - (z k : ℝ) - corrAvg Φ n k| ≤ ε / 3 * n := by
    intro z hz k
    have hzn : ‖z‖ ≤ n := mem_cube_iff_norm.1 hz
    refine psi_bound Φ (corrAvg Φ n) n ⌊η * n⌋₊ (by omega) _ hsum hR0 hη0 (by linarith) hηε hR2
      rfl z hzn (fun y hy j => ?_) k
    calc |Φ y j - Φ z j| ≤ C₆ * (C₅ * Real.sqrt 810) * (8 * η) ^ α * n :=
          holder_bound c hα hC₆ (h62 c hc) Φ (corrAvg Φ n) hharm hK0 n (n / 4) ⌊η * n⌋₊ hρpos
            hρ8 hA hη0 hρ'η hρ'ρ z hzn y hy j
      _ ≤ ε / 3 / 4 * n := mul_le_mul_of_nonneg_right hηb hnpos.le
  have ha : ∀ k, |corrAvg Φ n k| ≤ ε / 3 * n := by
    intro k
    have := hψ 0 (by rw [mem_cube_iff_norm]; simp) k
    simpa [h0] using this
  have hcoord : ∀ k, (Φ x k - (x k : ℝ)) ^ 2 ≤ (2 * (ε / 3) * n) ^ 2 := by
    intro k
    have h1 := hψ x hx k
    have h2 := ha k
    have : |Φ x k - (x k : ℝ)| ≤ 2 * (ε / 3) * n := by
      calc |Φ x k - (x k : ℝ)| = |(Φ x k - (x k : ℝ) - corrAvg Φ n k) + corrAvg Φ n k| := by
            ring_nf
        _ ≤ |Φ x k - (x k : ℝ) - corrAvg Φ n k| + |corrAvg Φ n k| := abs_add_le _ _
        _ ≤ 2 * (ε / 3) * n := by linarith
    calc (Φ x k - (x k : ℝ)) ^ 2 = |Φ x k - (x k : ℝ)| ^ 2 := (sq_abs _).symm
      _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) this 2
  unfold euclNorm
  rw [Real.sqrt_le_left (by positivity)]
  rw [Fin.sum_univ_two]
  have := hcoord 0
  have := hcoord 1
  nlinarith


/-- **(6.3).** For a jointly stationary pair `(c, h)` with `Λ⁻¹ ≤ c ≤ Λ`, there are harmonic
coordinates `Φ` as in `corrector` such that almost surely `lim_{n→∞} n⁻¹ max_{x ∈ Q_n} |Φ(x) - x| = 0`. -/
theorem eq_6_3 {Λ : ℝ} (hΛ : 1 ≤ Λ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (c : Ω → Pt 2 → Fin 2 → ℝ) (hcm : ∀ x j, Measurable fun ω => c ω x j)
    (h : Ω → Pt 2 → ℝ) (hmeas : ∀ x, Measurable fun ω => h ω x)
    (hjoint : ∀ z : Pt 2, P.map (fun ω => (shiftC z (c ω), shiftF z (h ω))) =
      P.map (fun ω => (c ω, h ω)))
    (hbd : ∀ᵐ ω ∂P, CondBounds Λ (c ω)) :
    ∃ Φ : Ω → Pt 2 → Fin 2 → ℝ, (∀ x k, Measurable fun ω => Φ ω x k) ∧ (∀ ω, Φ ω 0 = 0) ∧
      (∀ᵐ ω ∂P, ∀ k, CHarmonic (c ω) (fun x => Φ ω x k)) ∧
      (∀ z : Pt 2, P.map (fun ω => (shiftC z (c ω), shiftF z (h ω), shiftI z (incrField (Φ ω)))) =
        P.map (fun ω => (c ω, h ω, incrField (Φ ω)))) ∧
      ∀ᵐ ω ∂P, Sublinear (Φ ω) := by
  obtain ⟨Φ, hΦm, hΦ0, hΦh, hΦs, hΦr⟩ := corrector hΛ P c hcm h hmeas hjoint hbd
  refine ⟨Φ, hΦm, hΦ0, hΦh, hΦs, ?_⟩
  filter_upwards [hbd, hΦh, hΦr] with ω h1 h2 h3
  exact sublinear_upgrade hΛ (c ω) h1 (Φ ω) h2 (hΦ0 ω) h3

end StationaryHarmonic.Homogenization
