import StationaryHarmonic.LSA.Iterate
import StationaryHarmonic.LSA.Newton

/-!
# Large-scale analyticity

The numbers in this file (Lemma 3.1, (3.1), (3.4)) are those of the text this proof was first written from, not of the paper.

**Lemma 3.1**, estimate (3.1); for `r = 1` it has the form of
Bou-Rabee–Cooperman–Ganguly, Lemma A.2. Proof, **Step 4**: integrate (3.4) (`diff_bound`, Steps 1–3)
back by Newton interpolation (`newton`) from the corner `y = (-q, …, -q)` of `Q_q`, `q = ⌊cN⌋`, so
that `Q_q ⊂ Q_{N/2}` and `|x - y|_1 ≤ 2dq`. There are at most `C(2dq, m) ≤ (2deq/m)^m` groups
(`C(n, m) ≤ (en/m)^m`), so (3.4) and `q ≤ cN` give
`|v(x) - P(x)| ≤ (2decK)^m (KN/m)^{2(r-1)} ‖v‖_{L^∞(Q_{3N})}`, and the paper's choice
`c = min {[2 (d + 1) w₀]⁻¹, α/(2deK)}` (`w₀ = 4 (R + 2)`) proves (3.1).

The paper takes `d ≥ 1`. For `d = 0` the box is a point, and `P = v` works with
`c = [2 (d + 1) w₀]⁻¹`.
-/

noncomputable section

open Finset

namespace StationaryHarmonic.LSA

variable {d : ℕ}

/-- `C(n, m) ≤ (en/m)^m`, from `C(n, m) ≤ n^m / m!` and `m^m / m! ≤ e^m`. -/
private theorem choose_le_exp_mul_div_pow (n m : ℕ) (hm : 1 ≤ m) :
    (n.choose m : ℝ) ≤ (Real.exp 1 * n / m) ^ m := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hexp := Real.pow_div_factorial_le_exp _ hmpos.le m
  rw [← Real.exp_one_pow] at hexp
  have hfac : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  calc (n.choose m : ℝ) ≤ (n : ℝ) ^ m / m.factorial := Nat.choose_le_pow_div m n
    _ = ((n : ℝ) / m) ^ m * ((m : ℝ) ^ m / m.factorial) := by
        rw [div_pow]; field_simp
    _ ≤ ((n : ℝ) / m) ^ m * Real.exp 1 ^ m := by gcongr
    _ = (Real.exp 1 * n / m) ^ m := by rw [← mul_pow]; ring

/-- **Lemma 3.1** (large-scale analyticity), estimate (3.1). -/
theorem analyticity (S : Op d) {R : ℕ} (hR1 : 1 ≤ R) (hR : S.coeff.support ⊆ cube d R)
    (hsymm : S.IsSymm) {C₀ : ℝ} (hC₀ : 0 < C₀) (hE : EnergyBound S C₀) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ α : ℝ, 0 < α → α < 1 → ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 2 ∧
      ∀ N r m : ℕ, 1 ≤ r → r ≤ m → (m : ℝ) ≤ c * N →
      ∀ v : Pt d → ℝ, (∀ x ∈ cube d (3 * N), (S ^ r).apply v x = 0) →
      ∀ B : ℝ, (∀ x ∈ cube d (3 * N), |v x| ≤ B) →
      ∃ P : Pt d → ℝ, IsPolyDeg (m - 1) P ∧
        ∀ x ∈ cube d ⌊c * N⌋₊, |v x - P x| ≤ α ^ m * (K * N / m) ^ (2 * (r - 1)) * B := by
  -- (3.4), with `K ≥ √A`, for `m ≤ c₀ N`, `c₀ = [2 (d + 1) w₀]⁻¹`
  obtain ⟨K, hK1, -, hdiff⟩ := diff_bound S hR1 hR hsymm hC₀ hE
  refine ⟨K, hK1, fun α hα0 _ => ?_⟩
  set c₀ : ℝ := (2 * ((d : ℝ) + 1) * (4 * ((R : ℝ) + 2)))⁻¹ with hc₀
  have hc₀pos : 0 < c₀ := by positivity
  have hc₀half : c₀ ≤ 1 / 2 := by
    rw [hc₀, one_div]
    refine inv_anti₀ (by norm_num) ?_
    have h1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
    have h2 : (1 : ℝ) ≤ 4 * ((R : ℝ) + 2) := by linarith [(Nat.cast_nonneg R : (0 : ℝ) ≤ R)]
    nlinarith
  have hB0 : ∀ N : ℕ, ∀ v : Pt d → ℝ, ∀ B : ℝ, (∀ x ∈ cube d (3 * N), |v x| ≤ B) → 0 ≤ B := by
    intro N v B hB
    have h0 : (0 : Pt d) ∈ cube d (3 * N) := by
      simp only [cube, Fintype.mem_piFinset, mem_Icc]
      intro i
      simp
    exact le_trans (abs_nonneg _) (hB 0 h0)
  rcases Nat.eq_zero_or_pos d with hd | hd
  · -- `d = 0`: `ℤ^0` is a point, so `v` is constant and `P = v` works
    subst hd
    refine ⟨c₀, hc₀pos, hc₀half, ?_⟩
    intro N r m _ _ _ v _ B hB
    refine ⟨v, IsPolyDeg.mono (D := 0) (fun x y => congrArg v (Subsingleton.elim x y))
      (Nat.zero_le _), fun x _ => ?_⟩
    rw [sub_self, abs_zero]
    have := hB0 N v B hB
    positivity
  -- `d ≥ 1`: the paper's choice `c = min {c₀, α/(2deK)}`
  have hKpos : 0 < K := by linarith
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hden : 0 < 2 * (d : ℝ) * Real.exp 1 * K := by positivity
  set c : ℝ := min c₀ (α / (2 * (d : ℝ) * Real.exp 1 * K)) with hc
  have hcpos : 0 < c := lt_min hc₀pos (div_pos hα0 hden)
  have hcc₀ : c ≤ c₀ := min_le_left _ _
  have hcα : c ≤ α / (2 * (d : ℝ) * Real.exp 1 * K) := min_le_right _ _
  refine ⟨c, hcpos, hcc₀.trans hc₀half, ?_⟩
  intro N r m hr hrm hmN v hv B hB
  have hm1 : 1 ≤ m := le_trans hr hrm
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm1
  have hNpos : (0 : ℝ) < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · rw [h, Nat.cast_zero, mul_zero] at hmN; linarith
    · exact_mod_cast h
  -- `q = ⌊cN⌋ ≤ N/2`, so `Q_q ⊂ Q_{N/2}`
  set q := ⌊c * N⌋₊ with hq
  have hqle : (q : ℝ) ≤ c * N := Nat.floor_le (by positivity)
  have hqN : q ≤ N / 2 := by
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    have : (q : ℝ) * 2 ≤ N := by nlinarith
    exact_mod_cast this
  have hsub : cube d q ⊆ cube d (N / 2) := by
    intro x hx
    simp only [cube, Fintype.mem_piFinset, mem_Icc] at hx ⊢
    intro i
    have := hx i
    constructor <;> omega
  -- (3.4) on `Q_q`, and Newton interpolation from the corner `y = (-q, …, -q)`
  have hdb := hdiff N r m hr hrm (le_trans hmN (by gcongr)) v hv B hB
  obtain ⟨P, hP, hPb⟩ := newton q m hm1 v ((K * m / N) ^ m * (K * N / m) ^ (2 * (r - 1)) * B)
    (fun β hβ z hz => hdb β hβ z (hsub hz))
  refine ⟨P, hP, fun x hx => (hPb x hx).trans ?_⟩
  have hB0' := hB0 N v B hB
  -- `C(2dq, m) (Km/N)^m ≤ (2deqK/N)^m ≤ (2decK)^m ≤ α^m`
  have hlin : Real.exp 1 * ((2 * d * q : ℕ) : ℝ) * K / N ≤ α := by
    rw [div_le_iff₀ hNpos]
    have h1 : c * (2 * (d : ℝ) * Real.exp 1 * K) ≤ α := by
      rw [le_div_iff₀ hden] at hcα; linarith
    push_cast
    calc Real.exp 1 * (2 * d * q) * K ≤ Real.exp 1 * (2 * d * (c * N)) * K := by gcongr
      _ = c * (2 * (d : ℝ) * Real.exp 1 * K) * N := by ring
      _ ≤ α * N := by gcongr
  have hchoose : ((2 * d * q).choose m : ℝ) * (K * m / N) ^ m ≤ α ^ m := by
    calc ((2 * d * q).choose m : ℝ) * (K * m / N) ^ m
        ≤ (Real.exp 1 * ((2 * d * q : ℕ) : ℝ) / m) ^ m * (K * m / N) ^ m :=
          mul_le_mul_of_nonneg_right (choose_le_exp_mul_div_pow _ m hm1) (by positivity)
      _ = (Real.exp 1 * ((2 * d * q : ℕ) : ℝ) * K / N) ^ m := by
          rw [← mul_pow]; congr 1; field_simp
      _ ≤ α ^ m := pow_le_pow_left₀ (by positivity) hlin m
  calc ((2 * d * q).choose m : ℝ) * ((K * m / N) ^ m * (K * N / m) ^ (2 * (r - 1)) * B)
      = (((2 * d * q).choose m : ℝ) * (K * m / N) ^ m) * ((K * N / m) ^ (2 * (r - 1)) * B) := by
        ring
    _ ≤ α ^ m * ((K * N / m) ^ (2 * (r - 1)) * B) :=
        mul_le_mul_of_nonneg_right hchoose (by positivity)
    _ = α ^ m * (K * N / m) ^ (2 * (r - 1)) * B := by ring

end StationaryHarmonic.LSA
