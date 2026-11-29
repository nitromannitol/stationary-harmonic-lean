import StationaryHarmonic.Homogenization.Correction

/-!
# Section 6.2: the construction in dimension three (deterministic part)

Paper: Section 6.2, the proof of Theorem 1.6: the
construction, (6.5), the check of (6.4) and the effect of a translation. The probabilistic part and
Theorem 1.6 itself are in `Counterexample.lean`. The numbers in this file (Section 6.2, (6.4), (6.5)) are those of the text this proof was first written from, not of the paper.

The construction is `hCons A ζ σ` (`Defs.lean`), on the sample space `Omega3` with the measure `P3`
(independent Haar `ζ_i ∈ ℤ_[2]` and independent uniform signs `σ_i`). Lean indices `0, 1, 2` stand
for the paper's `1, 2, 3`. Deterministic statements assume `ζ_i ∉ ℤ` (`hζ`), which holds almost
surely (`construction_ae`, in `Counterexample.lean`). `μ^{-M}` is written `(mu ^ M)⁻¹`.

Helpers are in the namespace `StationaryHarmonic.Homogenization.Construction`. The check of (6.4) follows the
paper: `exists_top` is "exactly one of these nine planes has the largest value of `r_i(s)`" (parity
within an index, `nu2_ne_succ` and `nu2_add_two`; residues modulo `3` across indices),
`plane_data` gives "the sites of `Y` on this plane have `r(·) = r`, and the other sites of `Y` have
`r(·) < r`" together with the consecutive residues (`residue_shift`) and the form of `h` on the
plane, and `construction_eq_6_4` treats the two cases.

| Lean | Paper |
| --- | --- |
| `mu_add_inv` | `μ + μ⁻¹ = 6` |
| `plane_harmonic` | the function `(-1)^{x_{i+1}} μ^{x_i}` on `{u_i = s}`, `0` elsewhere, is harmonic (BLMS, Remark 1.3) |
| `construction_exponent` | "The exponent of `μ` lies in `[A 2^{r(x)/3}, (A + 2) 2^{r(x)/3})`, so `|h| ≥ 1`" |
| `eq_6_5` | (6.5) |
| `construction_eq_6_4` | (6.4) holds with `θ = μ`, `η = 10 μ^{-M}`, for every order of the directions |
| `construction_shift` | "Translating by `z` amounts to replacing `ζ_i` by `ζ_i - u_i(z)` and `σ_i` by `(-1)^{z_{i+1}} σ_i`" |
-/

noncomputable section

open Finset MeasureTheory

namespace StationaryHarmonic.Homogenization

open LSA

/-! ## Helpers -/

namespace Construction

/-- `μ⁻¹ = 3 - 2√2`. -/
lemma mu_inv_eq : mu⁻¹ = 3 - 2 * Real.sqrt 2 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  apply inv_eq_of_mul_eq_one_right
  unfold mu
  nlinarith

/-- `μ ≥ 3`. -/
lemma three_le_mu : 3 ≤ mu := by
  unfold mu; have := Real.sqrt_nonneg 2; linarith

/-- `μ > 0`. -/
lemma mu_pos : 0 < mu := by have := three_le_mu; linarith

/-- `μ > 1`. -/
lemma one_lt_mu : 1 < mu := by have := three_le_mu; linarith

/-- A sum over `Fin 3` starting at the index `i`. -/
lemma fin3_sum (i : Fin 3) (f : Fin 3 → ℝ) : ∑ j, f j = f i + f (i + 1) + f (i + 2) := by
  rw [Fin.sum_univ_three]; fin_cases i <;> simp <;> ring

/-- Index arithmetic modulo `3`. -/
lemma fin3_facts (i : Fin 3) : i + 1 ≠ i ∧ i + 2 ≠ i ∧ i + 2 ≠ i + 1 ∧ i ≠ i + 1 ∧ i ≠ i + 2 ∧
    i + 1 ≠ i + 2 ∧ i + 1 + 1 = i + 2 ∧ i + 1 + 2 = i ∧ i + 2 + 1 = i ∧ i + 2 + 2 = i + 1 := by
  fin_cases i <;> decide

/-- Coordinates of `x ± e_j`. -/
lemma add_unitVec_self (x : Pt 3) (j : Fin 3) : (x + unitVec j) j = x j + 1 := by
  simp [unitVec]

lemma add_unitVec_ne (x : Pt 3) {j k : Fin 3} (h : k ≠ j) : (x + unitVec j) k = x k := by
  simp [unitVec, h]

lemma sub_unitVec_self (x : Pt 3) (j : Fin 3) : (x - unitVec j) j = x j - 1 := by
  simp [unitVec]

lemma sub_unitVec_ne (x : Pt 3) {j k : Fin 3} (h : k ≠ j) : (x - unitVec j) k = x k := by
  simp [unitVec, h]

/-- `u_l(x + e_j) = u_l(x) + 1` for `j ≠ l`, and `u_l(x + e_l) = u_l(x)`. -/
lemma uLin_add_unitVec (l j : Fin 3) (x : Pt 3) :
    uLin l (x + unitVec j) = uLin l x + if j = l then 0 else 1 := by
  fin_cases l <;> fin_cases j <;> simp [uLin, unitVec] <;> ring

/-- `u_l(x - e_j) = u_l(x) - 1` for `j ≠ l`, and `u_l(x - e_l) = u_l(x)`. -/
lemma uLin_sub_unitVec (l j : Fin 3) (x : Pt 3) :
    uLin l (x - unitVec j) = uLin l x - if j = l then 0 else 1 := by
  fin_cases l <;> fin_cases j <;> simp [uLin, unitVec] <;> ring

/-- `6Δf(x)` is the sum of `f` over the six neighbours minus `6f(x)`, the directions listed
from `i`. -/
lemma lap_eq (f : Pt 3 → ℝ) (x : Pt 3) (i : Fin 3) :
    6 * discreteLaplacian f x = (f (x + unitVec i) + f (x - unitVec i)) +
      (f (x + unitVec (i + 1)) + f (x - unitVec (i + 1))) +
      (f (x + unitVec (i + 2)) + f (x - unitVec (i + 2))) - 6 * f x := by
  unfold discreteLaplacian
  rw [fin3_sum i]
  push_cast
  ring

/-- `|σ| = 1`. -/
lemma abs_signOf (b : Bool) : |signOf b| = 1 := by cases b <;> simp [signOf]

/-- Flipping the bit flips the sign. -/
lemma signOf_not (b : Bool) : signOf (!b) = -signOf b := by cases b <;> simp [signOf]

/-- The exponent of `μ` in `h(x)`. -/
def hExp (A : ℝ) (ζ : Fin 3 → ℤ_[2]) (x : Pt 3) : ℝ :=
  A * (2 : ℝ) ^ ((rTop ζ x : ℝ) / 3) +
      (((residue (nTop ζ x + 1) ((uLin (topIdx ζ x + 1) x : ℤ_[2]) - ζ (topIdx ζ x + 1)) : ℕ) : ℝ) +
        ((residue (nTop ζ x + 1) ((uLin (topIdx ζ x + 2) x : ℤ_[2]) - ζ (topIdx ζ x + 2)) : ℕ) :
          ℝ)) / 2

/-- `h(x) = σ_i (-1)^{x_{i+1}} μ^{e(x)}` with the exponent `e(x) = hExp A ζ x`. -/
lemma hCons_eq (A : ℝ) (ζ : Fin 3 → ℤ_[2]) (σ : Fin 3 → Bool) (x : Pt 3) :
    hCons A ζ σ x = signOf (σ (topIdx ζ x)) * (-1 : ℝ) ^ (x (topIdx ζ x + 1)) * mu ^ hExp A ζ x :=
  rfl

/-- `|h(x)| = μ^{e(x)}`. -/
lemma abs_hCons (A : ℝ) (ζ : Fin 3 → ℤ_[2]) (σ : Fin 3 → Bool) (x : Pt 3) :
    |hCons A ζ σ x| = mu ^ hExp A ζ x := by
  rw [hCons_eq, abs_mul, abs_mul, abs_signOf, abs_of_pos (Real.rpow_pos_of_pos mu_pos _)]
  simp

/-- `[z]_{2^k} < 2^k`. -/
lemma residue_lt (k : ℕ) (z : ℤ_[2]) : residue k z < 2 ^ k := ZMod.val_lt _

/-- The exponent of `μ` lies in `[A 2^{r(x)/3}, (A + 2) 2^{r(x)/3})`: the residues are less than
`2^{n+1} ≤ 2 · 2^{r(x)/3}`. -/
lemma hExp_bounds (A : ℝ) (ζ : Fin 3 → ℤ_[2]) (x : Pt 3) :
    A * (2 : ℝ) ^ ((rTop ζ x : ℝ) / 3) ≤ hExp A ζ x ∧
      hExp A ζ x < (A + 2) * (2 : ℝ) ^ ((rTop ζ x : ℝ) / 3) := by
  set n := nTop ζ x
  set r1 := residue (n + 1) ((uLin (topIdx ζ x + 1) x : ℤ_[2]) - ζ (topIdx ζ x + 1))
  set r2 := residue (n + 1) ((uLin (topIdx ζ x + 2) x : ℤ_[2]) - ζ (topIdx ζ x + 2))
  have h1 : (r1 : ℝ) < 2 ^ (n + 1) := by exact_mod_cast residue_lt _ _
  have h2 : (r2 : ℝ) < 2 ^ (n + 1) := by exact_mod_cast residue_lt _ _
  have hn : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ ((rTop ζ x : ℝ) / 3) := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 3)]
    have : n * 3 ≤ rTop ζ x := by
      have := Nat.div_mul_le_self (rTop ζ x - 1) 3
      simp only [n, nTop]; omega
    exact_mod_cast this
  have hE : hExp A ζ x = A * (2 : ℝ) ^ ((rTop ζ x : ℝ) / 3) + ((r1 : ℝ) + r2) / 2 := rfl
  rw [hE]
  constructor
  · have : (0 : ℝ) ≤ ((r1 : ℝ) + r2) / 2 := by positivity
    linarith
  · rw [pow_succ] at h1 h2
    nlinarith

end Construction

open Construction

/-- `μ + μ⁻¹ = 6` for `μ = 3 + 2√2`. -/
theorem mu_add_inv : mu + mu⁻¹ = 6 := by
  rw [mu_inv_eq]; unfold mu; ring

/-- For each `i` and `s ∈ ℤ`, the function equal to `(-1)^{x_{i+1}} μ^{x_i}` on the plane
`{u_i = s}` and to `0` elsewhere is harmonic on `ℤ³` (BLMS, Remark 1.3). -/
theorem plane_harmonic (i : Fin 3) (s : ℤ) (x : Pt 3) :
    discreteLaplacian (fun y : Pt 3 => if uLin i y = s then (-1 : ℝ) ^ (y (i + 1)) * mu ^ (y i)
      else 0) x = 0 := by
  obtain ⟨h1, h2, -, h4, h5, h6, -⟩ := fin3_facts i
  have key := lap_eq (fun y : Pt 3 => if uLin i y = s then (-1 : ℝ) ^ (y (i + 1)) * mu ^ (y i)
      else 0) x i
  have hmu : mu ≠ 0 := mu_pos.ne'
  have hm1 : (-1 : ℝ) ≠ 0 := by norm_num
  simp only [uLin_add_unitVec, uLin_sub_unitVec, add_unitVec_self, add_unitVec_ne _ h1,
    add_unitVec_ne _ h4, add_unitVec_ne _ h5, add_unitVec_ne _ h6, sub_unitVec_self,
    sub_unitVec_ne _ h1, sub_unitVec_ne _ h4, sub_unitVec_ne _ h5, sub_unitVec_ne _ h6, if_true,
    h1, h2, if_false, add_zero, sub_zero, zpow_add₀ hmu, zpow_sub₀ hmu, zpow_add₀ hm1,
    zpow_sub₀ hm1, zpow_one] at key
  suffices h : 6 * discreteLaplacian (fun y : Pt 3 => if uLin i y = s then
      (-1 : ℝ) ^ (y (i + 1)) * mu ^ (y i) else 0) x = 0 by linarith
  rw [key]
  -- the plane meets `x` and its neighbours at `x, x ± e_i`, at `x + e_{i+1}, x + e_{i+2}`, at
  -- `x - e_{i+1}, x - e_{i+2}`, or nowhere
  split_ifs
  all_goals first
    | (exfalso; omega)
    | ring1
    | linear_combination ((-1 : ℝ) ^ (x (i + 1)) * mu ^ (x i)) * mu_add_inv

/-- "The exponent of `μ` lies in `[A 2^{r(x)/3}, (A + 2) 2^{r(x)/3})`, so `|h| ≥ 1`." -/
theorem construction_exponent {A : ℝ} (hA : 0 < A) (ζ : Fin 3 → ℤ_[2])
    (hζ : ∀ (i : Fin 3) (s : ℤ), (s : ℤ_[2]) ≠ ζ i) (σ : Fin 3 → Bool) (x : Pt 3) :
    ∃ e : ℝ, A * (2 : ℝ) ^ ((rTop ζ x : ℝ) / 3) ≤ e ∧ e < (A + 2) * (2 : ℝ) ^ ((rTop ζ x : ℝ) / 3) ∧
      |hCons A ζ σ x| = mu ^ e ∧ 1 ≤ |hCons A ζ σ x| := by
  -- `ζ_i ∉ ℤ` is not needed here: the bounds hold for every `ζ`
  have _ := hζ
  obtain ⟨hl, hu⟩ := hExp_bounds A ζ x
  refine ⟨hExp A ζ x, hl, hu, abs_hCons A ζ σ x, ?_⟩
  rw [abs_hCons]
  apply Real.one_le_rpow one_lt_mu.le
  have : 0 < A * (2 : ℝ) ^ ((rTop ζ x : ℝ) / 3) := by positivity
  linarith

/-- **(6.5).** For an integer `M ≥ 1` and `A > (M + 2)/(2^{1/3} - 1)`, if `r(x) < r(y)`, then
`|h(x)| < μ^{(A+2) 2^{r(x)/3}} ≤ μ^{A 2^{r(y)/3} - M} ≤ μ^{-M} |h(y)|`. -/
theorem eq_6_5 {M : ℕ} (hM : 1 ≤ M) {A : ℝ} (hA : (M + 2) / ((2 : ℝ) ^ ((1 : ℝ) / 3) - 1) < A)
    (ζ : Fin 3 → ℤ_[2]) (hζ : ∀ (i : Fin 3) (s : ℤ), (s : ℤ_[2]) ≠ ζ i) (σ : Fin 3 → Bool)
    (x y : Pt 3) (hxy : rTop ζ x < rTop ζ y) :
    |hCons A ζ σ x| < mu ^ ((A + 2) * (2 : ℝ) ^ ((rTop ζ x : ℝ) / 3)) ∧
      mu ^ ((A + 2) * (2 : ℝ) ^ ((rTop ζ x : ℝ) / 3)) ≤
        mu ^ (A * (2 : ℝ) ^ ((rTop ζ y : ℝ) / 3) - M) ∧
      mu ^ (A * (2 : ℝ) ^ ((rTop ζ y : ℝ) / 3) - M) ≤ (mu ^ M)⁻¹ * |hCons A ζ σ y| := by
  -- `ζ_i ∉ ℤ` is not needed here: the bounds hold for every `ζ`
  have _ := hζ
  have hc : 1 < (2 : ℝ) ^ ((1 : ℝ) / 3) := Real.one_lt_rpow (by norm_num) (by norm_num)
  have hA' : (M + 2 : ℝ) < A * ((2 : ℝ) ^ ((1 : ℝ) / 3) - 1) := by
    rwa [div_lt_iff₀ (by linarith)] at hA
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_hCons]
    exact Real.rpow_lt_rpow_of_exponent_lt one_lt_mu (hExp_bounds A ζ x).2
  · -- with `t = 2^{r(x)/3} ≥ 1` and `2^{r(y)/3} ≥ 2^{1/3} t`:
    -- `A 2^{r(y)/3} - M - (A + 2) t ≥ t (A (2^{1/3} - 1) - 2) - M ≥ t M - M ≥ 0`
    apply Real.rpow_le_rpow_of_exponent_le one_lt_mu.le
    set t := (2 : ℝ) ^ ((rTop ζ x : ℝ) / 3)
    have ht : 1 ≤ t := Real.one_le_rpow (by norm_num) (by positivity)
    have hty : t * (2 : ℝ) ^ ((1 : ℝ) / 3) ≤ (2 : ℝ) ^ ((rTop ζ y : ℝ) / 3) := by
      rw [← Real.rpow_add (by norm_num)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have : (rTop ζ x : ℝ) + 1 ≤ rTop ζ y := by exact_mod_cast hxy
      linarith
    have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have hA0 : 0 < A := by nlinarith
    nlinarith
  · rw [Real.rpow_sub mu_pos, Real.rpow_natCast, div_eq_inv_mul, abs_hCons]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.2 (pow_nonneg mu_pos.le _))
    exact Real.rpow_le_rpow_of_exponent_le one_lt_mu.le (hExp_bounds A ζ y).1

/-! ## The nine planes near a site -/

namespace Construction

/-! ### `2`-adic valuations and residues -/

/-- For `z ≠ 0`: `k ≤ ν₂(z)` iff `2^k` divides `z`, i.e. `z ≡ 0 mod 2^k`. -/
lemma le_nu2_iff {z : ℤ_[2]} (hz : z ≠ 0) (k : ℕ) :
    k ≤ nu2 z ↔ PadicInt.toZModPow k z = 0 := by
  rw [nu2, ← PadicInt.mem_span_pow_iff_le_valuation z hz, ← PadicInt.ker_toZModPow, RingHom.mem_ker]

/-- Two consecutive nonzero `2`-adic integers have different valuations (one of them is odd). -/
lemma nu2_ne_succ {z : ℤ_[2]} (hz : z ≠ 0) (hz1 : z + 1 ≠ 0) : nu2 z ≠ nu2 (z + 1) := by
  intro h
  have h1 : PadicInt.toZModPow 1 z = 0 ∨ PadicInt.toZModPow 1 (z + 1) = 0 := by
    rw [map_add, map_one]
    generalize PadicInt.toZModPow 1 z = a
    revert a; decide
  have hz' : 1 ≤ nu2 z := by
    rcases h1 with h1 | h1
    · exact (le_nu2_iff hz 1).2 h1
    · rw [h]; exact (le_nu2_iff hz1 1).2 h1
  have h0 := (le_nu2_iff hz 1).1 hz'
  have h1' := (le_nu2_iff hz1 1).1 (h ▸ hz')
  rw [map_add, map_one, h0, zero_add] at h1'
  exact absurd h1' (by decide)

/-- `ν₂(2w) = 1 + ν₂(w)`. -/
lemma nu2_two_mul {w : ℤ_[2]} (hw : w ≠ 0) : nu2 (2 * w) = 1 + nu2 w := by
  have h2 : (2 : ℤ_[2]).valuation = 1 := by simpa using PadicInt.valuation_p (p := 2)
  unfold nu2
  rw [PadicInt.valuation_mul two_ne_zero hw, h2]

/-- If `ν₂(z) = ν₂(z + 2)`, then `z` is odd: two even numbers `z, z + 2` with the same valuation
would differ by a multiple of `4`. -/
lemma nu2_add_two {z : ℤ_[2]} (hz : z ≠ 0) (hz2 : z + 2 ≠ 0) (h : nu2 z = nu2 (z + 2)) :
    nu2 z = 0 := by
  by_contra hne
  have h1 : PadicInt.toZModPow 1 z = 0 := (le_nu2_iff hz 1).1 (Nat.one_le_iff_ne_zero.2 hne)
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at h1
  obtain ⟨w, rfl⟩ := h1
  simp only [Nat.cast_ofNat, pow_one] at hz hz2 h
  have hw : w ≠ 0 := by rintro rfl; simp at hz
  have hw1 : w + 1 ≠ 0 := by
    intro h'; apply hz2; rw [show 2 * w + 2 = 2 * (w + 1) by ring, h', mul_zero]
  rw [show 2 * w + 2 = 2 * (w + 1) by ring, nu2_two_mul hw, nu2_two_mul hw1] at h
  exact nu2_ne_succ hw hw1 (by omega)

/-- Among `a - 1, a, a + 1`, the largest `2`-adic valuation is attained only once. -/
lemma triple_unique (a : ℤ_[2]) (ha : ∀ d : ℤ, a + (d : ℤ_[2]) ≠ 0) {d d0 : ℤ} (hd : |d| ≤ 1)
    (hd0 : |d0| ≤ 1) (hne : d ≠ d0)
    (hmax : ∀ d' : ℤ, |d'| ≤ 1 → nu2 (a + (d' : ℤ_[2])) ≤ nu2 (a + (d0 : ℤ_[2]))) :
    nu2 (a + (d : ℤ_[2])) ≠ nu2 (a + (d0 : ℤ_[2])) := by
  have e1 : a + ((-1 : ℤ) : ℤ_[2]) + 1 = a + ((0 : ℤ) : ℤ_[2]) := by push_cast; ring
  have e2 : a + ((0 : ℤ) : ℤ_[2]) + 1 = a + ((1 : ℤ) : ℤ_[2]) := by push_cast; ring
  have e3 : a + ((-1 : ℤ) : ℤ_[2]) + 2 = a + ((1 : ℤ) : ℤ_[2]) := by push_cast; ring
  have F1 : nu2 (a + ((-1 : ℤ) : ℤ_[2])) ≠ nu2 (a + ((0 : ℤ) : ℤ_[2])) := by
    have := nu2_ne_succ (ha (-1)) (by rw [e1]; exact ha 0); rwa [e1] at this
  have F2 : nu2 (a + ((0 : ℤ) : ℤ_[2])) ≠ nu2 (a + ((1 : ℤ) : ℤ_[2])) := by
    have := nu2_ne_succ (ha 0) (by rw [e2]; exact ha 1); rwa [e2] at this
  have F3 : nu2 (a + ((-1 : ℤ) : ℤ_[2])) = nu2 (a + ((1 : ℤ) : ℤ_[2])) →
      nu2 (a + ((-1 : ℤ) : ℤ_[2])) = 0 := by
    intro h; exact nu2_add_two (ha (-1)) (by rw [e3]; exact ha 1) (by rw [e3]; exact h)
  have m1 := hmax (-1) (by norm_num)
  have m0 := hmax 0 (by norm_num)
  have m2 := hmax 1 (by norm_num)
  rw [abs_le] at hd hd0
  have : d = -1 ∨ d = 0 ∨ d = 1 := by omega
  have : d0 = -1 ∨ d0 = 0 ∨ d0 = 1 := by omega
  rcases this with rfl | rfl | rfl <;> rcases ‹d = -1 ∨ d = 0 ∨ d = 1› with rfl | rfl | rfl <;>
    omega

/-- `[a + 1] = [a] + 1` for least nonnegative residues, unless `a + 1 ≡ 0`. -/
lemma zmod_val_add_one {m : ℕ} [NeZero m] {a : ZMod m} (h : a + 1 ≠ 0) :
    (a + 1).val = a.val + 1 := by
  have ha : a + 1 = ((a.val + 1 : ℕ) : ZMod m) := by push_cast [ZMod.natCast_zmod_val]; rfl
  rw [ha, ZMod.val_natCast]
  apply Nat.mod_eq_of_lt
  have hlt : a.val + 1 ≤ m := ZMod.val_lt a
  rcases hlt.lt_or_eq with hl | hl
  · exact hl
  · exfalso; apply h; rw [ha, hl, ZMod.natCast_self]

/-- `[z + 1]_{2^k} = [z]_{2^k} + 1` unless `2^k` divides `z + 1`. -/
lemma residue_add_one {k : ℕ} {z : ℤ_[2]} (h : PadicInt.toZModPow k (z + 1) ≠ 0) :
    residue k (z + 1) = residue k z + 1 := by
  unfold residue
  rw [map_add, map_one] at h ⊢
  exact zmod_val_add_one h

/-- Consecutive residues: if neither `a` nor `a + 1` is divisible by `2^k`, then
`[a + d]_{2^k} = [a]_{2^k} + d` for `|d| ≤ 1`. -/
lemma residue_shift {k : ℕ} {a : ℤ_[2]} (h0 : PadicInt.toZModPow k a ≠ 0)
    (h1 : PadicInt.toZModPow k (a + 1) ≠ 0) (d : ℤ) (hd : |d| ≤ 1) :
    (residue k (a + d) : ℝ) = residue k a + d := by
  rw [abs_le] at hd
  have : d = -1 ∨ d = 0 ∨ d = 1 := by omega
  rcases this with rfl | rfl | rfl
  · have e : a + ((-1 : ℤ) : ℤ_[2]) + 1 = a := by push_cast; ring
    have := residue_add_one (k := k) (z := a + ((-1 : ℤ) : ℤ_[2])) (by rw [e]; exact h0)
    rw [e] at this
    rw [this]; push_cast; ring
  · simp
  · rw [Int.cast_one, residue_add_one h1]; push_cast; ring

/-! ### The nine planes -/

/-- Among the nine planes `{u_l = u_l(x) + d}`, `|d| ≤ 1`, which meet `x` and its neighbours,
exactly one has the largest value of `r_l`. -/
lemma exists_top (ζ : Fin 3 → ℤ_[2]) (hζ : ∀ (i : Fin 3) (s : ℤ), (s : ℤ_[2]) ≠ ζ i)
    (x : Pt 3) :
    ∃ i : Fin 3, ∃ d0 : ℤ, |d0| ≤ 1 ∧ ∀ l : Fin 3, ∀ d : ℤ, |d| ≤ 1 → (l, d) ≠ (i, d0) →
      rIdx ζ l (uLin l x + d) < rIdx ζ i (uLin i x + d0) := by
  obtain ⟨⟨i, d0⟩, hmem, hmax⟩ := Finset.exists_max_image (univ ×ˢ Icc (-1 : ℤ) 1)
    (fun p => rIdx ζ p.1 (uLin p.1 x + p.2)) ⟨(0, 0), by simp⟩
  simp only [mem_product, mem_univ, mem_Icc, true_and] at hmem
  refine ⟨i, d0, abs_le.2 hmem, fun l d hd hne => lt_of_le_of_ne
    (hmax (l, d) (by simpa using abs_le.1 hd)) fun heq => ?_⟩
  simp only [rIdx] at heq
  have hl : l = i := by
    have := l.isLt; have := i.isLt; ext; omega
  subst hl
  have hcast : ∀ d : ℤ, ((uLin l x + d : ℤ) : ℤ_[2]) - ζ l = (((uLin l x : ℤ) : ℤ_[2]) - ζ l) +
      (d : ℤ_[2]) := by intro d; push_cast; ring
  rw [hcast, hcast] at heq
  refine triple_unique (((uLin l x : ℤ) : ℤ_[2]) - ζ l) (fun d => ?_) hd (abs_le.2 hmem) (fun h => hne (by rw [h])) ?_ (by omega)
  · rw [← hcast]; exact sub_ne_zero.2 (hζ l _)
  · intro d' hd'
    have := hmax (l, d') (by simpa using abs_le.1 hd')
    simp only [rIdx] at this
    rw [hcast, hcast] at this
    omega


/-- Every one of the six directions `±e_j` occurs in a valid order, so the parent maximizes `|h|`
over all six neighbours. -/
lemma parent_max (dir : Fin 6 → Pt 3) (hdir : ValidDirs dir) (h : Pt 3 → ℝ) (x : Pt 3)
    (j : Fin 3) :
    |h (x + unitVec j)| ≤ |h (parent dir h x)| ∧ |h (x - unitVec j)| ≤ |h (parent dir h x)| := by
  have hsub : univ.image dir ⊆ univ.image stdDirs := by
    intro v hv
    obtain ⟨k, -, rfl⟩ := mem_image.1 hv
    obtain ⟨i, hi | hi⟩ := hdir.2 k
    · rw [hi]; exact mem_image.2 ⟨⟨i.val, by omega⟩, mem_univ _, by fin_cases i <;> rfl⟩
    · rw [hi]; exact mem_image.2 ⟨⟨i.val + 3, by omega⟩, mem_univ _, by fin_cases i <;> rfl⟩
  have heq : univ.image dir = univ.image stdDirs := Finset.eq_of_subset_of_card_le hsub
    (by rw [card_image_of_injective _ hdir.1]; exact card_image_le)
  have hsurj : ∀ v ∈ univ.image stdDirs, ∃ k, dir k = v := by
    intro v hv; rw [← heq] at hv; obtain ⟨k, -, hk⟩ := mem_image.1 hv; exact ⟨k, hk⟩
  have hmax : ∀ k, |h (x + dir k)| ≤ |h (parent dir h x)| := by
    intro k; unfold parent; exact Fin.find_spec (exists_maxDir dir h x) k
  constructor
  · obtain ⟨k, hk⟩ := hsurj (unitVec j)
      (mem_image.2 ⟨⟨j.val, by omega⟩, mem_univ _, by fin_cases j <;> rfl⟩)
    rw [← hk]; exact hmax k
  · obtain ⟨k, hk⟩ := hsurj (-unitVec j)
      (mem_image.2 ⟨⟨j.val + 3, by omega⟩, mem_univ _, by fin_cases j <;> rfl⟩)
    rw [sub_eq_add_neg, ← hk]; exact hmax k


/-- The structure of `h` near `x`: one plane `{u_i = u_i(x) + d₀}` carries the largest `r` among
the sites of `Y` (`x` and its neighbours); there `h = σ_i (-1)^{y_{i+1}} μ^{E₀ + (δ₁ + δ₂)/2}`,
where `δ₁, δ₂` are the increments of `u_{i+1}, u_{i+2}` from `x`; the other sites of `Y` have
smaller `r`. -/
lemma plane_data (A : ℝ) (ζ : Fin 3 → ℤ_[2]) (hζ : ∀ (i : Fin 3) (s : ℤ), (s : ℤ_[2]) ≠ ζ i)
    (σ : Fin 3 → Bool) (x : Pt 3) :
    ∃ i : Fin 3, ∃ d0 : ℤ, ∃ E0 : ℝ, |d0| ≤ 1 ∧
      (∀ y : Pt 3, ∀ δ₁ δ₂ : ℤ, (∀ l, |uLin l y - uLin l x| ≤ 1) → uLin i y = uLin i x + d0 →
        uLin (i + 1) y = uLin (i + 1) x + δ₁ → uLin (i + 2) y = uLin (i + 2) x + δ₂ →
        hCons A ζ σ y =
          signOf (σ i) * (-1 : ℝ) ^ (y (i + 1)) * (mu ^ E0 * mu ^ (((δ₁ : ℝ) + δ₂) / 2))) ∧
      (∀ y q : Pt 3, (∀ l, |uLin l y - uLin l x| ≤ 1) → (∀ l, |uLin l q - uLin l x| ≤ 1) →
        uLin i y ≠ uLin i x + d0 → uLin i q = uLin i x + d0 → rTop ζ y < rTop ζ q) := by
  obtain ⟨i, d0, hd0, hwin⟩ := exists_top ζ hζ x
  obtain ⟨h1, h2, -⟩ := fin3_facts i
  set n := nu2 (((uLin i x + d0 : ℤ) : ℤ_[2]) - ζ i) with hn
  have hRn : rIdx ζ i (uLin i x + d0) = 3 * n + (i.val + 1) := rfl
  have e : ∀ (l : Fin 3) (y : Pt 3), uLin l x + (uLin l y - uLin l x) = uLin l y := by
    intro l y; ring
  -- the sites of `Y` on the plane have `r = R`, the others `r < R`
  have hon : ∀ y : Pt 3, (∀ l, |uLin l y - uLin l x| ≤ 1) → uLin i y = uLin i x + d0 →
      rTop ζ y = rIdx ζ i (uLin i x + d0) := by
    intro y hy hyi
    apply le_antisymm
    · apply Finset.sup_le
      intro l _
      by_cases hli : l = i
      · rw [hli, hyi]
      · have := hwin l (uLin l y - uLin l x) (hy l) (by simp [hli])
        rw [e] at this; exact this.le
    · have := Finset.le_sup (f := fun l => rIdx ζ l (uLin l y)) (mem_univ i)
      rw [hyi] at this; exact this
  have hoff : ∀ y : Pt 3, (∀ l, |uLin l y - uLin l x| ≤ 1) → uLin i y ≠ uLin i x + d0 →
      rTop ζ y < rIdx ζ i (uLin i x + d0) := by
    intro y hy hyi
    unfold rTop
    rw [Finset.sup_lt_iff (by rw [hRn, bot_eq_zero]; omega)]
    intro l _
    have := hwin l (uLin l y - uLin l x) (hy l) (by
      intro h; simp only [Prod.mk.injEq] at h; obtain ⟨rfl, h2⟩ := h; apply hyi; omega)
    rwa [e] at this
  -- for `l ≠ i`, none of the values of `u_l - ζ_l` on `Y` is divisible by `2^{n+1}`
  have noDiv : ∀ l : Fin 3, l ≠ i → ∀ d : ℤ, |d| ≤ 1 →
      PadicInt.toZModPow (n + 1) (((uLin l x + d : ℤ) : ℤ_[2]) - ζ l) ≠ 0 := by
    intro l hl d hd h0
    have hv := (le_nu2_iff (sub_ne_zero.2 (hζ l _)) (n + 1)).2 h0
    have hlt := hwin l d hd (by simp [hl])
    simp only [rIdx] at hlt
    have := i.isLt
    omega
  -- so their residues modulo `2^{n+1}` are consecutive
  have hres : ∀ l : Fin 3, l ≠ i → ∀ y : Pt 3, (∀ l, |uLin l y - uLin l x| ≤ 1) →
      (residue (n + 1) ((uLin l y : ℤ_[2]) - ζ l) : ℝ) =
        residue (n + 1) ((uLin l x : ℤ_[2]) - ζ l) + ((uLin l y - uLin l x : ℤ) : ℝ) := by
    intro l hl y hy
    have hc : ∀ d : ℤ, ((uLin l x + d : ℤ) : ℤ_[2]) - ζ l =
        (((uLin l x : ℤ) : ℤ_[2]) - ζ l) + (d : ℤ_[2]) := by
      intro d; push_cast; ring
    have h0 := noDiv l hl 0 (by norm_num)
    have h1 := noDiv l hl 1 (by norm_num)
    rw [hc] at h0 h1
    simp only [Int.cast_zero, add_zero, Int.cast_one] at h0 h1
    rw [← residue_shift h0 h1 _ (hy l), ← hc, e]
  refine ⟨i, d0, A * (2 : ℝ) ^ ((rIdx ζ i (uLin i x + d0) : ℝ) / 3) +
    ((residue (n + 1) ((uLin (i + 1) x : ℤ_[2]) - ζ (i + 1)) : ℝ) +
      residue (n + 1) ((uLin (i + 2) x : ℤ_[2]) - ζ (i + 2))) / 2, hd0, ?_, ?_⟩
  · intro y δ₁ δ₂ hy hyi hy1 hy2
    have hr := hon y hy hyi
    have ht : topIdx ζ y = i := Fin.ext (by have := i.isLt; simp only [topIdx, hr, hRn]; omega)
    have hnt : nTop ζ y = n := by simp only [nTop, hr, hRn]; omega
    rw [hCons_eq, ht, ← Real.rpow_add mu_pos]
    congr 2
    unfold hExp
    rw [hr, ht, hnt, hres (i + 1) h1 y hy, hres (i + 2) h2 y hy, hy1, hy2]
    push_cast; ring
  · intro y q hy hq hy' hq'
    rw [hon q hq hq']; exact hoff y hy hy'

end Construction

/-- Proof of Theorem 1.6: (6.4) holds with `θ = μ` and `η = 10 μ^{-M}`, for the parent defined
with any order of the six directions. -/
theorem construction_eq_6_4 {M : ℕ} (hM : 1 ≤ M) {A : ℝ}
    (hA : (M + 2) / ((2 : ℝ) ^ ((1 : ℝ) / 3) - 1) < A) (ζ : Fin 3 → ℤ_[2])
    (hζ : ∀ (i : Fin 3) (s : ℤ), (s : ℤ_[2]) ≠ ζ i) (σ : Fin 3 → Bool) (dir : Fin 6 → Pt 3)
    (hdir : ValidDirs dir) (x : Pt 3) :
    mu * |hCons A ζ σ x| ≤ |hCons A ζ σ (parent dir (hCons A ζ σ) x)| ∧
      6 * |discreteLaplacian (hCons A ζ σ) x| ≤
        10 * (mu ^ M)⁻¹ * |hCons A ζ σ (parent dir (hCons A ζ σ) x)| := by
  obtain ⟨i, d0, E0, hd0, hon, hoff⟩ := plane_data A ζ hζ σ x
  obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := fin3_facts i
  set H := hCons A ζ σ with hH
  have hpar := parent_max dir hdir H x
  set HP := |H (parent dir H x)| with hHP
  -- (6.5) for the sites of `Y` off the plane
  have hsep : ∀ y q : Pt 3, (∀ l, |uLin l y - uLin l x| ≤ 1) → (∀ l, |uLin l q - uLin l x| ≤ 1) →
      uLin i y ≠ uLin i x + d0 → uLin i q = uLin i x + d0 → |H y| < (mu ^ M)⁻¹ * |H q| := by
    intro y q hy hq hy' hq'
    obtain ⟨e1, e2, e3⟩ := eq_6_5 hM hA ζ hζ σ y q (hoff y q hy hq hy' hq')
    exact e1.trans_le (e2.trans e3)
  have nx : ∀ l, |uLin l x - uLin l x| ≤ 1 := by intro l; simp
  have np : ∀ j l, |uLin l (x + unitVec j) - uLin l x| ≤ 1 := by
    intro j l; rw [uLin_add_unitVec]; split_ifs <;> simp
  have nm : ∀ j l, |uLin l (x - unitVec j) - uLin l x| ≤ 1 := by
    intro j l; rw [uLin_sub_unitVec]; split_ifs <;> simp
  -- the values of `u_i, u_{i+1}, u_{i+2}` at the neighbours
  have u00 : uLin i (x + unitVec i) = uLin i x := by rw [uLin_add_unitVec, if_pos rfl, add_zero]
  have u01 : uLin i (x - unitVec i) = uLin i x := by rw [uLin_sub_unitVec, if_pos rfl, sub_zero]
  have u10 : uLin i (x + unitVec (i + 1)) = uLin i x + 1 := by rw [uLin_add_unitVec, if_neg h1]
  have u11 : uLin i (x - unitVec (i + 1)) = uLin i x - 1 := by rw [uLin_sub_unitVec, if_neg h1]
  have u20 : uLin i (x + unitVec (i + 2)) = uLin i x + 1 := by rw [uLin_add_unitVec, if_neg h2]
  have u21 : uLin i (x - unitVec (i + 2)) = uLin i x - 1 := by rw [uLin_sub_unitVec, if_neg h2]
  have hlap := lap_eq H x i
  have hm1 : (-1 : ℝ) ≠ 0 := by norm_num
  have hinv : 0 ≤ (mu ^ M)⁻¹ := inv_nonneg.2 (pow_nonneg mu_pos.le _)
  have hmuM : mu * (mu ^ M)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (pow_pos mu_pos M)]
    calc mu = mu ^ 1 := (pow_one mu).symm
      _ ≤ mu ^ M := pow_le_pow_right₀ one_lt_mu.le hM
  have h6abs : 6 * |discreteLaplacian H x| = |6 * discreteLaplacian H x| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
  rw [h6abs]
  rw [abs_le] at hd0
  rcases (by omega : d0 = -1 ∨ d0 = 0 ∨ d0 = 1) with rfl | rfl | rfl
  · -- the plane `{u_i = u_i(x) - 1}` meets `Y` at `x - e_{i+1}` and `x - e_{i+2}`
    have hy1 := hon (x - unitVec (i + 1)) 0 (-1) (nm _) (by omega)
      (by rw [uLin_sub_unitVec, if_pos rfl]; ring) (by rw [uLin_sub_unitVec, if_neg h6]; ring)
    have hy2 := hon (x - unitVec (i + 2)) (-1) 0 (nm _) (by omega)
      (by rw [uLin_sub_unitVec, if_neg h3]; ring) (by rw [uLin_sub_unitVec, if_pos rfl]; ring)
    have hsum : H (x - unitVec (i + 1)) + H (x - unitVec (i + 2)) = 0 := by
      rw [hy1, hy2, sub_unitVec_self, sub_unitVec_ne _ h6, zpow_sub₀ hm1, zpow_one,
        add_comm ((0 : ℤ) : ℝ)]
      ring
    set B := |H (x - unitVec (i + 2))|
    have hB : B ≤ HP := (hpar (i + 2)).2
    have q := (nm (i + 2))
    have a0 := abs_lt.1 (hsep x _ nx q (by omega) (by omega))
    have a1 := abs_lt.1 (hsep _ _ (np i) q (by omega) (by omega))
    have a2 := abs_lt.1 (hsep _ _ (nm i) q (by omega) (by omega))
    have a3 := abs_lt.1 (hsep _ _ (np (i + 1)) q (by omega) (by omega))
    have a4 := abs_lt.1 (hsep _ _ (np (i + 2)) q (by omega) (by omega))
    have hK : (mu ^ M)⁻¹ * B ≤ (mu ^ M)⁻¹ * HP := mul_le_mul_of_nonneg_left hB hinv
    constructor
    · have : |H x| ≤ (mu ^ M)⁻¹ * B := by rw [abs_le]; constructor <;> linarith
      calc mu * |H x| ≤ mu * ((mu ^ M)⁻¹ * B) := mul_le_mul_of_nonneg_left this mu_pos.le
        _ = (mu * (mu ^ M)⁻¹) * B := by ring
        _ ≤ 1 * B := mul_le_mul_of_nonneg_right hmuM (abs_nonneg _)
        _ ≤ HP := by linarith
    · rw [abs_le]; constructor <;> linarith
  · -- the plane `{u_i = u_i(x)}` meets `Y` at `x` and `x ± e_i`
    have hx := hon x 0 0 nx (by omega) (by ring) (by ring)
    have hxp := hon (x + unitVec i) 1 1 (np _) (by omega)
      (by rw [uLin_add_unitVec, if_neg h4]) (by rw [uLin_add_unitVec, if_neg h5])
    have hxm := hon (x - unitVec i) (-1) (-1) (nm _) (by omega)
      (by rw [uLin_sub_unitVec, if_neg h4]; ring) (by rw [uLin_sub_unitVec, if_neg h5]; ring)
    have z0 : (((0 : ℤ) : ℝ) + ((0 : ℤ) : ℝ)) / 2 = 0 := by norm_num
    have z1 : (((1 : ℤ) : ℝ) + ((1 : ℤ) : ℝ)) / 2 = 1 := by norm_num
    have z2 : (((-1 : ℤ) : ℝ) + ((-1 : ℤ) : ℝ)) / 2 = -1 := by norm_num
    have ep : H (x + unitVec i) = mu * H x := by
      rw [hxp, hx, add_unitVec_ne _ h1, z0, z1, Real.rpow_zero, Real.rpow_one]
      ring
    have em : H (x - unitVec i) = mu⁻¹ * H x := by
      rw [hxm, hx, sub_unitVec_ne _ h1, z0, z2, Real.rpow_zero, Real.rpow_neg_one]
      ring
    have h6' : H (x + unitVec i) + H (x - unitVec i) = 6 * H x := by
      rw [ep, em, ← add_mul, mu_add_inv]
    set B := |H x|
    have hB : mu * B ≤ HP := by
      have := (hpar i).1; rwa [ep, abs_mul, abs_of_pos mu_pos] at this
    have hB' : B ≤ HP := by
      have := one_lt_mu; have : 0 ≤ B := abs_nonneg _; nlinarith
    have a1 := abs_lt.1 (hsep _ x (np (i + 1)) nx (by omega) (by omega))
    have a2 := abs_lt.1 (hsep _ x (nm (i + 1)) nx (by omega) (by omega))
    have a3 := abs_lt.1 (hsep _ x (np (i + 2)) nx (by omega) (by omega))
    have a4 := abs_lt.1 (hsep _ x (nm (i + 2)) nx (by omega) (by omega))
    have hK : (mu ^ M)⁻¹ * B ≤ (mu ^ M)⁻¹ * HP := mul_le_mul_of_nonneg_left hB' hinv
    have hK0 : 0 ≤ (mu ^ M)⁻¹ * HP := mul_nonneg hinv (abs_nonneg _)
    refine ⟨hB, ?_⟩
    rw [abs_le]; constructor <;> linarith
  · -- the plane `{u_i = u_i(x) + 1}` meets `Y` at `x + e_{i+1}` and `x + e_{i+2}`
    have hy1 := hon (x + unitVec (i + 1)) 0 1 (np _) (by omega)
      (by rw [uLin_add_unitVec, if_pos rfl]) (by rw [uLin_add_unitVec, if_neg h6])
    have hy2 := hon (x + unitVec (i + 2)) 1 0 (np _) (by omega)
      (by rw [uLin_add_unitVec, if_neg h3]) (by rw [uLin_add_unitVec, if_pos rfl])
    have hsum : H (x + unitVec (i + 1)) + H (x + unitVec (i + 2)) = 0 := by
      rw [hy1, hy2, add_unitVec_self, add_unitVec_ne _ h6, zpow_add₀ hm1, zpow_one,
        add_comm ((0 : ℤ) : ℝ)]
      ring
    set B := |H (x + unitVec (i + 2))|
    have hB : B ≤ HP := (hpar (i + 2)).1
    have q := (np (i + 2))
    have a0 := abs_lt.1 (hsep x _ nx q (by omega) (by omega))
    have a1 := abs_lt.1 (hsep _ _ (np i) q (by omega) (by omega))
    have a2 := abs_lt.1 (hsep _ _ (nm i) q (by omega) (by omega))
    have a3 := abs_lt.1 (hsep _ _ (nm (i + 1)) q (by omega) (by omega))
    have a4 := abs_lt.1 (hsep _ _ (nm (i + 2)) q (by omega) (by omega))
    have hK : (mu ^ M)⁻¹ * B ≤ (mu ^ M)⁻¹ * HP := mul_le_mul_of_nonneg_left hB hinv
    constructor
    · have : |H x| ≤ (mu ^ M)⁻¹ * B := by rw [abs_le]; constructor <;> linarith
      calc mu * |H x| ≤ mu * ((mu ^ M)⁻¹ * B) := mul_le_mul_of_nonneg_left this mu_pos.le
        _ = (mu * (mu ^ M)⁻¹) * B := by ring
        _ ≤ 1 * B := mul_le_mul_of_nonneg_right hmuM (abs_nonneg _)
        _ ≤ HP := by linarith
    · rw [abs_le]; constructor <;> linarith

/-- "Translating by `z` amounts to replacing `ζ_i` by `ζ_i - u_i(z)` and `σ_i` by
`(-1)^{z_{i+1}} σ_i`." -/
theorem construction_shift (A : ℝ) (ζ : Fin 3 → ℤ_[2]) (σ : Fin 3 → Bool) (z x : Pt 3) :
    hCons A ζ σ (x + z) =
      hCons A (fun i => ζ i - (uLin i z : ℤ_[2]))
        (fun i => if Even (z (i + 1)) then σ i else !σ i) x := by
  set ζ' : Fin 3 → ℤ_[2] := fun i => ζ i - (uLin i z : ℤ_[2]) with hζ'
  -- `u_i(x + z) - ζ_i = u_i(x) - (ζ_i - u_i(z))`, so `r`, `i`, `n` and the residues agree
  have key : ∀ l, ((uLin l (x + z) : ℤ) : ℤ_[2]) - ζ l = ((uLin l x : ℤ) : ℤ_[2]) - ζ' l := by
    intro l; simp only [ζ', uLin, Pi.add_apply]; push_cast; ring
  have hr : rTop ζ (x + z) = rTop ζ' x := by
    unfold rTop rIdx; simp only [key]
  have ht : topIdx ζ (x + z) = topIdx ζ' x := Fin.ext (by simp only [topIdx, hr])
  have hn : nTop ζ (x + z) = nTop ζ' x := by unfold nTop; rw [hr]
  have hE : hExp A ζ (x + z) = hExp A ζ' x := by
    unfold hExp; rw [hr, ht, hn, key, key]
  rw [hCons_eq, hCons_eq, hE, ht]
  -- the sign: `(-1)^{x_{i+1} + z_{i+1}} = (-1)^{x_{i+1}} (-1)^{z_{i+1}}`
  have hm1 : (-1 : ℝ) ≠ 0 := by norm_num
  rw [Pi.add_apply, zpow_add₀ hm1]
  split_ifs with he
  · rw [Even.neg_one_zpow he]; ring
  · rw [Odd.neg_one_zpow (Int.not_even_iff_odd.1 he), signOf_not]; ring

end StationaryHarmonic.Homogenization
