import StationaryHarmonic.Lattice.Defs
import StationaryHarmonic.Homogenization.Products
import StationaryHarmonic.Homogenization.Interior
import StationaryHarmonic.LSA.Remez

/-!
# Section 2: large-scale analyticity for polyharmonic functions

Paper: Section 2: Lemma 2.1 (BLMS, Lemma 2.1), Lemma 2.2 and
its proof (Steps 1–3, (2.1), (2.2)); and the variant of Lemma 2.2 with `L̲²` data used in Step 3 of
the proof of Lemma 4.2.

`Δ^r v = 0` is `((lapN d) ^ r).apply v = 0`, where `lapN d` is `Δ` as an operator (`lapN_apply`). The
extension `W(·, n) = 𝒯_{|n|}(I - dΔ) v` of Step 1 is Homogenization's `chebExt (lapOp d) v`, since
`I + L/2 = I - dΔ` for `L = lapOp d = -2dΔ` (`chebExt_eq`); Step 1 is reused from Homogenization.

| Lean | Paper |
| --- | --- |
| `lapN_apply` | `lapN d` acts as `Δ` |
| `lemma_2_1` | **Lemma 2.1** (BLMS, Lemma 2.1), which is `LSA.remez` |
| `Homogenization.chebExt_zero`, `Homogenization.eq_3_2`, `Homogenization.chebExt_harmonic` | Step 1: `W(·, 0) = v`, (2.1), and `W` is harmonic on `ℤ^{d+1}` (reused) |
| `chebExt_eq` | `W(x, n) = (𝒯_{|n|}(I - dΔ) v)(x)`, so `‖W(·, n)‖²_{L̲²(Q_N^d)} = φ(-d)` |
| `phi_poly` | Step 2: `φ` is a polynomial of degree at most `2r - 2` |
| `phi_contraction` | Step 2: `φ(s) ≤ ‖v‖²_{L²(Q_{2N}^d)} / |Q_N^d|` for `0 ≤ s ≤ 1` |
| `phi_remez` | Step 2: the Remez inequality on `[-d, 1]` with `E = [0, 1]`: `φ(-d) ≤ (4(d+1))^{2r-2} ‖v‖²_{L²(Q_{2N}^d)} / |Q_N^d|` |
| `eq_2_2` | (2.2), with `K = 3^{d/2} · 4(d+1)` (`extK d`) |
| `step_3_approx` | Step 3: Lemma A.1 on `ℤ^{d+1}` applied to `W`, with accuracy `(2K²)⁻¹` |
| `lemma_2_2` | **Lemma 2.2** |
| `eq_2_2_avg`, `lemma_2_2_avg` | proof of Lemma 4.2, Step 3: (2.2) and Lemma 2.2 with `‖v‖_{L̲²(Q_{3N})}` in place of `‖v‖_{L^∞(Q_{3N})}` and `(2C)^{-m}` in place of `2^{-m}` ("for integer `N`", as the paper says) |

Lemma A.1 is `Homogenization.lemma_2_1` (and (A.1) is `Homogenization.eq_2_2`); the proofs here use it in dimension `d + 1`.
-/

noncomputable section

open Finset MeasureTheory

namespace StationaryHarmonic.Lattice

open StationaryHarmonic.LSA (discreteLaplacian)

variable {d : ℕ}

/-- `lapN d` acts as the Laplacian `Δ` of `ℤ^d`. -/
theorem lapN_apply (f : Pt d → ℝ) (x : Pt d) : (lapN d).apply f x = discreteLaplacian f x := by
  have h1 : (lapN d).apply f x = (-(2 * (d : ℝ))⁻¹) * (lapOp d).apply f x := by
    rw [lapN, Op.apply_smul]; rfl
  rw [h1, Homogenization.lapOp_apply]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [discreteLaplacian]
  · have h : (2 * (d : ℝ)) ≠ 0 := by positivity
    field_simp

/-- **Lemma 2.1** (BLMS, Lemma 2.1, the Remez inequality): for a real polynomial `F` of degree at
most `k`, a closed interval `J = [a, b]` and a measurable `E ⊆ J` of positive length,
`max_J |F| ≤ (4|J|/|E|)^k sup_E |F|`. -/
theorem lemma_2_1 (F : Polynomial ℝ) {k : ℕ} (hF : F.natDegree ≤ k) {a b : ℝ} (E : Set ℝ)
    (hE : E ⊆ Set.Icc a b) (hEm : MeasurableSet E) (hpos : 0 < volume E) {M : ℝ}
    (hM : ∀ x ∈ E, |F.eval x| ≤ M) :
    ∀ x ∈ Set.Icc a b, |F.eval x| ≤ (4 * (b - a) / (volume E).toReal) ^ k * M :=
  LSA.remez F hF E hE hEm hpos hM

namespace AnalyticityAux

/-- `I + (1/2)L = I - dΔ` for `L = lapOp d`. -/
private theorem one_add_half_lapOp :
    (1 : Op d) + (1 / 2 : ℝ) • lapOp d = 1 + (-(d : ℝ)) • lapN d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have h : lapOp 0 = 0 := by simp [lapOp]
    simp [lapN, h]
  · have h : (-(d : ℝ)) * (-(2 * (d : ℝ))⁻¹) = 1 / 2 := by
      have : (d : ℝ) ≠ 0 := by positivity
      field_simp
    rw [lapN, smul_smul, h]

end AnalyticityAux

/-- Step 1: `W(x, n) = (𝒯_{|n|}(I - dΔ) v)(x)`, where `W = chebExt (lapOp d) v`. In particular
`‖W(·, n)‖²_{L̲²(Q_N^d)} = φ(-d)`. -/
theorem chebExt_eq (v : Pt d → ℝ) (x : Pt d) (n : ℤ) :
    chebExt (lapOp d) v (extPt x n) = (chebOp (lapN d) (-(d : ℝ)) |n|).apply v x := by
  rw [Homogenization.Products.chebExt_extPt', chebOp, chebOp, AnalyticityAux.one_add_half_lapOp]

namespace AnalyticityAux

/-- If `Δ^r v = 0` on `Q_{2N}` and `|n| ≤ N`, then on `Q_N` the function `𝒯_{|n|}(I + sΔ) v` is a
polynomial in `s` of degree at most `r - 1`. -/
private theorem cheb_value_poly {N : ℝ} (hN : 0 ≤ N) {r : ℕ} (hr : 1 ≤ r) (v : Pt d → ℝ)
    (hv : ∀ x ∈ cube d ⌊2 * N⌋₊, ((lapN d) ^ r).apply v x = 0) {n : ℤ}
    (hn : ((|n| : ℤ) : ℝ) ≤ N) :
    ∀ x ∈ cube d ⌊N⌋₊, ∃ p : Polynomial ℝ, p.natDegree ≤ r - 1 ∧
      ∀ s : ℝ, (chebOp (lapN d) s |n|).apply v x = p.eval s := by
  intro x hx
  have hnM : n.natAbs ≤ ⌊N⌋₊ := Homogenization.Products.natAbs_le_floor hn
  have hMM : ⌊N⌋₊ + ⌊N⌋₊ ≤ ⌊2 * N⌋₊ := Homogenization.Products.floor_add_floor_le hN le_rfl
  have hloc : Homogenization.Products.Loc (lapN d) 1 := Homogenization.Products.loc_smul _ Homogenization.Products.loc_lap
  -- `𝒯_{|n|}(1 + sY) = Q(sY)` with `Q = 𝒯_{|n|}(1 + X)` of degree at most `|n| ≤ ⌊N⌋`
  set Q : Polynomial ℝ := (Polynomial.Chebyshev.T ℝ |n|).comp (1 + Polynomial.X) with hQ
  have hQdeg : Q.natDegree < ⌊N⌋₊ + 1 := by
    have h1 : (1 + Polynomial.X : Polynomial ℝ).natDegree = 1 := by
      rw [add_comm, ← Polynomial.C_1, Polynomial.natDegree_X_add_C]
    have h2 : Q.natDegree ≤ (Polynomial.Chebyshev.T ℝ |n|).natDegree *
        (1 + Polynomial.X : Polynomial ℝ).natDegree := Polynomial.natDegree_comp_le
    rw [h1, mul_one, Polynomial.Chebyshev.natDegree_T, Int.natAbs_abs] at h2
    omega
  have hval : ∀ s : ℝ, (chebOp (lapN d) s |n|).apply v x =
      ∑ a ∈ Finset.range (⌊N⌋₊ + 1), Q.coeff a * ((lapN d) ^ a).apply v x * s ^ a := by
    intro s
    have e : chebOp (lapN d) s |n| = Polynomial.aeval (s • lapN d) Q := by
      rw [hQ, Polynomial.aeval_comp, map_add, map_one, Polynomial.aeval_X]
      rfl
    rw [e, Polynomial.aeval_eq_sum_range' hQdeg, Op.apply_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [smul_pow, Op.apply_smul, Op.apply_smul]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  -- for `r ≤ a ≤ ⌊N⌋`, `Δ^a v = Δ^{a-r}(Δ^r v)` vanishes on `Q_N`
  have hzero : ∀ a, a ≤ ⌊N⌋₊ → r ≤ a → ((lapN d) ^ a).apply v x = 0 := by
    intro a ha hra
    rw [show (lapN d) ^ a = (lapN d) ^ (a - r) * (lapN d) ^ r by
      rw [← pow_add, Nat.sub_add_cancel hra], Op.apply_mul,
      Homogenization.Products.loc_pow hloc (a - r) ⌊N⌋₊ _ 0
        (fun y hy => hv y (Homogenization.Products.cube_mono (by omega) hy)) x hx,
      Op.OpAlg.apply_zero_fun]
    rfl
  refine ⟨∑ a ∈ (Finset.range (⌊N⌋₊ + 1)).filter (· < r),
    Polynomial.C (Q.coeff a * ((lapN d) ^ a).apply v x) * Polynomial.X ^ a, ?_, ?_⟩
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun a ha => ?_
    rw [Finset.mem_filter] at ha
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
  · intro s
    rw [hval, Polynomial.eval_finsetSum]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [Finset.sum_filter_of_ne]
    intro a ha hne
    by_contra hlt
    apply hne
    rw [hzero a (by rw [Finset.mem_range] at ha; omega) (not_lt.mp hlt)]
    ring

/-- `φ(s) = |Q_N|⁻¹ Σ_{x ∈ Q_N} (𝒯_{|n|}(I + sΔ) v)(x)²`. -/
private theorem phiCheb_eq (v : Pt d → ℝ) (N : ℝ) (n : ℤ) (s : ℝ) :
    phiCheb v N n s = ((cube d ⌊N⌋₊).card : ℝ)⁻¹ *
      ∑ x ∈ cube d ⌊N⌋₊, (chebOp (lapN d) s |n|).apply v x ^ 2 := by
  unfold phiCheb avgL2
  rw [Real.sq_sqrt (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))]

end AnalyticityAux

/-- Step 2: if `Δ^r v = 0` on `Q_{2N}^d` and `|n| ≤ N`, then `φ` is a polynomial of degree at most
`2r - 2`. -/
theorem phi_poly {N : ℝ} (hN : 0 ≤ N) {r : ℕ} (hr : 1 ≤ r) (v : Pt d → ℝ)
    (hv : ∀ x ∈ cube d ⌊2 * N⌋₊, ((lapN d) ^ r).apply v x = 0) {n : ℤ} (hn : ((|n| : ℤ) : ℝ) ≤ N) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ 2 * r - 2 ∧ ∀ s : ℝ, phiCheb v N n s = p.eval s := by
  have hP : ∀ x, ∃ p : Polynomial ℝ, p.natDegree ≤ r - 1 ∧
      (x ∈ cube d ⌊N⌋₊ → ∀ s : ℝ, (chebOp (lapN d) s |n|).apply v x = p.eval s) := by
    intro x
    by_cases hx : x ∈ cube d ⌊N⌋₊
    · obtain ⟨p, hp, hps⟩ := AnalyticityAux.cheb_value_poly hN hr v hv hn x hx
      exact ⟨p, hp, fun _ => hps⟩
    · exact ⟨0, by simp, fun h => absurd h hx⟩
  choose P hPdeg hPeval using hP
  refine ⟨Polynomial.C (((cube d ⌊N⌋₊).card : ℝ)⁻¹) * ∑ x ∈ cube d ⌊N⌋₊, P x ^ 2, ?_, fun s => ?_⟩
  · refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun x _ => ?_
    refine (Polynomial.natDegree_pow_le).trans ?_
    have := hPdeg x
    omega
  · rw [AnalyticityAux.phiCheb_eq, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_finsetSum]
    congr 1
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Polynomial.eval_pow, hPeval x hx s]

/-- Step 2: `𝒯_{|n|}(I + sΔ)` is a contraction of `ℓ²(ℤ^d)` for `0 ≤ s ≤ 1`, and its values on
`Q_N^d` depend only on `v` on `Q_{2N}^d`; so `φ(s) ≤ ‖v‖²_{L²(Q_{2N}^d)} / |Q_N^d|`. -/
theorem phi_contraction {N : ℝ} (hN : 0 ≤ N) (v : Pt d → ℝ) {n : ℤ}
    (hn : ((|n| : ℤ) : ℝ) ≤ N) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    phiCheb v N n s ≤ l2Norm (cube d ⌊2 * N⌋₊) v ^ 2 / (cube d ⌊N⌋₊).card := by
  have hmain : l2Norm (cube d ⌊N⌋₊) ((chebOp (lapN d) s |n|).apply v) ≤
      l2Norm (cube d ⌊2 * N⌋₊) v := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · -- for `d = 0` the operator is the identity
      have h : lapN 0 = 0 := by simp [lapN, lapOp]
      have e : chebOp (lapN 0) s |n| = 1 := by
        rw [chebOp, h, smul_zero, add_zero]
        have h1 := Polynomial.aeval_algebraMap_apply (Op 0) (1 : ℝ) (Polynomial.Chebyshev.T ℝ |n|)
        rw [map_one] at h1
        rw [h1, Polynomial.coe_aeval_eq_eval, Polynomial.Chebyshev.T_eval_one, map_one]
      rw [e, Op.apply_one]
      refine Real.sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => sq_nonneg _)
      exact Homogenization.Products.cube_mono (Nat.floor_le_floor (by linarith))
    · -- `I + sΔ = I + s' L` with `s' = -s/(2d) ∈ [-1/(2d), 0]`
      have hd' : (0 : ℝ) < d := by exact_mod_cast hd
      have e : chebOp (lapN d) s |n| = chebOp (lapOp d) (s * -(2 * (d : ℝ))⁻¹) |n| := by
        rw [chebOp, chebOp, lapN, smul_smul]
      rw [e]
      refine Homogenization.cheb_truncation hd N n hn _ ?_ ?_ v
      · rw [one_div, mul_neg]
        refine neg_le_neg ?_
        exact mul_le_of_le_one_left (by positivity) hs1
      · exact mul_nonpos_of_nonneg_of_nonpos hs0 (neg_nonpos.mpr (by positivity))
  have h0 : 0 ≤ l2Norm (cube d ⌊N⌋₊) ((chebOp (lapN d) s |n|).apply v) := Real.sqrt_nonneg _
  have hsq := pow_le_pow_left₀ h0 hmain 2
  have e : l2Norm (cube d ⌊N⌋₊) ((chebOp (lapN d) s |n|).apply v) ^ 2 =
      ∑ x ∈ cube d ⌊N⌋₊, (chebOp (lapN d) s |n|).apply v x ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [AnalyticityAux.phiCheb_eq, div_eq_inv_mul, ← e]
  exact mul_le_mul_of_nonneg_left hsq (by positivity)

/-- Step 2: the Remez inequality, Lemma 2.1, with `J = [-d, 1]` and `E = [0, 1]`:
`φ(-d) ≤ (4(d+1))^{2r-2} ‖v‖²_{L²(Q_{2N}^d)} / |Q_N^d|`. -/
theorem phi_remez (hd : 1 ≤ d) {N : ℝ} (hN : 0 ≤ N) {r : ℕ} (hr : 1 ≤ r) (v : Pt d → ℝ)
    (hv : ∀ x ∈ cube d ⌊2 * N⌋₊, ((lapN d) ^ r).apply v x = 0) {n : ℤ} (hn : ((|n| : ℤ) : ℝ) ≤ N) :
    phiCheb v N n (-(d : ℝ)) ≤
      (4 * ((d : ℝ) + 1)) ^ (2 * r - 2) * (l2Norm (cube d ⌊2 * N⌋₊) v ^ 2 / (cube d ⌊N⌋₊).card) := by
  have _ := hd
  obtain ⟨p, hp, hpeval⟩ := phi_poly hN hr v hv hn
  set M := l2Norm (cube d ⌊2 * N⌋₊) v ^ 2 / (cube d ⌊N⌋₊).card with hMdef
  have hbound : ∀ s ∈ Set.Icc (0 : ℝ) 1, |p.eval s| ≤ M := by
    intro s hs
    have h0 : 0 ≤ phiCheb v N n s := sq_nonneg _
    rw [← hpeval, abs_of_nonneg h0]
    exact phi_contraction hN v hn hs.1 hs.2
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hsub : Set.Icc (0 : ℝ) 1 ⊆ Set.Icc (-(d : ℝ)) 1 :=
    Set.Icc_subset_Icc (by linarith) le_rfl
  have hvol : (volume (Set.Icc (0 : ℝ) 1)).toReal = 1 := by simp
  have hpos : 0 < volume (Set.Icc (0 : ℝ) 1) := by simp
  have hmem : -(d : ℝ) ∈ Set.Icc (-(d : ℝ)) 1 := ⟨le_rfl, by linarith⟩
  have hrem := lemma_2_1 p hp _ hsub measurableSet_Icc hpos hbound _ hmem
  have hK : 4 * (1 - -(d : ℝ)) / (volume (Set.Icc (0 : ℝ) 1)).toReal = 4 * ((d : ℝ) + 1) := by
    rw [hvol]; ring
  rw [hK] at hrem
  rw [hpeval]
  exact (le_abs_self _).trans hrem

namespace AnalyticityAux

/-- One slice of (2.2): `‖W(·, n)‖²_{L²(Q_N)} ≤ [4(d+1)]^{2r-2} ‖v‖²_{L²(Q_{2N})}` for `|n| ≤ N`. -/
private theorem slice_sum_le (hd : 1 ≤ d) {N : ℝ} (hN : 0 ≤ N) {r : ℕ} (hr : 1 ≤ r) (v : Pt d → ℝ)
    (hv : ∀ x ∈ cube d ⌊2 * N⌋₊, ((lapN d) ^ r).apply v x = 0) {n : ℤ}
    (hn : ((|n| : ℤ) : ℝ) ≤ N) :
    ∑ x ∈ cube d ⌊N⌋₊, chebExt (lapOp d) v (extPt x n) ^ 2 ≤
      (4 * ((d : ℝ) + 1)) ^ (2 * r - 2) * l2Norm (cube d ⌊2 * N⌋₊) v ^ 2 := by
  have h := phi_remez hd hN hr v hv hn
  have hQ : (0 : ℝ) < (cube d ⌊N⌋₊).card := by
    rw [Homogenization.Products.card_cube]; positivity
  have e : ∑ x ∈ cube d ⌊N⌋₊, chebExt (lapOp d) v (extPt x n) ^ 2 =
      ((cube d ⌊N⌋₊).card : ℝ) * phiCheb v N n (-(d : ℝ)) := by
    rw [phiCheb_eq, mul_inv_cancel_left₀ hQ.ne']
    exact Finset.sum_congr rfl fun x _ => by rw [chebExt_eq]
  rw [e]
  refine (mul_le_mul_of_nonneg_left h hQ.le).trans (le_of_eq ?_)
  field_simp

/-- Averaging the slices `|n| ≤ ⌊N⌋`: if `‖v‖²_{L²(Q_{2N})} ≤ 3^d |Q_N| B²`, then
`‖W‖_{L̲²(Q_N^{d+1})} ≤ K^r B`. -/
private theorem avg_extension_le (hd : 1 ≤ d) {N : ℝ} (hN : 0 ≤ N) {r : ℕ} (hr : 1 ≤ r)
    (v : Pt d → ℝ) (hv : ∀ x ∈ cube d ⌊2 * N⌋₊, ((lapN d) ^ r).apply v x = 0) {B : ℝ} (hB : 0 ≤ B)
    (hvB : l2Norm (cube d ⌊2 * N⌋₊) v ^ 2 ≤ 3 ^ d * (cube d ⌊N⌋₊).card * B ^ 2) :
    avgL2 (cube (d + 1) ⌊N⌋₊) (chebExt (lapOp d) v) ≤ extK d ^ r * B := by
  set m := ⌊N⌋₊ with hm
  set K₀ : ℝ := 4 * ((d : ℝ) + 1) with hK₀
  have hK₀1 : 1 ≤ K₀ := by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  have hQ : ((cube d m).card : ℝ) = (2 * (m : ℝ) + 1) ^ d := Homogenization.Products.card_cube d m
  -- each slice
  have hslice : ∀ k ∈ Finset.Icc (-(m : ℤ)) m,
      ∑ x ∈ cube d m, chebExt (lapOp d) v (extPt x k) ^ 2 ≤
        K₀ ^ (2 * r - 2) * (3 ^ d * (cube d m).card * B ^ 2) := by
    intro k hk
    have hkN : ((|k| : ℤ) : ℝ) ≤ N := by
      have h1 : |k| ≤ (m : ℤ) := abs_le.mpr (Finset.mem_Icc.mp hk)
      have h2 : ((m : ℤ) : ℝ) ≤ N := by
        rw [Int.cast_natCast]; exact Nat.floor_le hN
      calc ((|k| : ℤ) : ℝ) ≤ ((m : ℤ) : ℝ) := by exact_mod_cast h1
        _ ≤ N := h2
    exact (slice_sum_le hd hN hr v hv hkN).trans
      (mul_le_mul_of_nonneg_left hvB (by positivity))
  -- sum over the `2m + 1` slices
  have hsum : ∑ y ∈ cube (d + 1) m, chebExt (lapOp d) v y ^ 2 ≤
      (2 * (m : ℝ) + 1) * (K₀ ^ (2 * r - 2) * (3 ^ d * (cube d m).card * B ^ 2)) := by
    rw [Homogenization.Products.sum_cube_succ, Finset.sum_comm]
    calc _ ≤ ∑ _k ∈ Finset.Icc (-(m : ℤ)) m, K₀ ^ (2 * r - 2) * (3 ^ d * (cube d m).card * B ^ 2) :=
          Finset.sum_le_sum hslice
      _ = _ := by
        rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
        have : ((m : ℤ) + 1 - -(m : ℤ)).toNat = 2 * m + 1 := by omega
        rw [this]
        push_cast
        ring
  have hC1 : ((cube (d + 1) m).card : ℝ) = (2 * (m : ℝ) + 1) * (cube d m).card := by
    rw [Homogenization.Products.card_cube, hQ, pow_succ']
  -- `3^d [4(d+1)]^{2r-2} ≤ K^{2r}`
  have hK : 3 ^ d * K₀ ^ (2 * r - 2) ≤ (extK d ^ r) ^ 2 := by
    have e : (extK d ^ r) ^ 2 = (((3 : ℝ) ^ ((d : ℝ) / 2)) ^ 2) ^ r * K₀ ^ (2 * r) := by
      rw [extK, ← hK₀, ← pow_mul, ← pow_mul, mul_pow, mul_comm r 2]
    have h3 : ((3 : ℝ) ^ ((d : ℝ) / 2)) ^ 2 = 3 ^ d := by
      rw [← Real.rpow_natCast ((3 : ℝ) ^ ((d : ℝ) / 2)) 2, ← Real.rpow_mul (by norm_num),
        show (d : ℝ) / 2 * ((2 : ℕ) : ℝ) = (d : ℝ) by push_cast; ring, Real.rpow_natCast]
    rw [e, h3]
    exact mul_le_mul (le_self_pow₀ (one_le_pow₀ (by norm_num)) (by omega))
      (pow_le_pow_right₀ hK₀1 (by omega)) (by positivity) (by positivity)
  have hcard : (0 : ℝ) < (cube d m).card := by rw [hQ]; positivity
  have hmain : ((cube (d + 1) m).card : ℝ)⁻¹ * ∑ y ∈ cube (d + 1) m, chebExt (lapOp d) v y ^ 2 ≤
      (extK d ^ r * B) ^ 2 := by
    rw [hC1]
    refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans ?_
    have e : ((2 * (m : ℝ) + 1) * (cube d m).card)⁻¹ *
        ((2 * (m : ℝ) + 1) * (K₀ ^ (2 * r - 2) * (3 ^ d * (cube d m).card * B ^ 2))) =
        (3 ^ d * K₀ ^ (2 * r - 2)) * B ^ 2 := by
      have : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
      field_simp
    rw [e, mul_pow (extK d ^ r)]
    exact mul_le_mul_of_nonneg_right hK (sq_nonneg B)
  have hK0 : 0 ≤ extK d ^ r := by
    unfold extK
    positivity
  unfold avgL2
  calc _ ≤ Real.sqrt ((extK d ^ r * B) ^ 2) := Real.sqrt_le_sqrt hmain
    _ = extK d ^ r * B := Real.sqrt_sq (mul_nonneg hK0 hB)

end AnalyticityAux

/-- (2.2): `‖W‖_{L̲²(Q_N^{d+1})} ≤ K^r ‖v‖_{L^∞(Q_{3N}^d)}`, `K = 3^{d/2} · 4(d+1)`. -/
theorem eq_2_2 (hd : 1 ≤ d) {N : ℝ} (hN : 0 ≤ N) {r : ℕ} (hr : 1 ≤ r) (v : Pt d → ℝ)
    (hv : ∀ x ∈ cube d ⌊3 * N⌋₊, ((lapN d) ^ r).apply v x = 0) :
    avgL2 (cube (d + 1) ⌊N⌋₊) (chebExt (lapOp d) v) ≤ extK d ^ r * linfNorm (cube d ⌊3 * N⌋₊) v := by
  have hsub : cube d ⌊2 * N⌋₊ ⊆ cube d ⌊3 * N⌋₊ :=
    Homogenization.Products.cube_mono (Nat.floor_le_floor (by linarith))
  set M := linfNorm (cube d ⌊3 * N⌋₊) v with hMdef
  have hM0 : 0 ≤ M := NNReal.coe_nonneg _
  refine AnalyticityAux.avg_extension_le hd hN hr v (fun x hx => hv x (hsub hx)) hM0 ?_
  have hvM : ∀ x ∈ cube d ⌊3 * N⌋₊, v x ^ 2 ≤ M ^ 2 := by
    intro x hx
    have h1 : ‖v x‖₊ ≤ (cube d ⌊3 * N⌋₊).sup fun x => ‖v x‖₊ :=
      Finset.le_sup (f := fun x => ‖v x‖₊) hx
    have h2 : |v x| ≤ M := by
      have := NNReal.coe_le_coe.mpr h1
      rw [coe_nnnorm, Real.norm_eq_abs] at this
      exact this
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  -- `‖v‖²_{L²(Q_{2N})} ≤ |Q_{2N}| ‖v‖²_∞` and `|Q_{2N}| ≤ 3^d |Q_N|`
  have hcard : ((cube d ⌊2 * N⌋₊).card : ℝ) ≤ 3 ^ d * (cube d ⌊N⌋₊).card := by
    rw [Homogenization.Products.card_cube, Homogenization.Products.card_cube, ← mul_pow]
    have hfl : ⌊2 * N⌋₊ ≤ 2 * ⌊N⌋₊ + 1 := by
      have h1 := Nat.lt_floor_add_one N
      have h2 : ⌊2 * N⌋₊ < 2 * ⌊N⌋₊ + 2 := by
        rw [Nat.floor_lt (by linarith)]
        push_cast
        linarith
      omega
    have : (⌊2 * N⌋₊ : ℝ) ≤ 2 * ⌊N⌋₊ + 1 := by exact_mod_cast hfl
    exact pow_le_pow_left₀ (by positivity) (by linarith) d
  rw [l2Norm, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  calc ∑ x ∈ cube d ⌊2 * N⌋₊, v x ^ 2 ≤ ∑ _x ∈ cube d ⌊2 * N⌋₊, M ^ 2 :=
        Finset.sum_le_sum fun x hx => hvM x (hsub hx)
    _ = (cube d ⌊2 * N⌋₊).card * M ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 3 ^ d * (cube d ⌊N⌋₊).card * M ^ 2 := mul_le_mul_of_nonneg_right hcard (sq_nonneg _)

namespace AnalyticityAux

/-- Lemma A.1 on `ℤ^{d+1}` at scale `N/3`, with accuracy `α`. -/
private theorem approx_third (d : ℕ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ ρ * N →
      ∀ W : Pt (d + 1) → ℝ, (∀ y, discreteLaplacian W y = 0) →
        ∃ P : MvPolynomial (Fin (d + 1)) ℝ, P.totalDegree ≤ m ∧
          ∀ y ∈ cube (d + 1) ⌊ρ * N⌋₊, |W y - evalZ P y| ≤
            α ^ m * avgL2 (cube (d + 1) ⌊N⌋₊) W := by
  obtain ⟨c, hc, R₀, hR⟩ := Homogenization.lemma_2_1 (d := d + 1) (by omega) α hα0 hα1
  refine ⟨c / 3, by positivity, 3 * R₀, fun N hN m hm hmN W hW => ?_⟩
  have e : c / 3 * N = c * (N / 3) := by ring
  have h3 : 3 * (N / 3) = N := by ring
  obtain ⟨P, hPdeg, hP⟩ := hR (N / 3) (by linarith) m hm (e ▸ hmN) W (fun y _ => hW y)
  refine ⟨P, hPdeg, fun y hy => ?_⟩
  rw [e] at hy
  have := hP y hy
  rwa [h3] at this

/-- `K ≥ 1`. -/
private theorem one_le_extK (d : ℕ) : 1 ≤ extK d := by
  have h1 : (1 : ℝ) ≤ (3 : ℝ) ^ ((d : ℝ) / 2) := Real.one_le_rpow (by norm_num) (by positivity)
  have h2 : (1 : ℝ) ≤ 4 * ((d : ℝ) + 1) := by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  exact one_le_mul_of_one_le_of_one_le h1 h2

end AnalyticityAux

/-- Step 3, first inequality: Lemma A.1 on `ℤ^{d+1}` (at scale `N/3`, with `α = (2K²)⁻¹`) gives,
for a harmonic `W` on `ℤ^{d+1}`, a polynomial `P̃` of total degree at most `m` with
`‖W - P̃‖_{L^∞(Q_{ρN}^{d+1})} ≤ (2K²)^{-m} ‖W‖_{L̲²(Q_N^{d+1})}`. -/
theorem step_3_approx (hd : 1 ≤ d) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ ρ * N →
      ∀ W : Pt (d + 1) → ℝ, (∀ y, discreteLaplacian W y = 0) →
        ∃ P : MvPolynomial (Fin (d + 1)) ℝ, P.totalDegree ≤ m ∧
          ∀ y ∈ cube (d + 1) ⌊ρ * N⌋₊, |W y - evalZ P y| ≤
            (2 * extK d ^ 2)⁻¹ ^ m * avgL2 (cube (d + 1) ⌊N⌋₊) W := by
  have _ := hd
  have hK := AnalyticityAux.one_le_extK d
  have h2 : (2 : ℝ) ≤ 2 * extK d ^ 2 := by
    have := one_le_pow₀ (n := 2) hK
    linarith
  exact AnalyticityAux.approx_third d (by positivity) (inv_lt_one_of_one_lt₀ (by linarith))

namespace AnalyticityAux

/-- Step 3, conclusion: restrict to the slice `n = 0`. If `P̃` approximates `W` with accuracy
`(2CK²)⁻¹` and `‖W‖_{L̲²(Q_N^{d+1})} ≤ K^r B`, then `P = P̃(·, 0)` approximates `v` with accuracy
`(2C)⁻¹`, since `r ≤ m + 1 ≤ 2m`. -/
private theorem restrict_approx {C : ℝ} (hC : 1 ≤ C) {N ρ : ℝ} {m r : ℕ} (hm : 1 ≤ m)
    (hrm : r ≤ m + 1) (v : Pt d → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hW : avgL2 (cube (d + 1) ⌊N⌋₊) (chebExt (lapOp d) v) ≤ extK d ^ r * B)
    (P : MvPolynomial (Fin (d + 1)) ℝ) (hPdeg : P.totalDegree ≤ m)
    (hP : ∀ y ∈ cube (d + 1) ⌊ρ * N⌋₊, |chebExt (lapOp d) v y - evalZ P y| ≤
      (2 * C * extK d ^ 2)⁻¹ ^ m * avgL2 (cube (d + 1) ⌊N⌋₊) (chebExt (lapOp d) v)) :
    ∃ Q : MvPolynomial (Fin d) ℝ, Q.totalDegree ≤ m ∧
      ∀ x ∈ cube d ⌊ρ * N⌋₊, |v x - evalZ Q x| ≤ (2 * C)⁻¹ ^ m * B := by
  have hK := one_le_extK d
  have hK0 : 0 < extK d := by linarith
  have hC0 : 0 < C := by linarith
  refine ⟨Homogenization.Products.restrictLast P,
    (Homogenization.Products.totalDegree_restrictLast P).trans hPdeg, fun x hx => ?_⟩
  have h1 := hP _ (Homogenization.Products.extPt_mem_cube hx (n := 0) (by simp))
  rw [Homogenization.chebExt_zero] at h1
  rw [Homogenization.Products.evalZ_restrictLast]
  have hpow : (2 * C * extK d ^ 2)⁻¹ ^ m * extK d ^ r ≤ (2 * C)⁻¹ ^ m := by
    have hKr : extK d ^ r ≤ (extK d ^ 2) ^ m := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ hK (by omega)
    rw [mul_inv, mul_pow, mul_assoc]
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [inv_pow, inv_mul_le_iff₀ (by positivity), mul_one]
    exact hKr
  calc |v x - evalZ P (extPt x 0)|
      ≤ (2 * C * extK d ^ 2)⁻¹ ^ m * avgL2 (cube (d + 1) ⌊N⌋₊) (chebExt (lapOp d) v) := h1
    _ ≤ (2 * C * extK d ^ 2)⁻¹ ^ m * (extK d ^ r * B) :=
        mul_le_mul_of_nonneg_left hW (by positivity)
    _ = (2 * C * extK d ^ 2)⁻¹ ^ m * extK d ^ r * B := by ring
    _ ≤ (2 * C)⁻¹ ^ m * B := mul_le_mul_of_nonneg_right hpow hB

end AnalyticityAux

/-- **Lemma 2.2.** There are `ρ > 0` and `N₀`, depending only on `d`, such that for `N ≥ N₀`,
integers `1 ≤ m ≤ ρN` and `1 ≤ r ≤ m + 1`, and `v` with `Δ^r v = 0` in `Q_{3N}`, there is a real
polynomial `P` of total degree at most `m` with `‖v - P‖_{L^∞(Q_{ρN})} ≤ 2^{-m} ‖v‖_{L^∞(Q_{3N})}`. -/
theorem lemma_2_2 (hd : 1 ≤ d) : ∃ ρ : ℝ, 0 < ρ ∧ ∃ N₀ : ℝ, PolyApprox (lapN d) (1 / 2) ρ N₀ := by
  obtain ⟨ρ, hρ, N₀, h⟩ := step_3_approx hd
  refine ⟨ρ, hρ, max N₀ 0, fun N hN m r hm hmN hr hrm v hv => ?_⟩
  have hN0 : 0 ≤ N := le_trans (le_max_right _ _) hN
  obtain ⟨P, hPdeg, hP⟩ := h N (le_trans (le_max_left _ _) hN) m hm hmN (chebExt (lapOp d) v)
    (Homogenization.chebExt_harmonic v)
  have e : (2 * extK d ^ 2)⁻¹ = (2 * 1 * extK d ^ 2)⁻¹ := by rw [mul_one]
  rw [e] at hP
  have e2 : (1 / 2 : ℝ) = (2 * 1)⁻¹ := by norm_num
  rw [e2]
  exact AnalyticityAux.restrict_approx le_rfl hm hrm v (NNReal.coe_nonneg _)
    (eq_2_2 hd hN0 hr v hv) P hPdeg hP

/-- (2.2) with `L̲²` data (integer `N`), as used in the proof of Lemma 4.2, Step 3:
`‖W‖_{L̲²(Q_N^{d+1})} ≤ K^r ‖v‖_{L̲²(Q_{3N}^d)}`. -/
theorem eq_2_2_avg (hd : 1 ≤ d) (N : ℕ) {r : ℕ} (hr : 1 ≤ r) (v : Pt d → ℝ)
    (hv : ∀ x ∈ cube d (3 * N), ((lapN d) ^ r).apply v x = 0) :
    avgL2 (cube (d + 1) N) (chebExt (lapOp d) v) ≤ extK d ^ r * avgL2 (cube d (3 * N)) v := by
  have h3 : ⌊3 * (N : ℝ)⌋₊ = 3 * N := by
    rw [show 3 * (N : ℝ) = ((3 * N : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]
  have h2 : ⌊2 * (N : ℝ)⌋₊ = 2 * N := by
    rw [show 2 * (N : ℝ) = ((2 * N : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]
  have hsub : cube d (2 * N) ⊆ cube d (3 * N) := Homogenization.Products.cube_mono (by omega)
  have key := AnalyticityAux.avg_extension_le hd (N := (N : ℝ)) (Nat.cast_nonneg N) hr v
    (fun x hx => hv x (hsub (by rwa [h2] at hx))) (B := avgL2 (cube d (3 * N)) v)
    (Real.sqrt_nonneg _) ?_
  · rwa [Nat.floor_natCast] at key
  -- `‖v‖²_{L²(Q_{2N})} ≤ |Q_{3N}| ‖v‖²_{L̲²(Q_{3N})}` and `|Q_{3N}| ≤ 3^d |Q_N|`
  rw [h2, Nat.floor_natCast]
  have hQ3 : (0 : ℝ) < (cube d (3 * N)).card := by rw [Homogenization.Products.card_cube]; positivity
  have hcard : ((cube d (3 * N)).card : ℝ) ≤ 3 ^ d * (cube d N).card := by
    rw [Homogenization.Products.card_cube, Homogenization.Products.card_cube, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ d
    push_cast
    linarith
  have havg : avgL2 (cube d (3 * N)) v ^ 2 =
      ((cube d (3 * N)).card : ℝ)⁻¹ * ∑ x ∈ cube d (3 * N), v x ^ 2 :=
    Real.sq_sqrt (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  rw [l2Norm, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  calc ∑ x ∈ cube d (2 * N), v x ^ 2 ≤ ∑ x ∈ cube d (3 * N), v x ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
    _ = (cube d (3 * N)).card * avgL2 (cube d (3 * N)) v ^ 2 := by
        rw [havg, mul_inv_cancel_left₀ hQ3.ne']
    _ ≤ 3 ^ d * (cube d N).card * avgL2 (cube d (3 * N)) v ^ 2 :=
        mul_le_mul_of_nonneg_right hcard (sq_nonneg _)

/-- Lemma 2.2 with `‖v‖_{L̲²(Q_{3N})}` in place of `‖v‖_{L^∞(Q_{3N})}` and `(2C)^{-m}` in place of
`2^{-m}`, for integer `N` (proof of Lemma 4.2, Step 3: "The proof of Lemma 2.2 gives its conclusion
with `‖v‖_{L̲²(Q_{3N})}` …; applying Lemma A.1 there with accuracy `(2CK²)⁻¹` … replaces the factor
`2^{-m}` by `(2C)^{-m}`"; the paper restricts this to integer `N`). -/
theorem lemma_2_2_avg (hd : 1 ≤ d) {C : ℝ} (hC : 1 ≤ C) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ m r : ℕ, 1 ≤ m → (m : ℝ) ≤ ρ * N → 1 ≤ r →
      r ≤ m + 1 → ∀ v : Pt d → ℝ, (∀ x ∈ cube d (3 * N), ((lapN d) ^ r).apply v x = 0) →
        ∃ P : MvPolynomial (Fin d) ℝ, P.totalDegree ≤ m ∧
          ∀ x ∈ cube d ⌊ρ * N⌋₊, |v x - evalZ P x| ≤ (2 * C)⁻¹ ^ m * avgL2 (cube d (3 * N)) v := by
  have hK := AnalyticityAux.one_le_extK d
  have h2 : (2 : ℝ) ≤ 2 * C * extK d ^ 2 := by
    have := one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ (n := 2) hK)
    linarith
  obtain ⟨ρ, hρ, N₀, h⟩ := AnalyticityAux.approx_third d (α := (2 * C * extK d ^ 2)⁻¹)
    (by positivity) (inv_lt_one_of_one_lt₀ (by linarith))
  refine ⟨ρ, hρ, ⌈N₀⌉₊, fun N hN m r hm hmN hr hrm v hv => ?_⟩
  have hNR : N₀ ≤ (N : ℝ) := (Nat.le_ceil N₀).trans (by exact_mod_cast hN)
  obtain ⟨P, hPdeg, hP⟩ := h N hNR m hm hmN (chebExt (lapOp d) v) (Homogenization.chebExt_harmonic v)
  have hW : avgL2 (cube (d + 1) ⌊(N : ℝ)⌋₊) (chebExt (lapOp d) v) ≤
      extK d ^ r * avgL2 (cube d (3 * N)) v := by
    rw [Nat.floor_natCast]
    exact eq_2_2_avg hd N hr v hv
  exact AnalyticityAux.restrict_approx hC hm hrm v (Real.sqrt_nonneg _) hW P hPdeg hP

end StationaryHarmonic.Lattice
