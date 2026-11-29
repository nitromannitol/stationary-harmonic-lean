import StationaryHarmonic.Lattice.Analyticity
import StationaryHarmonic.Homogenization.Growth
import StationaryHarmonic.Homogenization.Edges
import StationaryHarmonic.Homogenization.Lattice

/-!
# Section 3: proof of Theorem 1.2; Theorem 1.1

Paper: Section 3 (Lemma 3.1, the proof of Theorem 1.2 with its
constants, Steps 1–2, (3.1) and (3.2)), Theorem 1.2 (Section 1.1), and Theorem 1.1 with its proof
from Theorem 1.2 (Section 1.1).

The proof of Theorem 1.2 uses only the conclusion of Lemma 2.2 (`PolyApprox S (1/2) ρ N₁`) and,
in Step 1, that `S` is a finite linear combination of translations; the proof of Theorem 1.3 repeats
it for `S = det H` ("with `S` in place of `Δ` and Lemma 4.2 in place of Lemma 2.2"). So Steps 1–2 and
`growth_of_approx` are stated for any `S : Op d` with that conclusion, with `ρ ≤ 1`, the paper's
`m = ⌊pρN/2⌋` (`mGrowth`), `k = ⌊γm⌋` for every small `γ = γ(d, p) > 0`, `b = (ρ log 2)/8` and
`E = {x ∈ Q_{3N} : |u(x)| > e^{bpN}}` (`bigSet`). "Selecting `γ` small enough" is the quantifier
`∀ γ ∈ (0, γ₁]`.

| Lean | Paper |
| --- | --- |
| `lemma_3_1` | **Lemma 3.1** (discrete Remez inequality in boxes) |
| `growth_step_1` | Step 1: `F` of degree `≤ k` in each variable, `F = 0` on `E`, `max_{[-3N,3N]^d} |F| = 1`, with (3.1) and (3.2) |
| `growth_step_2` | Step 2: (3.1), (3.2) and the hypothesis of Theorem 1.2 are contradictory |
| `growth_of_approx` | the proof of Theorem 1.2, for `S u = 0` and any `S` with the conclusion of Lemma 2.2 |
| `theorem_1_2` | **Theorem 1.2** (all the edges of `Q_{ρN}`; same statement as `Homogenization.theorem_1_2_edges`) |
| `deduction_edges` | the proof of Theorem 1.1 assuming Theorem 1.2: the average `2p` over the `d` directions and the edges of `Q_{ρN}`, any threshold `g(N) → ∞` |
| `theorem_1_1` | **Theorem 1.1** (same statement as `Homogenization.theorem_1_1`) |

Tools: `Homogenization.lemma_4_1` (the discrete Remez inequality, for `Q_q`, `n = 2q + 1`),
`Homogenization.vanishing_poly`, `Homogenization.eq_3_1` (the induction giving `S^{dk+1}(Fu) = 0`), `Homogenization.allEdgesIn`,
`Homogenization.exists_dir_of_allEdgesIn`, `LSA.card_sign_changes_le` (roots on a line). Some private helpers
in `GrowthAux` are copied or adapted from the private helpers of `Homogenization/Growth.lean` (`GrowthAux`) and
`Homogenization/Lattice.lean` (`LatticeAux`); `Homogenization.deduction` itself is not used.
-/

noncomputable section

open Finset MeasureTheory Filter

namespace StationaryHarmonic.Lattice

open StationaryHarmonic.LSA (discreteLaplacian)
open StationaryHarmonic.Homogenization (allEdgesIn)

variable {d : ℕ}

namespace GrowthAux

/-- The conclusion of Lemma 2.2 persists for smaller `ρ`. -/
theorem polyApprox_mono {S : Op d} {α ρ ρ' N₀ : ℝ} (h : PolyApprox S α ρ N₀) (hρ : ρ' ≤ ρ) :
    PolyApprox S α ρ' (max N₀ 0) := by
  intro N hN m r hm hmN hr hrm v hv
  have hN0 : 0 ≤ N := le_trans (le_max_right _ _) hN
  have hle : ρ' * N ≤ ρ * N := mul_le_mul_of_nonneg_right hρ hN0
  obtain ⟨P, hP, hPv⟩ := h N (le_trans (le_max_left _ _) hN) m r hm (hmN.trans hle) hr hrm v hv
  exact ⟨P, hP, fun x hx => hPv x (Homogenization.Products.cube_mono (Nat.floor_le_floor hle) hx)⟩

end GrowthAux

/-- **Lemma 3.1.** Let `1 ≤ R ≤ N` and `0 < δ ≤ 1`, let `A ⊆ Q_R` contain at least a fraction `δ` of
the sites of `Q_R`, and let `F` be a real polynomial of degree at most `k` in each variable, where
`k ≤ 2^{-d-1} δ R`. Then `max_{[-3N,3N]^d} |F| ≤ (C(d) N / (δR))^{dk} max_A |F|`. -/
theorem lemma_3_1 (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ N R : ℝ, 1 ≤ R → R ≤ N → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∀ A : Finset (Pt d), A ⊆ cube d ⌊R⌋₊ → AtLeastFraction (cube d ⌊R⌋₊) (· ∈ A) δ →
      ∀ (F : MvPolynomial (Fin d) ℝ) (k : ℕ), (∀ i, F.degreeOf i ≤ k) →
        (k : ℝ) ≤ (2 : ℝ) ^ (-((d : ℝ) + 1)) * δ * R →
      ∀ M : ℝ, (∀ x ∈ A, |evalZ F x| ≤ M) →
        ∀ y : Fin d → ℝ, (∀ i, |y i| ≤ 3 * N) →
          |MvPolynomial.eval y F| ≤ (C * N / (δ * R)) ^ (d * k) * M := by
  classical
  obtain ⟨C, hC, H⟩ := Homogenization.lemma_4_1 hd
  refine ⟨C, hC, fun N R hR hRN δ hδ hδ1 A hA hfrac F k hF hk M hM y hy => ?_⟩
  set q := ⌊R⌋₊ with hq
  have hq1 : 1 ≤ q := Nat.le_floor (by simpa using hR)
  have hqR : (q : ℝ) ≤ R := Nat.floor_le (by linarith)
  have hRn : R ≤ ((2 * q + 1 : ℕ) : ℝ) := by
    have h1 := Nat.lt_floor_add_one R
    have h2 : (1 : ℝ) ≤ q := by exact_mod_cast hq1
    rw [← hq] at h1
    push_cast
    linarith
  have hQ : ((cube d q).card : ℝ) = ((2 * q + 1 : ℕ) : ℝ) ^ d := by
    rw [Homogenization.Products.card_cube]; push_cast; ring
  have hAc : δ * ((2 * q + 1 : ℕ) : ℝ) ^ d ≤ (A.card : ℝ) := by
    have e : (cube d q).filter (fun x => x ∈ A) = A := by
      ext x
      rw [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨hA h, h⟩⟩
    have h := hfrac
    unfold AtLeastFraction at h
    rw [hQ] at h
    convert h using 3
    convert e.symm
  have hN0 : 0 ≤ N := by linarith
  have hn0 : (0 : ℝ) < ((2 * q + 1 : ℕ) : ℝ) := by positivity
  have hk' : (k : ℝ) ≤ (2 : ℝ) ^ (-((d : ℝ) + 1)) * δ * ((2 * q + 1 : ℕ) : ℝ) :=
    hk.trans (mul_le_mul_of_nonneg_left hRn (by positivity))
  have h := H N q hq1 (hqR.trans hRN) δ hδ hδ1 A hA hAc F k hF hk' M hM y hy
  have hM0 : 0 ≤ M := by
    have hA0 : (0 : ℝ) < A.card := lt_of_lt_of_le (mul_pos hδ (pow_pos hn0 d)) hAc
    obtain ⟨x, hx⟩ := Finset.card_pos.1 (by exact_mod_cast hA0 : 0 < A.card)
    exact (abs_nonneg _).trans (hM x hx)
  refine h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ _) hM0)
  exact div_le_div_of_nonneg_left (by positivity) (mul_pos hδ (by linarith))
    (mul_le_mul_of_nonneg_left hRn hδ.le)

namespace GrowthAux

/-- `m = ⌊pρN/2⌋` for `N ≥ 4/(pρ)`: then `1 ≤ m` and `pρN/4 ≤ m ≤ pρN/2`. -/
private lemma mGrowth_bounds {p ρ N : ℝ} (hp : 0 < p) (hρ : 0 < ρ) (hN : 4 / (p * ρ) ≤ N) :
    0 < N ∧ 4 ≤ p * ρ * N ∧ p * ρ * N / 4 ≤ (mGrowth p ρ N : ℝ) ∧
      (mGrowth p ρ N : ℝ) ≤ p * ρ * N / 2 ∧ 1 ≤ mGrowth p ρ N := by
  have hpρ : 0 < p * ρ := mul_pos hp hρ
  have hN0 : 0 < N := lt_of_lt_of_le (div_pos (by norm_num) hpρ) hN
  have h4 : 4 ≤ p * ρ * N := by
    rw [div_le_iff₀ hpρ] at hN
    linarith
  have hle : (mGrowth p ρ N : ℝ) ≤ p * ρ * N / 2 := Nat.floor_le (by linarith)
  have hlt : p * ρ * N / 2 < (mGrowth p ρ N : ℝ) + 1 := Nat.lt_floor_add_one _
  have hge : p * ρ * N / 4 ≤ (mGrowth p ρ N : ℝ) := by linarith
  have h1 : (1 : ℝ) ≤ mGrowth p ρ N := by linarith
  exact ⟨hN0, h4, hge, hle, by exact_mod_cast h1⟩

private lemma linfNorm_le {Q : Finset (Pt d)} {f : Pt d → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ x ∈ Q, |f x| ≤ B) : linfNorm Q f ≤ B := by
  unfold linfNorm
  have : (Q.sup fun x => ‖f x‖₊) ≤ (⟨B, hB⟩ : NNReal) := Finset.sup_le fun x hx => by
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs]
    exact h x hx
  exact_mod_cast this

/-- A site of `Q_{⌊3N⌋}` lies in the real box `[-3N, 3N]^d`. -/
private lemma cast_mem_box {N : ℝ} (hN : 0 ≤ N) {x : Pt d} (hx : x ∈ cube d ⌊3 * N⌋₊) :
    ∀ i, |((x i : ℤ) : ℝ)| ≤ 3 * N := by
  intro i
  simp only [cube, Fintype.mem_piFinset, Finset.mem_Icc] at hx
  have h := hx i
  have h3 : ((⌊3 * N⌋₊ : ℕ) : ℝ) ≤ 3 * N := Nat.floor_le (by positivity)
  have h1 : (-((⌊3 * N⌋₊ : ℕ) : ℤ) : ℝ) ≤ ((x i : ℤ) : ℝ) := by exact_mod_cast h.1
  have h2 : ((x i : ℤ) : ℝ) ≤ (((⌊3 * N⌋₊ : ℕ) : ℤ) : ℝ) := by exact_mod_cast h.2
  push_cast at h1 h2
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

end GrowthAux

/-- Step 1 of the proof of Theorem 1.2. If `|E| < (k + 1)^d`, there is a polynomial `F` of degree
at most `k` in each variable with `F = 0` on `E` and `max_{[-3N,3N]^d} |F| = 1`, a polynomial `P` of
total degree at most `m` with (3.1) `‖Fu - P‖_{L^∞(Q_{ρN})} ≤ 2^{-m/2}`, and (3.2)
`|{x ∈ Q_{ρN} : |F(x)| ≤ 2^{-m/2}}| < p |Q_{ρN}| / 16`. -/
theorem growth_step_1 (hd : 1 ≤ d) (S : Op d) {ρ N₁ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hA : PolyApprox S (1 / 2) ρ N₁) :
    ∀ p : ℝ, 0 < p → p ≤ 1 → ∃ γ₁ : ℝ, 0 < γ₁ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₁ →
      ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → ∀ u : Pt d → ℝ, (∀ x, S.apply u x = 0) →
        (bigSet ρ p N u).card < (⌊γ * mGrowth p ρ N⌋₊ + 1) ^ d →
        ∃ F : MvPolynomial (Fin d) ℝ, (∀ i, F.degreeOf i ≤ ⌊γ * mGrowth p ρ N⌋₊) ∧
          (∀ x ∈ bigSet ρ p N u, evalZ F x = 0) ∧
          (∀ y : Fin d → ℝ, (∀ i, |y i| ≤ 3 * N) → |MvPolynomial.eval y F| ≤ 1) ∧
          (∃ y : Fin d → ℝ, (∀ i, |y i| ≤ 3 * N) ∧ |MvPolynomial.eval y F| = 1) ∧
          (∃ P : MvPolynomial (Fin d) ℝ, P.totalDegree ≤ mGrowth p ρ N ∧
            ∀ x ∈ cube d ⌊ρ * N⌋₊,
              |evalZ F x * u x - evalZ P x| ≤ (2 : ℝ) ^ (-(mGrowth p ρ N : ℝ) / 2)) ∧
          ((((cube d ⌊ρ * N⌋₊).filter fun x =>
              |evalZ F x| ≤ (2 : ℝ) ^ (-(mGrowth p ρ N : ℝ) / 2)).card : ℝ) <
            p * (cube d ⌊ρ * N⌋₊).card / 16) := by
  classical
  intro p hp hp1
  obtain ⟨C, hC, hRemez⟩ := lemma_3_1 hd
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  -- `γ` small: `dk ≤ m`, `k ≤ 2^{-d-1} (p/16) ρN` and `B^{dk} < 2^{m/2}`, `B ≥ 16C/(pρ)`
  set B : ℝ := max 1 (16 * C / (p * ρ)) with hB
  have hB1 : 1 ≤ B := le_max_left _ _
  have hlogB : 0 ≤ Real.log B := Real.log_nonneg hB1
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set γ₁ : ℝ := min (1 / (d : ℝ)) (min ((2 : ℝ) ^ (-((d : ℝ) + 1)) / 8)
    (Real.log 2 / (4 * d * (Real.log B + 1)))) with hγ₁
  have hγ₁0 : 0 < γ₁ := lt_min (by positivity) (lt_min (by positivity)
    (div_pos hlog2 (mul_pos (mul_pos (by norm_num) hd') (by linarith))))
  refine ⟨γ₁, hγ₁0, fun γ hγ hγle => ⟨max N₁ (4 / (p * ρ)), fun N hN u hu hE => ?_⟩⟩
  obtain ⟨hN0, h4, hm4, hm2, hm1⟩ :=
    GrowthAux.mGrowth_bounds hp hρ (le_trans (le_max_right _ _) hN)
  set m := mGrowth p ρ N with hm
  set k := ⌊γ * (m : ℝ)⌋₊ with hk
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hkγ : (k : ℝ) ≤ γ * m := Nat.floor_le (by positivity)
  have hγd : γ ≤ 1 / (d : ℝ) := hγle.trans (min_le_left _ _)
  have hγ2 : γ ≤ (2 : ℝ) ^ (-((d : ℝ) + 1)) / 8 :=
    hγle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hγ3 : γ ≤ Real.log 2 / (4 * d * (Real.log B + 1)) :=
    hγle.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hρN : ρ * N ≤ N := by
    have := mul_le_mul_of_nonneg_right hρ1 hN0.le
    linarith
  have hpρN : p * ρ * N ≤ ρ * N := by
    have := mul_le_mul_of_nonneg_right hp1 (mul_pos hρ hN0).le
    linarith
  have hdk : d * k ≤ m := by
    have h : (d : ℝ) * k ≤ m :=
      calc (d : ℝ) * k ≤ d * (γ * m) := mul_le_mul_of_nonneg_left hkγ hd'.le
        _ ≤ d * (1 / d * m) := by gcongr
        _ = m := by field_simp
    exact_mod_cast h
  -- the polynomial `F`
  obtain ⟨F, hFdeg, hFE, hFle, hFmax⟩ := Homogenization.vanishing_poly N hN0 k (bigSet ρ p N u) hE
  -- `e^{bpN} ≤ 2^{m/2}`, so `|Fu| ≤ 2^{m/2}` on `Q_{3N}`
  have hexp : Real.exp (ρ * Real.log 2 / 8 * p * N) ≤ (2 : ℝ) ^ ((m : ℝ) / 2) := by
    rw [Real.rpow_def_of_pos two_pos]
    refine Real.exp_le_exp.2 ?_
    have e : ρ * Real.log 2 / 8 * p * N = Real.log 2 * (p * ρ * N / 8) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (by linarith) hlog2.le
  have hFu : ∀ x ∈ cube d ⌊3 * N⌋₊, |evalZ F x * u x| ≤ (2 : ℝ) ^ ((m : ℝ) / 2) := by
    intro x hx
    by_cases hxE : x ∈ bigSet ρ p N u
    · rw [hFE x hxE, zero_mul, abs_zero]
      positivity
    · have hux : |u x| ≤ Real.exp (ρ * Real.log 2 / 8 * p * N) := by
        rw [bigSet, Finset.mem_filter, not_and, not_lt] at hxE
        exact hxE hx
      have hFx : |evalZ F x| ≤ 1 := hFle _ (GrowthAux.cast_mem_box hN0.le hx)
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hFx).trans (hux.trans hexp)
  -- `S^{dk+1}(Fu) = 0`, so the conclusion of Lemma 2.2 gives (3.1)
  have hpow : ∀ x, (S ^ (d * k + 1)).apply (fun y => evalZ F y * u y) x = 0 :=
    Homogenization.eq_3_1 S hu F (d * k) (Homogenization.Products.totalDegree_le_of_degreeOf_le F hFdeg)
  have hmρ : (m : ℝ) ≤ ρ * N := by linarith
  obtain ⟨P, hPdeg, hPerr⟩ := hA N (le_trans (le_max_left _ _) hN) m (d * k + 1) hm1 hmρ
    (Nat.le_add_left 1 _) (by omega) (fun y => evalZ F y * u y) (fun x _ => hpow x)
  have h31 : ∀ x ∈ cube d ⌊ρ * N⌋₊,
      |evalZ F x * u x - evalZ P x| ≤ (2 : ℝ) ^ (-(m : ℝ) / 2) := by
    intro x hx
    refine (hPerr x hx).trans ?_
    have hlinf : linfNorm (cube d ⌊3 * N⌋₊) (fun y => evalZ F y * u y) ≤ (2 : ℝ) ^ ((m : ℝ) / 2) :=
      GrowthAux.linfNorm_le (by positivity) hFu
    refine (mul_le_mul_of_nonneg_left hlinf (by positivity)).trans (le_of_eq ?_)
    rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg two_pos.le,
      ← Real.rpow_add two_pos]
    congr 1
    ring
  refine ⟨F, hFdeg, hFE, hFle, hFmax, ⟨P, hPdeg, h31⟩, ?_⟩
  -- (3.2): otherwise Lemma 3.1 with `R = ρN` and `δ = p/16` gives `max |F| < 1`
  by_contra hcon
  push Not at hcon
  obtain ⟨y, hy, hFy⟩ := hFmax
  have h1R : 1 ≤ ρ * N := by linarith
  set A := (cube d ⌊ρ * N⌋₊).filter fun x => |evalZ F x| ≤ (2 : ℝ) ^ (-(m : ℝ) / 2) with hAdef
  have hAfrac : AtLeastFraction (cube d ⌊ρ * N⌋₊) (· ∈ A) (p / 16) := by
    unfold AtLeastFraction
    have e : (cube d ⌊ρ * N⌋₊).filter (· ∈ A) = A := by
      ext x
      rw [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨(Finset.mem_filter.1 (hAdef ▸ h)).1, h⟩⟩
    have h : p / 16 * ((cube d ⌊ρ * N⌋₊).card : ℝ) ≤ (A.card : ℝ) := by linarith
    convert h using 3
    convert e
  have hkR : (k : ℝ) ≤ (2 : ℝ) ^ (-((d : ℝ) + 1)) * (p / 16) * (ρ * N) := by
    calc (k : ℝ) ≤ γ * m := hkγ
      _ ≤ (2 : ℝ) ^ (-((d : ℝ) + 1)) / 8 * (p * ρ * N / 2) :=
          mul_le_mul hγ2 hm2 hm0.le (by positivity)
      _ = _ := by ring
  have h := hRemez N (ρ * N) h1R hρN (p / 16) (by positivity) (by linarith) A
    (Finset.filter_subset _ _) hAfrac F k hFdeg hkR _
    (fun x hx => (Finset.mem_filter.1 hx).2) y hy
  rw [hFy] at h
  have hbase : C * N / (p / 16 * (ρ * N)) = 16 * C / (p * ρ) := by
    field_simp
  rw [hbase] at h
  have h2 : (16 * C / (p * ρ)) ^ (d * k) ≤ B ^ (d * k) :=
    pow_le_pow_left₀ (by positivity) (le_max_right _ _) _
  have h3 : B ^ (d * k) * (2 : ℝ) ^ (-(m : ℝ) / 2) < 1 := by
    have hB0 : 0 < B := by linarith
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hB0, Real.rpow_def_of_pos two_pos,
      ← Real.exp_add, ← Real.exp_zero]
    refine Real.exp_lt_exp.2 ?_
    have hγlog : γ * d * Real.log B ≤ Real.log 2 / 4 := by
      have h' : γ * (4 * d * (Real.log B + 1)) ≤ Real.log 2 := by
        rwa [le_div_iff₀ (mul_pos (mul_pos (by norm_num) hd') (by linarith))] at hγ3
      nlinarith [mul_pos hγ hd']
    have hdkR : ((d * k : ℕ) : ℝ) ≤ d * (γ * m) := by
      push_cast
      exact mul_le_mul_of_nonneg_left hkγ hd'.le
    have h4' : Real.log B * ((d * k : ℕ) : ℝ) ≤ Real.log 2 / 4 * m :=
      calc Real.log B * ((d * k : ℕ) : ℝ) ≤ Real.log B * (d * (γ * m)) :=
            mul_le_mul_of_nonneg_left hdkR hlogB
        _ = (γ * d * Real.log B) * m := by ring
        _ ≤ Real.log 2 / 4 * m := mul_le_mul_of_nonneg_right hγlog hm0.le
    nlinarith [mul_pos hlog2 hm0]
  exact absurd (h.trans (mul_le_mul_of_nonneg_right h2 (by positivity))) (not_le.2 h3)

namespace GrowthAux

/-- The restriction of `F` to the line `t ↦ x + (t - x_j) e_j` is a polynomial in `t` of degree at
most the degree of `F` in the variable `j`. -/
private lemma line_poly (F : MvPolynomial (Fin d) ℝ) (x : Fin d → ℝ) (j : Fin d) :
    ∃ f : Polynomial ℝ, f.natDegree ≤ F.degreeOf j ∧
      ∀ t : ℝ, f.eval t = MvPolynomial.eval (Function.update x j t) F := by
  classical
  set g : Fin d → Polynomial ℝ := Function.update (fun i => Polynomial.C (x i)) j Polynomial.X
    with hg
  refine ⟨MvPolynomial.aeval g F, ?_, fun t => ?_⟩
  · have e : MvPolynomial.aeval g F =
        ∑ m ∈ F.support, Polynomial.C (F.coeff m) * ∏ i, g i ^ m i := by
      conv_lhs => rw [F.as_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _),
        Polynomial.algebraMap_eq]
    rw [e]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    have h : ∀ i ∈ (Finset.univ : Finset (Fin d)), (g i ^ m i).natDegree ≤
        if i = j then m j else 0 := by
      intro i _
      refine Polynomial.natDegree_pow_le.trans ?_
      by_cases hi : i = j
      · subst hi
        rw [if_pos rfl, hg, Function.update_self]
        exact (Nat.mul_le_mul_left _ Polynomial.natDegree_X_le).trans (mul_one _).le
      · rw [if_neg hi, hg, Function.update_of_ne hi, Polynomial.natDegree_C, mul_zero]
    refine (Finset.sum_le_sum h).trans ?_
    rw [Finset.sum_ite_eq' Finset.univ j (fun _ => m j), if_pos (Finset.mem_univ j)]
    exact MvPolynomial.monomial_le_degreeOf j hm
  · have h : (Polynomial.aeval t).comp (MvPolynomial.aeval g) =
        MvPolynomial.aeval (Function.update x j t) := by
      refine MvPolynomial.algHom_ext fun i => ?_
      rw [AlgHom.comp_apply, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
      by_cases hi : i = j
      · subst hi
        rw [hg, Function.update_self, Function.update_self, Polynomial.aeval_X]
      · rw [hg, Function.update_of_ne hi, Function.update_of_ne hi, Polynomial.aeval_C]
        rfl
    have := AlgHom.congr_fun h F
    rw [AlgHom.comp_apply, Polynomial.coe_aeval_eq_eval] at this
    exact this

/-- The sites of `Q_n` with `y_j = 0`, one on each line in direction `e_j`, number `n^{d-1}`. -/
private lemma card_slice_le (j : Fin d) (n : ℕ) :
    ((cube d n).filter (fun y => y j = 0)).card ≤ (2 * n + 1) ^ (d - 1) := by
  have h : (cube d n).filter (fun y => y j = 0) =
      Fintype.piFinset (fun i => if i = j then ({0} : Finset ℤ) else Finset.Icc (-(n : ℤ)) n) := by
    ext y
    simp only [Finset.mem_filter, cube, Fintype.mem_piFinset]
    constructor
    · rintro ⟨h1, h2⟩ i
      by_cases hi : i = j
      · subst hi; simp [h2]
      · simp [hi, h1 i]
    · intro h
      have hj : y j = 0 := by simpa using h j
      refine ⟨fun i => ?_, hj⟩
      by_cases hi : i = j
      · subst hi; simp [hj]
      · simpa [hi] using h i
  rw [h, Fintype.card_piFinset, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  rw [if_pos rfl, Finset.card_singleton, one_mul]
  rw [Finset.prod_congr rfl (fun i hi => by rw [if_neg (Finset.ne_of_mem_erase hi)]),
    Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
    Fintype.card_fin, Int.card_Icc]
  apply le_of_eq
  congr 1
  omega

private lemma update_add_one (j : Fin d) (x : Pt d) :
    Function.update x j (x j + 1) = x + unitVec j := by
  ext i
  by_cases hi : i = j
  · subst hi; simp [unitVec]
  · simp [unitVec, hi]

/-- If on every line in direction `e_j` the function `J` is a polynomial of degree at most `D`, then
the edges of `Q_n` in direction `e_j` at which `J` changes sign number at most `D` on each of the
`n^{d-1}` lines (`LSA.card_sign_changes_le`). -/
private lemma card_line_changes_le (j : Fin d) (n D : ℕ) {J : Pt d → ℝ}
    (hJ : ∀ b : Pt d, ∃ f : Polynomial ℝ, f.natDegree ≤ D ∧
      ∀ t : ℤ, J (Function.update b j t) = f.eval (t : ℝ))
    (G : Finset (Pt d)) (hG : ∀ x ∈ G, x ∈ cube d n ∧ J x * J (x + unitVec j) < 0) :
    G.card ≤ D * (2 * n + 1) ^ (d - 1) := by
  have hmaps : ∀ x ∈ G, Function.update x j 0 ∈ (cube d n).filter (fun y => y j = 0) := by
    intro x hx
    refine Finset.mem_filter.mpr ⟨?_, by simp⟩
    have h := (hG x hx).1
    simp only [cube, Fintype.mem_piFinset] at h ⊢
    intro i
    by_cases hi : i = j
    · subst hi; simp
    · rw [Function.update_of_ne hi]; exact h i
  refine (Finset.card_le_mul_card_image_of_maps_to hmaps D ?_).trans
    (Nat.mul_le_mul_left _ (card_slice_le j n))
  intro b _
  have hinj : Set.InjOn (fun x : Pt d => x j) (G.filter (fun x => Function.update x j 0 = b)) := by
    intro x hx y hy hxy
    have hx' := (Finset.mem_filter.mp hx).2
    have hy' := (Finset.mem_filter.mp hy).2
    simp only at hxy
    calc x = Function.update (Function.update x j 0) j (x j) := by simp
      _ = Function.update (Function.update y j 0) j (y j) := by rw [hx', hy', hxy]
      _ = y := by simp
  rw [← Finset.card_image_of_injOn hinj]
  obtain ⟨f, hfdeg, hf⟩ := hJ b
  -- on the line through `b`, `J` agrees with the polynomial function `y ↦ f(y_j)`
  set J' : Pt d → ℝ := evalZ (Polynomial.aeval (MvPolynomial.X j) f) with hJ'def
  have hJ'eval : ∀ y : Pt d, J' y = f.eval ((y j : ℤ) : ℝ) := by
    intro y
    have h : (MvPolynomial.aeval fun i => ((y i : ℤ) : ℝ)).comp
        (Polynomial.aeval (MvPolynomial.X j : MvPolynomial (Fin d) ℝ)) =
        Polynomial.aeval ((y j : ℤ) : ℝ) := by
      refine Polynomial.algHom_ext ?_
      rw [AlgHom.comp_apply, Polynomial.aeval_X, Polynomial.aeval_X, MvPolynomial.aeval_X]
    have := AlgHom.congr_fun h f
    rw [AlgHom.comp_apply, Polynomial.coe_aeval_eq_eval] at this
    exact this
  have hJ' : IsPolyDeg D J' := by
    refine Homogenization.Products.isPolyDeg_evalZ _ D ?_
    rw [Polynomial.aeval_eq_sum_range]
    refine MvPolynomial.totalDegree_finsetSum_le fun i hi => ?_
    refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
    rw [MvPolynomial.totalDegree_X_pow]
    rw [Finset.mem_range] at hi
    omega
  have hline : ∀ t : ℤ, J' (Function.update b j t) = J (Function.update b j t) := by
    intro t
    rw [hJ'eval, hf, Function.update_self]
  refine LSA.card_sign_changes_le hJ' b j _ fun t ht => ?_
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
  have hxG := (Finset.mem_filter.mp hx).1
  have hb := (Finset.mem_filter.mp hx).2
  have h := (hG x hxG).2
  rw [hline, hline, ← hb, Function.update_idem, Function.update_idem, Function.update_eq_self,
    update_add_one]
  exact h

/-- If `|a - b| ≤ τ < |a|`, then `b` has the sign of `a`. -/
private lemma mul_pos_of_close {a b τ : ℝ} (h : |a - b| ≤ τ) (ha : τ < |a|) : 0 < a * b := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rcases le_or_gt 0 a with h0 | h0
  · rw [abs_of_nonneg h0] at ha
    have hτ : 0 ≤ τ := (abs_nonneg _).trans h
    exact mul_pos (by linarith) (by linarith)
  · rw [abs_of_neg h0] at ha
    exact mul_pos_of_neg_of_neg h0 (by linarith)

/-- At both ends of an edge, `P` has the sign of `Fu`; so `FP` changes sign where `u` does. -/
private lemma sign_change {a b U U' Pa Pb : ℝ} (h1 : 0 < a * U * Pa) (h2 : 0 < b * U' * Pb)
    (hs : U * U' < 0) : a * Pa * (b * Pb) < 0 := by
  have hpos : 0 < a * Pa * (b * Pb) * (U * U') := by
    have e : a * Pa * (b * Pb) * (U * U') = a * U * Pa * (b * U' * Pb) := by ring
    rw [e]
    exact mul_pos h1 h2
  rcases mul_pos_iff.1 hpos with h | h
  · exact absurd h.2 (not_lt.2 hs.le)
  · exact h.1

/-- The edges of `Q` in direction `e_j` with an endpoint in `B` number at most `2|B|`. -/
private lemma card_good_le_add (j : Fin d) (C G B : Finset (Pt d))
    (h : ∀ x ∈ C, x ∉ B → x + unitVec j ∉ B → x ∈ G) : C.card ≤ G.card + 2 * B.card := by
  classical
  have hsub : C ⊆ G ∪ (B ∪ B.image fun y => y - unitVec j) := by
    intro x hx
    by_cases h1 : x ∈ B
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ h1)
    by_cases h2 : x + unitVec j ∈ B
    · refine Finset.mem_union_right _ (Finset.mem_union_right _ ?_)
      exact Finset.mem_image.mpr ⟨x + unitVec j, h2, by simp⟩
    exact Finset.mem_union_left _ (h x hx h1 h2)
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le G (B ∪ B.image fun y => y - unitVec j)
  have h3 := Finset.card_union_le B (B.image fun y => y - unitVec j)
  have h4 : (B.image fun y => y - unitVec j).card ≤ B.card := Finset.card_image_le
  omega

end GrowthAux

/-- Step 2 of the proof of Theorem 1.2: if `F` has degree at most `k` in each variable, `P` has total
degree at most `m`, (3.1) and (3.2) hold, then fewer than a fraction `p` of the edges of `Q_{ρN}`
satisfy (1.1). (`FP` would change sign across more than `3pρN/4 > m + k` edges of one line.) -/
theorem growth_step_2 (hd : 1 ≤ d) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∀ p : ℝ, 0 < p → p ≤ 1 → ∃ γ₂ : ℝ, 0 < γ₂ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₂ →
      ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → ∀ (u : Pt d → ℝ) (F P : MvPolynomial (Fin d) ℝ),
        (∀ i, F.degreeOf i ≤ ⌊γ * mGrowth p ρ N⌋₊) → P.totalDegree ≤ mGrowth p ρ N →
        (∀ x ∈ cube d ⌊ρ * N⌋₊,
          |evalZ F x * u x - evalZ P x| ≤ (2 : ℝ) ^ (-(mGrowth p ρ N : ℝ) / 2)) →
        ((((cube d ⌊ρ * N⌋₊).filter fun x =>
            |evalZ F x| ≤ (2 : ℝ) ^ (-(mGrowth p ρ N : ℝ) / 2)).card : ℝ) <
          p * (cube d ⌊ρ * N⌋₊).card / 16) →
        ¬ AtLeastFraction (allEdgesIn (cube d ⌊ρ * N⌋₊)) (fun e => SignPair u e.2 e.1) p := by
  classical
  have _ := hρ1
  intro p hp hp1
  refine ⟨1 / 4, by norm_num, fun γ hγ hγ4 => ⟨1 / ρ, fun N hN u F P hF hP h31 h32 hfrac => ?_⟩⟩
  have hρN : 1 ≤ ρ * N := by
    rw [div_le_iff₀ hρ] at hN
    linarith
  set q := ⌊ρ * N⌋₊ with hq
  have hq1 : 1 ≤ q := Nat.le_floor (by simpa using hρN)
  have hq1R : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have h2q : ρ * N ≤ 2 * q := by
    have := Nat.lt_floor_add_one (ρ * N)
    rw [← hq] at this
    linarith
  set m := mGrowth p ρ N with hm
  set k := ⌊γ * (m : ℝ)⌋₊ with hk
  set τ : ℝ := (2 : ℝ) ^ (-(m : ℝ) / 2) with hτ
  -- `m + k < 3pρN/4`
  have hpρN : 0 < p * ρ * N := by
    have : 0 < p * (ρ * N) := mul_pos hp (by linarith)
    linarith
  have hm2 : (m : ℝ) ≤ p * ρ * N / 2 := Nat.floor_le (by linarith)
  have hkγ : (k : ℝ) ≤ γ * m := Nat.floor_le (mul_nonneg hγ.le (Nat.cast_nonneg _))
  have hmk : (m : ℝ) + k < 3 * (p * ρ * N) / 4 := by
    have : γ * (m : ℝ) ≤ 1 / 4 * (m : ℝ) := mul_le_mul_of_nonneg_right hγ4 (Nat.cast_nonneg _)
    linarith
  -- a direction `e_j` in which at least a fraction `p` of the edges satisfy (1.1)
  obtain ⟨j, hj⟩ := Homogenization.exists_dir_of_allEdgesIn hd hfrac
  set Q := cube d q with hQ
  set J : Pt d → ℝ := fun x => evalZ F x * evalZ P x with hJ
  set G := (edgesIn Q j).filter (fun x => J x * J (x + unitVec j) < 0) with hG
  set Bad := Q.filter (fun x => |evalZ F x| ≤ τ) with hBad
  set Good := (edgesIn Q j).filter (fun x => SignPair u j x) with hGood
  -- `FP` changes sign across the edges satisfying (1.1) without endpoints where `|F| ≤ 2^{-m/2}`
  have hsign : ∀ x ∈ Q, x ∉ Bad → 1 ≤ |u x| → 0 < evalZ F x * u x * evalZ P x := by
    intro x hx hxB hux
    have hF' : τ < |evalZ F x| := by
      rw [hBad, Finset.mem_filter, not_and, not_le] at hxB
      exact hxB hx
    refine GrowthAux.mul_pos_of_close (h31 x hx) (hF'.trans_le ?_)
    rw [abs_mul]
    exact le_mul_of_one_le_right (abs_nonneg _) hux
  have hcount : Good.card ≤ G.card + 2 * Bad.card := by
    refine GrowthAux.card_good_le_add j _ _ _ fun x hx h1 h2 => ?_
    rw [hGood, Finset.mem_filter] at hx
    obtain ⟨hxe, hs, hux, huy⟩ := hx
    have hxe' := Finset.mem_filter.1 hxe
    refine Finset.mem_filter.2 ⟨hxe, ?_⟩
    exact GrowthAux.sign_change (hsign x hxe'.1 h1 hux) (hsign _ hxe'.2 h2 huy) hs
  -- on each line in direction `e_j`, `FP` is a polynomial of degree at most `m + k`
  have hGle : G.card ≤ (m + k) * (2 * q + 1) ^ (d - 1) := by
    refine GrowthAux.card_line_changes_le j q (m + k) (J := J) (fun b => ?_) G fun x hx => ?_
    · obtain ⟨f, hf, hfe⟩ := GrowthAux.line_poly F (fun i => (b i : ℝ)) j
      obtain ⟨g, hg, hge⟩ := GrowthAux.line_poly P (fun i => (b i : ℝ)) j
      refine ⟨f * g, ?_, fun t => ?_⟩
      · have h1 : f.natDegree ≤ k := hf.trans (hF j)
        have h2 : g.natDegree ≤ m := hg.trans ((MvPolynomial.degreeOf_le_totalDegree P j).trans hP)
        exact Polynomial.natDegree_mul_le.trans (by omega)
      · have e : (fun i => ((Function.update b j t i : ℤ) : ℝ)) =
            Function.update (fun i => (b i : ℝ)) j (t : ℝ) := by
          funext i
          by_cases hi : i = j
          · subst hi; simp
          · simp [hi]
        rw [Polynomial.eval_mul, hfe, hge]
        simp only [hJ, evalZ, e]
    · have h := Finset.mem_filter.1 hx
      exact ⟨(Finset.mem_filter.1 h.1).1, h.2⟩
  -- count: `2pq w ≤ (m + k) w + 2 |Bad|`, `|Bad| < (p/16)(2q+1) w`, `w = (2q+1)^{d-1}`
  set w : ℝ := (2 * (q : ℝ) + 1) ^ (d - 1) with hw
  have hw0 : 0 < w := by positivity
  have hE : ((edgesIn Q j).card : ℝ) = 2 * (q : ℝ) * w := LSA.Prob.card_edges j q
  have hQc : (Q.card : ℝ) = (2 * (q : ℝ) + 1) * w := by
    rw [hQ, Homogenization.Products.card_cube, hw, ← pow_succ', Nat.sub_add_cancel hd]
  have hGood' : p * (2 * (q : ℝ) * w) ≤ Good.card := by
    rw [← hE]; exact hj
  have hGle' : (G.card : ℝ) ≤ ((m : ℝ) + k) * w := by
    have : ((G.card : ℕ) : ℝ) ≤ (((m + k) * (2 * q + 1) ^ (d - 1) : ℕ) : ℝ) := by
      exact_mod_cast hGle
    rw [hw]
    exact_mod_cast this
  have hcount' : (Good.card : ℝ) ≤ G.card + 2 * Bad.card := by exact_mod_cast hcount
  have hBad' : (Bad.card : ℝ) < p * ((2 * (q : ℝ) + 1) * w) / 16 := by
    rw [← hQc]; exact h32
  have h1 : (2 * p * q - p * (2 * q + 1) / 8 - ((m : ℝ) + k)) * w < 0 := by
    have e : (2 * p * q - p * (2 * q + 1) / 8 - ((m : ℝ) + k)) * w =
        p * (2 * (q : ℝ) * w) - 2 * (p * ((2 * (q : ℝ) + 1) * w) / 16) - ((m : ℝ) + k) * w := by
      ring
    rw [e]
    linarith
  have h2 : 2 * p * q - p * (2 * q + 1) / 8 < (m : ℝ) + k := by
    by_contra hcon
    push Not at hcon
    exact absurd (mul_nonneg (sub_nonneg.2 hcon) hw0.le) (not_le.2 h1)
  have h3 : p * (ρ * N) ≤ p * (2 * q) := mul_le_mul_of_nonneg_left h2q hp.le
  have h4 : p * 1 ≤ p * q := mul_le_mul_of_nonneg_left hq1R hp.le
  nlinarith

/-- The proof of Theorem 1.2, for solutions of `S u = 0` and any `S` with the conclusion of
Lemma 2.2 (`ρ ≤ 1`), with `b = (ρ log 2)/8`. -/
theorem growth_of_approx (hd : 1 ≤ d) (S : Op d) {ρ N₁ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hA : PolyApprox S (1 / 2) ρ N₁) :
    ∀ p : ℝ, 0 < p → p ≤ 1 → ∃ κ : ℝ, 0 < κ ∧ ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
      ∀ u : Pt d → ℝ, (∀ x, S.apply u x = 0) →
        AtLeastFraction (allEdgesIn (cube d ⌊ρ * N⌋₊)) (fun e => SignPair u e.2 e.1) p →
        AtLeastFraction (cube d ⌊3 * N⌋₊)
          (fun x => Real.exp (ρ * Real.log 2 / 8 * p * N) < |u x|) κ := by
  classical
  intro p hp hp1
  obtain ⟨γ₁, hγ₁, H1⟩ := growth_step_1 hd S hρ hρ1 hA p hp hp1
  obtain ⟨γ₂, hγ₂, H2⟩ := growth_step_2 hd hρ hρ1 p hp hp1
  set γ := min γ₁ γ₂ with hγ
  have hγ0 : 0 < γ := lt_min hγ₁ hγ₂
  obtain ⟨M₁, H1'⟩ := H1 γ hγ0 (min_le_left _ _)
  obtain ⟨M₂, H2'⟩ := H2 γ hγ0 (min_le_right _ _)
  refine ⟨(γ * p * ρ / 28) ^ d, by positivity, max (max M₁ M₂) (4 / (p * ρ)),
    fun N hN u hu hfrac => ?_⟩
  have hN1 : M₁ ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hN)
  have hN2 : M₂ ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hN)
  obtain ⟨hN0, h4, hm4, -, -⟩ := GrowthAux.mGrowth_bounds hp hρ (le_trans (le_max_right _ _) hN)
  set k := ⌊γ * (mGrowth p ρ N : ℝ)⌋₊ with hk
  -- if `|E| < (k+1)^d`, Steps 1 and 2 contradict the hypothesis
  have hE : (k + 1) ^ d ≤ (bigSet ρ p N u).card := by
    by_contra hcon
    obtain ⟨F, hF, -, -, -, ⟨P, hP, h31⟩, h32⟩ := H1' N hN1 u hu (not_le.1 hcon)
    exact H2' N hN2 u F P hF hP h31 h32 hfrac
  -- `|E| ≥ (k+1)^d > (γpρN/4)^d ≥ κ |Q_{3N}|`
  have hN1' : 1 ≤ N := by
    have : p * ρ ≤ 1 := mul_le_one₀ hp1 hρ.le hρ1
    have := mul_le_mul_of_nonneg_right this hN0.le
    linarith
  have hcard : ((cube d ⌊3 * N⌋₊).card : ℝ) ≤ (7 * N) ^ d := by
    rw [Homogenization.Products.card_cube]
    have : (⌊3 * N⌋₊ : ℝ) ≤ 3 * N := Nat.floor_le (by linarith)
    exact pow_le_pow_left₀ (by positivity) (by linarith) d
  have hk1 : γ * p * ρ * N / 4 ≤ (k : ℝ) + 1 := by
    have h1 : γ * (mGrowth p ρ N : ℝ) < k + 1 := Nat.lt_floor_add_one _
    have h2 := mul_le_mul_of_nonneg_left hm4 hγ0.le
    linarith
  have hmain : (γ * p * ρ / 28) ^ d * ((cube d ⌊3 * N⌋₊).card : ℝ) ≤
      ((bigSet ρ p N u).card : ℝ) := by
    calc (γ * p * ρ / 28) ^ d * ((cube d ⌊3 * N⌋₊).card : ℝ)
        ≤ (γ * p * ρ / 28) ^ d * (7 * N) ^ d := mul_le_mul_of_nonneg_left hcard (by positivity)
      _ = (γ * p * ρ * N / 4) ^ d := by rw [← mul_pow]; congr 1; ring
      _ ≤ ((k : ℝ) + 1) ^ d := pow_le_pow_left₀ (by positivity) hk1 d
      _ ≤ ((bigSet ρ p N u).card : ℝ) := by exact_mod_cast hE
  unfold AtLeastFraction
  unfold bigSet at hmain
  convert hmain

/-- **Theorem 1.2.** -/
theorem theorem_1_2 (hd : 1 ≤ d) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ b : ℝ, 0 < b ∧ ∀ p : ℝ, 0 < p → p ≤ 1 →
      ∃ κ : ℝ, 0 < κ ∧ ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
        ∀ u : Pt d → ℝ, (∀ x, discreteLaplacian u x = 0) →
          AtLeastFraction (allEdgesIn (cube d ⌊ρ * N⌋₊)) (fun e => SignPair u e.2 e.1) p →
          AtLeastFraction (cube d ⌊3 * N⌋₊) (fun x => Real.exp (b * p * N) < |u x|) κ := by
  obtain ⟨ρ₀, hρ₀, N₀, hA⟩ := lemma_2_2 hd
  set ρ := min ρ₀ 1 with hρ
  have hρ0 : 0 < ρ := lt_min hρ₀ one_pos
  have hA' := GrowthAux.polyApprox_mono hA (min_le_left ρ₀ 1)
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨ρ, hρ0, ρ * Real.log 2 / 8, by positivity, fun p hp hp1 => ?_⟩
  obtain ⟨κ, hκ, N₁, H⟩ := growth_of_approx hd (lapN d) hρ0 (min_le_right _ _) hA' p hp hp1
  exact ⟨κ, hκ, N₁, fun N hN u hu hfrac =>
    H N hN u (fun x => by rw [lapN_apply]; exact hu x) hfrac⟩

namespace GrowthAux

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

/-- The main step of the proof of Theorem 1.1: (1.1) for `u = (h - t)/a` has probability zero on
every edge `{0, e_j}`. Otherwise, with `2p` the average over the `d` directions of these
probabilities, the expected fraction of the edges of `Q_{ρN}` satisfying (1.1) is `2p`, so with
probability at least `p` this fraction is at least `p`; then `|u| > g(N)` on a fraction `κ` of
`Q_{3N}`, and `P(|u(0)| > g(N)) ≥ pκ`, which contradicts `P(|u(0)| > g(N)) → 0`. -/
private lemma crossing_null (𝒰 : Set (Pt d → ℝ))
    (h𝒰 : ∀ u ∈ 𝒰, ∀ t a : ℝ, 0 < a → (fun x => (u x - t) / a) ∈ 𝒰) {ρ : ℝ} (hρ : 0 < ρ)
    (hgrowth : ∀ p : ℝ, 0 < p → p ≤ 1 → ∃ κ : ℝ, 0 < κ ∧ ∃ g : ℝ → ℝ, Tendsto g atTop atTop ∧
      ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → ∀ u ∈ 𝒰,
        AtLeastFraction (allEdgesIn (cube d ⌊ρ * N⌋₊)) (fun e => SignPair u e.2 e.1) p →
        AtLeastFraction (cube d ⌊3 * N⌋₊) (fun x => g N < |u x|) κ)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → Pt d → ℝ) (hmeas : ∀ x, Measurable fun ω => h ω x)
    (hpair : ∀ (j : Fin d) (x : Pt d),
      P.map (fun ω => (h ω x, h ω (x + unitVec j))) =
        P.map (fun ω => (h ω 0, h ω (unitVec j))))
    (hU : ∀ᵐ ω ∂P, h ω ∈ 𝒰) (j : Fin d) (t a : ℝ) (ha : 0 < a) :
    P {ω | SignPair (fun x => (h ω x - t) / a) j 0} = 0 := by
  classical
  have hd : 1 ≤ d := Fin.pos j
  haveI : Nonempty (Fin d) := ⟨j⟩
  set u : Ω → Pt d → ℝ := fun ω x => (h ω x - t) / a with hu
  have hum : ∀ x, Measurable fun ω => u ω x := fun x => ((hmeas x).sub_const t).div_const a
  -- the events (1.1) at the edges and `|u| > c` at the sites, and their probabilities
  set A : Pt d × Fin d → Set Ω := fun e => {ω | SignPair (u ω) e.2 e.1} with hA
  have hAeq : ∀ (x : Pt d) (i : Fin d),
      A (x, i) = (fun ω => (h ω x, h ω (x + unitVec i))) ⁻¹' pairSet t a := fun x i => rfl
  have hAm : ∀ e, MeasurableSet (A e) := fun e => by
    obtain ⟨x, i⟩ := e
    rw [hAeq]
    exact ((hmeas x).prodMk (hmeas _)) (measurableSet_pairSet t a)
  have hAP : ∀ (x : Pt d) (i : Fin d), P.real (A (x, i)) = P.real (A (0, i)) := fun x i => by
    simp only [Measure.real, hAeq, measure_pair_eq P h hmeas hpair i x (measurableSet_pairSet t a)]
  have hLeq : ∀ (c : ℝ) (y : Pt d), {ω | c < |u ω y|} =
      (fun ω => (h ω y, h ω (y + unitVec j))) ⁻¹' {z : ℝ × ℝ | c < |(z.1 - t) / a|} :=
    fun c y => rfl
  have hLm : ∀ (c : ℝ) (y : Pt d), MeasurableSet {ω | c < |u ω y|} :=
    fun c y => measurableSet_lt measurable_const (hum y).abs
  have hLP : ∀ (c : ℝ) (y : Pt d), P.real {ω | c < |u ω y|} = P.real {ω | c < |u ω 0|} :=
    fun c y => by
      simp only [Measure.real, hLeq,
        measure_pair_eq P h hmeas hpair j y (measurableSet_large t a c)]
  -- suppose that the probability of (1.1) at `{0, e_j}` is positive; `2p` is the average
  by_contra hne
  set σ : ℝ := ∑ i : Fin d, P.real (A (0, i)) with hσ
  set p : ℝ := σ / (2 * d) with hp_def
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hj0 : 0 < P.real (A (0, j)) := ENNReal.toReal_pos hne (measure_ne_top _ _)
  have hσ0 : 0 < σ := lt_of_lt_of_le hj0
    (Finset.single_le_sum (f := fun i => P.real (A (0, i))) (fun i _ => measureReal_nonneg)
      (Finset.mem_univ j))
  have hp : 0 < p := div_pos hσ0 (by positivity)
  have hσd : σ ≤ d := by
    refine (Finset.sum_le_sum fun i _ => (measureReal_le_one : P.real (A (0, i)) ≤ 1)).trans ?_
    simp
  have hp1 : p ≤ 1 := by
    rw [hp_def, div_le_one (by positivity)]
    linarith
  have h2p : σ = d * (2 * p) := by
    rw [hp_def]
    field_simp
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
  -- the edges of `Q_q`: the same number `m₁` in each direction, `d m₁` in all
  set E := allEdgesIn (cube d q) with hE
  set m₁ : ℝ := 2 * (q : ℝ) * (2 * (q : ℝ) + 1) ^ (d - 1) with hm₁
  have hm₁0 : 0 < m₁ := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq1
    rw [hm₁]
    positivity
  have hedges : ∀ i : Fin d, ((edgesIn (cube d q) i).card : ℝ) = m₁ :=
    fun i => LSA.Prob.card_edges i q
  have hsumE : ∀ f : Pt d × Fin d → ℝ, ∑ e ∈ E, f e = ∑ i, ∑ x ∈ edgesIn (cube d q) i, f (x, i) :=
    fun f => Homogenization.EdgesAux.sum_allEdgesIn _ f
  have hEc : (E.card : ℝ) = d * m₁ := by
    have h := hsumE fun _ => 1
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hedges, Finset.card_univ,
      Fintype.card_fin] at h
    exact h
  have hEpos : (0 : ℝ) < E.card := by rw [hEc]; positivity
  -- `X_N` (counted) and `Y_N` (counted)
  set V : ℝ := ((cube d ⌊3 * N⌋₊).card : ℝ) with hV
  have hVpos : 0 < V := by rw [hV, Homogenization.Products.card_cube]; positivity
  set X : Ω → ℝ := fun ω => ∑ e ∈ E, (A e).indicator 1 ω with hX
  set Y : Ω → ℝ := fun ω => ∑ y ∈ cube d ⌊3 * N⌋₊, {ω | g N < |u ω y|}.indicator 1 ω with hY
  have hAi : ∀ e ∈ E, Integrable ((A e).indicator (1 : Ω → ℝ)) P :=
    fun e _ => (integrable_const (1 : ℝ)).indicator (hAm e)
  have hLi : ∀ y ∈ cube d ⌊3 * N⌋₊,
      Integrable ({ω | g N < |u ω y|}.indicator (1 : Ω → ℝ)) P :=
    fun y _ => (integrable_const (1 : ℝ)).indicator (hLm _ y)
  have hXint : Integrable X P := integrable_finsetSum _ hAi
  have hYint : Integrable Y P := integrable_finsetSum _ hLi
  have hXm : Measurable X := Finset.measurable_sum _ fun e _ => measurable_const.indicator (hAm e)
  have hind : ∀ (C : Set Ω) ω, 0 ≤ C.indicator (1 : Ω → ℝ) ω ∧ C.indicator (1 : Ω → ℝ) ω ≤ 1 :=
    fun C ω => by by_cases h : ω ∈ C <;> simp [h]
  have hX1 : ∀ ω, X ω ≤ E.card := fun ω => by
    calc X ω ≤ ∑ _e ∈ E, (1 : ℝ) := Finset.sum_le_sum fun e _ => (hind _ ω).2
      _ = E.card := by simp
  have hY0 : ∀ ω, 0 ≤ Y ω := fun ω => Finset.sum_nonneg fun y _ => (hind _ ω).1
  have hXc : ∀ ω, X ω = ((E.filter fun e => SignPair (u ω) e.2 e.1).card : ℝ) := by
    intro ω
    rw [Finset.natCast_card_filter]
    simp only [hX, Set.indicator_apply, hA, Set.mem_setOf_eq, Pi.one_apply]
  have hYc : ∀ ω, Y ω = (((cube d ⌊3 * N⌋₊).filter fun y => g N < |u ω y|).card : ℝ) := by
    intro ω
    rw [Finset.natCast_card_filter]
    simp only [hY, Set.indicator_apply, Set.mem_setOf_eq, Pi.one_apply]
  -- by stationarity, `E X = 2p |E|` and `E Y = V P(|u(0)| > g(N))`
  have hEX : ∫ ω, X ω ∂P = E.card * (2 * p) := by
    rw [hX, integral_finsetSum _ hAi]
    simp only [integral_indicator_one (hAm _)]
    rw [hsumE]
    simp only [hAP, Finset.sum_const, nsmul_eq_mul, hedges]
    rw [← Finset.mul_sum, ← hσ, h2p, hEc]
    ring
  have hEY : ∫ ω, Y ω ∂P = V * P.real {ω | g N < |u ω 0|} := by
    rw [hY, integral_finsetSum _ hLi]
    simp only [integral_indicator_one (hLm _ _), hLP, Finset.sum_const, nsmul_eq_mul, hV]
  -- since `X ≤ |E|`, `P(X ≥ p |E|) ≥ p`
  set G := {ω | p * E.card ≤ X ω} with hG
  have hGm : MeasurableSet G := measurableSet_le measurable_const hXm
  have hGi : Integrable (G.indicator (1 : Ω → ℝ)) P := (integrable_const (1 : ℝ)).indicator hGm
  have hPG : p ≤ P.real G := by
    have hpt : ∀ ω, X ω ≤ p * E.card + E.card * G.indicator 1 ω := fun ω => by
      by_cases hω : ω ∈ G
      · rw [Set.indicator_of_mem hω, Pi.one_apply]
        nlinarith [hX1 ω, hp]
      · rw [Set.indicator_of_notMem hω]
        simp only [hG, Set.mem_setOf_eq, not_le] at hω
        linarith
    have hint : Integrable (fun ω => p * E.card + E.card * G.indicator 1 ω) P :=
      (integrable_const _).add (hGi.const_mul _)
    have h2 : ∫ ω, (p * E.card + E.card * G.indicator 1 ω) ∂P =
        p * E.card + E.card * P.real G := by
      rw [integral_add (integrable_const _) (hGi.const_mul _), integral_const,
        integral_const_mul, integral_indicator_one hGm]
      simp
    have h := integral_mono hXint hint hpt
    rw [h2, hEX] at h
    nlinarith
  -- on `{X ≥ p |E|}`, the growth estimate gives `Y ≥ κ V`, so `E Y ≥ κ V p`
  have hYG : ∀ᵐ ω ∂P, κ * V * G.indicator 1 ω ≤ Y ω := by
    filter_upwards [hU] with ω hω
    by_cases hωG : ω ∈ G
    · rw [Set.indicator_of_mem hωG, Pi.one_apply, mul_one, hYc]
      have hfrac : AtLeastFraction (allEdgesIn (cube d ⌊ρ * N⌋₊))
          (fun e => SignPair (u ω) e.2 e.1) p := by
        unfold AtLeastFraction
        have h : p * E.card ≤ X ω := hωG
        rw [hXc] at h
        convert h
      have h := hN₀ N hNN₀ (u ω) (h𝒰 _ hω t a ha) hfrac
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
    (mul_le_mul_of_nonneg_left hPG (mul_nonneg hκ.le hVpos.le)).trans hEYG
  have h2 : V * P.real {ω | g N < |u ω 0|} < V * (p * κ) :=
    mul_lt_mul_of_pos_left (hsub.trans_lt hM) hVpos
  nlinarith

end GrowthAux

/-- The proof of Theorem 1.1 assuming Theorem 1.2, in the generality of the paragraph after it:
for a class `𝒰` closed under `u ↦ (u - t)/a` with the conclusion of Theorem 1.2 (all the edges of
`Q_{ρN}`) for some threshold `g(N) → ∞`, and `h` whose pair laws `(h(x), h(x + e_j))` do not depend
on `x`, `h` is almost surely constant. As in the paper, `2p` is the average over the `d` directions
of the probability of (1.1) on an edge. -/
theorem deduction_edges (𝒰 : Set (Pt d → ℝ))
    (h𝒰 : ∀ u ∈ 𝒰, ∀ t a : ℝ, 0 < a → (fun x => (u x - t) / a) ∈ 𝒰) {ρ : ℝ} (hρ : 0 < ρ)
    (hgrowth : ∀ p : ℝ, 0 < p → p ≤ 1 → ∃ κ : ℝ, 0 < κ ∧ ∃ g : ℝ → ℝ, Tendsto g atTop atTop ∧
      ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → ∀ u ∈ 𝒰,
        AtLeastFraction (allEdgesIn (cube d ⌊ρ * N⌋₊)) (fun e => SignPair u e.2 e.1) p →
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
        (fun ω => (h ω x, h ω (x + unitVec j))) ⁻¹' GrowthAux.pairSet t a := fun x => rfl
    rw [e, GrowthAux.measure_pair_eq P h hmeas hpair j x (GrowthAux.measurableSet_pairSet t a),
      ← e 0]
    exact GrowthAux.crossing_null 𝒰 h𝒰 hρ hgrowth P h hmeas hpair hU j t a ha
  -- countably many sites, directions, rational levels `t` and margins `a > 0`
  have hae : ∀ᵐ ω ∂P, ∀ (x : Pt d) (j : Fin d) (t a : ℚ), 0 < a →
      ¬ SignPair (fun y => (h ω y - t) / a) j x := by
    simp only [ae_all_iff]
    intro x j t a ha
    have h0 := hzero x j t a (by exact_mod_cast ha)
    rw [measure_eq_zero_iff_ae_notMem] at h0
    exact h0
  filter_upwards [hae] with ω hω
  refine LSA.Prob.const_of_unit_invariant (h ω) fun x j => ?_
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

/-- **Theorem 1.1.** A stationary random harmonic function on `ℤ^d` is almost surely constant. -/
theorem theorem_1_1 (hd : 1 ≤ d) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (h : Ω → Pt d → ℝ) (hmeas : ∀ x, Measurable fun ω => h ω x)
    (hstat : ∀ y : Pt d, P.map (fun ω x => h ω (x + y)) = P.map h)
    (hharm : ∀ᵐ ω ∂P, ∀ x, discreteLaplacian (h ω) x = 0) :
    ∀ᵐ ω ∂P, ∀ x, h ω x = h ω 0 := by
  -- Theorem 1.2 for the class of harmonic functions, with the threshold `g(N) = e^{bpN}`
  obtain ⟨ρ, hρ, b, hb, hgrowth⟩ := theorem_1_2 hd
  refine deduction_edges {u | ∀ x, discreteLaplacian u x = 0} ?_ hρ ?_ P h hmeas ?_ hharm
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
      fun N hN u hu hfrac => hN₀ N hN u hu hfrac⟩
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

end StationaryHarmonic.Lattice
