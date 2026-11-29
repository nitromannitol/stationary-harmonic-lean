import StationaryHarmonic.Elliptic.Crossing.Energy
import StationaryHarmonic.Elliptic.Crossing.Perimeter

/-!
# The crossing estimate, step 3: the sum over the perimeters

Helper file of `Elliptic/Crossing.lean`. Everything is centred at `0`. If on each perimeter `∂Q_j`,
`j₀ ≤ j ≤ n`, the function `u` vanishes at some site and is `≥ v` at some site, then
`v² ≤ 32 j (Σ_{side edges} (Δu)²) ≤ 32 j Λ E_j` with `E_j` the energy of `ηu` on the side edges of
`∂Q_j` (`η = 1` there); the `E_j` add up to at most the energy `98Λ` of `ηu`, so
`v² Σ_{j₀ ≤ j ≤ n} 1/j ≤ 3136 Λ²`. The harmonic sum is at least `log(n + 1) - log j₀`.
-/

noncomputable section

open Finset

namespace StationaryHarmonic.Elliptic.CrossingAux

open StationaryHarmonic.Homogenization StationaryHarmonic.Homogenization.SqLat.Rec

/-- The energy of `w` on the side edges of `∂Q_j`. -/
def perimEnergy (c : Pt 2 → Fin 2 → ℝ) (w : Pt 2 → ℝ) (j : ℕ) : ℝ :=
  ∑ i : Fin 2, ∑ σ : Bool, ∑ k ∈ range (2 * j),
    c (sidePt j i σ k) i * (w (sidePt j i σ k + unitVec i) - w (sidePt j i σ k)) ^ 2

/-- On one perimeter `∂Q_j`, `j ≤ n`: `v² ≤ 32 j Λ E_j(ηu)`. -/
lemma perim_bound {Λ : ℝ} (hΛ : 1 ≤ Λ) (c : Pt 2 → Fin 2 → ℝ) (hc : CondBounds Λ c)
    (u : Pt 2 → ℝ) {n j : ℕ} (hn : 1 ≤ n) (hjn : j ≤ n) {v : ℝ} (hv : 0 ≤ v) {p q : Pt 2}
    (hp : nrm p = j) (hq : nrm q = j) (hup : u p = 0) (huq : v ≤ u q) :
    v ^ 2 ≤ 32 * j * Λ * perimEnergy c (fun z => cutoff n z * u z) j := by
  have hΛ0 : 0 < Λ := by linarith
  have h1 : v ^ 2 ≤ (u q - u p) ^ 2 := by
    rw [hup, sub_zero]
    exact pow_le_pow_left₀ hv huq 2
  have h2 := perim_sq u hq hp
  have h3 : perimSq u j ≤ Λ * perimEnergy c (fun z => cutoff n z * u z) j := by
    unfold perimSq perimEnergy
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun σ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [Finset.mem_range] at hk
    have e1 : cutoff n (sidePt j i σ k + unitVec i) = 1 := by
      rw [sidePt_succ]
      exact cutoff_eq_one hn (by rw [nrm_sidePt (by omega)]; exact hjn)
    have e2 : cutoff n (sidePt j i σ k) = 1 :=
      cutoff_eq_one hn (by rw [nrm_sidePt (by omega)]; exact hjn)
    simp only [e1, e2, one_mul]
    have hc1 : 1 ≤ Λ * c (sidePt j i σ k) i := by
      calc (1 : ℝ) = Λ * Λ⁻¹ := (mul_inv_cancel₀ hΛ0.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (hc (sidePt j i σ k) i).1 hΛ0.le
    nlinarith [sq_nonneg (u (sidePt j i σ k + unitVec i) - u (sidePt j i σ k))]
  have hj0 : (0 : ℝ) ≤ 32 * j := by positivity
  calc v ^ 2 ≤ 32 * j * perimSq u j := h1.trans h2
    _ ≤ 32 * j * (Λ * perimEnergy c (fun z => cutoff n z * u z) j) :=
        mul_le_mul_of_nonneg_left h3 hj0
    _ = _ := by ring

/-- The core estimate: `v² Σ_{j₀ ≤ j ≤ n} 1/j ≤ 3136 Λ²`. -/
lemma core {Λ : ℝ} (hΛ : 1 ≤ Λ) (c : Pt 2 → Fin 2 → ℝ) (hc : CondBounds Λ c)
    (u : Pt 2 → ℝ) (hu0 : ∀ z, 0 ≤ u z) (hu1 : ∀ z, u z ≤ 1) {n : ℕ} (hn : 1 ≤ n)
    (hharm : ∀ z ∈ cube 2 (2 * n), u z = 0 ∨ condLap c u z = 0) {j₀ : ℕ} (hj₀ : 1 ≤ j₀)
    {v : ℝ} (hv : 0 ≤ v)
    (hperim : ∀ j ∈ Icc j₀ n, ∃ p q, nrm p = j ∧ nrm q = j ∧ u p = 0 ∧ v ≤ u q) :
    v ^ 2 * ∑ j ∈ Icc j₀ n, (1 / (j : ℝ)) ≤ 3136 * Λ ^ 2 := by
  have hΛ0 : 0 < Λ := by linarith
  have hE : ∑ z ∈ cube 2 (2 * n + 1), ∑ i, c z i *
      ((fun z => cutoff n z * u z) (z + unitVec i) - (fun z => cutoff n z * u z) z) ^ 2 ≤
      98 * Λ := energy_le hΛ c hc u hu0 hu1 hn hharm
  have hsum : ∑ j ∈ Icc j₀ n, perimEnergy c (fun z => cutoff n z * u z) j ≤
      ∑ z ∈ cube 2 (2 * n + 1), ∑ i, c z i *
        ((fun z => cutoff n z * u z) (z + unitVec i) - (fun z => cutoff n z * u z) z) ^ 2 :=
    perim_sum_le (fun z i => c z i *
        ((fun z => cutoff n z * u z) (z + unitVec i) - (fun z => cutoff n z * u z) z) ^ 2)
      (fun z i => mul_nonneg (lt_of_lt_of_le (inv_pos.2 hΛ0) (hc z i).1).le (sq_nonneg _)) hj₀
  have hpe : ∀ j ∈ Icc j₀ n, v ^ 2 * (1 / (j : ℝ)) ≤
      32 * Λ * perimEnergy c (fun z => cutoff n z * u z) j := by
    intro j hj
    obtain ⟨p, q, hp, hq, hup, huq⟩ := hperim j hj
    have hj1 : (0 : ℝ) < j := by
      have := (Finset.mem_Icc.1 hj).1
      exact_mod_cast (by omega : 0 < j)
    have := perim_bound hΛ c hc u hn (Finset.mem_Icc.1 hj).2 hv hp hq hup huq
    rw [mul_one_div, div_le_iff₀ hj1]
    linarith
  calc v ^ 2 * ∑ j ∈ Icc j₀ n, (1 / (j : ℝ)) = ∑ j ∈ Icc j₀ n, v ^ 2 * (1 / (j : ℝ)) :=
        Finset.mul_sum _ _ _
    _ ≤ ∑ j ∈ Icc j₀ n, 32 * Λ * perimEnergy c (fun z => cutoff n z * u z) j :=
        Finset.sum_le_sum hpe
    _ = 32 * Λ * ∑ j ∈ Icc j₀ n, perimEnergy c (fun z => cutoff n z * u z) j :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ 32 * Λ * (98 * Λ) := mul_le_mul_of_nonneg_left (hsum.trans hE) (by positivity)
    _ = 3136 * Λ ^ 2 := by ring

/-- The harmonic sum: `Σ_{j₀ ≤ j ≤ n} 1/j ≥ log(n + 1) - log j₀`. -/
lemma log_le_harmonic_sum {j₀ : ℕ} (hj₀ : 1 ≤ j₀) (n : ℕ) :
    Real.log (n + 1) - Real.log j₀ ≤ ∑ j ∈ Icc j₀ n, (1 / (j : ℝ)) := by
  have hlj : 0 ≤ Real.log j₀ := Real.log_nonneg (by exact_mod_cast hj₀)
  induction n with
  | zero =>
    rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    norm_num
    exact hlj
  | succ n ih =>
    have hstep : Real.log ((n : ℝ) + 1 + 1) - Real.log (n + 1) ≤ 1 / ((n : ℝ) + 1) := by
      have h1 : (0 : ℝ) < n + 1 := by positivity
      rw [← Real.log_div (by positivity) h1.ne']
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (n + 1 + 1) / (n + 1) by positivity)
      have e : ((n : ℝ) + 1 + 1) / (n + 1) - 1 = 1 / (n + 1) := by field_simp; ring
      linarith
    by_cases h : j₀ ≤ n + 1
    · rw [Finset.sum_Icc_succ_top h]
      push_cast
      linarith
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
      have : Real.log ((n : ℝ) + 1 + 1) ≤ Real.log j₀ :=
        Real.log_le_log (by positivity) (by exact_mod_cast (by omega : n + 1 + 1 ≤ j₀))
      push_cast
      linarith

end StationaryHarmonic.Elliptic.CrossingAux
