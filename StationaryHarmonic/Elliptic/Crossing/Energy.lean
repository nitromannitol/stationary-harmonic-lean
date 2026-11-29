import StationaryHarmonic.Homogenization.SquareLattice

/-!
# The crossing estimate, step 1: the Caccioppoli bound for the energy of `ηu`

Helper file of `Elliptic/Crossing.lean` (the energy proof of the crossing estimate, Chelkak, Lemma 2.10,
in the instance used). Everything is centred at `0`. For `0 ≤ u ≤ 1` with `u = 0` or
`condLap c u = 0` at each site of `Q_{2n}`, and the cutoff `η = min 1 (max 0 (2 - |z|_∞/n))`, testing
the equation against `η²u` and summing by parts (`SqLat.Rec.sbp`) gives
`Σ_edges a (η_z u_z - η_w u_w)² = Σ_edges a u_z u_w (η_z - η_w)² ≤ 2Λ|Q_{2n+1}|/n² ≤ 98Λ`.
-/

noncomputable section

open Finset

namespace StationaryHarmonic.Elliptic.CrossingAux

open StationaryHarmonic.Homogenization StationaryHarmonic.Homogenization.SqLat.Rec

/-- The cutoff `η(z) = min 1 (max 0 (2 - |z|_∞/n))`. -/
def cutoff (n : ℕ) (z : Pt 2) : ℝ := min 1 (max 0 (2 - (nrm z : ℝ) / n))

lemma cutoff_eq_one {n : ℕ} (hn : 1 ≤ n) {z : Pt 2} (hz : nrm z ≤ n) : cutoff n z = 1 := by
  unfold cutoff
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have : (nrm z : ℝ) / n ≤ 1 := by rw [div_le_one hn']; exact_mod_cast hz
  rw [min_eq_left]
  exact le_max_of_le_right (by linarith)

lemma cutoff_eq_zero {n : ℕ} (hn : 1 ≤ n) {z : Pt 2} (hz : 2 * n ≤ nrm z) : cutoff n z = 0 := by
  unfold cutoff
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have : 2 ≤ (nrm z : ℝ) / n := by rw [le_div_iff₀ hn']; exact_mod_cast hz
  rw [max_eq_left (by linarith)]
  simp

lemma cutoff_lip {n : ℕ} (hn : 1 ≤ n) (z : Pt 2) (i : Fin 2) :
    (cutoff n (z + unitVec i) - cutoff n z) ^ 2 ≤ 1 / (n : ℝ) ^ 2 := by
  have key : ∀ a b : ℝ, |min 1 (max 0 a) - min 1 (max 0 b)| ≤ |a - b| := by
    intro a b
    calc |min 1 (max 0 a) - min 1 (max 0 b)| ≤ max |1 - 1| |max 0 a - max 0 b| :=
          abs_min_sub_min_le_max _ _ _ _
      _ = |max a 0 - max b 0| := by
          rw [sub_self, abs_zero, max_eq_right (abs_nonneg _), max_comm 0 a, max_comm 0 b]
      _ ≤ |a - b| := abs_max_sub_max_le_abs _ _ _
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := nrm_add_unit z i
  have hd : |(2 - (nrm (z + unitVec i) : ℝ) / n) - (2 - (nrm z : ℝ) / n)| ≤ 1 / n := by
    rw [show (2 - (nrm (z + unitVec i) : ℝ) / n) - (2 - (nrm z : ℝ) / n) =
      ((nrm z : ℝ) - nrm (z + unitVec i)) / n by ring, abs_div, abs_of_pos hn']
    refine div_le_div_of_nonneg_right ?_ hn'.le
    rw [abs_le]
    constructor
    · have : (nrm (z + unitVec i) : ℝ) ≤ nrm z + 1 := by exact_mod_cast h1.1
      linarith
    · have : (nrm z : ℝ) ≤ nrm (z + unitVec i) + 1 := by exact_mod_cast h1.2
      linarith
  have h2 := (key _ _).trans hd
  rw [← sq_abs, one_div, ← inv_pow]
  have h3 : |cutoff n (z + unitVec i) - cutoff n z| ≤ (n : ℝ)⁻¹ := by
    rw [← one_div]; exact h2
  exact pow_le_pow_left₀ (abs_nonneg _) h3 2

/-- The edge identity `(η_z² u_z - η_w² u_w)(u_z - u_w) = (η_z u_z - η_w u_w)² - u_z u_w (η_z - η_w)²`. -/
lemma edge_identity (a b p q : ℝ) :
    (b ^ 2 * q - a ^ 2 * p) * (q - p) = (b * q - a * p) ^ 2 - p * q * (b - a) ^ 2 := by
  ring

/-- The Caccioppoli bound: the energy of `ηu` over the edges of `Q_{2n+1}` is at most `98Λ`. -/
lemma energy_le {Λ : ℝ} (hΛ : 1 ≤ Λ) (c : Pt 2 → Fin 2 → ℝ) (hc : CondBounds Λ c)
    (u : Pt 2 → ℝ) (hu0 : ∀ z, 0 ≤ u z) (hu1 : ∀ z, u z ≤ 1) {n : ℕ} (hn : 1 ≤ n)
    (hharm : ∀ z ∈ cube 2 (2 * n), u z = 0 ∨ condLap c u z = 0) :
    ∑ z ∈ cube 2 (2 * n + 1), ∑ i, c z i *
      (cutoff n (z + unitVec i) * u (z + unitVec i) - cutoff n z * u z) ^ 2 ≤ 98 * Λ := by
  have hΛ0 : 0 < Λ := by linarith
  set η := cutoff n with hη
  set φ : Pt 2 → ℝ := fun z => η z ^ 2 * u z with hφ
  have hφs : ∀ z ∉ cube 2 (2 * n), φ z = 0 := by
    intro z hz
    rw [mem_cube_iff, not_le] at hz
    simp only [hφ, hη, cutoff_eq_zero hn hz.le]
    ring
  have hsbp := sbp c φ u (2 * n) hφs
  have h0 : ∑ z ∈ cube 2 (2 * n), φ z * condLap c u z = 0 := by
    refine Finset.sum_eq_zero fun z hz => ?_
    rcases hharm z hz with h | h <;> simp [hφ, h]
  rw [h0, neg_zero] at hsbp
  have hpt : ∀ z i, c z i * (η (z + unitVec i) * u (z + unitVec i) - η z * u z) ^ 2 =
      c z i * (φ (z + unitVec i) - φ z) * (u (z + unitVec i) - u z) +
        c z i * (u z * u (z + unitVec i) * (η (z + unitVec i) - η z) ^ 2) := by
    intro z i
    simp only [hφ]
    ring
  have hterm : ∀ z i, c z i * (u z * u (z + unitVec i) * (η (z + unitVec i) - η z) ^ 2) ≤
      Λ * (1 / (n : ℝ) ^ 2) := by
    intro z i
    have huu : u z * u (z + unitVec i) ≤ 1 := by
      nlinarith [hu0 z, hu1 z, hu0 (z + unitVec i), hu1 (z + unitVec i)]
    have hl := cutoff_lip hn z i
    calc c z i * (u z * u (z + unitVec i) * (η (z + unitVec i) - η z) ^ 2)
        ≤ Λ * (1 * (1 / (n : ℝ) ^ 2)) := by
          apply mul_le_mul (hc z i).2 _ (mul_nonneg (mul_nonneg (hu0 _) (hu0 _)) (sq_nonneg _))
            hΛ0.le
          exact mul_le_mul huu hl (sq_nonneg _) zero_le_one
      _ = _ := by ring
  have h7 : (4 * (n : ℝ) + 3) ^ 2 ≤ 49 * (n : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  calc ∑ z ∈ cube 2 (2 * n + 1), ∑ i, c z i *
        (η (z + unitVec i) * u (z + unitVec i) - η z * u z) ^ 2
      = ∑ z ∈ cube 2 (2 * n + 1), ∑ i,
          (c z i * (φ (z + unitVec i) - φ z) * (u (z + unitVec i) - u z) +
            c z i * (u z * u (z + unitVec i) * (η (z + unitVec i) - η z) ^ 2)) := by
        simp only [hpt]
    _ = ∑ z ∈ cube 2 (2 * n + 1), ∑ i,
          c z i * (u z * u (z + unitVec i) * (η (z + unitVec i) - η z) ^ 2) := by
        simp only [Finset.sum_add_distrib, hsbp, zero_add]
    _ ≤ ∑ z ∈ cube 2 (2 * n + 1), ∑ _i : Fin 2, Λ * (1 / (n : ℝ) ^ 2) :=
        Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun i _ => hterm z i
    _ = (4 * (n : ℝ) + 3) ^ 2 * (2 * Λ) / (n : ℝ) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, card_cube2,
          nsmul_eq_mul]
        push_cast
        ring
    _ ≤ 98 * Λ := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_right h7 (by linarith : (0 : ℝ) ≤ 2 * Λ)]

end StationaryHarmonic.Elliptic.CrossingAux
