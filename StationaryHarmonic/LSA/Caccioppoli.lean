import StationaryHarmonic.LSA.Defs
import StationaryHarmonic.Operator

/-!
# A Caccioppoli inequality

The numbers in this file (Lemma 3.1, (2.1), (3.2)) are those of the text this proof was first written from, not of the paper.

**Lemma 3.1**, proof, **Step 1**: the Caccioppoli inequality (3.2). For a symmetric
operator `S` with `s_b = 0` for `b ∉ Q_R` and the energy bound (2.1), for every `u`, direction
`j`, real `t ≥ 0` and real `w ≥ w₀ = 4 (R + 2)`,
`‖D_j u‖_{L²(Q_t)} ≤ (C₁ / w) (‖u‖_{L²(Q_{t+w})} + w² ‖S u‖_{L²(Q_{t+w})})`, where `Q_t = Q_{⌊t⌋}`.

As in the paper, let `χ(x) = ψ(|x|_∞)`, where `ψ` equals `1` on `[0, t + 1]`, equals `0` on
`[t + w / 2, ∞)` and is linear in between, so that `|χ(x + b) - χ(x)| ≤ 4R / w` for `b ∈ Q_R`.
Exchanging `(x, b)` with `(x + b, -b)` and using `s_b = s_{-b}` gives
`⟨χu, S(χu)⟩ - ⟨χ²u, Su⟩ = -½ Σ_{x,b} s_b u(x) u(x+b) (χ(x+b) - χ(x))²`. A nonzero term has an
endpoint in `Q_{t+w / 2}` and hence both endpoints in `Q_{t+w}`, so the right side is at most
`8 A R² w⁻² U²` in absolute value, where `U = ‖u‖_{L²(Q_{t+w})}` and `A = Σ_b |s_b|` (at most
the constant `max {1, Σ_b |s_b|}` of Section 3). Also
`|⟨χ²u, Su⟩| ≤ U V` with `V = ‖Su‖_{L²(Q_{t+w})}`. Since `D_j(χu) = D_j u` on `Q_t`, the bound (2.1)
for `χu` gives `‖D_j u‖²_{L²(Q_t)} ≤ C₀ (U V + 8 A R² w⁻² U²)`, and (3.2) follows from
`2 √(U V) ≤ U / w + w V`, with `C₁ = max {1, √C₀ (1/2 + R √(8A))}`.

This is `caccioppoli_real`, proved for real `t, w` as in the paper; the natural-radius form
`caccioppoli`, used in Steps 2 and 3, follows by casting (`⌊t⌋ = t`, `⌊t + w⌋ = t + w`).
-/

noncomputable section

open Finset

namespace StationaryHarmonic.LSA

variable {d : ℕ}

/-! ### The cutoff and the symmetrization -/

namespace Cacc

/-- `Q_n` is the closed ball of radius `n` for the sup norm. -/
theorem mem_cube_iff_norm {n : ℕ} {x : Pt d} : x ∈ cube d n ↔ ‖x‖ ≤ (n : ℝ) := by
  rw [pi_norm_le_iff_of_nonneg (Nat.cast_nonneg n)]
  simp only [cube, Fintype.mem_piFinset, Finset.mem_Icc, Int.norm_eq_abs, abs_le]
  refine forall_congr' fun k => ?_
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

/-- `‖e_j‖_∞ ≤ 1`. -/
theorem norm_unitVec_le (j : Fin d) : ‖unitVec j‖ ≤ 1 := by
  have : unitVec j ∈ cube d 1 := by
    simp only [cube, Fintype.mem_piFinset, Finset.mem_Icc, unitVec]
    intro k
    by_cases h : k = j
    · subst h; simp
    · simp [h]
  simpa using mem_cube_iff_norm.mp this

/-- A site of sup norm at most `s` lies in `Q_{⌊s⌋}`. -/
theorem mem_cube_floor_of_norm_le {s : ℝ} {x : Pt d} (h : ‖x‖ ≤ s) : x ∈ cube d ⌊s⌋₊ := by
  simp only [cube, Fintype.mem_piFinset, Finset.mem_Icc]
  intro i
  have h1 : ((x i).natAbs : ℝ) ≤ s := by
    rw [Nat.cast_natAbs, Int.cast_abs, ← Int.norm_eq_abs]
    exact (norm_le_pi_norm x i).trans h
  have h2 : (x i).natAbs ≤ ⌊s⌋₊ := Nat.le_floor h1
  omega

/-- A site of `Q_{⌊s⌋}` has sup norm at most `s`, for `s ≥ 0`. -/
theorem norm_le_of_mem_cube_floor {s : ℝ} (hs : 0 ≤ s) {x : Pt d} (h : x ∈ cube d ⌊s⌋₊) :
    ‖x‖ ≤ s :=
  (mem_cube_iff_norm.mp h).trans (Nat.floor_le hs)

/-- The profile `ψ`: it equals `1` on `[0, t + 1]`, `0` on `[t + w / 2, ∞)`, and is linear in
between (for `w > 2`). -/
def psi (t w : ℝ) (s : ℝ) : ℝ :=
  max 0 (min 1 ((t + w / 2 - s) / (w / 2 - 1)))

/-- The cutoff `χ(x) = ψ(|x|_∞)`. -/
def chi (t w : ℝ) (x : Pt d) : ℝ := psi t w ‖x‖

/-- `0 ≤ χ`. -/
theorem chi_nonneg (t w : ℝ) (x : Pt d) : 0 ≤ chi t w x := le_max_left _ _

/-- `χ ≤ 1`. -/
theorem chi_le_one (t w : ℝ) (x : Pt d) : chi t w x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

/-- `ψ = 1` on `[0, t + 1]`, so `χ = 1` where `|x|_∞ ≤ t + 1`. -/
theorem chi_eq_one {t w : ℝ} (hw : 2 < w) {x : Pt d} (hx : ‖x‖ ≤ t + 1) : chi t w x = 1 := by
  have ha : (0 : ℝ) < w / 2 - 1 := by linarith
  have h1 : 1 ≤ (t + w / 2 - ‖x‖) / (w / 2 - 1) := by
    rw [le_div_iff₀ ha]; linarith
  rw [chi, psi, min_eq_left h1, max_eq_right zero_le_one]

/-- `ψ = 0` on `[t + w / 2, ∞)`, so `χ` vanishes outside the open sup-ball of radius `t + w / 2`. -/
theorem norm_lt_of_chi_ne_zero {t w : ℝ} (hw : 2 < w) {x : Pt d} (h : chi t w x ≠ 0) :
    ‖x‖ < t + w / 2 := by
  have ha : (0 : ℝ) < w / 2 - 1 := by linarith
  by_contra hc
  rw [not_lt] at hc
  apply h
  have h1 : (t + w / 2 - ‖x‖) / (w / 2 - 1) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) ha.le
  rw [chi, psi, max_eq_left ((min_le_right _ _).trans h1)]

/-- The clamp `z ↦ max 0 (min 1 z)` is `1`-Lipschitz. -/
private theorem abs_clamp_sub_le (z z' : ℝ) :
    |max 0 (min 1 z) - max 0 (min 1 z')| ≤ |z - z'| := by
  have h1 := le_abs_self (z - z')
  have h2 := neg_abs_le (z - z')
  rw [abs_le]
  simp only [max_def, min_def]
  split_ifs <;> constructor <;> linarith

/-- `|χ(x + b) - χ(x)| ≤ 4R / w` for `b ∈ Q_R` (here `‖b‖_∞ ≤ R`), since `ψ` has slope
`(w / 2 - 1)⁻¹ ≤ 4 / w`. -/
theorem abs_chi_add_sub_le {t w : ℝ} (hw : 4 ≤ w) {R : ℝ} (x b : Pt d) (hb : ‖b‖ ≤ R) :
    |chi t w (x + b) - chi t w x| ≤ 4 * R / w := by
  have ha : (0 : ℝ) < w / 2 - 1 := by linarith
  have hwpos : (0 : ℝ) < w := by linarith
  have hR : 0 ≤ R := (norm_nonneg b).trans hb
  refine (abs_clamp_sub_le _ _).trans ?_
  rw [← sub_div, abs_div, abs_of_pos ha]
  have h1 : |t + w / 2 - ‖x + b‖ - (t + w / 2 - ‖x‖)| ≤ R := by
    have := abs_norm_sub_norm_le (x + b) x
    rw [add_sub_cancel_left, abs_sub_comm] at this
    calc |t + w / 2 - ‖x + b‖ - (t + w / 2 - ‖x‖)| = |‖x‖ - ‖x + b‖| := by ring_nf
      _ ≤ R := this.trans hb
  rw [div_le_div_iff₀ ha hwpos]
  nlinarith [abs_nonneg (t + w / 2 - ‖x + b‖ - (t + w / 2 - ‖x‖))]

/-- A site where the cutoff, or its translate by a vector of sup norm at most `r ≤ w / 2`, is
nonzero lies in `Q_{t+w}`. -/
theorem mem_cube_of_chi_ne_zero {t w : ℝ} (hw : 2 < w) {x b : Pt d} {r : ℝ} (hb : ‖b‖ ≤ r)
    (hr : r ≤ w / 2) (h : chi t w (x + b) ≠ 0 ∨ chi t w x ≠ 0) : x ∈ cube d ⌊t + w⌋₊ := by
  refine mem_cube_floor_of_norm_le ?_
  rcases h with h | h
  · have h1 := norm_lt_of_chi_ne_zero hw h
    have h2 : ‖x‖ ≤ ‖x + b‖ + ‖b‖ := by
      have := norm_sub_le (x + b) b
      rwa [add_sub_cancel_right] at this
    linarith
  · have h1 := norm_lt_of_chi_ne_zero hw h
    have h2 : 0 ≤ ‖b‖ := norm_nonneg _
    linarith

/-- Exchanging `(x, b)` with `(x + b, -b)` does not change a sum over pairs. -/
theorem finsum_exchange (Φ : Pt d × Pt d → ℝ) :
    ∑ᶠ p : Pt d × Pt d, Φ (p.1 + p.2, -p.2) = ∑ᶠ p, Φ p := by
  let e : Pt d × Pt d ≃ Pt d × Pt d :=
    { toFun := fun p => (p.1 + p.2, -p.2)
      invFun := fun p => (p.1 + p.2, -p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  exact finsum_comp_equiv e

/-- A sum over pairs supported in `Q × B` is the double sum over `Q` and `B`. -/
theorem finsum_eq_sum_sum {Φ : Pt d × Pt d → ℝ} {Q B : Finset (Pt d)}
    (h : ∀ x b, Φ (x, b) ≠ 0 → x ∈ Q ∧ b ∈ B) :
    ∑ᶠ p, Φ p = ∑ x ∈ Q, ∑ b ∈ B, Φ (x, b) := by
  rw [finsum_eq_sum_of_support_subset Φ (s := Q ×ˢ B), Finset.sum_product]
  intro p hp
  have := h p.1 p.2 hp
  simpa [Finset.mem_product] using this

/-- The energy of the cut-off function `χu`: `⟨χu, S(χu)⟩ ≤ U V + 8 A R² w⁻² U²`, with
`U² = ‖u‖²_{L²(Q_{t+w})}`, `V² = ‖S u‖²_{L²(Q_{t+w})}` and `A = Σ_b |s_b|`. It combines the
identity `⟨χu, S(χu)⟩ - ⟨χ²u, Su⟩ = -½ Σ_{x,b} s_b u(x) u(x+b) (χ(x+b) - χ(x))²`, the bound
`8 A R² w⁻² U²` for its right side and `|⟨χ²u, Su⟩| ≤ U V`. -/
theorem energy_cutoff_le (S : Op d) {R : ℕ} (hR : S.coeff.support ⊆ cube d R)
    (hsymm : S.IsSymm) (u : Pt d → ℝ) (t w : ℝ) (hw : 4 * ((R : ℝ) + 2) ≤ w) :
    ∑ᶠ x, (fun y => chi t w y * u y) x * S.apply (fun y => chi t w y * u y) x ≤
      √(boxNormSq ⌊t + w⌋₊ u) * √(boxNormSq ⌊t + w⌋₊ (S.apply u)) +
        8 * (∑ b ∈ S.coeff.support, |S.coeff b|) * (R : ℝ) ^ 2 / w ^ 2 *
          boxNormSq ⌊t + w⌋₊ u := by
  classical
  set B := S.coeff.support with hB
  set Q := cube d ⌊t + w⌋₊ with hQ
  set χ := chi (d := d) t w with hχ
  set A : ℝ := ∑ b ∈ B, |S.coeff b| with hA
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hw2 : 2 < w := by linarith
  have hwR : (0 : ℝ) < w := by linarith
  have hBn : ∀ b ∈ B, ‖b‖ ≤ (R : ℝ) := fun b hb => mem_cube_iff_norm.mp (hR hb)
  have hs0 : ∀ b, b ∉ B → S.coeff b = 0 := fun b hb => Finsupp.notMem_support_iff.mp hb
  have hsupp : ∀ x b, b ∈ B → (χ (x + b) ≠ 0 ∨ χ x ≠ 0) → x ∈ Q := by
    intro x b hb h
    exact mem_cube_of_chi_ne_zero hw2 (hBn b hb) (by linarith) h
  have hpair : ∀ (Ψ : Pt d → Pt d → ℝ), (∀ x b, b ∉ B → Ψ x b = 0) →
      (∀ x b, χ (x + b) = 0 → χ x = 0 → Ψ x b = 0) →
      ∀ x b, Ψ x b ≠ 0 → x ∈ Q ∧ b ∈ B := by
    intro Ψ h1 h2 x b h
    have hb : b ∈ B := by
      by_contra hb; exact h (h1 x b hb)
    refine ⟨hsupp x b hb ?_, hb⟩
    by_contra hc
    rw [not_or, not_not, not_not] at hc
    exact h (h2 x b hc.1 hc.2)
  -- the energy as a double sum
  have hE1 : ∑ᶠ x, (fun y => χ y * u y) x * S.apply (fun y => χ y * u y) x =
      ∑ x ∈ Q, ∑ b ∈ B, S.coeff b * (u x * u (x + b)) * (χ x * χ (x + b)) := by
    rw [finsum_eq_sum_of_support_subset _ (s := Q) ?_]
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [Op.apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      ring
    · intro x hx
      have h1 : χ x * u x ≠ 0 := left_ne_zero_of_mul hx
      have h2 : χ x ≠ 0 := left_ne_zero_of_mul h1
      have h3 := norm_lt_of_chi_ne_zero hw2 h2
      rw [Finset.mem_coe, hQ]
      have h4 := mem_cube_of_chi_ne_zero (b := 0) hw2 (r := 0) (by simp) (by linarith)
        (Or.inr h2)
      exact h4
  -- the symmetrization: the antisymmetric part vanishes
  have hF0 : ∑ x ∈ Q, ∑ b ∈ B,
      S.coeff b * (u x * u (x + b)) * (χ (x + b) ^ 2 - χ x ^ 2) = 0 := by
    set Φ : Pt d × Pt d → ℝ := fun p =>
      S.coeff p.2 * (u p.1 * u (p.1 + p.2)) * (χ (p.1 + p.2) ^ 2 - χ p.1 ^ 2) with hΦ
    have hsuppΦ : ∀ x b, Φ (x, b) ≠ 0 → x ∈ Q ∧ b ∈ B :=
      hpair (fun x b => Φ (x, b)) (fun x b hb => by simp [hΦ, hs0 b hb])
        (fun x b h1 h2 => by simp [hΦ, h1, h2])
    have h1 : ∑ᶠ p, Φ p = ∑ x ∈ Q, ∑ b ∈ B, Φ (x, b) := finsum_eq_sum_sum hsuppΦ
    have h2 : ∑ᶠ p : Pt d × Pt d, Φ (p.1 + p.2, -p.2) = ∑ᶠ p, -Φ p := by
      refine finsum_congr fun p => ?_
      simp only [hΦ, add_neg_cancel_right, ← hsymm p.2]
      ring
    rw [finsum_exchange, finsum_neg_distrib] at h2
    have h3 : ∑ᶠ p, Φ p = 0 := by linarith
    rw [h1] at h3
    exact h3
  -- the exchange for the squares
  have hM : ∑ x ∈ Q, ∑ b ∈ B, |S.coeff b| * u (x + b) ^ 2 * (χ (x + b) - χ x) ^ 2 =
      ∑ x ∈ Q, ∑ b ∈ B, |S.coeff b| * u x ^ 2 * (χ (x + b) - χ x) ^ 2 := by
    set Φ1 : Pt d × Pt d → ℝ := fun p =>
      |S.coeff p.2| * u p.1 ^ 2 * (χ (p.1 + p.2) - χ p.1) ^ 2 with hΦ1
    set Φ2 : Pt d × Pt d → ℝ := fun p =>
      |S.coeff p.2| * u (p.1 + p.2) ^ 2 * (χ (p.1 + p.2) - χ p.1) ^ 2 with hΦ2
    have e1 : ∑ᶠ p, Φ1 p = ∑ x ∈ Q, ∑ b ∈ B, Φ1 (x, b) :=
      finsum_eq_sum_sum (hpair (fun x b => Φ1 (x, b)) (fun x b hb => by simp [hΦ1, hs0 b hb])
        (fun x b h1 h2 => by simp [hΦ1, h1, h2]))
    have e2 : ∑ᶠ p, Φ2 p = ∑ x ∈ Q, ∑ b ∈ B, Φ2 (x, b) :=
      finsum_eq_sum_sum (hpair (fun x b => Φ2 (x, b)) (fun x b hb => by simp [hΦ2, hs0 b hb])
        (fun x b h1 h2 => by simp [hΦ2, h1, h2]))
    have h2 : ∑ᶠ p : Pt d × Pt d, Φ2 (p.1 + p.2, -p.2) = ∑ᶠ p, Φ1 p := by
      refine finsum_congr fun p => ?_
      simp only [hΦ1, hΦ2, add_neg_cancel_right, ← hsymm p.2]
      ring
    rw [finsum_exchange] at h2
    exact e2.symm.trans (h2.trans e1)
  -- the bound on the symmetric error term
  have hK : |∑ x ∈ Q, ∑ b ∈ B, S.coeff b * (u x * u (x + b)) * (χ (x + b) - χ x) ^ 2| ≤
      (4 * (R : ℝ) / w) ^ 2 * A * boxNormSq ⌊t + w⌋₊ u := by
    have hpt : ∀ x b, |S.coeff b * (u x * u (x + b)) * (χ (x + b) - χ x) ^ 2| ≤
        (|S.coeff b| * u x ^ 2 * (χ (x + b) - χ x) ^ 2 +
          |S.coeff b| * u (x + b) ^ 2 * (χ (x + b) - χ x) ^ 2) / 2 := by
      intro x b
      have h1 : |u x * u (x + b)| ≤ (u x ^ 2 + u (x + b) ^ 2) / 2 := by
        have := two_mul_le_add_sq |u x| |u (x + b)|
        rw [sq_abs, sq_abs] at this
        rw [abs_mul]; linarith
      have h2 : 0 ≤ |S.coeff b| * (χ (x + b) - χ x) ^ 2 := by positivity
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (χ (x + b) - χ x))]
      calc |S.coeff b| * |u x * u (x + b)| * (χ (x + b) - χ x) ^ 2
          = (|S.coeff b| * (χ (x + b) - χ x) ^ 2) * |u x * u (x + b)| := by ring
        _ ≤ (|S.coeff b| * (χ (x + b) - χ x) ^ 2) * ((u x ^ 2 + u (x + b) ^ 2) / 2) :=
          mul_le_mul_of_nonneg_left h1 h2
        _ = _ := by ring
    have hD : ∀ x, ∀ b ∈ B, (χ (x + b) - χ x) ^ 2 ≤ (4 * (R : ℝ) / w) ^ 2 := by
      intro x b hb
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (abs_chi_add_sub_le (t := t) (by linarith) x b (hBn b hb)) 2
    calc _ ≤ ∑ x ∈ Q, ∑ b ∈ B, |S.coeff b * (u x * u (x + b)) * (χ (x + b) - χ x) ^ 2| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          exact Finset.sum_le_sum fun x _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x ∈ Q, ∑ b ∈ B, (|S.coeff b| * u x ^ 2 * (χ (x + b) - χ x) ^ 2 +
          |S.coeff b| * u (x + b) ^ 2 * (χ (x + b) - χ x) ^ 2) / 2 :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun b _ => hpt x b
      _ = (∑ x ∈ Q, ∑ b ∈ B, |S.coeff b| * u x ^ 2 * (χ (x + b) - χ x) ^ 2 +
          ∑ x ∈ Q, ∑ b ∈ B, |S.coeff b| * u (x + b) ^ 2 * (χ (x + b) - χ x) ^ 2) / 2 := by
          rw [← Finset.sum_add_distrib, Finset.sum_div]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← Finset.sum_add_distrib, Finset.sum_div]
      _ = ∑ x ∈ Q, ∑ b ∈ B, |S.coeff b| * u x ^ 2 * (χ (x + b) - χ x) ^ 2 := by
          rw [hM]; ring
      _ ≤ ∑ x ∈ Q, ∑ b ∈ B, |S.coeff b| * u x ^ 2 * (4 * (R : ℝ) / w) ^ 2 :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun b hb =>
            mul_le_mul_of_nonneg_left (hD x b hb) (by positivity)
      _ = (4 * (R : ℝ) / w) ^ 2 * A * boxNormSq ⌊t + w⌋₊ u := by
          rw [boxNormSq, hA, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun b _ => ?_
          ring
  -- the main term, by Cauchy–Schwarz
  have hH : ∑ x ∈ Q, ∑ b ∈ B, S.coeff b * (u x * u (x + b)) * χ x ^ 2 ≤
      √(boxNormSq ⌊t + w⌋₊ u) * √(boxNormSq ⌊t + w⌋₊ (S.apply u)) := by
    have h1 : ∀ x, ∑ b ∈ B, S.coeff b * (u x * u (x + b)) * χ x ^ 2 =
        χ x ^ 2 * u x * S.apply u x := by
      intro x
      rw [Op.apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
    simp only [h1]
    calc ∑ x ∈ Q, χ x ^ 2 * u x * S.apply u x ≤ ∑ x ∈ Q, |u x| * |S.apply u x| := by
          refine Finset.sum_le_sum fun x _ => ?_
          have h0 : χ x ^ 2 ≤ 1 := pow_le_one₀ (chi_nonneg t w x) (chi_le_one t w x)
          calc χ x ^ 2 * u x * S.apply u x ≤ |χ x ^ 2 * u x * S.apply u x| := le_abs_self _
            _ = χ x ^ 2 * (|u x| * |S.apply u x|) := by
                rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _)]; ring
            _ ≤ 1 * (|u x| * |S.apply u x|) :=
                mul_le_mul_of_nonneg_right h0 (by positivity)
            _ = _ := one_mul _
      _ ≤ √(∑ x ∈ Q, |u x| ^ 2) * √(∑ x ∈ Q, |S.apply u x| ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      _ = _ := by simp only [sq_abs, boxNormSq, hQ]
  -- assembly
  have hsplit : ∑ x ∈ Q, ∑ b ∈ B, S.coeff b * (u x * u (x + b)) * (χ x * χ (x + b)) =
      ∑ x ∈ Q, ∑ b ∈ B, S.coeff b * (u x * u (x + b)) * χ x ^ 2
      - (∑ x ∈ Q, ∑ b ∈ B, S.coeff b * (u x * u (x + b)) * (χ (x + b) - χ x) ^ 2) / 2
      + (∑ x ∈ Q, ∑ b ∈ B,
          S.coeff b * (u x * u (x + b)) * (χ (x + b) ^ 2 - χ x ^ 2)) / 2 := by
    rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  have hc : (4 * (R : ℝ) / w) ^ 2 * A * boxNormSq ⌊t + w⌋₊ u / 2 =
      8 * A * (R : ℝ) ^ 2 / w ^ 2 * boxNormSq ⌊t + w⌋₊ u := by
    field_simp
    ring
  rw [hE1, hsplit, hF0]
  have := neg_abs_le
    (∑ x ∈ Q, ∑ b ∈ B, S.coeff b * (u x * u (x + b)) * (χ (x + b) - χ x) ^ 2)
  linarith

/-- `χ = 1` on `Q_{t+1}`, so `D_j (χu) = D_j u` on `Q_t`, and the full sum dominates. -/
theorem boxNormSq_le_finsum (u : Pt d → ℝ) (j : Fin d) {t w : ℝ} (ht : 0 ≤ t) (hw : 4 ≤ w) :
    boxNormSq ⌊t⌋₊ (fwdDiff j u) ≤ ∑ᶠ x, fwdDiff j (fun y => chi t w y * u y) x ^ 2 := by
  classical
  have hw2 : 2 < w := by linarith
  have he := norm_unitVec_le j
  rw [finsum_eq_sum_of_support_subset _ (s := cube d ⌊t + w⌋₊) ?_]
  · unfold boxNormSq
    calc ∑ x ∈ cube d ⌊t⌋₊, fwdDiff j u x ^ 2
        = ∑ x ∈ cube d ⌊t⌋₊, fwdDiff j (fun y => chi t w y * u y) x ^ 2 := by
          refine Finset.sum_congr rfl fun x hx => ?_
          have hx' := norm_le_of_mem_cube_floor ht hx
          have h1 : chi t w x = 1 := chi_eq_one hw2 (by linarith)
          have h2 : chi t w (x + unitVec j) = 1 := chi_eq_one hw2 (by
            have := norm_add_le x (unitVec j); linarith)
          simp only [fwdDiff, h1, h2, one_mul]
      _ ≤ ∑ x ∈ cube d ⌊t + w⌋₊, fwdDiff j (fun y => chi t w y * u y) x ^ 2 := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ => sq_nonneg _
          intro x hx
          exact mem_cube_floor_of_norm_le (by linarith [norm_le_of_mem_cube_floor ht hx])
  · intro x hx
    rw [Function.mem_support] at hx
    have hx' : fwdDiff j (fun y => chi t w y * u y) x ≠ 0 := fun h => hx (by simp [h])
    have hc : chi t w (x + unitVec j) ≠ 0 ∨ chi t w x ≠ 0 := by
      by_contra hc
      rw [not_or, not_not, not_not] at hc
      apply hx'
      simp [fwdDiff, hc.1, hc.2]
    rw [Finset.mem_coe]
    exact mem_cube_of_chi_ne_zero hw2 he (by linarith) hc

/-- `√(a + b) ≤ √a + √b`. -/
private theorem sqrt_add_le_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    √(a + b) ≤ √a + √b := by
  rw [Real.sqrt_le_left (by positivity), add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
  nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b]

/-- `2 √(U V) ≤ U / w + w V`. -/
private theorem two_mul_sqrt_le {U V w : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V) (hw : 0 < w) :
    2 * √(U * V) ≤ U / w + w * V := by
  rw [show U * V = (U / w) * (w * V) by field_simp]
  have h : √((U / w) * (w * V)) ≤ (U / w + w * V) / 2 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [sq_nonneg (U / w - w * V)]
  linarith

end Cacc

/-- **Lemma 3.1**, proof, Step 1: the Caccioppoli inequality (3.2) with real radii, for
real radii: there is `C₁ ≥ 1` such that for every `u`, `j`, real `t ≥ 0` and real
`w ≥ w₀ = 4 (R + 2)`, `‖D_j u‖_{L²(Q_t)} ≤ (C₁/w) (‖u‖_{L²(Q_{t+w})} + w² ‖S u‖_{L²(Q_{t+w})})`,
where `Q_t = Q_{⌊t⌋}`. Here `C₁ = max {1, √C₀ (1/2 + R √(8A))}` with `A = Σ_b |s_b|`. -/
theorem caccioppoli_real (S : Op d) {R : ℕ} (hR : S.coeff.support ⊆ cube d R) (hsymm : S.IsSymm)
    {C₀ : ℝ} (hC₀ : 0 < C₀) (hE : EnergyBound S C₀) :
    ∃ C₁ : ℝ, 1 ≤ C₁ ∧ ∀ (u : Pt d → ℝ) (j : Fin d) (t w : ℝ), 0 ≤ t → 4 * ((R : ℝ) + 2) ≤ w →
      Real.sqrt (boxNormSq ⌊t⌋₊ (fwdDiff j u)) ≤
        C₁ / w * (Real.sqrt (boxNormSq ⌊t + w⌋₊ u) +
          w ^ 2 * Real.sqrt (boxNormSq ⌊t + w⌋₊ (S.apply u))) := by
  classical
  set A : ℝ := ∑ b ∈ S.coeff.support, |S.coeff b| with hA
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun b _ => abs_nonneg _
  set C : ℝ := √C₀ * (1 / 2 + R * √(8 * A)) with hC
  have hC0 : 0 ≤ C := by positivity
  refine ⟨max 1 C, le_max_left _ _, ?_⟩
  intro u j t w ht hw
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hw2 : 2 < w := by linarith
  have hwR : (0 : ℝ) < w := by linarith
  have hvfin : (Function.support fun y => Cacc.chi t w y * u y).Finite := by
    refine (cube d ⌊t + w⌋₊).finite_toSet.subset ?_
    intro x hx
    have hχ : Cacc.chi t w x ≠ 0 := left_ne_zero_of_mul hx
    exact Cacc.mem_cube_of_chi_ne_zero (b := 0) hw2 (r := 0) (by simp) (by linarith) (Or.inr hχ)
  -- (2.1) for `χu`, and `D_j (χu) = D_j u` on `Q_t`
  have hP := (Cacc.boxNormSq_le_finsum u j ht (by linarith)).trans (hE _ hvfin j)
  have hEn := Cacc.energy_cutoff_le S hR hsymm u t w hw
  rw [← hA] at hEn
  set U := √(boxNormSq ⌊t + w⌋₊ u) with hU
  set V := √(boxNormSq ⌊t + w⌋₊ (S.apply u)) with hV
  have hU0 : 0 ≤ U := Real.sqrt_nonneg _
  have hV0 : 0 ≤ V := Real.sqrt_nonneg _
  have hU2 : boxNormSq ⌊t + w⌋₊ u = U ^ 2 :=
    (Real.sq_sqrt (Finset.sum_nonneg fun x _ => sq_nonneg _)).symm
  rw [hU2] at hEn
  -- `‖D_j u‖²_{L²(Q_t)} ≤ C₀ (U V + 8 A R² w⁻² U²)`
  have hP2 : boxNormSq ⌊t⌋₊ (fwdDiff j u) ≤ C₀ * (U * V + 8 * A * (R : ℝ) ^ 2 / w ^ 2 * U ^ 2) :=
    hP.trans (mul_le_mul_of_nonneg_left hEn hC₀.le)
  have herr : 8 * A * (R : ℝ) ^ 2 / w ^ 2 * U ^ 2 = (R * √(8 * A) * (U / w)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 8 * A by positivity), div_pow]
    ring
  -- take square roots and use `2 √(U V) ≤ U / w + w V`
  have hAM := Cacc.two_mul_sqrt_le hU0 hV0 hwR
  calc √(boxNormSq ⌊t⌋₊ (fwdDiff j u))
      ≤ √(C₀ * (U * V + 8 * A * (R : ℝ) ^ 2 / w ^ 2 * U ^ 2)) := Real.sqrt_le_sqrt hP2
    _ = √C₀ * √(U * V + (R * √(8 * A) * (U / w)) ^ 2) := by
        rw [herr, Real.sqrt_mul hC₀.le]
    _ ≤ √C₀ * (√(U * V) + R * √(8 * A) * (U / w)) := by
        gcongr
        refine (Cacc.sqrt_add_le_add_sqrt (by positivity) (by positivity)).trans ?_
        rw [Real.sqrt_sq (by positivity)]
    _ ≤ √C₀ * ((U / w + w * V) / 2 + R * √(8 * A) * (U / w + w * V)) := by
        gcongr
        · linarith
        · nlinarith [mul_nonneg hwR.le hV0]
    _ = C / w * (U + w ^ 2 * V) := by
        rw [hC]; field_simp
    _ ≤ max 1 C / w * (U + w ^ 2 * V) := by
        gcongr; exact le_max_right _ _

/-- The Caccioppoli inequality (3.2) for natural radii, the form used in Steps 2–3; it is
`caccioppoli_real` for `t, w ∈ ℕ`, since `⌊t⌋ = t` and `⌊t + w⌋ = t + w`. -/
theorem caccioppoli (S : Op d) {R : ℕ} (hR : S.coeff.support ⊆ cube d R) (hsymm : S.IsSymm)
    {C₀ : ℝ} (hC₀ : 0 < C₀) (hE : EnergyBound S C₀) :
    ∃ C₁ : ℝ, 1 ≤ C₁ ∧ CaccioppoliBound S R C₁ := by
  obtain ⟨C₁, hC₁, h⟩ := caccioppoli_real S hR hsymm hC₀ hE
  refine ⟨C₁, hC₁, fun u j t w hw => ?_⟩
  have h1 := h u j t w (Nat.cast_nonneg t) (by exact_mod_cast hw)
  rwa [Nat.floor_natCast, ← Nat.cast_add, Nat.floor_natCast] at h1

end StationaryHarmonic.LSA
