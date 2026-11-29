import StationaryHarmonic.Operator

/-!
# Polynomial multipliers

If `S g = 0` and `J` is a polynomial of degree at most `D`, then
`S^{D+1} (J g) = 0`, since `S (J g)(x) = Σ_b S_b [J(x + b) - J(x)] g(x + b)`.
-/

noncomputable section

namespace StationaryHarmonic

variable {d : ℕ}

namespace PolyDeg

/-- Constant functions have every degree. -/
theorem const (D : ℕ) (c : ℝ) : IsPolyDeg D (fun _ : Pt d => c) := by
  induction D generalizing c with
  | zero => intro x y; rfl
  | succ D ih =>
    intro b
    show IsPolyDeg D (fun _ : Pt d => c - c)
    rw [sub_self]
    exact ih 0

/-- Translation invariance: `J (· + a)` has the degree of `J`. -/
theorem shift {D : ℕ} {J : Pt d → ℝ} (hJ : IsPolyDeg D J) (a : Pt d) :
    IsPolyDeg D (fun x => J (x + a)) := by
  induction D generalizing J with
  | zero => intro x y; exact hJ _ _
  | succ D ih =>
    intro b
    show IsPolyDeg D (fun x => J (x + b + a) - J (x + a))
    have e : (fun x => J (x + b + a) - J (x + a)) = fun x => J (x + a + b) - J (x + a) := by
      funext x; rw [add_right_comm]
    rw [e]
    exact ih (hJ b)

/-- Closure under addition. -/
theorem add {D : ℕ} {F G : Pt d → ℝ} (hF : IsPolyDeg D F) (hG : IsPolyDeg D G) :
    IsPolyDeg D (fun x => F x + G x) := by
  induction D generalizing F G with
  | zero => intro x y; show F x + G x = F y + G y; rw [hF x y, hG x y]
  | succ D ih =>
    intro b
    show IsPolyDeg D (fun x => F (x + b) + G (x + b) - (F x + G x))
    have e : (fun x => F (x + b) + G (x + b) - (F x + G x)) =
        fun x => (F (x + b) - F x) + (G (x + b) - G x) := by
      funext x; ring
    rw [e]
    exact ih (hF b) (hG b)

/-- Degree `D` implies degree `D + 1`. -/
theorem succ_of {D : ℕ} {J : Pt d → ℝ} (hJ : IsPolyDeg D J) : IsPolyDeg (D + 1) J := by
  induction D generalizing J with
  | zero =>
    intro b x y
    show J (x + b) - J x = J (y + b) - J y
    rw [hJ (x + b) x, hJ (y + b) y, sub_self, sub_self]
  | succ D ih => intro b; exact ih (hJ b)

/-- If `S g = 0` then `S (J g)(x) = Σ_b S_b [J(x + b) - J(x)] g(x + b)`. -/
theorem apply_mul_eq_sum (S : Op d) {J g : Pt d → ℝ} (hg : S.apply g = 0) (x : Pt d) :
    S.apply (J * g) x =
      ∑ b ∈ S.coeff.support, S.coeff b * ((J (x + b) - J x) * g (x + b)) := by
  have h0 : S.apply g x = 0 := by rw [hg]; rfl
  simp only [Op.apply, Pi.mul_apply] at h0 ⊢
  have e : ∑ b ∈ S.coeff.support, S.coeff b * ((J (x + b) - J x) * g (x + b)) =
      ∑ b ∈ S.coeff.support, S.coeff b * (J (x + b) * g (x + b)) -
        J x * ∑ b ∈ S.coeff.support, S.coeff b * g (x + b) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [e, h0, mul_zero, sub_zero]

/-- Each translate of a solution is a solution. -/
theorem apply_shift_eq_zero (S : Op d) {g : Pt d → ℝ} (hg : S.apply g = 0) (a : Pt d) :
    S.apply (fun x => g (x + a)) = 0 := by
  funext x
  have h : S.apply g (x + a) = 0 := by rw [hg]; rfl
  simp only [Op.apply, Pi.zero_apply] at h ⊢
  rw [← h]
  exact Finset.sum_congr rfl fun b _ => by rw [add_right_comm]

/-- Linearity of `Op.apply` on a finite linear combination of functions. -/
theorem apply_lincomb (T : Op d) {α : Type*} (s : Finset α) (c : α → ℝ)
    (h : α → Pt d → ℝ) (y : Pt d) :
    T.apply (fun x => ∑ a ∈ s, c a * h a x) y = ∑ a ∈ s, c a * T.apply (h a) y := by
  simp only [Op.apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

end PolyDeg

open PolyDeg in
theorem IsPolyDeg.mono {D D' : ℕ} {J : Pt d → ℝ} (hJ : IsPolyDeg D J) (hDD : D ≤ D') :
    IsPolyDeg D' J := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hDD
  induction k with
  | zero => exact hJ
  | succ k ih => exact succ_of (ih (by omega))

open PolyDeg in
theorem IsPolyDeg.mul {D₁ D₂ : ℕ} {F G : Pt d → ℝ} (hF : IsPolyDeg D₁ F) (hG : IsPolyDeg D₂ G) :
    IsPolyDeg (D₁ + D₂) (F * G) := by
  have key : ∀ n (D₁ D₂ : ℕ) (F G : Pt d → ℝ), D₁ + D₂ = n → IsPolyDeg D₁ F →
      IsPolyDeg D₂ G → IsPolyDeg n (F * G) := by
    intro n
    induction n with
    | zero =>
      intro D₁ D₂ F G h hF hG
      obtain ⟨rfl, rfl⟩ : D₁ = 0 ∧ D₂ = 0 := by omega
      intro x y
      simp only [Pi.mul_apply, hF x y, hG x y]
    | succ n ih =>
      intro D₁ D₂ F G h hF hG b
      -- Leibniz rule: `Δ_b (F G) = (Δ_b F) · G (· + b) + F · Δ_b G`.
      have e : (fun x => (F * G) (x + b) - (F * G) x) =
          fun x => (F (x + b) - F x) * G (x + b) + F x * (G (x + b) - G x) := by
        funext x; simp only [Pi.mul_apply]; ring
      rw [e]
      apply add
      · rcases D₁ with _ | D₁
        · have e0 : (fun x => (F (x + b) - F x) * G (x + b)) = fun _ => 0 := by
            funext x; rw [hF (x + b) x, sub_self, zero_mul]
          rw [e0]
          exact const n 0
        · exact ih D₁ D₂ (fun x => F (x + b) - F x) (fun x => G (x + b)) (by omega) (hF b)
            (shift hG b)
      · rcases D₂ with _ | D₂
        · have e0 : (fun x => F x * (G (x + b) - G x)) = fun _ => 0 := by
            funext x; rw [hG (x + b) x, sub_self, mul_zero]
          rw [e0]
          exact const n 0
        · exact ih D₁ D₂ F (fun x => G (x + b) - G x) (by omega) hF (hG b)
  exact key _ D₁ D₂ F G rfl hF hG

open PolyDeg in
theorem apply_pow_mul_eq_zero (S : Op d) {D : ℕ} {J g : Pt d → ℝ} (hJ : IsPolyDeg D J)
    (hg : S.apply g = 0) : (S ^ (D + 1)).apply (J * g) = 0 := by
  induction D generalizing J g with
  | zero =>
    funext x
    rw [zero_add, pow_one, apply_mul_eq_sum S hg x, Pi.zero_apply]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [hJ (x + b) x, sub_self, zero_mul, mul_zero]
  | succ D ih =>
    rw [pow_succ, Op.apply_mul]
    funext y
    have e : S.apply (J * g) = fun x => ∑ b ∈ S.coeff.support,
        S.coeff b * ((fun x => J (x + b) - J x) * fun x => g (x + b)) x :=
      funext (apply_mul_eq_sum S hg)
    rw [e, apply_lincomb, Pi.zero_apply]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [ih (hJ b) (apply_shift_eq_zero S hg b), Pi.zero_apply, mul_zero]

end StationaryHarmonic
