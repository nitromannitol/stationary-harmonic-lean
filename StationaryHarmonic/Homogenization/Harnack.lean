import StationaryHarmonic.Homogenization.Interior

/-!
# Section 6.1: the Harnack inequality and Hölder continuity of Delmotte

Paper: Section 6.1 (the paragraph before (6.3)): "the local
maximum bound in the proof of Delmotte, Proposition 5.3, and the Hölder estimate of Delmotte,
Proposition 6.2, applied to the harmonic coordinates". The local maximum bound is `delmotte_5_3`
(`Interior.lean`). Delmotte deduces Proposition 6.2 from his elliptic Harnack inequality
(Théorème 1, via Théorème 5.4), stated here too. Conductances are in `[Λ⁻¹, Λ]` and balls are boxes
`x₀ + Q_n`. Both are proved here, from `delmotte_5_3`. The numbers in this file (Section 6.1, (6.3)) are those of the text this proof was first written from, not of the paper.

**Route.** Delmotte proves Théorème 1 from the John–Nirenberg lemma (§2), the BMO bound for
`log u` (Lemme 3.2, giving `φ(+q) ≤ Cφ(-q)`, Théorème 3.3) and Moser's iteration for positive and
negative powers (§5, Théorème 5.4). We keep his Lemme 3.2 and Proposition 5.3, and replace
John–Nirenberg and Théorème 3.3 by a De Giorgi measure lemma and the Krylov–Safonov growth
argument:
1. Green's identity (Delmotte, Prop. 3.1) and the log-Caccioppoli inequality (Lemme 3.2, `L²` form).
2. The Poincaré inequality on boxes (Delmotte's hypothesis; proved for `ℤ^d` by induction on `d`).
3. The measure lemma: if `u ≥ s` on a fraction `δ` of `z + Q_{2r}`, then `u ≥ γ(δ) s` on `z + Q_r`
   (Prop. 5.3 applied to the subsolution `(log s - log u)_+`, with 1 and 2).
4. Expansion of positivity, by iterating 3 over doubling boxes.
5. The growth step (Prop. 5.3 applied to `(u - t/2)_+`) and the Krylov–Safonov iteration give the
   Harnack inequality for `x₀ + Q_m` inside `x₀ + Q_{40m}`.
6. Harnack chains (Delmotte, end of §1), with the local Harnack inequality for small boxes, give
   `delmotte_harnack`.
7. `delmotte_6_2` follows as in Delmotte's proof of Prop. 6.2: oscillation decay by a factor
   `θ < 1` from `x + Q_{5ρ}` to `x + Q_ρ`, iterated.

| Lean | Paper |
| --- | --- |
| `delmotte_harnack` | Delmotte, Théorème 5.4 / Théorème 1: the elliptic Harnack inequality |
| `delmotte_6_2` | Delmotte, Prop. 6.2: Hölder continuity |
| `HarnackAux.green` | Delmotte, Prop. 3.1 (summation by parts) |
| `HarnackAux.log_caccioppoli` | Delmotte, Lemme 3.2 (`log u` has bounded `L²` oscillation) |
| `HarnackAux.poincare_cube`, `poincare_vanish` | Delmotte's Poincaré hypothesis, on `ℤ^d` boxes |
| `HarnackAux.measure_lemma`, `expansion` | in place of the John–Nirenberg lemma and Théorème 3.3 |
| `HarnackAux.growth_lemma`, `harnack_core` | in place of Théorème 5.4 (Krylov–Safonov argument) |
| `HarnackAux.clamp_chain`, `l1_chain` | the Harnack chains of Delmotte, §1 |
| `HarnackAux.osc_step`, `osc_iter` | Delmotte, proof of Prop. 6.2 |
-/

noncomputable section

open Finset

namespace StationaryHarmonic.Homogenization

variable {d : ℕ}

namespace HarnackAux

/-! ### Boxes -/
theorem mem_cube_iff_norm {n : ℕ} {x : Pt d} : x ∈ cube d n ↔ ‖x‖ ≤ (n : ℝ) := by
  rw [pi_norm_le_iff_of_nonneg (Nat.cast_nonneg n)]
  simp only [cube, Fintype.mem_piFinset, Finset.mem_Icc, Int.norm_eq_abs, abs_le]
  refine forall_congr' fun k => ?_
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

theorem mem_boxAt_iff_sub {x y : Pt d} {r : ℕ} : y ∈ boxAt x r ↔ y - x ∈ cube d r := by
  simp only [boxAt, Finset.mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩; simpa using ha
  · intro h; exact ⟨y - x, h, by abel⟩

theorem mem_boxAt {x y : Pt d} {r : ℕ} : y ∈ boxAt x r ↔ ∀ i, |y i - x i| ≤ (r : ℤ) := by
  rw [mem_boxAt_iff_sub]
  simp only [cube, Fintype.mem_piFinset, Finset.mem_Icc, Pi.sub_apply, abs_le]

theorem mem_boxAt_iff_norm {x y : Pt d} {r : ℕ} : y ∈ boxAt x r ↔ ‖y - x‖ ≤ (r : ℝ) := by
  rw [mem_boxAt_iff_sub, mem_cube_iff_norm]

theorem center_mem_boxAt (x : Pt d) (r : ℕ) : x ∈ boxAt x r := by
  rw [mem_boxAt]; intro i; simp

theorem boxAt_subset {x x' : Pt d} {k r r' : ℕ} (hx : x ∈ boxAt x' k) (h : k + r ≤ r') :
    boxAt x r ⊆ boxAt x' r' := by
  intro y hy
  rw [mem_boxAt] at hx hy ⊢
  intro i
  have h1 := hx i
  have h2 := hy i
  have h3 : (k : ℤ) + r ≤ r' := by exact_mod_cast h
  rw [abs_le] at h1 h2 ⊢
  constructor <;> omega

theorem boxAt_mono (x : Pt d) {r r' : ℕ} (h : r ≤ r') : boxAt x r ⊆ boxAt x r' :=
  boxAt_subset (center_mem_boxAt x 0) (by omega)

theorem mem_boxAt_comm {x y : Pt d} {r : ℕ} : y ∈ boxAt x r ↔ x ∈ boxAt y r := by
  rw [mem_boxAt, mem_boxAt]
  refine forall_congr' fun i => ?_
  rw [abs_sub_comm]

theorem mem_boxAt_trans {x y z : Pt d} {r s : ℕ} (h1 : y ∈ boxAt x r) (h2 : z ∈ boxAt y s) :
    z ∈ boxAt x (r + s) :=
  boxAt_subset h1 (le_refl _) h2

theorem unitVec_apply (j i : Fin d) : (unitVec j : Pt d) i = if i = j then 1 else 0 := by
  simp [unitVec, Pi.single_apply]

theorem add_unitVec_mem {x y : Pt d} {r : ℕ} (h : y ∈ boxAt x r) (j : Fin d) :
    y + unitVec j ∈ boxAt x (r + 1) := by
  rw [mem_boxAt] at h ⊢
  intro i
  have := h i
  simp only [Pi.add_apply, unitVec_apply]
  rw [abs_le] at this ⊢
  push_cast
  split_ifs <;> constructor <;> omega

theorem sub_unitVec_mem {x y : Pt d} {r : ℕ} (h : y ∈ boxAt x r) (j : Fin d) :
    y - unitVec j ∈ boxAt x (r + 1) := by
  rw [mem_boxAt] at h ⊢
  intro i
  have := h i
  simp only [Pi.sub_apply, unitVec_apply]
  rw [abs_le] at this ⊢
  push_cast
  split_ifs <;> constructor <;> omega

theorem card_cube (d r : ℕ) : (cube d r).card = (2 * r + 1) ^ d := by
  simp only [cube, Fintype.card_piFinset, Int.card_Icc, prod_const, card_univ, Fintype.card_fin]
  congr 1
  omega

theorem card_boxAt (x : Pt d) (r : ℕ) : (boxAt x r).card = (2 * r + 1) ^ d := by
  rw [boxAt, card_image_of_injective _ (add_right_injective x), card_cube]

theorem card_boxAt_real (x : Pt d) (r : ℕ) : ((boxAt x r).card : ℝ) = (2 * (r : ℝ) + 1) ^ d := by
  rw [card_boxAt]; push_cast; ring

theorem card_boxAt_pos (x : Pt d) (r : ℕ) : (0 : ℝ) < (boxAt x r).card := by
  rw [card_boxAt_real]; positivity

theorem sum_boxAt_eq (x : Pt d) (r : ℕ) (F : Pt d → ℝ) :
    ∑ y ∈ boxAt x r, F y = ∑ y ∈ cube d r, F (x + y) := by
  rw [boxAt, sum_image (fun a _ b _ h => add_left_cancel h)]

/-! ### Sub- and supersolutions -/
theorem CondBounds.nonneg {Λ : ℝ} (hΛ : 1 ≤ Λ) {c : Pt d → Fin d → ℝ} (hc : CondBounds Λ c)
    (x : Pt d) (j : Fin d) : 0 ≤ c x j :=
  le_trans (inv_nonneg.mpr (by linarith)) (hc x j).1

theorem condLap_mono (c : Pt d → Fin d → ℝ) (hc : ∀ x j, 0 ≤ c x j) (f g : Pt d → ℝ) (x : Pt d)
    (h1 : ∀ j, f (x + unitVec j) - f x ≤ g (x + unitVec j) - g x)
    (h2 : ∀ j, f (x - unitVec j) - f x ≤ g (x - unitVec j) - g x) :
    condLap c f x ≤ condLap c g x := by
  unfold condLap
  apply Finset.sum_le_sum
  intro j _
  have := mul_le_mul_of_nonneg_left (h1 j) (hc x j)
  have := mul_le_mul_of_nonneg_left (h2 j) (hc (x - unitVec j) j)
  linarith

theorem condLap_affine (c : Pt d → Fin d → ℝ) (u : Pt d → ℝ) (a b : ℝ) (x : Pt d) :
    condLap c (fun y => a * u y + b) x = a * condLap c u x := by
  unfold condLap
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem condLap_max_nonneg (c : Pt d → Fin d → ℝ) (hc : ∀ x j, 0 ≤ c x j) (f g : Pt d → ℝ)
    (x : Pt d) (hf : 0 ≤ condLap c f x) (hg : 0 ≤ condLap c g x) :
    0 ≤ condLap c (fun y => max (f y) (g y)) x := by
  rcases le_total (g x) (f x) with h | h
  · refine le_trans hf (condLap_mono c hc _ _ x ?_ ?_)
    · intro j; simp only [max_eq_left h]
      linarith [le_max_left (f (x + unitVec j)) (g (x + unitVec j))]
    · intro j; simp only [max_eq_left h]
      linarith [le_max_left (f (x - unitVec j)) (g (x - unitVec j))]
  · refine le_trans hg (condLap_mono c hc _ _ x ?_ ?_)
    · intro j; simp only [max_eq_right h]
      linarith [le_max_right (f (x + unitVec j)) (g (x + unitVec j))]
    · intro j; simp only [max_eq_right h]
      linarith [le_max_right (f (x - unitVec j)) (g (x - unitVec j))]

/-- `y ↦ K - log u(y)` is a subsolution where `u > 0` is harmonic (convexity of `-log`). -/
theorem condLap_neg_log_nonneg (c : Pt d → Fin d → ℝ) (hc : ∀ x j, 0 ≤ c x j) (u : Pt d → ℝ)
    (x : Pt d) (hx : 0 < u x) (hp : ∀ j, 0 < u (x + unitVec j)) (hm : ∀ j, 0 < u (x - unitVec j))
    (hu : condLap c u x = 0) (K : ℝ) :
    0 ≤ condLap c (fun y => K - Real.log (u y)) x := by
  have key : ∀ y, 0 < u y → (-(u x)⁻¹ * u y + 0) - (-(u x)⁻¹ * u x + 0) ≤
      (K - Real.log (u y)) - (K - Real.log (u x)) := by
    intro y hy
    have h := Real.log_le_sub_one_of_pos (div_pos hy hx)
    rw [Real.log_div hy.ne' hx.ne'] at h
    have : (u x)⁻¹ * u x = 1 := inv_mul_cancel₀ hx.ne'
    have h2 : u y / u x = (u x)⁻¹ * u y := by rw [div_eq_inv_mul]
    rw [h2] at h
    linarith
  have := condLap_mono c hc (fun y => -(u x)⁻¹ * u y + 0) (fun y => K - Real.log (u y)) x
    (fun j => key _ (hp j)) (fun j => key _ (hm j))
  rw [condLap_affine, hu, mul_zero] at this
  exact this

/-- The local Harnack inequality: if `u ≥ 0` near `x` and `u` is harmonic at `x`, then
`u(x ± e_j) ≤ 2dΛ² u(x)`. -/
theorem local_harnack {Λ : ℝ} (hΛ : 1 ≤ Λ) {c : Pt d → Fin d → ℝ} (hc : CondBounds Λ c)
    (u : Pt d → ℝ) (x : Pt d) (hp : ∀ j, 0 ≤ u (x + unitVec j)) (hm : ∀ j, 0 ≤ u (x - unitVec j))
    (hu : condLap c u x = 0) (j : Fin d) :
    u (x + unitVec j) ≤ 2 * d * Λ ^ 2 * u x ∧ u (x - unitVec j) ≤ 2 * d * Λ ^ 2 * u x := by
  have hc0 := CondBounds.nonneg hΛ hc
  have hΛ0 : 0 < Λ := by linarith
  -- Σ_j (c⁺ u⁺ + c⁻ u⁻) = (Σ_j (c⁺ + c⁻)) u x
  have hsum : ∑ i, (c x i * u (x + unitVec i) + c (x - unitVec i) i * u (x - unitVec i)) =
      (∑ i, (c x i + c (x - unitVec i) i)) * u x := by
    unfold condLap at hu
    rw [Finset.sum_mul]
    have : ∑ i, (c x i * (u (x + unitVec i) - u x) +
        c (x - unitVec i) i * (u (x - unitVec i) - u x))
        = ∑ i, (c x i * u (x + unitVec i) + c (x - unitVec i) i * u (x - unitVec i)) -
          ∑ i, (c x i + c (x - unitVec i) i) * u x := by
      rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro i _; ring
    linarith
  have hux : 0 ≤ u x := by
    by_contra hneg
    have hneg := not_le.mp hneg
    have h1 : 0 ≤ ∑ i, (c x i * u (x + unitVec i) + c (x - unitVec i) i * u (x - unitVec i)) :=
      Finset.sum_nonneg fun i _ =>
        add_nonneg (mul_nonneg (hc0 _ _) (hp i)) (mul_nonneg (hc0 _ _) (hm i))
    have hd : 0 < d := Fin.pos j
    have h2 : 0 < ∑ i, (c x i + c (x - unitVec i) i) := by
      apply Finset.sum_pos
      · intro i _
        have := (hc x i).1; have := (hc (x - unitVec i) i).1
        have : 0 < Λ⁻¹ := inv_pos.mpr hΛ0
        linarith
      · exact ⟨j, Finset.mem_univ _⟩
    nlinarith
  have hbound : ∑ i, (c x i + c (x - unitVec i) i) ≤ 2 * d * Λ := by
    have : ∑ i, (c x i + c (x - unitVec i) i) ≤ ∑ _i : Fin d, (Λ + Λ) :=
      Finset.sum_le_sum fun i _ => add_le_add (hc x i).2 (hc (x - unitVec i) i).2
    simp at this; linarith
  have hterm : ∀ i, c x i * u (x + unitVec i) ≤ 2 * d * Λ * u x ∧
      c (x - unitVec i) i * u (x - unitVec i) ≤ 2 * d * Λ * u x := by
    intro i
    have hle := Finset.single_le_sum (f := fun i => c x i * u (x + unitVec i) +
      c (x - unitVec i) i * u (x - unitVec i))
      (fun i _ => add_nonneg (mul_nonneg (hc0 _ _) (hp i)) (mul_nonneg (hc0 _ _) (hm i)))
      (Finset.mem_univ i)
    rw [hsum] at hle
    have h3 : (∑ i, (c x i + c (x - unitVec i) i)) * u x ≤ 2 * d * Λ * u x :=
      mul_le_mul_of_nonneg_right hbound hux
    have := mul_nonneg (hc0 x i) (hp i)
    have := mul_nonneg (hc0 (x - unitVec i) i) (hm i)
    constructor <;> linarith
  obtain ⟨h1, h2⟩ := hterm j
  have key : ∀ a v : ℝ, 0 ≤ v → Λ⁻¹ ≤ a → a * v ≤ 2 * d * Λ * u x → v ≤ 2 * d * Λ ^ 2 * u x := by
    intro a v hv ha hav
    have : Λ⁻¹ * v ≤ 2 * d * Λ * u x := le_trans (mul_le_mul_of_nonneg_right ha hv) hav
    have h5 : v = Λ * (Λ⁻¹ * v) := by field_simp
    rw [h5]
    calc Λ * (Λ⁻¹ * v) ≤ Λ * (2 * d * Λ * u x) := mul_le_mul_of_nonneg_left this hΛ0.le
      _ = 2 * d * Λ ^ 2 * u x := by ring
  exact ⟨key _ _ (hp j) (hc x j).1 h1, key _ _ (hm j) (hc _ j).1 h2⟩

/-! ### Elementary inequalities for the logarithm -/
/-- `(log b - log a)² ≤ 4 (b - a)² / (ab)` for `0 < a ≤ b`. -/
theorem log_sub_sq_le_aux {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (Real.log b - Real.log a) ^ 2 ≤ 4 * ((b - a) ^ 2 / (a * b)) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  set r := b / a with hr_def
  have hr : 1 ≤ r := by rw [hr_def, le_div_iff₀ ha]; linarith
  set t := Real.sqrt r with ht_def
  have ht : 1 ≤ t := by rw [ht_def]; exact Real.one_le_sqrt.mpr hr
  have ht0 : 0 < t := by linarith
  have ht2 : t ^ 2 = r := Real.sq_sqrt (by linarith)
  have hlogr : Real.log b - Real.log a = 2 * Real.log t := by
    rw [← Real.log_div hb.ne' ha.ne', ht_def, Real.log_sqrt (by linarith)]
    ring
  have hlogt : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos ht0
  have hlogt0 : 0 ≤ Real.log t := Real.log_nonneg ht
  have hX : (b - a) ^ 2 / (a * b) = ((t ^ 2 - 1) / t) ^ 2 := by
    rw [div_pow, ht2, hr_def]
    field_simp
  have h1 : Real.log t ≤ (t ^ 2 - 1) / t := by
    rw [le_div_iff₀ ht0]
    nlinarith
  rw [hlogr, hX]
  have := pow_le_pow_left₀ hlogt0 h1 2
  nlinarith

theorem log_sub_sq_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (Real.log b - Real.log a) ^ 2 ≤ 4 * ((b - a) ^ 2 / (a * b)) := by
  rcases le_total a b with h | h
  · exact log_sub_sq_le_aux ha h
  · have := log_sub_sq_le_aux hb h
    rw [mul_comm b a] at this
    have e1 : (Real.log a - Real.log b) ^ 2 = (Real.log b - Real.log a) ^ 2 := by ring
    have e2 : (a - b) ^ 2 = (b - a) ^ 2 := by ring
    rw [e1, e2] at this
    exact this

theorem key_ineq_aux {a b p q : ℝ} (ha : 0 < a) (hab : a ≤ b) (_hp : 0 ≤ p) (hq : 0 ≤ q) :
    (q ^ 2 / b - p ^ 2 / a) * (b - a) ≤
      -(1 / 2) * (min p q) ^ 2 * ((b - a) ^ 2 / (a * b)) + 3 * (q - p) ^ 2 := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  set X := (b - a) ^ 2 / (a * b) with hX
  set s := (b - a) / b with hs
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  have hs0 : 0 ≤ s := by rw [hs]; exact div_nonneg (by linarith) hb.le
  have hs1 : s ≤ 1 := by rw [hs, div_le_one hb]; linarith
  have hsX : s ^ 2 ≤ X := by
    rw [hs, hX, div_pow]
    apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    nlinarith
  have hid : (q ^ 2 / b - p ^ 2 / a) * (b - a) = -p ^ 2 * X + (q ^ 2 - p ^ 2) * s := by
    rw [hX, hs]; field_simp; ring
  rw [hid]
  rcases le_total p q with hpq | hpq
  · rw [min_eq_left hpq]
    have h1 : (q ^ 2 - p ^ 2) * s = (q - p) ^ 2 * s + 2 * p * (q - p) * s := by ring
    have h2 : (q - p) ^ 2 * s ≤ (q - p) ^ 2 := by
      have := sq_nonneg (q - p); nlinarith
    have h3 : 2 * p * (q - p) * s ≤ 2 * (q - p) ^ 2 + (1 / 2) * p ^ 2 * s ^ 2 := by
      nlinarith [sq_nonneg (2 * (q - p) - p * s)]
    have h4 : (1 / 2) * p ^ 2 * s ^ 2 ≤ (1 / 2) * p ^ 2 * X := by
      have := sq_nonneg p; nlinarith
    nlinarith
  · rw [min_eq_right hpq]
    have h1 : (q ^ 2 - p ^ 2) * s ≤ 0 := by
      have : q ^ 2 ≤ p ^ 2 := pow_le_pow_left₀ hq hpq 2
      nlinarith
    have h2 : q ^ 2 * X ≤ p ^ 2 * X := by
      have : q ^ 2 ≤ p ^ 2 := pow_le_pow_left₀ hq hpq 2
      nlinarith
    nlinarith [sq_nonneg (q - p), sq_nonneg q]

/-- The pointwise inequality behind the log-Caccioppoli estimate (Delmotte, Lemme 3.2). -/
theorem key_ineq {a b p q : ℝ} (ha : 0 < a) (hb : 0 < b) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (q ^ 2 / b - p ^ 2 / a) * (b - a) ≤
      -(1 / 8) * (min p q) ^ 2 * (Real.log b - Real.log a) ^ 2 + 3 * (q - p) ^ 2 := by
  have hmain : (q ^ 2 / b - p ^ 2 / a) * (b - a) ≤
      -(1 / 2) * (min p q) ^ 2 * ((b - a) ^ 2 / (a * b)) + 3 * (q - p) ^ 2 := by
    rcases le_total a b with h | h
    · exact key_ineq_aux ha h hp hq
    · have := key_ineq_aux hb h hq hp
      rw [min_comm, mul_comm b a] at this
      have e1 : (p ^ 2 / a - q ^ 2 / b) * (a - b) = (q ^ 2 / b - p ^ 2 / a) * (b - a) := by ring
      have e2 : (a - b) ^ 2 = (b - a) ^ 2 := by ring
      have e3 : (p - q) ^ 2 = (q - p) ^ 2 := by ring
      rw [e1, e2, e3] at this
      exact this
  have hlog := log_sub_sq_le ha hb
  have hm := sq_nonneg (min p q)
  nlinarith

/-! ### Green's identity and the log-Caccioppoli inequality -/

theorem sum_shift {S : Finset (Pt d)} {F : Pt d → ℝ} (e : Pt d) (h1 : ∀ x, F x ≠ 0 → x ∈ S)
    (h2 : ∀ x, F (x + e) ≠ 0 → x ∈ S) : ∑ x ∈ S, F x = ∑ x ∈ S, F (x + e) := by
  rw [← finsum_eq_sum_of_support_subset F (s := S) (fun x hx => h1 x hx),
    ← finsum_eq_sum_of_support_subset (fun x => F (x + e)) (s := S) (fun x hx => h2 x hx)]
  exact (finsum_comp_equiv (Equiv.addRight e)).symm

/-- **Green's identity** (Delmotte, Prop. 3.1): summation by parts for `condLap`. -/
theorem green (S : Finset (Pt d)) (c : Pt d → Fin d → ℝ) (φ g : Pt d → ℝ)
    (hS : ∀ x, φ x ≠ 0 → x ∈ S ∧ ∀ j, x - unitVec j ∈ S) :
    ∑ x ∈ S, φ x * condLap c g x =
      -∑ x ∈ S, ∑ j, c x j * (φ (x + unitVec j) - φ x) * (g (x + unitVec j) - g x) := by
  have hj : ∀ j : Fin d, ∑ x ∈ S, φ x * (c (x - unitVec j) j * (g (x - unitVec j) - g x)) =
      ∑ x ∈ S, φ (x + unitVec j) * (c x j * (g x - g (x + unitVec j))) := by
    intro j
    rw [sum_shift (unitVec j)]
    · apply Finset.sum_congr rfl; intro x _; simp
    · intro x hx
      exact (hS x (left_ne_zero_of_mul hx)).1
    · intro x hx
      have := (hS _ (left_ne_zero_of_mul hx)).2 j
      simpa using this
  unfold condLap
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (s := S), ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp_rw [mul_add, Finset.sum_add_distrib, hj, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro x _
  ring

/-- **The log-Caccioppoli inequality** (Delmotte, Lemme 3.2, in `L²` form): for `u > 0` harmonic
on `z + Q_R` and a cutoff `η ≥ 0` vanishing off `z + Q_R`,
`Σ min(η_x, η_{x+e_j})² (log u(x+e_j) - log u(x))² ≤ 24 Λ² Σ (η(x+e_j) - η(x))²`. -/
theorem log_caccioppoli {Λ : ℝ} (hΛ : 1 ≤ Λ) {c : Pt d → Fin d → ℝ} (hc : CondBounds Λ c)
    (z : Pt d) (R : ℕ) (u : Pt d → ℝ) (hpos : ∀ y ∈ boxAt z (R + 1), 0 < u y)
    (hharm : ∀ x ∈ boxAt z R, condLap c u x = 0) (η : Pt d → ℝ) (hη0 : ∀ x, 0 ≤ η x)
    (hηsupp : ∀ x ∉ boxAt z R, η x = 0) :
    ∑ x ∈ boxAt z (R + 1), ∑ j, (min (η x) (η (x + unitVec j))) ^ 2 *
        (Real.log (u (x + unitVec j)) - Real.log (u x)) ^ 2 ≤
      24 * Λ ^ 2 * ∑ x ∈ boxAt z (R + 1), ∑ j, (η (x + unitVec j) - η x) ^ 2 := by
  have hΛ0 : 0 < Λ := by linarith
  have hc0 := CondBounds.nonneg hΛ hc
  set S := boxAt z (R + 1)
  set φ : Pt d → ℝ := fun x => η x ^ 2 / u x with hφ
  have hφS : ∀ x, φ x ≠ 0 → x ∈ S ∧ ∀ j, x - unitVec j ∈ S := by
    intro x hx
    have hηx : η x ≠ 0 := by
      intro h; apply hx; simp [hφ, h]
    have hxR : x ∈ boxAt z R := by
      by_contra h; exact hηx (hηsupp x h)
    exact ⟨boxAt_mono z (by omega) hxR, fun j => sub_unitVec_mem hxR j⟩
  have hG := green S c φ u hφS
  have hzero : ∑ x ∈ S, φ x * condLap c u x = 0 := by
    apply Finset.sum_eq_zero
    intro x _
    by_cases hx : x ∈ boxAt z R
    · rw [hharm x hx, mul_zero]
    · simp [hφ, hηsupp x hx]
  rw [hzero] at hG
  -- pointwise bound for each edge
  have hpt : ∀ x ∈ S, ∀ j, c x j * (φ (x + unitVec j) - φ x) * (u (x + unitVec j) - u x) ≤
      c x j * (-(1 / 8) * (min (η x) (η (x + unitVec j))) ^ 2 *
        (Real.log (u (x + unitVec j)) - Real.log (u x)) ^ 2 +
          3 * (η (x + unitVec j) - η x) ^ 2) := by
    intro x hxS j
    by_cases h0 : η x = 0 ∧ η (x + unitVec j) = 0
    · simp [hφ, h0.1, h0.2]
    · have hboth : 0 < u x ∧ 0 < u (x + unitVec j) := by
        by_cases hx : x ∈ boxAt z R
        · exact ⟨hpos x (boxAt_mono z (by omega) hx), hpos _ (add_unitVec_mem hx j)⟩
        · have h1 : η x = 0 := hηsupp x hx
          have h2 : η (x + unitVec j) ≠ 0 := fun h => h0 ⟨h1, h⟩
          have hy : x + unitVec j ∈ boxAt z R := by
            by_contra h; exact h2 (hηsupp _ h)
          have := sub_unitVec_mem hy j
          simp only [add_sub_cancel_right] at this
          exact ⟨hpos x this, hpos _ (boxAt_mono z (by omega) hy)⟩
      have := key_ineq hboth.1 hboth.2 (hη0 x) (hη0 (x + unitVec j))
      have e : (φ (x + unitVec j) - φ x) * (u (x + unitVec j) - u x) =
          (η (x + unitVec j) ^ 2 / u (x + unitVec j) - η x ^ 2 / u x) *
            (u (x + unitVec j) - u x) := rfl
      rw [mul_assoc, e]
      exact mul_le_mul_of_nonneg_left this (hc0 x j)
  have hsum := Finset.sum_le_sum fun x hx =>
    Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hpt x hx j
  rw [neg_eq_zero.mp hG.symm] at hsum
  -- rearrange
  set A := ∑ x ∈ S, ∑ j, (min (η x) (η (x + unitVec j))) ^ 2 *
        (Real.log (u (x + unitVec j)) - Real.log (u x)) ^ 2
  set B := ∑ x ∈ S, ∑ j, (η (x + unitVec j) - η x) ^ 2
  have hsplit : ∑ x ∈ S, ∑ j, c x j * (-(1 / 8) * (min (η x) (η (x + unitVec j))) ^ 2 *
        (Real.log (u (x + unitVec j)) - Real.log (u x)) ^ 2 + 3 * (η (x + unitVec j) - η x) ^ 2) =
      -(1 / 8) * ∑ x ∈ S, ∑ j, c x j * ((min (η x) (η (x + unitVec j))) ^ 2 *
        (Real.log (u (x + unitVec j)) - Real.log (u x)) ^ 2) +
      3 * ∑ x ∈ S, ∑ j, c x j * (η (x + unitVec j) - η x) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro x _
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _
    ring
  rw [hsplit] at hsum
  have hA : Λ⁻¹ * A ≤ ∑ x ∈ S, ∑ j, c x j * ((min (η x) (η (x + unitVec j))) ^ 2 *
        (Real.log (u (x + unitVec j)) - Real.log (u x)) ^ 2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro x _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro j _
    exact mul_le_mul_of_nonneg_right (hc x j).1 (by positivity)
  have hB : ∑ x ∈ S, ∑ j, c x j * (η (x + unitVec j) - η x) ^ 2 ≤ Λ * B := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro x _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro j _
    exact mul_le_mul_of_nonneg_right (hc x j).2 (by positivity)
  have h1 : Λ⁻¹ * A ≤ 24 * Λ * B := by linarith
  have h2 : A = Λ * (Λ⁻¹ * A) := by field_simp
  rw [h2]
  calc Λ * (Λ⁻¹ * A) ≤ Λ * (24 * Λ * B) := mul_le_mul_of_nonneg_left h1 hΛ0.le
    _ = 24 * Λ ^ 2 * B := by ring

/-! ### The Poincaré inequality on cubes -/

/-- The energy `Σ_{edges {x, x + e_j} ⊂ B} (f(x + e_j) - f(x))²` of `f` in `B`. -/
def edgeE {d : ℕ} (B : Finset (Pt d)) (f : Pt d → ℝ) : ℝ :=
  ∑ x ∈ B, ∑ j, if x + unitVec j ∈ B then (f (x + unitVec j) - f x) ^ 2 else 0

theorem edgeE_nonneg {d : ℕ} (B : Finset (Pt d)) (f : Pt d → ℝ) : 0 ≤ edgeE B f := by
  unfold edgeE
  apply Finset.sum_nonneg; intro x _
  apply Finset.sum_nonneg; intro j _
  split_ifs <;> positivity

/-- The one-dimensional Poincaré inequality on `{-R, …, R}`. -/
theorem poincare_1d (R : ℕ) (g : ℤ → ℝ) :
    ∑ a ∈ Icc (-(R : ℤ)) R, ∑ b ∈ Icc (-(R : ℤ)) R, (g a - g b) ^ 2 ≤
      (2 * (R : ℝ) + 1) ^ 3 * ∑ t ∈ Icc (-(R : ℤ)) R,
        (if t + 1 ∈ Icc (-(R : ℤ)) R then (g (t + 1) - g t) ^ 2 else 0) := by
  set I := Icc (-(R : ℤ)) R
  set E1 := ∑ t ∈ I, (if t + 1 ∈ I then (g (t + 1) - g t) ^ 2 else 0)
  have hE1 : 0 ≤ E1 := Finset.sum_nonneg fun t _ => by split_ifs <;> positivity
  have hcardI : (I.card : ℝ) = 2 * (R : ℝ) + 1 := by
    simp only [I, Int.card_Icc]
    have : ((R : ℤ) + 1 - -(R : ℤ)).toNat = 2 * R + 1 := by omega
    rw [this]; push_cast; ring
  have hpair : ∀ a ∈ I, ∀ b ∈ I, a ≤ b → (g b - g a) ^ 2 ≤ (2 * (R : ℝ) + 1) * E1 := by
    intro a ha b hb hab
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, b = a + n := ⟨(b - a).toNat, by omega⟩
    have htel : g (a + n) - g a = ∑ k ∈ range n, (g (a + (k + 1 : ℕ)) - g (a + k)) := by
      rw [Finset.sum_range_sub (fun k : ℕ => g (a + k))]; simp
    rw [htel]
    have h1 := sq_sum_le_card_mul_sum_sq (s := range n)
      (f := fun k : ℕ => g (a + (k + 1 : ℕ)) - g (a + k))
    rw [card_range] at h1
    have hmem : ∀ k ∈ range n, a + (k : ℤ) ∈ I ∧ a + (k : ℤ) + 1 ∈ I := by
      intro k hk
      rw [Finset.mem_range] at hk
      simp only [I, Finset.mem_Icc] at ha hb ⊢
      omega
    have h2 : ∑ k ∈ range n, (g (a + (k + 1 : ℕ)) - g (a + k)) ^ 2 ≤ E1 := by
      have : ∑ k ∈ range n, (g (a + (k + 1 : ℕ)) - g (a + k)) ^ 2 =
          ∑ t ∈ (range n).image (fun k : ℕ => a + (k : ℤ)),
            (if t + 1 ∈ I then (g (t + 1) - g t) ^ 2 else 0) := by
        rw [Finset.sum_image (fun k _ l _ h => by simpa using h)]
        apply Finset.sum_congr rfl
        intro k hk
        rw [if_pos (hmem k hk).2]
        push_cast; ring_nf
      rw [this]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro t ht
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ht
        exact (hmem k hk).1
      · intro t _ _; split_ifs <;> positivity
    have hn : (n : ℝ) ≤ 2 * (R : ℝ) + 1 := by
      simp only [I, Finset.mem_Icc] at ha hb
      have : (n : ℤ) ≤ 2 * R + 1 := by omega
      exact_mod_cast this
    calc (∑ k ∈ range n, (g (a + (k + 1 : ℕ)) - g (a + k))) ^ 2
        ≤ (n : ℝ) * ∑ k ∈ range n, (g (a + (k + 1 : ℕ)) - g (a + k)) ^ 2 := by exact_mod_cast h1
      _ ≤ (2 * (R : ℝ) + 1) * E1 := mul_le_mul hn h2 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (by positivity)
  have hall : ∀ a ∈ I, ∀ b ∈ I, (g a - g b) ^ 2 ≤ (2 * (R : ℝ) + 1) * E1 := by
    intro a ha b hb
    rcases le_total a b with h | h
    · rw [show (g a - g b) ^ 2 = (g b - g a) ^ 2 by ring]; exact hpair a ha b hb h
    · exact hpair b hb a ha h
  calc ∑ a ∈ I, ∑ b ∈ I, (g a - g b) ^ 2 ≤ ∑ a ∈ I, ∑ b ∈ I, (2 * (R : ℝ) + 1) * E1 :=
        Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => hall a ha b hb
    _ = (2 * (R : ℝ) + 1) ^ 3 * E1 := by
        simp only [Finset.sum_const, nsmul_eq_mul, hcardI]; ring

theorem cube_succ_sum {d : ℕ} (R : ℕ) (F : Pt (d + 1) → ℝ) :
    ∑ x ∈ cube (d + 1) R, F x = ∑ a ∈ Icc (-(R : ℤ)) R, ∑ x' ∈ cube d R, F (Fin.cons a x') := by
  have h := Finset.filter_piFinset_eq_map_consEquiv (fun _ : Fin (d + 1) => Icc (-(R : ℤ)) R)
    (fun _ => True)
  simp only [Finset.filter_true] at h
  rw [cube, h, Finset.sum_map, Finset.sum_product]
  rfl

theorem cons_mem_cube {d : ℕ} {R : ℕ} {a : ℤ} {x' : Pt d} :
    (Fin.cons a x' : Pt (d + 1)) ∈ cube (d + 1) R ↔ a ∈ Icc (-(R : ℤ)) R ∧ x' ∈ cube d R := by
  simp [cube, Fintype.mem_piFinset, Fin.forall_fin_succ]

theorem unitVec_zero_eq {d : ℕ} : (unitVec 0 : Pt (d + 1)) = Fin.cons 1 0 := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [unitVec]
  · simp [unitVec, Fin.succ_ne_zero]

theorem unitVec_succ_eq {d : ℕ} (j : Fin d) :
    (unitVec j.succ : Pt (d + 1)) = Fin.cons 0 (unitVec j) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [unitVec, (Fin.succ_ne_zero j).symm]
  · simp [unitVec, Pi.single_apply, Fin.succ_inj]

theorem cons_add_cons' {d : ℕ} (a b : ℤ) (x y : Pt d) :
    (Fin.cons a x : Pt (d + 1)) + Fin.cons b y = Fin.cons (a + b) (x + y) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i <;> simp

/-- The edge energy on `Q_R^{d+1}` splits into the energy in direction `e₁` and in the others. -/
theorem edgeE_cube_succ {d : ℕ} (R : ℕ) (f : Pt (d + 1) → ℝ) :
    edgeE (cube (d + 1) R) f =
      ∑ x' ∈ cube d R, ∑ a ∈ Icc (-(R : ℤ)) R,
        (if a + 1 ∈ Icc (-(R : ℤ)) R then
          (f (Fin.cons (a + 1) x') - f (Fin.cons a x')) ^ 2 else 0) +
      ∑ a ∈ Icc (-(R : ℤ)) R, edgeE (cube d R) (fun x' => f (Fin.cons a x')) := by
  unfold edgeE
  rw [cube_succ_sum, Finset.sum_comm (s := cube d R), ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a ha
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x' hx'
  rw [Fin.sum_univ_succ]
  congr 1
  · rw [unitVec_zero_eq, cons_add_cons', add_zero]
    exact if_congr (by rw [cons_mem_cube]; simp only [hx', and_true]) rfl rfl
  · apply Finset.sum_congr rfl
    intro j _
    rw [unitVec_succ_eq, cons_add_cons', add_zero]
    exact if_congr (by rw [cons_mem_cube]; simp only [ha, true_and]) rfl rfl

/-- **The Poincaré inequality on cubes** (two-point form), by induction on the dimension:
`Σ_{x,y ∈ Q_R} (f(x) - f(y))² ≤ 2^d (2R+1)^{d+2} Σ_{edges ⊂ Q_R} |∇f|²`. -/
theorem poincare_cube (R : ℕ) : ∀ (d : ℕ) (f : Pt d → ℝ),
    ∑ x ∈ cube d R, ∑ y ∈ cube d R, (f x - f y) ^ 2 ≤
      2 ^ d * (2 * (R : ℝ) + 1) ^ (d + 2) * edgeE (cube d R) f := by
  intro d
  induction d with
  | zero =>
    intro f
    have h : ∀ x y : Pt 0, (f x - f y) ^ 2 = 0 := fun x y => by rw [Subsingleton.elim x y]; ring
    simp only [h, Finset.sum_const_zero]
    exact mul_nonneg (by positivity) (edgeE_nonneg _ _)
  | succ d ih =>
    intro f
    set I := Icc (-(R : ℤ)) R
    set L := 2 * (R : ℝ) + 1 with hL
    have hL0 : 0 ≤ L := by positivity
    have hcardI : (I.card : ℝ) = L := by
      simp only [I, Int.card_Icc]
      have : ((R : ℤ) + 1 - -(R : ℤ)).toNat = 2 * R + 1 := by omega
      rw [this, hL]; push_cast; ring
    have hcardC : ((cube d R).card : ℝ) = L ^ d := by
      rw [card_cube, hL]; push_cast; ring
    -- the pointwise splitting
    have hsplit : ∀ a b : ℤ, ∀ x' y' : Pt d,
        (f (Fin.cons a x') - f (Fin.cons b y')) ^ 2 ≤
          2 * (f (Fin.cons a x') - f (Fin.cons b x')) ^ 2 +
            2 * (f (Fin.cons b x') - f (Fin.cons b y')) ^ 2 := by
      intro a b x' y'
      nlinarith [sq_nonneg (f (Fin.cons a x') - 2 * f (Fin.cons b x') + f (Fin.cons b y'))]
    set E1 := ∑ x' ∈ cube d R, ∑ a ∈ I,
        (if a + 1 ∈ I then (f (Fin.cons (a + 1) x') - f (Fin.cons a x')) ^ 2 else 0)
    set E2 := ∑ a ∈ I, edgeE (cube d R) (fun x' => f (Fin.cons a x'))
    have hE1 : 0 ≤ E1 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
      split_ifs <;> positivity
    have hE2 : 0 ≤ E2 := Finset.sum_nonneg fun _ _ => edgeE_nonneg _ _
    -- first part: one-dimensional Poincaré on each line
    have hP1 : ∑ a ∈ I, ∑ x' ∈ cube d R, ∑ b ∈ I, ∑ y' ∈ cube d R,
        2 * (f (Fin.cons a x') - f (Fin.cons b x')) ^ 2 ≤ 2 * L ^ (d + 3) * E1 := by
      have : ∑ a ∈ I, ∑ x' ∈ cube d R, ∑ b ∈ I, ∑ y' ∈ cube d R,
          2 * (f (Fin.cons a x') - f (Fin.cons b x')) ^ 2 =
          2 * L ^ d * ∑ x' ∈ cube d R, ∑ a ∈ I, ∑ b ∈ I,
            (f (Fin.cons a x') - f (Fin.cons b x')) ^ 2 := by
        simp only [Finset.sum_const, nsmul_eq_mul, hcardC]
        rw [Finset.sum_comm, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro x' _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro a _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro b _
        ring
      rw [this]
      have h1 : ∑ x' ∈ cube d R, ∑ a ∈ I, ∑ b ∈ I, (f (Fin.cons a x') - f (Fin.cons b x')) ^ 2 ≤
          ∑ x' ∈ cube d R, L ^ 3 * ∑ a ∈ I,
            (if a + 1 ∈ I then (f (Fin.cons (a + 1) x') - f (Fin.cons a x')) ^ 2 else 0) :=
        Finset.sum_le_sum fun x' _ => poincare_1d R (fun a => f (Fin.cons a x'))
      rw [← Finset.mul_sum] at h1
      calc 2 * L ^ d * ∑ x' ∈ cube d R, ∑ a ∈ I, ∑ b ∈ I,
            (f (Fin.cons a x') - f (Fin.cons b x')) ^ 2 ≤ 2 * L ^ d * (L ^ 3 * E1) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 2 * L ^ (d + 3) * E1 := by ring
    -- second part: the induction hypothesis on each slice
    have hP2 : ∑ a ∈ I, ∑ x' ∈ cube d R, ∑ b ∈ I, ∑ y' ∈ cube d R,
        2 * (f (Fin.cons b x') - f (Fin.cons b y')) ^ 2 ≤ 2 ^ (d + 1) * L ^ (d + 3) * E2 := by
      have : ∑ a ∈ I, ∑ x' ∈ cube d R, ∑ b ∈ I, ∑ y' ∈ cube d R,
          2 * (f (Fin.cons b x') - f (Fin.cons b y')) ^ 2 =
          2 * L * ∑ b ∈ I, ∑ x' ∈ cube d R, ∑ y' ∈ cube d R,
            (f (Fin.cons b x') - f (Fin.cons b y')) ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul, hcardI, Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro b _
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro x' _
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro y' _
        ring
      rw [this]
      have h1 : ∑ b ∈ I, ∑ x' ∈ cube d R, ∑ y' ∈ cube d R,
          (f (Fin.cons b x') - f (Fin.cons b y')) ^ 2 ≤
          ∑ b ∈ I, 2 ^ d * L ^ (d + 2) * edgeE (cube d R) (fun x' => f (Fin.cons b x')) :=
        Finset.sum_le_sum fun b _ => ih (fun x' => f (Fin.cons b x'))
      rw [← Finset.mul_sum] at h1
      calc 2 * L * ∑ b ∈ I, ∑ x' ∈ cube d R, ∑ y' ∈ cube d R,
            (f (Fin.cons b x') - f (Fin.cons b y')) ^ 2 ≤ 2 * L * (2 ^ d * L ^ (d + 2) * E2) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 2 ^ (d + 1) * L ^ (d + 3) * E2 := by ring
    rw [edgeE_cube_succ, cube_succ_sum]
    simp_rw [cube_succ_sum]
    calc ∑ a ∈ I, ∑ x' ∈ cube d R, ∑ b ∈ I, ∑ y' ∈ cube d R,
          (f (Fin.cons a x') - f (Fin.cons b y')) ^ 2
        ≤ ∑ a ∈ I, ∑ x' ∈ cube d R, ∑ b ∈ I, ∑ y' ∈ cube d R,
          (2 * (f (Fin.cons a x') - f (Fin.cons b x')) ^ 2 +
            2 * (f (Fin.cons b x') - f (Fin.cons b y')) ^ 2) :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun x' _ => Finset.sum_le_sum fun b _ =>
            Finset.sum_le_sum fun y' _ => hsplit a b x' y'
      _ = ∑ a ∈ I, ∑ x' ∈ cube d R, ∑ b ∈ I, ∑ y' ∈ cube d R,
            2 * (f (Fin.cons a x') - f (Fin.cons b x')) ^ 2 +
          ∑ a ∈ I, ∑ x' ∈ cube d R, ∑ b ∈ I, ∑ y' ∈ cube d R,
            2 * (f (Fin.cons b x') - f (Fin.cons b y')) ^ 2 := by
          simp only [Finset.sum_add_distrib]
      _ ≤ 2 * L ^ (d + 3) * E1 + 2 ^ (d + 1) * L ^ (d + 3) * E2 := add_le_add hP1 hP2
      _ ≤ 2 ^ (d + 1) * L ^ (d + 1 + 2) * (E1 + E2) := by
          have h2 : (2 : ℝ) ≤ 2 ^ (d + 1) := by
            calc (2 : ℝ) = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ (d + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
          have h3 : 0 ≤ L ^ (d + 3) := by positivity
          have : L ^ (d + 1 + 2) = L ^ (d + 3) := by ring_nf
          rw [this]
          nlinarith [mul_nonneg h3 hE1]

/-! ### Poincaré on boxes, the cutoff, and the measure lemma -/

theorem edgeE_boxAt (z : Pt d) (R : ℕ) (f : Pt d → ℝ) :
    edgeE (boxAt z R) f = edgeE (cube d R) (fun x => f (z + x)) := by
  unfold edgeE
  rw [sum_boxAt_eq]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro j _
  have hiff : z + x + unitVec j ∈ boxAt z R ↔ x + unitVec j ∈ cube d R := by
    rw [mem_boxAt_iff_sub]; simp [add_assoc]
  rw [add_assoc]
  exact if_congr (by rw [← add_assoc]; exact hiff) rfl rfl

theorem poincare_box (z : Pt d) (R : ℕ) (f : Pt d → ℝ) :
    ∑ x ∈ boxAt z R, ∑ y ∈ boxAt z R, (f x - f y) ^ 2 ≤
      2 ^ d * (2 * (R : ℝ) + 1) ^ (d + 2) * edgeE (boxAt z R) f := by
  rw [edgeE_boxAt, sum_boxAt_eq]
  simp_rw [sum_boxAt_eq]
  exact poincare_cube R d (fun x => f (z + x))

/-- Poincaré for functions vanishing on `E ⊂ B`:
`|E| Σ_B f² ≤ 2^d (2R+1)^{d+2} Σ_{edges ⊂ B} |∇f|²`. -/
theorem poincare_vanish (z : Pt d) (R : ℕ) (f : Pt d → ℝ) (E : Finset (Pt d))
    (hE : E ⊆ boxAt z R) (hf : ∀ y ∈ E, f y = 0) :
    (E.card : ℝ) * ∑ x ∈ boxAt z R, f x ^ 2 ≤
      2 ^ d * (2 * (R : ℝ) + 1) ^ (d + 2) * edgeE (boxAt z R) f := by
  refine le_trans ?_ (poincare_box z R f)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  have : (E.card : ℝ) * f x ^ 2 = ∑ y ∈ E, (f x - f y) ^ 2 := by
    rw [Finset.sum_congr rfl (fun y hy => by rw [hf y hy, sub_zero]), Finset.sum_const,
      nsmul_eq_mul]
  rw [this]
  exact Finset.sum_le_sum_of_subset_of_nonneg hE (fun _ _ _ => sq_nonneg _)

theorem norm_unitVec_le (j : Fin d) : ‖(unitVec j : Pt d)‖ ≤ 1 := by
  have : unitVec j ∈ boxAt (0 : Pt d) 1 := by
    rw [mem_boxAt]; intro i; simp only [unitVec_apply, Pi.zero_apply, sub_zero]
    split_ifs <;> simp
  simpa using mem_boxAt_iff_norm.mp this

theorem clamp_lip (a b : ℝ) : |min 1 (max 0 a) - min 1 (max 0 b)| ≤ |a - b| := by
  rw [abs_le]
  have h1 := le_abs_self (a - b)
  have h2 := neg_abs_le (a - b)
  constructor
  · rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb <;>
      rcases le_total a 1 with ha' | ha' <;> rcases le_total b 1 with hb' | hb' <;>
      simp only [max_eq_left, max_eq_right, min_eq_left, min_eq_right, ha, hb, ha', hb',
        zero_le_one] <;> linarith
  · rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb <;>
      rcases le_total a 1 with ha' | ha' <;> rcases le_total b 1 with hb' | hb' <;>
      simp only [max_eq_left, max_eq_right, min_eq_left, min_eq_right, ha, hb, ha', hb',
        zero_le_one] <;> linarith

/-- The cutoff: `1` on `z + Q_{2r}`, `0` off `z + Q_{4r}`, with differences at most `1/(2r)`. -/
def cutoff (z : Pt d) (r : ℕ) (x : Pt d) : ℝ :=
  min 1 (max 0 ((4 * (r : ℝ) - ‖x - z‖) / (2 * r)))

theorem cutoff_nonneg (z : Pt d) (r : ℕ) (x : Pt d) : 0 ≤ cutoff z r x :=
  le_min zero_le_one (le_max_left _ _)

theorem cutoff_eq_one {z : Pt d} {r : ℕ} (hr : 1 ≤ r) {x : Pt d} (hx : x ∈ boxAt z (2 * r)) :
    cutoff z r x = 1 := by
  rw [mem_boxAt_iff_norm] at hx
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have : 1 ≤ (4 * (r : ℝ) - ‖x - z‖) / (2 * r) := by
    rw [le_div_iff₀ (by positivity)]; push_cast at hx; linarith
  unfold cutoff
  rw [max_eq_right (by linarith), min_eq_left this]

theorem cutoff_eq_zero {z : Pt d} {r : ℕ} (hr : 1 ≤ r) {x : Pt d} (hx : x ∉ boxAt z (4 * r)) :
    cutoff z r x = 0 := by
  rw [mem_boxAt_iff_norm] at hx
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have : (4 * (r : ℝ) - ‖x - z‖) / (2 * r) ≤ 0 := by
    apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
    push_cast at hx; linarith
  unfold cutoff
  rw [max_eq_left this, min_eq_right zero_le_one]

theorem cutoff_diff {z : Pt d} {r : ℕ} (hr : 1 ≤ r) (x : Pt d) (j : Fin d) :
    (cutoff z r (x + unitVec j) - cutoff z r x) ^ 2 ≤ 1 / (4 * (r : ℝ) ^ 2) := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have h1 := clamp_lip ((4 * (r : ℝ) - ‖x + unitVec j - z‖) / (2 * r))
    ((4 * (r : ℝ) - ‖x - z‖) / (2 * r))
  have h2 : |‖x + unitVec j - z‖ - ‖x - z‖| ≤ 1 := by
    refine le_trans (abs_norm_sub_norm_le _ _) ?_
    have : x + unitVec j - z - (x - z) = unitVec j := by abel
    rw [this]; exact norm_unitVec_le j
  have h3 : |(4 * (r : ℝ) - ‖x + unitVec j - z‖) / (2 * r) - (4 * (r : ℝ) - ‖x - z‖) / (2 * r)| ≤
      1 / (2 * r) := by
    rw [← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * r)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [show 4 * (r : ℝ) - ‖x + unitVec j - z‖ - (4 * r - ‖x - z‖) =
      -(‖x + unitVec j - z‖ - ‖x - z‖) by ring, abs_neg]
    exact h2
  have h4 : |cutoff z r (x + unitVec j) - cutoff z r x| ≤ 1 / (2 * r) := le_trans h1 h3
  have h5 : (cutoff z r (x + unitVec j) - cutoff z r x) ^ 2 ≤ (1 / (2 * (r : ℝ))) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h4 2
  calc _ ≤ (1 / (2 * (r : ℝ))) ^ 2 := h5
    _ = 1 / (4 * (r : ℝ) ^ 2) := by field_simp; ring

theorem sum_cutoff_diff {z : Pt d} {r : ℕ} (hr : 1 ≤ r) :
    ∑ x ∈ boxAt z (4 * r + 1), ∑ j, (cutoff z r (x + unitVec j) - cutoff z r x) ^ 2 ≤
      (8 * (r : ℝ) + 3) ^ d * d / (4 * (r : ℝ) ^ 2) := by
  calc ∑ x ∈ boxAt z (4 * r + 1), ∑ j, (cutoff z r (x + unitVec j) - cutoff z r x) ^ 2
      ≤ ∑ x ∈ boxAt z (4 * r + 1), ∑ _j : Fin d, 1 / (4 * (r : ℝ) ^ 2) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun j _ => cutoff_diff hr x j
    _ = (8 * (r : ℝ) + 3) ^ d * d / (4 * (r : ℝ) ^ 2) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          card_boxAt_real]
        push_cast
        ring

theorem max_sub_log_diff (K p q : ℝ) :
    (max 0 (K - q) - max 0 (K - p)) ^ 2 ≤ (q - p) ^ 2 := by
  have : |max 0 (K - q) - max 0 (K - p)| ≤ |q - p| := by
    rw [abs_le]
    have h1 := le_abs_self (q - p)
    have h2 := neg_abs_le (q - p)
    constructor <;>
    · rcases le_total (K - q) 0 with ha | ha <;> rcases le_total (K - p) 0 with hb | hb <;>
        simp only [max_eq_left, max_eq_right, ha, hb] <;> linarith
  rw [← sq_abs, ← sq_abs (q - p)]
  exact pow_le_pow_left₀ (abs_nonneg _) this 2


/-- **The measure lemma** (in place of Delmotte's Théorème 3.3 and the John–Nirenberg lemma): if
`u > 0` is harmonic on `z + Q_{4r}` and `u ≥ s` on a fraction `δ` of `z + Q_{2r}`, then
`u ≥ γ s` on `z + Q_r`. The function `w = (log s - log u)_+` is a nonnegative subsolution that
vanishes on that fraction; Prop. 5.3 (`delmotte_5_3`), the Poincaré inequality and the
log-Caccioppoli inequality bound it. -/
theorem measure_lemma (hd : 1 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ c : Pt d → Fin d → ℝ, CondBounds Λ c → ∀ (z : Pt d) (r : ℕ), 1 ≤ r →
      ∀ u : Pt d → ℝ, (∀ y ∈ boxAt z (4 * r + 1), 0 < u y) →
      (∀ x ∈ boxAt z (4 * r), condLap c u x = 0) → ∀ s : ℝ, 0 < s →
      δ * ((boxAt z (2 * r)).card : ℝ) ≤
        (((boxAt z (2 * r)).filter (fun y => s ≤ u y)).card : ℝ) →
      ∀ y ∈ boxAt z r, γ * s ≤ u y := by
  obtain ⟨C₅, hC₅, h53⟩ := delmotte_5_3 hd hΛ
  set K : ℝ := 150 * 6 ^ d * Λ ^ 2 * d with hK
  set M := C₅ * Real.sqrt (K / δ) with hM
  refine ⟨Real.exp (-M), Real.exp_pos _, ?_⟩
  intro c hc z r hr u hpos hharm s hs hfrac y hy
  have hc0 := CondBounds.nonneg hΛ hc
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  set B2 := boxAt z (2 * r) with hB2
  set E := B2.filter (fun y => s ≤ u y) with hE
  set w : Pt d → ℝ := fun y => max 0 (Real.log s - Real.log (u y)) with hw
  have hwE : ∀ y ∈ E, w y = 0 := by
    intro y hyE
    rw [hE, Finset.mem_filter] at hyE
    have hy0 : 0 < u y := hpos y (boxAt_mono z (by omega) hyE.1)
    have := Real.log_le_log hs hyE.2
    simp only [hw]
    exact max_eq_left (by linarith)
  have hP := poincare_vanish z (2 * r) w E (Finset.filter_subset _ _) hwE
  have hEw : edgeE B2 w ≤ edgeE B2 (fun y => Real.log (u y)) := by
    unfold edgeE
    apply Finset.sum_le_sum; intro x _
    apply Finset.sum_le_sum; intro j _
    split_ifs
    · exact max_sub_log_diff _ _ _
    · exact le_refl _
  have hEl : edgeE B2 (fun y => Real.log (u y)) ≤
      ∑ x ∈ boxAt z (4 * r + 1), ∑ j, (min (cutoff z r x) (cutoff z r (x + unitVec j))) ^ 2 *
        (Real.log (u (x + unitVec j)) - Real.log (u x)) ^ 2 := by
    unfold edgeE
    calc ∑ x ∈ B2, ∑ j, (if x + unitVec j ∈ B2 then
            (Real.log (u (x + unitVec j)) - Real.log (u x)) ^ 2 else 0)
        ≤ ∑ x ∈ B2, ∑ j, (min (cutoff z r x) (cutoff z r (x + unitVec j))) ^ 2 *
            (Real.log (u (x + unitVec j)) - Real.log (u x)) ^ 2 := by
          apply Finset.sum_le_sum; intro x hx
          apply Finset.sum_le_sum; intro j _
          split_ifs with h
          · rw [cutoff_eq_one hr hx, cutoff_eq_one hr h]; simp
          · positivity
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (boxAt_mono z (by omega))
          (fun _ _ _ => Finset.sum_nonneg fun _ _ => by positivity)
  have hLC := log_caccioppoli hΛ hc z (4 * r) u hpos hharm (cutoff z r) (cutoff_nonneg z r)
    (fun x hx => cutoff_eq_zero hr hx)
  have hη := sum_cutoff_diff (z := z) hr
  -- the numerical bound
  set ρ : ℝ := ((r : ℕ) : ℝ) with hρ
  set A : ℝ := 4 * ρ + 1 with hA
  have hρ0 : 0 < ρ := by linarith
  have hA0 : 0 < A := by linarith
  have hcard2 : (B2.card : ℝ) = A ^ d := by
    rw [hB2, card_boxAt_real]; push_cast; rw [hA]; ring
  have hcard4 : (2 * ((2 * r : ℕ) : ℝ) + 1) = A := by push_cast; rw [hA]; ring
  rw [hcard4] at hP
  set Sw := ∑ x ∈ B2, w x ^ 2 with hSw
  have hSw0 : 0 ≤ Sw := Finset.sum_nonneg fun _ _ => sq_nonneg _
  set P : ℝ := 2 ^ d * A ^ (d + 2) * (24 * Λ ^ 2 * ((8 * ρ + 3) ^ d * d / (4 * ρ ^ 2)))
  have hstep1 : (E.card : ℝ) * Sw ≤ P := by
    refine le_trans hP ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine le_trans hEw (le_trans hEl (le_trans hLC ?_))
    exact mul_le_mul_of_nonneg_left hη (by positivity)
  have hstep2 : P ≤ K * A ^ d * A ^ d := by
    have e1 : P = (6 * 2 ^ d * Λ ^ 2 * d * A ^ d) * (A ^ 2 / ρ ^ 2) * (8 * ρ + 3) ^ d := by
      simp only [P]; field_simp; ring
    have f1 : A ^ 2 / ρ ^ 2 ≤ 25 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have f2 : (8 * ρ + 3) ^ d ≤ 3 ^ d * A ^ d := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) d
    rw [e1]
    calc (6 * 2 ^ d * Λ ^ 2 * d * A ^ d) * (A ^ 2 / ρ ^ 2) * (8 * ρ + 3) ^ d
        ≤ (6 * 2 ^ d * Λ ^ 2 * d * A ^ d) * 25 * (3 ^ d * A ^ d) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left f1 (by positivity)) f2 (by positivity)
            (by positivity)
      _ = K * A ^ d * A ^ d := by
          rw [hK, show (6 : ℝ) ^ d = 2 ^ d * 3 ^ d by rw [← mul_pow]; norm_num]; ring
  have hstep3 : δ * A ^ d * Sw ≤ (E.card : ℝ) * Sw := by
    rw [hcard2] at hfrac
    exact mul_le_mul_of_nonneg_right hfrac hSw0
  have havg : (B2.card : ℝ)⁻¹ * Sw ≤ K / δ := by
    rw [hcard2]
    have hAd : 0 < A ^ d := by positivity
    rw [inv_mul_le_iff₀ hAd, mul_div_assoc', le_div_iff₀ hδ]
    have : δ * A ^ d * Sw ≤ K * A ^ d * A ^ d := le_trans hstep3 (le_trans hstep1 hstep2)
    nlinarith
  -- Prop. 5.3 for the subsolution `w`
  have hsub : ∀ x ∈ boxAt z (2 * r), 0 ≤ condLap c w x := by
    intro x hx
    have hx4 : x ∈ boxAt z (4 * r + 1) := boxAt_mono z (by omega) hx
    have hn : ∀ j, x + unitVec j ∈ boxAt z (4 * r + 1) := fun j =>
      boxAt_mono z (by omega) (add_unitVec_mem hx j)
    have hn' : ∀ j, x - unitVec j ∈ boxAt z (4 * r + 1) := fun j =>
      boxAt_mono z (by omega) (sub_unitVec_mem hx j)
    have h0 : 0 ≤ condLap c (fun _ => (0 : ℝ)) x := by simp [condLap]
    exact condLap_max_nonneg c hc0 (fun _ => 0) (fun y => Real.log s - Real.log (u y)) x h0
      (condLap_neg_log_nonneg c hc0 u x (hpos x hx4) (fun j => hpos _ (hn j))
        (fun j => hpos _ (hn' j)) (hharm x (boxAt_mono z (by omega) hx)) (Real.log s))
  have hwy := h53 c hc z r hr w (fun y _ => le_max_left _ _) hsub y hy
  have hwM : w y ≤ M := by
    refine le_trans hwy ?_
    rw [hM]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt havg) hC₅.le
  have huy : 0 < u y := hpos y (boxAt_mono z (by omega) hy)
  have hlog : Real.log s - M ≤ Real.log (u y) := by
    have : Real.log s - Real.log (u y) ≤ w y := le_max_right _ _
    linarith
  calc Real.exp (-M) * s = Real.exp (Real.log s - M) := by
        rw [Real.exp_sub, Real.exp_log hs, Real.exp_neg]; field_simp
    _ ≤ Real.exp (Real.log (u y)) := Real.exp_le_exp.mpr hlog
    _ = u y := Real.exp_log huy

/-! ### Expansion of positivity, the growth step, and the Harnack inequality with ratio 40 -/

theorem expansion (hd : 1 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 ∧ ∀ c : Pt d → Fin d → ℝ, CondBounds Λ c →
      ∀ (x : Pt d) (ρ : ℕ), 1 ≤ ρ → ∀ u : Pt d → ℝ, ∀ k : ℕ,
      (∀ y ∈ boxAt x (2 ^ (k + 2) * ρ + 1), 0 < u y) →
      (∀ y ∈ boxAt x (2 ^ (k + 2) * ρ), condLap c u y = 0) → ∀ s : ℝ, 0 < s →
      (∀ y ∈ boxAt x ρ, s ≤ u y) → ∀ y ∈ boxAt x (2 ^ k * ρ), γ₀ ^ k * s ≤ u y := by
  have hδ : (0 : ℝ) < (1 / 4) ^ d := by positivity
  obtain ⟨γ, hγ, hML⟩ := measure_lemma hd hΛ hδ
  refine ⟨min γ 1, lt_min hγ one_pos, min_le_right _ _, ?_⟩
  intro c hc x ρ hρ u k
  induction k with
  | zero =>
    intro _ _ s _ hs y hy
    simp only [pow_zero, one_mul] at hy ⊢
    exact hs y hy
  | succ k ih =>
    intro hpos hharm s hs0 hs y hy
    have hmono : 2 ^ (k + 2) * ρ ≤ 2 ^ (k + 1 + 2) * ρ :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hmono2 : 2 ^ k * ρ ≤ 2 * (2 ^ (k + 1) * ρ) := by
      have : 2 ^ k * ρ ≤ 2 ^ (k + 1) * ρ :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
      omega
    have hpos' : ∀ y ∈ boxAt x (2 ^ (k + 2) * ρ + 1), 0 < u y := fun y hy =>
      hpos y (boxAt_mono x (by omega) hy)
    have hharm' : ∀ y ∈ boxAt x (2 ^ (k + 2) * ρ), condLap c u y = 0 := fun y hy =>
      hharm y (boxAt_mono x hmono hy)
    have hIH := ih hpos' hharm' s hs0 hs
    have hr : 1 ≤ 2 ^ (k + 1) * ρ := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hk4 : 4 * (2 ^ (k + 1) * ρ) = 2 ^ (k + 1 + 2) * ρ := by ring
    have hk2 : 2 * (2 ^ (k + 1) * ρ) = 4 * (2 ^ k * ρ) := by ring
    have hmin0 : 0 < min γ 1 := lt_min hγ one_pos
    have hs' : 0 < min γ 1 ^ k * s := by positivity
    have hfrac : (1 / 4 : ℝ) ^ d * ((boxAt x (2 * (2 ^ (k + 1) * ρ))).card : ℝ) ≤
        (((boxAt x (2 * (2 ^ (k + 1) * ρ))).filter (fun y => min γ 1 ^ k * s ≤ u y)).card : ℝ) := by
      have hsub : boxAt x (2 ^ k * ρ) ⊆
          (boxAt x (2 * (2 ^ (k + 1) * ρ))).filter (fun y => min γ 1 ^ k * s ≤ u y) := by
        intro y hy
        rw [Finset.mem_filter]
        exact ⟨boxAt_mono x hmono2 hy, hIH y hy⟩
      have hc := Finset.card_le_card hsub
      have hc' : ((boxAt x (2 ^ k * ρ)).card : ℝ) ≤
          (((boxAt x (2 * (2 ^ (k + 1) * ρ))).filter
            (fun y => min γ 1 ^ k * s ≤ u y)).card : ℝ) := by
        exact_mod_cast hc
      refine le_trans ?_ hc'
      rw [card_boxAt_real, card_boxAt_real, ← mul_pow]
      apply pow_le_pow_left₀ (by positivity)
      rw [hk2]; push_cast; linarith
    have := hML c hc x (2 ^ (k + 1) * ρ) hr u (by rw [hk4]; exact hpos) (by rw [hk4]; exact hharm)
      (min γ 1 ^ k * s) hs' hfrac y hy
    calc min γ 1 ^ (k + 1) * s = min γ 1 * (min γ 1 ^ k * s) := by ring
      _ ≤ γ * (min γ 1 ^ k * s) := mul_le_mul_of_nonneg_right (min_le_left _ _) hs'.le
      _ ≤ u y := this

/-- **The growth step** (the local maximum bound, Delmotte Prop. 5.3, applied to `(u - t/2)_+`):
if `u(x') ≥ t` but `u ≥ t/2` only on a fraction `< δ` of `x' + Q_{2ρ}`, then `u ≥ t/(2C√δ)` at some
point of `x' + Q_{2ρ}`. -/
theorem growth_lemma (hd : 1 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ C₅ : ℝ, 0 < C₅ ∧ ∀ δ : ℝ, 0 < δ → ∀ c : Pt d → Fin d → ℝ, CondBounds Λ c →
      ∀ (x' : Pt d) (ρ : ℕ), 1 ≤ ρ → ∀ u : Pt d → ℝ,
      (∀ y ∈ boxAt x' (2 * ρ), condLap c u y = 0) → ∀ t : ℝ, 0 < t → t ≤ u x' →
      (((boxAt x' (2 * ρ)).filter (fun y => t / 2 ≤ u y)).card : ℝ) <
        δ * ((boxAt x' (2 * ρ)).card : ℝ) →
      ∃ x'' ∈ boxAt x' (2 * ρ), t ≤ 2 * C₅ * Real.sqrt δ * u x'' := by
  obtain ⟨C₅, hC₅, h53⟩ := delmotte_5_3 hd hΛ
  refine ⟨C₅, hC₅, ?_⟩
  intro δ hδ c hc x' ρ hρ u hharm t ht htu hsmall
  have hc0 := CondBounds.nonneg hΛ hc
  set B := boxAt x' (2 * ρ) with hB
  set v : Pt d → ℝ := fun y => max 0 (u y - t / 2) with hv
  have hsub : ∀ y ∈ B, 0 ≤ condLap c v y := by
    intro y hy
    have h0 : 0 ≤ condLap c (fun _ => (0 : ℝ)) y := by simp [condLap]
    have h1 : 0 ≤ condLap c (fun z => u z - t / 2) y := by
      have : (fun z => u z - t / 2) = fun z => 1 * u z + -(t / 2) := by funext z; ring
      rw [this, condLap_affine, hharm y hy, mul_zero]
    exact condLap_max_nonneg c hc0 _ _ y h0 h1
  have hvx := h53 c hc x' ρ hρ v (fun y _ => le_max_left _ _) hsub x' (center_mem_boxAt x' ρ)
  obtain ⟨x'', hx'', hmax⟩ := Finset.exists_max_image B u ⟨x', center_mem_boxAt x' _⟩
  refine ⟨x'', hx'', ?_⟩
  set Mx := u x''
  have hMx : t ≤ Mx := le_trans htu (hmax x' (center_mem_boxAt x' _))
  have hMx0 : 0 ≤ Mx := le_trans ht.le hMx
  have hpt : ∀ y ∈ B, v y ^ 2 ≤ if t / 2 ≤ u y then Mx ^ 2 else 0 := by
    intro y hy
    split_ifs with h
    · apply pow_le_pow_left₀ (le_max_left _ _)
      exact max_le hMx0 (by linarith [hmax y hy])
    · have : v y = 0 := max_eq_left (by linarith)
      rw [this]; norm_num
  have hsum : ∑ y ∈ B, v y ^ 2 ≤ ((B.filter (fun y => t / 2 ≤ u y)).card : ℝ) * Mx ^ 2 := by
    refine le_trans (Finset.sum_le_sum hpt) (le_of_eq ?_)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hBpos : (0 : ℝ) < B.card := card_boxAt_pos x' _
  have havg : (B.card : ℝ)⁻¹ * ∑ y ∈ B, v y ^ 2 ≤ δ * Mx ^ 2 := by
    rw [inv_mul_le_iff₀ hBpos]
    refine le_trans hsum ?_
    have := mul_le_mul_of_nonneg_right hsmall.le (sq_nonneg Mx)
    linarith
  have hsq : Real.sqrt ((B.card : ℝ)⁻¹ * ∑ y ∈ B, v y ^ 2) ≤ Real.sqrt δ * Mx := by
    refine le_trans (Real.sqrt_le_sqrt havg) (le_of_eq ?_)
    rw [Real.sqrt_mul hδ.le, Real.sqrt_sq hMx0]
  have hvx' : t / 2 ≤ v x' := le_trans (by linarith) (le_max_right _ _)
  have := le_trans hvx' (le_trans hvx (mul_le_mul_of_nonneg_left hsq hC₅.le))
  linarith


/-- **The Harnack inequality with ratio 40** (Krylov–Safonov growth argument): if `u > 0` is
harmonic on `x₀ + Q_{40m}`, then `c₁ u(x) ≤ u(y)` for `x, y ∈ x₀ + Q_m`. Starting from `x = x_J`
with `2^J ≤ m < 2^{J+1}`, either `u ≥ u(x_j)/2` on a fraction `δ` of `x_j + Q_{2^{j+1}}` (then the
measure lemma and the expansion of positivity bound `u` below on `x₀ + Q_m`), or the growth step
gives `x_{j-1}` with `u(x_{j-1}) ≥ A u(x_j)`; at `j = 0` the first case always holds. -/
theorem harnack_core (hd : 1 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ c : Pt d → Fin d → ℝ, CondBounds Λ c → ∀ (x₀ : Pt d) (m : ℕ), 1 ≤ m →
      ∀ u : Pt d → ℝ, (∀ y ∈ boxAt x₀ (40 * m + 1), 0 < u y) →
      (∀ y ∈ boxAt x₀ (40 * m), condLap c u y = 0) →
      ∀ xs ∈ boxAt x₀ m, ∀ y ∈ boxAt x₀ m, c₁ * u xs ≤ u y := by
  obtain ⟨γ₀, hγ₀, hγ₀1, hexp⟩ := expansion hd hΛ
  obtain ⟨C₅, hC₅, hgrow⟩ := growth_lemma hd hΛ
  set δ : ℝ := min ((1 / 5 : ℝ) ^ d) (γ₀ ^ 2 / (4 * C₅ ^ 2)) with hδdef
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  obtain ⟨γδ, hγδ, hML⟩ := measure_lemma hd hΛ hδ
  set A : ℝ := 1 / (2 * C₅ * Real.sqrt δ) with hAdef
  have hsqδ : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
  have hA0 : 0 < A := by positivity
  have hAγ : 1 ≤ A * γ₀ := by
    have h1 : Real.sqrt δ ≤ γ₀ / (2 * C₅) := by
      have : δ ≤ (γ₀ / (2 * C₅)) ^ 2 := by
        rw [div_pow]; refine le_trans (min_le_right _ _) (le_of_eq ?_); ring
      calc Real.sqrt δ ≤ Real.sqrt ((γ₀ / (2 * C₅)) ^ 2) := Real.sqrt_le_sqrt this
        _ = γ₀ / (2 * C₅) := Real.sqrt_sq (by positivity)
    rw [hAdef, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have hAgrow : A * (2 * C₅ * Real.sqrt δ) = 1 := by
    rw [hAdef]; field_simp
  refine ⟨γ₀ ^ 3 * γδ / 2, by positivity, ?_⟩
  intro c hc x₀ m hm u hpos hharm xs hxs
  set J := Nat.log 2 m with hJdef
  have hJ1 : 2 ^ J ≤ m := Nat.pow_log_le_self 2 (by omega)
  have hJ2 : m < 2 ^ (J + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
  have hJ2' : m < 2 * 2 ^ J := by rw [pow_succ] at hJ2; omega
  have huxs : 0 < u xs := hpos xs (boxAt_mono x₀ (by omega) hxs)
  -- the region of the centers
  have hcenter : ∀ j ≤ J, ∀ x' ∈ boxAt xs (4 * (2 ^ J - 2 ^ j)), x' ∈ boxAt x₀ (5 * m) := by
    intro j _ x' hx'
    have := Nat.sub_le (2 ^ J) (2 ^ j)
    exact boxAt_mono x₀ (by omega) (mem_boxAt_trans hxs hx')
  -- case (a): a fraction `δ` of the box has `u ≥ t / 2`
  have hcaseA : ∀ j ≤ J, ∀ x' ∈ boxAt xs (4 * (2 ^ J - 2 ^ j)), A ^ (J - j) * u xs ≤ u x' →
      δ * ((boxAt x' (2 * 2 ^ j)).card : ℝ) ≤
        (((boxAt x' (2 * 2 ^ j)).filter (fun y => A ^ (J - j) * u xs / 2 ≤ u y)).card : ℝ) →
      ∀ y ∈ boxAt x₀ m, γ₀ ^ 3 * γδ / 2 * u xs ≤ u y := by
    intro j hj x' hx' _ hfrac y hy
    have hx'0 := hcenter j hj x' hx'
    have h2j : 2 ^ j ≤ 2 ^ J := Nat.pow_le_pow_right (by norm_num) hj
    have h1j : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    set t := A ^ (J - j) * u xs with ht
    have ht0 : 0 < t := by positivity
    have hML' := hML c hc x' (2 ^ j) h1j u
      (fun y hy => hpos y (boxAt_subset hx'0 (by omega) hy))
      (fun y hy => hharm y (boxAt_subset hx'0 (by omega) hy)) (t / 2) (by positivity) hfrac
    have hk : 2 ^ (J - j + 3 + 2) * 2 ^ j = 32 * 2 ^ J := by
      rw [← pow_add, show J - j + 3 + 2 + j = J + 5 by omega, pow_add]; ring
    have hk' : 2 ^ (J - j + 3) * 2 ^ j = 8 * 2 ^ J := by
      rw [← pow_add, show J - j + 3 + j = J + 3 by omega, pow_add]; ring
    have hE := hexp c hc x' (2 ^ j) h1j u (J - j + 3)
      (by rw [hk]; exact fun y hy => hpos y (boxAt_subset hx'0 (by omega) hy))
      (by rw [hk]; exact fun y hy => hharm y (boxAt_subset hx'0 (by omega) hy))
      (γδ * (t / 2)) (by positivity) hML' y
      (by
        rw [hk']
        have hx'p : x' ∈ boxAt x₀ (m + 4 * (2 ^ J - 2 ^ j)) := mem_boxAt_trans hxs hx'
        have hy' := mem_boxAt_trans (mem_boxAt_comm.mp hx'p) hy
        have := Nat.sub_le (2 ^ J) (2 ^ j)
        exact boxAt_mono x' (by omega) hy')
    refine le_trans ?_ hE
    have hpow : 1 ≤ (A * γ₀) ^ (J - j) := one_le_pow₀ hAγ
    have e : γ₀ ^ (J - j + 3) * (γδ * (t / 2)) =
        γ₀ ^ 3 * γδ / 2 * u xs * (A * γ₀) ^ (J - j) := by
      rw [ht, mul_pow, pow_add]; ring
    rw [e]
    have : 0 ≤ γ₀ ^ 3 * γδ / 2 * u xs := by positivity
    nlinarith
  -- the induction on the level `j`, from `j = 0` up to `J`
  have hP : ∀ j, j ≤ J → ∀ x' ∈ boxAt xs (4 * (2 ^ J - 2 ^ j)), A ^ (J - j) * u xs ≤ u x' →
      ∀ y ∈ boxAt x₀ m, γ₀ ^ 3 * γδ / 2 * u xs ≤ u y := by
    intro j
    induction j with
    | zero =>
      intro hj x' hx' hux'
      by_cases hfr : δ * ((boxAt x' (2 * 2 ^ 0)).card : ℝ) ≤
          (((boxAt x' (2 * 2 ^ 0)).filter (fun y => A ^ (J - 0) * u xs / 2 ≤ u y)).card : ℝ)
      · exact hcaseA 0 hj x' hx' hux' hfr
      · exfalso
        apply hfr
        have h1 : (1 : ℝ) ≤
            (((boxAt x' (2 * 2 ^ 0)).filter (fun y => A ^ (J - 0) * u xs / 2 ≤ u y)).card : ℝ) := by
          have hmem : x' ∈ (boxAt x' (2 * 2 ^ 0)).filter
              (fun y => A ^ (J - 0) * u xs / 2 ≤ u y) := by
            rw [Finset.mem_filter]
            refine ⟨center_mem_boxAt _ _, ?_⟩
            have : 0 < A ^ (J - 0) * u xs := by positivity
            linarith
          have : 1 ≤ ((boxAt x' (2 * 2 ^ 0)).filter
              (fun y => A ^ (J - 0) * u xs / 2 ≤ u y)).card := Finset.card_pos.mpr ⟨x', hmem⟩
          exact_mod_cast this
        refine le_trans ?_ h1
        rw [card_boxAt_real]
        calc δ * (2 * ((2 * 2 ^ 0 : ℕ) : ℝ) + 1) ^ d = δ * 5 ^ d := by norm_num
          _ ≤ (1 / 5) ^ d * 5 ^ d :=
              mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
          _ = 1 := by rw [← mul_pow]; norm_num
    | succ j ih =>
      intro hj x' hx' hux'
      by_cases hfr : δ * ((boxAt x' (2 * 2 ^ (j + 1))).card : ℝ) ≤
          (((boxAt x' (2 * 2 ^ (j + 1))).filter
            (fun y => A ^ (J - (j + 1)) * u xs / 2 ≤ u y)).card : ℝ)
      · exact hcaseA (j + 1) hj x' hx' hux' hfr
      · have hx'0 := hcenter (j + 1) hj x' hx'
        have h2j : 2 ^ (j + 1) ≤ 2 ^ J := Nat.pow_le_pow_right (by norm_num) hj
        have h2j' : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
        obtain ⟨x'', hx'', hgx⟩ := hgrow δ hδ c hc x' (2 ^ (j + 1)) Nat.one_le_two_pow u
          (fun y hy => hharm y (boxAt_subset hx'0 (by omega) hy)) (A ^ (J - (j + 1)) * u xs)
          (by positivity) hux' (lt_of_not_ge hfr)
        apply ih (by omega) x''
        · have := mem_boxAt_trans hx' hx''
          exact boxAt_mono xs (by omega) this
        · have e : A ^ (J - j) = A * A ^ (J - (j + 1)) := by
            rw [← pow_succ']; congr 1; omega
          rw [e]
          calc A * A ^ (J - (j + 1)) * u xs = A * (A ^ (J - (j + 1)) * u xs) := by ring
            _ ≤ A * (2 * C₅ * Real.sqrt δ * u x'') := mul_le_mul_of_nonneg_left hgx hA0.le
            _ = (A * (2 * C₅ * Real.sqrt δ)) * u x'' := by ring
            _ = u x'' := by rw [hAgrow, one_mul]
  intro y hy
  exact hP J le_rfl xs (center_mem_boxAt xs _) (by simp) y hy

/-! ### Harnack chains -/

theorem mem_boxAt_zero {x y : Pt d} : y ∈ boxAt x 0 ↔ y = x := by
  constructor
  · intro h
    rw [mem_boxAt] at h
    funext i
    have := h i
    simp only [Nat.cast_zero, abs_nonpos_iff, sub_eq_zero] at this
    exact this
  · rintro rfl; exact center_mem_boxAt _ _

/-- **Harnack chains** (Delmotte, end of §1), with steps in boxes `z + Q_m`. -/
theorem clamp_chain (x₀ : Pt d) (n m : ℕ) (u : Pt d → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hstep : ∀ z ∈ boxAt x₀ n, ∀ w ∈ boxAt x₀ n, w ∈ boxAt z m → u z ≤ C * u w) :
    ∀ k : ℕ, ∀ x ∈ boxAt x₀ n, ∀ y ∈ boxAt x₀ n, y ∈ boxAt x (k * m) → u x ≤ C ^ k * u y := by
  intro k
  induction k with
  | zero =>
    intro x _ y _ hy
    rw [zero_mul, mem_boxAt_zero] at hy
    rw [hy]; simp
  | succ k ih =>
    intro x hx y hy hxy
    set z : Pt d := fun i => x i + max (-(m : ℤ)) (min (m : ℤ) (y i - x i)) with hz
    have hzx : z ∈ boxAt x m := by
      rw [mem_boxAt]; intro i
      simp only [hz, add_sub_cancel_left, abs_le]
      constructor
      · exact le_max_left _ _
      · exact max_le (by omega) (min_le_left _ _)
    have hz0 : z ∈ boxAt x₀ n := by
      rw [mem_boxAt] at hx hy ⊢; intro i
      have h1 := hx i; have h2 := hy i
      simp only [hz]
      rw [abs_le] at h1 h2 ⊢
      rcases le_total (m : ℤ) (y i - x i) with h | h
      · rw [min_eq_left h, max_eq_right (by omega)]; constructor <;> omega
      · rw [min_eq_right h]
        rcases le_total (-(m : ℤ)) (y i - x i) with h' | h'
        · rw [max_eq_right h']; constructor <;> omega
        · rw [max_eq_left h']; constructor <;> omega
    have hyz : y ∈ boxAt z (k * m) := by
      rw [mem_boxAt] at hxy ⊢; intro i
      have h1 := hxy i
      simp only [hz]
      push_cast at h1 ⊢
      rw [abs_le] at h1 ⊢
      rcases le_total (m : ℤ) (y i - x i) with h | h
      · rw [min_eq_left h, max_eq_right (by omega)]; constructor <;> nlinarith
      · rw [min_eq_right h]
        rcases le_total (-(m : ℤ)) (y i - x i) with h' | h'
        · rw [max_eq_right h']; constructor <;> nlinarith
        · rw [max_eq_left h']; constructor <;> nlinarith
    have h1 := hstep x hx z hz0 hzx
    have h2 := ih z hz0 y hy hyz
    calc u x ≤ C * u z := h1
      _ ≤ C * (C ^ k * u y) := mul_le_mul_of_nonneg_left h2 hC
      _ = C ^ (k + 1) * u y := by ring

/-- Harnack chains along nearest-neighbour paths, for small boxes. -/
theorem l1_chain (x₀ : Pt d) (n : ℕ) (u : Pt d → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hp : ∀ z ∈ boxAt x₀ n, ∀ j, z + unitVec j ∈ boxAt x₀ n → u z ≤ C * u (z + unitVec j))
    (hm : ∀ z ∈ boxAt x₀ n, ∀ j, z - unitVec j ∈ boxAt x₀ n → u z ≤ C * u (z - unitVec j)) :
    ∀ D : ℕ, ∀ x ∈ boxAt x₀ n, ∀ y ∈ boxAt x₀ n, ∑ i, (x i - y i).natAbs = D →
      u x ≤ C ^ D * u y := by
  intro D
  induction D with
  | zero =>
    intro x _ y _ hD
    have : x = y := by
      funext i
      have := (Finset.sum_eq_zero_iff.mp hD) i (Finset.mem_univ _)
      omega
    rw [this]; simp
  | succ D ih =>
    intro x hx y hy hD
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra h
      push Not at h
      have : ∑ i, (x i - y i).natAbs = 0 := Finset.sum_eq_zero fun i _ => by rw [h i]; simp
      omega
    have key : ∀ x' : Pt d, x' ∈ boxAt x₀ n → (∀ j, j ≠ i → x' j = x j) →
        (x' i - y i).natAbs + 1 = (x i - y i).natAbs → u x ≤ C * u x' →
        u x ≤ C ^ (D + 1) * u y := by
      intro x' hx' hj hi' hux
      have hsum : ∑ j, (x' j - y j).natAbs + 1 = ∑ j, (x j - y j).natAbs := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        rw [Finset.sum_congr rfl (fun j hj' => by rw [hj j (Finset.ne_of_mem_erase hj')])]
        omega
      have := ih x' hx' y hy (by omega)
      calc u x ≤ C * u x' := hux
        _ ≤ C * (C ^ D * u y) := mul_le_mul_of_nonneg_left this hC
        _ = C ^ (D + 1) * u y := by ring
    rw [mem_boxAt] at hx hy
    have hxi := hx i; have hyi := hy i
    rw [abs_le] at hxi hyi
    rcases lt_or_gt_of_ne hi with h | h
    · have hmem : x + unitVec i ∈ boxAt x₀ n := by
        rw [mem_boxAt]; intro j
        simp only [Pi.add_apply, unitVec_apply]
        have := hx j
        rw [abs_le] at this ⊢
        split_ifs with hj
        · subst hj; constructor <;> omega
        · constructor <;> omega
      refine key _ hmem (fun j hj => by simp [unitVec_apply, hj]) ?_
        (hp x (by rw [mem_boxAt]; exact hx) i hmem)
      have e : (x + unitVec i) i = x i + 1 := by simp [unitVec_apply]
      rw [e]; omega
    · have hmem : x - unitVec i ∈ boxAt x₀ n := by
        rw [mem_boxAt]; intro j
        simp only [Pi.sub_apply, unitVec_apply]
        have := hx j
        rw [abs_le] at this ⊢
        split_ifs with hj
        · subst hj; constructor <;> omega
        · constructor <;> omega
      refine key _ hmem (fun j hj => by simp [unitVec_apply, hj]) ?_
        (hm x (by rw [mem_boxAt]; exact hx) i hmem)
      have e : (x - unitVec i) i = x i - 1 := by simp [unitVec_apply]
      rw [e]; omega

end HarnackAux

open HarnackAux

/-- **Delmotte, Théorème 5.4** (with Théorème 3.3, the elliptic Harnack inequality of his
Théorème 1), for conductances in `[Λ⁻¹, Λ]`: a positive `c`-harmonic function on `x₀ + Q_{4n}`
satisfies `max_{x₀+Q_n} u ≤ C min_{x₀+Q_n} u` (positivity is assumed on `x₀ + Q_{4n+1}`, the
box and its neighbours). -/
theorem delmotte_harnack (hd : 1 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c : Pt d → Fin d → ℝ), CondBounds Λ c → ∀ (x₀ : Pt d) (n : ℕ), 1 ≤ n →
      ∀ u : Pt d → ℝ, (∀ y ∈ boxAt x₀ (4 * n + 1), 0 < u y) →
      (∀ x ∈ boxAt x₀ (4 * n), condLap c u x = 0) →
      ∀ x ∈ boxAt x₀ n, ∀ y ∈ boxAt x₀ n, u x ≤ C * u y := by
  obtain ⟨c₁, hc₁, hcore⟩ := harnack_core hd hΛ
  set C₁ : ℝ := 2 * d * Λ ^ 2 with hC₁
  have hC₁1 : 1 ≤ C₁ := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have : 1 ≤ Λ ^ 2 := one_le_pow₀ hΛ
    rw [hC₁]; nlinarith
  set C' : ℝ := max 1 (1 / c₁) with hC'
  have hC'1 : 1 ≤ C' := le_max_left _ _
  refine ⟨max (C₁ ^ (80 * d)) (C' ^ 40), lt_of_lt_of_le (by positivity) (le_max_left _ _), ?_⟩
  intro c hc x₀ n hn u hpos hharm x hx y hy
  have hc0 := CondBounds.nonneg hΛ hc
  have huy : 0 < u y := hpos y (boxAt_mono x₀ (by omega) hy)
  by_cases hn40 : n < 40
  · -- small boxes: nearest-neighbour chains and the local Harnack inequality
    have hstep_p : ∀ z ∈ boxAt x₀ n, ∀ j, z + unitVec j ∈ boxAt x₀ n →
        u z ≤ C₁ * u (z + unitVec j) := by
      intro z _ j hz'
      have hz'4 : z + unitVec j ∈ boxAt x₀ (4 * n) := boxAt_mono x₀ (by omega) hz'
      have h := (local_harnack hΛ hc u (z + unitVec j)
        (fun i => (hpos _ (boxAt_mono x₀ (by omega) (add_unitVec_mem hz'4 i))).le)
        (fun i => (hpos _ (boxAt_mono x₀ (by omega) (sub_unitVec_mem hz'4 i))).le)
        (hharm _ hz'4) j).2
      simpa using h
    have hstep_m : ∀ z ∈ boxAt x₀ n, ∀ j, z - unitVec j ∈ boxAt x₀ n →
        u z ≤ C₁ * u (z - unitVec j) := by
      intro z _ j hz'
      have hz'4 : z - unitVec j ∈ boxAt x₀ (4 * n) := boxAt_mono x₀ (by omega) hz'
      have h := (local_harnack hΛ hc u (z - unitVec j)
        (fun i => (hpos _ (boxAt_mono x₀ (by omega) (add_unitVec_mem hz'4 i))).le)
        (fun i => (hpos _ (boxAt_mono x₀ (by omega) (sub_unitVec_mem hz'4 i))).le)
        (hharm _ hz'4) j).1
      simpa using h
    have hchain := l1_chain x₀ n u C₁ (by linarith) hstep_p hstep_m _ x hx y hy rfl
    have hD : ∑ i, (x i - y i).natAbs ≤ 80 * d := by
      have : ∀ i, (x i - y i).natAbs ≤ 80 := by
        intro i
        rw [mem_boxAt] at hx hy
        have h1 := hx i; have h2 := hy i
        rw [abs_le] at h1 h2
        omega
      calc ∑ i, (x i - y i).natAbs ≤ ∑ _i : Fin d, 80 := Finset.sum_le_sum fun i _ => this i
        _ = 80 * d := by simp [mul_comm]
    calc u x ≤ C₁ ^ (∑ i, (x i - y i).natAbs) * u y := hchain
      _ ≤ C₁ ^ (80 * d) * u y :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC₁1 hD) huy.le
      _ ≤ max (C₁ ^ (80 * d)) (C' ^ 40) * u y :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) huy.le
  · -- large boxes: the Harnack inequality with ratio 40 along chains of boxes `z + Q_m`
    push Not at hn40
    set m := 3 * n / 40 with hm
    have hm1 : 1 ≤ m := by omega
    have hm40 : 40 * m ≤ 3 * n := by omega
    have hstep : ∀ z ∈ boxAt x₀ n, ∀ w ∈ boxAt x₀ n, w ∈ boxAt z m → u z ≤ C' * u w := by
      intro z hz w _ hw
      have h := hcore c hc z m hm1 u
        (fun y hy => hpos y (boxAt_subset hz (by omega) hy))
        (fun y hy => hharm y (boxAt_subset hz (by omega) hy))
        z (center_mem_boxAt z m) w hw
      have huw : 0 < u w := hpos w (boxAt_subset hz (by omega) hw)
      have h' : u z ≤ 1 / c₁ * u w := by
        rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hc₁]; linarith
      exact le_trans h' (mul_le_mul_of_nonneg_right (le_max_right _ _) huw.le)
    have hxy : y ∈ boxAt x (40 * m) := by
      have := mem_boxAt_trans (mem_boxAt_comm.mp hx) hy
      exact boxAt_mono x (by omega) this
    have := clamp_chain x₀ n m u C' (by linarith) hstep 40 x hx y hy hxy
    calc u x ≤ C' ^ 40 * u y := this
      _ ≤ max (C₁ ^ (80 * d)) (C' ^ 40) * u y :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) huy.le

namespace HarnackAux

/-! ### Oscillation decay (Delmotte, proof of Prop. 6.2) -/

theorem abs_le_linfNorm {Q : Finset (Pt d)} (f : Pt d → ℝ) {a : Pt d} (ha : a ∈ Q) :
    |f a| ≤ linfNorm Q f := by
  unfold linfNorm
  have : ‖f a‖₊ ≤ Q.sup fun x => ‖f x‖₊ := Finset.le_sup (f := fun x => ‖f x‖₊) ha
  have h2 : ((‖f a‖₊ : NNReal) : ℝ) ≤ ((Q.sup fun x => ‖f x‖₊ : NNReal) : ℝ) := by
    exact_mod_cast this
  simpa using h2

theorem linfNorm_nonneg (Q : Finset (Pt d)) (f : Pt d → ℝ) : 0 ≤ linfNorm Q f := by
  unfold linfNorm; exact NNReal.coe_nonneg _

/-- **Oscillation decay** (Delmotte, proof of Prop. 6.2): the Harnack inequality applied to
`M - u + ε` and `u - m + ε`, `M` and `m` the maximum and minimum of `u` on `x + Q_{4ρ+1}`, gives
`osc_{x+Q_ρ} u ≤ θ osc_{x+Q_{5ρ}} u` with `θ = (C - 1)/(C + 1)`. -/
theorem osc_step (hd : 1 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∀ c : Pt d → Fin d → ℝ, CondBounds Λ c → ∀ (x : Pt d) (ρ : ℕ),
      1 ≤ ρ → ∀ u : Pt d → ℝ, (∀ y ∈ boxAt x (4 * ρ), condLap c u y = 0) → ∀ D : ℝ,
      (∀ a ∈ boxAt x (5 * ρ), ∀ b ∈ boxAt x (5 * ρ), u a - u b ≤ D) →
      ∀ a ∈ boxAt x ρ, ∀ b ∈ boxAt x ρ, u a - u b ≤ θ * D := by
  obtain ⟨C₀, hC₀, hH⟩ := delmotte_harnack hd hΛ
  set CH := max C₀ 2 with hCH
  have hCH2 : 2 ≤ CH := le_max_right _ _
  have hCHC : C₀ ≤ CH := le_max_left _ _
  refine ⟨(CH - 1) / (CH + 1), div_pos (by linarith) (by linarith),
    (div_lt_one (by linarith)).mpr (by linarith), ?_⟩
  intro c hc x ρ hρ u hharm D hD a ha b hb
  set B := boxAt x (4 * ρ + 1) with hB
  obtain ⟨aM, haM, hM⟩ := Finset.exists_max_image B u ⟨x, center_mem_boxAt x _⟩
  obtain ⟨am, ham, hm⟩ := Finset.exists_min_image B u ⟨x, center_mem_boxAt x _⟩
  have hB5 : B ⊆ boxAt x (5 * ρ) := boxAt_mono x (by omega)
  have hMm : u aM - u am ≤ D := hD aM (hB5 haM) am (hB5 ham)
  have haB : a ∈ B := boxAt_mono x (by omega) ha
  have hbB : b ∈ B := boxAt_mono x (by omega) hb
  have key : ∀ ε : ℝ, 0 < ε →
      (CH + 1) * (u a - u b) ≤ (CH - 1) * (u aM - u am) + 2 * (CH - 1) * ε := by
    intro ε hε
    have h1 := hH c hc x ρ hρ (fun y => -1 * u y + (u aM + ε))
      (fun y hy => by have := hM y hy; linarith)
      (fun y hy => by rw [condLap_affine, hharm y hy, mul_zero]) b hb a ha
    have h2 := hH c hc x ρ hρ (fun y => 1 * u y + (-(u am) + ε))
      (fun y hy => by have := hm y hy; linarith)
      (fun y hy => by rw [condLap_affine, hharm y hy, mul_zero]) a ha b hb
    have hp1 : 0 < -1 * u a + (u aM + ε) := by have := hM a haB; linarith
    have hp2 : 0 < 1 * u b + (-(u am) + ε) := by have := hm b hbB; linarith
    have h1' := le_trans h1 (mul_le_mul_of_nonneg_right hCHC hp1.le)
    have h2' := le_trans h2 (mul_le_mul_of_nonneg_right hCHC hp2.le)
    nlinarith
  have hfin : (CH + 1) * (u a - u b) ≤ (CH - 1) * (u aM - u am) := by
    apply le_of_forall_pos_le_add
    intro ε hε
    have hCH1 : 0 < CH - 1 := by linarith
    have := key (ε / (2 * (CH - 1))) (by positivity)
    have e : 2 * (CH - 1) * (ε / (2 * (CH - 1))) = ε := by
      field_simp
    linarith
  have hθ0 : 0 ≤ (CH - 1) / (CH + 1) := div_nonneg (by linarith) (by linarith)
  calc u a - u b ≤ (CH - 1) / (CH + 1) * (u aM - u am) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]; linarith
    _ ≤ (CH - 1) / (CH + 1) * D := mul_le_mul_of_nonneg_left hMm hθ0

/-- Iterating the oscillation decay: `osc_{x+Q_{⌊n/5^k⌋}} u ≤ θ^k · 2 max_{x₀+Q_{2n}} |u|`. -/
theorem osc_iter {Λ : ℝ} {θ : ℝ} (hθ0 : 0 < θ)
    (hosc : ∀ c : Pt d → Fin d → ℝ, CondBounds Λ c → ∀ (x : Pt d) (ρ : ℕ),
      1 ≤ ρ → ∀ u : Pt d → ℝ, (∀ y ∈ boxAt x (4 * ρ), condLap c u y = 0) → ∀ D : ℝ,
      (∀ a ∈ boxAt x (5 * ρ), ∀ b ∈ boxAt x (5 * ρ), u a - u b ≤ D) →
      ∀ a ∈ boxAt x ρ, ∀ b ∈ boxAt x ρ, u a - u b ≤ θ * D)
    (c : Pt d → Fin d → ℝ) (hc : CondBounds Λ c) (x₀ : Pt d) (n : ℕ) (u : Pt d → ℝ)
    (hharm : ∀ x ∈ boxAt x₀ (2 * n), condLap c u x = 0) (x : Pt d) (hx : x ∈ boxAt x₀ n) :
    ∀ k : ℕ, ∀ a ∈ boxAt x (n / 5 ^ k), ∀ b ∈ boxAt x (n / 5 ^ k),
      u a - u b ≤ θ ^ k * (2 * linfNorm (boxAt x₀ (2 * n)) u) := by
  have hL0 := linfNorm_nonneg (boxAt x₀ (2 * n)) u
  have hsub : boxAt x n ⊆ boxAt x₀ (2 * n) := boxAt_subset hx (by omega)
  intro k
  induction k with
  | zero =>
    intro a ha b hb
    simp only [pow_zero, Nat.div_one, one_mul] at ha hb ⊢
    have h1 := abs_le_linfNorm u (hsub ha)
    have h2 := abs_le_linfNorm u (hsub hb)
    rw [abs_le] at h1 h2
    linarith
  | succ k ih =>
    intro a ha b hb
    set N := n / 5 ^ k with hN
    have hρ : n / 5 ^ (k + 1) = N / 5 := by rw [hN, Nat.div_div_eq_div_mul, pow_succ]
    rw [hρ] at ha hb
    have hNn : N ≤ n := Nat.div_le_self _ _
    by_cases h0 : N / 5 = 0
    · rw [h0, mem_boxAt_zero] at ha hb
      rw [ha, hb, sub_self]
      positivity
    · have h1 : 1 ≤ N / 5 := Nat.pos_of_ne_zero h0
      have := hosc c hc x (N / 5) h1 u
        (fun y hy => hharm y (hsub (boxAt_mono x (by omega) hy)))
        (θ ^ k * (2 * linfNorm (boxAt x₀ (2 * n)) u))
        (fun a ha b hb => ih a (boxAt_mono x (by omega) ha) b (boxAt_mono x (by omega) hb))
        a ha b hb
      calc u a - u b ≤ θ * (θ ^ k * (2 * linfNorm (boxAt x₀ (2 * n)) u)) := this
        _ = θ ^ (k + 1) * (2 * linfNorm (boxAt x₀ (2 * n)) u) := by ring

end HarnackAux

/-- **Delmotte, Proposition 6.2** (Hölder continuity), for conductances in `[Λ⁻¹, Λ]`: there is
`α > 0` such that if `u` is `c`-harmonic on `B₀ = x₀ + Q_{2n}` and `x, y ∈ x₀ + Q_n`, then
`|u(y) - u(x)| ≤ C (‖x - y‖/n)^α max_{B₀} |u|`. -/
theorem delmotte_6_2 (hd : 1 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ α : ℝ, 0 < α ∧ ∃ C : ℝ, 0 < C ∧ ∀ (c : Pt d → Fin d → ℝ), CondBounds Λ c →
      ∀ (x₀ : Pt d) (n : ℕ), 1 ≤ n → ∀ u : Pt d → ℝ, (∀ x ∈ boxAt x₀ (2 * n), condLap c u x = 0) →
      ∀ x ∈ boxAt x₀ n, ∀ y ∈ boxAt x₀ n,
        |u y - u x| ≤ C * (‖x - y‖ / (n : ℝ)) ^ α * linfNorm (boxAt x₀ (2 * n)) u := by
  obtain ⟨θ, hθ0, hθ1, hosc⟩ := osc_step hd hΛ
  set α := Real.logb 5 θ⁻¹ with hα
  have hα0 : 0 < α := Real.logb_pos (by norm_num) ((one_lt_inv₀ hθ0).mpr hθ1)
  have h5α : (5 : ℝ) ^ (-α) = θ := by
    rw [Real.rpow_neg (by norm_num), hα, Real.rpow_logb (by norm_num) (by norm_num)
      (inv_pos.mpr hθ0), inv_inv]
  have h5α1 : (1 : ℝ) ≤ 5 ^ α := Real.one_le_rpow (by norm_num) hα0.le
  refine ⟨α, hα0, 2 * 5 ^ α, by positivity, ?_⟩
  intro c hc x₀ n hn u hharm x hx y hy
  set L := linfNorm (boxAt x₀ (2 * n)) u with hL
  have hL0 : 0 ≤ L := linfNorm_nonneg _ _
  have hiter := osc_iter hθ0 hosc c hc x₀ n u hharm x hx
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set D := Finset.univ.sup (fun i => (x i - y i).natAbs) with hDdef
  have hDcoord : ∀ i, |y i - x i| ≤ (D : ℤ) := by
    intro i
    have : (x i - y i).natAbs ≤ D :=
      Finset.le_sup (f := fun i => (x i - y i).natAbs) (Finset.mem_univ i)
    rw [abs_sub_comm, Int.abs_eq_natAbs]; exact_mod_cast this
  have hDnorm : (D : ℝ) ≤ ‖x - y‖ := by
    have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup _ hne (fun i => (x i - y i).natAbs)
    rw [← hDdef] at hi
    rw [hi]
    have := norm_le_pi_norm (x - y) i
    rw [Pi.sub_apply, Int.norm_eq_abs] at this
    have e : (((x i - y i).natAbs : ℕ) : ℝ) = ((|x i - y i| : ℤ) : ℝ) := by
      rw [Int.cast_abs, Nat.cast_natAbs, Int.cast_abs]
    rw [e]; push_cast at this ⊢; exact this
  have hbound : |u y - u x| ≤ 2 * L := by
    have h1 := abs_le_linfNorm u (boxAt_mono x₀ (by omega) hx : x ∈ boxAt x₀ (2 * n))
    have h2 := abs_le_linfNorm u (boxAt_mono x₀ (by omega) hy : y ∈ boxAt x₀ (2 * n))
    rw [abs_le] at h1 h2 ⊢; constructor <;> linarith
  have hrhs0 : 0 ≤ (‖x - y‖ / (n : ℝ)) ^ α := Real.rpow_nonneg (by positivity) _
  by_cases hD0 : D = 0
  · have : y = x := by
      funext i; have := hDcoord i; rw [hD0] at this; simp at this; linarith
    rw [this, sub_self, abs_zero]
    positivity
  by_cases hDn : n < D
  · have h1 : (1 : ℝ) ≤ ‖x - y‖ / n := by
      rw [le_div_iff₀ hn0, one_mul]
      have : (n : ℝ) ≤ D := by exact_mod_cast hDn.le
      linarith
    have h2 : (1 : ℝ) ≤ (‖x - y‖ / n) ^ α := Real.one_le_rpow h1 hα0.le
    calc |u y - u x| ≤ 2 * L := hbound
      _ ≤ 2 * 5 ^ α * (‖x - y‖ / (n : ℝ)) ^ α * L := by
          have : (2 : ℝ) ≤ 2 * 5 ^ α * (‖x - y‖ / (n : ℝ)) ^ α := by nlinarith
          nlinarith
  push Not at hDn
  have hDpos : 0 < D := Nat.pos_of_ne_zero hD0
  set k := Nat.log 5 (n / D) with hk
  have hnD : n / D ≠ 0 := by
    have : 1 ≤ n / D := (Nat.le_div_iff_mul_le hDpos).mpr (by omega)
    omega
  have hk1 : 5 ^ k ≤ n / D := Nat.pow_log_le_self 5 hnD
  have hk2 : n / D < 5 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hk1' : D ≤ n / 5 ^ k := by
    rw [Nat.le_div_iff_mul_le (by positivity)]
    have := (Nat.le_div_iff_mul_le hDpos).mp hk1
    linarith
  have hk2' : n < 5 ^ (k + 1) * D := (Nat.div_lt_iff_lt_mul hDpos).mp hk2
  have hyx : y ∈ boxAt x (n / 5 ^ k) := by
    rw [mem_boxAt]; intro i
    have := hDcoord i
    have : (D : ℤ) ≤ ((n / 5 ^ k : ℕ) : ℤ) := by exact_mod_cast hk1'
    omega
  have hosc1 := hiter k y hyx x (center_mem_boxAt x _)
  have hosc2 := hiter k x (center_mem_boxAt x _) y hyx
  have habs : |u y - u x| ≤ θ ^ k * (2 * L) := by
    rw [abs_le]; constructor <;> linarith
  -- `θ^k ≤ 5^α (D/n)^α`
  have hθk : θ ^ k ≤ 5 ^ α * ((D : ℝ) / n) ^ α := by
    have e1 : θ ^ k = ((5 : ℝ) ^ k)⁻¹ ^ α := by
      rw [← h5α, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      rw [show ((5 : ℝ) ^ k)⁻¹ = (5 : ℝ) ^ (-(k : ℝ)) by
        rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]]
      rw [← Real.rpow_mul (by norm_num)]
      ring_nf
    have e2 : 5 ^ α * ((D : ℝ) / n) ^ α = (5 * ((D : ℝ) / n)) ^ α := by
      rw [Real.mul_rpow (by norm_num) (by positivity)]
    rw [e1, e2]
    apply Real.rpow_le_rpow (by positivity) _ hα0.le
    have : (n : ℝ) < 5 ^ (k + 1) * D := by exact_mod_cast hk2'
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    have e3 : 5 * ((D : ℝ) / n) * 5 ^ k = 5 ^ (k + 1) * D / n := by ring
    rw [e3, le_div_iff₀ hn0, one_mul]
    linarith
  have hDn' : ((D : ℝ) / n) ^ α ≤ (‖x - y‖ / n) ^ α :=
    Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right hDnorm hn0.le) hα0.le
  calc |u y - u x| ≤ θ ^ k * (2 * L) := habs
    _ ≤ 5 ^ α * ((D : ℝ) / n) ^ α * (2 * L) := mul_le_mul_of_nonneg_right hθk (by positivity)
    _ ≤ 5 ^ α * (‖x - y‖ / n) ^ α * (2 * L) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left hDn' (by positivity)
    _ = 2 * 5 ^ α * (‖x - y‖ / (n : ℝ)) ^ α * L := by ring

end StationaryHarmonic.Homogenization
