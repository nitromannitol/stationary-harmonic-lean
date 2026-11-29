import StationaryHarmonic.LSA.Caccioppoli

/-!
# Iterated Caccioppoli bounds and a pointwise bound

The numbers in this file (Section 3, Lemma 3.1, (3.2) to (3.4)) are those of the text this proof was first written from, not of the paper.

Proof of Lemma 3.1, Steps 2 and 3. Here `S = Σ_b s_b T^b` with `s_b = 0` for `b ∉ Q_R`,
and `A = max {1, Σ_b |s_b|}` (`opNormOne S`).

* `norm_pow_le`: `‖S^a u‖_{L²(Q_t)} ≤ A^a ‖u‖_{L²(Q_{t+aR})}` (Section 3, before Lemma 3.1), by
  the triangle inequality in `L²` over the translates `s_b T^b u`, and induction on `a`.
* `estimate_3_3`: estimate (3.3) (Step 2). Since `S` commutes with every `D_j`, applying the
  Caccioppoli inequality (3.2) `ℓ = |β|` times, with radii `N, N + w, …, N + (ℓ - 1) w`, gives
  `‖D^β v‖_{L²(Q_N)} ≤ (C₁/w)^ℓ Σ_a C(ℓ,a) w^{2a} ‖S^a v‖_{L²(Q_{2N})}`. For `a ≥ r`, `S^a v`
  vanishes on `Q_{2N}` because `S^r v = 0` on `Q_{2N+aR} ⊂ Q_{3N}`; for `a < r`,
  `w^{2a} ‖S^a v‖_{L²(Q_{2N})} ≤ (A w²)^{r-1} ‖v‖_{L²(Q_{3N})}`; the binomials sum to `2^ℓ`.
* `pointwise_bound`: `|g(x)| ≤ w^{-d/2} Σ_{γ ∈ {0,1}^d} w^{|γ|} ‖D^γ g‖_{L²(Q_N)}` for
  `x ∈ Q_{N/2}` (Step 3). In one dimension, averaging `g(0) = g(i) - Σ_{y<i} D_1 g(y)` over
  `0 ≤ i < w` writes `g(0)` as the average of `g` on `{0, …, w-1}` plus a combination of the
  `D_1 g(y)` with coefficients in `[-1, 0]`, so the Cauchy–Schwarz inequality gives
  `|g(0)| ≤ w^{-1/2} ‖g‖ + w^{1/2} ‖D_1 g‖` in `L²({0, …, w-1})`. Applying this in each coordinate
  on the boxes `x + {0, …, w-1}^s`, `s ⊆ {1, …, d}`, gives the bound on `x + {0, …, w-1}^d ⊂ Q_N`.
* `diff_bound`: estimate (3.4) (Step 3), with `w = ⌊N/(m + d)⌋`, the paper's
  `c₀ = [2 (d + 1) w₀]⁻¹`, `w₀ = 4 (R + 2)`, and a constant `K ≥ √A`: apply `pointwise_bound` to
  `g = D^β v`, then (3.3) to each `D^{β+γ} v`, and use `‖v‖_{L²(Q_{3N})} ≤ (7N)^{d/2} ‖v‖_∞`,
  `N/w ≤ 2(d+1)m`, `w ≤ N/m` and `(14 (d+1) m)^{d/2} ≤ C₂^m`.
-/

noncomputable section

open Finset

namespace StationaryHarmonic.LSA

variable {d : ℕ}

namespace Iterate

/-! ### Differences commute with each other and with `S` -/

theorem fwdDiff_comm (j k : Fin d) (u : Pt d → ℝ) :
    fwdDiff j (fwdDiff k u) = fwdDiff k (fwdDiff j u) := by
  funext x
  simp only [fwdDiff]
  rw [add_right_comm x (unitVec j) (unitVec k)]
  ring

theorem apply_fwdDiff (S : Op d) (j : Fin d) (u : Pt d → ℝ) :
    S.apply (fwdDiff j u) = fwdDiff j (S.apply u) := by
  have h : fwdDiff j u = (fun y => u (y + unitVec j)) - u := rfl
  rw [h, Op.apply_fsub]
  funext x
  simp only [Pi.sub_apply, fwdDiff, Op.apply_shift]

/-- `iterDiff` along an arbitrary list of directions. -/
def foldDiff (β : Fin d → ℕ) (l : List (Fin d)) (u : Pt d → ℝ) : Pt d → ℝ :=
  l.foldr (fun j g => (fwdDiff j)^[β j] g) u

theorem iterDiff_eq (β : Fin d → ℕ) (u : Pt d → ℝ) :
    iterDiff β u = foldDiff β (List.finRange d) u := rfl

theorem foldDiff_succ (β : Fin d → ℕ) (k : Fin d) (u : Pt d → ℝ) :
    ∀ l : List (Fin d), l.Nodup →
      foldDiff (β + Pi.single k 1) l u =
        if k ∈ l then fwdDiff k (foldDiff β l u) else foldDiff β l u
  | [], _ => by simp [foldDiff]
  | j :: l, hl => by
    have hjl : j ∉ l := (List.nodup_cons.mp hl).1
    have ih := foldDiff_succ β k u l (List.nodup_cons.mp hl).2
    have hcons : ∀ γ : Fin d → ℕ,
        foldDiff γ (j :: l) u = (fwdDiff j)^[γ j] (foldDiff γ l u) := fun _ => rfl
    rw [hcons, hcons]
    by_cases hjk : j = k
    · subst hjk
      rw [if_neg hjl] at ih
      rw [ih, if_pos List.mem_cons_self]
      simp only [Pi.add_apply, Pi.single_eq_same]
      exact Function.iterate_succ_apply' _ _ _
    · have hβ : (β + Pi.single k 1 : Fin d → ℕ) j = β j := by
        simp [hjk]
      rw [hβ]
      have hmem : (k ∈ j :: l) ↔ k ∈ l := by
        simp only [List.mem_cons]
        constructor
        · rintro (h | h)
          · exact absurd h.symm hjk
          · exact h
        · exact Or.inr
      by_cases hkl : k ∈ l
      · rw [if_pos hkl] at ih
        rw [if_pos (hmem.mpr hkl), ih]
        exact (Function.Commute.iterate_left
          (show Function.Commute (fwdDiff j) (fwdDiff k) from fwdDiff_comm j k) (β j)) _
      · rw [if_neg hkl] at ih
        rw [if_neg (fun h => hkl (hmem.mp h)), ih]

/-- `D^{β + e_k} u = D_k D^β u`. -/
theorem iterDiff_succ (β : Fin d → ℕ) (k : Fin d) (u : Pt d → ℝ) :
    iterDiff (β + Pi.single k 1) u = fwdDiff k (iterDiff β u) := by
  rw [iterDiff_eq, iterDiff_eq, foldDiff_succ β k u _ (List.nodup_finRange d),
    if_pos (List.mem_finRange k)]

theorem foldDiff_zero (u : Pt d → ℝ) : ∀ l : List (Fin d), foldDiff 0 l u = u
  | [] => rfl
  | j :: l => by
    show (fwdDiff j)^[(0 : Fin d → ℕ) j] (foldDiff 0 l u) = u
    rw [foldDiff_zero u l]
    rfl

theorem iterDiff_zero (u : Pt d → ℝ) : iterDiff 0 u = u := foldDiff_zero u _

theorem apply_foldDiff (S : Op d) (β : Fin d → ℕ) (u : Pt d → ℝ) :
    ∀ l : List (Fin d), S.apply (foldDiff β l u) = foldDiff β l (S.apply u)
  | [] => rfl
  | j :: l => by
    show S.apply ((fwdDiff j)^[β j] (foldDiff β l u)) =
      (fwdDiff j)^[β j] (foldDiff β l (S.apply u))
    rw [← apply_foldDiff S β u l]
    exact (Function.Commute.iterate_right
      (show Function.Commute (Op.apply S) (fwdDiff j) from apply_fwdDiff S j) (β j)) _

theorem apply_iterDiff (S : Op d) (β : Fin d → ℕ) (u : Pt d → ℝ) :
    S.apply (iterDiff β u) = iterDiff β (S.apply u) := apply_foldDiff S β u _

/-- A multi-index of order `ℓ + 1` is one of order `ℓ` plus a unit vector. -/
theorem exists_pred (β : Fin d → ℕ) {ℓ : ℕ} (h : ∑ i, β i = ℓ + 1) :
    ∃ k : Fin d, ∃ β' : Fin d → ℕ, β = β' + Pi.single k 1 ∧ ∑ i, β' i = ℓ := by
  classical
  have : ∃ k, β k ≠ 0 := by
    by_contra hne
    push Not at hne
    simp [hne] at h
  obtain ⟨k, hk⟩ := this
  refine ⟨k, Function.update β k (β k - 1), ?_, ?_⟩
  · funext i
    by_cases hik : i = k
    · subst hik; simp; omega
    · simp [hik]
  · have hβ : β = Function.update β k (β k - 1) + Pi.single k 1 := by
      funext i
      by_cases hik : i = k
      · subst hik; simp; omega
      · simp [hik]
    have : ∑ i, β i = ∑ i, Function.update β k (β k - 1) i + 1 := by
      conv_lhs => rw [hβ]
      simp only [Pi.add_apply, Finset.sum_add_distrib]
      simp
    omega

theorem eq_zero_of_sum_eq_zero {β : Fin d → ℕ} (h : ∑ i, β i = 0) : β = 0 :=
  funext fun i => (Finset.sum_eq_zero_iff.mp h) i (Finset.mem_univ i)

/-- `D^γ D^β u = D^{β+γ} u`. -/
theorem iterDiff_iterDiff (β : Fin d → ℕ) (u : Pt d → ℝ) :
    ∀ ℓ : ℕ, ∀ γ : Fin d → ℕ, ∑ i, γ i = ℓ → iterDiff γ (iterDiff β u) = iterDiff (β + γ) u := by
  intro ℓ
  induction ℓ with
  | zero =>
    intro γ hγ
    rw [eq_zero_of_sum_eq_zero hγ, iterDiff_zero, add_zero]
  | succ ℓ ih =>
    intro γ hγ
    obtain ⟨k, γ', rfl, hγ'⟩ := exists_pred γ hγ
    rw [iterDiff_succ, ih γ' hγ', ← add_assoc, iterDiff_succ]

/-! ### Norms on boxes -/

theorem cube_mono {n n' : ℕ} (h : n ≤ n') : cube d n ⊆ cube d n' := by
  intro x hx
  simp only [cube, Fintype.mem_piFinset, Finset.mem_Icc] at hx ⊢
  intro k
  have := hx k
  constructor <;> omega

theorem boxNormSq_mono {n n' : ℕ} (h : n ≤ n') (u : Pt d → ℝ) :
    boxNormSq n u ≤ boxNormSq n' u :=
  Finset.sum_le_sum_of_subset_of_nonneg (cube_mono h) fun _ _ _ => sq_nonneg _

theorem boxNormSq_eq_zero {n : ℕ} {u : Pt d → ℝ} (h : ∀ x ∈ cube d n, u x = 0) :
    boxNormSq n u = 0 :=
  Finset.sum_eq_zero fun x hx => by rw [h x hx]; ring

theorem shift_sum_le {n R : ℕ} {b : Pt d} (hb : b ∈ cube d R) (u : Pt d → ℝ) :
    ∑ x ∈ cube d n, u (x + b) ^ 2 ≤ boxNormSq (n + R) u := by
  classical
  have himg : ∑ y ∈ (cube d n).image (· + b), u y ^ 2 = ∑ x ∈ cube d n, u (x + b) ^ 2 :=
    Finset.sum_image fun x _ y _ hxy => add_right_cancel hxy
  rw [← himg]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => sq_nonneg _
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  exact Op.OpAlg.add_mem_cube hx hb

/-! ### The triangle and Cauchy–Schwarz inequalities in `L²` of a finite set -/

/-- The triangle inequality in `L²` of a finite set. -/
theorem sqrt_sum_add_sq_le {α : Type*} (s : Finset α) (f g : α → ℝ) :
    √(∑ i ∈ s, (f i + g i) ^ 2) ≤ √(∑ i ∈ s, f i ^ 2) + √(∑ i ∈ s, g i ^ 2) := by
  have hF : 0 ≤ ∑ i ∈ s, f i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hG : 0 ≤ ∑ i ∈ s, g i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [Real.sqrt_le_left (by positivity)]
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt s f g
  have h1 := Real.sq_sqrt hF
  have h2 := Real.sq_sqrt hG
  have hexp : ∑ i ∈ s, (f i + g i) ^ 2 =
      ∑ i ∈ s, f i ^ 2 + 2 * ∑ i ∈ s, f i * g i + ∑ i ∈ s, g i ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hexp]
  nlinarith

/-- The triangle inequality in `L²` of a finite set, for a finite sum of functions. -/
theorem sqrt_sum_sum_sq_le {α ι : Type*} (s : Finset α) (t : Finset ι) (f : ι → α → ℝ) :
    √(∑ i ∈ s, (∑ b ∈ t, f b i) ^ 2) ≤ ∑ b ∈ t, √(∑ i ∈ s, f b i ^ 2) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert b t hb ih =>
    simp only [Finset.sum_insert hb]
    exact (sqrt_sum_add_sq_le s _ _).trans (by gcongr)

theorem sqrt_sum_mul_sq {α : Type*} (s : Finset α) (c : ℝ) (f : α → ℝ) :
    √(∑ i ∈ s, (c * f i) ^ 2) = |c| * √(∑ i ∈ s, f i ^ 2) := by
  have h : ∑ i ∈ s, (c * f i) ^ 2 = c ^ 2 * ∑ i ∈ s, f i ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- The Cauchy–Schwarz inequality, with an absolute value. -/
theorem abs_sum_mul_le {α : Type*} (s : Finset α) (f g : α → ℝ) :
    |∑ i ∈ s, f i * g i| ≤ √(∑ i ∈ s, f i ^ 2) * √(∑ i ∈ s, g i ^ 2) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have := Real.sum_mul_le_sqrt_mul_sqrt s (fun i => |f i|) (fun i => |g i|)
  simpa only [sq_abs, abs_mul] using this

/-- One application of `S`: `‖S u‖_{L²(Q_t)} ≤ A ‖u‖_{L²(Q_{t+R})}`, by the triangle inequality
over the translates `s_b T^b u`. -/
theorem norm_apply_le (S : Op d) {R : ℕ} (hR : S.coeff.support ⊆ cube d R) (t : ℕ)
    (u : Pt d → ℝ) : √(boxNormSq t (S.apply u)) ≤ opNormOne S * √(boxNormSq (t + R) u) := by
  have h1 : √(boxNormSq t (S.apply u)) ≤
      ∑ b ∈ S.coeff.support, |S.coeff b| * √(boxNormSq (t + R) u) := by
    calc √(boxNormSq t (S.apply u))
        = √(∑ x ∈ cube d t, (∑ b ∈ S.coeff.support, S.coeff b * u (x + b)) ^ 2) := rfl
      _ ≤ ∑ b ∈ S.coeff.support, √(∑ x ∈ cube d t, (S.coeff b * u (x + b)) ^ 2) :=
          sqrt_sum_sum_sq_le _ _ _
      _ = ∑ b ∈ S.coeff.support, |S.coeff b| * √(∑ x ∈ cube d t, u (x + b) ^ 2) :=
          Finset.sum_congr rfl fun b _ => sqrt_sum_mul_sq _ _ _
      _ ≤ _ := Finset.sum_le_sum fun b hb => by
          gcongr
          exact shift_sum_le (hR hb) u
  rw [← Finset.sum_mul] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))

end Iterate

/-- The operator bound of Section 3: `‖S^a u‖_{L²(Q_t)} ≤ A^a ‖u‖_{L²(Q_{t + aR})}` with
`A = max {1, Σ_b |s_b|}`. -/
theorem norm_pow_le (S : Op d) {R : ℕ} (hR : S.coeff.support ⊆ cube d R) (u : Pt d → ℝ)
    (a t : ℕ) :
    Real.sqrt (boxNormSq t ((S ^ a).apply u)) ≤ opNormOne S ^ a * Real.sqrt (boxNormSq (t + a * R) u) := by
  induction a generalizing t with
  | zero => simp [Op.apply_one]
  | succ a ih =>
    have hA : 0 ≤ opNormOne S := le_trans zero_le_one (le_max_left _ _)
    rw [pow_succ', Op.apply_mul]
    calc √(boxNormSq t (S.apply ((S ^ a).apply u)))
        ≤ opNormOne S * √(boxNormSq (t + R) ((S ^ a).apply u)) := Iterate.norm_apply_le S hR t _
      _ ≤ opNormOne S * (opNormOne S ^ a * √(boxNormSq (t + R + a * R) u)) := by
          gcongr
          exact ih (t + R)
      _ = opNormOne S ^ (a + 1) * √(boxNormSq (t + (a + 1) * R) u) := by
          rw [show t + R + a * R = t + (a + 1) * R by ring]; ring

namespace Iterate

/-! ### Iterating the Caccioppoli inequality (3.2) -/

/-- Locality: `S^a v = S^{a-r} S^r v` vanishes where `S^r v` vanishes, up to the range. -/
theorem pow_apply_eq_zero (S : Op d) {R : ℕ} (hR : S.coeff.support ⊆ cube d R) {r a n M : ℕ}
    (hra : r ≤ a) (hn : n + (a - r) * R ≤ M) {v : Pt d → ℝ}
    (hv : ∀ x ∈ cube d M, (S ^ r).apply v x = 0) : ∀ x ∈ cube d n, (S ^ a).apply v x = 0 := by
  intro x hx
  have hpow : S ^ a = S ^ (a - r) * S ^ r := by rw [← pow_add, Nat.sub_add_cancel hra]
  rw [hpow, Op.apply_mul]
  have := Op.apply_congr (S ^ (a - r)) (Op.support_pow hR (a - r))
    (f := (S ^ r).apply v) (g := 0) (n := n)
    (fun y hy => hv y (cube_mono hn hy)) x hx
  rw [this, Op.OpAlg.apply_zero_fun]
  rfl

/-- Pascal's rule for the binomial sums of (3.3). -/
theorem pascal_sum (ℓ : ℕ) (W : ℝ) (X : ℕ → ℝ) :
    ∑ a ∈ range (ℓ + 1 + 1), ((ℓ + 1).choose a : ℝ) * W ^ (2 * a) * X a =
      ∑ a ∈ range (ℓ + 1), (ℓ.choose a : ℝ) * W ^ (2 * a) * X a +
        W ^ 2 * ∑ a ∈ range (ℓ + 1), (ℓ.choose a : ℝ) * W ^ (2 * a) * X (a + 1) := by
  rw [Finset.sum_range_succ' _ (ℓ + 1)]
  simp only [Nat.choose_succ_succ, Nat.cast_add, add_mul, Finset.sum_add_distrib]
  rw [Finset.sum_range_succ (fun a => (ℓ.choose (a + 1) : ℝ) * W ^ (2 * (a + 1)) * X (a + 1)),
    Nat.choose_succ_self, Finset.sum_range_succ' (fun a => (ℓ.choose a : ℝ) * W ^ (2 * a) * X a),
    Finset.mul_sum]
  simp only [Nat.cast_zero, zero_mul, add_zero, Nat.choose_zero_right]
  have : ∀ a ∈ range (ℓ + 1), (ℓ.choose a : ℝ) * W ^ (2 * (a + 1)) * X (a + 1) =
      W ^ 2 * ((ℓ.choose a : ℝ) * W ^ (2 * a) * X (a + 1)) := fun a _ => by ring
  rw [Finset.sum_congr rfl this]
  ring

/-- Iterating (3.2), with radii `t, t + w, …, t + (ℓ - 1) w`: for `|β| = ℓ`,
`‖D^β u‖_{L²(Q_t)} ≤ (C₁/w)^ℓ Σ_a C(ℓ,a) w^{2a} ‖S^a u‖_{L²(Q_{t+ℓw})}`. -/
theorem cacc_iterate (S : Op d) {R : ℕ} {C₁ : ℝ} (hC₁ : 0 ≤ C₁) (hcacc : CaccioppoliBound S R C₁)
    {w : ℕ} (hw : 4 * (R + 2) ≤ w) :
    ∀ ℓ : ℕ, ∀ β : Fin d → ℕ, ∑ i, β i = ℓ → ∀ (t : ℕ) (u : Pt d → ℝ),
      √(boxNormSq t (iterDiff β u)) ≤ (C₁ / w) ^ ℓ * ∑ a ∈ range (ℓ + 1),
        (ℓ.choose a : ℝ) * (w : ℝ) ^ (2 * a) * √(boxNormSq (t + ℓ * w) ((S ^ a).apply u)) := by
  have hw0 : (0 : ℝ) < w := by exact_mod_cast (show 0 < w by omega)
  have hcw : 0 ≤ C₁ / w := div_nonneg hC₁ hw0.le
  intro ℓ
  induction ℓ with
  | zero =>
    intro β hβ t u
    simp [eq_zero_of_sum_eq_zero hβ, iterDiff_zero, Op.apply_one]
  | succ ℓ ih =>
    intro β hβ t u
    obtain ⟨k, β', rfl, hβ'⟩ := exists_pred β hβ
    rw [iterDiff_succ]
    have hc := hcacc (iterDiff β' u) k t w hw
    rw [apply_iterDiff] at hc
    have h1 := ih β' hβ' (t + w) u
    have h2 := ih β' hβ' (t + w) (S.apply u)
    have hS : ∀ a, (S ^ a).apply (S.apply u) = (S ^ (a + 1)).apply u := fun a => by
      rw [pow_succ, Op.apply_mul]
    simp only [hS] at h2
    rw [show t + w + ℓ * w = t + (ℓ + 1) * w by ring] at h1 h2
    calc √(boxNormSq t (fwdDiff k (iterDiff β' u)))
        ≤ C₁ / w * (√(boxNormSq (t + w) (iterDiff β' u)) +
            (w : ℝ) ^ 2 * √(boxNormSq (t + w) (iterDiff β' (S.apply u)))) := hc
      _ ≤ C₁ / w * ((C₁ / w) ^ ℓ * ∑ a ∈ range (ℓ + 1), (ℓ.choose a : ℝ) * (w : ℝ) ^ (2 * a) *
              √(boxNormSq (t + (ℓ + 1) * w) ((S ^ a).apply u)) +
            (w : ℝ) ^ 2 * ((C₁ / w) ^ ℓ * ∑ a ∈ range (ℓ + 1), (ℓ.choose a : ℝ) *
              (w : ℝ) ^ (2 * a) * √(boxNormSq (t + (ℓ + 1) * w) ((S ^ (a + 1)).apply u)))) := by
          gcongr
      _ = (C₁ / w) ^ (ℓ + 1) * ∑ a ∈ range (ℓ + 1 + 1), ((ℓ + 1).choose a : ℝ) *
            (w : ℝ) ^ (2 * a) * √(boxNormSq (t + (ℓ + 1) * w) ((S ^ a).apply u)) := by
          rw [pascal_sum ℓ (w : ℝ) (fun a => √(boxNormSq (t + (ℓ + 1) * w) ((S ^ a).apply u)))]
          ring

end Iterate

/-- Estimate (3.3) (proof of Lemma 3.1, Step 2). Let `C₁` be a Caccioppoli constant (3.2),
`w ≥ w₀ = 4 (R + 2)` and `|β| = ℓ` with `ℓ w ≤ N` and `ℓ R ≤ N`, and let `S^r v = 0` on `Q_{3N}`,
`r ≥ 1`. Then
`‖D^β v‖_{L²(Q_N)} ≤ (C₁/w)^ℓ Σ_{a=0}^{ℓ} C(ℓ,a) w^{2a} ‖S^a v‖_{L²(Q_{2N})} ≤ (2C₁/w)^ℓ (A w²)^{r-1} ‖v‖_{L²(Q_{3N})}`. -/
theorem estimate_3_3 (S : Op d) {R : ℕ} (hR : S.coeff.support ⊆ cube d R) {C₁ : ℝ}
    (hC₁ : 1 ≤ C₁) (hcacc : CaccioppoliBound S R C₁) (N r w : ℕ) (hr : 1 ≤ r)
    (hw : 4 * (R + 2) ≤ w) (v : Pt d → ℝ) (hv : ∀ x ∈ cube d (3 * N), (S ^ r).apply v x = 0)
    (β : Fin d → ℕ) (hβw : (∑ i, β i) * w ≤ N) (hβR : (∑ i, β i) * R ≤ N) :
    Real.sqrt (boxNormSq N (iterDiff β v)) ≤
        (C₁ / w) ^ (∑ i, β i) * ∑ a ∈ Finset.range (∑ i, β i + 1),
          ((∑ i, β i).choose a : ℝ) * (w : ℝ) ^ (2 * a) *
            Real.sqrt (boxNormSq (2 * N) ((S ^ a).apply v)) ∧
      (C₁ / w) ^ (∑ i, β i) * ∑ a ∈ Finset.range (∑ i, β i + 1),
          ((∑ i, β i).choose a : ℝ) * (w : ℝ) ^ (2 * a) *
            Real.sqrt (boxNormSq (2 * N) ((S ^ a).apply v)) ≤
        (2 * C₁ / w) ^ (∑ i, β i) * (opNormOne S * (w : ℝ) ^ 2) ^ (r - 1) *
          Real.sqrt (boxNormSq (3 * N) v) := by
  set ℓ := ∑ i, β i with hℓ
  constructor
  · -- iterate (3.2) with radii `N, N + w, …`; `Q_{N + ℓw} ⊆ Q_{2N}`
    refine (Iterate.cacc_iterate S (by linarith) hcacc hw ℓ β rfl N v).trans ?_
    gcongr with a ha
    exact Iterate.boxNormSq_mono (by omega) _
  · set A := opNormOne S with hA
    have hA1 : 1 ≤ A := le_max_left _ _
    have hAw : 1 ≤ A * (w : ℝ) ^ 2 :=
      one_le_mul_of_one_le_of_one_le hA1 (one_le_pow₀ (by exact_mod_cast (show 1 ≤ w by omega)))
    set Z := (A * (w : ℝ) ^ 2) ^ (r - 1) * √(boxNormSq (3 * N) v) with hZ
    have hterm : ∀ a ∈ range (ℓ + 1),
        (w : ℝ) ^ (2 * a) * √(boxNormSq (2 * N) ((S ^ a).apply v)) ≤ Z := by
      intro a ha
      have haℓ : a ≤ ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      have haR : a * R ≤ N := le_trans (Nat.mul_le_mul_right R haℓ) hβR
      by_cases har : r ≤ a
      · -- `S^a v = S^{a-r} S^r v = 0` on `Q_{2N}`
        have hle : (a - r) * R ≤ a * R := Nat.mul_le_mul_right R (Nat.sub_le a r)
        have h0 : boxNormSq (2 * N) ((S ^ a).apply v) = 0 :=
          Iterate.boxNormSq_eq_zero (Iterate.pow_apply_eq_zero S hR har (M := 3 * N)
            (by omega) hv)
        rw [h0, Real.sqrt_zero, mul_zero]
        positivity
      · push Not at har
        have h1 := norm_pow_le S hR v a (2 * N)
        have h2 : √(boxNormSq (2 * N + a * R) v) ≤ √(boxNormSq (3 * N) v) :=
          Real.sqrt_le_sqrt (Iterate.boxNormSq_mono (by omega) v)
        have h3 : (A * (w : ℝ) ^ 2) ^ a ≤ (A * (w : ℝ) ^ 2) ^ (r - 1) :=
          pow_le_pow_right₀ hAw (by omega)
        calc (w : ℝ) ^ (2 * a) * √(boxNormSq (2 * N) ((S ^ a).apply v))
            ≤ (w : ℝ) ^ (2 * a) * (A ^ a * √(boxNormSq (3 * N) v)) := by
              gcongr
              exact h1.trans (by gcongr)
          _ = (A * (w : ℝ) ^ 2) ^ a * √(boxNormSq (3 * N) v) := by ring
          _ ≤ Z := mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg _)
    calc (C₁ / w) ^ ℓ * ∑ a ∈ range (ℓ + 1), (ℓ.choose a : ℝ) * (w : ℝ) ^ (2 * a) *
          √(boxNormSq (2 * N) ((S ^ a).apply v))
        ≤ (C₁ / w) ^ ℓ * ∑ a ∈ range (ℓ + 1), (ℓ.choose a : ℝ) * Z := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a ha => ?_) (by positivity)
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (hterm a ha) (Nat.cast_nonneg _)
      _ = (C₁ / w) ^ ℓ * 2 ^ ℓ * Z := by
          rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
          push_cast
          ring
      _ = (2 * C₁ / w) ^ ℓ * (A * (w : ℝ) ^ 2) ^ (r - 1) * √(boxNormSq (3 * N) v) := by
          rw [hZ, mul_div_assoc, mul_pow]
          ring

namespace Iterate

/-! ### Averaging along lines -/

theorem sum_range_sum_range (b : ℕ → ℝ) (w : ℕ) :
    ∑ i ∈ range w, ∑ y ∈ range i, b y = ∑ y ∈ range w, ((w : ℝ) - 1 - y) * b y := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ _ w]
    push_cast
    rw [show ((w : ℝ) + 1 - 1 - w) = 0 by ring, zero_mul, add_zero, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring

/-- One-dimensional averaging (Step 3): averaging `a₀ = aᵢ - Σ_{y<i} b_y` over `0 ≤ i < w`
writes `a₀` as the average of `a` on `{0, …, w-1}` plus `Σ_{y<w} c_y b_y` with
`c_y = -(w - 1 - y)/w ∈ [-1, 0]`. -/
theorem line_avg (a b : ℕ → ℝ) (hab : ∀ i, a (i + 1) - a i = b i) {w : ℕ} (hw : 1 ≤ w) :
    a 0 = (∑ i ∈ range w, a i) / w + ∑ y ∈ range w, (-(((w : ℝ) - 1 - y) / w)) * b y := by
  have hw0 : (0 : ℝ) < w := by exact_mod_cast hw
  have tele : ∀ i, a i = a 0 + ∑ y ∈ range i, b y := by
    intro i
    have := Finset.sum_range_sub a i
    rw [Finset.sum_congr rfl fun y _ => hab y] at this
    linarith
  have hsum : ∑ i ∈ range w, a i = w * a 0 + ∑ y ∈ range w, ((w : ℝ) - 1 - y) * b y := by
    rw [Finset.sum_congr rfl fun i _ => tele i, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, sum_range_sum_range]
  have hc : ∑ y ∈ range w, (-(((w : ℝ) - 1 - y) / w)) * b y =
      -((∑ y ∈ range w, ((w : ℝ) - 1 - y) * b y) / w) := by
    rw [Finset.sum_div, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [hc, hsum]
  field_simp
  ring

theorem coeff_sq_le_one {w y : ℕ} (hy : y < w) : (-(((w : ℝ) - 1 - y) / w)) ^ 2 ≤ 1 := by
  have hw0 : (0 : ℝ) < w := by exact_mod_cast (show 0 < w by omega)
  have hy' : (y : ℝ) + 1 ≤ w := by exact_mod_cast hy
  have h0 : 0 ≤ ((w : ℝ) - 1 - y) / w := div_nonneg (by linarith) hw0.le
  have h1 : ((w : ℝ) - 1 - y) / w ≤ 1 := by
    rw [div_le_one hw0]; have : (0 : ℝ) ≤ y := Nat.cast_nonneg y; linarith
  rw [neg_sq]
  exact pow_le_one₀ h0 h1

/-- The one-dimensional bound of Step 3:
`|a₀| ≤ w^{-1/2} ‖a‖_{L²(0..w-1)} + w^{1/2} ‖b‖_{L²(0..w-1)}`, by the Cauchy–Schwarz
inequality. -/
theorem line_bound (a b : ℕ → ℝ) (hab : ∀ i, a (i + 1) - a i = b i) {w : ℕ} (hw : 1 ≤ w) :
    |a 0| ≤ (√(w : ℝ))⁻¹ * √(∑ i ∈ range w, a i ^ 2) + √(w : ℝ) * √(∑ i ∈ range w, b i ^ 2) := by
  have hw0 : (0 : ℝ) < w := by exact_mod_cast hw
  have hsw : 0 < √(w : ℝ) := Real.sqrt_pos.mpr hw0
  have hww : √(w : ℝ) * √(w : ℝ) = w := Real.mul_self_sqrt hw0.le
  rw [line_avg a b hab hw]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · have h1 := abs_sum_mul_le (range w) (fun _ => (1 : ℝ)) a
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one] at h1
    rw [abs_div, abs_of_pos hw0, div_le_iff₀ hw0]
    refine h1.trans (le_of_eq ?_)
    have e : (√(w : ℝ))⁻¹ * w = √(w : ℝ) := by
      calc (√(w : ℝ))⁻¹ * w = (√(w : ℝ))⁻¹ * (√(w : ℝ) * √(w : ℝ)) := by rw [hww]
        _ = √(w : ℝ) := by field_simp
    rw [show (√(w : ℝ))⁻¹ * √(∑ i ∈ range w, a i ^ 2) * w =
      ((√(w : ℝ))⁻¹ * w) * √(∑ i ∈ range w, a i ^ 2) by ring, e]
  · refine (abs_sum_mul_le (range w) _ b).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _))
    calc ∑ y ∈ range w, (-(((w : ℝ) - 1 - y) / w)) ^ 2 ≤ ∑ _y ∈ range w, (1 : ℝ) :=
          Finset.sum_le_sum fun y hy => coeff_sq_le_one (Finset.mem_range.mp hy)
      _ = w := by simp

/-- The bound of `line_bound` on the line through `y` in direction `e_k`. -/
theorem line_bound_pt (h : Pt d → ℝ) (k : Fin d) (y : Pt d) {w : ℕ} (hw : 1 ≤ w) :
    |h y| ≤ (√(w : ℝ))⁻¹ * √(∑ i ∈ range w, h (y + (i : ℤ) • unitVec k) ^ 2) +
      √(w : ℝ) * √(∑ i ∈ range w, fwdDiff k h (y + (i : ℤ) • unitVec k) ^ 2) := by
  have := line_bound (fun i : ℕ => h (y + (i : ℤ) • unitVec k))
    (fun i : ℕ => fwdDiff k h (y + (i : ℤ) • unitVec k)) (fun i => by
      simp only [fwdDiff]
      congr 2
      push_cast
      rw [add_smul, one_smul, add_assoc]) hw
  simpa using this

/-- The box `x + [0, w)^s`, constant in the directions outside `s`. -/
def box (s : Finset (Fin d)) (x : Pt d) (w : ℕ) : Finset (Pt d) :=
  Fintype.piFinset fun j => if j ∈ s then Finset.Ico (x j) (x j + w) else {x j}

theorem box_empty (x : Pt d) (w : ℕ) : box ∅ x w = {x} := by
  simp [box, Fintype.piFinset_singleton]

theorem unitVec_apply (k j : Fin d) : (unitVec k : Pt d) j = if j = k then 1 else 0 := by
  simp [unitVec, Pi.single_apply]

theorem shift_box_sum_le {s : Finset (Fin d)} {k : Fin d} (hk : k ∉ s) (x : Pt d) (w : ℕ)
    (F : Pt d → ℝ) (hF : ∀ y, 0 ≤ F y) :
    ∑ y ∈ box s x w, ∑ i ∈ range w, F (y + (i : ℤ) • unitVec k) ≤
      ∑ z ∈ box (insert k s) x w, F z := by
  classical
  rw [← Finset.sum_product (f := fun p : Pt d × ℕ => F (p.1 + (p.2 : ℤ) • unitVec k))]
  have hinj : Set.InjOn (fun p : Pt d × ℕ => p.1 + (p.2 : ℤ) • unitVec k)
      ↑(box s x w ×ˢ range w) := by
    rintro ⟨y, i⟩ hp ⟨y', i'⟩ hp' heq
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, box,
      Fintype.mem_piFinset] at hp hp'
    have hyk := hp.1 k
    have hyk' := hp'.1 k
    rw [if_neg hk, Finset.mem_singleton] at hyk hyk'
    have hk' := congrFun heq k
    simp only [Pi.add_apply, Pi.smul_apply, unitVec_apply, smul_eq_mul, ↓reduceIte,
      mul_one] at hk'
    have hii : i = i' := by
      rw [hyk, hyk'] at hk'
      exact_mod_cast add_left_cancel hk'
    subst hii
    simp only at heq
    exact Prod.ext (add_right_cancel heq) rfl
  rw [← Finset.sum_image hinj]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => hF _
  intro z hz
  obtain ⟨⟨y, i⟩, hp, rfl⟩ := Finset.mem_image.mp hz
  simp only [Finset.mem_product, box, Fintype.mem_piFinset, Finset.mem_range] at hp ⊢
  intro j
  have hyj := hp.1 j
  simp only [Pi.add_apply, Pi.smul_apply, unitVec_apply, smul_eq_mul]
  by_cases hjk : j = k
  · subst hjk
    rw [if_neg hk, Finset.mem_singleton] at hyj
    rw [if_pos (Finset.mem_insert_self _ _), if_pos rfl, hyj, Finset.mem_Ico]
    have := hp.2
    constructor <;> omega
  · rw [if_neg hjk, mul_zero, add_zero]
    have hmem : (j ∈ insert k s) ↔ j ∈ s := by simp [hjk]
    by_cases hjs : j ∈ s
    · rw [if_pos (hmem.mpr hjs)]; rw [if_pos hjs] at hyj; exact hyj
    · rw [if_neg (fun h => hjs (hmem.mp h))]; rw [if_neg hjs] at hyj; exact hyj

/-- One more coordinate: `‖h‖_{L²(x + [0,w)^s)} ≤ w^{-1/2} ‖h‖_{L²(x + [0,w)^{s ∪ k})} +
w^{1/2} ‖D_k h‖_{L²(x + [0,w)^{s ∪ k})}`, from `line_bound_pt` on each line in direction `e_k` and
the triangle inequality in `L²`. -/
theorem box_step (h : Pt d → ℝ) {w : ℕ} (hw : 1 ≤ w) {s : Finset (Fin d)} {k : Fin d}
    (hk : k ∉ s) (x : Pt d) :
    √(∑ y ∈ box s x w, h y ^ 2) ≤ (√(w : ℝ))⁻¹ * √(∑ z ∈ box (insert k s) x w, h z ^ 2) +
      √(w : ℝ) * √(∑ z ∈ box (insert k s) x w, fwdDiff k h z ^ 2) := by
  set L : Pt d → ℝ := fun y => √(∑ i ∈ range w, h (y + (i : ℤ) • unitVec k) ^ 2) with hLdef
  set M : Pt d → ℝ := fun y => √(∑ i ∈ range w, fwdDiff k h (y + (i : ℤ) • unitVec k) ^ 2)
    with hMdef
  have hpt : ∀ y, |h y| ≤ (√(w : ℝ))⁻¹ * L y + √(w : ℝ) * M y := fun y => line_bound_pt h k y hw
  have hL2 : ∀ y, L y ^ 2 = ∑ i ∈ range w, h (y + (i : ℤ) • unitVec k) ^ 2 := fun y =>
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hM2 : ∀ y, M y ^ 2 = ∑ i ∈ range w, fwdDiff k h (y + (i : ℤ) • unitVec k) ^ 2 := fun y =>
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hL : ∑ y ∈ box s x w, L y ^ 2 ≤ ∑ z ∈ box (insert k s) x w, h z ^ 2 := by
    rw [Finset.sum_congr rfl fun y _ => hL2 y]
    exact shift_box_sum_le hk x w (fun z => h z ^ 2) fun _ => sq_nonneg _
  have hM : ∑ y ∈ box s x w, M y ^ 2 ≤ ∑ z ∈ box (insert k s) x w, fwdDiff k h z ^ 2 := by
    rw [Finset.sum_congr rfl fun y _ => hM2 y]
    exact shift_box_sum_le hk x w (fun z => fwdDiff k h z ^ 2) fun _ => sq_nonneg _
  calc √(∑ y ∈ box s x w, h y ^ 2)
      ≤ √(∑ y ∈ box s x w, ((√(w : ℝ))⁻¹ * L y + √(w : ℝ) * M y) ^ 2) := by
        apply Real.sqrt_le_sqrt
        refine Finset.sum_le_sum fun y _ => ?_
        rw [← sq_abs (h y)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hpt y) 2
    _ ≤ √(∑ y ∈ box s x w, ((√(w : ℝ))⁻¹ * L y) ^ 2) +
          √(∑ y ∈ box s x w, (√(w : ℝ) * M y) ^ 2) := sqrt_sum_add_sq_le _ _ _
    _ = (√(w : ℝ))⁻¹ * √(∑ y ∈ box s x w, L y ^ 2) +
          √(w : ℝ) * √(∑ y ∈ box s x w, M y ^ 2) := by
        rw [sqrt_sum_mul_sq, sqrt_sum_mul_sq, abs_of_nonneg (by positivity),
          abs_of_nonneg (Real.sqrt_nonneg _)]
    _ ≤ _ := by
        gcongr

/-- The indicator multi-index of `γ`. -/
def ind (γ : Finset (Fin d)) : Fin d → ℕ := fun j => if j ∈ γ then 1 else 0

theorem ind_empty : ind (∅ : Finset (Fin d)) = 0 := by funext j; simp [ind]

theorem ind_insert {γ : Finset (Fin d)} {k : Fin d} (hk : k ∉ γ) :
    ind (insert k γ) = ind γ + Pi.single k 1 := by
  funext j
  by_cases hjk : j = k
  · subst hjk; simp [ind, hk]
  · simp [ind, hjk]

theorem sum_ind (γ : Finset (Fin d)) : ∑ i, ind γ i = γ.card := by
  simp [ind]

/-- Applying `box_step` in the coordinates of `s`, one at a time:
`|g(x)| ≤ Σ_{γ ⊆ s} w^{|γ|} w^{-|s|/2} ‖D^γ g‖_{L²(x + [0,w)^s)}`. -/
theorem pointwise_aux (g : Pt d → ℝ) {w : ℕ} (hw : 1 ≤ w) (x : Pt d) (s : Finset (Fin d)) :
    |g x| ≤ ∑ γ ∈ s.powerset, (w : ℝ) ^ γ.card * (√(w : ℝ))⁻¹ ^ s.card *
      √(∑ y ∈ box s x w, iterDiff (ind γ) g y ^ 2) := by
  classical
  have hw0 : (0 : ℝ) < w := by exact_mod_cast hw
  have hsw : 0 < √(w : ℝ) := Real.sqrt_pos.mpr hw0
  have hww : √(w : ℝ) * √(w : ℝ) = w := Real.mul_self_sqrt hw0.le
  induction s using Finset.induction_on with
  | empty =>
    simp [box_empty, ind_empty, iterDiff_zero, Real.sqrt_sq_eq_abs]
  | insert k s hk ih =>
    rw [Finset.sum_powerset_insert hk, Finset.card_insert_of_notMem hk,
      ← Finset.sum_add_distrib]
    refine ih.trans (Finset.sum_le_sum fun γ hγ => ?_)
    have hkγ : k ∉ γ := fun h => hk (Finset.mem_powerset.mp hγ h)
    have hind : iterDiff (ind (insert k γ)) g = fwdDiff k (iterDiff (ind γ) g) := by
      rw [ind_insert hkγ, iterDiff_succ]
    rw [Finset.card_insert_of_notMem hkγ, hind]
    have hb := box_step (iterDiff (ind γ) g) hw hk x
    set P' := √(∑ z ∈ box (insert k s) x w, iterDiff (ind γ) g z ^ 2)
    set Q' := √(∑ z ∈ box (insert k s) x w, fwdDiff k (iterDiff (ind γ) g) z ^ 2)
    have hc : 0 ≤ (w : ℝ) ^ γ.card * (√(w : ℝ))⁻¹ ^ s.card := by positivity
    calc (w : ℝ) ^ γ.card * (√(w : ℝ))⁻¹ ^ s.card *
          √(∑ y ∈ box s x w, iterDiff (ind γ) g y ^ 2)
        ≤ (w : ℝ) ^ γ.card * (√(w : ℝ))⁻¹ ^ s.card *
            ((√(w : ℝ))⁻¹ * P' + √(w : ℝ) * Q') := mul_le_mul_of_nonneg_left hb hc
      _ = (w : ℝ) ^ γ.card * (√(w : ℝ))⁻¹ ^ (s.card + 1) * P' +
            (w : ℝ) ^ (γ.card + 1) * (√(w : ℝ))⁻¹ ^ (s.card + 1) * Q' := by
        have e : (√(w : ℝ))⁻¹ * w = √(w : ℝ) := by
          calc (√(w : ℝ))⁻¹ * w = (√(w : ℝ))⁻¹ * (√(w : ℝ) * √(w : ℝ)) := by rw [hww]
            _ = √(w : ℝ) := by field_simp
        linear_combination (-((w : ℝ) ^ γ.card * (√(w : ℝ))⁻¹ ^ s.card * Q')) * e

theorem box_univ_subset {N w : ℕ} (hwN : w ≤ N / 2) {x : Pt d} (hx : x ∈ cube d (N / 2)) :
    box univ x w ⊆ cube d N := by
  intro y hy
  simp only [box, cube, Fintype.mem_piFinset, Finset.mem_univ, if_true,
    Finset.mem_Ico, Finset.mem_Icc] at hy hx ⊢
  intro j
  have h1 := hy j
  have h2 := hx j
  have h3 : N / 2 + N / 2 ≤ N := by omega
  constructor <;> omega

end Iterate

/-- The pointwise bound of Step 3 of the proof of Lemma 3.1: for `x ∈ Q_{N/2}` and
`1 ≤ w ≤ N/2`, `|g(x)| ≤ w^{-d/2} Σ_{γ ∈ {0,1}^d} w^{|γ|} ‖D^γ g‖_{L²(Q_N)}`. -/
theorem pointwise_bound (g : Pt d → ℝ) (N w : ℕ) (hw : 1 ≤ w) (hwN : w ≤ N / 2) (x : Pt d)
    (hx : x ∈ cube d (N / 2)) :
    |g x| ≤ (Real.sqrt w)⁻¹ ^ d * ∑ γ ∈ Fintype.piFinset (fun _ : Fin d => Finset.range 2),
      (w : ℝ) ^ (∑ i, γ i) * Real.sqrt (boxNormSq N (iterDiff γ g)) := by
  classical
  have h := Iterate.pointwise_aux g hw x univ
  rw [Finset.card_univ, Fintype.card_fin] at h
  have hsub := Iterate.box_univ_subset hwN hx
  refine h.trans ?_
  rw [Finset.mul_sum]
  calc ∑ γ ∈ (univ : Finset (Fin d)).powerset, (w : ℝ) ^ γ.card * (√(w : ℝ))⁻¹ ^ d *
        √(∑ y ∈ Iterate.box univ x w, iterDiff (Iterate.ind γ) g y ^ 2)
      ≤ ∑ γ ∈ (univ : Finset (Fin d)).powerset, (√(w : ℝ))⁻¹ ^ d *
          ((w : ℝ) ^ (∑ i, Iterate.ind γ i) * √(boxNormSq N (iterDiff (Iterate.ind γ) g))) := by
        refine Finset.sum_le_sum fun γ _ => ?_
        rw [Iterate.sum_ind, mul_comm ((w : ℝ) ^ γ.card), mul_assoc]
        gcongr
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
    _ = ∑ γ ∈ Fintype.piFinset (fun _ : Fin d => Finset.range 2), (√(w : ℝ))⁻¹ ^ d *
          ((w : ℝ) ^ (∑ i, γ i) * √(boxNormSq N (iterDiff γ g))) := by
        refine Finset.sum_nbij' Iterate.ind (fun γ => univ.filter (fun j => γ j = 1))
          ?_ ?_ ?_ ?_ ?_
        · intro γ _
          simp only [Fintype.mem_piFinset, Finset.mem_range, Iterate.ind]
          intro j
          split_ifs <;> omega
        · intro γ _
          exact Finset.mem_powerset.mpr (Finset.subset_univ _)
        · intro γ _
          ext j
          simp [Iterate.ind]
        · intro γ hγ
          funext j
          have := Fintype.mem_piFinset.mp hγ j
          rw [Finset.mem_range] at this
          simp only [Iterate.ind, Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs <;> omega
        · intro γ _
          rfl

namespace Iterate

/-! ### The constants of (3.4) -/

/-- The constant `K ≥ √A` of (3.4): `K = (1 + 2C₁)^d C₂ · 4 (d + 1) C₁ · √A` with
`C₂ = (28 (d + 1))^{d/2}`. -/
def Kc (d : ℕ) (C₁ A : ℝ) : ℝ :=
  (1 + 2 * C₁) ^ d * √(28 * ((d : ℝ) + 1)) ^ d * (4 * ((d : ℝ) + 1) * C₁) * √A

theorem Kc_factor_ge_one (d : ℕ) {C₁ : ℝ} (hC₁ : 1 ≤ C₁) :
    1 ≤ (1 + 2 * C₁) ^ d * √(28 * ((d : ℝ) + 1)) ^ d * (4 * ((d : ℝ) + 1) * C₁) := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h1 : (1 : ℝ) ≤ (1 + 2 * C₁) ^ d := one_le_pow₀ (by linarith)
  have h2 : (1 : ℝ) ≤ √(28 * ((d : ℝ) + 1)) ^ d :=
    one_le_pow₀ (Real.one_le_sqrt.mpr (by linarith))
  have h3 : (1 : ℝ) ≤ 4 * ((d : ℝ) + 1) * C₁ := by nlinarith
  calc (1 : ℝ) = 1 * 1 * 1 := by ring
    _ ≤ _ := by gcongr

theorem sqrt_le_Kc (d : ℕ) {C₁ A : ℝ} (hC₁ : 1 ≤ C₁) : √A ≤ Kc d C₁ A := by
  unfold Kc
  have := Kc_factor_ge_one d hC₁
  nlinarith [Real.sqrt_nonneg A]

theorem one_le_Kc (d : ℕ) {C₁ A : ℝ} (hC₁ : 1 ≤ C₁) (hA : 1 ≤ A) : 1 ≤ Kc d C₁ A :=
  le_trans (Real.one_le_sqrt.mpr hA) (sqrt_le_Kc d hC₁)

/-- `(14 (d+1) m)^{d/2} ≤ C₂^m` with `C₂ = (28 (d+1))^{d/2}`. -/
theorem vol_le {d m : ℕ} (hm : 1 ≤ m) {Y : ℝ} (hY : Y ≤ 14 * ((d : ℝ) + 1) * m) :
    √Y ^ d ≤ (√(28 * ((d : ℝ) + 1)) ^ d) ^ m := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  set c : ℝ := 14 * ((d : ℝ) + 1) with hc
  have hc1 : 1 ≤ c := by rw [hc]; linarith
  have hm2 : (m : ℝ) ≤ 2 ^ m := by exact_mod_cast (Nat.lt_two_pow_self).le
  have hcm : c ≤ c ^ m := le_self_pow₀ hc1 (by omega)
  have h1 : c * m ≤ (2 * c) ^ m := by
    rw [mul_pow, mul_comm]
    exact mul_le_mul hm2 hcm (by linarith) (by positivity)
  have h2 : √Y ≤ √(2 * c) ^ m := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ √(2 * c) ^ m), ← pow_mul,
      mul_comm m 2, pow_mul, Real.sq_sqrt (by positivity)]
    exact Real.sqrt_le_sqrt (hY.trans h1)
  have h28 : 2 * c = 28 * ((d : ℝ) + 1) := by rw [hc]; ring
  rw [← h28, ← pow_mul, mul_comm d m, pow_mul]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 d

/-- The arithmetic of Step 3: with `N/w ≤ 2(d+1)m` and `w ≤ N/m`,
`(1 + 2C₁)^d (7N/w)^{d/2} (2C₁/w)^m (A w²)^{r-1} ≤ (Km/N)^m (KN/m)^{2(r-1)}`. -/
theorem final_ineq {d m r : ℕ} {N W C₁ A B : ℝ} (hm : 1 ≤ m) (hW : 0 < W) (hWm : W * m ≤ N)
    (hNW : N ≤ 2 * (d + 1) * m * W) (hC₁ : 1 ≤ C₁) (hA : 1 ≤ A) (hB : 0 ≤ B) :
    (1 + 2 * C₁) ^ d * √(7 * N / W) ^ d * (2 * C₁ / W) ^ m * (A * W ^ 2) ^ (r - 1) * B ≤
      (Kc d C₁ A * m / N) ^ m * (Kc d C₁ A * N / m) ^ (2 * (r - 1)) * B := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hN0 : (0 : ℝ) < N := lt_of_lt_of_le (mul_pos hW hm0) hWm
  set P := (1 + 2 * C₁) ^ d with hP
  set Q := √(28 * ((d : ℝ) + 1)) ^ d with hQ
  set E := 4 * ((d : ℝ) + 1) * C₁ with hE
  set a := √A with ha
  have hP1 : 1 ≤ P := one_le_pow₀ (by linarith)
  have ha1 : 1 ≤ a := Real.one_le_sqrt.mpr hA
  have hPQE : 1 ≤ P * Q * E := Kc_factor_ge_one d hC₁
  have hK : Kc d C₁ A = P * Q * E * a := rfl
  have F1 : √(7 * N / W) ^ d ≤ Q ^ m := by
    refine vol_le hm ?_
    rw [div_le_iff₀ hW]; nlinarith
  have F2 : (2 * C₁ / W) ^ m ≤ (E * m / N) ^ m := by
    refine pow_le_pow_left₀ (by positivity) ?_ m
    rw [div_le_div_iff₀ hW hN0, hE]
    nlinarith
  have F3 : (A * W ^ 2) ^ (r - 1) ≤ (a * N / m) ^ (2 * (r - 1)) := by
    rw [pow_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    rw [div_pow, mul_pow, ha, Real.sq_sqrt (by linarith), le_div_iff₀ (by positivity)]
    have h := mul_le_mul hWm hWm (by positivity) hN0.le
    nlinarith [mul_le_mul_of_nonneg_left h (by linarith : (0 : ℝ) ≤ A)]
  have F4 : P ≤ P ^ m := le_self_pow₀ hP1 (by omega)
  calc P * √(7 * N / W) ^ d * (2 * C₁ / W) ^ m * (A * W ^ 2) ^ (r - 1) * B
      ≤ P ^ m * Q ^ m * (E * m / N) ^ m * (a * N / m) ^ (2 * (r - 1)) * B := by
        gcongr
    _ = (P * Q * E * m / N) ^ m * (a * N / m) ^ (2 * (r - 1)) * B := by
        rw [show P * Q * E * m / N = P * Q * (E * m / N) by ring, mul_pow, mul_pow]
    _ ≤ (P * Q * E * a * m / N) ^ m * (P * Q * E * a * N / m) ^ (2 * (r - 1)) * B := by
        have h1 : P * Q * E * m / N ≤ P * Q * E * a * m / N := by
          refine div_le_div_of_nonneg_right ?_ hN0.le
          have := mul_le_mul_of_nonneg_left ha1 (by positivity : (0 : ℝ) ≤ P * Q * E)
          nlinarith [mul_le_mul_of_nonneg_right this hm0.le]
        have h2 : a * N / m ≤ P * Q * E * a * N / m := by
          refine div_le_div_of_nonneg_right ?_ hm0.le
          have := mul_le_mul_of_nonneg_right hPQE (by positivity : (0 : ℝ) ≤ a)
          nlinarith [mul_le_mul_of_nonneg_right this hN0.le]
        exact mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ (by positivity) h1 m)
          (pow_le_pow_left₀ (by positivity) h2 _) (by positivity) (by positivity)) hB
    _ = _ := by rw [hK]

end Iterate

/-- Estimate (3.4) (proof of Lemma 3.1, Steps 2–3), with the paper's
`c₀ = [2 (d + 1) w₀]⁻¹`, `w₀ = 4 (R + 2)`: there is `K ≥ √A` such that for `1 ≤ r ≤ m ≤ c₀ N`, if
`S^r v = 0` and `|v| ≤ B` on `Q_{3N}`, then `|D^β v| ≤ (Km/N)^m (KN/m)^{2(r-1)} B` on `Q_{N/2}` for
`|β| = m`. -/
theorem diff_bound (S : Op d) {R : ℕ} (hR1 : 1 ≤ R) (hR : S.coeff.support ⊆ cube d R)
    (hsymm : S.IsSymm) {C₀ : ℝ} (hC₀ : 0 < C₀) (hE : EnergyBound S C₀) :
    ∃ K : ℝ, 1 ≤ K ∧ Real.sqrt (opNormOne S) ≤ K ∧ ∀ N r m : ℕ, 1 ≤ r → r ≤ m →
      (m : ℝ) ≤ (2 * ((d : ℝ) + 1) * (4 * ((R : ℝ) + 2)))⁻¹ * N →
      ∀ v : Pt d → ℝ, (∀ x ∈ cube d (3 * N), (S ^ r).apply v x = 0) →
      ∀ B : ℝ, (∀ x ∈ cube d (3 * N), |v x| ≤ B) →
      ∀ β : Fin d → ℕ, ∑ i, β i = m → ∀ z ∈ cube d (N / 2),
        |iterDiff β v z| ≤ (K * m / N) ^ m * (K * N / m) ^ (2 * (r - 1)) * B := by
  classical
  obtain ⟨C₁, hC₁, hcac⟩ := caccioppoli S hR hsymm hC₀ hE
  set A := opNormOne S with hAdef
  have hA : 1 ≤ A := le_max_left _ _
  refine ⟨Iterate.Kc d C₁ A, Iterate.one_le_Kc d hC₁ hA, Iterate.sqrt_le_Kc d hC₁, ?_⟩
  intro N r m hr1 hrm hmN v hv B hB β hβ z hz
  -- `d = 0` is vacuous: `|β| = 0 ≠ m`
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    simp at hβ
    omega
  have hm1 : 1 ≤ m := le_trans hr1 hrm
  obtain ⟨W₀, hW₀⟩ : ∃ W₀ : ℕ, W₀ = 4 * (R + 2) := ⟨_, rfl⟩
  -- the parameters of Step 2: `w = ⌊N/(m+d)⌋ ≥ w₀`, `N/(2(m+d)) ≤ w ≤ N/m`, `(m+d)R ≤ N`
  have hNm : 2 * (d + 1) * W₀ * m ≤ N := by
    have h1 : (0 : ℝ) < 2 * ((d : ℝ) + 1) * (4 * ((R : ℝ) + 2)) := by positivity
    rw [inv_mul_eq_div, le_div_iff₀ h1] at hmN
    have : ((2 * (d + 1) * W₀ * m : ℕ) : ℝ) ≤ N := by
      rw [hW₀]; push_cast; linarith
    exact_mod_cast this
  have hmd : m + d ≤ (d + 1) * m := by nlinarith
  have hmdW : (m + d) * W₀ ≤ N := by
    calc (m + d) * W₀ ≤ (d + 1) * m * W₀ := Nat.mul_le_mul_right _ hmd
      _ ≤ 2 * ((d + 1) * m * W₀) := by omega
      _ = 2 * (d + 1) * W₀ * m := by ring
      _ ≤ N := hNm
  have hN1 : 1 ≤ N := le_trans (by nlinarith) hmdW
  set w := N / (m + d) with hwdef
  have hmd0 : 0 < m + d := by omega
  have hw₀ : W₀ ≤ w := (Nat.le_div_iff_mul_le hmd0).mpr (by rw [Nat.mul_comm]; exact hmdW)
  have hw₀' : 4 * (R + 2) ≤ w := hW₀ ▸ hw₀
  have hw1 : 1 ≤ w := by omega
  have hwmd : (m + d) * w ≤ N := Nat.mul_div_le N (m + d)
  have hNlt : N < (m + d) * (w + 1) := Nat.lt_mul_div_succ N hmd0
  have hN2 : N ≤ 2 * (d + 1) * m * w := by
    have : (m + d) * (w + 1) ≤ 2 * ((m + d) * w) := by nlinarith
    have : 2 * ((m + d) * w) ≤ 2 * ((d + 1) * m * w) := by
      have := Nat.mul_le_mul_right w hmd; omega
    have : 2 * ((d + 1) * m * w) = 2 * (d + 1) * m * w := by ring
    omega
  have hwN2 : w ≤ N / 2 := Nat.div_le_div_left (by omega) (by norm_num)
  have hRN : (m + d) * R ≤ N := le_trans (Nat.mul_le_mul_left _ (by omega)) hmdW
  have hwm : w * m ≤ N :=
    le_trans (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (by omega)) hwmd
  -- real versions
  have hW : (0 : ℝ) < w := by exact_mod_cast hw1
  have hWm : (w : ℝ) * m ≤ N := by exact_mod_cast hwm
  have hNW : (N : ℝ) ≤ 2 * (d + 1) * m * w := by exact_mod_cast hN2
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0 (Op.OpAlg.zero_mem_cube _))
  -- (3.3) for each `D^{β+γ} v`, `γ ∈ {0,1}^d`
  set Y := (A * (w : ℝ) ^ 2) ^ (r - 1) * √(boxNormSq (3 * N) v) with hYdef
  have hγ : ∀ γ ∈ Fintype.piFinset (fun _ : Fin d => Finset.range 2),
      (w : ℝ) ^ (∑ i, γ i) * √(boxNormSq N (iterDiff γ (iterDiff β v))) ≤
        (2 * C₁) ^ (∑ i, γ i) * ((2 * C₁ / w) ^ m * Y) := by
    intro γ hγ
    have hγd : ∑ i, γ i ≤ d := by
      calc ∑ i, γ i ≤ ∑ _i : Fin d, 1 := Finset.sum_le_sum fun i _ => by
            have := Fintype.mem_piFinset.mp hγ i
            rw [Finset.mem_range] at this
            omega
        _ = d := by simp
    rw [Iterate.iterDiff_iterDiff β v _ γ rfl]
    have hsum : ∑ i, (β + γ) i = m + ∑ i, γ i := by
      simp only [Pi.add_apply, Finset.sum_add_distrib, hβ]
    have hl : (∑ i, (β + γ) i) * w ≤ N := by
      rw [hsum]; exact le_trans (Nat.mul_le_mul_right _ (by omega)) hwmd
    have hl' : (∑ i, (β + γ) i) * R ≤ N := by
      rw [hsum]; exact le_trans (Nat.mul_le_mul_right _ (by omega)) hRN
    obtain ⟨e1, e2⟩ := estimate_3_3 S hR hC₁ hcac N r w hr1 hw₀' v hv (β + γ) hl hl'
    rw [hsum] at e1 e2
    calc (w : ℝ) ^ (∑ i, γ i) * √(boxNormSq N (iterDiff (β + γ) v))
        ≤ (w : ℝ) ^ (∑ i, γ i) * ((2 * C₁ / w) ^ (m + ∑ i, γ i) * Y) := by
          gcongr
          rw [← mul_assoc]
          exact e1.trans e2
      _ = (2 * C₁) ^ (∑ i, γ i) * ((2 * C₁ / w) ^ m * Y) := by
          rw [pow_add, div_pow (2 * C₁) (w : ℝ) (∑ i, γ i)]
          field_simp
  -- `Σ_{γ ∈ {0,1}^d} (2C₁)^{|γ|} = (1 + 2C₁)^d`
  have hbin : ∑ γ ∈ Fintype.piFinset (fun _ : Fin d => Finset.range 2), (2 * C₁) ^ (∑ i, γ i) =
      (1 + 2 * C₁) ^ d := by
    have : ∀ γ : Fin d → ℕ, (2 * C₁) ^ (∑ i, γ i) = ∏ i, (2 * C₁) ^ γ i := fun γ =>
      (Finset.prod_pow_eq_pow_sum _ _ _).symm
    simp only [this]
    rw [Finset.sum_prod_piFinset]
    simp [Finset.sum_range_succ]
  -- the volume factor: `‖v‖_{L²(Q_{3N})} ≤ (7N)^{d/2} B`
  have hvol : √(boxNormSq (3 * N) v) ≤ √(7 * (N : ℝ)) ^ d * B := by
    have hcard : (cube d (3 * N)).card = (6 * N + 1) ^ d := by
      simp only [cube, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
      congr 1
      omega
    have h1 : boxNormSq (3 * N) v ≤ (6 * (N : ℝ) + 1) ^ d * B ^ 2 := by
      calc boxNormSq (3 * N) v = ∑ x ∈ cube d (3 * N), v x ^ 2 := rfl
        _ ≤ ∑ x ∈ cube d (3 * N), B ^ 2 := Finset.sum_le_sum fun x hx => by
            have := abs_le.mp (hB x hx)
            exact sq_le_sq' this.1 this.2
        _ = (6 * (N : ℝ) + 1) ^ d * B ^ 2 := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul]; push_cast; ring
    have h2 : (6 * (N : ℝ) + 1) ^ d * B ^ 2 ≤ (√(7 * (N : ℝ)) ^ d * B) ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm d 2, pow_mul, Real.sq_sqrt (by positivity)]
      gcongr
      linarith
    rw [Real.sqrt_le_left (by positivity)]
    exact h1.trans h2
  -- Step 3: the pointwise bound for `g = D^β v`
  have hpt := pointwise_bound (iterDiff β v) N w hw1 hwN2 z hz
  have hfin := Iterate.final_ineq (d := d) (r := r) (B := B) hm1 hW hWm hNW hC₁ hA hB0
  refine hpt.trans (le_trans ?_ hfin)
  calc (√(w : ℝ))⁻¹ ^ d * ∑ γ ∈ Fintype.piFinset (fun _ : Fin d => Finset.range 2),
        (w : ℝ) ^ (∑ i, γ i) * √(boxNormSq N (iterDiff γ (iterDiff β v)))
      ≤ (√(w : ℝ))⁻¹ ^ d * ∑ γ ∈ Fintype.piFinset (fun _ : Fin d => Finset.range 2),
          (2 * C₁) ^ (∑ i, γ i) * ((2 * C₁ / w) ^ m * Y) := by
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun γ hγ' => hγ γ hγ')
          (by positivity)
    _ = (1 + 2 * C₁) ^ d * (√(w : ℝ))⁻¹ ^ d * (2 * C₁ / w) ^ m * (A * (w : ℝ) ^ 2) ^ (r - 1) *
          √(boxNormSq (3 * N) v) := by
        rw [← Finset.sum_mul, hbin, hYdef]
        ring
    _ ≤ (1 + 2 * C₁) ^ d * (√(w : ℝ))⁻¹ ^ d * (2 * C₁ / w) ^ m * (A * (w : ℝ) ^ 2) ^ (r - 1) *
          (√(7 * (N : ℝ)) ^ d * B) := by
        gcongr
    _ = (1 + 2 * C₁) ^ d * √(7 * N / w) ^ d * (2 * C₁ / w) ^ m * (A * (w : ℝ) ^ 2) ^ (r - 1) *
          B := by
        rw [Real.sqrt_div' _ hW.le, div_eq_mul_inv, mul_pow]
        ring

end StationaryHarmonic.LSA
