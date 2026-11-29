import StationaryHarmonic.Defs

/-!
# Algebra of the operators `ℝ[ℤ^d]`

The action `Op.apply` is an algebra map into operators on `ℤ^d → ℝ`, commutes with translations,
is local, and the complex symbol is a ring homomorphism.
-/

noncomputable section

open Finset

namespace StationaryHarmonic.Op

variable {d : ℕ}

/-! ### Helpers: sums over any finset containing the support -/

namespace OpAlg

/-- The character `b ↦ e^{i b·θ}`. -/
def chr (θ : Fin d → ℝ) (b : Pt d) : ℂ :=
  Complex.exp (Complex.I * ((∑ k, (b k : ℝ) * θ k : ℝ) : ℂ))

theorem chr_add (θ : Fin d → ℝ) (b c : Pt d) : chr θ (b + c) = chr θ b * chr θ c := by
  unfold chr
  rw [← Complex.exp_add, ← mul_add]
  congr 2
  push_cast
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Pi.add_apply, Int.cast_add]
  ring

theorem chr_zero (θ : Fin d → ℝ) : chr θ 0 = 1 := by
  simp [chr]

theorem csymbol_eq (S : Op d) (θ : Fin d → ℝ) :
    S.csymbol θ = ∑ b ∈ S.coeff.support, (S.coeff b : ℂ) * chr θ b := rfl

theorem apply_eq_sum_of_subset (S : Op d) {s : Finset (Pt d)} (hs : S.coeff.support ⊆ s)
    (f : Pt d → ℝ) (x : Pt d) : S.apply f x = ∑ b ∈ s, S.coeff b * f (x + b) := by
  unfold apply
  refine Finset.sum_subset hs fun b _ hb => ?_
  rw [Finsupp.notMem_support_iff.mp hb, zero_mul]

theorem csymbol_eq_sum_of_subset (S : Op d) {s : Finset (Pt d)} (hs : S.coeff.support ⊆ s)
    (θ : Fin d → ℝ) : S.csymbol θ = ∑ b ∈ s, (S.coeff b : ℂ) * chr θ b := by
  rw [csymbol_eq]
  refine Finset.sum_subset hs fun b _ hb => ?_
  rw [Finsupp.notMem_support_iff.mp hb, Complex.ofReal_zero, zero_mul]

theorem symbol_eq_sum_of_subset (S : Op d) {s : Finset (Pt d)} (hs : S.coeff.support ⊆ s)
    (θ : Fin d → ℝ) : S.symbol θ = ∑ b ∈ s, S.coeff b * Real.cos (∑ k, (b k : ℝ) * θ k) := by
  unfold symbol
  refine Finset.sum_subset hs fun b _ hb => ?_
  rw [Finsupp.notMem_support_iff.mp hb, zero_mul]

theorem apply_zero_op (f : Pt d → ℝ) : (0 : Op d).apply f = 0 := by
  funext x; simp [apply]

theorem apply_zero_fun (S : Op d) : S.apply 0 = 0 := by
  funext x; simp [apply]

theorem csymbol_zero_op (θ : Fin d → ℝ) : (0 : Op d).csymbol θ = 0 := by
  simp [csymbol]

/-- `x ∈ Q_n`, `y ∈ Q_m` give `x + y ∈ Q_{n+m}`. -/
theorem add_mem_cube {n m : ℕ} {x y : Pt d} (hx : x ∈ cube d n) (hy : y ∈ cube d m) :
    x + y ∈ cube d (n + m) := by
  simp only [cube, Fintype.mem_piFinset, Finset.mem_Icc] at hx hy ⊢
  intro k
  have h1 := hx k
  have h2 := hy k
  simp only [Pi.add_apply]
  push_cast
  constructor <;> omega

theorem zero_mem_cube (n : ℕ) : (0 : Pt d) ∈ cube d n := by
  simp only [cube, Fintype.mem_piFinset, Finset.mem_Icc]
  intro k
  simp

end OpAlg

open OpAlg

theorem apply_add (S T : Op d) (f : Pt d → ℝ) : (S + T).apply f = S.apply f + T.apply f := by
  classical
  funext x
  have hS : S.coeff.support ⊆ S.coeff.support ∪ T.coeff.support := Finset.subset_union_left
  have hT : T.coeff.support ⊆ S.coeff.support ∪ T.coeff.support := Finset.subset_union_right
  have hST : (S + T).coeff.support ⊆ S.coeff.support ∪ T.coeff.support := by
    rw [AddMonoidAlgebra.coeff_add]; exact Finsupp.support_add
  rw [Pi.add_apply, apply_eq_sum_of_subset _ hST, apply_eq_sum_of_subset _ hS,
    apply_eq_sum_of_subset _ hT, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, add_mul]

theorem apply_sub (S T : Op d) (f : Pt d → ℝ) : (S - T).apply f = S.apply f - T.apply f := by
  classical
  funext x
  have hS : S.coeff.support ⊆ S.coeff.support ∪ T.coeff.support := Finset.subset_union_left
  have hT : T.coeff.support ⊆ S.coeff.support ∪ T.coeff.support := Finset.subset_union_right
  have hST : (S - T).coeff.support ⊆ S.coeff.support ∪ T.coeff.support := by
    rw [AddMonoidAlgebra.coeff_sub]; exact Finsupp.support_sub
  rw [Pi.sub_apply, apply_eq_sum_of_subset _ hST, apply_eq_sum_of_subset _ hS,
    apply_eq_sum_of_subset _ hT, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, sub_mul]

theorem apply_smul (c : ℝ) (S : Op d) (f : Pt d → ℝ) : (c • S).apply f = c • S.apply f := by
  funext x
  have h : (c • S).coeff.support ⊆ S.coeff.support := by
    rw [AddMonoidAlgebra.coeff_smul]; exact Finsupp.support_smul
  rw [Pi.smul_apply, apply_eq_sum_of_subset _ h, apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, mul_assoc]

theorem apply_sum {α : Type*} (s : Finset α) (S : α → Op d) (f : Pt d → ℝ) :
    Op.apply (∑ a ∈ s, S a) f = ∑ a ∈ s, (S a).apply f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [apply_zero_op]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, apply_add, ih]

theorem apply_single (b : Pt d) (s : ℝ) (f : Pt d → ℝ) (x : Pt d) :
    Op.apply (AddMonoidAlgebra.single b s) f x = s * f (x + b) := by
  classical
  have h : (AddMonoidAlgebra.single b s : Op d).coeff.support ⊆ {b} := by
    rw [AddMonoidAlgebra.coeff_single]; exact Finsupp.support_single_subset
  rw [apply_eq_sum_of_subset _ h, Finset.sum_singleton, AddMonoidAlgebra.coeff_single,
    Finsupp.single_eq_same]

theorem apply_one (f : Pt d → ℝ) : (1 : Op d).apply f = f := by
  funext x
  rw [AddMonoidAlgebra.one_def, apply_single, one_mul, add_zero]

theorem apply_fadd (S : Op d) (f g : Pt d → ℝ) : S.apply (f + g) = S.apply f + S.apply g := by
  funext x
  simp only [apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem apply_fsub (S : Op d) (f g : Pt d → ℝ) : S.apply (f - g) = S.apply f - S.apply g := by
  funext x
  simp only [apply, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem apply_fsmul (S : Op d) (c : ℝ) (f : Pt d → ℝ) : S.apply (c • f) = c • S.apply f := by
  funext x
  simp only [apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

theorem apply_mul (S T : Op d) (f : Pt d → ℝ) : (S * T).apply f = S.apply (T.apply f) := by
  induction S using AddMonoidAlgebra.induction_linear with
  | zero => rw [zero_mul, apply_zero_op, apply_zero_op]
  | add S₁ S₂ h₁ h₂ => rw [add_mul, apply_add, apply_add, h₁, h₂]
  | single b s =>
    induction T using AddMonoidAlgebra.induction_linear with
    | zero => rw [mul_zero, apply_zero_op, apply_zero_fun]
    | add T₁ T₂ h₁ h₂ => rw [mul_add, apply_add, apply_add, h₁, h₂, apply_fadd]
    | single c t =>
      funext x
      rw [AddMonoidAlgebra.single_mul_single, apply_single, apply_single, apply_single, ← add_assoc,
        mul_assoc]

/-- On constants `S` acts as multiplication by `Σ_b S_b = S.symbol 0`. -/
theorem apply_const (S : Op d) (c : ℝ) (x : Pt d) : S.apply (fun _ => c) x = S.symbol 0 * c := by
  simp [apply, symbol, Finset.sum_mul]

/-- `S` commutes with translations. -/
theorem apply_shift (S : Op d) (f : Pt d → ℝ) (a x : Pt d) :
    S.apply (fun y => f (y + a)) x = S.apply f (x + a) := by
  unfold apply
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [add_right_comm]

/-- Locality: an operator supported in `Q_R` sees on `Q_n` only the values on `Q_{n+R}`. -/
theorem apply_congr (S : Op d) {R n : ℕ} (hS : S.coeff.support ⊆ cube d R) {f g : Pt d → ℝ}
    (hfg : ∀ y ∈ cube d (n + R), f y = g y) : ∀ x ∈ cube d n, S.apply f x = S.apply g x := by
  intro x hx
  unfold apply
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [hfg _ (add_mem_cube hx (hS hb))]

theorem support_mul {S T : Op d} {R R' : ℕ} (hS : S.coeff.support ⊆ cube d R)
    (hT : T.coeff.support ⊆ cube d R') : (S * T).coeff.support ⊆ cube d (R + R') := by
  classical
  intro z hz
  have := AddMonoidAlgebra.support_coeff_mul_subset S T hz
  obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp this
  exact add_mem_cube (hS hx) (hT hy)

theorem support_pow {S : Op d} {R : ℕ} (hS : S.coeff.support ⊆ cube d R) (m : ℕ) :
    (S ^ m).coeff.support ⊆ cube d (m * R) := by
  classical
  induction m with
  | zero =>
    rw [pow_zero, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single]
    refine Finsupp.support_single_subset.trans ?_
    rw [Finset.singleton_subset_iff]
    exact zero_mem_cube _
  | succ m ih =>
    rw [pow_succ, add_mul, one_mul]
    exact support_mul ih hS

theorem support_smul (c : ℝ) (S : Op d) : (c • S).coeff.support ⊆ S.coeff.support := by
  rw [AddMonoidAlgebra.coeff_smul]; exact Finsupp.support_smul

theorem csymbol_add (S T : Op d) (θ : Fin d → ℝ) :
    (S + T).csymbol θ = S.csymbol θ + T.csymbol θ := by
  classical
  have hS : S.coeff.support ⊆ S.coeff.support ∪ T.coeff.support := Finset.subset_union_left
  have hT : T.coeff.support ⊆ S.coeff.support ∪ T.coeff.support := Finset.subset_union_right
  have hST : (S + T).coeff.support ⊆ S.coeff.support ∪ T.coeff.support := by
    rw [AddMonoidAlgebra.coeff_add]; exact Finsupp.support_add
  rw [csymbol_eq_sum_of_subset _ hST, csymbol_eq_sum_of_subset _ hS,
    csymbol_eq_sum_of_subset _ hT, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Complex.ofReal_add, add_mul]

theorem csymbol_mul (S T : Op d) (θ : Fin d → ℝ) :
    (S * T).csymbol θ = S.csymbol θ * T.csymbol θ := by
  have hsingle : ∀ (b : Pt d) (s : ℝ),
      Op.csymbol (AddMonoidAlgebra.single b s) θ = (s : ℂ) * chr θ b := by
    intro b s
    classical
    have h : (AddMonoidAlgebra.single b s : Op d).coeff.support ⊆ {b} := by
      rw [AddMonoidAlgebra.coeff_single]; exact Finsupp.support_single_subset
    rw [csymbol_eq_sum_of_subset _ h, Finset.sum_singleton, AddMonoidAlgebra.coeff_single,
      Finsupp.single_eq_same]
  induction S using AddMonoidAlgebra.induction_linear with
  | zero => rw [zero_mul, csymbol_zero_op, zero_mul]
  | add S₁ S₂ h₁ h₂ => rw [add_mul, csymbol_add, csymbol_add, h₁, h₂, add_mul]
  | single b s =>
    induction T using AddMonoidAlgebra.induction_linear with
    | zero => rw [mul_zero, csymbol_zero_op, mul_zero]
    | add T₁ T₂ h₁ h₂ => rw [mul_add, csymbol_add, csymbol_add, h₁, h₂, mul_add]
    | single c t =>
      rw [AddMonoidAlgebra.single_mul_single, hsingle, hsingle, hsingle, chr_add,
        Complex.ofReal_mul]
      ring

theorem csymbol_one (θ : Fin d → ℝ) : (1 : Op d).csymbol θ = 1 := by
  classical
  have h : (1 : Op d).coeff.support ⊆ {0} := by
    rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single]
    exact Finsupp.support_single_subset
  rw [csymbol_eq_sum_of_subset _ h, Finset.sum_singleton, AddMonoidAlgebra.one_def,
    AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same, chr_zero, Complex.ofReal_one, one_mul]

theorem csymbol_smul (c : ℝ) (S : Op d) (θ : Fin d → ℝ) :
    (c • S).csymbol θ = (c : ℂ) * S.csymbol θ := by
  rw [csymbol_eq_sum_of_subset _ (support_smul c S), csymbol_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_assoc]

theorem csymbol_sub (S T : Op d) (θ : Fin d → ℝ) :
    (S - T).csymbol θ = S.csymbol θ - T.csymbol θ := by
  have h : S - T = S + (-1 : ℝ) • T := by
    rw [neg_one_smul, sub_eq_add_neg]
  rw [h, csymbol_add, csymbol_smul]
  push_cast
  ring

theorem csymbol_pow (S : Op d) (m : ℕ) (θ : Fin d → ℝ) :
    (S ^ m).csymbol θ = S.csymbol θ ^ m := by
  induction m with
  | zero => rw [pow_zero, pow_zero, csymbol_one]
  | succ m ih => rw [pow_succ, pow_succ, csymbol_mul, ih]

/-- For a symmetric operator the complex symbol is the real symbol. -/
theorem csymbol_eq_symbol {S : Op d} (hS : S.IsSymm) (θ : Fin d → ℝ) :
    S.csymbol θ = (S.symbol θ : ℂ) := by
  -- the phase of `-b` is minus the phase of `b`
  have hphase : ∀ b : Pt d, (∑ k, ((-b) k : ℝ) * θ k) = -∑ k, (b k : ℝ) * θ k := by
    intro b
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Pi.neg_apply, Int.cast_neg, neg_mul]
  -- the sine sum vanishes by pairing `b` with `-b`
  have hsin : ∑ b ∈ S.coeff.support, S.coeff b * Real.sin (∑ k, (b k : ℝ) * θ k) = 0 := by
    set I := ∑ b ∈ S.coeff.support, S.coeff b * Real.sin (∑ k, (b k : ℝ) * θ k) with hI
    have hre : I = ∑ b ∈ S.coeff.support,
        S.coeff (-b) * Real.sin (∑ k, ((-b) k : ℝ) * θ k) := by
      refine Finset.sum_equiv (Equiv.neg (Pt d)) (fun b => ?_) (fun b _ => ?_)
      · simp only [Finsupp.mem_support_iff, Equiv.neg_apply]
        rw [hS b]
      · simp only [Equiv.neg_apply, neg_neg]
    have hneg : ∑ b ∈ S.coeff.support,
        S.coeff (-b) * Real.sin (∑ k, ((-b) k : ℝ) * θ k) = -I := by
      rw [hI, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← hS b, hphase, Real.sin_neg, mul_neg]
    linarith
  rw [csymbol_eq]
  apply Complex.ext
  · rw [Complex.re_sum, Complex.ofReal_re, symbol]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [chr, mul_comm Complex.I, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  · rw [Complex.im_sum, Complex.ofReal_im, ← hsin]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [chr, mul_comm Complex.I, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

theorem symbol_smul (c : ℝ) (S : Op d) (θ : Fin d → ℝ) :
    (c • S).symbol θ = c * S.symbol θ := by
  rw [symbol_eq_sum_of_subset _ (support_smul c S), symbol, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, mul_assoc]

theorem IsSymm.smul {S : Op d} (hS : S.IsSymm) (c : ℝ) : (c • S).IsSymm := by
  intro b
  rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, Finsupp.smul_apply, hS b]

/-- `Σ_b S_b cos(b·θ) ≤ Σ_b |S_b|` (a one-sided bound; it is all the normalization needs). -/
theorem symbol_le (S : Op d) (θ : Fin d → ℝ) :
    S.symbol θ ≤ ∑ b ∈ S.coeff.support, |S.coeff b| := by
  unfold symbol
  refine Finset.sum_le_sum fun b _ => ?_
  calc S.coeff b * Real.cos (∑ k, (b k : ℝ) * θ k)
      ≤ |S.coeff b * Real.cos (∑ k, (b k : ℝ) * θ k)| := le_abs_self _
    _ = |S.coeff b| * |Real.cos (∑ k, (b k : ℝ) * θ k)| := abs_mul _ _
    _ ≤ |S.coeff b| * 1 := by
        gcongr
        exact Real.abs_cos_le_one _
    _ = |S.coeff b| := mul_one _

end StationaryHarmonic.Op
