import StationaryHarmonic.Homogenization.Analyticity
import StationaryHarmonic.PolyDeg
import StationaryHarmonic.LSA.Remez

/-!
# Section 3: products with polynomials and harmonic extension, Lemma 3.1

Paper: Section 3: (3.1), Lemma 3.1 and its proof ((3.2), the
degree bound in `s`, the `ℓ²` contraction bound, the truncated bound, the Remez step and (3.3)). The numbers in this file (Section 3, Lemma 3.1, (3.1), (3.2), (3.3)) are those of the text this proof was first written from, not of the paper.

The Chebyshev extension `W(·, n) = 𝒯_{|n|}(I + S/2) v` is `chebExt S v`; its last coordinate is
`n`. The recurrence (3.2) is stated for any `S` (Section 5 uses it "with `S` in place of `L`").

| Lean | Paper |
| --- | --- |
| `eq_3_1` | (3.1): `Sg = 0` and `deg φ ≤ k` give `S^{k+1}(φg) = 0` |
| `eq_3_1_pow` | (3.1) in the form for `S^s` (Section 1.6, third extension): `S^s g = 0` and `deg φ ≤ k` give `S^{s+k}(φg) = 0` |
| `chebExt_zero` | `W(·, 0) = v` |
| `eq_3_2` | (3.2), the Chebyshev recurrence, for any `S` |
| `chebExt_harmonic` | "Thus `W` is harmonic" (on `ℤ^{d+1}`) |
| `cheb_degree` | on `Q_N`, `𝒯_{|n|}(I + sL)v` is a polynomial in `s` of degree at most `r - 1` |
| `cheb_contraction` | for `-1/(2d) ≤ s ≤ 0`, `‖𝒯_n(I + sL)‖_{ℓ² → ℓ²} ≤ 1` (finitely supported functions) |
| `cheb_truncation` | the display `‖𝒯_{|n|}(I + sL)v‖_{L²(Q_N)} ≤ ‖v‖_{L²(Q_{2N})}` |
| `slice_bound` | the Remez step: the value at `s = 1/2` is at most `[4(d+1)]^{r-1} ‖v‖_{L²(Q_{2N})}` |
| `eq_3_3` | (3.3) |
| `lemma_3_1` | Lemma 3.1 |

Proofs. (3.1), in the form for `S^s`, is `Products.pow_apply_mul_eq_zero` (the paper's
induction: keep the term `J S g` in `S(J g) = J S g + Σ_b s_b (J(· + b) - J) T^b g`), after
showing that a polynomial of total degree at most `k` is a polynomial function of degree at most
`k`; `eq_3_1` is its case `s = 1`. For
`cheb_contraction`, the statement "the spectrum of `A = I + sL` lies in `[-1, 1]`" is used in the
form `⟨h, (I ± A) h⟩ ≥ 0` for finitely supported `h` (from `0 ≤ ⟨h, Lh⟩ ≤ 4d ⟨h, h⟩`), and
"`𝒯_n(A)` has norm at most one" follows from Pell's equation `𝒯_n² + (1 - X²) 𝒰_{n-1}² = 1`:
`2(I - 𝒯_n(A)²) = B₊(I - A)B₊ + B₋(I + A)B₋` with `B_± = (I ± A) 𝒰_{n-1}(A)` symmetric. The
values of `𝒯_{|n|}(I + sL) v` on `Q_N` depend only on `v` on `Q_{N+|n|}` (`Loc`, finite
propagation), which gives `cheb_degree` and the truncation in `cheb_truncation`. The Remez step
uses `LSA.remez` (BLMS, Lemma 2.1) on `[-1/(2d), 1/2]` with `E = [-1/(2d), 0]`, pairing with
`𝒯_{|n|}(I + L/2) v` itself on `Q_N`. Lemma 3.1 applies `lemma_2_1` in dimension `d + 1`.
Helpers are in the namespace `StationaryHarmonic.Homogenization.Products`.
-/

noncomputable section

open Finset

namespace StationaryHarmonic.Homogenization

open LSA

variable {d : ℕ}

namespace Products

/-! ### Polynomial functions on `ℤ^d` (for (3.1)) -/

theorem isPolyDeg_coord (i : Fin d) : IsPolyDeg 1 (fun x : Pt d => (x i : ℝ)) := by
  intro b x y
  show ((x + b) i : ℝ) - (x i : ℝ) = ((y + b) i : ℝ) - (y i : ℝ)
  simp only [Pi.add_apply, Int.cast_add]
  ring

theorem isPolyDeg_pow {D : ℕ} {F : Pt d → ℝ} (hF : IsPolyDeg D F) (k : ℕ) :
    IsPolyDeg (k * D) (fun x => F x ^ k) := by
  induction k with
  | zero =>
    have e : (fun x => F x ^ 0) = fun _ : Pt d => (1 : ℝ) := by funext x; simp
    rw [e, zero_mul]
    exact PolyDeg.const 0 1
  | succ k ih =>
    have e : (fun x => F x ^ (k + 1)) = (fun x => F x ^ k) * F := by
      funext x; simp [pow_succ]
    rw [e, Nat.succ_mul]
    exact IsPolyDeg.mul ih hF

theorem isPolyDeg_prod {ι : Type*} (t : Finset ι) (D : ι → ℕ) (F : ι → Pt d → ℝ)
    (hF : ∀ i ∈ t, IsPolyDeg (D i) (F i)) :
    IsPolyDeg (∑ i ∈ t, D i) (fun x => ∏ i ∈ t, F i x) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    have e : (fun x => ∏ i ∈ (∅ : Finset ι), F i x) = fun _ : Pt d => (1 : ℝ) := by
      funext x; simp
    rw [e, Finset.sum_empty]
    exact PolyDeg.const 0 1
  | insert a t ha ih =>
    have e : (fun x => ∏ i ∈ insert a t, F i x) = F a * fun x => ∏ i ∈ t, F i x := by
      funext x; simp [Finset.prod_insert ha]
    rw [e, Finset.sum_insert ha]
    exact IsPolyDeg.mul (hF a (Finset.mem_insert_self a t))
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

theorem isPolyDeg_sum {ι : Type*} (t : Finset ι) (D : ℕ) (F : ι → Pt d → ℝ)
    (hF : ∀ i ∈ t, IsPolyDeg D (F i)) : IsPolyDeg D (fun x => ∑ i ∈ t, F i x) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    have e : (fun x => ∑ i ∈ (∅ : Finset ι), F i x) = fun _ : Pt d => (0 : ℝ) := by
      funext x; simp
    rw [e]
    exact PolyDeg.const D 0
  | insert a t ha ih =>
    have e : (fun x => ∑ i ∈ insert a t, F i x) = fun x => F a x + ∑ i ∈ t, F i x := by
      funext x; simp [Finset.sum_insert ha]
    rw [e]
    exact PolyDeg.add (hF a (Finset.mem_insert_self a t))
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

/-- A polynomial of total degree at most `k` is a polynomial function of degree at most `k`. -/
theorem isPolyDeg_evalZ (φ : MvPolynomial (Fin d) ℝ) (k : ℕ) (hφ : φ.totalDegree ≤ k) :
    IsPolyDeg k (evalZ φ) := by
  have e : evalZ φ = fun x : Pt d => ∑ s ∈ φ.support, φ.coeff s * ∏ i, (x i : ℝ) ^ s i := by
    funext x; exact MvPolynomial.eval_eq' _ φ
  rw [e]
  refine isPolyDeg_sum _ _ _ fun s hs => ?_
  have hdeg : ∑ i, s i ≤ k := by
    have h := MvPolynomial.le_totalDegree hs
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
    exact h.trans hφ
  have hprod : IsPolyDeg (∑ i, s i) (fun x : Pt d => ∏ i, (x i : ℝ) ^ s i) := by
    have := isPolyDeg_prod Finset.univ (fun i => s i * 1) (fun i x => (x i : ℝ) ^ s i)
      fun i _ => isPolyDeg_pow (isPolyDeg_coord i) (s i)
    simpa only [mul_one] using this
  have := IsPolyDeg.mul (PolyDeg.const 0 (φ.coeff s)) hprod
  rw [zero_add] at this
  exact IsPolyDeg.mono this hdeg

/-! ### Sites of `ℤ^{d+1}` -/

theorem extPt_add_castSucc (x : Pt d) (n : ℤ) (i : Fin d) :
    extPt x n + unitVec (Fin.castSucc i) = extPt (x + unitVec i) n := by
  funext k
  induction k using Fin.lastCases with
  | last =>
    simp [extPt, unitVec, (Fin.castSucc_ne_last i).symm]
  | cast j =>
    simp [extPt, unitVec, Pi.single_apply, Fin.castSucc_inj]

theorem extPt_sub_castSucc (x : Pt d) (n : ℤ) (i : Fin d) :
    extPt x n - unitVec (Fin.castSucc i) = extPt (x - unitVec i) n := by
  funext k
  induction k using Fin.lastCases with
  | last =>
    simp [extPt, unitVec, (Fin.castSucc_ne_last i).symm]
  | cast j =>
    simp [extPt, unitVec, Pi.single_apply, Fin.castSucc_inj]

theorem extPt_add_last (x : Pt d) (n : ℤ) :
    extPt x n + unitVec (Fin.last d) = extPt x (n + 1) := by
  funext k
  induction k using Fin.lastCases with
  | last => simp [extPt, unitVec]
  | cast j => simp [extPt, unitVec, Fin.castSucc_ne_last]

theorem extPt_sub_last (x : Pt d) (n : ℤ) :
    extPt x n - unitVec (Fin.last d) = extPt x (n - 1) := by
  funext k
  induction k using Fin.lastCases with
  | last => simp [extPt, unitVec]
  | cast j => simp [extPt, unitVec, Fin.castSucc_ne_last]

theorem extPt_mem_cube {x : Pt d} {k : ℕ} (hx : x ∈ cube d k) {n : ℤ} (hn : |n| ≤ k) :
    extPt x n ∈ cube (d + 1) k := by
  simp only [cube, Fintype.mem_piFinset, Finset.mem_Icc] at hx ⊢
  intro j
  induction j using Fin.lastCases with
  | last => simp only [extPt, Fin.snoc_last]; exact abs_le.mp hn
  | cast i => simp only [extPt, Fin.snoc_castSucc]; exact hx i

/-- The sum over `Q_n^{d+1}` as an iterated sum over `Q_n^d` and the last coordinate. -/
theorem sum_cube_succ (n : ℕ) (F : Pt (d + 1) → ℝ) :
    ∑ y ∈ cube (d + 1) n, F y = ∑ x ∈ cube d n, ∑ k ∈ Finset.Icc (-(n : ℤ)) n, F (extPt x k) := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun y => (Fin.init y, y (Fin.last d))) (fun p => extPt p.1 p.2)
    ?_ ?_ ?_ ?_ ?_
  · intro y hy
    simp only [cube, Fintype.mem_piFinset] at hy
    simp only [Finset.mem_product, cube, Fintype.mem_piFinset]
    exact ⟨fun i => hy _, hy _⟩
  · intro p hp
    simp only [Finset.mem_product] at hp
    exact extPt_mem_cube hp.1 (abs_le.mpr (Finset.mem_Icc.mp hp.2))
  · intro y _
    exact Fin.snoc_init_self y
  · intro p _
    simp [extPt]
  · intro y _
    simp only [extPt, Fin.snoc_init_self]

theorem card_cube (d n : ℕ) : ((cube d n).card : ℝ) = (2 * (n : ℝ) + 1) ^ d := by
  rw [cube, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Int.card_Icc]
  have : ((n : ℤ) + 1 - -(n : ℤ)).toNat = 2 * n + 1 := by omega
  rw [this]
  push_cast
  ring

theorem cube_mono {a b : ℕ} (h : a ≤ b) : cube d a ⊆ cube d b := by
  intro x hx
  simp only [cube, Fintype.mem_piFinset, Finset.mem_Icc] at hx ⊢
  intro k
  have := hx k
  constructor <;> omega

theorem unitVec_mem_cube (j : Fin d) : unitVec j ∈ cube d 1 := by
  simp only [cube, Fintype.mem_piFinset, Finset.mem_Icc, unitVec]
  intro k
  by_cases hk : k = j
  · subst hk; simp
  · simp [hk]

theorem neg_unitVec_mem_cube (j : Fin d) : -unitVec j ∈ cube d 1 := by
  simp only [cube, Fintype.mem_piFinset, Finset.mem_Icc, unitVec, Pi.neg_apply]
  intro k
  by_cases hk : k = j
  · subst hk; simp
  · simp [hk]

/-! ### The operators `L` and `I + sL` -/

/-- The summand `2I - T^{e_j} - T^{-e_j}` of `L`. -/
def dirOp (j : Fin d) : Op d :=
  AddMonoidAlgebra.single 0 2 - AddMonoidAlgebra.single (unitVec j) 1 -
    AddMonoidAlgebra.single (-unitVec j) 1

theorem lapOp_eq : lapOp d = ∑ j, dirOp j := rfl

theorem dirOp_apply (j : Fin d) (h : Pt d → ℝ) (x : Pt d) :
    Op.apply (dirOp j) h x = 2 * h x - h (x + unitVec j) - h (x - unitVec j) := by
  simp only [dirOp, Op.apply_sub, Pi.sub_apply, Op.apply_single, add_zero, one_mul]
  rw [← sub_eq_add_neg]

theorem lapOp_apply' (h : Pt d → ℝ) (x : Pt d) :
    Op.apply (lapOp d) h x = ∑ j, (2 * h x - h (x + unitVec j) - h (x - unitVec j)) := by
  rw [lapOp_eq, Op.apply_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => dirOp_apply j h x

/-- Finite propagation: `B` sees on `Q_m` only the values on `Q_{m+R}`. -/
def Loc (B : Op d) (R : ℕ) : Prop :=
  ∀ (m : ℕ) (f g : Pt d → ℝ), (∀ y ∈ cube d (m + R), f y = g y) →
    ∀ x ∈ cube d m, Op.apply B f x = Op.apply B g x

theorem loc_mono {B : Op d} {R R' : ℕ} (hB : Loc B R) (h : R ≤ R') : Loc B R' :=
  fun m f g hfg => hB m f g fun y hy => hfg y (cube_mono (by omega) hy)

theorem loc_one : Loc (1 : Op d) 0 := fun m f g hfg x hx => by
  rw [Op.apply_one, Op.apply_one]
  exact hfg x (by simpa using hx)

theorem loc_add {B C : Op d} {R : ℕ} (hB : Loc B R) (hC : Loc C R) : Loc (B + C) R :=
  fun m f g hfg x hx => by
    rw [Op.apply_add, Op.apply_add, Pi.add_apply, Pi.add_apply, hB m f g hfg x hx,
      hC m f g hfg x hx]

theorem loc_smul (c : ℝ) {B : Op d} {R : ℕ} (hB : Loc B R) : Loc (c • B) R :=
  fun m f g hfg x hx => by
    rw [Op.apply_smul, Op.apply_smul, Pi.smul_apply, Pi.smul_apply, hB m f g hfg x hx]

theorem loc_sum {ι : Type*} (s : Finset ι) (B : ι → Op d) {R : ℕ} (hB : ∀ i ∈ s, Loc (B i) R) :
    Loc (∑ i ∈ s, B i) R := fun m f g hfg x hx => by
  rw [Op.apply_sum, Op.apply_sum, Finset.sum_apply, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i hi => hB i hi m f g hfg x hx

theorem loc_mul {B C : Op d} {R₁ R₂ : ℕ} (hB : Loc B R₁) (hC : Loc C R₂) :
    Loc (B * C) (R₁ + R₂) := fun m f g hfg x hx => by
  rw [Op.apply_mul, Op.apply_mul]
  exact hB m _ _ (fun y hy => hC (m + R₁) f g (fun z hz => hfg z (by rwa [← add_assoc])) y hy) x hx

theorem loc_pow {B : Op d} {R : ℕ} (hB : Loc B R) (k : ℕ) : Loc (B ^ k) (k * R) := by
  induction k with
  | zero => rw [pow_zero, zero_mul]; exact loc_one
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact loc_mul ih hB

theorem loc_lap : Loc (lapOp d) 1 := fun m f g hfg x hx => by
  rw [lapOp_apply', lapOp_apply']
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : x + unitVec j ∈ cube d (m + 1) := Op.OpAlg.add_mem_cube hx (unitVec_mem_cube j)
  have h2 : x - unitVec j ∈ cube d (m + 1) := by
    rw [sub_eq_add_neg]; exact Op.OpAlg.add_mem_cube hx (neg_unitVec_mem_cube j)
  rw [hfg x (cube_mono (by omega) hx), hfg _ h1, hfg _ h2]

theorem loc_A (s : ℝ) : Loc (1 + s • lapOp d) 1 :=
  loc_add (loc_mono loc_one (by norm_num)) (loc_smul s loc_lap)

theorem loc_aeval {A : Op d} (hA : Loc A 1) (p : Polynomial ℝ) :
    Loc (Polynomial.aeval A p) p.natDegree := by
  rw [Polynomial.aeval_eq_sum_range]
  refine loc_sum _ _ fun i hi => loc_smul _ (loc_mono (loc_pow hA i) ?_)
  rw [Finset.mem_range] at hi
  omega

/-! ### Chebyshev polynomials -/

theorem T_abs (n : ℤ) : Polynomial.Chebyshev.T ℝ |n| = Polynomial.Chebyshev.T ℝ n := by
  rcases abs_choice n with h | h <;> rw [h]
  exact Polynomial.Chebyshev.T_neg ℝ n

theorem U_pell (m : ℤ) :
    Polynomial.Chebyshev.U ℝ m ^ 2 + Polynomial.Chebyshev.U ℝ (m + 1) ^ 2 -
      2 * Polynomial.X * Polynomial.Chebyshev.U ℝ m * Polynomial.Chebyshev.U ℝ (m + 1) = 1 := by
  induction m with
  | zero => simp only [Polynomial.Chebyshev.U_zero, zero_add, Polynomial.Chebyshev.U_one]; ring
  | succ n ih =>
    have h₁ := Polynomial.Chebyshev.U_add_two ℝ n
    linear_combination (norm := ring_nf)
      (Polynomial.Chebyshev.U ℝ (2 + n) - Polynomial.Chebyshev.U ℝ n) * h₁ + ih
  | pred n ih =>
    have h₁ := Polynomial.Chebyshev.U_sub_one ℝ (-n)
    linear_combination (norm := ring_nf)
      (Polynomial.Chebyshev.U ℝ (-1 - n) - Polynomial.Chebyshev.U ℝ (1 - n)) * h₁ + ih

/-- Pell's equation `𝒯_n² + (1 - X²) 𝒰_{n-1}² = 1`. -/
theorem T_pell (n : ℤ) :
    Polynomial.Chebyshev.T ℝ n ^ 2 + (1 - Polynomial.X ^ 2) * Polynomial.Chebyshev.U ℝ (n - 1) ^ 2
      = 1 := by
  have h1 := U_pell (n - 1)
  rw [sub_add_cancel] at h1
  rw [Polynomial.Chebyshev.T_eq_U_sub_X_mul_U]
  linear_combination h1


/-! ### The pairing `⟨g, h⟩ = Σ_x g(x) h(x)` on finitely supported functions -/

/-- `f` has finite support. -/
def FS (f : Pt d → ℝ) : Prop := (Function.support f).Finite

/-- The pairing `⟨g, h⟩ = Σ_x g(x) h(x)`. -/
def ip (g h : Pt d → ℝ) : ℝ := ∑ᶠ x, g x * h x

theorem ip_comm (g h : Pt d → ℝ) : ip g h = ip h g := by
  unfold ip
  exact finsum_congr fun x => mul_comm _ _

theorem ip_eq_sum {g : Pt d → ℝ} (hg : FS g) (h : Pt d → ℝ) :
    ip g h = ∑ x ∈ hg.toFinset, g x * h x := by
  unfold ip
  refine finsum_eq_sum_of_support_subset _ fun x hx => ?_
  rw [Set.Finite.coe_toFinset]
  exact left_ne_zero_of_mul hx

theorem ip_add_right {g : Pt d → ℝ} (hg : FS g) (h₁ h₂ : Pt d → ℝ) :
    ip g (h₁ + h₂) = ip g h₁ + ip g h₂ := by
  simp only [ip_eq_sum hg, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem ip_sub_right {g : Pt d → ℝ} (hg : FS g) (h₁ h₂ : Pt d → ℝ) :
    ip g (h₁ - h₂) = ip g h₁ - ip g h₂ := by
  simp only [ip_eq_sum hg, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem ip_smul_right {g : Pt d → ℝ} (hg : FS g) (c : ℝ) (h : Pt d → ℝ) :
    ip g (c • h) = c * ip g h := by
  simp only [ip_eq_sum hg, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

theorem ip_sum_right {ι : Type*} {g : Pt d → ℝ} (hg : FS g) (t : Finset ι) (h : ι → Pt d → ℝ) :
    ip g (∑ i ∈ t, h i) = ∑ i ∈ t, ip g (h i) := by
  simp only [ip_eq_sum hg, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

theorem ip_add_left {h : Pt d → ℝ} (hh : FS h) (g₁ g₂ : Pt d → ℝ) :
    ip (g₁ + g₂) h = ip g₁ h + ip g₂ h := by
  rw [ip_comm, ip_add_right hh, ip_comm h, ip_comm h]

theorem ip_sub_left {h : Pt d → ℝ} (hh : FS h) (g₁ g₂ : Pt d → ℝ) :
    ip (g₁ - g₂) h = ip g₁ h - ip g₂ h := by
  rw [ip_comm, ip_sub_right hh, ip_comm h, ip_comm h]

theorem ip_smul_left {h : Pt d → ℝ} (hh : FS h) (c : ℝ) (g : Pt d → ℝ) :
    ip (c • g) h = c * ip g h := by
  rw [ip_comm, ip_smul_right hh, ip_comm h]

theorem ip_self_nonneg (h : Pt d → ℝ) : 0 ≤ ip h h :=
  finsum_nonneg fun _ => mul_self_nonneg _

theorem fs_add {g h : Pt d → ℝ} (hg : FS g) (hh : FS h) : FS (g + h) :=
  (hg.union hh).subset (Function.support_add _ _)

theorem fs_sub {g h : Pt d → ℝ} (hg : FS g) (hh : FS h) : FS (g - h) :=
  (hg.union hh).subset (Function.support_sub _ _)

/-- `S` maps finitely supported functions to finitely supported functions. -/
theorem fs_apply (S : Op d) {h : Pt d → ℝ} (hh : FS h) : FS (Op.apply S h) := by
  have hfin : (⋃ b ∈ (S.coeff.support : Set (Pt d)), (fun x => x + b) ⁻¹' Function.support h).Finite :=
    Set.Finite.biUnion S.coeff.support.finite_toSet fun b _ =>
      hh.preimage (add_left_injective b).injOn
  refine hfin.subset fun x hx => ?_
  rw [Function.mem_support] at hx
  obtain ⟨b, hb, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
  exact Set.mem_biUnion (Finset.mem_coe.mpr hb) (right_ne_zero_of_mul hne)

/-- `⟨g, c T^b h⟩ = ⟨c T^{-b} g, h⟩`. -/
theorem ip_single (g h : Pt d → ℝ) (b : Pt d) (c : ℝ) :
    ip g (Op.apply (AddMonoidAlgebra.single b c) h) =
      ip (Op.apply (AddMonoidAlgebra.single (-b) c) g) h := by
  unfold ip
  simp only [Op.apply_single]
  conv_rhs => rw [← finsum_comp_equiv (Equiv.addRight b)]
  refine finsum_congr fun x => ?_
  simp only [Equiv.coe_addRight, add_neg_cancel_right]
  ring

/-- `B` is symmetric for the pairing on finitely supported functions. -/
def SymOp (B : Op d) : Prop :=
  ∀ g h : Pt d → ℝ, FS g → FS h → ip g (Op.apply B h) = ip (Op.apply B g) h

/-- `B` is nonnegative for the pairing on finitely supported functions. -/
def PosOp (B : Op d) : Prop := ∀ h : Pt d → ℝ, FS h → 0 ≤ ip h (Op.apply B h)

theorem symOp_one : SymOp (1 : Op d) := fun g h _ _ => by rw [Op.apply_one, Op.apply_one]

theorem symOp_add {B C : Op d} (hB : SymOp B) (hC : SymOp C) : SymOp (B + C) :=
  fun g h hg hh => by
    rw [Op.apply_add, Op.apply_add, ip_add_right hg, ip_add_left hh, hB g h hg hh, hC g h hg hh]

theorem symOp_sub {B C : Op d} (hB : SymOp B) (hC : SymOp C) : SymOp (B - C) :=
  fun g h hg hh => by
    rw [Op.apply_sub, Op.apply_sub, ip_sub_right hg, ip_sub_left hh, hB g h hg hh, hC g h hg hh]

theorem symOp_smul (c : ℝ) {B : Op d} (hB : SymOp B) : SymOp (c • B) := fun g h hg hh => by
  rw [Op.apply_smul, Op.apply_smul, ip_smul_right hg, ip_smul_left hh, hB g h hg hh]

theorem symOp_mul {B C : Op d} (hB : SymOp B) (hC : SymOp C) : SymOp (B * C) :=
  fun g h hg hh => by
    rw [Op.apply_mul, hB g _ hg (fs_apply C hh), hC _ h (fs_apply B hg) hh, ← Op.apply_mul, mul_comm]

theorem symOp_sum {ι : Type*} (t : Finset ι) (B : ι → Op d) (hB : ∀ i ∈ t, SymOp (B i)) :
    SymOp (∑ i ∈ t, B i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    intro g h _ _
    simp only [Finset.sum_empty, Op.OpAlg.apply_zero_op]
    simp [ip]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact symOp_add (hB a (Finset.mem_insert_self a t))
      (ih fun i hi => hB i (Finset.mem_insert_of_mem hi))

theorem symOp_aeval {A : Op d} (hA : SymOp A) (p : Polynomial ℝ) :
    SymOp (Polynomial.aeval A p) := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
    exact symOp_smul a symOp_one
  | add p q hp hq => rw [map_add]; exact symOp_add hp hq
  | monomial n a h =>
    rw [pow_succ, ← mul_assoc, map_mul, Polynomial.aeval_X]
    exact symOp_mul h hA

theorem posOp_add {B C : Op d} (hB : PosOp B) (hC : PosOp C) : PosOp (B + C) := fun h hh => by
  rw [Op.apply_add, ip_add_right hh]
  exact add_nonneg (hB h hh) (hC h hh)

theorem posOp_smul {c : ℝ} (hc : 0 ≤ c) {B : Op d} (hB : PosOp B) : PosOp (c • B) :=
  fun h hh => by
    rw [Op.apply_smul, ip_smul_right hh]
    exact mul_nonneg hc (hB h hh)

/-- `C P C ≥ 0` for symmetric `C` and `P ≥ 0`. -/
theorem posOp_conj {C P : Op d} (hC : SymOp C) (hP : PosOp P) : PosOp (C * P * C) :=
  fun h hh => by
    rw [Op.apply_mul, Op.apply_mul, hC h _ hh (fs_apply P (fs_apply C hh))]
    exact hP _ (fs_apply C hh)

theorem symOp_dirOp (j : Fin d) : SymOp (dirOp j) := fun g h hg hh => by
  simp only [dirOp, Op.apply_sub, ip_sub_right hg, ip_sub_left hh, ip_single, neg_zero, neg_neg]
  ring

theorem symOp_lap : SymOp (lapOp d) := by
  rw [lapOp_eq]
  exact symOp_sum _ _ fun j _ => symOp_dirOp j

/-- `-⟨h, h⟩ ≤ ⟨h, T^{e} h⟩ ≤ ⟨h, h⟩`. -/
theorem ip_shift_bound {h : Pt d → ℝ} (hh : FS h) (b : Pt d) :
    |ip h (Op.apply (AddMonoidAlgebra.single b (1 : ℝ)) h)| ≤ ip h h := by
  set k := Op.apply (AddMonoidAlgebra.single b (1 : ℝ)) h
  have hk : FS k := fs_apply _ hh
  have hkk : ip k k = ip h h := by
    simp only [k, ip, Op.apply_single, one_mul]
    exact finsum_comp_equiv (Equiv.addRight b) (f := fun x => h x * h x)
  have h1 := ip_self_nonneg (h - k)
  have h2 := ip_self_nonneg (h + k)
  rw [ip_sub_left (fs_sub hh hk), ip_sub_right hh, ip_sub_right hk, ip_comm k h, hkk] at h1
  rw [ip_add_left (fs_add hh hk), ip_add_right hh, ip_add_right hk, ip_comm k h, hkk] at h2
  rw [abs_le]
  constructor <;> linarith

theorem dirOp_bounds {h : Pt d → ℝ} (hh : FS h) (j : Fin d) :
    0 ≤ ip h (Op.apply (dirOp j) h) ∧ ip h (Op.apply (dirOp j) h) ≤ 4 * ip h h := by
  have e : ip h (Op.apply (dirOp j) h) =
      2 * ip h h - 2 * ip h (Op.apply (AddMonoidAlgebra.single (unitVec j) 1) h) := by
    have hneg : ip h (Op.apply (AddMonoidAlgebra.single (-unitVec j) 1) h) =
        ip h (Op.apply (AddMonoidAlgebra.single (unitVec j) 1) h) := by
      rw [ip_single, neg_neg, ip_comm]
    have h2 : Op.apply (AddMonoidAlgebra.single (0 : Pt d) (2 : ℝ)) h = (2 : ℝ) • h := by
      funext x; simp [Op.apply_single]
    simp only [dirOp, Op.apply_sub, ip_sub_right hh, hneg, h2, ip_smul_right hh]
    ring
  have hb := abs_le.mp (ip_shift_bound hh (unitVec j))
  rw [e]
  constructor <;> linarith [hb.1, hb.2]

/-- `0 ≤ ⟨h, Lh⟩ ≤ 4d ⟨h, h⟩`: the symbol of `L` takes values in `[0, 4d]`. -/
theorem lap_bounds {h : Pt d → ℝ} (hh : FS h) :
    0 ≤ ip h (Op.apply (lapOp d) h) ∧ ip h (Op.apply (lapOp d) h) ≤ 4 * (d : ℝ) * ip h h := by
  rw [lapOp_eq, Op.apply_sum, ip_sum_right hh]
  constructor
  · exact Finset.sum_nonneg fun j _ => (dirOp_bounds hh j).1
  · calc ∑ j, ip h (Op.apply (dirOp j) h) ≤ ∑ _j : Fin d, 4 * ip h h :=
          Finset.sum_le_sum fun j _ => (dirOp_bounds hh j).2
      _ = 4 * (d : ℝ) * ip h h := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

theorem posOp_lap : PosOp (lapOp d) := fun _ hh => (lap_bounds hh).1

/-- `W(x, n) = 𝒯_n(I + S/2) v(x)` (with `𝒯_{|n|} = 𝒯_n`). -/
theorem chebExt_extPt (S : Op d) (v : Pt d → ℝ) (x : Pt d) (n : ℤ) :
    chebExt S v (extPt x n) =
      Op.apply (Polynomial.aeval (1 + (1 / 2 : ℝ) • S) (Polynomial.Chebyshev.T ℝ n)) v x := by
  simp only [chebExt, chebOp, extPt, Fin.init_snoc, Fin.snoc_last, T_abs]

/-- `W(x, n) = 𝒯_{|n|}(I + S/2) v(x)`. -/
theorem chebExt_extPt' (S : Op d) (v : Pt d → ℝ) (x : Pt d) (n : ℤ) :
    chebExt S v (extPt x n) = Op.apply (chebOp S (1 / 2) |n|) v x := by
  simp only [chebExt, extPt, Fin.init_snoc, Fin.snoc_last]

/-- `|n| ≤ N` gives `|n| ≤ ⌊N⌋`. -/
theorem natAbs_le_floor {n : ℤ} {N : ℝ} (hn : ((|n| : ℤ) : ℝ) ≤ N) : n.natAbs ≤ ⌊N⌋₊ := by
  apply Nat.le_floor
  rw [Nat.cast_natAbs]
  exact hn

theorem floor_add_floor_le {N : ℝ} (hN : 0 ≤ N) {c : ℝ} (hc : 2 ≤ c) :
    ⌊N⌋₊ + ⌊N⌋₊ ≤ ⌊c * N⌋₊ := by
  apply Nat.le_floor
  push_cast
  have := Nat.floor_le hN
  nlinarith

/-- `‖f‖²_{L²(Q)} ≤ Σ_x f(x)²` for finitely supported `f`. -/
theorem sum_sq_le_finsum {f : Pt d → ℝ} (hf : FS f) (Q : Finset (Pt d)) :
    ∑ x ∈ Q, f x ^ 2 ≤ ∑ᶠ x, f x ^ 2 := by
  classical
  rw [finsum_eq_sum_of_support_subset (s := Q ∪ hf.toFinset)]
  · exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
      fun x _ _ => sq_nonneg _
  · intro x hx
    rw [Finset.coe_union, Set.Finite.coe_toFinset]
    right
    rw [Function.mem_support] at hx ⊢
    exact fun h => hx (by rw [h]; ring)

/-! ### Restricting a polynomial on `ℤ^{d+1}` to `n = 0` -/

theorem totalDegree_bind₁_le {σ τ : Type*} (g : σ → MvPolynomial τ ℝ)
    (hg : ∀ i, (g i).totalDegree ≤ 1) (P : MvPolynomial σ ℝ) :
    (MvPolynomial.bind₁ g P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun s hs => ?_
  rw [MvPolynomial.bind₁_monomial]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  refine le_trans ?_ (MvPolynomial.le_totalDegree hs)
  show _ ≤ ∑ i ∈ s.support, s i
  refine Finset.sum_le_sum fun i _ => ?_
  refine (MvPolynomial.totalDegree_pow _ _).trans ?_
  calc s i * (g i).totalDegree ≤ s i * 1 := Nat.mul_le_mul_left _ (hg i)
    _ = s i := mul_one _

/-- The restriction `P(x, 0)` of a polynomial `P(x, n)` on `ℤ^{d+1}`. -/
def restrictLast (P : MvPolynomial (Fin (d + 1)) ℝ) : MvPolynomial (Fin d) ℝ :=
  MvPolynomial.bind₁ (Fin.snoc (α := fun _ => MvPolynomial (Fin d) ℝ) MvPolynomial.X 0) P

theorem totalDegree_restrictLast (P : MvPolynomial (Fin (d + 1)) ℝ) :
    (restrictLast P).totalDegree ≤ P.totalDegree := by
  refine totalDegree_bind₁_le _ (fun i => ?_) P
  induction i using Fin.lastCases with
  | last => simp
  | cast j => simp [MvPolynomial.totalDegree_X]

theorem evalZ_restrictLast (P : MvPolynomial (Fin (d + 1)) ℝ) (x : Pt d) :
    evalZ (restrictLast P) x = evalZ P (extPt x 0) := by
  unfold evalZ restrictLast
  show MvPolynomial.aeval _ (MvPolynomial.bind₁ _ P) = MvPolynomial.aeval _ P
  rw [MvPolynomial.aeval_bind₁]
  have hf : (fun i => MvPolynomial.aeval (fun i => (x i : ℝ))
      (Fin.snoc (α := fun _ => MvPolynomial (Fin d) ℝ) MvPolynomial.X 0 i)) =
      fun i => ((extPt x 0 i : ℤ) : ℝ) := by
    funext i
    induction i using Fin.lastCases with
    | last => simp [extPt]
    | cast j => simp [extPt]
  rw [hf]

/-- `S(J g) = J S g + Σ_b s_b (J(· + b) - J) T^b g`. -/
theorem apply_mul_eq (S : Op d) (J g : Pt d → ℝ) (x : Pt d) :
    S.apply (J * g) x = J x * S.apply g x +
      ∑ b ∈ S.coeff.support, S.coeff b * ((J (x + b) - J x) * g (x + b)) := by
  simp only [Op.apply, Pi.mul_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun b _ => by ring

/-- The product rule of (3.1), in the form for `S^s`: if `S^s g = 0` and `J` is a polynomial
function of total degree at most `D`, then `S^{s+D}(J g) = 0`. Retain the term `J S g` in
`S(J g) = J S g + Σ_b s_b (J(· + b) - J) T^b g` and induct on `D`, then on `s`. -/
theorem pow_apply_mul_eq_zero (S : Op d) (D : ℕ) :
    ∀ (s : ℕ) {J g : Pt d → ℝ}, IsPolyDeg D J → (S ^ s).apply g = 0 →
      (S ^ (s + D)).apply (J * g) = 0 := by
  induction D with
  | zero =>
    intro s
    induction s with
    | zero =>
      intro J g _ hg
      rw [pow_zero, Op.apply_one] at hg
      rw [hg, mul_zero, add_zero, pow_zero, Op.apply_one]
    | succ s ih =>
      intro J g hJ hg
      have e : S.apply (J * g) = J * S.apply g := by
        funext x
        rw [apply_mul_eq, Pi.mul_apply]
        have : ∑ b ∈ S.coeff.support, S.coeff b * ((J (x + b) - J x) * g (x + b)) = 0 :=
          Finset.sum_eq_zero fun b _ => by rw [hJ (x + b) x, sub_self, zero_mul, mul_zero]
        rw [this, add_zero]
      rw [add_zero, pow_succ, Op.apply_mul, e]
      have h := ih hJ (by rw [← Op.apply_mul, ← pow_succ]; exact hg)
      rwa [add_zero] at h
  | succ D ihD =>
    intro s
    induction s with
    | zero =>
      intro J g _ hg
      rw [pow_zero, Op.apply_one] at hg
      rw [hg, mul_zero]
      funext x
      simp [Op.apply]
    | succ s ih =>
      intro J g hJ hg
      have e : S.apply (J * g) = J * S.apply g + fun x => ∑ b ∈ S.coeff.support,
          S.coeff b * ((fun y => J (y + b) - J y) * fun y => g (y + b)) x := by
        funext x
        rw [apply_mul_eq]
        rfl
      rw [show s + 1 + (D + 1) = s + (D + 1) + 1 by ring, pow_succ, Op.apply_mul, e,
        Op.apply_fadd]
      have h1 : (S ^ (s + (D + 1))).apply (J * S.apply g) = 0 :=
        ih hJ (by rw [← Op.apply_mul, ← pow_succ]; exact hg)
      have h2 : (S ^ (s + (D + 1))).apply (fun x => ∑ b ∈ S.coeff.support,
          S.coeff b * ((fun y => J (y + b) - J y) * fun y => g (y + b)) x) = 0 := by
        funext y
        rw [PolyDeg.apply_lincomb, Pi.zero_apply]
        refine Finset.sum_eq_zero fun b _ => ?_
        have h := ihD (s + 1) (hJ b) (PolyDeg.apply_shift_eq_zero (S ^ (s + 1)) hg b)
        rw [show s + 1 + D = s + (D + 1) by ring] at h
        rw [h, Pi.zero_apply, mul_zero]
      rw [h1, h2, add_zero]

/-- A polynomial of degree at most `k` in each variable has total degree at most `dk`. -/
theorem totalDegree_le_of_degreeOf_le {k : ℕ} (F : MvPolynomial (Fin d) ℝ)
    (hF : ∀ i, F.degreeOf i ≤ k) : F.totalDegree ≤ d * k := by
  refine Finset.sup_le fun m hm => ?_
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  calc ∑ i, m i ≤ ∑ _i : Fin d, k :=
        Finset.sum_le_sum fun i _ => (MvPolynomial.monomial_le_degreeOf i hm).trans (hF i)
    _ = d * k := by simp

end Products

open Products

/-- (3.1) in the form for `S^s` (Section 1.6, third extension): if `S^s g = 0` and `φ` is a polynomial of total degree at
most `k`, then `S^{s+k}(φ g) = 0`. -/
theorem eq_3_1_pow (S : Op d) (s k : ℕ) {g : Pt d → ℝ}
    (hg : ∀ x, (S ^ s).apply g x = 0) (φ : MvPolynomial (Fin d) ℝ) (hφ : φ.totalDegree ≤ k) :
    ∀ x, (S ^ (s + k)).apply (fun y => evalZ φ y * g y) x = 0 :=
  congrFun (pow_apply_mul_eq_zero S k s (isPolyDeg_evalZ φ k hφ) (funext hg))

/-- **(3.1).** If `S g = 0` and `φ` is a polynomial of total degree at most `k`, then
`S^{k+1}(φ g) = 0`. -/
theorem eq_3_1 (S : Op d) {g : Pt d → ℝ} (hg : ∀ x, S.apply g x = 0) (φ : MvPolynomial (Fin d) ℝ)
    (k : ℕ) (hφ : φ.totalDegree ≤ k) :
    ∀ x, (S ^ (k + 1)).apply (fun y => evalZ φ y * g y) x = 0 := by
  rw [add_comm k 1]
  exact eq_3_1_pow S 1 k (by simpa only [pow_one] using hg) φ hφ

/-- `W(·, 0) = v`. -/
theorem chebExt_zero (S : Op d) (v : Pt d → ℝ) (x : Pt d) : chebExt S v (extPt x 0) = v x := by
  rw [chebExt_extPt, Polynomial.Chebyshev.T_zero, map_one, Op.apply_one]

/-- **(3.2)**, the Chebyshev recurrence, for any `S` (Lemma 3.1 with `S = L`; Section 5 with `S`
in place of `L`): `W(·, n+1) + W(·, n-1) - 2W(·, n) = S W(·, n)` for every `n ∈ ℤ`. -/
theorem eq_3_2 (S : Op d) (v : Pt d → ℝ) (x : Pt d) (n : ℤ) :
    chebExt S v (extPt x (n + 1)) + chebExt S v (extPt x (n - 1)) - 2 * chebExt S v (extPt x n) =
      S.apply (fun y => chebExt S v (extPt y n)) x := by
  simp only [chebExt_extPt]
  have key : Polynomial.aeval (1 + (1 / 2 : ℝ) • S) (Polynomial.Chebyshev.T ℝ (n + 1)) =
      (1 + (1 / 2 : ℝ) • S) * Polynomial.aeval (1 + (1 / 2 : ℝ) • S) (Polynomial.Chebyshev.T ℝ n) +
        (1 + (1 / 2 : ℝ) • S) * Polynomial.aeval (1 + (1 / 2 : ℝ) • S) (Polynomial.Chebyshev.T ℝ n) -
        Polynomial.aeval (1 + (1 / 2 : ℝ) • S) (Polynomial.Chebyshev.T ℝ (n - 1)) := by
    rw [Polynomial.Chebyshev.T_add_one, map_sub, map_mul, map_mul, Polynomial.aeval_X, map_ofNat,
      two_mul, add_mul]
  rw [key]
  simp only [Op.apply_sub, Op.apply_add, Op.apply_mul, Pi.sub_apply, Pi.add_apply, Op.apply_one,
    Op.apply_smul, Pi.smul_apply, smul_eq_mul]
  ring

/-- "Thus `W` is harmonic": the extension `W(·, n) = 𝒯_{|n|}(I + L/2) v` is harmonic on `ℤ^{d+1}`. -/
theorem chebExt_harmonic (v : Pt d → ℝ) (y : Pt (d + 1)) :
    discreteLaplacian (chebExt (lapOp d) v) y = 0 := by
  obtain ⟨x, n, rfl⟩ : ∃ x n, y = extPt x n :=
    ⟨Fin.init y, y (Fin.last d), (Fin.snoc_init_self y).symm⟩
  unfold discreteLaplacian
  rw [Fin.sum_univ_castSucc]
  simp only [extPt_add_castSucc, extPt_sub_castSucc, extPt_add_last, extPt_sub_last]
  have h32 := eq_3_2 (lapOp d) v x n
  have hL := lapOp_apply' (fun y => chebExt (lapOp d) v (extPt y n)) x
  have hsum : ∑ i : Fin d, ((chebExt (lapOp d) v (extPt (x + unitVec i) n) -
      chebExt (lapOp d) v (extPt x n)) + (chebExt (lapOp d) v (extPt (x - unitVec i) n) -
      chebExt (lapOp d) v (extPt x n))) =
      -(lapOp d).apply (fun y => chebExt (lapOp d) v (extPt y n)) x := by
    rw [hL, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsum]
  have : -(lapOp d).apply (fun y => chebExt (lapOp d) v (extPt y n)) x +
      ((chebExt (lapOp d) v (extPt x (n + 1)) - chebExt (lapOp d) v (extPt x n)) +
        (chebExt (lapOp d) v (extPt x (n - 1)) - chebExt (lapOp d) v (extPt x n))) = 0 := by
    linarith
  rw [this, mul_zero]

/-- Proof of Lemma 3.1: for `|n| ≤ N` and `L^r v = 0` in `Q_{3N}`, on `Q_N` the function
`𝒯_{|n|}(I + sL) v` is a polynomial in `s` of degree at most `r - 1`. -/
theorem cheb_degree (N : ℝ) (n : ℤ) (hn : ((|n| : ℤ) : ℝ) ≤ N) (r : ℕ) (hr : 1 ≤ r)
    (v : Pt d → ℝ) (hv : ∀ x ∈ cube d ⌊3 * N⌋₊, ((lapOp d) ^ r).apply v x = 0) :
    ∀ x ∈ cube d ⌊N⌋₊, ∃ p : Polynomial ℝ, p.natDegree ≤ r - 1 ∧
      ∀ s : ℝ, (chebOp (lapOp d) s |n|).apply v x = p.eval s := by
  intro x hx
  have hN0 : 0 ≤ N := le_trans (by positivity) hn
  have hnM : n.natAbs ≤ ⌊N⌋₊ := natAbs_le_floor hn
  have hMM : ⌊N⌋₊ + ⌊N⌋₊ ≤ ⌊3 * N⌋₊ := floor_add_floor_le hN0 (by norm_num)
  -- `𝒯_{|n|}(1 + sY) = Q(sY)` with `Q = 𝒯_{|n|}(1 + X)` of degree at most `|n| ≤ ⌊N⌋`
  set Q : Polynomial ℝ := (Polynomial.Chebyshev.T ℝ |n|).comp (1 + Polynomial.X) with hQ
  have hQdeg : Q.natDegree < ⌊N⌋₊ + 1 := by
    have h1 : (1 + Polynomial.X : Polynomial ℝ).natDegree = 1 := by
      rw [add_comm, ← Polynomial.C_1, Polynomial.natDegree_X_add_C]
    have h2 : Q.natDegree ≤ (Polynomial.Chebyshev.T ℝ |n|).natDegree *
        (1 + Polynomial.X : Polynomial ℝ).natDegree := Polynomial.natDegree_comp_le
    rw [h1, mul_one, Polynomial.Chebyshev.natDegree_T, Int.natAbs_abs] at h2
    omega
  have hval : ∀ s : ℝ, (chebOp (lapOp d) s |n|).apply v x =
      ∑ a ∈ Finset.range (⌊N⌋₊ + 1), Q.coeff a * ((lapOp d) ^ a).apply v x * s ^ a := by
    intro s
    have e : chebOp (lapOp d) s |n| = Polynomial.aeval (s • lapOp d) Q := by
      rw [hQ, Polynomial.aeval_comp, map_add, map_one, Polynomial.aeval_X]
      rfl
    rw [e, Polynomial.aeval_eq_sum_range' hQdeg, Op.apply_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [smul_pow, Op.apply_smul, Op.apply_smul]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  -- for `r ≤ a ≤ ⌊N⌋`, `L^a v = L^{a-r}(L^r v)` vanishes on `Q_N`
  have hzero : ∀ a, a ≤ ⌊N⌋₊ → r ≤ a → ((lapOp d) ^ a).apply v x = 0 := by
    intro a ha hra
    rw [show (lapOp d) ^ a = (lapOp d) ^ (a - r) * (lapOp d) ^ r by
      rw [← pow_add, Nat.sub_add_cancel hra], Op.apply_mul,
      loc_pow loc_lap (a - r) ⌊N⌋₊ _ 0 (fun y hy => hv y (cube_mono (by omega) hy)) x hx,
      Op.OpAlg.apply_zero_fun]
    rfl
  refine ⟨∑ a ∈ (Finset.range (⌊N⌋₊ + 1)).filter (· < r),
    Polynomial.C (Q.coeff a * ((lapOp d) ^ a).apply v x) * Polynomial.X ^ a, ?_, ?_⟩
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

/-- Proof of Lemma 3.1: for `-1/(2d) ≤ s ≤ 0` the spectrum of `I + sL` on `ℓ²(ℤ^d)` lies in
`[-1, 1]`, so `𝒯_n(I + sL)` has norm at most one: `‖𝒯_n(I + sL) f‖_{ℓ²} ≤ ‖f‖_{ℓ²}` for finitely
supported `f`. -/
theorem cheb_contraction (hd : 1 ≤ d) (s : ℝ) (hs : -(1 / (2 * (d : ℝ))) ≤ s) (hs0 : s ≤ 0)
    (n : ℤ) (f : Pt d → ℝ) (hf : (Function.support f).Finite) :
    ∑ᶠ x, ((chebOp (lapOp d) s n).apply f x) ^ 2 ≤ ∑ᶠ x, f x ^ 2 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  set A : Op d := 1 + s • lapOp d with hAdef
  have hA : SymOp A := symOp_add symOp_one (symOp_smul s symOp_lap)
  -- `I - A = -sL ≥ 0`
  have hP1 : PosOp (1 - A) := by
    have e : (1 : Op d) - A = (-s) • lapOp d := by rw [hAdef, sub_add_cancel_left, neg_smul]
    rw [e]
    exact posOp_smul (neg_nonneg.mpr hs0) posOp_lap
  -- `I + A = 2I + sL ≥ 0`, since `⟨h, Lh⟩ ≤ 4d ⟨h, h⟩` and `s ≥ -1/(2d)`
  have hP2 : PosOp (1 + A) := by
    intro h hh
    rw [hAdef, Op.apply_add, Op.apply_add, Op.apply_one, Op.apply_smul, ip_add_right hh,
      ip_add_right hh, ip_smul_right hh]
    obtain ⟨hL0, hL1⟩ := lap_bounds hh
    have hH := ip_self_nonneg h
    have h4d : 0 ≤ s * (4 * d) + 2 := by
      have e : -(1 / (2 * (d : ℝ))) * (4 * d) = -2 := by field_simp; ring
      nlinarith
    nlinarith [mul_nonneg_of_nonpos_of_nonpos hs0 (sub_nonpos.mpr hL1), mul_nonneg h4d hH]
  set Tn : Op d := Polynomial.aeval A (Polynomial.Chebyshev.T ℝ n) with hTn
  set V : Op d := Polynomial.aeval A (Polynomial.Chebyshev.U ℝ (n - 1)) with hV
  have hpell : Tn ^ 2 + (1 - A ^ 2) * V ^ 2 = 1 := by
    have := congrArg (Polynomial.aeval A) (T_pell n)
    simpa only [map_add, map_mul, map_pow, map_sub, map_one, Polynomial.aeval_X] using this
  -- `2(I - 𝒯_n(A)²) = [(I + A)V](I - A)[(I + A)V] + [(I - A)V](I + A)[(I - A)V]`
  have hkey : 2 * (1 - Tn * Tn) = (1 + A) * V * (1 - A) * ((1 + A) * V) +
      (1 - A) * V * (1 + A) * ((1 - A) * V) := by
    linear_combination (-2 : Op d) * hpell
  have hpos : PosOp (2 * (1 - Tn * Tn)) := by
    rw [hkey]
    exact posOp_add (posOp_conj (symOp_mul (symOp_add symOp_one hA) (symOp_aeval hA _)) hP1)
      (posOp_conj (symOp_mul (symOp_sub symOp_one hA) (symOp_aeval hA _)) hP2)
  have hT : SymOp Tn := symOp_aeval hA _
  have h1 := hpos f hf
  rw [two_mul, Op.apply_add, ip_add_right hf, Op.apply_sub, Op.apply_one, Op.apply_mul,
    ip_sub_right hf, hT f _ hf (fs_apply _ hf)] at h1
  have h2 : ip (Op.apply Tn f) (Op.apply Tn f) ≤ ip f f := by linarith
  have e : chebOp (lapOp d) s n = Tn := rfl
  rw [e]
  simpa only [ip, sq] using h2

/-- Proof of Lemma 3.1, the display: for `|n| ≤ N` and `-1/(2d) ≤ s ≤ 0`,
`‖𝒯_{|n|}(I + sL) v‖_{L²(Q_N)} ≤ ‖v‖_{L²(Q_{2N})}` (values on `Q_N` use only `v` on `Q_{2N}`). -/
theorem cheb_truncation (hd : 1 ≤ d) (N : ℝ) (n : ℤ) (hn : ((|n| : ℤ) : ℝ) ≤ N) (s : ℝ)
    (hs : -(1 / (2 * (d : ℝ))) ≤ s) (hs0 : s ≤ 0) (v : Pt d → ℝ) :
    l2Norm (cube d ⌊N⌋₊) ((chebOp (lapOp d) s |n|).apply v) ≤ l2Norm (cube d ⌊2 * N⌋₊) v := by
  classical
  have hN0 : 0 ≤ N := le_trans (by positivity) hn
  have hnM : n.natAbs ≤ ⌊N⌋₊ := natAbs_le_floor hn
  have hMM : ⌊N⌋₊ + ⌊N⌋₊ ≤ ⌊2 * N⌋₊ := floor_add_floor_le hN0 le_rfl
  -- truncate `v` to `Q_{2N}`
  set v' : Pt d → ℝ := fun x => if x ∈ cube d ⌊2 * N⌋₊ then v x else 0 with hv'
  have hv'fs : FS v' := (cube d ⌊2 * N⌋₊).finite_toSet.subset fun x hx => by
    by_contra h
    exact hx (if_neg h)
  have hloc : Loc (chebOp (lapOp d) s |n|) n.natAbs := by
    have := loc_aeval (loc_A (d := d) s) (Polynomial.Chebyshev.T ℝ |n|)
    rwa [Polynomial.Chebyshev.natDegree_T, Int.natAbs_abs] at this
  have hagree : ∀ x ∈ cube d ⌊N⌋₊,
      (chebOp (lapOp d) s |n|).apply v x = (chebOp (lapOp d) s |n|).apply v' x :=
    hloc ⌊N⌋₊ v v' fun y hy => (if_pos (cube_mono (by omega) hy)).symm
  have hc := cheb_contraction hd s hs hs0 |n| v' hv'fs
  unfold l2Norm
  apply Real.sqrt_le_sqrt
  calc ∑ x ∈ cube d ⌊N⌋₊, (chebOp (lapOp d) s |n|).apply v x ^ 2
      = ∑ x ∈ cube d ⌊N⌋₊, (chebOp (lapOp d) s |n|).apply v' x ^ 2 :=
        Finset.sum_congr rfl fun x hx => by rw [hagree x hx]
    _ ≤ ∑ᶠ x, (chebOp (lapOp d) s |n|).apply v' x ^ 2 := sum_sq_le_finsum (fs_apply _ hv'fs) _
    _ ≤ ∑ᶠ x, v' x ^ 2 := hc
    _ = ∑ x ∈ cube d ⌊2 * N⌋₊, v x ^ 2 := by
        rw [finsum_eq_sum_of_support_subset (s := cube d ⌊2 * N⌋₊)]
        · exact Finset.sum_congr rfl fun x hx => by simp only [hv', if_pos hx]
        · intro x hx
          by_contra h
          rw [Finset.mem_coe] at h
          apply hx
          simp only [hv', if_neg h]
          ring

/-- Proof of Lemma 3.1, the Remez step (BLMS, Lemma 2.1, on `[-1/(2d), 1/2]` with the bound on
`[-1/(2d), 0]`): for `|n| ≤ N` and `L^r v = 0` in `Q_{3N}`,
`‖𝒯_{|n|}(I + L/2) v‖_{L²(Q_N)} ≤ [4(d+1)]^{r-1} ‖v‖_{L²(Q_{2N})}`. -/
theorem slice_bound (hd : 1 ≤ d) (N : ℝ) (n : ℤ) (hn : ((|n| : ℤ) : ℝ) ≤ N) (r : ℕ) (hr : 1 ≤ r)
    (v : Pt d → ℝ) (hv : ∀ x ∈ cube d ⌊3 * N⌋₊, ((lapOp d) ^ r).apply v x = 0) :
    l2Norm (cube d ⌊N⌋₊) ((chebOp (lapOp d) (1 / 2) |n|).apply v) ≤
      (4 * ((d : ℝ) + 1)) ^ (r - 1) * l2Norm (cube d ⌊2 * N⌋₊) v := by
  classical
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  set Q := cube d ⌊N⌋₊ with hQ
  set g : Pt d → ℝ := (chebOp (lapOp d) (1 / 2) |n|).apply v with hg
  -- on `Q_N`, `s ↦ 𝒯_{|n|}(I + sL) v(x)` is a polynomial of degree at most `r - 1`
  have hP : ∀ x, ∃ p : Polynomial ℝ, p.natDegree ≤ r - 1 ∧
      (x ∈ Q → ∀ s : ℝ, (chebOp (lapOp d) s |n|).apply v x = p.eval s) := by
    intro x
    by_cases hx : x ∈ Q
    · obtain ⟨p, hp, hps⟩ := cheb_degree N n hn r hr v hv x hx
      exact ⟨p, hp, fun _ => hps⟩
    · exact ⟨0, by simp, fun h => absurd h hx⟩
  choose P hPdeg hPeval using hP
  -- pair with `g` itself
  set φ : Polynomial ℝ := ∑ x ∈ Q, Polynomial.C (g x) * P x with hφ
  have hφdeg : φ.natDegree ≤ r - 1 :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun x _ =>
      (Polynomial.natDegree_C_mul_le _ _).trans (hPdeg x)
  have hφeval : ∀ s : ℝ, φ.eval s = ∑ x ∈ Q, g x * (chebOp (lapOp d) s |n|).apply v x := by
    intro s
    simp only [hφ, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
    exact Finset.sum_congr rfl fun x hx => by rw [hPeval x hx s]
  set X := l2Norm Q g with hX
  set Y := l2Norm (cube d ⌊2 * N⌋₊) v with hY
  have hX0 : 0 ≤ X := Real.sqrt_nonneg _
  have hY0 : 0 ≤ Y := Real.sqrt_nonneg _
  -- the bound on `[-1/(2d), 0]`, by Cauchy–Schwarz and the truncated bound
  have hE : ∀ s ∈ Set.Icc (-(1 / (2 * (d : ℝ)))) 0, |φ.eval s| ≤ X * Y := by
    intro s hs
    rw [hφeval]
    have hCS : ∀ (f₁ f₂ : Pt d → ℝ), ∑ x ∈ Q, f₁ x * f₂ x ≤ l2Norm Q f₁ * l2Norm Q f₂ :=
      fun f₁ f₂ => Real.sum_mul_le_sqrt_mul_sqrt Q f₁ f₂
    have hT := cheb_truncation hd N n hn s hs.1 hs.2 v
    have h1 := hCS g ((chebOp (lapOp d) s |n|).apply v)
    have h2 := hCS (fun x => -g x) ((chebOp (lapOp d) s |n|).apply v)
    have hneg : l2Norm Q (fun x => -g x) = X := by simp only [l2Norm, neg_sq, hX]
    rw [hneg] at h2
    simp only [neg_mul, Finset.sum_neg_distrib] at h2
    have h3 : X * l2Norm Q ((chebOp (lapOp d) s |n|).apply v) ≤ X * Y :=
      mul_le_mul_of_nonneg_left hT hX0
    rw [abs_le]
    constructor <;> linarith
  -- the Remez inequality on `[-1/(2d), 1/2]` with `E = [-1/(2d), 0]`
  have hEsub : Set.Icc (-(1 / (2 * (d : ℝ)))) 0 ⊆ Set.Icc (-(1 / (2 * (d : ℝ)))) (1 / 2) :=
    Set.Icc_subset_Icc le_rfl (by norm_num)
  have hε : 0 < 1 / (2 * (d : ℝ)) := by positivity
  have hvol : (MeasureTheory.volume (Set.Icc (-(1 / (2 * (d : ℝ)))) 0)).toReal = 1 / (2 * d) := by
    rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
    ring
  have hpos : 0 < MeasureTheory.volume (Set.Icc (-(1 / (2 * (d : ℝ)))) 0) := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_pos.mpr (by linarith)
  have hhalf : (1 / 2 : ℝ) ∈ Set.Icc (-(1 / (2 * (d : ℝ)))) (1 / 2) := ⟨by linarith, le_rfl⟩
  have hrem := LSA.remez φ hφdeg _ hEsub measurableSet_Icc hpos hE (1 / 2) hhalf
  have hK : 4 * (1 / 2 - -(1 / (2 * (d : ℝ)))) / (1 / (2 * (d : ℝ))) = 4 * ((d : ℝ) + 1) := by
    field_simp
    ring
  rw [hvol, hK, hφeval] at hrem
  -- `φ(1/2) = ‖g‖²_{L²(Q_N)}`
  have hX2 : ∑ x ∈ Q, g x * (chebOp (lapOp d) (1 / 2) |n|).apply v x = X ^ 2 := by
    rw [hX, l2Norm, Real.sq_sqrt (Finset.sum_nonneg fun x _ => sq_nonneg _)]
    exact Finset.sum_congr rfl fun x _ => by rw [hg, sq]
  rw [hX2, abs_of_nonneg (sq_nonneg _)] at hrem
  have hKpos : 0 ≤ (4 * ((d : ℝ) + 1)) ^ (r - 1) := by positivity
  rcases hX0.eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · nlinarith

/-- **(3.3).** For some `K = K(d) ≥ 1`, if `L^r v = 0` in `Q_{3N}^d` (`r ≥ 1`), then
`‖W‖_{L̲²(Q_N^{d+1})} ≤ K^r ‖v‖_{L^∞(Q_{3N}^d)}`. -/
theorem eq_3_3 (hd : 1 ≤ d) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ N : ℝ, 0 ≤ N → ∀ r : ℕ, 1 ≤ r → ∀ v : Pt d → ℝ,
      (∀ x ∈ cube d ⌊3 * N⌋₊, ((lapOp d) ^ r).apply v x = 0) →
      avgL2 (cube (d + 1) ⌊N⌋₊) (chebExt (lapOp d) v) ≤ K ^ r * linfNorm (cube d ⌊3 * N⌋₊) v := by
  set K₀ : ℝ := 4 * ((d : ℝ) + 1) with hK₀
  have hK₀1 : 1 ≤ K₀ := by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  have h3 : (1 : ℝ) ≤ 3 ^ d := one_le_pow₀ (by norm_num)
  refine ⟨3 ^ d * K₀, by nlinarith, ?_⟩
  intro N hN r hr v hv
  set m := ⌊N⌋₊ with hm
  set M := linfNorm (cube d ⌊3 * N⌋₊) v with hMdef
  have hM0 : 0 ≤ M := NNReal.coe_nonneg _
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
  set C2 : ℝ := ((cube d ⌊2 * N⌋₊).card : ℝ) with hC2def
  have hsub : cube d ⌊2 * N⌋₊ ⊆ cube d ⌊3 * N⌋₊ := cube_mono (Nat.floor_le_floor (by linarith))
  -- each slice, by `slice_bound`
  have hslice : ∀ k ∈ Finset.Icc (-(m : ℤ)) m,
      ∑ x ∈ cube d m, chebExt (lapOp d) v (extPt x k) ^ 2 ≤ (K₀ ^ (r - 1)) ^ 2 * (C2 * M ^ 2) := by
    intro k hk
    have hkN : ((|k| : ℤ) : ℝ) ≤ N := by
      have h1 : |k| ≤ (m : ℤ) := abs_le.mpr (Finset.mem_Icc.mp hk)
      have h2 : ((m : ℤ) : ℝ) ≤ N := by
        rw [Int.cast_natCast]; exact Nat.floor_le hN
      calc ((|k| : ℤ) : ℝ) ≤ ((m : ℤ) : ℝ) := by exact_mod_cast h1
        _ ≤ N := h2
    have hb := slice_bound hd N k hkN r hr v hv
    have hl2 : l2Norm (cube d m) ((chebOp (lapOp d) (1 / 2) |k|).apply v) ^ 2 =
        ∑ x ∈ cube d m, chebExt (lapOp d) v (extPt x k) ^ 2 := by
      rw [l2Norm, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      exact Finset.sum_congr rfl fun x _ => by rw [chebExt_extPt']
    have hY : l2Norm (cube d ⌊2 * N⌋₊) v ^ 2 ≤ C2 * M ^ 2 := by
      rw [l2Norm, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      calc ∑ x ∈ cube d ⌊2 * N⌋₊, v x ^ 2 ≤ ∑ _x ∈ cube d ⌊2 * N⌋₊, M ^ 2 :=
            Finset.sum_le_sum fun x hx => hvM x (hsub hx)
        _ = C2 * M ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    rw [← hl2]
    calc l2Norm (cube d m) ((chebOp (lapOp d) (1 / 2) |k|).apply v) ^ 2
        ≤ ((4 * ((d : ℝ) + 1)) ^ (r - 1) * l2Norm (cube d ⌊2 * N⌋₊) v) ^ 2 :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) hb 2
      _ = (K₀ ^ (r - 1)) ^ 2 * l2Norm (cube d ⌊2 * N⌋₊) v ^ 2 := by rw [hK₀]; ring
      _ ≤ (K₀ ^ (r - 1)) ^ 2 * (C2 * M ^ 2) := mul_le_mul_of_nonneg_left hY (sq_nonneg _)
  -- sum over the `2m + 1` slices
  have hsum : ∑ y ∈ cube (d + 1) m, chebExt (lapOp d) v y ^ 2 ≤
      (2 * (m : ℝ) + 1) * ((K₀ ^ (r - 1)) ^ 2 * (C2 * M ^ 2)) := by
    rw [sum_cube_succ, Finset.sum_comm]
    calc _ ≤ ∑ _k ∈ Finset.Icc (-(m : ℤ)) m, (K₀ ^ (r - 1)) ^ 2 * (C2 * M ^ 2) :=
          Finset.sum_le_sum hslice
      _ = _ := by
        rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
        have : ((m : ℤ) + 1 - -(m : ℤ)).toNat = 2 * m + 1 := by omega
        rw [this]
        push_cast
        ring
  -- `|Q_{2N}^d| ≤ 3^d |Q_N^d|`
  have hC1 : ((cube (d + 1) m).card : ℝ) = (2 * (m : ℝ) + 1) ^ (d + 1) := card_cube (d + 1) m
  have hC2 : C2 ≤ 3 ^ d * (2 * (m : ℝ) + 1) ^ d := by
    rw [hC2def, card_cube]
    have hfl : ⌊2 * N⌋₊ ≤ 2 * m + 1 := by
      have h1 := Nat.lt_floor_add_one N
      have h2 : ⌊2 * N⌋₊ < 2 * m + 2 := by
        rw [Nat.floor_lt (by linarith)]
        push_cast
        linarith
      omega
    have : 2 * (⌊2 * N⌋₊ : ℝ) + 1 ≤ 3 * (2 * (m : ℝ) + 1) := by
      have : (⌊2 * N⌋₊ : ℝ) ≤ 2 * m + 1 := by exact_mod_cast hfl
      linarith
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) this d
  have ha : 0 < 2 * (m : ℝ) + 1 := by positivity
  have hfin : 3 ^ d * (K₀ ^ (r - 1)) ^ 2 * M ^ 2 ≤ ((3 ^ d * K₀) ^ r * M) ^ 2 := by
    have e : ((3 ^ d * K₀) ^ r * M) ^ 2 = (((3 : ℝ) ^ d) ^ r) ^ 2 * (K₀ ^ r) ^ 2 * M ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow]
    rw [e]
    have h3r : (3 : ℝ) ^ d ≤ (((3 : ℝ) ^ d) ^ r) ^ 2 :=
      calc (3 : ℝ) ^ d ≤ ((3 : ℝ) ^ d) ^ r := le_self_pow₀ h3 (by omega)
        _ ≤ (((3 : ℝ) ^ d) ^ r) ^ 2 := le_self_pow₀ (one_le_pow₀ h3) (by norm_num)
    have hKr : (K₀ ^ (r - 1)) ^ 2 ≤ (K₀ ^ r) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ hK₀1 (by omega)) 2
    exact mul_le_mul_of_nonneg_right (mul_le_mul h3r hKr (sq_nonneg _) (by positivity))
      (sq_nonneg M)
  have hmain : ((cube (d + 1) m).card : ℝ)⁻¹ * ∑ y ∈ cube (d + 1) m, chebExt (lapOp d) v y ^ 2 ≤
      ((3 ^ d * K₀) ^ r * M) ^ 2 := by
    rw [hC1]
    calc ((2 * (m : ℝ) + 1) ^ (d + 1))⁻¹ * ∑ y ∈ cube (d + 1) m, chebExt (lapOp d) v y ^ 2
        ≤ ((2 * (m : ℝ) + 1) ^ (d + 1))⁻¹ *
            ((2 * (m : ℝ) + 1) * ((K₀ ^ (r - 1)) ^ 2 * (C2 * M ^ 2))) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ ≤ ((2 * (m : ℝ) + 1) ^ (d + 1))⁻¹ *
            ((2 * (m : ℝ) + 1) * ((K₀ ^ (r - 1)) ^ 2 * ((3 ^ d * (2 * (m : ℝ) + 1) ^ d) * M ^ 2))) := by
          gcongr
      _ = 3 ^ d * (K₀ ^ (r - 1)) ^ 2 * M ^ 2 := by
          rw [pow_succ]
          field_simp
      _ ≤ ((3 ^ d * K₀) ^ r * M) ^ 2 := hfin
  unfold avgL2
  calc Real.sqrt (((cube (d + 1) m).card : ℝ)⁻¹ *
        ∑ y ∈ cube (d + 1) m, chebExt (lapOp d) v y ^ 2)
      ≤ Real.sqrt (((3 ^ d * K₀) ^ r * M) ^ 2) := Real.sqrt_le_sqrt hmain
    _ = (3 ^ d * K₀) ^ r * M := Real.sqrt_sq (by positivity)

/-- **Lemma 3.1.** For every `α ∈ (0, 1)` there is `ρ = ρ(d, α) > 0` with the following property.
Let `N` be sufficiently large, let `m` and `r` be integers with `1 ≤ m ≤ ρN` and `1 ≤ r ≤ m + 1`,
and let `v : ℤ^d → ℝ` satisfy `L^r v = 0` in `Q_{3N}`. There is a real polynomial `P` of total
degree at most `m` such that `‖v - P‖_{L^∞(Q_{ρN})} ≤ α^m ‖v‖_{L^∞(Q_{3N})}`.
(The body after `∃ ρ > 0, ∃ N₀` is `PolyApprox (lapOp d) α ρ N₀`.) -/
theorem lemma_3_1 (hd : 1 ≤ d) :
    ∀ α : ℝ, 0 < α → α < 1 → ∃ ρ : ℝ, 0 < ρ ∧ ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
      ∀ m r : ℕ, 1 ≤ m → (m : ℝ) ≤ ρ * N → 1 ≤ r → r ≤ m + 1 →
      ∀ v : Pt d → ℝ, (∀ x ∈ cube d ⌊3 * N⌋₊, ((lapOp d) ^ r).apply v x = 0) →
        ∃ P : MvPolynomial (Fin d) ℝ, P.totalDegree ≤ m ∧
          ∀ x ∈ cube d ⌊ρ * N⌋₊, |v x - evalZ P x| ≤ α ^ m * linfNorm (cube d ⌊3 * N⌋₊) v := by
  intro α hα0 hα1
  obtain ⟨K, hK1, hK⟩ := eq_3_3 hd
  have hK0 : 0 < K := by linarith
  have hαK : α / K ^ 2 < 1 := by
    have : α / K ^ 2 ≤ α := div_le_self hα0.le (one_le_pow₀ hK1)
    linarith
  -- Lemma 2.1 in dimension `d + 1` with `R = N/3` and `α/K²` in place of `α`
  obtain ⟨c, hc, R₀, hR⟩ := lemma_2_1 (d := d + 1) (by omega) (α / K ^ 2) (by positivity) hαK
  refine ⟨c / 3, by positivity, max (3 * R₀) 0, ?_⟩
  intro N hN m r hm hmN hr hrm v hv
  have hN0 : 0 ≤ N := le_trans (le_max_right _ _) hN
  have hR₀ : R₀ ≤ N / 3 := by
    have := le_trans (le_max_left _ _) hN
    linarith
  have hmc : (m : ℝ) ≤ c * (N / 3) := by
    have e : c / 3 * N = c * (N / 3) := by ring
    rw [← e]; exact hmN
  obtain ⟨P, hPdeg, hPerr⟩ := hR (N / 3) hR₀ m hm hmc (chebExt (lapOp d) v)
    (fun y _ => chebExt_harmonic v y)
  refine ⟨restrictLast P, (totalDegree_restrictLast P).trans hPdeg, ?_⟩
  intro x hx
  have hx' : extPt x 0 ∈ cube (d + 1) ⌊c * (N / 3)⌋₊ := by
    have e : c / 3 * N = c * (N / 3) := by ring
    rw [e] at hx
    exact extPt_mem_cube hx (by simp)
  have h1 := hPerr _ hx'
  rw [chebExt_zero, show 3 * (N / 3) = N by ring] at h1
  rw [evalZ_restrictLast]
  have h2 := hK N hN0 r hr v hv
  set M := linfNorm (cube d ⌊3 * N⌋₊) v
  have hM0 : 0 ≤ M := NNReal.coe_nonneg _
  -- `(α/K²)^m K^r ≤ α^m`, since `r ≤ m + 1 ≤ 2m`
  have hpow : (α / K ^ 2) ^ m * K ^ r ≤ α ^ m := by
    rw [div_pow, ← pow_mul]
    have hKr : K ^ r ≤ K ^ (2 * m) := pow_le_pow_right₀ hK1 (by omega)
    have hpos : 0 < K ^ (2 * m) := by positivity
    calc α ^ m / K ^ (2 * m) * K ^ r ≤ α ^ m / K ^ (2 * m) * K ^ (2 * m) :=
          mul_le_mul_of_nonneg_left hKr (by positivity)
      _ = α ^ m := by field_simp
  calc |v x - evalZ P (extPt x 0)|
      ≤ (α / K ^ 2) ^ m * avgL2 (cube (d + 1) ⌊N⌋₊) (chebExt (lapOp d) v) := h1
    _ ≤ (α / K ^ 2) ^ m * (K ^ r * M) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (α / K ^ 2) ^ m * K ^ r * M := by ring
    _ ≤ α ^ m * M := mul_le_mul_of_nonneg_right hpow hM0

end StationaryHarmonic.Homogenization
