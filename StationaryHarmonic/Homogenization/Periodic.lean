import StationaryHarmonic.Homogenization.ThomeeWestergren
import StationaryHarmonic.Homogenization.Lattice
import StationaryHarmonic.Determinant
import StationaryHarmonic.LSA.Quotient

/-!
# Section 5: periodic networks; Theorem 1.3 and Corollary 1.4

Paper: Section 1.2 (Theorem 1.3, Corollary 1.4) and Section 5
(Lemma 5.1, the proofs of Theorem 1.3 and Corollary 1.4). The numbers in this file (Section 5, Lemma 5.1) are those of the text this proof was first written from, not of the paper.

A periodic network is a `Network d ι` (`StationaryHarmonic/Defs.lean`): vertices `(x, i) = τ_x o_i`,
conductances `c i k b` between `(x, i)` and `(x + b, k)`. Its harmonic functions are those with
`Network.normLap u = 0` (the paper's `Δ`), the matrix `H` is `Network.L` and `S = det H` is
`Network.D`. The vertex `o` of Theorem 1.3 is `(o.1, o.2)` and `τ_x o = (o.1 + x, o.2)`.

| Lean | Paper |
| --- | --- |
| `lemma_5_1` | Lemma 5.1 |
| `symbolBound_lift_add` | `S + L₁` on `ℤ^{d+1}`: symmetric, `(S + L₁)1 = 0`, quadratic term `q(θ) + η²` |
| `interior_periodic` | the two displayed interior estimates for `𝒮 = S` and `𝒮 = S + L₁` (Thomée–Westergren) |
| `cheb_S_harmonic` | "the recurrence (3.2) with `S` in place of `L` gives `(S + L₁)W = 0`" |
| `cheb_contraction_S` | on `[-(1 + ‖σ_S‖_∞)⁻¹, 0]` the spectrum of `I + sS` lies in `[-1, 1]` |
| `extension_bound_S` | the display `‖W‖_{L̲²(Q_R^{d+1})} ≤ C(S)^r ‖v‖_{L^∞(Q_{3N}^d)}`, `R = N/(2a+2)` |
| `lemma_3_1_S` | "we obtain Lemma 3.1 for `S` with `ρ = ρ(S, α) > 0`" |
| `theorem_1_3` | **Theorem 1.3**, for the edges in one direction `e_j`; the paper's form, for all the edges of `Q_{ρN}`, is `theorem_1_3_edges` (`Homogenization/Edges.lean`) |
| `corollary_1_4` | **Corollary 1.4** |

## Proofs

Helpers are in the namespace `PeriodicAux`.

* Lemma 5.1. `Lz_eq` writes `H(z) = A^* A` (the Hermitian form
  `a^* H(z) a = ½ Σ c((0,i),(b,i')) |a_i - z^b a_{i'}|²`, `quad_eq`). Telescoping `z^x a_i` along a
  path and Cauchy–Schwarz (`path_bound`, `edge_bound`, `uniform_paths`) give
  `|1 - z_j|² |a|² ≤ C a^* H(z) a` (the bound on the least eigenvalue) and, along paths from `(0, i)`
  to `(0, k)`, `|a_i - a_k|² ≤ C a^* H(z) a`. The latter bounds the form below by `|a|²/C` on the
  vectors with `Σ a_i = 0`, for every `z`: a quantitative form of "at `z = 1` the kernel consists of
  the constant vectors, and by continuity and compactness the other eigenvalues are bounded below".
  `det_lower` then takes the product of the eigenvalues (`symbol_bound`).
* `cheb_contraction_S`: the discrete Fourier transform on the torus `ℤ^d / (4N + 1)ℤ^d` (`parseval`,
  `fcoef_apply`) turns `𝒯_n(I + sS)` into multiplication by `𝒯_n(1 + s σ_S) ∈ [-1, 1]`
  (`l2_contraction`).
* `extension_bound_S`: `slice_bound_S` is one slice (the expansion `𝒯_n(I + sS) = Σ_j c_j s^j S^j`,
  the range bound, truncation, and the Remez inequality `LSA.remez` on `[-(1 + ‖σ_S‖_∞)⁻¹, 1/2]`);
  `sum_cube_succ` averages over the slices.
* `lemma_3_1_S`: `lemma_2_1_tw` for `S + L₁` at scale `R/3`, restricted to `n = 0` by the
  substitution `restrictSubst`.
-/

noncomputable section

open Finset MeasureTheory

namespace StationaryHarmonic.Homogenization

open LSA

variable {d : ℕ}

namespace PeriodicAux

open Matrix

/-! ### Linear algebra: a lower bound for the determinant -/

theorem star_dot_self_re {n : Type*} [Fintype n] (a : n → ℂ) :
    (star a ⬝ᵥ a).re = ∑ i, ‖a i‖ ^ 2 := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul']
  norm_cast

/-- A Hermitian matrix whose quadratic form is at least `μ |a|²`, and at least `δ |a|²` on the
vectors with `Σ a_i = 0`, has determinant at least `μ δ^{ℓ-1}`: at most one eigenvalue lies
below `δ`, and all lie above `μ`. -/
theorem det_lower {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) (hM : M.IsHermitian)
    {μ δ : ℝ} (hμ : 0 ≤ μ) (hδ : 0 ≤ δ)
    (h1 : ∀ a : n → ℂ, μ * ∑ i, ‖a i‖ ^ 2 ≤ (star a ⬝ᵥ (M *ᵥ a)).re)
    (h2 : ∀ a : n → ℂ, ∑ i, a i = 0 → δ * ∑ i, ‖a i‖ ^ 2 ≤ (star a ⬝ᵥ (M *ᵥ a)).re)
    (k0 : n) : μ * δ ^ (Fintype.card n - 1) ≤ M.det.re := by
  set lam := hM.eigenvalues with hlam
  set v : n → n → ℂ := fun k => ⇑(hM.eigenvectorBasis k) with hv
  have hon : ∀ k k', star (v k) ⬝ᵥ v k' = if k = k' then 1 else 0 := by
    intro k k'
    rw [dotProduct_comm]
    have := orthonormal_iff_ite.mp hM.eigenvectorBasis.orthonormal k k'
    rw [EuclideanSpace.inner_eq_star_dotProduct] at this
    exact this
  have hMv : ∀ k, M *ᵥ v k = (lam k : ℂ) • v k := by
    intro k
    rw [hv, hM.mulVec_eigenvectorBasis k]
    funext i
    simp [Complex.real_smul, hlam]
  -- the quadratic form of `s v_k + t v_k'`
  have hquad : ∀ k k' (s t : ℂ), k ≠ k' →
      star (s • v k + t • v k') ⬝ᵥ (M *ᵥ (s • v k + t • v k')) =
        star s * s * lam k + star t * t * lam k' ∧
      star (s • v k + t • v k') ⬝ᵥ (s • v k + t • v k') = star s * s + star t * t := by
    intro k k' s t hkk'
    have hkk : star (v k) ⬝ᵥ v k = 1 := by rw [hon]; simp
    have hk'k' : star (v k') ⬝ᵥ v k' = 1 := by rw [hon]; simp
    have hkk2 : star (v k) ⬝ᵥ v k' = 0 := by rw [hon]; simp [hkk']
    have hk'k : star (v k') ⬝ᵥ v k = 0 := by rw [hon]; simp [Ne.symm hkk']
    simp only [mulVec_add, mulVec_smul, hMv, star_add, star_smul, add_dotProduct,
      dotProduct_add, smul_dotProduct, dotProduct_smul, hkk, hk'k', hkk2, hk'k, smul_eq_mul]
    constructor <;> ring
  have hge : ∀ k, μ ≤ lam k := by
    intro k
    have h := h1 (v k)
    have hkk : star (v k) ⬝ᵥ v k = 1 := by rw [hon]; simp
    rw [← star_dot_self_re, hkk, hMv, dotProduct_smul, hkk] at h
    simpa using h
  -- at most one eigenvalue below `δ`
  have hone : ∀ k k', k ≠ k' → lam k < δ → lam k' < δ → False := by
    intro k k' hkk' hk hk'
    set α := ∑ i, v k i
    set β := ∑ i, v k' i
    obtain ⟨s, t, hst, hsum⟩ : ∃ s t : ℂ, (s ≠ 0 ∨ t ≠ 0) ∧ s * α + t * β = 0 := by
      by_cases hα : α = 0
      · exact ⟨1, 0, Or.inl one_ne_zero, by simp [hα]⟩
      · exact ⟨β, -α, Or.inr (neg_ne_zero.mpr hα), by ring⟩
    have hsum' : ∑ i, (s • v k + t • v k') i = 0 := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum]
      exact hsum
    have h := h2 _ hsum'
    obtain ⟨hq, hn⟩ := hquad k k' s t hkk'
    rw [← star_dot_self_re, hn, hq] at h
    have es : (star s * s).re = ‖s‖ ^ 2 := by
      rw [Complex.star_def, Complex.conj_mul']; norm_cast
    have et : (star t * t).re = ‖t‖ ^ 2 := by
      rw [Complex.star_def, Complex.conj_mul']; norm_cast
    have es' : (star s * s * (lam k : ℂ)).re = ‖s‖ ^ 2 * lam k := by
      rw [Complex.re_mul_ofReal, es]
    have et' : (star t * t * (lam k' : ℂ)).re = ‖t‖ ^ 2 * lam k' := by
      rw [Complex.re_mul_ofReal, et]
    rw [Complex.add_re, Complex.add_re, es, et, es', et'] at h
    have hpos : 0 < ‖s‖ ^ 2 + ‖t‖ ^ 2 := by
      rcases hst with hs | ht
      · have := norm_pos_iff.mpr hs; positivity
      · have := norm_pos_iff.mpr ht; positivity
    have : ‖s‖ ^ 2 * lam k + ‖t‖ ^ 2 * lam k' < δ * (‖s‖ ^ 2 + ‖t‖ ^ 2) := by
      rcases hst with hs | ht
      · have h0 : 0 < ‖s‖ ^ 2 := by have := norm_pos_iff.mpr hs; positivity
        nlinarith [sq_nonneg ‖t‖]
      · have h0 : 0 < ‖t‖ ^ 2 := by have := norm_pos_iff.mpr ht; positivity
        nlinarith [sq_nonneg ‖s‖]
    linarith
  -- the product of the eigenvalues
  have hdet : M.det.re = ∏ k, lam k := by
    have : M.det = ((∏ k, lam k : ℝ) : ℂ) := by
      rw [hM.det_eq_prod_eigenvalues]; push_cast; rfl
    rw [this, Complex.ofReal_re]
  rw [hdet]
  have key : ∀ k1, (∀ k, k ≠ k1 → δ ≤ lam k) → μ * δ ^ (Fintype.card n - 1) ≤ ∏ k, lam k := by
    intro k1 hk1
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k1)]
    have hcard : (Finset.univ.erase k1).card = Fintype.card n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    have hprod : δ ^ (Fintype.card n - 1) ≤ ∏ k ∈ Finset.univ.erase k1, lam k := by
      rw [← hcard, ← Finset.prod_const]
      exact Finset.prod_le_prod (fun _ _ => hδ) fun k hk => hk1 k (Finset.ne_of_mem_erase hk)
    exact mul_le_mul (hge k1) hprod (by positivity) (hμ.trans (hge k1))
  by_cases hex : ∃ k1, lam k1 < δ
  · obtain ⟨k1, hk1⟩ := hex
    refine key k1 fun k hk => ?_
    by_contra hlt
    exact hone k k1 hk (not_le.mp hlt) hk1
  · push Not at hex
    exact key k0 fun k _ => hex k

/-! ### The Hermitian form `a^* H(z) a` (proof of Lemma 5.1) -/

section HermitianForm

open Network Network.DetAux

variable {ι : Type} [Fintype ι] [DecidableEq ι] (G : Network d ι)

theorem ez_add (θ : Fin d → ℝ) (a b : Pt d) : ez θ (a + b) = ez θ a * ez θ b := by
  simp only [ez, Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib,
    Complex.ofReal_add, mul_add, Complex.exp_add]

theorem ez_neg (θ : Fin d → ℝ) (b : Pt d) : ez θ (-b) = star (ez θ b) := by
  simp only [ez, Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib,
    Complex.ofReal_neg]
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp [Complex.conj_ofReal]

theorem star_ez_mul_ez (θ : Fin d → ℝ) (b : Pt d) : star (ez θ b) * ez θ b = 1 := by
  rw [← ez_neg, ← ez_add, neg_add_cancel, ez_zero]

theorem norm_ez (θ : Fin d → ℝ) (b : Pt d) : ‖ez θ b‖ = 1 := by
  rw [ez, mul_comm, Complex.norm_exp_ofReal_mul_I]

theorem ez_unitVec (θ : Fin d → ℝ) (k : Fin d) :
    ez θ (unitVec k) = Complex.exp ((θ k : ℂ) * Complex.I) := by
  rw [mul_comm]
  simp [ez, unitVec, Pi.single_apply]

omit [DecidableEq ι] in
/-- Edge reversal: `Σ_{i,j,b} c_ij(b) g(j,i,-b) = Σ_{i,j,b} c_ij(b) g(i,j,b)`. -/
theorem sum_edge_rev (g : ι → ι → Pt d → ℂ) :
    ∑ i, ∑ j, ∑ b ∈ cube d G.R, (G.c i j b : ℂ) * g j i (-b) =
      ∑ i, ∑ j, ∑ b ∈ cube d G.R, (G.c i j b : ℂ) * g i j b := by
  have h1 : ∀ i j, ∑ b ∈ cube d G.R, (G.c i j b : ℂ) * g j i (-b) =
      ∑ b ∈ cube d G.R, (G.c j i b : ℂ) * g j i b := by
    intro i j
    rw [← sum_cube_neg G.R (fun b => (G.c j i b : ℂ) * g j i b)]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [G.symm i j b]
  simp only [h1]
  exact Finset.sum_comm

/-- The weighted incidence matrix of the Hermitian form: row `(i, j, b)` is
`√(c_ij(b)/2) (e_i - z^b e_j)`. -/
def incA (θ : Fin d → ℝ) : Matrix (ι × ι × {b // b ∈ cube d G.R}) ι ℂ := fun e k =>
  ((Real.sqrt (G.c e.1 e.2.1 e.2.2 / 2) : ℝ) : ℂ) *
    ((if e.1 = k then 1 else 0) - ez θ e.2.2 * (if e.2.1 = k then 1 else 0))

/-- The quadratic summand. -/
def qSummand (θ : Fin d → ℝ) (k l i j : ι) (b : Pt d) : ℂ :=
  (if i = k then 1 else 0) * (if i = l then 1 else 0) -
    ez θ b * (if i = k then 1 else 0) * (if j = l then 1 else 0)

omit [Fintype ι] in
theorem star_incA_mul_incA (θ : Fin d → ℝ) (e : ι × ι × {b // b ∈ cube d G.R}) (k l : ι) :
    star (incA G θ e k) * incA G θ e l =
      ((G.c e.1 e.2.1 e.2.2 : ℂ) / 2) *
        (qSummand θ k l e.1 e.2.1 e.2.2 + qSummand θ k l e.2.1 e.1 (-e.2.2)) := by
  obtain ⟨i, j, b, hb⟩ := e
  have hδ : ∀ i k : ι, star (if i = k then (1 : ℂ) else 0) = if i = k then 1 else 0 := by
    intro i k; split_ifs <;> simp
  have hs : ((Real.sqrt (G.c i j b / 2) : ℝ) : ℂ) * ((Real.sqrt (G.c i j b / 2) : ℝ) : ℂ) =
      (G.c i j b : ℂ) / 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (div_nonneg (G.nonneg i j b) zero_le_two)]
    push_cast; ring
  have hz := star_ez_mul_ez θ b
  simp only [incA, qSummand, star_mul', star_sub, Complex.star_def, Complex.conj_ofReal, ez_neg]
  simp only [← Complex.star_def, hδ]
  set s : ℂ := ((Real.sqrt (G.c i j b / 2) : ℝ) : ℂ)
  set z := ez θ b
  set δik : ℂ := if i = k then 1 else 0
  set δil : ℂ := if i = l then 1 else 0
  set δjk : ℂ := if j = k then 1 else 0
  set δjl : ℂ := if j = l then 1 else 0
  calc s * (δik - star z * δjk) * (s * (δil - z * δjl))
      = (s * s) * (δik * δil - z * δik * δjl + (δjk * δjl - star z * δjk * δil)
          + (star z * z - 1) * δjk * δjl) := by ring
    _ = _ := by rw [hs, hz]; ring

theorem Lz_apply (θ : Fin d → ℝ) (i j : ι) : Lz G θ i j =
    (if i = j then ((∑ j', ∑ b ∈ cube d G.R, G.c i j' b : ℝ) : ℂ) else 0) -
      ∑ b ∈ cube d G.R, (G.c i j b : ℂ) * ez θ b := rfl

theorem sum_qSummand (θ : Fin d → ℝ) (k l : ι) :
    ∑ i, ∑ j, ∑ b ∈ cube d G.R, (G.c i j b : ℂ) * qSummand θ k l i j b = Lz G θ k l := by
  have h1 : ∀ i, i ≠ k → ∑ j, ∑ b ∈ cube d G.R, (G.c i j b : ℂ) * qSummand θ k l i j b = 0 := by
    intro i hi
    simp [qSummand, hi]
  rw [Fintype.sum_eq_single k h1]
  rw [Lz_apply]
  simp only [qSummand, if_true, one_mul, mul_one, mul_sub, Finset.sum_sub_distrib]
  congr 1
  · by_cases hkl : k = l
    · subst hkl; simp
    · simp [hkl]
  · rw [Fintype.sum_eq_single l (fun j hj => by simp [hj])]
    simp only [if_true, mul_one]

/-- The Hermitian form: `H(z) = A^* A` with the weighted incidence matrix `A`. -/
theorem Lz_eq (θ : Fin d → ℝ) : Lz G θ = (incA G θ).conjTranspose * incA G θ := by
  ext k l
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, star_incA_mul_incA]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  have hsplit : ∀ i j, ∑ b : {b // b ∈ cube d G.R},
      (G.c i j b : ℂ) / 2 * (qSummand θ k l i j b + qSummand θ k l j i (-b)) =
      (∑ b ∈ cube d G.R, (G.c i j b : ℂ) * qSummand θ k l i j b +
        ∑ b ∈ cube d G.R, (G.c i j b : ℂ) * qSummand θ k l j i (-b)) / 2 := by
    intro i j
    rw [Finset.sum_coe_sort (cube d G.R)
      (fun b => (G.c i j b : ℂ) / 2 * (qSummand θ k l i j b + qSummand θ k l j i (-b)))]
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun b _ => by ring
  simp only [hsplit]
  simp only [← Finset.sum_div, Finset.sum_add_distrib]
  rw [sum_edge_rev G (fun i j b => qSummand θ k l i j b), sum_qSummand]
  ring

theorem incA_mulVec (θ : Fin d → ℝ) (v : ι → ℂ) (e : ι × ι × {b // b ∈ cube d G.R}) :
    Matrix.mulVec (incA G θ) v e =
      ((Real.sqrt (G.c e.1 e.2.1 e.2.2 / 2) : ℝ) : ℂ) * (v e.1 - ez θ e.2.2 * v e.2.1) := by
  simp only [Matrix.mulVec, dotProduct, incA, mul_assoc, sub_mul, ite_mul, one_mul, zero_mul]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp

/-- The Hermitian form `a^* H(z) a = ½ Σ_{i,i',b} c((0,i),(b,i')) |a_i - z^b a_{i'}|²`. -/
def qf (θ : Fin d → ℝ) (a : ι → ℂ) : ℝ :=
  ∑ e : ι × ι × {b // b ∈ cube d G.R}, G.c e.1 e.2.1 e.2.2 / 2 * ‖a e.1 - ez θ e.2.2 * a e.2.1‖ ^ 2

omit [DecidableEq ι] in
theorem qf_nonneg (θ : Fin d → ℝ) (a : ι → ℂ) : 0 ≤ qf G θ a :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (div_nonneg (G.nonneg _ _ _) zero_le_two) (sq_nonneg _)

theorem quad_eq (θ : Fin d → ℝ) (a : ι → ℂ) :
    star a ⬝ᵥ (Lz G θ *ᵥ a) = (qf G θ a : ℂ) := by
  rw [Lz_eq, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
  simp only [dotProduct, Pi.star_apply, qf, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Complex.star_def, Complex.conj_mul', incA_mulVec, norm_mul, ← Complex.ofReal_pow]
  congr 1
  rw [mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (div_nonneg (G.nonneg _ _ _) zero_le_two)]

theorem Lz_isHermitian (θ : Fin d → ℝ) : (Lz G θ).IsHermitian := by
  rw [Lz_eq]
  exact Matrix.isHermitian_conjTranspose_mul_self _

theorem quad_re (θ : Fin d → ℝ) (a : ι → ℂ) : (star a ⬝ᵥ (Lz G θ *ᵥ a)).re = qf G θ a := by
  rw [quad_eq, Complex.ofReal_re]

omit [Fintype ι] [DecidableEq ι] in
/-- Telescoping along a path: a path of `n` steps gives `‖F w - F u‖ ≤ n K` when each step changes
`F` by at most `K`. -/
theorem path_bound {α : Type*} {r : α → α → Prop} {u w : α} (h : Relation.ReflTransGen r u w) :
    ∃ n : ℕ, ∀ (F : α → ℂ) (K : ℝ), (∀ x y, r x y → ‖F y - F x‖ ≤ K) → ‖F w - F u‖ ≤ n * K := by
  induction h with
  | refl => exact ⟨0, fun F K _ => by simp⟩
  | tail _ hbc ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨n + 1, fun F K hK => ?_⟩
    calc ‖F _ - F u‖ = ‖(F _ - F _) + (F _ - F u)‖ := by ring_nf
      _ ≤ ‖F _ - F _‖ + ‖F _ - F u‖ := norm_add_le _ _
      _ ≤ K + n * K := add_le_add (hK _ _ hbc) (hn F K hK)
      _ = ((n + 1 : ℕ) : ℝ) * K := by push_cast; ring

omit [DecidableEq ι] in
/-- A positive lower bound for the positive conductances. -/
theorem exists_cmin : ∃ cmin : ℝ, 0 < cmin ∧ ∀ i k b, 0 < G.c i k b → cmin ≤ G.c i k b := by
  classical
  set T := ((Finset.univ : Finset (ι × ι)) ×ˢ cube d G.R).filter
    fun e => 0 < G.c e.1.1 e.1.2 e.2
  by_cases hT : T.Nonempty
  · obtain ⟨e₀, he₀, hmin⟩ := T.exists_min_image (fun e => G.c e.1.1 e.1.2 e.2) hT
    refine ⟨G.c e₀.1.1 e₀.1.2 e₀.2, (Finset.mem_filter.mp he₀).2, fun i k b hb => ?_⟩
    refine hmin ((i, k), b) ?_
    simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
    exact ⟨G.finiteRange i k b hb.ne', hb⟩
  · refine ⟨1, one_pos, fun i k b hb => ?_⟩
    exfalso
    apply hT
    refine ⟨((i, k), b), ?_⟩
    simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
    exact ⟨G.finiteRange i k b hb.ne', hb⟩

omit [DecidableEq ι] in
/-- One step of a path: with `F(x, i) = z^x a_i`, an edge `u ~ w` gives
`|F(w) - F(u)|² ≤ 2 a^* H(z) a / c_min`. -/
theorem edge_bound (θ : Fin d → ℝ) (a : ι → ℂ) {cmin : ℝ} (hcmin : 0 < cmin)
    (hc : ∀ i k b, 0 < G.c i k b → cmin ≤ G.c i k b) (u w : Pt d × ι) (huw : G.Adj u w) :
    ‖ez θ w.1 * a w.2 - ez θ u.1 * a u.2‖ ≤ Real.sqrt (2 * qf G θ a / cmin) := by
  set b := w.1 - u.1
  have hb : b ∈ cube d G.R := G.finiteRange _ _ _ huw.ne'
  have hw : w.1 = u.1 + b := by simp [b]
  have hnorm : ‖ez θ w.1 * a w.2 - ez θ u.1 * a u.2‖ = ‖a u.2 - ez θ b * a w.2‖ := by
    rw [hw, ez_add, mul_assoc, ← mul_sub, norm_mul, norm_ez, one_mul, norm_sub_rev]
  rw [hnorm]
  apply Real.le_sqrt_of_sq_le
  have hterm : G.c u.2 w.2 b / 2 * ‖a u.2 - ez θ b * a w.2‖ ^ 2 ≤ qf G θ a := by
    have := Finset.single_le_sum (f := fun e : ι × ι × {b // b ∈ cube d G.R} =>
        G.c e.1 e.2.1 e.2.2 / 2 * ‖a e.1 - ez θ e.2.2 * a e.2.1‖ ^ 2)
      (fun e _ => mul_nonneg (div_nonneg (G.nonneg _ _ _) zero_le_two) (sq_nonneg _))
      (Finset.mem_univ (u.2, w.2, ⟨b, hb⟩))
    exact this
  have hcm := hc _ _ _ huw
  have hq := qf_nonneg G θ a
  rw [le_div_iff₀ hcmin]
  have : cmin * ‖a u.2 - ez θ b * a w.2‖ ^ 2 ≤ G.c u.2 w.2 b * ‖a u.2 - ez θ b * a w.2‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hcm (sq_nonneg _)
  nlinarith

/-! ### Paths and Cauchy–Schwarz: the symbol bound (proof of Lemma 5.1) -/

omit [DecidableEq ι] in
/-- Paths from `(0, i)` to `(e_j, i)` and from `(0, i)` to `(0, k)`, of length at most `N`. -/
theorem uniform_paths (hG : G.Connected) :
    ∃ N : ℕ, ∀ (F : Pt d × ι → ℂ) (K : ℝ), 0 ≤ K → (∀ x y, G.Adj x y → ‖F y - F x‖ ≤ K) →
      (∀ i j, ‖F (unitVec j, i) - F (0, i)‖ ≤ N * K) ∧ ∀ i k, ‖F (0, k) - F (0, i)‖ ≤ N * K := by
  classical
  let pr : ι × (Fin d ⊕ ι) → (Pt d × ι) × (Pt d × ι) := fun x =>
    match x.2 with
    | Sum.inl j => ((0, x.1), (unitVec j, x.1))
    | Sum.inr k => ((0, x.1), (0, k))
  have h : ∀ x, ∃ n : ℕ, ∀ (F : Pt d × ι → ℂ) (K : ℝ), (∀ x y, G.Adj x y → ‖F y - F x‖ ≤ K) →
      ‖F (pr x).2 - F (pr x).1‖ ≤ n * K := fun x => path_bound (hG _ _)
  choose n hn using h
  refine ⟨Finset.univ.sup n, fun F K hK hstep => ⟨fun i j => ?_, fun i k => ?_⟩⟩
  · have h1 := hn (i, Sum.inl j) F K hstep
    have h2 : (n (i, Sum.inl j) : ℝ) ≤ Finset.univ.sup n := by
      exact_mod_cast Finset.le_sup (f := n) (Finset.mem_univ _)
    exact h1.trans (mul_le_mul_of_nonneg_right h2 hK)
  · have h1 := hn (i, Sum.inr k) F K hstep
    have h2 : (n (i, Sum.inr k) : ℝ) ≤ Finset.univ.sup n := by
      exact_mod_cast Finset.le_sup (f := n) (Finset.mem_univ _)
    exact h1.trans (mul_le_mul_of_nonneg_right h2 hK)

/-- The symbol bound of Lemma 5.1: `σ_S(z) ≥ c max_j |1 - z_j|²`. -/
theorem symbol_bound [Nonempty ι] (hG : G.Connected) : ∃ c : ℝ, 0 < c ∧ SymbolBound G.D c := by
  obtain ⟨N, hN⟩ := uniform_paths G hG
  obtain ⟨cmin, hcmin, hc⟩ := exists_cmin G
  set ℓ := Fintype.card ι with hℓ
  have hℓpos : (0 : ℝ) < ℓ := by exact_mod_cast Fintype.card_pos
  set C : ℝ := ℓ * (((N : ℝ) + 1) ^ 2 * 2 / cmin) with hC
  have hCpos : 0 < C := by positivity
  refine ⟨(1 / C) * (1 / C) ^ (ℓ - 1), by positivity, fun θ j => ?_⟩
  have hsym : G.D.symbol θ = (Lz G θ).det.re := by
    have h := Op.csymbol_eq_symbol (G.D_isSymm) θ
    rw [csymbol_D] at h
    rw [h, Complex.ofReal_re]
  rw [hsym]
  set z := ‖1 - Complex.exp ((θ j : ℂ) * Complex.I)‖ ^ 2 with hz
  -- the two path estimates, with `F(x, i) = z^x a_i`
  have hsq : ∀ (a : ι → ℂ) (x : ℂ), ‖x‖ ≤ N * Real.sqrt (2 * qf G θ a / cmin) →
      ‖x‖ ^ 2 ≤ ((N : ℝ) + 1) ^ 2 * 2 / cmin * qf G θ a := by
    intro a x hx
    have hq := qf_nonneg G θ a
    have h0 : 0 ≤ 2 * qf G θ a / cmin := by positivity
    calc ‖x‖ ^ 2 ≤ (N * Real.sqrt (2 * qf G θ a / cmin)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hx 2
      _ = (N : ℝ) ^ 2 * (2 * qf G θ a / cmin) := by rw [mul_pow, Real.sq_sqrt h0]
      _ ≤ ((N : ℝ) + 1) ^ 2 * (2 * qf G θ a / cmin) := by
          gcongr; linarith
      _ = ((N : ℝ) + 1) ^ 2 * 2 / cmin * qf G θ a := by ring
  have hpath : ∀ a : ι → ℂ, (∀ i, ‖(ez θ (unitVec j) - 1) * a i‖ ≤
      N * Real.sqrt (2 * qf G θ a / cmin)) ∧
      ∀ i k, ‖a k - a i‖ ≤ N * Real.sqrt (2 * qf G θ a / cmin) := by
    intro a
    obtain ⟨hA, hB⟩ := hN (fun v => ez θ v.1 * a v.2) (Real.sqrt (2 * qf G θ a / cmin))
      (Real.sqrt_nonneg _) (fun x y hxy => edge_bound G θ a hcmin hc x y hxy)
    refine ⟨fun i => ?_, fun i k => ?_⟩
    · have := hA i j
      simp only [ez_zero, one_mul] at this
      rwa [sub_mul, one_mul]
    · have := hB i k
      simpa only [ez_zero, one_mul] using this
  have hzj : ‖ez θ (unitVec j) - 1‖ ^ 2 = z := by
    rw [ez_unitVec, norm_sub_rev]
  have h1 : ∀ a : ι → ℂ, z / C * ∑ i, ‖a i‖ ^ 2 ≤ (star a ⬝ᵥ (Lz G θ *ᵥ a)).re := by
    intro a
    rw [quad_re]
    have hi : ∀ i, z * ‖a i‖ ^ 2 ≤ ((N : ℝ) + 1) ^ 2 * 2 / cmin * qf G θ a := by
      intro i
      have := hsq a _ ((hpath a).1 i)
      rwa [norm_mul, mul_pow, hzj] at this
    have hsum : z * ∑ i, ‖a i‖ ^ 2 ≤ C * qf G θ a := by
      rw [Finset.mul_sum]
      calc ∑ i, z * ‖a i‖ ^ 2 ≤ ∑ _i : ι, ((N : ℝ) + 1) ^ 2 * 2 / cmin * qf G θ a :=
            Finset.sum_le_sum fun i _ => hi i
        _ = C * qf G θ a := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hC]; ring
    rw [div_mul_eq_mul_div, div_le_iff₀ hCpos]
    linarith
  have h2 : ∀ a : ι → ℂ, ∑ i, a i = 0 → 1 / C * ∑ i, ‖a i‖ ^ 2 ≤
      (star a ⬝ᵥ (Lz G θ *ᵥ a)).re := by
    intro a ha
    rw [quad_re]
    have hi : ∀ i, ‖a i‖ ^ 2 ≤ ((N : ℝ) + 1) ^ 2 * 2 / cmin * qf G θ a := by
      intro i
      refine hsq a _ ?_
      have hsum : (ℓ : ℂ) * a i = ∑ k, (a i - a k) := by
        rw [Finset.sum_sub_distrib, ha, sub_zero, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul]
      have hle : (ℓ : ℝ) * ‖a i‖ ≤ ℓ * (N * Real.sqrt (2 * qf G θ a / cmin)) := by
        calc (ℓ : ℝ) * ‖a i‖ = ‖(ℓ : ℂ) * a i‖ := by rw [norm_mul, Complex.norm_natCast]
          _ = ‖∑ k, (a i - a k)‖ := by rw [hsum]
          _ ≤ ∑ k, ‖a i - a k‖ := norm_sum_le _ _
          _ ≤ ∑ _k : ι, (N * Real.sqrt (2 * qf G θ a / cmin)) :=
              Finset.sum_le_sum fun k _ => by rw [norm_sub_rev]; exact (hpath a).2 i k
          _ = ℓ * (N * Real.sqrt (2 * qf G θ a / cmin)) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact le_of_mul_le_mul_left hle hℓpos
    have hsum : ∑ i, ‖a i‖ ^ 2 ≤ C * qf G θ a := by
      calc ∑ i, ‖a i‖ ^ 2 ≤ ∑ _i : ι, ((N : ℝ) + 1) ^ 2 * 2 / cmin * qf G θ a :=
            Finset.sum_le_sum fun i _ => hi i
        _ = C * qf G θ a := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hC]; ring
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hCpos]
    linarith
  have hz0 : 0 ≤ z := sq_nonneg _
  have key := det_lower (Lz G θ) (Lz_isHermitian G θ) (by positivity) (by positivity) h1 h2
    (Classical.arbitrary ι)
  calc 1 / C * (1 / C) ^ (ℓ - 1) * z = z / C * (1 / C) ^ (ℓ - 1) := by ring
    _ ≤ _ := key

end HermitianForm

end PeriodicAux

open PeriodicAux

/-- **Lemma 5.1.** The operator `S = det H` has real coefficients with `s_b = s_{-b}`, and `S1 = 0`.
For some `c > 0`, `σ_S(z) ≥ c max_j |1 - z_j|²` for every `z ∈ 𝕋^d`. If `u` is harmonic on `G`,
then `S u_i = 0` for every `i`. -/
theorem lemma_5_1 (hd : 1 ≤ d) {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (G : Network d ι) (hG : G.Connected) :
    G.D.IsSymm ∧ G.D.apply (fun _ => (1 : ℝ)) = 0 ∧ (∃ c : ℝ, 0 < c ∧ SymbolBound G.D c) ∧
      ∀ u : Pt d × ι → ℝ, (∀ v, G.normLap u v = 0) → ∀ i, G.D.apply (fun x => u (x, i)) = 0 := by
  -- `d ≥ 1` is not needed here (for `d = 0` the symbol bound is vacuous)
  have _ := hd
  refine ⟨G.D_isSymm, ?_, symbol_bound G hG, fun u hu i => ?_⟩
  · funext x
    rw [Op.apply_const, G.D_symbol_zero, zero_mul, Pi.zero_apply]
  · refine G.D_apply_eq_zero (fun v => ?_) i
    have h := hu v
    rw [Network.normLap] at h
    rcases mul_eq_zero.mp h with h0 | h0
    · -- an isolated orbit: all conductances from `v` vanish
      have hw : G.weight v.2 = 0 := inv_eq_zero.mp h0
      have hzero : ∀ k, ∀ b ∈ cube d G.R, G.c v.2 k b = 0 := by
        intro k b hb
        have hsum := (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
          Finset.sum_nonneg fun b _ => G.nonneg v.2 k b).mp hw k (Finset.mem_univ k)
        exact (Finset.sum_eq_zero_iff_of_nonneg fun b _ => G.nonneg v.2 k b).mp hsum b hb
      simp only [Network.lap]
      exact Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun b hb => by
        rw [hzero k b hb, zero_mul]
    · exact h0

namespace PeriodicAux

/-! ### `S + L₁` on `ℤ^{d+1}` -/

theorem extPt_add (x y : Pt d) (n m : ℤ) : extPt x n + extPt y m = extPt (x + y) (n + m) := by
  funext k
  refine Fin.lastCases ?_ (fun i => ?_) k
  · simp [extPt]
  · simp [extPt]

theorem extPt_init_last (y : Pt (d + 1)) : extPt (Fin.init y) (y (Fin.last d)) = y := by
  simp [extPt, Fin.snoc_init_self]

theorem extPt_injective : Function.Injective fun b : Pt d => extPt b 0 := by
  intro a b h
  funext k
  have := congrFun h (Fin.castSucc k)
  simpa [extPt] using this

theorem unitVec_last_eq : (unitVec (Fin.last d) : Pt (d + 1)) = extPt 0 1 := by
  funext k
  refine Fin.lastCases ?_ (fun i => ?_) k
  · simp [extPt, unitVec]
  · simp [extPt, unitVec, Fin.castSucc_ne_last]

theorem symbol_add (S T : Op d) (θ : Fin d → ℝ) :
    (S + T).symbol θ = S.symbol θ + T.symbol θ := by
  classical
  have hS : S.coeff.support ⊆ S.coeff.support ∪ T.coeff.support := Finset.subset_union_left
  have hT : T.coeff.support ⊆ S.coeff.support ∪ T.coeff.support := Finset.subset_union_right
  have hST : (S + T).coeff.support ⊆ S.coeff.support ∪ T.coeff.support := by
    rw [AddMonoidAlgebra.coeff_add]; exact Finsupp.support_add
  rw [Op.OpAlg.symbol_eq_sum_of_subset _ hST, Op.OpAlg.symbol_eq_sum_of_subset _ hS,
    Op.OpAlg.symbol_eq_sum_of_subset _ hT, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, add_mul]

theorem symbol_single (b : Pt d) (r : ℝ) (θ : Fin d → ℝ) :
    Op.symbol (AddMonoidAlgebra.single b r : Op d) θ = r * Real.cos (∑ k, (b k : ℝ) * θ k) := by
  classical
  have h : (AddMonoidAlgebra.single b r : Op d).coeff.support ⊆ {b} := by
    rw [AddMonoidAlgebra.coeff_single]; exact Finsupp.support_single_subset
  rw [Op.OpAlg.symbol_eq_sum_of_subset _ h, Finset.sum_singleton, AddMonoidAlgebra.coeff_single,
    Finsupp.single_eq_same]

theorem symbol_sub (S T : Op d) (θ : Fin d → ℝ) :
    (S - T).symbol θ = S.symbol θ - T.symbol θ := by
  have h : S - T = S + (-1 : ℝ) • T := by rw [neg_one_smul, sub_eq_add_neg]
  rw [h, symbol_add, Op.symbol_smul]
  ring

/-- `liftOp S` acts on `W(·, n)` as `S`. -/
theorem liftOp_apply (S : Op d) (W : Pt (d + 1) → ℝ) (x : Pt d) (n : ℤ) :
    (liftOp S).apply W (extPt x n) = S.apply (fun y => W (extPt y n)) x := by
  induction S using AddMonoidAlgebra.induction_linear with
  | zero =>
    simp [liftOp, Op.OpAlg.apply_zero_op]
  | add S₁ S₂ h₁ h₂ =>
    rw [liftOp, AddMonoidAlgebra.mapDomain_add, Op.apply_add, Op.apply_add, Pi.add_apply,
      Pi.add_apply, ← liftOp, ← liftOp, h₁, h₂]
  | single b r =>
    rw [liftOp, AddMonoidAlgebra.mapDomain_single, Op.apply_single, Op.apply_single, extPt_add,
      add_zero]

theorem extLap_apply (W : Pt (d + 1) → ℝ) (x : Pt d) (n : ℤ) :
    (extLap d).apply W (extPt x n) = 2 * W (extPt x n) - W (extPt x (n + 1)) - W (extPt x (n - 1)) := by
  rw [extLap, Op.apply_sub, Op.apply_sub, Pi.sub_apply, Pi.sub_apply, Op.apply_single,
    Op.apply_single, Op.apply_single, add_zero, one_mul, one_mul, unitVec_last_eq]
  have : -extPt (0 : Pt d) 1 = extPt 0 (-1) := by
    funext k
    refine Fin.lastCases ?_ (fun i => ?_) k
    · simp [extPt]
    · simp [extPt]
  rw [this, extPt_add, extPt_add, add_zero, ← sub_eq_add_neg]

theorem symbol_liftOp (S : Op d) (θ : Fin (d + 1) → ℝ) :
    (liftOp S).symbol θ = S.symbol (Fin.init θ) := by
  induction S using AddMonoidAlgebra.induction_linear with
  | zero => simp [liftOp, Op.symbol]
  | add S₁ S₂ h₁ h₂ =>
    rw [liftOp, AddMonoidAlgebra.mapDomain_add, symbol_add, ← liftOp, ← liftOp, h₁, h₂,
      symbol_add]
  | single b r =>
    rw [liftOp, AddMonoidAlgebra.mapDomain_single, symbol_single, symbol_single]
    congr 2
    rw [Fin.sum_univ_castSucc]
    simp [extPt, Fin.init]

theorem norm_one_sub_exp_sq (t : ℝ) :
    ‖1 - Complex.exp ((t : ℂ) * Complex.I)‖ ^ 2 = 2 - 2 * Real.cos t := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re, Complex.sub_im,
    Complex.one_im, Complex.exp_ofReal_mul_I_im]
  nlinarith [Real.sin_sq_add_cos_sq t]

theorem symbol_extLap (θ : Fin (d + 1) → ℝ) :
    (extLap d).symbol θ = 2 - 2 * Real.cos (θ (Fin.last d)) := by
  rw [extLap, symbol_sub, symbol_sub, symbol_single, symbol_single, symbol_single]
  have h1 : ∑ k, ((unitVec (Fin.last d) : Pt (d + 1)) k : ℝ) * θ k = θ (Fin.last d) := by
    simp [unitVec, Pi.single_apply]
  have h2 : ∑ k, ((-unitVec (Fin.last d) : Pt (d + 1)) k : ℝ) * θ k = -θ (Fin.last d) := by
    simp [unitVec, Pi.single_apply]
  rw [h1, h2, Real.cos_neg]
  simp only [Pi.zero_apply, Int.cast_zero, zero_mul, Finset.sum_const_zero, Real.cos_zero]
  ring

theorem liftOp_isSymm {S : Op d} (hS : S.IsSymm) : (liftOp S).IsSymm := by
  classical
  intro y
  simp only [liftOp, AddMonoidAlgebra.coeff_mapDomain]
  by_cases hy : y ∈ Set.range fun b : Pt d => extPt b 0
  · obtain ⟨b, rfl⟩ := hy
    have : -extPt b 0 = extPt (-b) 0 := by
      funext k
      refine Fin.lastCases ?_ (fun i => ?_) k
      · simp [extPt]
      · simp [extPt]
    rw [this, Finsupp.mapDomain_apply extPt_injective, Finsupp.mapDomain_apply extPt_injective,
      hS b]
  · have hy' : -y ∉ Set.range fun b : Pt d => extPt b 0 := by
      rintro ⟨b, hb⟩
      apply hy
      refine ⟨-b, ?_⟩
      rw [← neg_neg y, ← hb]
      funext k
      refine Fin.lastCases ?_ (fun i => ?_) k
      · simp [extPt]
      · simp [extPt]
    rw [Finsupp.mapDomain_notin_range _ _ hy, Finsupp.mapDomain_notin_range _ _ hy']

theorem extLap_isSymm : (extLap d).IsSymm := by
  classical
  intro y
  simp only [extLap, AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_single, Finsupp.sub_apply,
    Finsupp.single_apply]
  have e1 : (0 = -y) ↔ (0 = y) := by constructor <;> intro h <;> [rw [← neg_neg y, ← h, neg_zero];
    rw [← h, neg_zero]]
  have e2 : (unitVec (Fin.last d) = -y) ↔ (-unitVec (Fin.last d) = y) := by
    constructor <;> intro h <;> [rw [h, neg_neg]; rw [← h, neg_neg]]
  have e3 : (-unitVec (Fin.last d) = -y) ↔ (unitVec (Fin.last d) = y) := neg_inj
  simp only [e1, e2, e3]
  ring

theorem symbol_nonneg_of_bound {S : Op d} (h1 : S.apply (fun _ => (1 : ℝ)) = 0) {c : ℝ}
    (hc : 0 < c) (hb : SymbolBound S c) (θ : Fin d → ℝ) : 0 ≤ S.symbol θ := by
  rcases isEmpty_or_nonempty (Fin d) with hd | ⟨⟨j⟩⟩
  · have hθ : θ = 0 := funext fun k => isEmptyElim k
    have := congrFun h1 0
    rw [Op.apply_const, mul_one, Pi.zero_apply] at this
    rw [hθ, this]
  · exact le_trans (by positivity) (hb θ j)

end PeriodicAux

open PeriodicAux

/-- Proof of Theorem 1.3: `S + L₁` on `ℤ^{d+1}` has symmetric coefficients, annihilates constants,
and satisfies the symbol bound, since `L₁` has symbol `2 - 2cos η = |1 - e^{iη}|²`. -/
theorem symbolBound_lift_add (S : Op d) (hS : S.IsSymm) (h1 : S.apply (fun _ => (1 : ℝ)) = 0)
    {c : ℝ} (hc : 0 < c) (hb : SymbolBound S c) :
    (liftOp S + extLap d).IsSymm ∧ (liftOp S + extLap d).apply (fun _ => (1 : ℝ)) = 0 ∧
      ∃ c' : ℝ, 0 < c' ∧ SymbolBound (liftOp S + extLap d) c' := by
  refine ⟨fun y => ?_, ?_, min c 1, lt_min hc one_pos, fun θ j => ?_⟩
  · rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Finsupp.add_apply, liftOp_isSymm hS y,
      extLap_isSymm y]
  · funext y
    rw [Op.apply_add, Pi.add_apply, Pi.zero_apply, ← extPt_init_last y, liftOp_apply,
      extLap_apply]
    have h := congrFun h1 (Fin.init y)
    rw [Pi.zero_apply] at h
    rw [h]
    ring
  · rw [symbol_add, symbol_liftOp, symbol_extLap]
    have hS0 := symbol_nonneg_of_bound h1 hc hb (Fin.init θ)
    have hcos := Real.cos_le_one (θ (Fin.last d))
    refine Fin.lastCases ?_ (fun j => ?_) j
    · rw [norm_one_sub_exp_sq]
      have : min c 1 * (2 - 2 * Real.cos (θ (Fin.last d))) ≤ 1 * (2 - 2 * Real.cos (θ (Fin.last d))) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)
      linarith
    · have h := hb (Fin.init θ) j
      simp only [Fin.init] at h
      have : min c 1 * ‖1 - Complex.exp ((θ (Fin.castSucc j) : ℂ) * Complex.I)‖ ^ 2 ≤
          c * ‖1 - Complex.exp ((θ (Fin.castSucc j) : ℂ) * Complex.I)‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
      linarith

/-- Proof of Theorem 1.3, the interior estimates of Thomée–Westergren for `𝒮 = S` (`D = d`) and
`𝒮 = S + L₁` (`D = d + 1`): for `𝒮 f = 0` in `Q_{t+w}` and `w ≥ C(𝒮)`,
`‖D_j f‖_{L²(Q_t)} ≤ C w^{-1} ‖f‖_{L²(Q_{t+w})}` and `‖f‖_{L^∞(Q_t)} ≤ C w^{-D/2} ‖f‖_{L²(Q_{t+w})}`. -/
theorem interior_periodic (hd : 1 ≤ d) {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (G : Network d ι) (hG : G.Connected) :
    (∃ C : ℝ, 0 < C ∧ ∃ w₀ : ℝ, 0 < w₀ ∧ InteriorEstimates G.D C w₀) ∧
      ∃ C : ℝ, 0 < C ∧ ∃ w₀ : ℝ, 0 < w₀ ∧ InteriorEstimates (liftOp G.D + extLap d) C w₀ := by
  obtain ⟨hS, h1, ⟨c, hc, hb⟩, -⟩ := lemma_5_1 hd G hG
  obtain ⟨hS', h1', c', hc', hb'⟩ := symbolBound_lift_add G.D hS h1 hc hb
  exact ⟨thomeeWestergren hd G.D hS h1 hc hb, thomeeWestergren (by omega) _ hS' h1' hc' hb'⟩

/-- Proof of Theorem 1.3: "The recurrence (3.2) with `S` in place of `L` gives `(S + L₁)W = 0`",
for `W(·, n) = 𝒯_{|n|}(I + S/2) v`. -/
theorem cheb_S_harmonic (S : Op d) (v : Pt d → ℝ) (y : Pt (d + 1)) :
    (liftOp S + extLap d).apply (chebExt S v) y = 0 := by
  rw [Op.apply_add, Pi.add_apply, ← extPt_init_last y, liftOp_apply, extLap_apply,
    ← eq_3_2 S v (Fin.init y) (y (Fin.last d))]
  ring

namespace PeriodicAux

/-! ### The discrete Fourier transform on the torus `ℤ^d / Mℤ^d`, `M = 4N + 1` -/

/-- The character `y ↦ e^{2πi ν·y/M}` with `M = 4N + 1`. -/
def chr (N : ℕ) (ν y : Pt d) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (∑ k, (ν k : ℂ) * (y k : ℂ)) / (4 * N + 1))

theorem M_ne_zero (N : ℕ) : (4 * (N : ℂ) + 1) ≠ 0 := by
  exact_mod_cast (by omega : 4 * N + 1 ≠ 0)

theorem chr_add (N : ℕ) (ν x y : Pt d) : chr N ν (x + y) = chr N ν x * chr N ν y := by
  unfold chr
  rw [← Complex.exp_add]
  congr 1
  simp only [Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib]
  ring

theorem chr_zero (N : ℕ) (ν : Pt d) : chr N ν 0 = 1 := by
  simp [chr]

theorem norm_chr (N : ℕ) (ν y : Pt d) : ‖chr N ν y‖ = 1 := by
  unfold chr
  have : 2 * (Real.pi : ℂ) * Complex.I * (∑ k, (ν k : ℂ) * (y k : ℂ)) / (4 * N + 1)
      = ((2 * Real.pi * (∑ k, (ν k : ℝ) * (y k : ℝ)) / (4 * N + 1) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

theorem star_chr (N : ℕ) (ν y : Pt d) : star (chr N ν y) = chr N ν (-y) := by
  have h : chr N ν (-y) * chr N ν y = 1 := by rw [← chr_add, neg_add_cancel, chr_zero]
  have hn := norm_chr N ν y
  have h2 : star (chr N ν y) * chr N ν y = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hn]; simp
  have hne : chr N ν y ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hn; exact zero_ne_one hn
  exact mul_right_cancel₀ hne (h2.trans h.symm)

theorem csymbol_eq_chr (K : Op d) (N : ℕ) (ν : Pt d) :
    K.csymbol (fun k => 2 * Real.pi * ν k / (4 * N + 1)) =
      ∑ b ∈ K.coeff.support, (K.coeff b : ℂ) * chr N b ν := by
  unfold Op.csymbol chr
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 2
  push_cast
  simp only [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem mem_cube_iff {n : ℕ} {x : Pt d} :
    x ∈ cube d n ↔ ∀ k, -(n : ℤ) ≤ x k ∧ x k ≤ n := by
  simp [cube, Fintype.mem_piFinset]

/-- One coordinate: the geometric sum of an `M`-th root of unity over `[-2N, 2N]`. -/
theorem sum_line (N : ℕ) (t : ℤ) (ht : |t| < 4 * N + 1) :
    ∑ n ∈ Finset.Icc (-((2 * N : ℕ) : ℤ)) ((2 * N : ℕ) : ℤ),
      Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * (t : ℂ)) / (4 * N + 1)) =
      if t = 0 then (4 * N + 1 : ℂ) else 0 := by
  have hM := M_ne_zero N
  split_ifs with h
  · subst h
    simp only [Int.cast_zero, mul_zero, zero_div, Complex.exp_zero, Finset.sum_const,
      Int.card_Icc, nsmul_eq_mul, mul_one]
    have : (((2 * N : ℕ) : ℤ) + 1 - -((2 * N : ℕ) : ℤ)).toNat = 4 * N + 1 := by omega
    rw [this]
    push_cast
    ring
  · rw [Int.Icc_eq_finset_map, Finset.sum_map]
    have hcard : (((2 * N : ℕ) : ℤ) + 1 - -((2 * N : ℕ) : ℤ)).toNat = 4 * N + 1 := by omega
    rw [hcard]
    set z := Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) / (4 * N + 1)) with hz
    set w := Complex.exp (2 * Real.pi * Complex.I * ((-((2 * N : ℕ) : ℤ) : ℤ) : ℂ) * (t : ℂ)
      / (4 * N + 1)) with hw
    have hterm : ∀ j : ℕ, Complex.exp (2 * Real.pi * Complex.I *
        ((((Nat.castEmbedding.trans (addLeftEmbedding (-((2 * N : ℕ) : ℤ)))) j : ℤ) : ℂ) *
          (t : ℂ)) / (4 * N + 1)) = w * z ^ j := by
      intro j
      rw [hw, hz, ← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      simp only [Function.Embedding.trans_apply, Nat.castEmbedding_apply, addLeftEmbedding_apply]
      push_cast
      ring
    simp only [hterm]
    rw [← Finset.mul_sum]
    have hz1 : z ≠ 1 := by
      intro h1
      rw [hz, Complex.exp_eq_one_iff] at h1
      obtain ⟨n, hn⟩ := h1
      have h2 : (t : ℂ) = ((n * (4 * N + 1) : ℤ) : ℂ) := by
        have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
          simp [Real.pi_ne_zero, Complex.I_ne_zero]
        push_cast
        calc (t : ℂ) = (2 * Real.pi * Complex.I * (t : ℂ) / (4 * N + 1)) * (4 * N + 1) /
              (2 * Real.pi * Complex.I) := by field_simp
          _ = n * (2 * Real.pi * Complex.I) * (4 * N + 1) / (2 * Real.pi * Complex.I) := by
              rw [hn]
          _ = n * (4 * N + 1) := by field_simp
      have h3 : t = n * (4 * N + 1) := by exact_mod_cast h2
      exact h (Int.eq_zero_of_abs_lt_dvd ⟨n, by rw [h3]; ring⟩ ht)
    have hzM : z ^ (4 * N + 1) = 1 := by
      rw [hz, ← Complex.exp_nat_mul]
      have : ((4 * N + 1 : ℕ) : ℂ) * (2 * Real.pi * Complex.I * (t : ℂ) / (4 * N + 1)) =
          (t : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        field_simp
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    rw [geom_sum_eq hz1, hzM]
    simp

theorem chr_prod (N : ℕ) (ν t : Pt d) :
    chr N ν t = ∏ k, Complex.exp (2 * Real.pi * Complex.I * ((ν k : ℂ) * (t k : ℂ)) /
      (4 * N + 1)) := by
  unfold chr
  rw [← Complex.exp_sum, Finset.mul_sum, Finset.sum_div]

/-- Orthogonality of the characters on `Q_{2N}`. -/
theorem sum_chr (N : ℕ) (t : Pt d) (ht : ∀ k, |t k| < 4 * N + 1) :
    ∑ ν ∈ cube d (2 * N), chr N ν t = if t = 0 then (4 * N + 1 : ℂ) ^ d else 0 := by
  classical
  simp only [chr_prod]
  unfold cube
  rw [← Finset.prod_univ_sum (fun _ => Finset.Icc (-((2 * N : ℕ) : ℤ)) ((2 * N : ℕ) : ℤ))
    (fun k n => Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * (t k : ℂ)) / (4 * N + 1)))]
  simp only [sum_line N _ (ht _)]
  split_ifs with h
  · subst h
    simp
  · obtain ⟨k, hk⟩ : ∃ k, t k ≠ 0 := by
      by_contra hc
      push Not at hc
      exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])

theorem chr_comm (N : ℕ) (ν y : Pt d) : chr N ν y = chr N y ν := by
  unfold chr
  congr 3
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- The Fourier coefficients `ĥ(ν) = Σ_{x ∈ Q_{2N}} h(x) e^{-2πi ν·x/M}`. -/
def fcoef (N : ℕ) (h : Pt d → ℝ) (ν : Pt d) : ℂ :=
  ∑ x ∈ cube d (2 * N), (h x : ℂ) * chr N ν (-x)

/-- Parseval on `Q_{2N}`: `Σ_ν |ĥ(ν)|² = M^d Σ_{x ∈ Q_{2N}} h(x)²`. -/
theorem parseval (N : ℕ) (h : Pt d → ℝ) :
    ∑ ν ∈ cube d (2 * N), ‖fcoef N h ν‖ ^ 2 =
      (4 * N + 1 : ℝ) ^ d * ∑ x ∈ cube d (2 * N), h x ^ 2 := by
  classical
  have hc : ∀ ν, ((‖fcoef N h ν‖ : ℂ)) ^ 2 =
      ∑ x ∈ cube d (2 * N), ∑ y ∈ cube d (2 * N), (h x : ℂ) * h y * chr N ν (x - y) := by
    intro ν
    rw [← Complex.conj_mul', fcoef, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [map_mul, Complex.conj_ofReal, ← Complex.star_def, star_chr, neg_neg, sub_eq_add_neg,
      chr_add]
    ring
  have key : ∀ x ∈ cube d (2 * N), ∀ y ∈ cube d (2 * N),
      ∑ ν ∈ cube d (2 * N), chr N ν (x - y) = if x = y then (4 * N + 1 : ℂ) ^ d else 0 := by
    intro x hx y hy
    rw [sum_chr N (x - y) ?_]
    · simp only [sub_eq_zero]
    · intro k
      have hyk := (mem_cube_iff.mp hy) k
      have hxk := (mem_cube_iff.mp hx) k
      rw [Pi.sub_apply, abs_lt]
      constructor <;> omega
  apply Complex.ofReal_injective
  push_cast
  simp only [hc]
  rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  rw [Finset.sum_congr rfl fun y hy => by rw [key x hx y hy]]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, hx, if_true]
  ring

theorem exists_cube_superset (s : Finset (Pt d)) : ∃ m : ℕ, s ⊆ cube d m := by
  refine ⟨s.sup fun x => Finset.univ.sup fun k => (x k).natAbs, fun x hx => ?_⟩
  refine mem_cube_iff.mpr fun k => ?_
  have h1 : (x k).natAbs ≤ Finset.univ.sup fun k => (x k).natAbs :=
    Finset.le_sup (f := fun k => (x k).natAbs) (Finset.mem_univ k)
  have h2 : (Finset.univ.sup fun k => (x k).natAbs) ≤
      s.sup fun x => Finset.univ.sup fun k => (x k).natAbs :=
    Finset.le_sup (f := fun x => Finset.univ.sup fun k => (x k).natAbs) hx
  have h3 := h1.trans h2
  have : |x k| ≤ ((s.sup fun x => Finset.univ.sup fun k => (x k).natAbs : ℕ) : ℤ) := by
    rw [Int.abs_eq_natAbs]; exact_mod_cast h3
  constructor <;> [linarith [neg_abs_le (x k)]; linarith [le_abs_self (x k)]]

theorem add_mem_cube' {n m : ℕ} {x y : Pt d} (hx : x ∈ cube d n) (hy : y ∈ cube d m) :
    x + y ∈ cube d (n + m) := Op.OpAlg.add_mem_cube hx hy

theorem sub_mem_cube {n m : ℕ} {x y : Pt d} (hx : x ∈ cube d n) (hy : y ∈ cube d m) :
    x - y ∈ cube d (n + m) := by
  rw [mem_cube_iff] at hx hy ⊢
  intro k
  have := hx k; have := hy k
  simp only [Pi.sub_apply]
  push_cast
  constructor <;> omega

theorem cube_mono {n m : ℕ} (h : n ≤ m) : cube d n ⊆ cube d m := by
  intro x hx
  rw [mem_cube_iff] at hx ⊢
  intro k
  have := hx k
  constructor <;> omega

/-- Shift invariance of sums over `Q_n` for functions supported in `Q_m`, `|b| ≤ r`, `m + r ≤ n`. -/
theorem sum_cube_shift {M : Type*} [AddCommMonoid M] {m r n : ℕ} (hmn : m + r ≤ n)
    (g : Pt d → M) (hg : ∀ y, y ∉ cube d m → g y = 0) {b : Pt d} (hb : b ∈ cube d r) :
    ∑ x ∈ cube d n, g (x + b) = ∑ y ∈ cube d n, g y := by
  classical
  have hR : ∑ y ∈ cube d n, g y = ∑ y ∈ cube d m, g y :=
    (Finset.sum_subset (cube_mono (by omega)) fun y _ hy => hg y hy).symm
  have hsub : (cube d m).image (· - b) ⊆ cube d n := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact cube_mono hmn (sub_mem_cube hy hb)
  have hL : ∑ x ∈ cube d n, g (x + b) = ∑ x ∈ (cube d m).image (· - b), g (x + b) := by
    refine (Finset.sum_subset hsub fun x _ hx => hg _ fun hxb => hx ?_).symm
    exact Finset.mem_image.mpr ⟨x + b, hxb, by simp⟩
  rw [hR, hL, Finset.sum_image fun x _ y _ h => by simpa using h]
  simp

/-- An operator acts on the Fourier coefficients by its symbol: for `K` supported in `Q_r` and `f`
supported in `Q_m`, `m + r ≤ 2N`, `(Kf)^(ν) = σ_K(2πν/M) f̂(ν)`. -/
theorem fcoef_apply (K : Op d) {N m r : ℕ} (hmr : m + r ≤ 2 * N)
    (hK : K.coeff.support ⊆ cube d r) (f : Pt d → ℝ) (hf : ∀ y, y ∉ cube d m → f y = 0)
    (ν : Pt d) :
    fcoef N (K.apply f) ν = K.csymbol (fun k => 2 * Real.pi * ν k / (4 * N + 1)) * fcoef N f ν := by
  rw [csymbol_eq_chr, Finset.sum_mul, fcoef]
  simp only [Op.apply, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hshift := sum_cube_shift (n := 2 * N) hmr
    (fun y => (K.coeff b : ℂ) * ((f y : ℂ) * chr N ν (-(y - b))))
    (fun y hy => by simp [hf y hy]) (hK hb)
  simp only [add_sub_cancel_right] at hshift
  rw [show ∑ x ∈ cube d (2 * N), (K.coeff b : ℂ) * (f (x + b) : ℂ) * chr N ν (-x) =
      ∑ x ∈ cube d (2 * N), (K.coeff b : ℂ) * ((f (x + b) : ℂ) * chr N ν (-x)) from
    Finset.sum_congr rfl fun x _ => by ring, hshift, fcoef, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [neg_sub, sub_eq_add_neg, chr_add, chr_comm N ν b]
  ring

/-- `‖Kf‖_{ℓ²} ≤ ‖f‖_{ℓ²}` for finitely supported `f` when `|σ_K| ≤ 1` on the torus. -/
theorem l2_contraction (K : Op d) (hK : ∀ θ, ‖K.csymbol θ‖ ≤ 1) (f : Pt d → ℝ)
    (hf : (Function.support f).Finite) :
    ∑ᶠ x, (K.apply f x) ^ 2 ≤ ∑ᶠ x, f x ^ 2 := by
  classical
  obtain ⟨m, hm⟩ := exists_cube_superset hf.toFinset
  obtain ⟨r, hr⟩ := exists_cube_superset K.coeff.support
  have hf0 : ∀ y, y ∉ cube d m → f y = 0 := by
    intro y hy
    by_contra h
    exact hy (hm (hf.mem_toFinset.mpr h))
  set N := m + r
  have hKf0 : ∀ x, x ∉ cube d (m + r) → K.apply f x = 0 := by
    intro x hx
    refine Finset.sum_eq_zero fun b hb => ?_
    rw [hf0 (x + b) fun hxb => hx ?_, mul_zero]
    have := sub_mem_cube hxb (hr hb)
    simpa using this
  have hL : ∑ᶠ x, (K.apply f x) ^ 2 = ∑ x ∈ cube d (2 * N), (K.apply f x) ^ 2 := by
    refine finsum_eq_sum_of_support_subset _ fun x hx => ?_
    have : K.apply f x ≠ 0 := fun h0 => hx (by simp [h0])
    exact cube_mono (by omega) (by_contra fun h => this (hKf0 x h))
  have hR : ∑ᶠ x, f x ^ 2 = ∑ x ∈ cube d (2 * N), f x ^ 2 := by
    refine finsum_eq_sum_of_support_subset _ fun x hx => ?_
    have : f x ≠ 0 := fun h0 => hx (by simp [h0])
    exact cube_mono (by omega) (by_contra fun h => this (hf0 x h))
  rw [hL, hR]
  have hMpos : (0 : ℝ) < (4 * N + 1 : ℝ) ^ d := by positivity
  refine le_of_mul_le_mul_left ?_ hMpos
  rw [← parseval, ← parseval]
  refine Finset.sum_le_sum fun ν _ => ?_
  rw [fcoef_apply K (by omega) hr f hf0 ν, norm_mul, mul_pow]
  have h1 := hK (fun k => 2 * Real.pi * ν k / (4 * N + 1))
  have : ‖K.csymbol (fun k => 2 * Real.pi * ν k / (4 * N + 1))‖ ^ 2 ≤ 1 := by
    have h0 := norm_nonneg (K.csymbol (fun k => 2 * Real.pi * ν k / (4 * N + 1)))
    nlinarith
  calc _ ≤ 1 * ‖fcoef N f ν‖ ^ 2 := mul_le_mul_of_nonneg_right this (sq_nonneg _)
    _ = _ := one_mul _

/-- The symbol as an `ℝ`-algebra homomorphism `ℝ[ℤ^d] → ℂ`. -/
def csymbolAlg (θ : Fin d → ℝ) : Op d →ₐ[ℝ] ℂ where
  toFun S := S.csymbol θ
  map_one' := Op.csymbol_one θ
  map_mul' S T := Op.csymbol_mul S T θ
  map_zero' := by simp [Op.csymbol]
  map_add' S T := Op.csymbol_add S T θ
  commutes' r := by
    change Op.csymbol (AddMonoidAlgebra.single 0 r) θ = (r : ℂ)
    rw [Network.DetAux.csymbol_single, Network.DetAux.ez_zero, mul_one]

theorem csymbol_aeval (A : Op d) (p : Polynomial ℝ) (θ : Fin d → ℝ) :
    (Polynomial.aeval A p).csymbol θ = Polynomial.aeval (A.csymbol θ) p :=
  (Polynomial.aeval_algHom_apply (csymbolAlg θ) A p).symm

theorem abs_cheb_le_one (n : ℤ) {x : ℝ} (hx1 : -1 ≤ x) (hx2 : x ≤ 1) :
    |(Polynomial.Chebyshev.T ℝ n).eval x| ≤ 1 := by
  rw [← Real.cos_arccos hx1 hx2, Polynomial.Chebyshev.T_real_cos]
  exact Real.abs_cos_le_one _

theorem norm_csymbol_le (S : Op d) (θ : Fin d → ℝ) :
    ‖S.csymbol θ‖ ≤ ∑ b ∈ S.coeff.support, |S.coeff b| := by
  unfold Op.csymbol
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm Complex.I,
    Complex.norm_exp_ofReal_mul_I, mul_one]

theorem symbol_le_symbolSup {S : Op d} (hS : S.IsSymm) (hσ : ∀ θ, 0 ≤ S.symbol θ)
    (θ : Fin d → ℝ) : S.symbol θ ≤ symbolSup S := by
  have hbdd : BddAbove (Set.range fun θ => ‖S.csymbol θ‖) :=
    ⟨_, Set.forall_mem_range.mpr fun θ => norm_csymbol_le S θ⟩
  have h := le_ciSup hbdd θ
  rw [Op.csymbol_eq_symbol hS, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hσ θ)] at h
  exact h

end PeriodicAux

open PeriodicAux

/-- Proof of Theorem 1.3: for symmetric `S` with `σ_S ≥ 0` and `-(1 + ‖σ_S‖_∞)⁻¹ ≤ s ≤ 0`, the
spectrum of `I + sS` lies in `[-1, 1]`, so `‖𝒯_n(I + sS) f‖_{ℓ²} ≤ ‖f‖_{ℓ²}` for finitely supported
`f`. -/
theorem cheb_contraction_S (S : Op d) (hS : S.IsSymm) (hσ : ∀ θ, 0 ≤ S.symbol θ) (s : ℝ)
    (hs : -(1 + symbolSup S)⁻¹ ≤ s) (hs0 : s ≤ 0) (n : ℤ) (f : Pt d → ℝ)
    (hf : (Function.support f).Finite) :
    ∑ᶠ x, ((chebOp S s n).apply f x) ^ 2 ≤ ∑ᶠ x, f x ^ 2 := by
  refine l2_contraction _ (fun θ => ?_) f hf
  have hsup0 : 0 ≤ symbolSup S := (hσ 0).trans (symbol_le_symbolSup hS hσ 0)
  have hA : (1 + s • S).csymbol θ = ((1 + s * S.symbol θ : ℝ) : ℂ) := by
    rw [Op.csymbol_add, Op.csymbol_one, Op.csymbol_smul, Op.csymbol_eq_symbol hS]
    push_cast; ring
  rw [chebOp, csymbol_aeval, hA, ← Complex.coe_algebraMap,
    Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval, Complex.coe_algebraMap,
    Complex.norm_real, Real.norm_eq_abs]
  have hσθ := hσ θ
  have hle := symbol_le_symbolSup hS hσ θ
  have hpos : 0 < 1 + symbolSup S := by linarith
  have h1 : -1 ≤ s * S.symbol θ := by
    have : -(1 + symbolSup S)⁻¹ * S.symbol θ ≤ s * S.symbol θ :=
      mul_le_mul_of_nonneg_right hs hσθ
    have h2 : (1 + symbolSup S)⁻¹ * S.symbol θ ≤ 1 := by
      rw [inv_mul_le_iff₀ hpos]; linarith
    linarith
  have h3 : s * S.symbol θ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hs0 hσθ
  exact abs_cheb_le_one n (by linarith) (by linarith)


namespace PeriodicAux

open Polynomial

/-- `𝒯_n(I + sS) = Σ_j c_j s^j S^j`, with `c_j` the Taylor coefficients of `𝒯_n` at `1`. -/
theorem chebOp_apply_expand (S : Op d) (s : ℝ) (n : ℤ) (f : Pt d → ℝ) (x : Pt d) {D' : ℕ}
    (hD' : n.natAbs < D') :
    (chebOp S s n).apply f x =
      ∑ j ∈ Finset.range D', (taylor 1 (Chebyshev.T ℝ n)).coeff j * s ^ j *
        (S ^ j).apply f x := by
  have h1 : aeval (1 + s • S) (Chebyshev.T ℝ n) = aeval (s • S) (taylor 1 (Chebyshev.T ℝ n)) := by
    rw [taylor_apply, aeval_comp]
    congr 1
    simp [add_comm]
  have hdeg : (taylor 1 (Chebyshev.T ℝ n)).natDegree < D' := by
    rw [natDegree_taylor, Chebyshev.natDegree_T]; exact hD'
  rw [chebOp, h1, aeval_eq_sum_range' hdeg, Op.apply_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [_root_.smul_pow, Op.apply_smul, Pi.smul_apply, smul_eq_mul]
  ring

/-- `S^j v = S^{j-r} S^r v` vanishes on `Q_R` for `r ≤ j ≤ R` if `S^r v = 0` on `Q_{R + Ra}`. -/
theorem pow_apply_vanish (S : Op d) {a : ℕ} (hsupp : S.coeff.support ⊆ cube d a) (v : Pt d → ℝ)
    {r R n₀ : ℕ} (hR : R + R * a ≤ n₀) (hv : ∀ x ∈ cube d n₀, (S ^ r).apply v x = 0) {j : ℕ}
    (hrj : r ≤ j) (hjR : j ≤ R) : ∀ x ∈ cube d R, (S ^ j).apply v x = 0 := by
  intro x hx
  have : S ^ j = S ^ (j - r) * S ^ r := by rw [← pow_add, Nat.sub_add_cancel hrj]
  rw [this, Op.apply_mul]
  unfold Op.apply
  refine Finset.sum_eq_zero fun b hb => ?_
  have hb' := Op.support_pow hsupp (j - r) hb
  have hle : R + (j - r) * a ≤ n₀ :=
    le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right a (by omega)) R) hR
  have hmem := cube_mono hle (add_mem_cube' hx hb')
  have h0 := hv _ hmem
  unfold Op.apply at h0
  rw [h0, mul_zero]

theorem sum_le_finsum {f : Pt d → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hf : (Function.support f).Finite)
    (s : Finset (Pt d)) : ∑ x ∈ s, f x ≤ ∑ᶠ x, f x := by
  classical
  rw [finsum_eq_sum_of_support_subset f (s := s ∪ hf.toFinset) (by
    intro x hx
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe]
    exact Or.inr (hf.mem_toFinset.mpr hx))]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun x _ _ => hf0 x

theorem apply_support_finite (K : Op d) {f : Pt d → ℝ} (hf : (Function.support f).Finite) :
    (Function.support (K.apply f)).Finite := by
  classical
  obtain ⟨m, hm⟩ := exists_cube_superset hf.toFinset
  obtain ⟨r, hr⟩ := exists_cube_superset K.coeff.support
  refine (cube d (m + r)).finite_toSet.subset fun x hx => ?_
  by_contra hxc
  apply hx
  refine Finset.sum_eq_zero fun b hb => ?_
  have : f (x + b) = 0 := by
    by_contra h
    apply hxc
    have h1 := hm (hf.mem_toFinset.mpr h)
    have := sub_mem_cube h1 (hr hb)
    simpa using this
  rw [this, mul_zero]

/-- The slice estimate: for `|n| ≤ R` and `S^r v = 0` in `Q_{R + Ra}`,
`‖𝒯_{|n|}(I + S/2) v‖²_{L²(Q_R)} ≤ (6 + 2‖σ_S‖_∞)^{2(r-1)} ‖v‖²_{L²(Q_{R+Ra})}`: truncation, the
contraction on `[-(1 + ‖σ_S‖_∞)⁻¹, 0]`, and the Remez inequality (BLMS, Lemma 2.1). -/
theorem slice_bound_S (S : Op d) (hS : S.IsSymm) (hσ : ∀ θ, 0 ≤ S.symbol θ) {a : ℕ}
    (hsupp : S.coeff.support ⊆ cube d a) (v : Pt d → ℝ) {r R n₀ : ℕ} (hr : 1 ≤ r)
    (hR : R + R * a ≤ n₀) (hv : ∀ x ∈ cube d n₀, (S ^ r).apply v x = 0) (n : ℤ)
    (hn : n.natAbs ≤ R) :
    ∑ x ∈ cube d R, ((chebOp S (1 / 2) n).apply v x) ^ 2 ≤
      ((6 + 2 * symbolSup S) ^ (r - 1)) ^ 2 * ∑ x ∈ cube d (R + R * a), v x ^ 2 := by
  classical
  set c : ℕ → ℝ := fun j => (taylor 1 (Chebyshev.T ℝ n)).coeff j with hc
  set p : Pt d → ℝ[X] := fun x =>
    ∑ j ∈ Finset.range r, C (c j * (S ^ j).apply v x) * X ^ j with hp
  have hp_deg : ∀ x, (p x).natDegree ≤ r - 1 := by
    intro x
    refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
    refine (natDegree_C_mul_X_pow_le _ j).trans ?_
    have := Finset.mem_range.mp hj
    omega
  have hcoeff0 : ∀ j, n.natAbs < j → c j = 0 := by
    intro j hj
    simp only [hc]
    refine coeff_eq_zero_of_natDegree_lt ?_
    rw [natDegree_taylor, Chebyshev.natDegree_T]; exact hj
  have hp_eval : ∀ x ∈ cube d R, ∀ s : ℝ, (p x).eval s = (chebOp S s n).apply v x := by
    intro x hx s
    rw [chebOp_apply_expand S s n v x (D' := n.natAbs + r + 1) (by omega)]
    simp only [hp, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    symm
    rw [← Finset.sum_subset (Finset.range_subset_range.mpr (show r ≤ n.natAbs + r + 1 by omega)) ?_]
    · exact Finset.sum_congr rfl fun j _ => by ring
    intro j _ hjr
    rw [Finset.mem_range, not_lt] at hjr
    by_cases hjn : j ≤ n.natAbs
    · rw [pow_apply_vanish S hsupp v hR hv hjr (hjn.trans hn) x hx, mul_zero]
    · rw [show (taylor 1 (Chebyshev.T ℝ n)).coeff j = 0 from hcoeff0 j (by omega), zero_mul,
        zero_mul]
  set ε : ℝ := (1 + symbolSup S)⁻¹ with hε
  have hsup0 : 0 ≤ symbolSup S := (hσ 0).trans (symbol_le_symbolSup hS hσ 0)
  have hεpos : 0 < ε := by positivity
  set B2 := ∑ x ∈ cube d (R + R * a), v x ^ 2 with hB2
  -- truncation and the `ℓ²` contraction
  have htrunc : ∀ s ∈ Set.Icc (-ε) 0, ∑ x ∈ cube d R, ((p x).eval s) ^ 2 ≤ B2 := by
    intro s hs
    set v' : Pt d → ℝ := fun y => if y ∈ cube d (R + R * a) then v y else 0 with hv'
    have hv'f : (Function.support v').Finite := by
      refine (cube d (R + R * a)).finite_toSet.subset fun y hy => ?_
      by_contra h
      have h' : y ∉ cube d (R + R * a) := fun hh => h (Finset.mem_coe.mpr hh)
      exact hy (by simp [hv', h'])
    have hloc : ∀ x ∈ cube d R, (p x).eval s = (chebOp S s n).apply v' x := by
      intro x hx
      rw [hp_eval x hx, chebOp_apply_expand S s n v x (D' := n.natAbs + 1) (by omega),
        chebOp_apply_expand S s n v' x (D' := n.natAbs + 1) (by omega)]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j ≤ R := by have := Finset.mem_range.mp hj; omega
      rw [Op.apply_congr (S ^ j) (Op.support_pow hsupp j) (n := R) (g := v') (fun y hy => ?_) x hx]
      have : y ∈ cube d (R + R * a) :=
        cube_mono (Nat.add_le_add_left (Nat.mul_le_mul_right a hj') R) hy
      simp [hv', this]
    have hcontr := cheb_contraction_S S hS hσ s hs.1 hs.2 n v' hv'f
    have hfin : (Function.support fun x => ((chebOp S s n).apply v' x) ^ 2).Finite :=
      (apply_support_finite (chebOp S s n) hv'f).subset fun x hx => by
        intro h0; exact hx (by simp [h0])
    have hv'sum : ∑ᶠ x, v' x ^ 2 = B2 := by
      rw [finsum_eq_sum_of_support_subset _ (s := cube d (R + R * a)) (by
        intro y hy
        by_contra h
        have h' : y ∉ cube d (R + R * a) := fun hh => h (Finset.mem_coe.mpr hh)
        exact hy (by simp [hv', h']))]
      exact Finset.sum_congr rfl fun y hy => by simp [hv', hy]
    calc ∑ x ∈ cube d R, ((p x).eval s) ^ 2
        = ∑ x ∈ cube d R, ((chebOp S s n).apply v' x) ^ 2 :=
          Finset.sum_congr rfl fun x hx => by rw [hloc x hx]
      _ ≤ ∑ᶠ x, ((chebOp S s n).apply v' x) ^ 2 := sum_le_finsum (fun x => sq_nonneg _) hfin _
      _ ≤ ∑ᶠ x, v' x ^ 2 := hcontr
      _ = B2 := hv'sum
  -- pair with the vector `w = 𝒯_{|n|}(I + S/2) v` and apply the Remez inequality
  set w : Pt d → ℝ := fun x => (p x).eval (1 / 2) with hw
  set A2 := ∑ x ∈ cube d R, w x ^ 2 with hA2
  set q : ℝ[X] := ∑ x ∈ cube d R, C (w x) * p x with hq
  have hq_deg : q.natDegree ≤ r - 1 :=
    natDegree_sum_le_of_forall_le _ _ fun x _ => (natDegree_C_mul_le _ _).trans (hp_deg x)
  have hq_eval : ∀ s, q.eval s = ∑ x ∈ cube d R, w x * (p x).eval s := by
    intro s; simp [hq, eval_finsetSum]
  have hA0 : 0 ≤ A2 := Finset.sum_nonneg fun x _ => sq_nonneg _
  have hB0 : 0 ≤ B2 := Finset.sum_nonneg fun x _ => sq_nonneg _
  have hqE : ∀ s ∈ Set.Icc (-ε) 0, |q.eval s| ≤ Real.sqrt (A2 * B2) := by
    intro s hs
    rw [← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_sqrt ?_
    rw [hq_eval]
    calc (∑ x ∈ cube d R, w x * (p x).eval s) ^ 2
        ≤ (∑ x ∈ cube d R, w x ^ 2) * ∑ x ∈ cube d R, ((p x).eval s) ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ A2 * B2 := mul_le_mul_of_nonneg_left (htrunc s hs) hA0
  have hvol : (MeasureTheory.volume (Set.Icc (-ε) 0)).toReal = ε := by
    rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
    ring
  have hrem := LSA.remez q hq_deg (Set.Icc (-ε) 0)
    (Set.Icc_subset_Icc le_rfl (by norm_num)) measurableSet_Icc
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_pos.mpr (by linarith)) hqE (1 / 2)
    ⟨by linarith, le_rfl⟩
  have hK0 : 4 * (1 / 2 - -ε) / (MeasureTheory.volume (Set.Icc (-ε) 0)).toReal =
      6 + 2 * symbolSup S := by
    rw [hvol, hε]
    field_simp
    ring
  rw [hK0] at hrem
  have hqA : q.eval (1 / 2) = A2 := by
    rw [hq_eval, hA2]; exact Finset.sum_congr rfl fun x _ => by rw [hw]; ring
  rw [hqA, abs_of_nonneg hA0] at hrem
  set K0 := (6 + 2 * symbolSup S) ^ (r - 1) with hK0def
  have hK0pos : 0 ≤ K0 := by positivity
  have hmain : A2 ≤ K0 ^ 2 * B2 := by
    rcases hA0.eq_or_lt with h | h
    · rw [← h]; positivity
    · have h2 : A2 ^ 2 ≤ K0 ^ 2 * (A2 * B2) := by
        calc A2 ^ 2 ≤ (K0 * Real.sqrt (A2 * B2)) ^ 2 := pow_le_pow_left₀ hA0 hrem 2
          _ = K0 ^ 2 * (A2 * B2) := by
              rw [mul_pow, Real.sq_sqrt (mul_nonneg hA0 hB0)]
      nlinarith
  calc ∑ x ∈ cube d R, ((chebOp S (1 / 2) n).apply v x) ^ 2 = A2 :=
        Finset.sum_congr rfl fun x hx => by
          show _ = ((p x).eval (1 / 2)) ^ 2
          rw [hp_eval x hx]
    _ ≤ K0 ^ 2 * B2 := hmain

theorem extPt_mem_cube {R : ℕ} {x : Pt d} {n : ℤ} :
    extPt x n ∈ cube (d + 1) R ↔ x ∈ cube d R ∧ n ∈ Finset.Icc (-(R : ℤ)) R := by
  simp only [mem_cube_iff, Finset.mem_Icc]
  constructor
  · intro h
    refine ⟨fun k => ?_, ?_⟩
    · have := h (Fin.castSucc k); simpa [extPt] using this
    · have := h (Fin.last d); simpa [extPt] using this
  · rintro ⟨hx, hn⟩ k
    refine Fin.lastCases ?_ (fun i => ?_) k
    · simpa [extPt] using hn
    · simpa [extPt] using hx i

theorem init_extPt (x : Pt d) (n : ℤ) : Fin.init (extPt x n) = x := by
  simp [extPt]

theorem extPt_last (x : Pt d) (n : ℤ) : extPt x n (Fin.last d) = n := by
  simp [extPt]

/-- Sums over `Q_R^{d+1}` by slices. -/
theorem sum_cube_succ (R : ℕ) (g : Pt (d + 1) → ℝ) :
    ∑ y ∈ cube (d + 1) R, g y =
      ∑ n ∈ Finset.Icc (-(R : ℤ)) R, ∑ x ∈ cube d R, g (extPt x n) := by
  rw [← Finset.sum_product' (s := Finset.Icc (-(R : ℤ)) R) (t := cube d R)
    (f := fun n x => g (extPt x n))]
  symm
  refine Finset.sum_nbij' (fun p : ℤ × Pt d => extPt p.2 p.1)
    (fun y => (y (Fin.last d), Fin.init y)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_product] at hp
    exact extPt_mem_cube.mpr ⟨hp.2, hp.1⟩
  · intro y hy
    have hy' : extPt (Fin.init y) (y (Fin.last d)) ∈ cube (d + 1) R := by
      rw [extPt_init_last]; exact hy
    rw [extPt_mem_cube] at hy'
    rw [Finset.mem_product]
    exact ⟨hy'.2, hy'.1⟩
  · intro p _; simp [extPt_last, init_extPt]
  · intro y _; exact extPt_init_last y
  · intro p _; rfl

theorem abs_le_linfNorm {Q : Finset (Pt d)} (f : Pt d → ℝ) {x : Pt d} (hx : x ∈ Q) :
    |f x| ≤ linfNorm Q f := by
  unfold linfNorm
  have : ‖f x‖₊ ≤ Q.sup fun x => ‖f x‖₊ := Finset.le_sup (f := fun x => ‖f x‖₊) hx
  rw [← Real.norm_eq_abs]
  exact_mod_cast this

end PeriodicAux

open PeriodicAux

/-- Proof of Theorem 1.3, the display: take an integer `a ≥ 1` with `s_b = 0` outside `Q_a` and put
`R = N/(2a + 2)`. If `S^r v = 0` in `Q_{3N}^d` (`r ≥ 1`), then
`‖W‖_{L̲²(Q_R^{d+1})} ≤ C(S)^r ‖v‖_{L^∞(Q_{3N}^d)}`. -/
theorem extension_bound_S (S : Op d) (hS : S.IsSymm) (hσ : ∀ θ, 0 ≤ S.symbol θ) (a : ℕ)
    (ha : 1 ≤ a) (hsupp : S.coeff.support ⊆ cube d a) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ N : ℝ, 0 ≤ N → ∀ r : ℕ, 1 ≤ r → ∀ v : Pt d → ℝ,
      (∀ x ∈ cube d ⌊3 * N⌋₊, (S ^ r).apply v x = 0) →
      avgL2 (cube (d + 1) ⌊N / (2 * a + 2)⌋₊) (chebExt S v) ≤
        K ^ r * linfNorm (cube d ⌊3 * N⌋₊) v := by
  have _ := ha
  have hsup0 : 0 ≤ symbolSup S := (hσ 0).trans (symbol_le_symbolSup hS hσ 0)
  set K0 := 6 + 2 * symbolSup S with hK0
  have hK01 : 1 ≤ K0 := by linarith
  have ha1 : (1 : ℝ) ≤ (a : ℝ) + 1 := by linarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a)]
  refine ⟨K0 * ((a : ℝ) + 1) ^ d, one_le_mul_of_one_le_of_one_le hK01 (one_le_pow₀ ha1),
    fun N hN r hr v hv => ?_⟩
  set R := ⌊N / (2 * a + 2)⌋₊ with hRdef
  set n₀ := ⌊3 * N⌋₊ with hn₀
  set L := linfNorm (cube d n₀) v with hL
  have hL0 : 0 ≤ L := by unfold L linfNorm; exact NNReal.coe_nonneg _
  have hR : R + R * a ≤ n₀ := by
    have h1 : (R : ℝ) ≤ N / (2 * a + 2) := Nat.floor_le (by positivity)
    have h2 : ((R + R * a : ℕ) : ℝ) ≤ 3 * N := by
      push_cast
      have : (R : ℝ) * (1 + a) ≤ N / (2 * a + 2) * (1 + a) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      have h3 : N / (2 * a + 2) * (1 + a) = N / 2 := by field_simp; ring
      nlinarith
    exact Nat.le_floor h2
  -- the slices
  have hslice : ∀ n ∈ Finset.Icc (-(R : ℤ)) R,
      ∑ x ∈ cube d R, (chebExt S v (extPt x n)) ^ 2 ≤
        (K0 ^ (r - 1)) ^ 2 * ∑ x ∈ cube d (R + R * a), v x ^ 2 := by
    intro n hn
    have hn' : (|n|).natAbs ≤ R := by
      rw [Finset.mem_Icc] at hn
      rw [Int.natAbs_abs]; omega
    have := slice_bound_S S hS hσ hsupp v hr hR hv |n| hn'
    simpa only [chebExt, init_extPt, extPt_last] using this
  have hB : ∑ x ∈ cube d (R + R * a), v x ^ 2 ≤ ((2 * (R : ℝ) + 1) * ((a : ℝ) + 1)) ^ d * L ^ 2 := by
    calc ∑ x ∈ cube d (R + R * a), v x ^ 2 ≤ ∑ _x ∈ cube d (R + R * a), L ^ 2 :=
          Finset.sum_le_sum fun x hx => by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _)
              (abs_le_linfNorm v (cube_mono hR hx)) 2
      _ = (2 * ((R + R * a : ℕ) : ℝ) + 1) ^ d * L ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul, LSA.Prob.card_cube]
      _ ≤ ((2 * (R : ℝ) + 1) * ((a : ℝ) + 1)) ^ d * L ^ 2 := by
          gcongr
          push_cast
          nlinarith [(Nat.cast_nonneg R : (0 : ℝ) ≤ R), (Nat.cast_nonneg a : (0 : ℝ) ≤ a)]
  have hsum : ∑ y ∈ cube (d + 1) R, (chebExt S v y) ^ 2 ≤
      (2 * (R : ℝ) + 1) * ((K0 ^ (r - 1)) ^ 2 *
        (((2 * (R : ℝ) + 1) * ((a : ℝ) + 1)) ^ d * L ^ 2)) := by
    rw [sum_cube_succ]
    calc ∑ n ∈ Finset.Icc (-(R : ℤ)) R, ∑ x ∈ cube d R, (chebExt S v (extPt x n)) ^ 2
        ≤ ∑ _n ∈ Finset.Icc (-(R : ℤ)) R, (K0 ^ (r - 1)) ^ 2 *
            (((2 * (R : ℝ) + 1) * ((a : ℝ) + 1)) ^ d * L ^ 2) :=
          Finset.sum_le_sum fun n hn => (hslice n hn).trans
            (mul_le_mul_of_nonneg_left hB (by positivity))
      _ = _ := by
          rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
          congr 1
          have : ((R : ℤ) + 1 - -(R : ℤ)).toNat = 2 * R + 1 := by omega
          rw [this]; push_cast; ring
  have hcard : ((cube (d + 1) R).card : ℝ) = (2 * (R : ℝ) + 1) ^ (d + 1) := LSA.Prob.card_cube _ _
  have hRpos : (0 : ℝ) < 2 * (R : ℝ) + 1 := by positivity
  unfold avgL2
  rw [hcard]
  have hKr : 0 ≤ (K0 * ((a : ℝ) + 1) ^ d) ^ r * L := by positivity
  rw [← Real.sqrt_sq hKr]
  refine Real.sqrt_le_sqrt ?_
  calc ((2 * (R : ℝ) + 1) ^ (d + 1))⁻¹ * ∑ y ∈ cube (d + 1) R, (chebExt S v y) ^ 2
      ≤ ((2 * (R : ℝ) + 1) ^ (d + 1))⁻¹ * ((2 * (R : ℝ) + 1) * ((K0 ^ (r - 1)) ^ 2 *
          (((2 * (R : ℝ) + 1) * ((a : ℝ) + 1)) ^ d * L ^ 2))) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (K0 ^ (r - 1)) ^ 2 * ((a : ℝ) + 1) ^ d * L ^ 2 := by
        rw [mul_pow, pow_succ]
        field_simp
    _ ≤ (K0 ^ r) ^ 2 * (((a : ℝ) + 1) ^ d) ^ (r * 2) * L ^ 2 := by
        have h1 : (K0 ^ (r - 1)) ^ 2 ≤ (K0 ^ r) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ hK01 (by omega)) 2
        have h2 : ((a : ℝ) + 1) ^ d ≤ (((a : ℝ) + 1) ^ d) ^ (r * 2) :=
          le_self_pow₀ (one_le_pow₀ ha1) (by omega)
        gcongr
    _ = ((K0 * ((a : ℝ) + 1) ^ d) ^ r * L) ^ 2 := by
        rw [mul_pow _ L 2, mul_pow K0 _ r, mul_pow (K0 ^ r) _ 2, ← pow_mul (((a : ℝ) + 1) ^ d) r 2]


namespace PeriodicAux

/-- The substitution `x_{d+1} = 0` (restriction of a polynomial on `ℤ^{d+1}` to `n = 0`). -/
def restrictSubst : Fin (d + 1) → MvPolynomial (Fin d) ℝ :=
  Fin.snoc (α := fun _ => MvPolynomial (Fin d) ℝ) (fun i => MvPolynomial.X i) 0

theorem totalDegree_restrictSubst (j : Fin (d + 1)) :
    (restrictSubst j : MvPolynomial (Fin d) ℝ).totalDegree ≤ 1 := by
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp [restrictSubst]
  · simp [restrictSubst, MvPolynomial.totalDegree_X]

theorem totalDegree_restrict (P : MvPolynomial (Fin (d + 1)) ℝ) :
    (MvPolynomial.aeval restrictSubst P).totalDegree ≤ P.totalDegree := by
  rw [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq']
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.algebraMap_eq, MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  calc ∑ i, (restrictSubst i ^ s i).totalDegree ≤ ∑ i, s i :=
        Finset.sum_le_sum fun i _ => (MvPolynomial.totalDegree_pow _ _).trans
          (by nlinarith [totalDegree_restrictSubst (d := d) i])
    _ = s.sum fun _ e => e := (Finsupp.sum_fintype s (fun _ e => e) (fun _ => rfl)).symm
    _ ≤ P.totalDegree := MvPolynomial.le_totalDegree hs

theorem evalZ_restrict (P : MvPolynomial (Fin (d + 1)) ℝ) (x : Pt d) :
    evalZ (MvPolynomial.aeval restrictSubst P) x = evalZ P (extPt x 0) := by
  have h : (fun j => MvPolynomial.aeval (fun i => (x i : ℝ)) (restrictSubst j)) =
      fun j => ((extPt x 0 j : ℤ) : ℝ) := by
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j <;> simp [restrictSubst, extPt]
  unfold evalZ
  calc MvPolynomial.eval (fun i => (x i : ℝ)) (MvPolynomial.aeval restrictSubst P)
      = MvPolynomial.aeval (fun i => (x i : ℝ)) (MvPolynomial.aeval restrictSubst P) := rfl
    _ = MvPolynomial.aeval (fun j => MvPolynomial.aeval (fun i => (x i : ℝ)) (restrictSubst j)) P :=
        MvPolynomial.comp_aeval_apply (f := restrictSubst)
          (φ := MvPolynomial.aeval fun i => (x i : ℝ)) (p := P)
    _ = _ := by rw [h]; rfl

theorem extPt_zero_mem_cube {n : ℕ} {x : Pt d} (hx : x ∈ cube d n) : extPt x 0 ∈ cube (d + 1) n :=
  extPt_mem_cube.mpr ⟨hx, by simp⟩

end PeriodicAux

open PeriodicAux

/-- **Lemma 3.1 for `S`** (proof of Theorem 1.3): for `S` with real symmetric coefficients, `S1 = 0`
and the symbol bound of Lemma 5.1, the conclusion of Lemma 3.1 holds with `ρ = ρ(S, α) > 0`. -/
theorem lemma_3_1_S (hd : 1 ≤ d) (S : Op d) (hS : S.IsSymm) (h1 : S.apply (fun _ => (1 : ℝ)) = 0)
    {c : ℝ} (hc : 0 < c) (hb : SymbolBound S c) :
    ∀ α : ℝ, 0 < α → α < 1 → ∃ ρ : ℝ, 0 < ρ ∧ ∃ N₀ : ℝ, PolyApprox S α ρ N₀ := by
  intro α hα hα1
  have hσ : ∀ θ, 0 ≤ S.symbol θ := symbol_nonneg_of_bound h1 hc hb
  obtain ⟨a', ha'⟩ := exists_cube_superset S.coeff.support
  set a := a' + 1 with ha
  have hsupp : S.coeff.support ⊆ cube d a := ha'.trans (cube_mono (by omega))
  -- the extension bound
  obtain ⟨K, hK1, hK⟩ := extension_bound_S S hS hσ a (by omega) hsupp
  -- the polynomial approximation for `S + L₁` on `ℤ^{d+1}`
  obtain ⟨hS', h1', c', hc', hb'⟩ := symbolBound_lift_add S hS h1 hc hb
  have hK2 : 0 < K ^ 2 := by positivity
  set α' := α / K ^ 2 with hα'
  have hα'0 : 0 < α' := by positivity
  have hα'1 : α' < 1 := by
    rw [hα', div_lt_one hK2]
    calc α < 1 := hα1
      _ ≤ K ^ 2 := one_le_pow₀ hK1
  obtain ⟨c₂, hc₂, R₀, hR₀⟩ :=
    lemma_2_1_tw (by omega : 1 ≤ d + 1) (liftOp S + extLap d) hS' h1' hc' hb' α' hα'0 hα'1
  set A : ℝ := 6 * (a : ℝ) + 6 with hA
  have hApos : 0 < A := by positivity
  refine ⟨c₂ / A, by positivity, max (A * R₀) 0, ?_⟩
  intro N hN m r hm hmρ hr hrm v hv
  have hN0 : 0 ≤ N := (le_max_right _ _).trans hN
  set R' := N / A with hR'
  have hR'R₀ : R₀ ≤ R' := by
    rw [hR', le_div_iff₀ hApos, mul_comm]; exact (le_max_left _ _).trans hN
  have hρN : c₂ / A * N = c₂ * R' := by rw [hR']; ring
  have hmR : (m : ℝ) ≤ c₂ * R' := hρN ▸ hmρ
  obtain ⟨P, hPdeg, hP⟩ := hR₀ R' hR'R₀ m hm hmR (chebExt S v) fun y _ => cheb_S_harmonic S v y
  have h3R : ⌊3 * R'⌋₊ = ⌊N / (2 * (a : ℝ) + 2)⌋₊ := by
    congr 1
    rw [hR', hA]
    field_simp
    ring
  have hext := hK N hN0 r hr v hv
  rw [← h3R] at hext
  refine ⟨MvPolynomial.aeval restrictSubst P, (totalDegree_restrict P).trans hPdeg, fun x hx => ?_⟩
  rw [evalZ_restrict]
  have hy : extPt x 0 ∈ cube (d + 1) ⌊c₂ * R'⌋₊ := by
    rw [← hρN]; exact extPt_zero_mem_cube hx
  have h := hP (extPt x 0) hy
  rw [chebExt_zero] at h
  set L := linfNorm (cube d ⌊3 * N⌋₊) v
  have hL0 : 0 ≤ L := by unfold L linfNorm; exact NNReal.coe_nonneg _
  have hKr : K ^ r ≤ (K ^ 2) ^ m := by
    rw [← pow_mul]; exact pow_le_pow_right₀ hK1 (by omega)
  calc |v x - evalZ P (extPt x 0)| ≤ α' ^ m * avgL2 (cube (d + 1) ⌊3 * R'⌋₊) (chebExt S v) := h
    _ ≤ α' ^ m * (K ^ r * L) := mul_le_mul_of_nonneg_left hext (by positivity)
    _ = α ^ m * (K ^ r / (K ^ 2) ^ m) * L := by rw [hα', div_pow]; field_simp
    _ ≤ α ^ m * 1 * L := by
        gcongr
        rw [div_le_one (by positivity)]; exact hKr
    _ = α ^ m * L := by ring

namespace PeriodicAux

/-- Shrinking `ρ` (and taking `N₀ ≥ 0`) preserves the conclusion of Lemma 3.1. -/
theorem polyApprox_mono {S : Op d} {α ρ ρ' N₀ : ℝ} (hA : PolyApprox S α ρ N₀) (hρ' : ρ' ≤ ρ) :
    PolyApprox S α ρ' (max N₀ 0) := by
  intro N hN m r hm hmρ hr hrm v hv
  have hN0 : 0 ≤ N := (le_max_right _ _).trans hN
  have hle : ρ' * N ≤ ρ * N := mul_le_mul_of_nonneg_right hρ' hN0
  obtain ⟨P, hP, hPx⟩ := hA N ((le_max_left _ _).trans hN) m r hm (hmρ.trans hle) hr hrm v hv
  exact ⟨P, hP, fun x hx => hPx x (cube_mono (Nat.floor_mono hle) hx)⟩

end PeriodicAux

open PeriodicAux

/-- **Theorem 1.3.** Let `G`, the conductances and the action be as above, and fix `o ∈ V`. There
are `ρ > 0` and `b > 0` such that for every `p ∈ (0, 1]` there are `κ > 0` and `N₀` with the
following property. Let `N ≥ N₀`, let `u : V → ℝ` be harmonic, and suppose that, for some `j`, at
least a fraction `p` of the pairs `{x, x + e_j} ⊂ Q_{ρN}` satisfy (1.1) for the function
`x ↦ u(τ_x o)`. Then `|u(τ_x o)| > e^{bpN}` for at least a fraction `κ` of the sites `x ∈ Q_{3N}`. -/
theorem theorem_1_3 (hd : 1 ≤ d) {ι : Type} [Fintype ι] (G : Network d ι) (hG : G.Connected)
    (o : Pt d × ι) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ b : ℝ, 0 < b ∧ ∀ p : ℝ, 0 < p → p ≤ 1 →
      ∃ κ : ℝ, 0 < κ ∧ ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
        ∀ u : Pt d × ι → ℝ, (∀ v, G.normLap u v = 0) → ∀ j : Fin d,
          AtLeastFraction (edgesIn (cube d ⌊ρ * N⌋₊) j) (SignPair (fun x => u (o.1 + x, o.2)) j) p →
          AtLeastFraction (cube d ⌊3 * N⌋₊) (fun x => Real.exp (b * p * N) < |u (o.1 + x, o.2)|)
            κ := by
  classical
  haveI : Nonempty ι := ⟨o.2⟩
  -- Lemma 5.1, and Lemma 3.1 for `S = det H` at `α = 1/2`
  obtain ⟨hS, h1, ⟨c, hc, hb⟩, hharm⟩ := lemma_5_1 hd G hG
  obtain ⟨ρ₀, hρ₀, N₁, hA⟩ := lemma_3_1_S hd G.D hS h1 hc hb (1 / 2) (by norm_num) (by norm_num)
  set ρ := min ρ₀ (1 / 4) with hρ
  have hρpos : 0 < ρ := lt_min hρ₀ (by norm_num)
  have hA' := polyApprox_mono hA (min_le_left ρ₀ (1 / 4))
  -- the proof of Theorem 1.2 applied to `u_i`, with `S u_i = 0`
  have hgrowth := growth_of_approx hd G.D hρpos (min_le_right _ _) hA'
  refine ⟨ρ, hρpos, ρ * Real.log 2 / 8, by positivity, fun p hp hp1 => ?_⟩
  obtain ⟨κ, hκ, hs⟩ := hgrowth p hp hp1
  obtain ⟨N₀, hN₀⟩ := hs 1 le_rfl
  refine ⟨κ, hκ, N₀, fun N hN u hu j hfrac => ?_⟩
  refine hN₀ N hN (fun x => u (o.1 + x, o.2)) (fun x => ?_) j hfrac
  rw [pow_one]
  calc G.D.apply (fun x => u (o.1 + x, o.2)) x = G.D.apply (fun y => u (y + o.1, o.2)) x := by
        congr 1; funext y; rw [add_comm]
    _ = G.D.apply (fun z => u (z, o.2)) (x + o.1) := Op.apply_shift G.D (fun z => u (z, o.2)) o.1 x
    _ = 0 := by rw [hharm u hu o.2, Pi.zero_apply]

/-- **Corollary 1.4.** Let `G`, the conductances and the action be as above, and let `h` be a
stationary random harmonic function on `G`. Then almost surely `h(v) = h(w)` for all `v, w ∈ V`. -/
theorem corollary_1_4 (hd : 1 ≤ d) {ι : Type} [Fintype ι] [Nonempty ι] (G : Network d ι)
    (hG : G.Connected)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → Pt d × ι → ℝ) (hmeas : ∀ v, Measurable fun ω => h ω v)
    (hstat : ∀ a : Pt d, P.map (fun ω v => h ω (v.1 + a, v.2)) = P.map h)
    (hharm : ∀ᵐ ω ∂P, ∀ v, G.normLap (h ω) v = 0) :
    ∀ᵐ ω ∂P, ∀ v w, h ω v = h ω w := by
  -- every orbit has positive weight, since `(0, i)` and `(e_1, i)` are joined by a path
  have hw : ∀ i, 0 < G.weight i := by
    intro i
    set j : Fin d := ⟨0, hd⟩
    have hne : ((0 : Pt d), i) ≠ (unitVec j, i) := by
      intro he
      have := congrFun (congrArg Prod.fst he) j
      simp [unitVec] at this
    rcases (hG (0, i) (unitVec j, i)).cases_head with he | ⟨w, hadj, -⟩
    · exact absurd he hne
    · have hb : w.1 - 0 ∈ cube d G.R := G.finiteRange _ _ _ hadj.ne'
      calc 0 < G.c i w.2 (w.1 - 0) := hadj
        _ ≤ ∑ b ∈ cube d G.R, G.c i w.2 b :=
            Finset.single_le_sum (fun b _ => G.nonneg i w.2 b) hb
        _ ≤ G.weight i := Finset.single_le_sum (f := fun k => ∑ b ∈ cube d G.R, G.c i k b)
            (fun k _ => Finset.sum_nonneg fun b _ => G.nonneg i k b) (Finset.mem_univ w.2)
  -- each orbit function `h_i` is almost surely constant, by the deduction of Theorem 1.1
  -- with Theorem 1.3 in place of Theorem 1.2
  have horbit : ∀ i, ∀ᵐ ω ∂P, ∀ x, h ω (x, i) = h ω (0, i) := by
    intro i
    set 𝒰 : Set (Pt d → ℝ) :=
      {f | ∃ u : Pt d × ι → ℝ, (∀ v, G.normLap u v = 0) ∧ f = fun x => u (x, i)} with h𝒰def
    have h𝒰 : ∀ f ∈ 𝒰, ∀ t a : ℝ, 0 < a → (fun x => (f x - t) / a) ∈ 𝒰 := by
      rintro f ⟨u, hu, rfl⟩ t a ha
      refine ⟨fun v => (u v - t) / a, fun v => ?_, rfl⟩
      have hu' := hu v
      simp only [Network.normLap, Network.lap] at hu' ⊢
      have : ∑ k, ∑ b ∈ cube d G.R, G.c v.2 k b * ((u (v.1 + b, k) - t) / a - (u v - t) / a) =
          (∑ k, ∑ b ∈ cube d G.R, G.c v.2 k b * (u (v.1 + b, k) - u v)) / a := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun b _ => ?_
        field_simp
        ring
      rw [this, mul_div_assoc', hu', zero_div]
    obtain ⟨ρ, hρ, b, hb, hT⟩ := theorem_1_3 hd G hG ((0 : Pt d), i)
    have hgrowth : ∀ p : ℝ, 0 < p → p ≤ 1 → ∃ κ : ℝ, 0 < κ ∧ ∃ g : ℝ → ℝ,
        Filter.Tendsto g Filter.atTop Filter.atTop ∧ ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → ∀ f ∈ 𝒰,
          ∀ j : Fin d, AtLeastFraction (edgesIn (cube d ⌊ρ * N⌋₊) j) (SignPair f j) p →
            AtLeastFraction (cube d ⌊3 * N⌋₊) (fun x => g N < |f x|) κ := by
      intro p hp hp1
      obtain ⟨κ, hκ, N₀, hN₀⟩ := hT p hp hp1
      refine ⟨κ, hκ, fun N => Real.exp (b * p * N), ?_, N₀, ?_⟩
      · exact Real.tendsto_exp_atTop.comp
          (Filter.tendsto_id.const_mul_atTop (by positivity : 0 < b * p))
      · rintro N hN f ⟨u, hu, rfl⟩ j hfrac
        have := hN₀ N hN u hu j (by simpa only [zero_add] using hfrac)
        simpa only [zero_add] using this
    have hhm : Measurable h := measurable_pi_lambda _ hmeas
    have hpair : ∀ (j : Fin d) (x : Pt d),
        P.map (fun ω => (h ω (x, i), h ω (x + unitVec j, i))) =
          P.map (fun ω => (h ω (0, i), h ω (unitVec j, i))) := by
      intro j x
      set π : (Pt d × ι → ℝ) → ℝ × ℝ := fun F => (F (0, i), F (unitVec j, i)) with hπ
      have hπm : Measurable π := (measurable_pi_apply _).prodMk (measurable_pi_apply _)
      have hsm : Measurable fun ω => fun v : Pt d × ι => h ω (v.1 + x, v.2) :=
        measurable_pi_lambda _ fun v => hmeas _
      have e1 : (fun ω => (h ω (x, i), h ω (x + unitVec j, i))) =
          π ∘ fun ω => fun v : Pt d × ι => h ω (v.1 + x, v.2) := by
        funext ω; simp [hπ, add_comm]
      have e2 : (fun ω => (h ω (0, i), h ω (unitVec j, i))) = π ∘ h := rfl
      rw [e1, e2, ← Measure.map_map hπm hsm, hstat x, Measure.map_map hπm hhm]
    exact deduction 𝒰 h𝒰 hρ hgrowth P (fun ω x => h ω (x, i)) (fun x => hmeas (x, i)) hpair
      (hharm.mono fun ω hω => ⟨h ω, hω, rfl⟩)
  -- the orbit values are harmonic for the irreducible chain on the orbits (Levin–Peres 1.16)
  have hall : ∀ᵐ ω ∂P, ∀ i, ∀ x, h ω (x, i) = h ω (0, i) := ae_all_iff.mpr horbit
  filter_upwards [hall, hharm] with ω hω hωh
  obtain ⟨hnn, hsum, hirr⟩ := LSA.orbitTransition_irreducible G hG hw
  have hf : ∀ i, ∑ k, G.orbitTransition i k * h ω (0, k) = h ω (0, i) := by
    intro i
    have hl := hωh ((0 : Pt d), i)
    simp only [Network.normLap] at hl
    have hlap : G.lap (h ω) ((0 : Pt d), i) = 0 :=
      (mul_eq_zero.mp hl).resolve_left (inv_ne_zero (hw i).ne')
    simp only [Network.lap, zero_add] at hlap
    simp only [hω] at hlap
    have hlap' : ∑ k, (∑ b ∈ cube d G.R, G.c i k b) * h ω (0, k) = G.weight i * h ω (0, i) := by
      have : ∑ k, ∑ b ∈ cube d G.R, G.c i k b * (h ω (0, k) - h ω (0, i)) =
          ∑ k, (∑ b ∈ cube d G.R, G.c i k b) * h ω (0, k) - G.weight i * h ω (0, i) := by
        simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul, Network.weight]
      linarith
    simp only [Network.orbitTransition, mul_assoc, ← Finset.mul_sum]
    rw [hlap', ← mul_assoc, inv_mul_cancel₀ (hw i).ne', one_mul]
  have hconst := LSA.harmonic_const_of_irreducible _ hnn hsum hirr (fun i => h ω (0, i)) hf
  rintro ⟨x, i⟩ ⟨y, k⟩
  rw [hω i x, hω k y]
  exact hconst i k

end StationaryHarmonic.Homogenization
