import StationaryHarmonic.LSA.Defs
import StationaryHarmonic.Determinant

/-!
# Lemma 2.1: the scalar equation and the energy bound

The numbers in this file (Lemma 2.1, (2.1)) are those of the text this proof was first written from, not of the paper.

Section 2: Lemma 2.1 and its proof. The orbits are indexed by a finite type `ι` with
`s = #ι` elements, and `ℛ` is the commutative ring `Op d = ℝ[ℤ^d]`, with the involution
`* : T^b ↦ T^{-b}` (`Network.DetAux.negE`). `S = det L` is `Network.D`.

* `cauchyBinet`: the Cauchy–Binet formula (Stanley, Theorem 9.4): for an `s × n` matrix `U` and an
  `n × s` matrix `W` over a commutative ring, `det (U W) = Σ_J det (U^J) det (W_J)` over the
  `s`-element subsets `J` of `{1, …, n}`. Expanding `det (U W)` by multilinearity gives a sum over
  all maps `p : {1, …, s} → {1, …, n}`; the maps that are not injective contribute zero, and the
  injective maps with image `J` are the `s!` maps `p_J ∘ σ`, `p_J` the increasing enumeration of
  `J`, whose terms sum to `det (U^J) det (W_J)`.
* `energy_bound`: Lemma 2.1(ii), estimate (2.1). Let `ℰ` be the finite set of triples
  `e = (i, b, k)` with `c_e = c((0, i), (b, k)) > 0` (`EnergyAux.edges`), and `B` the `ℰ × s`
  matrix over `ℛ` with `(B u)_e = √(c_e / 2) (T^b u_k - u_i)` (`EnergyAux.incB`). Then
  `L = B* B` (`EnergyAux.L_eq`). The Cauchy–Binet formula, with `ℰ` and the orbits numbered,
  gives `S = Σ_J M_J* M_J` with `M_J = det B_J` (`EnergyAux.D_decomp`), so
  `⟨u, S u⟩ = Σ_J ‖M_J u‖²` (`EnergyAux.pairing_decomp`). Telescoping along paths from `(0, i₀)`
  factors the matrix `W : g ↦ ((g_l - g_{i₀})_{l ≠ i₀}, D_j g_{i₀})` as `W = U B`
  (`EnergyAux.row_exists`), and `det W = D_j` (`EnergyAux.det_targetRow`); the Cauchy–Binet
  formula gives `D_j = Σ_J a_J M_J` with `a_J = det U^J` (`EnergyAux.fwd_decomp`), and the
  Cauchy–Schwarz inequality gives (2.1) (`EnergyAux.fwd_bound`), with `Σ_J K(a_J)` in place of the
  sum of the squared operator norms of the `a_J`, where `K(a) = #supp a · Σ_b a_b² ≥ ‖a‖²`
  (`EnergyAux.opConst`, `EnergyAux.apply_sq_le`).
* `lemma_2_1`: Lemma 2.1. Part (i) is `Network.D_apply_eq_zero` (the adjugate identity),
  `Network.D_symbol_zero` and `Network.D_isSymm`; part (ii) is `energy_bound`, and for
  `u = 1_{0}` it gives `2 = ‖D_j u‖₂² ≤ C₀ ⟨u, S u⟩`, so `S ≠ 0`.
-/

noncomputable section

open Finset

namespace StationaryHarmonic.LSA

/-! ### The Cauchy–Binet formula -/

namespace EnergyAux

variable {m n R : Type*} [Fintype m] [DecidableEq m] [Fintype n] [CommRing R]

/-- Expansion of `det (A B)` by multilinearity in the columns of `A B`:
`det (A B) = Σ_{p : m → n} det A^p ∏_i B_{p i, i}`, where `A^p` has the columns `p i` of `A`. -/
theorem det_mul_eq_sum_fun (A : Matrix m n R) (B : Matrix n m R) :
    (A * B).det = ∑ p : m → n, (A.submatrix id p).det * ∏ i, B (p i) i := by
  simp only [Matrix.det_apply', Matrix.mul_apply, Finset.prod_univ_sum, Finset.mul_sum,
    Fintype.piFinset_univ, Matrix.submatrix_apply, id, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.prod_mul_distrib, mul_assoc]

end EnergyAux

/-- The Cauchy–Binet formula (Stanley, *Algebraic Combinatorics*, Theorem 9.4; proof of
Lemma 2.1): for an `s × n` matrix `U` and an `n × s` matrix `W` over a commutative ring,
`det (U W) = Σ_J det (U^J) det (W_J)`, where `J` ranges over the `s`-element subsets of
`{1, …, n}` (the empty sum being zero) and `U^J`, `W_J` consist of the columns of `U` and the rows
of `W` indexed by `J`, in increasing order. -/
theorem cauchyBinet {R : Type*} [CommRing R] {s n : ℕ} (U : Matrix (Fin s) (Fin n) R)
    (W : Matrix (Fin n) (Fin s) R) :
    (U * W).det = ∑ J : {J : Finset (Fin n) // J.card = s},
      (U.submatrix id (J.1.orderEmbOfFin J.2)).det * (W.submatrix (J.1.orderEmbOfFin J.2) id).det := by
  -- the term of the map `p` in the expansion of `det (U W)`
  set g : (Fin s → Fin n) → R := fun p => (U.submatrix id p).det * ∏ i, W (p i) i with hg
  -- the terms of the maps `p_J ∘ σ` sum to `det (U^J) det (W_J)`
  have hJ : ∀ J : {J : Finset (Fin n) // J.card = s},
      (U.submatrix id (J.1.orderEmbOfFin J.2)).det *
        (W.submatrix (J.1.orderEmbOfFin J.2) id).det =
      ∑ σ : Equiv.Perm (Fin s), g (J.1.orderEmbOfFin J.2 ∘ σ) := by
    intro J
    rw [Matrix.det_apply' (W.submatrix _ id), Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have h1 : U.submatrix id (J.1.orderEmbOfFin J.2 ∘ σ) =
        (U.submatrix id (J.1.orderEmbOfFin J.2)).submatrix id σ := rfl
    rw [hg]
    simp only [h1, Matrix.det_permute', Matrix.submatrix_apply, id, Function.comp]
    ring
  rw [EnergyAux.det_mul_eq_sum_fun, Finset.sum_congr rfl fun J _ => hJ J,
    ← Fintype.sum_prod_type']
  -- maps that are not injective contribute zero (two equal columns)
  have hinj : ∀ p : Fin s → Fin n, g p ≠ 0 → Function.Injective p := by
    intro p hp i i' hii'
    by_contra hne
    refine hp ?_
    rw [hg]
    simp only
    rw [Matrix.det_zero_of_column_eq hne fun k => by simp [hii'], zero_mul]
  -- `(J, σ) ↦ p_J ∘ σ` is a bijection onto the injective maps
  symm
  refine Finset.sum_bij_ne_zero (fun x _ _ => x.1.1.orderEmbOfFin x.1.2 ∘ x.2)
    (fun _ _ _ => mem_univ _) ?_ ?_ (fun _ _ _ => rfl)
  · rintro ⟨⟨J, hJ⟩, σ⟩ _ _ ⟨⟨J', hJ'⟩, σ'⟩ _ _ h
    have hJJ : J = J' := by
      have := congrArg Set.range h
      simp only [Set.range_comp, Set.range_eq_univ.mpr σ.surjective,
        Set.range_eq_univ.mpr σ'.surjective, Set.image_univ, Finset.range_orderEmbOfFin] at this
      exact_mod_cast this
    subst hJJ
    have hσ : σ = σ' := by
      ext i
      have := congrFun h i
      simp only [Function.comp] at this
      exact congrArg Fin.val ((J.orderEmbOfFin hJ).injective this)
    rw [hσ]
  · intro p _ hp
    have hpi := hinj p hp
    set J := univ.image p with hJdef
    have hJ : J.card = s := by rw [card_image_of_injective _ hpi, card_univ, Fintype.card_fin]
    have hmem : ∀ i, p i ∈ J := fun i => mem_image_of_mem p (mem_univ i)
    let τ : Fin s → Fin s := fun i => (J.orderIsoOfFin hJ).symm ⟨p i, hmem i⟩
    have hτ : ∀ i, J.orderEmbOfFin hJ (τ i) = p i := by
      intro i
      rw [← Finset.coe_orderIsoOfFin_apply]
      simp [τ]
    have hτinj : Function.Injective τ := by
      intro i i' h
      apply hpi
      rw [← hτ i, ← hτ i', h]
    refine ⟨(⟨J, hJ⟩, Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hτinj)),
      mem_univ _, ?_, ?_⟩
    · have : (J.orderEmbOfFin hJ ∘ Equiv.ofBijective τ
          (Finite.injective_iff_bijective.mp hτinj)) = p := funext hτ
      change g _ ≠ 0
      rwa [this]
    · exact funext hτ

/-! ### Helpers for Lemma 2.1(ii) (namespace `EnergyAux`) -/

namespace EnergyAux

/-! #### Sums over `ℤ^d` and the action of operators -/

open Network.DetAux Function

variable {d : ℕ}

/-- Translates of finitely supported functions are finitely supported. -/
theorem shift_hasFiniteSupport {u : Pt d → ℝ} (hu : u.HasFiniteSupport) (b : Pt d) :
    (fun x => u (x + b)).HasFiniteSupport :=
  hu.comp_of_injective (add_left_injective b)

/-- `S u` is finitely supported when `u` is. -/
theorem apply_hasFiniteSupport (S : Op d) {u : Pt d → ℝ} (hu : u.HasFiniteSupport) :
    (S.apply u).HasFiniteSupport := by
  have : S.apply u = fun x => ∑ b ∈ S.coeff.support, S.coeff b * u (x + b) := rfl
  rw [this]
  refine HasFiniteSupport.sum (fun b => ?_) _
  exact HasFiniteSupport.mul_right (fun _ => S.coeff b) (shift_hasFiniteSupport hu b)

/-- Sums over `ℤ^d` are translation invariant. -/
theorem finsum_shift (f : Pt d → ℝ) (b : Pt d) : ∑ᶠ x, f (x + b) = ∑ᶠ x, f x :=
  finsum_comp_equiv (Equiv.addRight b)

/-- `(M* v)(x) = Σ_b M_b v(x - b)`. -/
theorem negE_apply (M : Op d) (v : Pt d → ℝ) (x : Pt d) :
    Op.apply (negE M) v x = ∑ b ∈ M.coeff.support, M.coeff b * v (x - b) := by
  unfold Op.apply
  refine Finset.sum_nbij' (fun b => -b) (fun b => -b) ?_ ?_ ?_ ?_ ?_
  · intro b hb
    simp only [Finsupp.mem_support_iff, negE_coeff] at hb ⊢
    exact hb
  · intro b hb
    simp only [Finsupp.mem_support_iff, negE_coeff, neg_neg] at hb ⊢
    exact hb
  · intro b _; simp
  · intro b _; simp
  · intro b _
    rw [negE_coeff, sub_neg_eq_add]

/-- `*` is the adjoint: `⟨u, M* v⟩ = ⟨M u, v⟩` for finitely supported `u`. -/
theorem adjoint (M : Op d) {u : Pt d → ℝ} (hu : u.HasFiniteSupport) (v : Pt d → ℝ) :
    ∑ᶠ x, u x * Op.apply (negE M) v x = ∑ᶠ x, M.apply u x * v x := by
  simp only [negE_apply, Finset.mul_sum]
  rw [finsum_sum_comm]
  · simp only [Op.apply, Finset.sum_mul]
    rw [finsum_sum_comm]
    · refine Finset.sum_congr rfl fun b _ => ?_
      rw [← finsum_shift _ b]
      refine finsum_congr fun x => ?_
      rw [add_sub_cancel_right]
      ring
    · intro b _
      exact HasFiniteSupport.mul_left
        (HasFiniteSupport.mul_right (fun _ => M.coeff b) (shift_hasFiniteSupport hu b)) v
  · intro b _
    exact HasFiniteSupport.mul_left hu _

/-- Products with a finitely supported left factor are finitely supported. -/
theorem mul_left_hfs {u : Pt d → ℝ} (hu : u.HasFiniteSupport) (g : Pt d → ℝ) :
    (fun x => u x * g x).HasFiniteSupport :=
  HasFiniteSupport.mul_left hu g

/-- Squares of finitely supported functions are finitely supported. -/
theorem sq_hasFiniteSupport {g : Pt d → ℝ} (hg : g.HasFiniteSupport) :
    (fun x => g x ^ 2).HasFiniteSupport :=
  Set.Finite.subset hg fun x hx => by
    simp only [Function.mem_support, ne_eq, pow_eq_zero_iff, OfNat.ofNat_ne_zero,
      not_false_eq_true] at hx ⊢
    exact hx

/-- The constant `K(a) = #supp a · Σ_b a_b²`, a bound for the squared operator norm of `a` on
`L²(ℤ^d)` (`apply_sq_le`). -/
def opConst (a : Op d) : ℝ := a.coeff.support.card * ∑ b ∈ a.coeff.support, a.coeff b ^ 2

theorem opConst_nonneg (a : Op d) : 0 ≤ opConst a := by
  unfold opConst; positivity

/-- `a` is bounded on `L²(ℤ^d)`: `‖a f‖₂² ≤ K(a) ‖f‖₂²`. -/
theorem apply_sq_le (a : Op d) {f : Pt d → ℝ} (hf : f.HasFiniteSupport) :
    ∑ᶠ x, a.apply f x ^ 2 ≤ opConst a * ∑ᶠ x, f x ^ 2 := by
  have hterm : ∀ b, (fun x => (a.coeff b * f (x + b)) ^ 2).HasFiniteSupport := fun b =>
    sq_hasFiniteSupport
      (HasFiniteSupport.mul_right (fun _ => a.coeff b) (shift_hasFiniteSupport hf b))
  calc ∑ᶠ x, a.apply f x ^ 2
      ≤ ∑ᶠ x, (a.coeff.support.card : ℝ) *
          ∑ b ∈ a.coeff.support, (a.coeff b * f (x + b)) ^ 2 := by
        refine finsum_le_finsum' (sq_hasFiniteSupport (apply_hasFiniteSupport a hf)) ?_ ?_
        · exact HasFiniteSupport.mul_right _ (HasFiniteSupport.sum hterm _)
        · intro x
          exact sq_sum_le_card_mul_sum_sq
    _ = (a.coeff.support.card : ℝ) * ∑ b ∈ a.coeff.support, a.coeff b ^ 2 * ∑ᶠ x, f x ^ 2 := by
        rw [← mul_finsum, finsum_sum_comm _ _ fun b _ => hterm b]
        refine congrArg _ (Finset.sum_congr rfl fun b _ => ?_)
        rw [mul_finsum, ← finsum_shift (fun x => a.coeff b ^ 2 * f x ^ 2) b]
        refine finsum_congr fun x => ?_
        ring
    _ = opConst a * ∑ᶠ x, f x ^ 2 := by rw [opConst, ← Finset.sum_mul, mul_assoc]

/-- The action of a finite sum of operators. -/
theorem apply_finsum_op {P : Type*} (s : Finset P) (X : P → Op d) (f : Pt d → ℝ) (x : Pt d) :
    Op.apply (∑ p ∈ s, X p) f x = ∑ p ∈ s, (X p).apply f x := by
  rw [Op.apply_sum, Finset.sum_apply]

/-- `⟨u, S u⟩ = Σ_p ‖M_p u‖₂²` when `S = Σ_p M_p* M_p`. -/
theorem pairing_decomp {P : Type*} [Fintype P] (M : P → Op d) (S : Op d)
    (hS : S = ∑ p, negE (M p) * M p) {u : Pt d → ℝ} (hu : u.HasFiniteSupport) :
    ∑ᶠ x, u x * S.apply u x = ∑ p, ∑ᶠ x, (M p).apply u x ^ 2 := by
  have h1 : ∀ x, u x * S.apply u x = ∑ p, u x * Op.apply (negE (M p)) ((M p).apply u) x := by
    intro x
    rw [hS, apply_finsum_op, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Op.apply_mul]
  simp only [h1]
  rw [finsum_sum_comm _ _ fun p _ => mul_left_hfs hu _]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [adjoint _ hu]
  exact finsum_congr fun x => (sq _).symm

/-- The Cauchy–Schwarz inequality: if `‖f_p‖₂² ≤ K_p ‖g_p‖₂²` for every `p`, then
`‖Σ_p f_p‖₂² ≤ (Σ_p K_p) Σ_p ‖g_p‖₂²`. -/
theorem sum_sq_le {P : Type*} [Fintype P] (f g : P → Pt d → ℝ) (K : P → ℝ)
    (hK : ∀ p, 0 ≤ K p) (hf : ∀ p, (f p).HasFiniteSupport)
    (hfg : ∀ p, ∑ᶠ x, f p x ^ 2 ≤ K p * ∑ᶠ x, g p x ^ 2) :
    ∑ᶠ x, (∑ p, f p x) ^ 2 ≤ (∑ p, K p) * ∑ p, ∑ᶠ x, g p x ^ 2 := by
  classical
  -- a finite set carrying all the supports
  set F : Finset (Pt d) := univ.biUnion fun p => (hf p).toFinset
  have hF : ∀ p, Function.support (f p) ⊆ F := fun p x hx =>
    mem_biUnion.mpr ⟨p, mem_univ p, (hf p).mem_toFinset.mpr hx⟩
  have hFp : ∀ p, ∑ᶠ x, f p x ^ 2 = ∑ x ∈ F, f p x ^ 2 := fun p =>
    finsum_eq_sum_of_support_subset _ fun x hx => hF p (by
      simp only [Function.mem_support, ne_eq, pow_eq_zero_iff, OfNat.ofNat_ne_zero,
        not_false_eq_true] at hx ⊢
      exact hx)
  have hsum : ∑ᶠ x, (∑ p, f p x) ^ 2 = ∑ x ∈ F, (∑ p, f p x) ^ 2 := by
    refine finsum_eq_sum_of_support_subset _ fun x hx => ?_
    by_contra hxF
    refine hx ?_
    have : ∀ p, f p x = 0 := fun p => by
      by_contra h
      exact hxF (hF p h)
    simp [this]
  -- the norms `n_p = ‖f_p‖₂` and `m_p = ‖g_p‖₂`
  set nf : P → ℝ := fun p => Real.sqrt (∑ᶠ x, f p x ^ 2)
  set mg : P → ℝ := fun p => Real.sqrt (∑ᶠ x, g p x ^ 2)
  have hg0 : ∀ p, 0 ≤ ∑ᶠ x, g p x ^ 2 := fun p => finsum_nonneg fun x => sq_nonneg _
  have hnf : ∀ p, nf p ≤ Real.sqrt (K p) * mg p := fun p => by
    rw [← Real.sqrt_mul (hK p)]
    exact Real.sqrt_le_sqrt (hfg p)
  -- `‖Σ_p f_p‖₂² ≤ (Σ_p ‖f_p‖₂)²`
  have h1 : ∑ᶠ x, (∑ p, f p x) ^ 2 ≤ (∑ p, nf p) ^ 2 := by
    have hx : ∀ x, (∑ p, f p x) ^ 2 = ∑ p, ∑ q, f p x * f q x := fun x => by
      rw [sq, Finset.sum_mul_sum]
    rw [hsum, sq, Finset.sum_mul_sum]
    simp only [hx]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun q _ => ?_
    refine (Real.sum_mul_le_sqrt_mul_sqrt F (f p) (f q)).trans_eq ?_
    show _ = Real.sqrt (∑ᶠ x, f p x ^ 2) * Real.sqrt (∑ᶠ x, f q x ^ 2)
    rw [hFp p, hFp q]
  -- `(Σ_p ‖f_p‖₂)² ≤ (Σ_p √K_p ‖g_p‖₂)² ≤ (Σ_p K_p) Σ_p ‖g_p‖₂²`
  have h2 : (∑ p, nf p) ^ 2 ≤ (∑ p, Real.sqrt (K p) * mg p) ^ 2 :=
    pow_le_pow_left₀ (Finset.sum_nonneg fun p _ => Real.sqrt_nonneg _)
      (Finset.sum_le_sum fun p _ => hnf p) 2
  have h3 := Finset.sum_mul_sq_le_sq_mul_sq univ (fun p => Real.sqrt (K p)) mg
  simp only [Real.sq_sqrt (hK _), mg, Real.sq_sqrt (hg0 _)] at h3
  exact h1.trans (h2.trans h3)

/-- `D_j u` is the action of `T^{e_j} - 1`. -/
theorem fwdDiff_eq (j : Fin d) (u : Pt d → ℝ) (x : Pt d) :
    fwdDiff j u x = Op.apply (AddMonoidAlgebra.single (unitVec j) 1 - 1) u x := by
  rw [Op.apply_sub, Pi.sub_apply, Op.apply_single, Op.apply_one, one_mul]
  rfl

/-- If `D_j = Σ_p a_p M_p`, then `‖D_j u‖₂² ≤ (Σ_p K(a_p)) Σ_p ‖M_p u‖₂²` (Cauchy–Schwarz). -/
theorem fwd_bound {P : Type*} [Fintype P] (M a : P → Op d) (j : Fin d)
    (ha : AddMonoidAlgebra.single (unitVec j) 1 - 1 = ∑ p, a p * M p) {u : Pt d → ℝ}
    (hu : u.HasFiniteSupport) :
    ∑ᶠ x, fwdDiff j u x ^ 2 ≤ (∑ p, opConst (a p)) * ∑ p, ∑ᶠ x, (M p).apply u x ^ 2 := by
  have h1 : ∀ x, fwdDiff j u x = ∑ p, (a p).apply ((M p).apply u) x := by
    intro x
    rw [fwdDiff_eq, ha, apply_finsum_op]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Op.apply_mul]
  simp only [h1]
  exact sum_sq_le (fun p => (a p).apply ((M p).apply u)) (fun p => (M p).apply u)
    (fun p => opConst (a p)) (fun p => opConst_nonneg _)
    (fun p => apply_hasFiniteSupport _ (apply_hasFiniteSupport _ hu))
    (fun p => apply_sq_le _ (apply_hasFiniteSupport _ hu))

/-! #### The incidence matrix `B` and `L = B* B` -/

section Incidence

variable {ι : Type} [Fintype ι] [DecidableEq ι] (G : Network d ι)

/-- The set `ℰ` of triples `e = (i, b, k)` with `c_e = c((0, i), (b, k)) > 0`. It is finite by
local finiteness: every such `b` lies in `Q_R` (`mem_edges`). -/
def edges : Finset (ι × Pt d × ι) :=
  (univ ×ˢ cube d G.R ×ˢ univ).filter fun e => 0 < G.c e.1 e.2.2 e.2.1

omit [DecidableEq ι] in
theorem mem_edges {e : ι × Pt d × ι} : e ∈ edges G ↔ 0 < G.c e.1 e.2.2 e.2.1 := by
  unfold edges
  rw [mem_filter]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  simp only [mem_product, mem_univ, true_and, and_true]
  exact G.finiteRange _ _ _ h.ne'

/-- The weight `√(c_e / 2)` of a triple `e = (i, b, k)`. -/
def wt (e : ι × Pt d × ι) : ℝ := Real.sqrt (G.c e.1 e.2.2 e.2.1 / 2)

omit [Fintype ι] [DecidableEq ι] in
theorem wt_mul_self (e : ι × Pt d × ι) : wt G e * wt G e = G.c e.1 e.2.2 e.2.1 / 2 :=
  Real.mul_self_sqrt (by have := G.nonneg e.1 e.2.2 e.2.1; positivity)

/-- The row of the triple `e = (i, b, k)`: `u ↦ √(c_e / 2) (T^b u_k - u_i)`. -/
def row (e : ι × Pt d × ι) (l : ι) : Op d :=
  (if l = e.2.2 then AddMonoidAlgebra.single e.2.1 (wt G e) else 0) -
    (if l = e.1 then AddMonoidAlgebra.single 0 (wt G e) else 0)

omit [Fintype ι] in
/-- A triple with `c_e = 0` has a zero row. -/
theorem row_eq_zero {e : ι × Pt d × ι} (he : G.c e.1 e.2.2 e.2.1 = 0) (l : ι) : row G e l = 0 := by
  simp [row, wt, he]

/-- The weighted incidence matrix `B`, an `ℰ × s` matrix over `ℛ`:
`(B u)_e = √(c_e / 2) (T^b u_k - u_i)` for `e = (i, b, k) ∈ ℰ`. -/
def incB : Matrix (edges G) ι (Op d) := fun e l => row G e.1 l

/-- `B*`: the transpose of `B` with `*` applied to each entry. -/
def incBstar : Matrix ι (edges G) (Op d) := fun l e => negE (incB G e l)

/-- The entries of `B* B` as sums over all triples with `b ∈ Q_R`: the triples with `c_e = 0`
contribute zero. -/
theorem incBstar_mul_incB_apply (l l' : ι) :
    (incBstar G * incB G) l l' =
      ∑ e ∈ univ ×ˢ cube d G.R ×ˢ univ, negE (row G e l) * row G e l' := by
  rw [Matrix.mul_apply]
  simp only [incBstar, incB]
  rw [Finset.sum_coe_sort (edges G) (fun e => negE (row G e l) * row G e l'), edges,
    Finset.sum_filter_of_ne]
  intro e _ hne
  by_contra hc
  have h0 : G.c e.1 e.2.2 e.2.1 = 0 := le_antisymm (not_lt.mp hc) (G.nonneg _ _ _)
  exact hne (by rw [row_eq_zero G h0, map_zero, zero_mul])

omit [Fintype ι] [DecidableEq ι] in
/-- `single b` commutes with finite sums. -/
theorem single_sum' {α : Type*} (s : Finset α) (b : Pt d) (f : α → ℝ) :
    (AddMonoidAlgebra.single b (∑ x ∈ s, f x) : Op d) =
      ∑ x ∈ s, AddMonoidAlgebra.single b (f x) :=
  map_sum (AddMonoidAlgebra.singleAddHom b) f s

/-! The four terms of `(B* B)_{l l'}`, writing `row_e l = P_{e l} - Q_{e l}` with
`P_{e l} = [l = k] √(c_e/2) T^b` and `Q_{e l} = [l = i] √(c_e/2)` for `e = (i, b, k)`. -/

/-- `Σ_e P*_{e l} P_{e l'}`. -/
theorem sum_T1 (l l' : ι) :
    ∑ e ∈ univ ×ˢ cube d G.R ×ˢ univ,
      (if l = e.2.2 then AddMonoidAlgebra.single (-e.2.1) (wt G e) else 0) *
      (if l' = e.2.2 then AddMonoidAlgebra.single e.2.1 (wt G e) else 0) =
    if l = l' then AddMonoidAlgebra.single 0 (∑ i, ∑ b ∈ cube d G.R, G.c i l b / 2) else 0 := by
  simp only [ite_mul, mul_ite, zero_mul, mul_zero, AddMonoidAlgebra.single_mul_single,
    Finset.sum_product, wt_mul_self, neg_add_cancel, Finset.sum_ite_eq, Finset.mem_univ,
    if_true, Finset.sum_ite_irrel, Finset.sum_const_zero, single_sum']
  by_cases h : l = l'
  · subst h; simp
  · simp [h]

/-- `Σ_e P*_{e l} Q_{e l'}`. -/
theorem sum_T2 (l l' : ι) :
    ∑ e ∈ univ ×ˢ cube d G.R ×ˢ univ,
      (if l = e.2.2 then AddMonoidAlgebra.single (-e.2.1) (wt G e) else 0) *
      (if l' = e.1 then AddMonoidAlgebra.single (0 : Pt d) (wt G e) else 0) =
    ∑ b ∈ cube d G.R, AddMonoidAlgebra.single (-b) (G.c l' l b / 2) := by
  simp only [ite_mul, mul_ite, zero_mul, mul_zero, AddMonoidAlgebra.single_mul_single,
    Finset.sum_product, wt_mul_self, add_zero, Finset.sum_ite_eq, Finset.mem_univ,
    if_true, Finset.sum_ite_irrel, Finset.sum_const_zero]

/-- `Σ_e Q*_{e l} P_{e l'}`. -/
theorem sum_T3 (l l' : ι) :
    ∑ e ∈ univ ×ˢ cube d G.R ×ˢ univ,
      (if l = e.1 then AddMonoidAlgebra.single (0 : Pt d) (wt G e) else 0) *
      (if l' = e.2.2 then AddMonoidAlgebra.single e.2.1 (wt G e) else 0) =
    ∑ b ∈ cube d G.R, AddMonoidAlgebra.single b (G.c l l' b / 2) := by
  simp only [ite_mul, mul_ite, zero_mul, mul_zero, AddMonoidAlgebra.single_mul_single,
    Finset.sum_product, wt_mul_self, zero_add, Finset.sum_ite_eq, Finset.mem_univ,
    if_true, Finset.sum_ite_irrel, Finset.sum_const_zero]

/-- `Σ_e Q*_{e l} Q_{e l'}`. -/
theorem sum_T4 (l l' : ι) :
    ∑ e ∈ univ ×ˢ cube d G.R ×ˢ univ,
      (if l = e.1 then AddMonoidAlgebra.single (0 : Pt d) (wt G e) else 0) *
      (if l' = e.1 then AddMonoidAlgebra.single (0 : Pt d) (wt G e) else 0) =
    if l = l' then AddMonoidAlgebra.single 0 (∑ k, ∑ b ∈ cube d G.R, G.c l k b / 2) else 0 := by
  simp only [ite_mul, mul_ite, zero_mul, mul_zero, AddMonoidAlgebra.single_mul_single,
    Finset.sum_product, wt_mul_self, zero_add, Finset.sum_ite_eq, Finset.mem_univ,
    if_true, Finset.sum_ite_irrel, Finset.sum_const_zero, single_sum']
  by_cases h : l = l'
  · subst h; simp [Finset.sum_comm (s := univ)]
  · simp [h]

omit [Fintype ι] in
/-- The entries of `B*`. -/
theorem negE_row (e : ι × Pt d × ι) (l : ι) :
    negE (row G e l) =
      (if l = e.2.2 then AddMonoidAlgebra.single (-e.2.1) (wt G e) else 0) -
        (if l = e.1 then AddMonoidAlgebra.single 0 (wt G e) else 0) := by
  simp only [row, map_sub, apply_ite negE, map_zero, negE_single, neg_zero]

/-- `L = B* B`. The triples `(i, b, k)` and `(k, -b, i)` have the same weight, so the two
orientations of an edge contribute equally. -/
theorem L_eq : G.L = incBstar G * incB G := by
  refine Matrix.ext fun l l' => ?_
  have hsplit : (incBstar G * incB G) l l' =
      ((∑ e ∈ univ ×ˢ cube d G.R ×ˢ univ,
        (if l = e.2.2 then AddMonoidAlgebra.single (-e.2.1) (wt G e) else 0) *
        (if l' = e.2.2 then AddMonoidAlgebra.single e.2.1 (wt G e) else 0)) +
      (∑ e ∈ univ ×ˢ cube d G.R ×ˢ univ,
        (if l = e.1 then AddMonoidAlgebra.single (0 : Pt d) (wt G e) else 0) *
        (if l' = e.1 then AddMonoidAlgebra.single (0 : Pt d) (wt G e) else 0))) -
      ((∑ e ∈ univ ×ˢ cube d G.R ×ˢ univ,
        (if l = e.2.2 then AddMonoidAlgebra.single (-e.2.1) (wt G e) else 0) *
        (if l' = e.1 then AddMonoidAlgebra.single (0 : Pt d) (wt G e) else 0)) +
      (∑ e ∈ univ ×ˢ cube d G.R ×ˢ univ,
        (if l = e.1 then AddMonoidAlgebra.single (0 : Pt d) (wt G e) else 0) *
        (if l' = e.2.2 then AddMonoidAlgebra.single e.2.1 (wt G e) else 0))) := by
    rw [incBstar_mul_incB_apply, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [negE_row, row]
    ring
  rw [hsplit, sum_T1, sum_T2, sum_T3, sum_T4, Network.L]
  congr 1
  · split_ifs with h
    · subst h
      rw [← AddMonoidAlgebra.single_add]
      congr 1
      have h1 : ∑ i, ∑ b ∈ cube d G.R, G.c i l b / 2 = ∑ i, ∑ b ∈ cube d G.R, G.c l i b / 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← sum_cube_neg G.R (fun b => G.c l i b / 2)]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [G.symm i l b]
      rw [h1, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      ring
    · simp
  · rw [← sum_cube_neg G.R (fun b => AddMonoidAlgebra.single (-b) (G.c l' l b / 2)),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [neg_neg, G.symm l' l (-b), neg_neg, ← AddMonoidAlgebra.single_add]
    congr 1
    ring

/-! #### `S = Σ_J M_J* M_J` -/

/-- `B` with the triples numbered by `Fin n`, `n = #ℰ`, and the orbits by `Fin s`, `s = #ι`. -/
def incBFin : Matrix (Fin (edges G).card) (Fin (Fintype.card ι)) (Op d) :=
  Matrix.reindex (edges G).equivFin (Fintype.equivFin ι) (incB G)

/-- The `s`-element sets `J` of (numbered) triples. -/
abbrev Rows := {J : Finset (Fin (edges G).card) // J.card = Fintype.card ι}

/-- The maximal minor `M_J = det B_J`. -/
def minorB (J : Rows G) : Op d := ((incBFin G).submatrix (J.1.orderEmbOfFin J.2) id).det

/-- `S = Σ_J M_J* M_J`: the Cauchy–Binet formula for `L = B* B`. -/
theorem D_decomp : G.D = ∑ J : Rows G, negE (minorB G J) * minorB G J := by
  have h1 : G.D = (Matrix.reindex (Fintype.equivFin ι) (edges G).equivFin (incBstar G) *
      incBFin G).det := by
    rw [incBFin, Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
      ← Matrix.reindex_apply, Matrix.det_reindex_self, ← L_eq, Network.D]
  rw [h1, cauchyBinet]
  refine Finset.sum_congr rfl fun J _ => ?_
  congr 1
  rw [minorB, RingEquiv.map_det, ← Matrix.det_transpose]
  rfl

/-! #### `D_j = Σ_J a_J M_J` -/

/-- The row vector of `g ↦ T^{v.1} g_{v.2} - g_{i₀}`, that is `g(v) - g(0, i₀)`. -/
def targetRow (i₀ : ι) (v : Pt d × ι) (l : ι) : Op d :=
  (if l = v.2 then AddMonoidAlgebra.single v.1 1 else 0) - (if l = i₀ then 1 else 0)

/-- Telescoping along a path from `(0, i₀)` to `v`. If `(x, i)` and `(x + b, k)` are adjacent, then
`e = (i, b, k) ∈ ℰ` and `g(x + b, k) - g(x, i) = √(2 / c_e) (B g)_e (x)`; summing along the
translates of the steps of the path writes the row of `g ↦ g(v) - g(0, i₀)` as a combination of
the rows of `B` with coefficients in `ℛ`. -/
theorem row_exists (i₀ : ι) {v : Pt d × ι} (hv : Relation.ReflTransGen G.Adj (0, i₀) v) :
    ∃ c : edges G → Op d, ∀ l, ∑ e, c e * incB G e l = targetRow i₀ v l := by
  induction hv with
  | refl =>
    refine ⟨0, fun l => ?_⟩
    simp [targetRow, AddMonoidAlgebra.one_def]
  | @tail v w _ hvw ih =>
    obtain ⟨c, hc⟩ := ih
    have hpos : 0 < G.c v.2 w.2 (w.1 - v.1) := hvw
    obtain ⟨e, he1, he2, he3⟩ : ∃ e : edges G, e.1.1 = v.2 ∧ e.1.2.1 = w.1 - v.1 ∧
        e.1.2.2 = w.2 := ⟨⟨(v.2, w.1 - v.1, w.2), (mem_edges G).mpr hpos⟩, rfl, rfl, rfl⟩
    have hw : 0 < wt G e.1 := Real.sqrt_pos.mpr (by rw [he1, he2, he3]; positivity)
    have hinv : (wt G e.1)⁻¹ * wt G e.1 = 1 := inv_mul_cancel₀ hw.ne'
    refine ⟨fun e' => c e' + if e' = e then AddMonoidAlgebra.single v.1 (wt G e.1)⁻¹ else 0,
      fun l => ?_⟩
    simp only [add_mul, Finset.sum_add_distrib, hc, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    have hvw' : v.1 + (w.1 - v.1) = w.1 := add_sub_cancel v.1 w.1
    simp only [targetRow, incB, row, he1, he2, he3, mul_sub, mul_ite, mul_zero,
      AddMonoidAlgebra.single_mul_single, hinv, hvw', add_zero]
    abel

/-- The vertex of row `l` of `W`: `(e_j, i₀)` for `l = i₀`, `(0, l)` otherwise. -/
def target (i₀ : ι) (j : Fin d) (l : ι) : Pt d × ι := if l = i₀ then (unitVec j, i₀) else (0, l)

omit [Fintype ι] in
/-- Row `i₀` of `W` is `D_j` times the `i₀`-th unit row. -/
theorem targetRow_target_self (i₀ : ι) (j : Fin d) (l' : ι) :
    targetRow i₀ (target i₀ j i₀) l' =
      if l' = i₀ then AddMonoidAlgebra.single (unitVec j) 1 - 1 else 0 := by
  by_cases hl' : l' = i₀ <;> simp [targetRow, target, hl']

omit [Fintype ι] in
/-- Deleting row and column `i₀` of `W` leaves the identity. -/
theorem targetRow_target_ne (i₀ : ι) (j : Fin d) {l l' : ι} (hl : l ≠ i₀) (hl' : l' ≠ i₀) :
    targetRow i₀ (target i₀ j l) l' = if l = l' then 1 else 0 := by
  by_cases hll : l = l'
  · subst hll; simp [targetRow, target, hl, AddMonoidAlgebra.one_def]
  · simp [targetRow, target, hl, hl', Ne.symm hll, hll]

/-- The matrix `W` of `g ↦ ((g_l - g_{i₀})_{l ≠ i₀}, D_j g_{i₀})` has determinant `D_j`, by
expanding along row `i₀`: that row is `D_j` times the `i₀`-th unit row, and deleting row and
column `i₀` leaves the identity. -/
theorem det_targetRow (i₀ : ι) (j : Fin d) :
    (Matrix.of fun l l' => targetRow i₀ (target i₀ j l) l').det =
      AddMonoidAlgebra.single (unitVec j) 1 - 1 := by
  set W : Matrix ι ι (Op d) := Matrix.of fun l l' => targetRow i₀ (target i₀ j l) l'
  rw [Matrix.twoBlockTriangular_det W (fun l => l ≠ i₀) fun l hl l' hl' => by
    rw [not_not.mp hl]
    simp [W, targetRow_target_self, hl']]
  have h1 : W.toSquareBlockProp (fun l => l ≠ i₀) = 1 := by
    ext ⟨l, hl⟩ ⟨l', hl'⟩
    simp only [Matrix.toSquareBlockProp_def, W, Matrix.of_apply,
      targetRow_target_ne i₀ j hl hl', Matrix.one_apply, Subtype.mk.injEq]
  haveI : Unique {l // ¬l ≠ i₀} :=
    ⟨⟨⟨i₀, not_not.mpr rfl⟩⟩, fun l => Subtype.ext (not_not.mp l.2)⟩
  have h0 : ((default : {l // ¬l ≠ i₀}) : ι) = i₀ := not_not.mp (default : {l // ¬l ≠ i₀}).2
  rw [h1, Matrix.det_one, one_mul, Matrix.det_unique]
  simp only [Matrix.toSquareBlockProp_def, W, Matrix.of_apply, h0,
    targetRow_target_self, if_true]

/-- `D_j = Σ_J a_J M_J`: `W = U B` by telescoping, `det W = D_j`, and the Cauchy–Binet formula
with `a_J = det U^J`. -/
theorem fwd_decomp (hG : G.Connected) (i₀ : ι) (j : Fin d) :
    ∃ a : Rows G → Op d, AddMonoidAlgebra.single (unitVec j) 1 - 1 = ∑ J, a J * minorB G J := by
  have hrow : ∀ l, ∃ c : edges G → Op d,
      ∀ l', ∑ e, c e * incB G e l' = targetRow i₀ (target i₀ j l) l' :=
    fun l => row_exists G i₀ (hG _ _)
  choose c hc using hrow
  let U : Matrix ι (edges G) (Op d) := fun l e => c l e
  have hUB : U * incB G = Matrix.of fun l l' => targetRow i₀ (target i₀ j l) l' := by
    refine Matrix.ext fun l l' => ?_
    rw [Matrix.mul_apply, Matrix.of_apply, ← hc l l']
  let U' := Matrix.reindex (Fintype.equivFin ι) (edges G).equivFin U
  refine ⟨fun J => (U'.submatrix id (J.1.orderEmbOfFin J.2)).det, ?_⟩
  have h1 : (U' * incBFin G).det = AddMonoidAlgebra.single (unitVec j) 1 - 1 := by
    rw [show U' = Matrix.reindex (Fintype.equivFin ι) (edges G).equivFin U from rfl, incBFin,
      Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
      ← Matrix.reindex_apply, Matrix.det_reindex_self, hUB, det_targetRow]
  rw [← h1, cauchyBinet]
  rfl

end Incidence

end EnergyAux

variable {d : ℕ}

/-- Lemma 2.1(ii), estimate (2.1), for the determinant operator `S = G.D = det G.L` of a connected
network: `‖D_j u‖₂² ≤ C₀ ⟨u, S u⟩` for every finitely supported `u` and every `j`. -/
theorem energy_bound {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (G : Network d ι)
    (hG : G.Connected) : ∃ C₀ : ℝ, 0 < C₀ ∧ EnergyBound G.D C₀ := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  choose a ha using fun j => EnergyAux.fwd_decomp G hG i₀ j
  -- the constant of direction `j`: `Σ_J K(a_J)`
  let C : Fin d → ℝ := fun j => ∑ J, EnergyAux.opConst (a j J)
  have hC : ∀ j, 0 ≤ C j := fun j => Finset.sum_nonneg fun J _ => EnergyAux.opConst_nonneg _
  refine ⟨1 + ∑ j, C j, add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun j _ => hC j), ?_⟩
  intro u hu j
  have hpair := EnergyAux.pairing_decomp (EnergyAux.minorB G) G.D (EnergyAux.D_decomp G) hu
  have hb := EnergyAux.fwd_bound (EnergyAux.minorB G) (a j) j (ha j) hu
  have hnn : 0 ≤ ∑ᶠ x, u x * G.D.apply u x := by
    rw [hpair]
    exact Finset.sum_nonneg fun J _ => finsum_nonneg fun x => sq_nonneg _
  have hCj : C j ≤ ∑ j, C j := Finset.single_le_sum (fun j _ => hC j) (Finset.mem_univ j)
  calc ∑ᶠ x, fwdDiff j u x ^ 2 ≤ C j * ∑ᶠ x, u x * G.D.apply u x := by
        rw [hpair]; exact hb
    _ ≤ (1 + ∑ j, C j) * ∑ᶠ x, u x * G.D.apply u x :=
        mul_le_mul_of_nonneg_right (by linarith) hnn

/-- **Lemma 2.1.** The operator `S = det L` has the following properties.
(i) If `u` is harmonic, then `S u_i = 0` for every orbit `i`; moreover `S 1 = 0` and `s_b = s_{-b}`.
(ii) There is `C₀ > 0` with `‖D_j u‖₂² ≤ C₀ ⟨u, S u⟩` for every finitely supported `u` (2.1); in
particular `S ≠ 0`. As in the paper, `d ≥ 1`. -/
theorem lemma_2_1 (hd : 1 ≤ d) {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (G : Network d ι) (hG : G.Connected) :
    ((∀ u : Pt d × ι → ℝ, (∀ v, G.lap u v = 0) → ∀ i, G.D.apply (fun x => u (x, i)) = 0) ∧
      G.D.apply (fun _ => (1 : ℝ)) = 0 ∧ G.D.IsSymm) ∧
    (∃ C₀ : ℝ, 0 < C₀ ∧ EnergyBound G.D C₀) ∧ G.D ≠ 0 := by
  refine ⟨⟨fun u hu i => G.D_apply_eq_zero hu i, ?_, G.D_isSymm⟩, energy_bound G hG, ?_⟩
  · -- `S 1 = (Σ_b s_b) 1 = det L(1) = 0`
    funext x
    rw [Op.apply_const, G.D_symbol_zero, zero_mul]
    rfl
  · -- for `u = 1_{0}`, `‖D_j u‖₂² = 2 ≤ C₀ ⟨u, S u⟩`
    intro hS
    obtain ⟨C₀, -, hC⟩ := energy_bound G hG
    let j : Fin d := ⟨0, hd⟩
    let u : Pt d → ℝ := fun x => if x = 0 then 1 else 0
    have hu : (Function.support u).Finite :=
      (Set.finite_singleton (0 : Pt d)).subset fun x hx => by
        by_contra h
        exact hx (if_neg h)
    have hej : unitVec j ≠ 0 := fun h => by
      have := congrFun h j
      simp [unitVec] at this
    have h2 : ∑ᶠ x, fwdDiff j u x ^ 2 = 2 := by
      have hne : (0 : Pt d) ≠ -unitVec j := fun h => hej (neg_eq_zero.mp h.symm)
      rw [finsum_eq_sum_of_support_subset (s := {0, -unitVec j}), Finset.sum_pair hne]
      · simp [fwdDiff, u, hej]
        norm_num
      · intro x hx
        simp only [Function.mem_support, ne_eq, fwdDiff, u] at hx
        simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
        by_contra h
        obtain ⟨h1, h2⟩ := not_or.mp h
        have h' : x + unitVec j ≠ 0 := fun h' => h2 (eq_neg_of_add_eq_zero_left h')
        simp [h1, h'] at hx
    have h0 : ∑ᶠ x, u x * G.D.apply u x = 0 := by
      rw [hS]
      simp [Op.apply]
    have := hC u hu j
    rw [h2, h0, mul_zero] at this
    norm_num at this

end StationaryHarmonic.LSA
