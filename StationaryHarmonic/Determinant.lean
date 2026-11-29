import StationaryHarmonic.Operator

/-!
# The determinant reduction

Harmonicity gives `L(T) h = 0`; multiplying by the adjugate gives
`D(T) h_i = 0` for every orbit field. Also: `D` is symmetric, annihilates constants
(`L(1) 𝟙 = 0`), and has finite range.
-/

noncomputable section

open Finset

namespace StationaryHarmonic.Network

variable {d : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (G : Network d ι)

/-! ### Auxiliary lemmas (namespace `DetAux`) -/

namespace DetAux

theorem zero_mem_cube (n : ℕ) : (0 : Pt d) ∈ cube d n := by
  simp [cube]

theorem neg_mem_cube {n : ℕ} {b : Pt d} : -b ∈ cube d n ↔ b ∈ cube d n := by
  simp only [cube, Fintype.mem_piFinset, Finset.mem_Icc, Pi.neg_apply]
  constructor
  · intro h k; have := h k; constructor <;> omega
  · intro h k; have := h k; constructor <;> omega

/-- The cube is symmetric, so sums over it are invariant under `b ↦ -b`. -/
theorem sum_cube_neg {M : Type*} [AddCommMonoid M] (n : ℕ) (F : Pt d → M) :
    ∑ b ∈ cube d n, F (-b) = ∑ b ∈ cube d n, F b := by
  refine Finset.sum_nbij' (fun b => -b) (fun b => -b) ?_ ?_ ?_ ?_ ?_
  · intro b hb; simpa [neg_mem_cube] using hb
  · intro b hb; simpa [neg_mem_cube] using hb
  · intro b _; simp
  · intro b _; simp
  · intro b _; rfl

/-! #### The action on functions -/

theorem apply_zero (f : Pt d → ℝ) : Op.apply (0 : Op d) f = 0 := by
  funext x; simp [Op.apply]

theorem apply_fzero (S : Op d) : Op.apply S (0 : Pt d → ℝ) = 0 := by
  funext x; simp [Op.apply]

theorem apply_fsum (S : Op d) {α : Type*} (s : Finset α) (f : α → Pt d → ℝ) :
    Op.apply S (∑ a ∈ s, f a) = ∑ a ∈ s, Op.apply S (f a) := by
  funext x
  simp only [Op.apply, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

theorem apply_ite_zero (p : Prop) [Decidable p] (S : Op d) (f : Pt d → ℝ) :
    Op.apply (if p then S else 0) f = if p then Op.apply S f else 0 := by
  split_ifs
  · rfl
  · exact apply_zero f

/-- `Σ_j L_ij(T) h_j = -Δh(·, i)`. -/
theorem sum_L_apply (h : Pt d × ι → ℝ) (i : ι) (x : Pt d) :
    ∑ j, Op.apply (G.L i j) (fun y => h (y, j)) x = -G.lap h (x, i) := by
  simp only [Network.L, Op.apply_sub, Op.apply_sum, Pi.sub_apply, Finset.sum_apply,
    Op.apply_single, apply_ite_zero, Finset.sum_sub_distrib, Network.lap, ite_apply,
    Pi.zero_apply, Finset.sum_ite_eq, Finset.mem_univ, if_true, add_zero, mul_sub,
    Finset.sum_mul]
  ring

/-! #### Supports -/

theorem support_L (i j : ι) : (G.L i j).coeff.support ⊆ cube d G.R := by
  intro b hb
  by_contra hbc
  rw [Finsupp.mem_support_iff] at hb
  apply hb
  have hb0 : (0 : Pt d) ≠ b := fun h => hbc (h ▸ zero_mem_cube _)
  have hsum : (∑ b' ∈ cube d G.R, AddMonoidAlgebra.single b' (G.c i j b') : Op d).coeff b = 0 := by
    rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun b' hb' => ?_
    have hne : b' ≠ b := fun h => hbc (h ▸ hb')
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg hne]
  rw [Network.L, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, hsum, sub_zero]
  split_ifs
  · rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg hb0]
  · simp

theorem support_one (n : ℕ) : (1 : Op d).coeff.support ⊆ cube d n := by
  intro b hb
  rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single] at hb
  have := Finsupp.support_single_subset hb
  rw [Finset.mem_singleton] at this
  exact this ▸ zero_mem_cube n

omit [Fintype ι] in
theorem support_prod {s : Finset ι} (f : ι → Op d) {R : ℕ}
    (hf : ∀ i ∈ s, (f i).coeff.support ⊆ cube d R) :
    (∏ i ∈ s, f i).coeff.support ⊆ cube d (s.card * R) := by
  induction s using Finset.induction_on with
  | empty => simpa using support_one 0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, add_mul, one_mul, add_comm]
    exact Op.support_mul (hf a (mem_insert_self a s))
      (ih fun i hi => hf i (mem_insert_of_mem hi))

theorem support_sum {α : Type*} (s : Finset α) (f : α → Op d) {n : ℕ}
    (hf : ∀ a ∈ s, (f a).coeff.support ⊆ cube d n) :
    (∑ a ∈ s, f a).coeff.support ⊆ cube d n := by
  rw [AddMonoidAlgebra.coeff_sum]
  refine (Finsupp.support_finsetSum).trans ?_
  intro b hb
  rw [Finset.mem_biUnion] at hb
  obtain ⟨a, ha, hb⟩ := hb
  exact hf a ha hb

theorem support_units_smul (u : ℤˣ) (S : Op d) : (u • S).coeff.support ⊆ S.coeff.support := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · rw [Units.neg_smul, one_smul, AddMonoidAlgebra.coeff_neg, Finsupp.support_neg]

/-! #### The reflection `b ↦ -b` -/

/-- The ring automorphism of `ℝ[ℤ^d]` induced by `b ↦ -b`. -/
def negE : Op d ≃+* Op d := AddMonoidAlgebra.mapDomainRingEquiv ℝ (AddEquiv.neg (Pt d))

theorem negE_coeff (S : Op d) (b : Pt d) : (negE S).coeff b = S.coeff (-b) := by
  simp [negE, AddMonoidAlgebra.coeff_mapDomainRingEquiv, Finsupp.equivMapDomain_apply]

theorem negE_single (b : Pt d) (r : ℝ) :
    negE (AddMonoidAlgebra.single b r) = AddMonoidAlgebra.single (-b) r := by
  simp [negE]

theorem negE_L (i j : ι) : negE (G.L i j) = G.L j i := by
  simp only [Network.L, map_sub, map_sum, negE_single]
  congr 1
  · by_cases hij : i = j
    · subst hij; simp [negE_single]
    · simp [hij, Ne.symm hij]
  · rw [← sum_cube_neg G.R (fun b => AddMonoidAlgebra.single b (G.c j i b))]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [G.symm j i (-b), neg_neg]

/-! #### The complex symbol as a ring homomorphism -/

/-- The character `b ↦ e^{i b·θ}`. -/
def ez (θ : Fin d → ℝ) (b : Pt d) : ℂ :=
  Complex.exp (Complex.I * ((∑ k, (b k : ℝ) * θ k : ℝ) : ℂ))

theorem ez_zero (θ : Fin d → ℝ) : ez θ 0 = 1 := by
  simp [ez]

theorem ez_theta_zero (b : Pt d) : ez 0 b = 1 := by
  simp [ez]

/-- `S ↦ csymbol S θ` as a ring homomorphism. -/
def csymbolHom (θ : Fin d → ℝ) : Op d →+* ℂ where
  toFun S := S.csymbol θ
  map_one' := Op.csymbol_one θ
  map_mul' S T := Op.csymbol_mul S T θ
  map_zero' := by simp [Op.csymbol]
  map_add' S T := Op.csymbol_add S T θ

theorem csymbolHom_apply (θ : Fin d → ℝ) (S : Op d) : csymbolHom θ S = S.csymbol θ := rfl

theorem csymbol_single (θ : Fin d → ℝ) (b : Pt d) (r : ℝ) :
    Op.csymbol (AddMonoidAlgebra.single b r) θ = (r : ℂ) * ez θ b := by
  rw [Op.csymbol, AddMonoidAlgebra.coeff_single]
  by_cases hr : r = 0
  · simp [hr]
  · rw [Finsupp.support_single _ hr, Finset.sum_singleton, Finsupp.single_eq_same]
    rfl

/-- The symbol matrix `L(e^{iθ})`. -/
def Lz (θ : Fin d → ℝ) : Matrix ι ι ℂ := fun i j =>
  (if i = j then ((∑ j', ∑ b ∈ cube d G.R, G.c i j' b : ℝ) : ℂ) else 0) -
    ∑ b ∈ cube d G.R, (G.c i j b : ℂ) * ez θ b

theorem csymbol_L (θ : Fin d → ℝ) (i j : ι) : csymbolHom θ (G.L i j) = Lz G θ i j := by
  simp only [Network.L, Lz, map_sub, map_sum, csymbolHom_apply, csymbol_single]
  congr 1
  split_ifs
  · rw [csymbol_single, ez_zero, mul_one]
  · exact map_zero (csymbolHom θ)

theorem csymbol_D (θ : Fin d → ℝ) : G.D.csymbol θ = (Lz G θ).det := by
  rw [← csymbolHom_apply, Network.D, RingHom.map_det]
  congr 1
  ext i j
  simp [RingHom.mapMatrix_apply, csymbol_L]

end DetAux

open DetAux

theorem D_apply_eq_zero {h : Pt d × ι → ℝ} (hh : ∀ v, G.lap h v = 0) (i : ι) :
    G.D.apply (fun x => h (x, i)) = 0 := by
  set f : ι → Pt d → ℝ := fun j x => h (x, j) with hf
  have hL : ∀ j, ∑ k, Op.apply (G.L j k) (f k) = 0 := by
    intro j; funext x
    rw [Finset.sum_apply, Pi.zero_apply]
    simp only [hf, sum_L_apply, hh, neg_zero]
  have hdet : ∀ k, (G.L.adjugate * G.L) i k = if i = k then G.D else 0 := by
    intro k
    rw [Matrix.adjugate_mul, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp [Network.D]
  have : G.D.apply (f i) = ∑ k, Op.apply ((G.L.adjugate * G.L) i k) (f k) := by
    simp only [hdet, apply_ite_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  change G.D.apply (f i) = 0
  rw [this]
  simp only [Matrix.mul_apply, Op.apply_sum, Op.apply_mul]
  rw [Finset.sum_comm]
  simp only [← apply_fsum, hL, apply_fzero, Finset.sum_const_zero]

/-- Edge reversal `c_ij(b) = c_ji(-b)` gives `L(T^{-1}) = L(T)^T`, hence `D_b = D_{-b}`. -/
theorem D_isSymm : G.D.IsSymm := by
  have h1 : negE G.D = G.D := by
    rw [Network.D, RingEquiv.map_det]
    have : (negE (d := d)).mapMatrix G.L = G.L.transpose := by
      ext i j
      simp [RingEquiv.mapMatrix_apply, negE_L]
    rw [this, Matrix.det_transpose]
  intro b
  have := congrArg (fun S : Op d => S.coeff (-b)) h1
  simp only [negE_coeff, neg_neg] at this
  exact this

/-- `Σ_b D_b = det L(1) = 0`, since the rows of `L(1)` sum to zero. -/
theorem D_symbol_zero [Nonempty ι] : G.D.symbol 0 = 0 := by
  have h := Op.csymbol_eq_symbol (G.D_isSymm) 0
  rw [csymbol_D] at h
  have hdet : (Lz G 0).det = 0 := by
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨fun _ => 1, ?_, ?_⟩
    · intro h0
      have := congrFun h0 (Classical.arbitrary ι)
      simp at this
    · funext i
      simp only [Matrix.mulVec, dotProduct, Lz, mul_one, Pi.zero_apply]
      simp [ez_theta_zero]
  rw [hdet] at h
  exact_mod_cast h.symm

theorem D_support : G.D.coeff.support ⊆ cube d (Fintype.card ι * G.R) := by
  rw [Network.D, Matrix.det_apply]
  refine support_sum _ _ fun σ _ => (support_units_smul _ _).trans ?_
  exact support_prod _ fun i _ => support_L G (σ i) i

end StationaryHarmonic.Network
