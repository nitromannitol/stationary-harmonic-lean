import StationaryHarmonic.Lattice.Analyticity
import StationaryHarmonic.Lattice.Coercive

/-!
# Section 4: Lemma 4.2 (large-scale analyticity for `S^r v = 0`)

Paper: Section 4, Lemma 4.2 and its proof (the operators
`L = aS + dΔ`, `a = (2θ)⁻¹`, and `M = I - L/q`; the extension `ṽ` to `ℤ^{d+q}`; Steps 1–3).

The proof uses only that `S` is a finite linear combination of translations that is self-adjoint and
coercive (Lemma 4.1), so `lemma_4_2_of_coercive` and the Steps are stated for such `S`. `L` and `M`
are `extraL S a` and `extraM S a q`; `ṽ` is `extQ q M v` (old coordinates first, then `z ∈ ℤ^q`);
`Δ_{d+q}` is `lapN (d + q)`; `R_M` is a range of `M` (`M.coeff.support ⊆ Q_{R_M}`), and
`N' = ⌊N/(1 + qR_M)⌋`. "`q` larger than the norm of `L` on `ℓ²(ℤ^d)`" is used in the form
`‖Lg‖² ≤ q² ‖g‖²` for finitely supported `g`.

| Lean | Paper |
| --- | --- |
| `neg_lap_pairing` | `⟨-dΔg, g⟩ = ½ Σ_j ‖g(· + e_j) - g‖²` |
| `extraL_nonneg` | "Lemma 4.1 gives `L ≥ 0`" |
| `extraM_bounds` | `0 ≤ M ≤ I` |
| `extQ_zero` | `ṽ(·, 0) = v` |
| `extra_step_1` | Step 1: `((d+q)Δ_{d+q})^r ṽ = (-a)^r (S^r v)~` |
| `extra_step_2_harmonic` | Step 2: `Δ_{d+q}^r ṽ = 0` in `Q_{3N'}^{d+q}` |
| `extra_step_2_bound` | Step 2: `‖ṽ‖_{L̲²(Q_{3N'}^{d+q})} ≤ C ‖v‖_{L^∞(Q_{3N})}`, `C ≥ 1` depending only on `S` |
| `lemma_4_2_of_coercive` | Step 3: Lemma 2.2 for `S^r v = 0`, any self-adjoint coercive `S` (via `lemma_2_2_avg` on `ℤ^{d+q}` at scale `N'`) |
| `lemma_4_2` | **Lemma 4.2**, for `S = det H` (from Lemma 4.1) |

Proofs (helpers in `StationaryHarmonic.Lattice.ExtraDimAux`). `⟨-dΔg, g⟩` is computed with the pairing
lemmas of `Homogenization.Products` and a translation of `∑ᶠ`. Step 1 is proved for `r = 1` (`step1_base`: the
Chebyshev recurrence `cheb_rec` in each new coordinate, `lapOp` in the old ones, and `S` commuting
with `𝒯_n(M)`), then by induction on `r`. Step 2 uses finite propagation (`Homogenization.Products.Loc`:
`𝒯_n(M)` has range `|n|R_M`), the contraction `chebM_contraction` (Pell's equation, as in the proof
of `Homogenization.cheb_contraction`, with `0 ≤ M ≤ I` in place of the bounds on `L`), and
`Q^{d+q}_n = Q^d_n × Q^q_n` (`sum_cube_append`); `C = (6(1 + qR_M) + 1)^d` bounds the ratio
`|Q_{3N}| / |Q_{3N'}|`. In Step 3, `q = ⌈Σ_b |L_b|⌉ + 1` (`norm_bound`: `‖L‖ ≤ Σ_b |L_b|`),
`ρ = ρ'/(2(1 + qR_M))` and `N₀ = (1 + qR_M)(N₀' + 2)`; `restrictZ` restricts the polynomial to `z = 0`.
-/

noncomputable section

open Finset

namespace StationaryHarmonic.Lattice

variable {d : ℕ}

open Homogenization.Products (FS fs_apply fs_sub ip_comm ip_single ip_sub_left ip_sub_right ip_smul_right
  ip_smul_left ip_sum_right dirOp lapOp_eq)

namespace ExtraDimAux

/-- `ip` is the pairing of `Homogenization.Products`. -/
theorem ip_eq (f g : Pt d → ℝ) : ip f g = Homogenization.Products.ip f g := rfl

/-- `⟨g, (2I - T^{e_j} - T^{-e_j}) g⟩ = ‖g(· + e_j) - g‖²` (summation by parts). -/
theorem ip_dirOp {g : Pt d → ℝ} (hg : FS g) (j : Fin d) :
    Homogenization.Products.ip g (Op.apply (dirOp j) g) = ∑ᶠ x, (g (x + unitVec j) - g x) ^ 2 := by
  have hkfs : FS (Op.apply (AddMonoidAlgebra.single (unitVec j) (1 : ℝ)) g) := fs_apply _ hg
  have hkx : ∀ x, Op.apply (AddMonoidAlgebra.single (unitVec j) (1 : ℝ)) g x = g (x + unitVec j) :=
    fun x => by simp [Op.apply_single]
  have hkk : Homogenization.Products.ip (Op.apply (AddMonoidAlgebra.single (unitVec j) (1 : ℝ)) g)
      (Op.apply (AddMonoidAlgebra.single (unitVec j) (1 : ℝ)) g) = Homogenization.Products.ip g g := by
    simp only [Homogenization.Products.ip, hkx]
    exact finsum_comp_equiv (Equiv.addRight (unitVec j)) (f := fun x => g x * g x)
  have hneg : Homogenization.Products.ip g (Op.apply (AddMonoidAlgebra.single (-unitVec j) 1) g) =
      Homogenization.Products.ip g (Op.apply (AddMonoidAlgebra.single (unitVec j) (1 : ℝ)) g) := by
    rw [ip_single, neg_neg, ip_comm]
  have h2 : Op.apply (AddMonoidAlgebra.single (0 : Pt d) (2 : ℝ)) g = (2 : ℝ) • g := by
    funext x; simp [Op.apply_single]
  have e1 : Homogenization.Products.ip g (Op.apply (dirOp j) g) = 2 * Homogenization.Products.ip g g -
      2 * Homogenization.Products.ip g (Op.apply (AddMonoidAlgebra.single (unitVec j) (1 : ℝ)) g) := by
    simp only [dirOp, Op.apply_sub, ip_sub_right hg, hneg, h2, ip_smul_right hg]
    ring
  have e2 : ∑ᶠ x, (g (x + unitVec j) - g x) ^ 2 =
      Homogenization.Products.ip (Op.apply (AddMonoidAlgebra.single (unitVec j) (1 : ℝ)) g - g)
        (Op.apply (AddMonoidAlgebra.single (unitVec j) (1 : ℝ)) g - g) := by
    simp only [Homogenization.Products.ip, Pi.sub_apply, hkx, sq]
  rw [e1, e2, ip_sub_left (fs_sub hkfs hg), ip_sub_right hkfs, ip_sub_right hg, hkk,
    ip_comm (Op.apply (AddMonoidAlgebra.single (unitVec j) (1 : ℝ)) g) g]
  ring

/-- Cauchy–Schwarz: `‖F‖² ≤ c²‖g‖²` gives `⟨F, g⟩ ≤ c‖g‖²`. -/
theorem ip_le_of_sq_le {F g : Pt d → ℝ} (hF : FS F) (hg : FS g) {c : ℝ} (hc : 0 ≤ c)
    (h : ∑ᶠ x, F x ^ 2 ≤ c ^ 2 * ∑ᶠ x, g x ^ 2) :
    Homogenization.Products.ip F g ≤ c * Homogenization.Products.ip g g := by
  classical
  set s := hF.toFinset ∪ hg.toFinset with hs
  have hmF : ∀ x, F x ≠ 0 → x ∈ s := fun x hx => by
    rw [hs, Finset.mem_union, Set.Finite.mem_toFinset]; exact Or.inl hx
  have hmg : ∀ x, g x ≠ 0 → x ∈ s := fun x hx => by
    rw [hs, Finset.mem_union, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]; exact Or.inr hx
  have e1 : Homogenization.Products.ip F g = ∑ x ∈ s, F x * g x :=
    finsum_eq_sum_of_support_subset _ fun x hx => hmF x (left_ne_zero_of_mul hx)
  have e2 : ∑ᶠ x, F x ^ 2 = ∑ x ∈ s, F x ^ 2 :=
    finsum_eq_sum_of_support_subset _ fun x hx => hmF x fun h0 => hx (by simp [h0])
  have e3 : Homogenization.Products.ip g g = ∑ x ∈ s, g x ^ 2 := by
    rw [Homogenization.Products.ip, finsum_eq_sum_of_support_subset _ fun x hx => hmg x (left_ne_zero_of_mul hx)]
    exact Finset.sum_congr rfl fun x _ => (sq (g x)).symm
  have e4 : ∑ᶠ x, g x ^ 2 = ∑ x ∈ s, g x ^ 2 :=
    finsum_eq_sum_of_support_subset _ fun x hx => hmg x fun h0 => hx (by simp [h0])
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s F g
  rw [e1, e3]
  rw [e2, e4] at h
  have hG : 0 ≤ ∑ x ∈ s, g x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  nlinarith [mul_le_mul_of_nonneg_right h hG, mul_nonneg hc hG]

end ExtraDimAux

open ExtraDimAux

/-- `⟨-dΔg, g⟩ = ½ Σ_j ‖g(· + e_j) - g‖²` for finitely supported `g`. -/
theorem neg_lap_pairing (g : Pt d → ℝ) (hg : FinSupp g) :
    ip ((-(d : ℝ)) • (lapN d).apply g) g = (1 / 2) * ∑ j : Fin d, ∑ᶠ x, (g (x + unitVec j) - g x) ^ 2 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [ip]
  have hd' : (d : ℝ) ≠ 0 := by positivity
  have e : (-(d : ℝ)) • (lapN d).apply g = (1 / 2 : ℝ) • (lapOp d).apply g := by
    rw [lapN, Op.apply_smul, smul_smul]
    congr 1
    field_simp
  rw [e, ip_eq, ip_comm, ip_smul_right hg, lapOp_eq, Op.apply_sum, ip_sum_right hg]
  congr 1
  exact Finset.sum_congr rfl fun j _ => ip_dirOp hg j

/-- "Lemma 4.1 gives `L ≥ 0`": `⟨Lg, g⟩ ≥ 0` for `L = aS + dΔ`, `a = (2θ)⁻¹`. -/
theorem extraL_nonneg (S : Op d) {θ : ℝ} (hθ : 0 < θ) (hcoer : IsCoercive S θ) (g : Pt d → ℝ)
    (hg : FinSupp g) : 0 ≤ ip ((extraL S (2 * θ)⁻¹).apply g) g := by
  have hc := hcoer g hg
  have hp := neg_lap_pairing g hg
  have e : (extraL S (2 * θ)⁻¹).apply g =
      (2 * θ)⁻¹ • S.apply g - (-(d : ℝ)) • (lapN d).apply g := by
    rw [extraL, Op.apply_add, Op.apply_smul, Op.apply_smul, neg_smul, sub_neg_eq_add]
  simp only [ip_eq] at hc hp ⊢
  rw [e, ip_sub_left hg, ip_smul_left hg, hp]
  have h2θ : 0 < 2 * θ := by positivity
  have key : (2 * θ)⁻¹ * Homogenization.Products.ip (S.apply g) g -
      1 / 2 * ∑ j : Fin d, ∑ᶠ x, (g (x + unitVec j) - g x) ^ 2 =
      (2 * θ)⁻¹ * (Homogenization.Products.ip (S.apply g) g -
        θ * ∑ j : Fin d, ∑ᶠ x, (g (x + unitVec j) - g x) ^ 2) := by
    field_simp
  rw [key]
  exact mul_nonneg (inv_nonneg.2 h2θ.le) (sub_nonneg.2 hc)

/-- `0 ≤ M ≤ I` for `M = I - L/q`, if `L ≥ 0` is self-adjoint and `‖L‖ ≤ q`. -/
theorem extraM_bounds (S : Op d) (a : ℝ) {q : ℕ} (hq : 1 ≤ q)
    (hsa : ∀ f g : Pt d → ℝ, FinSupp f → FinSupp g →
      ip ((extraL S a).apply f) g = ip f ((extraL S a).apply g))
    (hL : ∀ g : Pt d → ℝ, FinSupp g → 0 ≤ ip ((extraL S a).apply g) g)
    (hnorm : ∀ g : Pt d → ℝ, FinSupp g →
      ∑ᶠ x, ((extraL S a).apply g x) ^ 2 ≤ (q : ℝ) ^ 2 * ∑ᶠ x, g x ^ 2)
    (g : Pt d → ℝ) (hg : FinSupp g) :
    0 ≤ ip ((extraM S a q).apply g) g ∧ ip ((extraM S a q).apply g) g ≤ ip g g := by
  have _ := hsa  -- the self-adjointness of `L` is not needed for the quadratic form
  have hcs := ip_le_of_sq_le (fs_apply (extraL S a) hg) hg (Nat.cast_nonneg q) (hnorm g hg)
  have hL0 := hL g hg
  have e : (extraM S a q).apply g = g - (q : ℝ)⁻¹ • (extraL S a).apply g := by
    rw [extraM, Op.apply_sub, Op.apply_one, Op.apply_smul]
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  simp only [ip_eq] at hL0 ⊢
  rw [e, ip_sub_left hg, ip_smul_left hg]
  constructor
  · have : (q : ℝ)⁻¹ * Homogenization.Products.ip ((extraL S a).apply g) g ≤ Homogenization.Products.ip g g := by
      rw [inv_mul_le_iff₀ hq']; exact hcs
    linarith
  · have : 0 ≤ (q : ℝ)⁻¹ * Homogenization.Products.ip ((extraL S a).apply g) g :=
      mul_nonneg (inv_nonneg.2 hq'.le) hL0
    linarith

namespace ExtraDimAux

variable {q : ℕ}

/-- `ṽ(x, z) = 𝒯_{z₁+⋯+z_q}(M) v (x)`, with `x` the first `d` and `z` the last `q` coordinates. -/
theorem extQ_apply (M : Op d) (v : Pt d → ℝ) (y : Pt (d + q)) :
    extQ q M v y = (Polynomial.aeval M (Polynomial.Chebyshev.T ℝ (∑ k : Fin q, y (Fin.natAdd d k)))).apply
      v (fun i => y (Fin.castAdd q i)) := by
  rw [extQ, chebM, Homogenization.Products.T_abs]

theorem castAdd_ne_natAdd (i : Fin d) (k : Fin q) : Fin.castAdd q i ≠ Fin.natAdd d k := by
  intro h
  have := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at this
  omega

theorem unitVec_castAdd_castAdd (j i : Fin d) :
    (unitVec (Fin.castAdd q j) : Pt (d + q)) (Fin.castAdd q i) = (unitVec j : Pt d) i := by
  simp only [unitVec, Pi.single_apply, Fin.castAdd_inj]

theorem unitVec_castAdd_natAdd (j : Fin d) (k : Fin q) :
    (unitVec (Fin.castAdd q j) : Pt (d + q)) (Fin.natAdd d k) = 0 := by
  simp only [unitVec, Pi.single_apply, if_neg (castAdd_ne_natAdd j k).symm]

theorem unitVec_natAdd_castAdd (k : Fin q) (i : Fin d) :
    (unitVec (Fin.natAdd d k) : Pt (d + q)) (Fin.castAdd q i) = 0 := by
  simp only [unitVec, Pi.single_apply, if_neg (castAdd_ne_natAdd i k)]

theorem unitVec_natAdd_natAdd (k k' : Fin q) :
    (unitVec (Fin.natAdd d k) : Pt (d + q)) (Fin.natAdd d k') = if k' = k then 1 else 0 := by
  simp only [unitVec, Pi.single_apply, Fin.natAdd_inj]

theorem x_add_castAdd (y : Pt (d + q)) (j : Fin d) :
    (fun i => (y + unitVec (Fin.castAdd q j)) (Fin.castAdd q i)) =
      (fun i => y (Fin.castAdd q i)) + unitVec j := by
  funext i; simp only [Pi.add_apply, unitVec_castAdd_castAdd]

theorem x_sub_castAdd (y : Pt (d + q)) (j : Fin d) :
    (fun i => (y - unitVec (Fin.castAdd q j)) (Fin.castAdd q i)) =
      (fun i => y (Fin.castAdd q i)) - unitVec j := by
  funext i; simp only [Pi.sub_apply, unitVec_castAdd_castAdd]

theorem z_add_castAdd (y : Pt (d + q)) (j : Fin d) :
    ∑ k : Fin q, (y + unitVec (Fin.castAdd q j)) (Fin.natAdd d k) = ∑ k : Fin q, y (Fin.natAdd d k) := by
  simp only [Pi.add_apply, unitVec_castAdd_natAdd, add_zero]

theorem z_sub_castAdd (y : Pt (d + q)) (j : Fin d) :
    ∑ k : Fin q, (y - unitVec (Fin.castAdd q j)) (Fin.natAdd d k) = ∑ k : Fin q, y (Fin.natAdd d k) := by
  simp only [Pi.sub_apply, unitVec_castAdd_natAdd, sub_zero]

theorem x_add_natAdd (y : Pt (d + q)) (k : Fin q) :
    (fun i => (y + unitVec (Fin.natAdd d k)) (Fin.castAdd q i)) = fun i => y (Fin.castAdd q i) := by
  funext i; simp only [Pi.add_apply, unitVec_natAdd_castAdd, add_zero]

theorem x_sub_natAdd (y : Pt (d + q)) (k : Fin q) :
    (fun i => (y - unitVec (Fin.natAdd d k)) (Fin.castAdd q i)) = fun i => y (Fin.castAdd q i) := by
  funext i; simp only [Pi.sub_apply, unitVec_natAdd_castAdd, sub_zero]

theorem z_add_natAdd (y : Pt (d + q)) (k : Fin q) :
    ∑ k' : Fin q, (y + unitVec (Fin.natAdd d k)) (Fin.natAdd d k') =
      ∑ k' : Fin q, y (Fin.natAdd d k') + 1 := by
  simp [Pi.add_apply, Finset.sum_add_distrib, unitVec_natAdd_natAdd]

theorem z_sub_natAdd (y : Pt (d + q)) (k : Fin q) :
    ∑ k' : Fin q, (y - unitVec (Fin.natAdd d k)) (Fin.natAdd d k') =
      ∑ k' : Fin q, y (Fin.natAdd d k') - 1 := by
  simp [Pi.sub_apply, Finset.sum_sub_distrib, unitVec_natAdd_natAdd]

/-- `dΔ = -½ lapOp` as operators (both sides vanish for `d = 0`). -/
theorem d_smul_lapN (d : ℕ) : (d : ℝ) • lapN d = (-(1 / 2 : ℝ)) • lapOp d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [lapOp]
  · have hd' : (d : ℝ) ≠ 0 := by positivity
    rw [lapN, smul_smul]
    congr 1
    field_simp

/-- The Chebyshev recurrence `𝒯_{n+1}(M) + 𝒯_{n-1}(M) = 2M𝒯_n(M)`, applied to `v`. -/
theorem cheb_rec (M : Op d) (v : Pt d → ℝ) (n : ℤ) (x : Pt d) :
    (Polynomial.aeval M (Polynomial.Chebyshev.T ℝ (n + 1))).apply v x +
      (Polynomial.aeval M (Polynomial.Chebyshev.T ℝ (n - 1))).apply v x =
      2 * M.apply ((Polynomial.aeval M (Polynomial.Chebyshev.T ℝ n)).apply v) x := by
  have key : Polynomial.aeval M (Polynomial.Chebyshev.T ℝ (n + 1)) =
      M * Polynomial.aeval M (Polynomial.Chebyshev.T ℝ n) +
        M * Polynomial.aeval M (Polynomial.Chebyshev.T ℝ n) -
        Polynomial.aeval M (Polynomial.Chebyshev.T ℝ (n - 1)) := by
    rw [Polynomial.Chebyshev.T_add_one, map_sub, map_mul, map_mul, Polynomial.aeval_X, map_ofNat,
      two_mul, add_mul]
  rw [key]
  simp only [Op.apply_sub, Op.apply_add, Op.apply_mul, Pi.sub_apply, Pi.add_apply]
  ring

/-- `S` commutes with `p(M)`. -/
theorem apply_comm (S B : Op d) (v : Pt d → ℝ) : S.apply (B.apply v) = B.apply (S.apply v) := by
  rw [← Op.apply_mul, ← Op.apply_mul, mul_comm]

/-- `Mf = f - q⁻¹(aSf - ½ lapOp f)`. -/
theorem extraM_apply (S : Op d) (a : ℝ) (q : ℕ) (f : Pt d → ℝ) (x : Pt d) :
    (extraM S a q).apply f x =
      f x - (q : ℝ)⁻¹ * (a * S.apply f x - 1 / 2 * (lapOp d).apply f x) := by
  rw [extraM, extraL, d_smul_lapN]
  simp only [Op.apply_sub, Op.apply_one, Op.apply_smul, Op.apply_add, Pi.sub_apply, Pi.smul_apply,
    Pi.add_apply, smul_eq_mul]
  ring

/-- Step 1 for `r = 1`: `(d+q)Δ_{d+q} ṽ = -a (Sv)~`. -/
theorem step1_base (S : Op d) (a : ℝ) (hq : 1 ≤ q) (v : Pt d → ℝ) (y : Pt (d + q)) :
    (((d + q : ℕ) : ℝ) • lapN (d + q)).apply (extQ q (extraM S a q) v) y =
      -a * extQ q (extraM S a q) (S.apply v) y := by
  rw [Op.apply_smul, Pi.smul_apply, smul_eq_mul, lapN_apply, LSA.discreteLaplacian,
    Fin.sum_univ_add]
  simp only [extQ_apply, x_add_castAdd, x_sub_castAdd, z_add_castAdd, z_sub_castAdd,
    x_add_natAdd, x_sub_natAdd, z_add_natAdd, z_sub_natAdd]
  generalize (fun i => y (Fin.castAdd q i)) = x
  generalize ∑ k : Fin q, y (Fin.natAdd d k) = n
  set M := extraM S a q with hM
  set F : Pt d → ℝ := (Polynomial.aeval M (Polynomial.Chebyshev.T ℝ n)).apply v with hF
  have hold : ∑ j : Fin d, ((F (x + unitVec j) - F x) + (F (x - unitVec j) - F x)) =
      -(lapOp d).apply F x := by
    rw [Homogenization.Products.lapOp_apply', ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hrec := cheb_rec M v n x
  have hMF := extraM_apply S a q F x
  have hSF : S.apply F = (Polynomial.aeval M (Polynomial.Chebyshev.T ℝ n)).apply (S.apply v) := by
    rw [hF, apply_comm]
  rw [hSF] at hMF
  rw [hold, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hc : ((d + q : ℕ) : ℝ) ≠ 0 := by positivity
  have hc2 : ((d + q : ℕ) : ℝ) * (2 * ((d + q : ℕ) : ℝ))⁻¹ = 1 / 2 := by field_simp
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  have hqinv : (q : ℝ) * (q : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hq0
  rw [← mul_assoc, hc2]
  rw [← hM] at hMF
  linear_combination ((q : ℝ) / 2) * hrec + (q : ℝ) * hMF -
    (a * (Polynomial.aeval M (Polynomial.Chebyshev.T ℝ n)).apply (S.apply v) x -
      1 / 2 * (lapOp d).apply F x) * hqinv

end ExtraDimAux

/-- `ṽ(·, 0) = v`. -/
theorem extQ_zero (q : ℕ) (M : Op d) (v : Pt d → ℝ) (x : Pt d) :
    extQ q M v (appendPt x 0) = v x := by
  have h1 : (fun i => appendPt x (0 : Pt q) (Fin.castAdd q i)) = x :=
    funext fun i => Fin.append_left _ _ _
  have h2 : ∑ k : Fin q, appendPt x (0 : Pt q) (Fin.natAdd d k) = 0 := by simp [appendPt]
  rw [extQ_apply, h1, h2, Polynomial.Chebyshev.T_zero, map_one, Op.apply_one]

/-- Step 1: `((d+q)Δ_{d+q})^r ṽ = (-a)^r (S^r v)~`, where `M = I - L/q`, `L = aS + dΔ`. -/
theorem extra_step_1 (S : Op d) (a : ℝ) {q : ℕ} (hq : 1 ≤ q) (r : ℕ) (v : Pt d → ℝ)
    (y : Pt (d + q)) :
    ((((d + q : ℕ) : ℝ) • lapN (d + q)) ^ r).apply (extQ q (extraM S a q) v) y =
      (-a) ^ r * extQ q (extraM S a q) ((S ^ r).apply v) y := by
  induction r generalizing v y with
  | zero => simp [Op.apply_one]
  | succ r ih =>
    have hbase : (((d + q : ℕ) : ℝ) • lapN (d + q)).apply (extQ q (extraM S a q) v) =
        (-a) • extQ q (extraM S a q) (S.apply v) := by
      funext y'
      rw [step1_base S a hq v y', Pi.smul_apply, smul_eq_mul]
    rw [pow_succ, Op.apply_mul, hbase, Op.apply_fsmul, Pi.smul_apply, smul_eq_mul, ih, pow_succ S r,
      Op.apply_mul]
    ring

namespace ExtraDimAux

open Homogenization.Products (Loc loc_sum loc_smul loc_mono loc_pow)

variable {q : ℕ}

/-- An operator supported in `Q_R` has range `R`. -/
theorem loc_of_support {M : Op d} {R : ℕ} (hR : M.coeff.support ⊆ cube d R) : Loc M R :=
  fun _ _ _ hfg x hx => Op.apply_congr M hR hfg x hx

/-- Finite propagation: `p(M)` has range `deg p · R`. -/
theorem loc_aeval_R {M : Op d} {R : ℕ} (hM : Loc M R) (p : Polynomial ℝ) :
    Loc (Polynomial.aeval M p) (p.natDegree * R) := by
  rw [Polynomial.aeval_eq_sum_range]
  refine loc_sum _ _ fun i hi => loc_smul _ (loc_mono (loc_pow hM i) ?_)
  rw [Finset.mem_range] at hi
  exact Nat.mul_le_mul_right _ (by omega)

/-- `𝒯_n(M)` has range `|n| R`. -/
theorem loc_chebM {M : Op d} {R : ℕ} (hR : M.coeff.support ⊆ cube d R) (n : ℤ) :
    Loc (Polynomial.aeval M (Polynomial.Chebyshev.T ℝ n)) (n.natAbs * R) := by
  have h := loc_aeval_R (loc_of_support hR) (Polynomial.Chebyshev.T ℝ n)
  rwa [Polynomial.Chebyshev.natDegree_T] at h

theorem x_mem_cube {n : ℕ} {y : Pt (d + q)} (hy : y ∈ cube (d + q) n) :
    (fun i => y (Fin.castAdd q i)) ∈ cube d n := by
  simp only [cube, Fintype.mem_piFinset] at hy ⊢
  exact fun i => hy _

theorem z_mem_cube {n : ℕ} {y : Pt (d + q)} (hy : y ∈ cube (d + q) n) :
    (fun k => y (Fin.natAdd d k)) ∈ cube q n := by
  simp only [cube, Fintype.mem_piFinset] at hy ⊢
  exact fun k => hy _

/-- `|z₁ + ⋯ + z_q| ≤ qn` for `z ∈ Q_n^q`. -/
theorem natAbs_sum_le {n : ℕ} {z : Pt q} (hz : z ∈ cube q n) : (∑ k, z k).natAbs ≤ q * n := by
  simp only [cube, Fintype.mem_piFinset, Finset.mem_Icc] at hz
  have h1 : |∑ k, z k| ≤ ∑ k, |z k| := Finset.abs_sum_le_sum_abs _ _
  have h2 : ∑ k, |z k| ≤ ∑ _k : Fin q, (n : ℤ) := Finset.sum_le_sum fun k _ => abs_le.2 (hz k)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  rw [← Int.ofNat_le, Int.natCast_natAbs]
  push_cast
  linarith

/-- `3N'(1 + qR) ≤ ⌊3N⌋`, `N' = ⌊N/(1 + qR)⌋`. -/
theorem scale_le {N : ℝ} (hN : 0 ≤ N) (R : ℕ) :
    3 * ⌊N / (1 + q * R)⌋₊ + q * (3 * ⌊N / (1 + q * R)⌋₊) * R ≤ ⌊3 * N⌋₊ := by
  have hK : (0 : ℝ) < 1 + q * R := by positivity
  apply Nat.le_floor
  have h1 : (⌊N / (1 + q * R)⌋₊ : ℝ) ≤ N / (1 + q * R) := Nat.floor_le (div_nonneg hN hK.le)
  have h2 : (⌊N / (1 + q * R)⌋₊ : ℝ) * (1 + q * R) ≤ N := (le_div_iff₀ hK).1 h1
  push_cast
  nlinarith

end ExtraDimAux

/-- Step 2, first claim: if `S^r v = 0` in `Q_{3N}`, then `Δ_{d+q}^r ṽ = 0` in `Q_{3N'}^{d+q}`,
`N' = ⌊N/(1 + qR_M)⌋`. -/
theorem extra_step_2_harmonic (S : Op d) (a : ℝ) {q : ℕ} (hq : 1 ≤ q) {R : ℕ}
    (hR : (extraM S a q).coeff.support ⊆ cube d R) {N : ℝ} (hN : 0 ≤ N) (r : ℕ) (v : Pt d → ℝ)
    (hv : ∀ x ∈ cube d ⌊3 * N⌋₊, (S ^ r).apply v x = 0) :
    ∀ y ∈ cube (d + q) (3 * ⌊N / (1 + q * R)⌋₊),
      ((lapN (d + q)) ^ r).apply (extQ q (extraM S a q) v) y = 0 := by
  intro y hy
  -- `(S^r v)~` vanishes at `y`: it uses `S^r v` only on `Q_{3N'(1+qR)} ⊆ Q_{3N}`
  have hzero : extQ q (extraM S a q) ((S ^ r).apply v) y = 0 := by
    rw [extQ_apply]
    have hn := natAbs_sum_le (z_mem_cube hy)
    have hle := scale_le hN R (q := q)
    have h := loc_chebM hR (∑ k : Fin q, y (Fin.natAdd d k)) (3 * ⌊N / (1 + q * R)⌋₊)
      ((S ^ r).apply v) 0 (fun z hz => hv z (Homogenization.Products.cube_mono
        (le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right R hn) _) hle) hz)) _ (x_mem_cube hy)
    rw [h, Op.OpAlg.apply_zero_fun]
    rfl
  have h1 := extra_step_1 S a hq r v y
  rw [hzero, mul_zero, smul_pow, Op.apply_smul, Pi.smul_apply, smul_eq_mul] at h1
  have hc : ((d + q : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : d + q ≠ 0)
  exact (mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ hc)

namespace ExtraDimAux

open Homogenization.Products (SymOp PosOp symOp_one symOp_add symOp_sub symOp_mul symOp_aeval posOp_add
  posOp_conj ip_add_right ip_self_nonneg T_pell)

variable {q : ℕ}

/-- Since `0 ≤ M ≤ I` and `M` is self-adjoint, `𝒯_n(M)` is a contraction of `ℓ²(ℤ^d)` (Pell's
equation `𝒯_n² + (1 - X²)𝒰_{n-1}² = 1`, as in the proof of `Homogenization.cheb_contraction`):
`2(I - 𝒯_n(M)²) = B₊(I - M)B₊ + B₋(I + M)B₋`, `B_± = (I ± M)𝒰_{n-1}(M)`. -/
theorem chebM_contraction (M : Op d)
    (hsa : ∀ f g : Pt d → ℝ, FinSupp f → FinSupp g → ip (M.apply f) g = ip f (M.apply g))
    (hM : ∀ g : Pt d → ℝ, FinSupp g → 0 ≤ ip (M.apply g) g ∧ ip (M.apply g) g ≤ ip g g)
    (n : ℤ) (f : Pt d → ℝ) (hf : FS f) :
    ∑ᶠ x, ((Polynomial.aeval M (Polynomial.Chebyshev.T ℝ n)).apply f x) ^ 2 ≤ ∑ᶠ x, f x ^ 2 := by
  have hA : SymOp M := fun g h hg hh => (hsa g h hg hh).symm
  have hP1 : PosOp (1 - M) := fun h hh => by
    have h2 := (hM h hh).2
    rw [ip_eq, ip_eq] at h2
    rw [Op.apply_sub, Op.apply_one, ip_sub_right hh, ip_comm h (M.apply h)]
    linarith
  have hP2 : PosOp (1 + M) := fun h hh => by
    have h1 := (hM h hh).1
    rw [ip_eq] at h1
    rw [Op.apply_add, Op.apply_one, ip_add_right hh, ip_comm h (M.apply h)]
    linarith [ip_self_nonneg h]
  set Tn : Op d := Polynomial.aeval M (Polynomial.Chebyshev.T ℝ n) with hTn
  set V : Op d := Polynomial.aeval M (Polynomial.Chebyshev.U ℝ (n - 1)) with hV
  have hpell : Tn ^ 2 + (1 - M ^ 2) * V ^ 2 = 1 := by
    have := congrArg (Polynomial.aeval M) (T_pell n)
    simpa only [map_add, map_mul, map_pow, map_sub, map_one, Polynomial.aeval_X] using this
  have hkey : 2 * (1 - Tn * Tn) = (1 + M) * V * (1 - M) * ((1 + M) * V) +
      (1 - M) * V * (1 + M) * ((1 - M) * V) := by
    linear_combination (-2 : Op d) * hpell
  have hpos : PosOp (2 * (1 - Tn * Tn)) := by
    rw [hkey]
    exact posOp_add (posOp_conj (symOp_mul (symOp_add symOp_one hA) (symOp_aeval hA _)) hP1)
      (posOp_conj (symOp_mul (symOp_sub symOp_one hA) (symOp_aeval hA _)) hP2)
  have hT : SymOp Tn := symOp_aeval hA _
  have h1 := hpos f hf
  rw [two_mul, Op.apply_add, ip_add_right hf, Op.apply_sub, Op.apply_one, Op.apply_mul,
    ip_sub_right hf, hT f _ hf (fs_apply _ hf)] at h1
  have h2 : Homogenization.Products.ip (Op.apply Tn f) (Op.apply Tn f) ≤ Homogenization.Products.ip f f := by linarith
  simpa only [Homogenization.Products.ip, sq] using h2

/-- Truncation: on `Q_m`, `𝒯_n(M) v` uses only `v` on `Q_{m + |n|R}`, so
`‖𝒯_n(M) v‖_{L²(Q_m)} ≤ ‖v‖_{L²(Q_{m+|n|R})}`. -/
theorem chebM_truncation (M : Op d) {R : ℕ} (hR : M.coeff.support ⊆ cube d R)
    (hsa : ∀ f g : Pt d → ℝ, FinSupp f → FinSupp g → ip (M.apply f) g = ip f (M.apply g))
    (hM : ∀ g : Pt d → ℝ, FinSupp g → 0 ≤ ip (M.apply g) g ∧ ip (M.apply g) g ≤ ip g g)
    (n : ℤ) (m : ℕ) (v : Pt d → ℝ) :
    ∑ x ∈ cube d m, ((Polynomial.aeval M (Polynomial.Chebyshev.T ℝ n)).apply v x) ^ 2 ≤
      ∑ x ∈ cube d (m + n.natAbs * R), v x ^ 2 := by
  classical
  set v' : Pt d → ℝ := fun x => if x ∈ cube d (m + n.natAbs * R) then v x else 0 with hv'
  have hv'fs : FS v' := (cube d (m + n.natAbs * R)).finite_toSet.subset fun x hx => by
    by_contra h
    exact hx (if_neg h)
  have hagree : ∀ x ∈ cube d m, (Polynomial.aeval M (Polynomial.Chebyshev.T ℝ n)).apply v x =
      (Polynomial.aeval M (Polynomial.Chebyshev.T ℝ n)).apply v' x :=
    loc_chebM hR n m v v' fun y hy => (if_pos hy).symm
  calc ∑ x ∈ cube d m, ((Polynomial.aeval M (Polynomial.Chebyshev.T ℝ n)).apply v x) ^ 2
      = ∑ x ∈ cube d m, ((Polynomial.aeval M (Polynomial.Chebyshev.T ℝ n)).apply v' x) ^ 2 :=
        Finset.sum_congr rfl fun x hx => by rw [hagree x hx]
    _ ≤ ∑ᶠ x, ((Polynomial.aeval M (Polynomial.Chebyshev.T ℝ n)).apply v' x) ^ 2 :=
        Homogenization.Products.sum_sq_le_finsum (fs_apply _ hv'fs) _
    _ ≤ ∑ᶠ x, v' x ^ 2 := chebM_contraction M hsa hM n v' hv'fs
    _ = ∑ x ∈ cube d (m + n.natAbs * R), v x ^ 2 := by
        rw [finsum_eq_sum_of_support_subset (s := cube d (m + n.natAbs * R))]
        · exact Finset.sum_congr rfl fun x hx => by simp only [hv', if_pos hx]
        · intro x hx
          by_contra h
          rw [Finset.mem_coe] at h
          apply hx
          simp only [hv', if_neg h]
          ring

theorem extQ_appendPt (M : Op d) (v : Pt d → ℝ) (x : Pt d) (z : Pt q) :
    extQ q M v (appendPt x z) =
      (Polynomial.aeval M (Polynomial.Chebyshev.T ℝ (∑ k, z k))).apply v x := by
  rw [extQ_apply]
  simp only [appendPt, Fin.append_left, Fin.append_right]

/-- `Q_n^{d+q} = Q_n^d × Q_n^q`. -/
theorem sum_cube_append (n : ℕ) (F : Pt (d + q) → ℝ) :
    ∑ y ∈ cube (d + q) n, F y = ∑ x ∈ cube d n, ∑ z ∈ cube q n, F (appendPt x z) := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij'
    (fun y => ((fun i => y (Fin.castAdd q i)), (fun k => y (Fin.natAdd d k))))
    (fun p => appendPt p.1 p.2) (fun y hy => Finset.mem_product.2 ⟨x_mem_cube hy, z_mem_cube hy⟩)
    ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨hx, hz⟩ := Finset.mem_product.1 hp
    simp only [cube, Fintype.mem_piFinset] at hx hz ⊢
    intro i
    refine Fin.addCases (fun i => ?_) (fun k => ?_) i
    · simp only [appendPt, Fin.append_left]; exact hx i
    · simp only [appendPt, Fin.append_right]; exact hz k
  · intro y _; exact Fin.append_castAdd_natAdd
  · intro p _; simp [appendPt]
  · intro y _; simp only [appendPt, Fin.append_castAdd_natAdd]

theorem sq_le_linfNorm {Q : Finset (Pt d)} (v : Pt d → ℝ) {x : Pt d} (hx : x ∈ Q) :
    v x ^ 2 ≤ linfNorm Q v ^ 2 := by
  have h1 : ‖v x‖₊ ≤ Q.sup fun x => ‖v x‖₊ := Finset.le_sup (f := fun x => ‖v x‖₊) hx
  have h2 : |v x| ≤ linfNorm Q v := by
    have := NNReal.coe_le_coe.mpr h1
    rw [coe_nnnorm, Real.norm_eq_abs] at this
    exact this
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) h2 2

/-- `2⌊3N⌋ + 1 ≤ (6K + 1)(6N' + 1)`, `N' = ⌊N/K⌋`, `K ≥ 1`. -/
theorem cube_ratio {N K : ℝ} (hN : 0 ≤ N) (hK : 1 ≤ K) :
    2 * (⌊3 * N⌋₊ : ℝ) + 1 ≤ (6 * K + 1) * (2 * ((3 * ⌊N / K⌋₊ : ℕ) : ℝ) + 1) := by
  have hK0 : 0 < K := by linarith
  have h1 : (⌊3 * N⌋₊ : ℝ) ≤ 3 * N := Nat.floor_le (by positivity)
  have h2 : N < (⌊N / K⌋₊ + 1) * K := (div_lt_iff₀ hK0).1 (Nat.lt_floor_add_one (N / K))
  have hF0 : (0 : ℝ) ≤ ⌊N / K⌋₊ := Nat.cast_nonneg _
  push_cast
  nlinarith [mul_nonneg hK0.le hF0]

end ExtraDimAux

/-- Step 2, second claim: `‖ṽ‖_{L̲²(Q_{3N'}^{d+q})} ≤ C ‖v‖_{L^∞(Q_{3N})}`, with `C ≥ 1` depending
only on `S` (through `a`, `q` and `R_M`), when `0 ≤ M ≤ I`. -/
theorem extra_step_2_bound (S : Op d) (a : ℝ) {q : ℕ} (hq : 1 ≤ q) {R : ℕ}
    (hR : (extraM S a q).coeff.support ⊆ cube d R)
    (hsa : ∀ f g : Pt d → ℝ, FinSupp f → FinSupp g →
      ip ((extraM S a q).apply f) g = ip f ((extraM S a q).apply g))
    (hM : ∀ g : Pt d → ℝ, FinSupp g →
      0 ≤ ip ((extraM S a q).apply g) g ∧ ip ((extraM S a q).apply g) g ≤ ip g g) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ N : ℝ, 0 ≤ N → ∀ v : Pt d → ℝ,
      avgL2 (cube (d + q) (3 * ⌊N / (1 + q * R)⌋₊)) (extQ q (extraM S a q) v) ≤
        C * linfNorm (cube d ⌊3 * N⌋₊) v := by
  have hK1 : (1 : ℝ) ≤ 1 + q * R := by
    have : (0 : ℝ) ≤ q * R := by positivity
    linarith
  refine ⟨(6 * (1 + q * R) + 1) ^ d, one_le_pow₀ (by linarith), ?_⟩
  intro N hN v
  set M := extraM S a q with hMdef
  set n := 3 * ⌊N / (1 + q * R)⌋₊ with hn
  set B := linfNorm (cube d ⌊3 * N⌋₊) v with hB
  set Bv : ℝ := 2 * (⌊3 * N⌋₊ : ℝ) + 1 with hBv
  have hB0 : 0 ≤ B := NNReal.coe_nonneg _
  -- each slice `z ∈ Q_n^q`: `‖ṽ(·, z)‖_{L²(Q_n)} ≤ ‖v‖_{L²(Q_{3N})}`
  have hslice : ∀ z ∈ cube q n, ∑ x ∈ cube d n, extQ q M v (appendPt x z) ^ 2 ≤
      ∑ x ∈ cube d ⌊3 * N⌋₊, v x ^ 2 := by
    intro z hz
    simp only [extQ_appendPt]
    refine (chebM_truncation M hR hsa hM _ n v).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Homogenization.Products.cube_mono ?_) fun _ _ _ => sq_nonneg _)
    exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right R (natAbs_sum_le hz)) _)
      (scale_le hN R)
  have hvB : ∑ x ∈ cube d ⌊3 * N⌋₊, v x ^ 2 ≤ Bv ^ d * B ^ 2 := by
    calc ∑ x ∈ cube d ⌊3 * N⌋₊, v x ^ 2 ≤ ∑ _x ∈ cube d ⌊3 * N⌋₊, B ^ 2 :=
          Finset.sum_le_sum fun x hx => sq_le_linfNorm v hx
      _ = Bv ^ d * B ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul, Homogenization.Products.card_cube]
  -- average over `z`
  have hsum : ∑ y ∈ cube (d + q) n, extQ q M v y ^ 2 ≤
      (2 * (n : ℝ) + 1) ^ q * (Bv ^ d * B ^ 2) := by
    rw [sum_cube_append, Finset.sum_comm]
    calc ∑ z ∈ cube q n, ∑ x ∈ cube d n, extQ q M v (appendPt x z) ^ 2
        ≤ ∑ _z ∈ cube q n, Bv ^ d * B ^ 2 :=
          Finset.sum_le_sum fun z hz => (hslice z hz).trans hvB
      _ = (2 * (n : ℝ) + 1) ^ q * (Bv ^ d * B ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul, Homogenization.Products.card_cube]
  have hratio : Bv ≤ (6 * (1 + q * R) + 1) * (2 * (n : ℝ) + 1) := cube_ratio hN hK1
  set A : ℝ := 2 * (n : ℝ) + 1 with hA
  have hA0 : 0 < A := by positivity
  have hBv0 : 0 ≤ Bv := by positivity
  unfold avgL2
  rw [Homogenization.Products.card_cube]
  calc √((A ^ (d + q))⁻¹ * ∑ y ∈ cube (d + q) n, extQ q M v y ^ 2)
      ≤ √(((6 * (1 + q * R) + 1) ^ d * B) ^ 2) := by
        apply Real.sqrt_le_sqrt
        calc (A ^ (d + q))⁻¹ * ∑ y ∈ cube (d + q) n, extQ q M v y ^ 2
            ≤ (A ^ (d + q))⁻¹ * (A ^ q * (Bv ^ d * B ^ 2)) :=
              mul_le_mul_of_nonneg_left hsum (by positivity)
          _ = (Bv / A) ^ d * B ^ 2 := by
              rw [pow_add, div_pow]
              field_simp
          _ ≤ (6 * (1 + q * R) + 1) ^ d * B ^ 2 :=
              mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hA0).2 hratio) d) (sq_nonneg _)
          _ ≤ ((6 * (1 + q * R) + 1) ^ d * B) ^ 2 := by
              rw [mul_pow]
              exact mul_le_mul_of_nonneg_right
                (le_self_pow₀ (one_le_pow₀ (by linarith)) two_ne_zero) (sq_nonneg _)
    _ = (6 * (1 + q * R) + 1) ^ d * B := Real.sqrt_sq (by positivity)

namespace ExtraDimAux

variable {q : ℕ}

/-- `‖Lg‖ ≤ (Σ_b |L_b|) ‖g‖`: Cauchy–Schwarz at each site, then translation invariance of `ℓ²`. -/
theorem norm_bound (L : Op d) (g : Pt d → ℝ) (hg : FS g) :
    ∑ᶠ x, (L.apply g x) ^ 2 ≤ (∑ b ∈ L.coeff.support, |L.coeff b|) ^ 2 * ∑ᶠ x, g x ^ 2 := by
  classical
  set c := ∑ b ∈ L.coeff.support, |L.coeff b| with hc
  have hc0 : 0 ≤ c := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hLg : FS (L.apply g) := fs_apply L hg
  have hpt : ∀ x, (L.apply g x) ^ 2 ≤ c * ∑ b ∈ L.coeff.support, |L.coeff b| * g (x + b) ^ 2 := by
    intro x
    exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ => abs_nonneg _)
      (fun _ _ => by positivity) (fun b _ => by rw [mul_pow, ← sq_abs (L.coeff b)]; ring_nf; rfl)
  have hshift : ∀ b, ∑ x ∈ hLg.toFinset, g (x + b) ^ 2 ≤ ∑ᶠ x, g x ^ 2 := by
    intro b
    have hfs : FS (fun x => g (x + b)) := hg.preimage (add_left_injective b).injOn
    refine (Homogenization.Products.sum_sq_le_finsum hfs _).trans (le_of_eq ?_)
    exact finsum_comp_equiv (Equiv.addRight b) (f := fun x => g x ^ 2)
  have e1 : ∑ᶠ x, (L.apply g x) ^ 2 = ∑ x ∈ hLg.toFinset, (L.apply g x) ^ 2 :=
    finsum_eq_sum_of_support_subset _ fun x hx => by
      rw [Finset.mem_coe, Set.Finite.mem_toFinset]
      exact fun h0 => hx (by simp [h0])
  calc ∑ᶠ x, (L.apply g x) ^ 2 = ∑ x ∈ hLg.toFinset, (L.apply g x) ^ 2 := e1
    _ ≤ ∑ x ∈ hLg.toFinset, c * ∑ b ∈ L.coeff.support, |L.coeff b| * g (x + b) ^ 2 :=
        Finset.sum_le_sum fun x _ => hpt x
    _ = c * ∑ b ∈ L.coeff.support, |L.coeff b| * ∑ x ∈ hLg.toFinset, g (x + b) ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp only [Finset.mul_sum]
    _ ≤ c * ∑ b ∈ L.coeff.support, |L.coeff b| * ∑ᶠ x, g x ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ =>
          mul_le_mul_of_nonneg_left (hshift b) (abs_nonneg _)) hc0
    _ = c ^ 2 * ∑ᶠ x, g x ^ 2 := by rw [← Finset.sum_mul, ← hc]; ring

/-- `M` has a range: its support lies in some cube `Q_R`. -/
theorem exists_support_cube (M : Op d) : ∃ R : ℕ, M.coeff.support ⊆ cube d R := by
  refine ⟨M.coeff.support.sup fun b => Finset.univ.sup fun i => (b i).natAbs, fun b hb => ?_⟩
  simp only [cube, Fintype.mem_piFinset, Finset.mem_Icc]
  intro i
  have h1 : (b i).natAbs ≤ Finset.univ.sup fun i => (b i).natAbs :=
    Finset.le_sup (f := fun i => (b i).natAbs) (Finset.mem_univ i)
  have h2 := Finset.le_sup (f := fun b : Pt d => Finset.univ.sup fun i => (b i).natAbs) hb
  have h3 := h1.trans h2
  rw [← Int.ofNat_le, Int.natCast_natAbs] at h3
  exact abs_le.1 h3

/-- The restriction `P(x, 0)` of a polynomial `P(x, z)` on `ℤ^{d+q}`. -/
def restrictZ (P : MvPolynomial (Fin (d + q)) ℝ) : MvPolynomial (Fin d) ℝ :=
  MvPolynomial.bind₁ (Fin.append (fun i => MvPolynomial.X i) (fun _ => 0)) P

theorem totalDegree_restrictZ (P : MvPolynomial (Fin (d + q)) ℝ) :
    (restrictZ P).totalDegree ≤ P.totalDegree := by
  refine Homogenization.Products.totalDegree_bind₁_le _ (fun i => ?_) P
  refine Fin.addCases (fun i => ?_) (fun k => ?_) i
  · simp [MvPolynomial.totalDegree_X]
  · simp

theorem evalZ_restrictZ (P : MvPolynomial (Fin (d + q)) ℝ) (x : Pt d) :
    evalZ (restrictZ P) x = evalZ P (appendPt x (0 : Pt q)) := by
  unfold evalZ restrictZ
  show MvPolynomial.aeval _ (MvPolynomial.bind₁ _ P) = MvPolynomial.aeval _ P
  rw [MvPolynomial.aeval_bind₁]
  have hf : (fun i => MvPolynomial.aeval (fun i => (x i : ℝ))
      (Fin.append (fun i => (MvPolynomial.X i : MvPolynomial (Fin d) ℝ)) (fun _ : Fin q => 0) i)) =
      fun i => ((appendPt x (0 : Pt q) i : ℤ) : ℝ) := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun k => ?_) i
    · simp [appendPt]
    · simp [appendPt]
  rw [hf]

theorem appendPt_zero_mem {n n' : ℕ} (h : n ≤ n') {x : Pt d} (hx : x ∈ cube d n) :
    appendPt x (0 : Pt q) ∈ cube (d + q) n' := by
  simp only [cube, Fintype.mem_piFinset, Finset.mem_Icc] at hx ⊢
  intro i
  refine Fin.addCases (fun i => ?_) (fun k => ?_) i
  · simp only [appendPt, Fin.append_left]
    have := hx i
    omega
  · simp only [appendPt, Fin.append_right, Pi.zero_apply]
    omega

end ExtraDimAux

/-- Step 3: Lemma 2.2 holds with `S` in place of `Δ`, for every self-adjoint coercive `S`, with `ρ`
and `N₀` depending on `S`. -/
theorem lemma_4_2_of_coercive (hd : 1 ≤ d) (S : Op d)
    (hsa : ∀ f g : Pt d → ℝ, FinSupp f → FinSupp g → ip (S.apply f) g = ip f (S.apply g))
    {θ : ℝ} (hθ : 0 < θ) (hcoer : IsCoercive S θ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ N₀ : ℝ, PolyApprox S (1 / 2) ρ N₀ := by
  -- `a = (2θ)⁻¹`, `L = aS + dΔ`, an integer `q ≥ Σ_b |L_b| ≥ ‖L‖`, `M = I - L/q`
  set a : ℝ := (2 * θ)⁻¹ with ha
  set c := ∑ b ∈ (extraL S a).coeff.support, |(extraL S a).coeff b| with hc
  have hc0 : 0 ≤ c := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set q : ℕ := ⌈c⌉₊ + 1 with hqdef
  have hq : 1 ≤ q := by omega
  have hcq : c ≤ q := by
    have := Nat.le_ceil c
    rw [hqdef]
    push_cast
    linarith
  have hnorm : ∀ g : Pt d → ℝ, FinSupp g →
      ∑ᶠ x, ((extraL S a).apply g x) ^ 2 ≤ (q : ℝ) ^ 2 * ∑ᶠ x, g x ^ 2 := fun g hg =>
    (norm_bound (extraL S a) g hg).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hc0 hcq 2) (finsum_nonneg fun _ => sq_nonneg _))
  -- self-adjointness of `L` and `M`, from that of `S` and `Δ`
  have hsymS : Homogenization.Products.SymOp S := fun f g hf hg => (hsa f g hf hg).symm
  have hsymL : Homogenization.Products.SymOp (extraL S a) := by
    rw [extraL, d_smul_lapN]
    exact Homogenization.Products.symOp_add (Homogenization.Products.symOp_smul _ hsymS)
      (Homogenization.Products.symOp_smul _ Homogenization.Products.symOp_lap)
  have hsaL : ∀ f g : Pt d → ℝ, FinSupp f → FinSupp g →
      ip ((extraL S a).apply f) g = ip f ((extraL S a).apply g) :=
    fun f g hf hg => (hsymL f g hf hg).symm
  have hsymM : Homogenization.Products.SymOp (extraM S a q) :=
    Homogenization.Products.symOp_sub Homogenization.Products.symOp_one (Homogenization.Products.symOp_smul _ hsymL)
  have hsaM : ∀ f g : Pt d → ℝ, FinSupp f → FinSupp g →
      ip ((extraM S a q).apply f) g = ip f ((extraM S a q).apply g) :=
    fun f g hf hg => (hsymM f g hf hg).symm
  -- `0 ≤ M ≤ I`
  have hMb := extraM_bounds S a hq hsaL (extraL_nonneg S hθ hcoer) hnorm
  -- a range `R` of `M` and the constant `C` of Step 2
  obtain ⟨R, hR⟩ := exists_support_cube (extraM S a q)
  obtain ⟨C, hC1, hCb⟩ := extra_step_2_bound S a hq hR hsaM hMb
  -- Lemma 2.2 with `L̲²` data on `ℤ^{d+q}`
  obtain ⟨ρ', hρ', N₀', hN₀'⟩ := lemma_2_2_avg (d := d + q) (by omega) hC1
  have hK1 : (1 : ℝ) ≤ 1 + q * R := by
    have : (0 : ℝ) ≤ q * R := by positivity
    linarith
  have hK0 : (0 : ℝ) < 1 + q * R := by linarith
  refine ⟨ρ' / (2 * (1 + q * R)), by positivity, (1 + q * R) * ((N₀' : ℝ) + 2), ?_⟩
  intro N hN m r hm hmρ hr hrm v hv
  have hN0 : 0 ≤ N := le_trans (by positivity) hN
  -- the scale `N' = ⌊N/(1 + qR)⌋`
  have ht : (N₀' : ℝ) + 2 ≤ N / (1 + q * R) := (le_div_iff₀ hK0).2 (by linarith)
  have hN'1 : N₀' + 2 ≤ ⌊N / (1 + q * R)⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hN'2 : N / (1 + q * R) < ⌊N / (1 + q * R)⌋₊ + 1 := Nat.lt_floor_add_one _
  have hρN : ρ' / (2 * (1 + q * R)) * N ≤ ρ' * ⌊N / (1 + q * R)⌋₊ := by
    have e : ρ' / (2 * (1 + q * R)) * N = ρ' * (N / (1 + q * R)) / 2 := by
      field_simp
    rw [e]
    have h2 : (2 : ℝ) ≤ N / (1 + q * R) := by
      have : (0 : ℝ) ≤ N₀' := Nat.cast_nonneg _
      linarith
    nlinarith
  -- Step 2: `Δ_{d+q}^r ṽ = 0` in `Q_{3N'}^{d+q}`
  have harm := extra_step_2_harmonic S a hq hR hN0 r v hv
  obtain ⟨P, hdeg, happrox⟩ := hN₀' ⌊N / (1 + q * R)⌋₊ (by omega) m r hm (hmρ.trans hρN) hr hrm
    (extQ q (extraM S a q) v) harm
  -- restrict to `z = 0`
  refine ⟨restrictZ P, (totalDegree_restrictZ P).trans hdeg, fun x hx => ?_⟩
  have hy : appendPt x (0 : Pt q) ∈ cube (d + q) ⌊ρ' * ⌊N / (1 + q * R)⌋₊⌋₊ :=
    appendPt_zero_mem (Nat.floor_le_floor hρN) hx
  have h1 := happrox _ hy
  rw [extQ_zero, ← evalZ_restrictZ] at h1
  have h2 := hCb N hN0 v
  have hB0 : 0 ≤ linfNorm (cube d ⌊3 * N⌋₊) v := NNReal.coe_nonneg _
  have hC0 : (0 : ℝ) < C := by linarith
  calc |v x - evalZ (restrictZ P) x|
      ≤ (2 * C)⁻¹ ^ m * avgL2 (cube (d + q) (3 * ⌊N / (1 + q * R)⌋₊)) (extQ q (extraM S a q) v) :=
        h1
    _ ≤ (2 * C)⁻¹ ^ m * (C ^ m * linfNorm (cube d ⌊3 * N⌋₊) v) :=
        mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_right
          (le_self_pow₀ hC1 (by omega)) hB0)) (by positivity)
    _ = (1 / 2) ^ m * linfNorm (cube d ⌊3 * N⌋₊) v := by
        rw [← mul_assoc, ← mul_pow]
        congr 2
        field_simp

/-- **Lemma 4.2.** Lemma 2.2 holds with `S = det H` in place of `Δ`, with `ρ` and `N₀` depending on
`S`. -/
theorem lemma_4_2 (hd : 1 ≤ d) {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (G : Network d ι) (hG : G.Connected) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ N₀ : ℝ, PolyApprox G.D (1 / 2) ρ N₀ := by
  obtain ⟨hsa, θ, hθ, hcoer⟩ := lemma_4_1 G hG
  exact lemma_4_2_of_coercive hd G.D hsa hθ hcoer

end StationaryHarmonic.Lattice
