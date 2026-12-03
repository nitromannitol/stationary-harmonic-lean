import StationaryHarmonic.L2Translation
import StationaryHarmonic.Determinant

/-!
The continuous realization of a finite translation stencil on real lattice ℓ².
-/

noncomputable section

open scoped InnerProduct InnerProductSpace

namespace StationaryHarmonic

variable {d : ℕ}

theorem norm_translateL2CLM_le_one (b : Pt d) : ‖translateL2CLM b‖ ≤ 1 :=
  (translateL2CLM b).opNorm_le_bound zero_le_one fun g => by
    change ‖translateL2 b g‖ ≤ 1 * ‖g‖
    rw [(translateL2 b).norm_map, one_mul]

theorem translateL2CLM_adjoint (b : Pt d) :
    (translateL2CLM b)† = translateL2CLM (-b) := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).2
  intro f g
  change ⟪translateL2 (-b) f, g⟫_ℝ = ⟪f, translateL2 b g⟫_ℝ
  calc
    _ = ⟪translateL2 b (translateL2 (-b) f), translateL2 b g⟫_ℝ :=
      ((translateL2 b).inner_map_map _ _).symm
    _ = _ := by rw [translateL2_translateL2_neg]

namespace Op

/-- A finite stencil acts by a bounded real linear map on square-summable functions. -/
def toL2 (S : Op d) : LatticeL2 d →L[ℝ] LatticeL2 d :=
  ∑ b ∈ S.coeff.support, S.coeff b • translateL2CLM b

/-- The Hilbert-space realization evaluates to the same finite stencil. -/
theorem toL2_apply (S : Op d) (g : LatticeL2 d) (x : Pt d) :
    S.toL2 g x = S.apply g x := by
  rw [toL2, sum_apply, lp.coeFn_sum, Finset.sum_apply, Op.apply]
  apply Finset.sum_congr rfl
  intro b _
  change S.coeff b * translateL2CLM b g x = _
  rw [translateL2CLM_apply]

theorem norm_toL2_le (S : Op d) : ‖S.toL2‖ ≤ ∑ b ∈ S.coeff.support, |S.coeff b| := by
  calc
    ‖S.toL2‖ ≤ ∑ b ∈ S.coeff.support, ‖S.coeff b • translateL2CLM b‖ := norm_sum_le _ _
    _ ≤ _ := Finset.sum_le_sum fun b _ => by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (norm_translateL2CLM_le_one b)

/-- A stencil with equal opposite-shift coefficients is self-adjoint on all of real ℓ². -/
theorem isSelfAdjoint_toL2 {S : Op d} (hS : S.IsSymm) : IsSelfAdjoint S.toL2 := by
  change star S.toL2 = S.toL2
  simp only [toL2, star_sum, star_smul, star_trivial, ContinuousLinearMap.star_eq_adjoint,
    translateL2CLM_adjoint]
  have hmem (b : Pt d) (hb : b ∈ S.coeff.support) : -b ∈ S.coeff.support := by
    rw [Finsupp.mem_support_iff, ← hS b]
    exact Finsupp.mem_support_iff.mp hb
  refine Finset.sum_nbij' Neg.neg Neg.neg hmem hmem (fun b _ => neg_neg b)
    (fun b _ => neg_neg b) ?_
  intro b _
  rw [hS b]

end Op

/-- The network determinant is self-adjoint on all real square-summable lattice functions. -/
theorem Network.isSelfAdjoint_D_toL2 {ι : Type} [Fintype ι] [DecidableEq ι] (G : Network d ι) :
    IsSelfAdjoint G.D.toL2 :=
  Op.isSelfAdjoint_toL2 G.D_isSymm

end StationaryHarmonic
