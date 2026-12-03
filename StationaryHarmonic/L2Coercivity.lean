import StationaryHarmonic.L2Operator
import StationaryHarmonic.Lattice.Coercive

/-!
# Finite-support coercivity on lattice ℓ²

The finite-support pairing and difference energy agree with the real Hilbert-space inner
product and norm, so the coercivity witness for the determinant stencil also works on ℓ².
-/

noncomputable section

open scoped InnerProductSpace

namespace StationaryHarmonic.Lattice

variable {d : ℕ}

/-- The finite-support lattice pairing is the real ℓ² inner product. -/
theorem ip_eq_inner (f g : LatticeL2 d) (hg : FinSupp (g : Pt d → ℝ)) :
    ip (f : Pt d → ℝ) (g : Pt d → ℝ) = ⟪f, g⟫_ℝ := by
  have hfg : Function.HasFiniteSupport (fun x => f x * g x) :=
    Function.HasFiniteSupport.mul_right (fun x => f x) hg
  calc
    ip (f : Pt d → ℝ) (g : Pt d → ℝ) = ∑ᶠ x, f x * g x := rfl
    _ = ∑' x, f x * g x := (tsum_eq_finsum hfg).symm
    _ = ⟪f, g⟫_ℝ := by
      simpa only [Real.inner_apply] using (lp.inner_eq_tsum (𝕜 := ℝ) f g).symm

/-- The finite sum of squared differences is the squared ℓ² norm of the difference. -/
theorem finsum_sq_translate_sub_eq_norm_sq (g : LatticeL2 d)
    (hg : FinSupp (g : Pt d → ℝ)) (b : Pt d) :
    (∑ᶠ x, (g (x + b) - g x) ^ 2) = ‖translateL2 b g - g‖ ^ 2 := by
  have hdiff : FinSupp ((translateL2 b g - g : LatticeL2 d) : Pt d → ℝ) := by
    rw [FinSupp, lp.coeFn_sub]
    exact (LSA.EnergyAux.shift_hasFiniteSupport hg b).sub hg
  calc
    (∑ᶠ x, (g (x + b) - g x) ^ 2) =
        ip ((translateL2 b g - g : LatticeL2 d) : Pt d → ℝ)
          ((translateL2 b g - g : LatticeL2 d) : Pt d → ℝ) := by
      unfold ip
      apply finsum_congr
      intro x
      simp only [lp.coeFn_sub, Pi.sub_apply, translateL2_apply, pow_two]
    _ = ⟪translateL2 b g - g, translateL2 b g - g⟫_ℝ := ip_eq_inner _ _ hdiff
    _ = ‖translateL2 b g - g‖ ^ 2 := real_inner_self_eq_norm_sq _

/-- The witness of Lemma 4.1 also gives coercivity in the real ℓ² Hilbert space. -/
theorem lemma_4_1_l2_coercivity {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (G : Network d ι) (hG : G.Connected) :
    ∃ θ : ℝ, 0 < θ ∧ IsCoercive G.D θ ∧
      ∀ g : LatticeL2 d, FinSupp (g : Pt d → ℝ) →
        θ * ∑ j : Fin d, ‖translateL2 (unitVec j) g - g‖ ^ 2 ≤
          ⟪G.D.toL2 g, g⟫_ℝ := by
  obtain ⟨_, θ, hθ, hcoer⟩ := lemma_4_1 G hG
  refine ⟨θ, hθ, hcoer, fun g hg => ?_⟩
  have h := hcoer (g : Pt d → ℝ) hg
  have hpair : ip (G.D.apply (g : Pt d → ℝ)) (g : Pt d → ℝ) =
      ⟪G.D.toL2 g, g⟫_ℝ := by
    have heval : (G.D.toL2 g : Pt d → ℝ) = G.D.apply (g : Pt d → ℝ) := by
      funext x
      exact G.D.toL2_apply g x
    rw [← heval]
    exact ip_eq_inner _ _ hg
  rw [hpair] at h
  simpa only [finsum_sq_translate_sub_eq_norm_sq g hg] using h

end StationaryHarmonic.Lattice
