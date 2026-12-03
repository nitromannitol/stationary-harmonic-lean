import StationaryHarmonic.NetworkOfAction

/-!
# Transport of finite conductance sums

Reindex the conductance sums of a periodic action by orbit and displacement, and identify the
unnormalized Laplacian in these coordinates.
-/

noncomputable section

open Finset

namespace StationaryHarmonic

variable {d : ℕ} {V : Type} [AddAction (Pt d) V] [Fintype (OrbitIndex d V)]

/-- A conductance-weighted summand has finite support when its conductance row does. -/
theorem finite_support_conductance_mul (A : V → V → ℝ) (v : V)
    (hfinite : {w | A v w ≠ 0}.Finite) (F : V → ℝ) :
    (Function.support fun w => A v w * F w).Finite := by
  exact hfinite.subset fun w hw => left_ne_zero_of_mul hw

/-- Conductance sums are indexed by an orbit and a displacement in the network range. -/
theorem finsum_conductance_mul_eq_sum
    (rep : OrbitIndex d V → V)
    (hrep : ∀ i, orbitIndex (d := d) (rep i) = i)
    (hfree : ∀ v : V, Function.Injective (fun a : Pt d => a +ᵥ v))
    (A : V → V → ℝ) (hnonneg : ∀ v w, 0 ≤ A v w) (hsymm : ∀ v w, A v w = A w v)
    (htranslate : ∀ (a : Pt d) (v w : V), A (a +ᵥ v) (a +ᵥ w) = A v w)
    (hfinite : ∀ v, {w | A v w ≠ 0}.Finite)
    (x : Pt d) (i : OrbitIndex d V) (F : V → ℝ) :
    (∑ᶠ w, A (orbitCoordinates rep hrep hfree (x, i)) w * F w) =
      ∑ j, ∑ b ∈ cube d (networkOfAction rep hrep hfree A hnonneg hsymm htranslate hfinite).R,
        (networkOfAction rep hrep hfree A hnonneg hsymm htranslate hfinite).c i j b *
          F (orbitCoordinates rep hrep hfree (x + b, j)) := by
  classical
  let G := networkOfAction rep hrep hfree A hnonneg hsymm htranslate hfinite
  let e : OrbitIndex d V × Pt d ≃ V :=
    (Equiv.prodComm (OrbitIndex d V) (Pt d)).trans
      ((Equiv.prodCongr (Equiv.addRight x) (Equiv.refl (OrbitIndex d V))).trans
        (orbitCoordinates rep hrep hfree))
  let Φ : OrbitIndex d V × Pt d → ℝ := fun p =>
    A (orbitCoordinates rep hrep hfree (x, i))
      (orbitCoordinates rep hrep hfree (x + p.2, p.1)) *
        F (orbitCoordinates rep hrep hfree (x + p.2, p.1))
  have hΦ : ∀ j b, Φ (j, b) ≠ 0 → b ∈ cube d G.R := by
    intro j b hb
    have hA : A (orbitCoordinates rep hrep hfree (x, i))
        (orbitCoordinates rep hrep hfree (x + b, j)) ≠ 0 :=
      left_ne_zero_of_mul hb
    have hc : G.c i j ((x + b) - x) ≠ 0 := by
      change (networkOfAction rep hrep hfree A hnonneg hsymm htranslate hfinite).c
        i j ((x + b) - x) ≠ 0
      rw [networkOfAction_c_sub]
      exact hA
    apply G.finiteRange i j b
    simpa only [add_sub_cancel_left] using hc
  calc
    (∑ᶠ w, A (orbitCoordinates rep hrep hfree (x, i)) w * F w) =
        ∑ᶠ p, Φ p := by
      have he : (fun p => A (orbitCoordinates rep hrep hfree (x, i)) (e p) * F (e p)) = Φ := by
        funext p
        rcases p with ⟨j, b⟩
        simp [e, Φ, add_comm]
      rw [← he]
      exact (finsum_comp_equiv e).symm
    _ = ∑ j, ∑ b ∈ cube d G.R, Φ (j, b) := by
      rw [finsum_eq_sum_of_support_subset Φ
        (s := Finset.univ ×ˢ cube d G.R), Finset.sum_product]
      intro p hp
      change p ∈ Finset.univ ×ˢ cube d G.R
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _, hΦ p.1 p.2 hp⟩
    _ = ∑ j, ∑ b ∈ cube d G.R,
        G.c i j b * F (orbitCoordinates rep hrep hfree (x + b, j)) := by
      apply Finset.sum_congr rfl
      intro j hj
      apply Finset.sum_congr rfl
      intro b hb
      have hc := networkOfAction_c_sub rep hrep hfree A hnonneg hsymm htranslate hfinite
        i j x (x + b)
      simp only [add_sub_cancel_left] at hc
      change A (orbitCoordinates rep hrep hfree (x, i))
        (orbitCoordinates rep hrep hfree (x + b, j)) *
          F (orbitCoordinates rep hrep hfree (x + b, j)) = _
      rw [← hc]

/-- Weighted degree is the sum of all orbit-displacement conductances, including loops. -/
theorem finsum_conductance_eq_sum
    (rep : OrbitIndex d V → V)
    (hrep : ∀ i, orbitIndex (d := d) (rep i) = i)
    (hfree : ∀ v : V, Function.Injective (fun a : Pt d => a +ᵥ v))
    (A : V → V → ℝ) (hnonneg : ∀ v w, 0 ≤ A v w) (hsymm : ∀ v w, A v w = A w v)
    (htranslate : ∀ (a : Pt d) (v w : V), A (a +ᵥ v) (a +ᵥ w) = A v w)
    (hfinite : ∀ v, {w | A v w ≠ 0}.Finite)
    (x : Pt d) (i : OrbitIndex d V) :
    (∑ᶠ w, A (orbitCoordinates rep hrep hfree (x, i)) w) =
      ∑ j, ∑ b ∈ cube d (networkOfAction rep hrep hfree A hnonneg hsymm htranslate hfinite).R,
        (networkOfAction rep hrep hfree A hnonneg hsymm htranslate hfinite).c i j b := by
  simpa only [mul_one] using
    finsum_conductance_mul_eq_sum rep hrep hfree A hnonneg hsymm htranslate hfinite x i
      (fun _ => 1)

/-- The unnormalized vertex Laplacian agrees with `Network.lap` in orbit coordinates. -/
theorem finsum_laplacian_eq_networkOfAction_lap
    (rep : OrbitIndex d V → V)
    (hrep : ∀ i, orbitIndex (d := d) (rep i) = i)
    (hfree : ∀ v : V, Function.Injective (fun a : Pt d => a +ᵥ v))
    (A : V → V → ℝ) (hnonneg : ∀ v w, 0 ≤ A v w) (hsymm : ∀ v w, A v w = A w v)
    (htranslate : ∀ (a : Pt d) (v w : V), A (a +ᵥ v) (a +ᵥ w) = A v w)
    (hfinite : ∀ v, {w | A v w ≠ 0}.Finite)
    (u : V → ℝ) (x : Pt d) (i : OrbitIndex d V) :
    (∑ᶠ w, A (orbitCoordinates rep hrep hfree (x, i)) w *
      (u w - u (orbitCoordinates rep hrep hfree (x, i)))) =
      (networkOfAction rep hrep hfree A hnonneg hsymm htranslate hfinite).lap
        (fun p => u (orbitCoordinates rep hrep hfree p)) (x, i) := by
  simpa only [Network.lap] using
    finsum_conductance_mul_eq_sum rep hrep hfree A hnonneg hsymm htranslate hfinite x i
      (fun w => u w - u (orbitCoordinates rep hrep hfree (x, i)))

end StationaryHarmonic
