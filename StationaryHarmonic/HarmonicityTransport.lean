import StationaryHarmonic.LaplacianTransport
import StationaryHarmonic.LSA.Defs
import StationaryHarmonic.Determinant

/-!
The normalized vertex Laplacian and the matrix equation in orbit coordinates.
-/

noncomputable section

open Finset

namespace StationaryHarmonic

namespace Network

variable {d : ℕ} {ι : Type} [Fintype ι]

/-- The normalized and unnormalized equations define the same harmonic functions. -/
theorem normLap_eq_zero_iff_lap_eq_zero (G : Network d ι) (u : Pt d × ι → ℝ)
    (v : Pt d × ι) : G.normLap u v = 0 ↔ G.lap u v = 0 := by
  rw [normLap, mul_eq_zero, inv_eq_zero]
  constructor
  · rintro (hweight | hlap)
    · unfold Network.lap
      refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun b hb => ?_
      have hinner : G.c v.2 j b ≤ ∑ a ∈ cube d G.R, G.c v.2 j a :=
        Finset.single_le_sum (fun a _ => G.nonneg v.2 j a) hb
      have houter : (∑ a ∈ cube d G.R, G.c v.2 j a) ≤ G.weight v.2 := by
        unfold weight
        exact Finset.single_le_sum
          (fun k _ => Finset.sum_nonneg fun a _ => G.nonneg v.2 k a) (Finset.mem_univ j)
      have hzero : G.c v.2 j b = 0 :=
        le_antisymm ((hinner.trans houter).trans hweight.le) (G.nonneg _ _ _)
      rw [hzero, zero_mul]
    · exact hlap
  · exact Or.inr

end Network

section Action

variable {d : ℕ} {V : Type} [AddAction (Pt d) V] [Fintype (OrbitIndex d V)]
variable (rep : OrbitIndex d V → V)
variable (hrep : ∀ i, orbitIndex (d := d) (rep i) = i)
variable (hfree : ∀ v : V, Function.Injective (fun a : Pt d => a +ᵥ v))
variable (A : V → V → ℝ) (hnonneg : ∀ v w, 0 ≤ A v w) (hsymm : ∀ v w, A v w = A w v)
variable (htranslate : ∀ (a : Pt d) (v w : V), A (a +ᵥ v) (a +ᵥ w) = A v w)
variable (hfinite : ∀ v, {w | A v w ≠ 0}.Finite)

local notation "G" => networkOfAction rep hrep hfree A hnonneg hsymm htranslate hfinite
local notation "φ" => orbitCoordinates rep hrep hfree

/-- The normalized Laplacian on an endpoint-conductance function. -/
def actionNormLap (A : V → V → ℝ) (u : V → ℝ) (v : V) : ℝ :=
  (∑ᶠ w, A v w)⁻¹ * ∑ᶠ w, A v w * (u w - u v)

/-- Passing to orbit coordinates commutes with the normalized vertex Laplacian. -/
theorem actionNormLap_eq_networkOfAction_normLap (u : V → ℝ) (x : Pt d)
    (i : OrbitIndex d V) :
    actionNormLap A u (φ (x, i)) = (G).normLap (fun p => u (φ p)) (x, i) := by
  rw [actionNormLap, Network.normLap, Network.weight,
    finsum_conductance_eq_sum rep hrep hfree A hnonneg hsymm htranslate hfinite,
    finsum_laplacian_eq_networkOfAction_lap rep hrep hfree A hnonneg hsymm htranslate hfinite]

/-- Each entry of the coordinate operator has the source degree and translation terms. -/
theorem networkOfAction_L_apply [DecidableEq (OrbitIndex d V)]
    (i j : OrbitIndex d V) (f : Pt d → ℝ) (x : Pt d) :
    ((G).L i j).apply f x =
      (if i = j then (∑ᶠ w, A (rep i) w) * f x else 0) -
        ∑ b ∈ cube d (G).R, A (rep i) (φ (b, j)) * f (x + b) := by
  have hdeg := finsum_conductance_eq_sum
    rep hrep hfree A hnonneg hsymm htranslate hfinite 0 i
  rw [orbitCoordinates_apply, zero_vadd] at hdeg
  simp only [Network.L, Op.apply_sub, Pi.sub_apply, Network.DetAux.apply_ite_zero,
    Op.apply_sum, Finset.sum_apply, Op.apply_single, ite_apply, Pi.zero_apply, add_zero, hdeg]
  rfl

/-- Harmonicity is equivalent to the matrix equation of the orbit fields. -/
theorem actionHarmonic_iff_sum_L_apply [DecidableEq (OrbitIndex d V)] (u : V → ℝ) :
    (∀ v, actionNormLap A u v = 0) ↔
      ∀ (i : OrbitIndex d V) (x : Pt d),
        ∑ j, ((G).L i j).apply (fun y => u (φ (y, j))) x = 0 := by
  have hzero (i : OrbitIndex d V) (x : Pt d) :
      actionNormLap A u (φ (x, i)) = 0 ↔
        ∑ j, ((G).L i j).apply (fun y => u (φ (y, j))) x = 0 := by
    have hsum := Network.DetAux.sum_L_apply G (fun p => u (φ p)) i x
    rw [hsum, neg_eq_zero,
      actionNormLap_eq_networkOfAction_normLap rep hrep hfree A hnonneg hsymm htranslate hfinite]
    exact Network.normLap_eq_zero_iff_lap_eq_zero G _ _
  constructor
  · intro h i x
    exact (hzero i x).mp (h _)
  · intro h v
    obtain ⟨⟨x, i⟩, rfl⟩ := (φ).surjective v
    exact (hzero i x).mpr (h i x)

/-- Every orbit field of a harmonic function is annihilated by the determinant. -/
theorem actionHarmonic_D_apply_eq_zero [DecidableEq (OrbitIndex d V)] (u : V → ℝ)
    (hu : ∀ v, actionNormLap A u v = 0) (i : OrbitIndex d V) :
    (G).D.apply (fun x => u (φ (x, i))) = 0 := by
  refine (G).D_apply_eq_zero (h := fun p => u (φ p)) ?_ i
  rintro ⟨x, j⟩
  apply (Network.normLap_eq_zero_iff_lap_eq_zero G _ _).mp
  rw [← actionNormLap_eq_networkOfAction_normLap
    rep hrep hfree A hnonneg hsymm htranslate hfinite]
  exact hu _

end Action

end StationaryHarmonic
