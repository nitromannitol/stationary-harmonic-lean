import StationaryHarmonic.Lattice.MultigraphConductance
import StationaryHarmonic.HarmonicityTransport
import StationaryHarmonic.L2Coercivity

/-!
Lemma 4.1 for a locally finite periodic multigraph with a free lattice action.
-/

noncomputable section

open scoped InnerProductSpace

namespace StationaryHarmonic

open Lattice Lattice.PlanarMultigraphAux

/-- Regard a finitely supported real lattice function as a square-summable function. -/
def latticeL2OfFinSupp {d : ℕ} (g : Pt d → ℝ) (hg : FinSupp g) : LatticeL2 d :=
  ⟨g, (memℓp_zero hg).of_exponent_ge zero_le⟩

section MultigraphAction

variable {d : ℕ} {V E : Type} [AddAction (Pt d) V] [Fintype (OrbitIndex d V)]
variable (M : Multigraph V E) (hlf : M.LocallyFinite)
variable (c : E → ℝ) (hc : ∀ e, 0 < c e)
variable (htranslate : ∀ (a : Pt d) (v w : V),
  M.totalCond c (a +ᵥ v) (a +ᵥ w) = M.totalCond c v w)
variable (rep : OrbitIndex d V → V) (hrep : ∀ i, orbitIndex (d := d) (rep i) = i)
variable (hfree : ∀ v : V, Function.Injective (fun a : Pt d => a +ᵥ v))

/-- The lattice-coordinate network of a multigraph, using its total endpoint conductances. -/
def networkOfMultigraphAction : Network d (OrbitIndex d V) :=
  networkOfAction rep hrep hfree (M.totalCond c)
    (M.totalCond_nonneg hlf fun e => (hc e).le) (totalCond_symm c)
    htranslate (M.finite_totalCond_support hlf c)

theorem networkOfMultigraphAction_connected (hM : M.graph.Connected) :
    (networkOfMultigraphAction M hlf c hc htranslate rep hrep hfree).Connected := by
  unfold networkOfMultigraphAction
  apply (networkOfAction_connected_iff rep hrep hfree (M.totalCond c)
    (M.totalCond_nonneg hlf fun e => (hc e).le) (totalCond_symm c)
    htranslate (M.finite_totalCond_support hlf c)).2
  intro v w
  have hpath := (SimpleGraph.reachable_iff_reflTransGen v w).1 (hM v w)
  exact Relation.ReflTransGen.mono
    (fun a b hab => ⟨hab.ne, (M.totalCond_pos_iff_adj hlf hc hab.ne).2 hab⟩) v w hpath

/-- Lemma 4.1 for a free lattice action with finitely many vertex orbits. The determinant acts
self-adjointly on real lattice ℓ² and is coercive on every finitely supported lattice function. -/
theorem lemma_4_1_of_multigraph_action [DecidableEq (OrbitIndex d V)] (_hd : 1 ≤ d)
    (hM : M.graph.Connected) :
    let S := (networkOfMultigraphAction M hlf c hc htranslate rep hrep hfree).D
    IsSelfAdjoint S.toL2 ∧
      ∃ θ : ℝ, 0 < θ ∧ ∀ (g : Pt d → ℝ) (hg : FinSupp g),
        let g₂ := latticeL2OfFinSupp g hg
        θ * ∑ j : Fin d, ‖translateL2 (unitVec j) g₂ - g₂‖ ^ 2 ≤ ⟪S.toL2 g₂, g₂⟫_ℝ := by
  letI : Nonempty V := hM.nonempty
  letI : Nonempty (OrbitIndex d V) := nonempty_orbitIndex
  let G := networkOfMultigraphAction M hlf c hc htranslate rep hrep hfree
  have hG : G.Connected :=
    networkOfMultigraphAction_connected M hlf c hc htranslate rep hrep hfree hM
  refine ⟨G.isSelfAdjoint_D_toL2, ?_⟩
  obtain ⟨θ, hθ, _, hcoercive⟩ := lemma_4_1_l2_coercivity G hG
  exact ⟨θ, hθ, fun g hg => hcoercive (latticeL2OfFinSupp g hg) hg⟩

end MultigraphAction

end StationaryHarmonic
