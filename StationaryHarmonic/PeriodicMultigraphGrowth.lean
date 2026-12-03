import StationaryHarmonic.Lattice.Periodic
import StationaryHarmonic.Lemma41OfAction

/-!
# Growth on periodic multigraphs

Theorem 1.3 for a locally finite connected multigraph with a free lattice action and
finitely many vertex orbits.
-/

noncomputable section

namespace StationaryHarmonic

open Lattice Lattice.PlanarMultigraphAux
open Homogenization (allEdgesIn)

/-- Theorem 1.3 for the lattice field obtained from any vertex of a periodic multigraph. -/
theorem theorem_1_3_of_multigraph_action {d : ℕ} (hd : 1 ≤ d)
    {V E : Type} [AddAction (Pt d) V] [Fintype (OrbitIndex d V)]
    (M : Multigraph V E) (hlf : M.LocallyFinite) (hM : M.graph.Connected)
    (c : E → ℝ) (hc : ∀ e, 0 < c e)
    (htranslate : ∀ (a : Pt d) (v w : V),
      M.totalCond c (a +ᵥ v) (a +ᵥ w) = M.totalCond c v w)
    (hfree : ∀ v : V, Function.Injective (fun a : Pt d => a +ᵥ v)) (o : V) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ b : ℝ, 0 < b ∧ ∀ p : ℝ, 0 < p → p ≤ 1 →
      ∃ κ : ℝ, 0 < κ ∧ ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
        ∀ u : V → ℝ, (∀ v, actionNormLap (M.totalCond c) u v = 0) →
          AtLeastFraction (allEdgesIn (cube d ⌊ρ * N⌋₊))
            (fun e => SignPair (fun x => u (x +ᵥ o)) e.2 e.1) p →
          AtLeastFraction (cube d ⌊3 * N⌋₊)
            (fun x => Real.exp (b * p * N) < |u (x +ᵥ o)|) κ := by
  classical
  let rep : OrbitIndex d V → V := fun i => i.out
  have hrep : ∀ i, orbitIndex (d := d) (rep i) = i := orbitIndex_out
  let φ := orbitCoordinates rep hrep hfree
  let q := φ.symm o
  let G := networkOfMultigraphAction M hlf c hc htranslate rep hrep hfree
  have hG : G.Connected :=
    networkOfMultigraphAction_connected M hlf c hc htranslate rep hrep hfree hM
  obtain ⟨ρ, hρ, b, hb, hT⟩ := Lattice.theorem_1_3 hd G hG q
  refine ⟨ρ, hρ, b, hb, fun p hp hp1 => ?_⟩
  obtain ⟨κ, hκ, N₀, hN₀⟩ := hT p hp hp1
  refine ⟨κ, hκ, N₀, fun N hN u hu hfrac => ?_⟩
  have hu' : ∀ v, G.normLap (fun z => u (φ z)) v = 0 := by
    rintro ⟨x, i⟩
    change (networkOfAction rep hrep hfree (M.totalCond c)
      (M.totalCond_nonneg hlf fun e => (hc e).le) (totalCond_symm c)
      htranslate (M.finite_totalCond_support hlf c)).normLap
        (fun z => u (orbitCoordinates rep hrep hfree z)) (x, i) = 0
    rw [← actionNormLap_eq_networkOfAction_normLap rep hrep hfree (M.totalCond c)
      (M.totalCond_nonneg hlf fun e => (hc e).le) (totalCond_symm c)
      htranslate (M.finite_totalCond_support hlf c)]
    exact hu _
  have hfield (x : Pt d) : u (φ (q.1 + x, q.2)) = u (x +ᵥ o) := by
    rw [add_comm, orbitCoordinates_add]
    change u (x +ᵥ φ q) = u (x +ᵥ o)
    rw [Equiv.apply_symm_apply]
  have hresult := hN₀ N hN (fun z => u (φ z)) hu' (by simpa only [hfield] using hfrac)
  simpa only [hfield] using hresult

end StationaryHarmonic
