import StationaryHarmonic.Lattice.Periodic
import StationaryHarmonic.Lemma41OfAction

/-!
# Stationary harmonic functions on periodic multigraphs

Corollary 1.4 for a connected locally finite multigraph with a free lattice action
and finitely many vertex orbits.
-/

noncomputable section

open MeasureTheory

namespace StationaryHarmonic

open Lattice Lattice.PlanarMultigraphAux

/-- A stationary random harmonic function on a periodic multigraph is almost surely constant. -/
theorem corollary_1_4_of_multigraph_action {d : ℕ} (hd : 1 ≤ d)
    {V E : Type} [AddAction (Pt d) V] [Fintype (OrbitIndex d V)]
    (M : Multigraph V E) (hlf : M.LocallyFinite) (hM : M.graph.Connected)
    (c : E → ℝ) (hc : ∀ e, 0 < c e)
    (htranslate : ∀ (a : Pt d) (v w : V),
      M.totalCond c (a +ᵥ v) (a +ᵥ w) = M.totalCond c v w)
    (hfree : ∀ v : V, Function.Injective (fun a : Pt d => a +ᵥ v))
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → V → ℝ) (hmeas : ∀ v, Measurable fun ω => h ω v)
    (hstat : ∀ a : Pt d, P.map (fun ω v => h ω (a +ᵥ v)) = P.map h)
    (hharm : ∀ᵐ ω ∂P, ∀ v, actionNormLap (M.totalCond c) (h ω) v = 0) :
    ∀ᵐ ω ∂P, ∀ v w, h ω v = h ω w := by
  classical
  letI : Nonempty V := hM.nonempty
  letI : Nonempty (OrbitIndex d V) := nonempty_orbitIndex
  let rep : OrbitIndex d V → V := fun i => i.out
  have hrep : ∀ i, orbitIndex (d := d) (rep i) = i := orbitIndex_out
  let φ := orbitCoordinates rep hrep hfree
  let G := networkOfMultigraphAction M hlf c hc htranslate rep hrep hfree
  have hG : G.Connected :=
    networkOfMultigraphAction_connected M hlf c hc htranslate rep hrep hfree hM
  let T : (V → ℝ) → (Pt d × OrbitIndex d V → ℝ) := fun f p => f (φ p)
  have hT : Measurable T := measurable_pi_lambda _ fun p => measurable_pi_apply (φ p)
  have hcoordstat : ∀ a : Pt d,
      P.map (fun ω (p : Pt d × OrbitIndex d V) => h ω (φ (p.1 + a, p.2))) =
        P.map (fun ω p => h ω (φ p)) := by
    intro a
    have hshift : Measurable (fun ω v => h ω (a +ᵥ v)) :=
      measurable_pi_lambda _ fun v => hmeas _
    have heq : (fun ω (p : Pt d × OrbitIndex d V) => h ω (φ (p.1 + a, p.2))) =
        T ∘ (fun ω v => h ω (a +ᵥ v)) := by
      funext ω p
      change h ω (φ (p.1 + a, p.2)) = h ω (a +ᵥ φ p)
      rcases p with ⟨x, i⟩
      rw [add_comm, orbitCoordinates_add]
    rw [heq, ← Measure.map_map hT hshift, hstat a,
      Measure.map_map hT (measurable_pi_lambda _ hmeas)]
    rfl
  have hcoordharm : ∀ᵐ ω ∂P, ∀ p, G.normLap (fun p => h ω (φ p)) p = 0 := by
    filter_upwards [hharm] with ω hω
    rintro ⟨x, i⟩
    change (networkOfAction rep hrep hfree (M.totalCond c)
      (M.totalCond_nonneg hlf fun e => (hc e).le) (totalCond_symm c)
      htranslate (M.finite_totalCond_support hlf c)).normLap
        (fun p => h ω (orbitCoordinates rep hrep hfree p)) (x, i) = 0
    rw [← actionNormLap_eq_networkOfAction_normLap rep hrep hfree (M.totalCond c)
      (M.totalCond_nonneg hlf fun e => (hc e).le) (totalCond_symm c)
      htranslate (M.finite_totalCond_support hlf c)]
    exact hω _
  have hconst := Lattice.corollary_1_4 hd G hG P (fun ω p => h ω (φ p))
    (fun p => hmeas (φ p)) hcoordstat hcoordharm
  filter_upwards [hconst] with ω hω
  intro v w
  obtain ⟨p, rfl⟩ := φ.surjective v
  obtain ⟨q, rfl⟩ := φ.surjective w
  exact hω p q

end StationaryHarmonic
