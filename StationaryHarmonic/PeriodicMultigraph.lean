import StationaryHarmonic.Lattice.Periodic
import StationaryHarmonic.Lemma41OfAction

/-!
# Growth and rigidity on periodic multigraphs

Theorem 1.3 and Corollary 1.4 for locally finite connected multigraphs with a free
lattice action and finitely many vertex orbits.
-/

noncomputable section

open MeasureTheory

namespace StationaryHarmonic

open Lattice Lattice.PlanarMultigraphAux
open Homogenization (allEdgesIn)

private theorem normLap_networkOfMultigraphAction {d : ℕ} {V E : Type}
    [AddAction (Pt d) V] [Fintype (OrbitIndex d V)]
    (M : Multigraph V E) (hlf : M.LocallyFinite) (c : E → ℝ) (hc : ∀ e, 0 < c e)
    (htranslate : ∀ (a : Pt d) (v w : V),
      M.totalCond c (a +ᵥ v) (a +ᵥ w) = M.totalCond c v w)
    (rep : OrbitIndex d V → V) (hrep : ∀ i, orbitIndex (d := d) (rep i) = i)
    (hfree : ∀ v : V, Function.Injective (fun a : Pt d => a +ᵥ v))
    (u : V → ℝ) (x : Pt d) (i : OrbitIndex d V) :
    (networkOfMultigraphAction M hlf c hc htranslate rep hrep hfree).normLap
        (fun q => u (orbitCoordinates rep hrep hfree q)) (x, i) =
      actionNormLap (M.totalCond c) u (orbitCoordinates rep hrep hfree (x, i)) :=
  (actionNormLap_eq_networkOfAction_normLap rep hrep hfree (M.totalCond c)
    (M.totalCond_nonneg hlf fun e => (hc e).le) (totalCond_symm c)
    htranslate (M.finite_totalCond_support hlf c) u x i).symm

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
    exact (normLap_networkOfMultigraphAction M hlf c hc htranslate rep hrep hfree
      u x i).trans (hu (φ (x, i)))
  have hfield (x : Pt d) : u (φ (q.1 + x, q.2)) = u (x +ᵥ o) := by
    rw [add_comm, orbitCoordinates_add]
    change u (x +ᵥ φ q) = u (x +ᵥ o)
    rw [Equiv.apply_symm_apply]
  have hresult := hN₀ N hN (fun z => u (φ z)) hu' (by simpa only [hfield] using hfrac)
  simpa only [hfield] using hresult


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
    exact (normLap_networkOfMultigraphAction M hlf c hc htranslate rep hrep hfree
      (h ω) x i).trans (hω (φ (x, i)))
  have hconst := Lattice.corollary_1_4 hd G hG P (fun ω p => h ω (φ p))
    (fun p => hmeas (φ p)) hcoordstat hcoordharm
  filter_upwards [hconst] with ω hω
  intro v w
  obtain ⟨p, rfl⟩ := φ.surjective v
  obtain ⟨q, rfl⟩ := φ.surjective w
  exact hω p q


end StationaryHarmonic
