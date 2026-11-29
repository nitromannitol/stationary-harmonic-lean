import StationaryHarmonic.Lattice.PlanarPeriodic.OnCore

/-!
# Formalization, first extension: `h` is affine in `Φ` (Lemma 5.5 on `G`)

The conclusion of the adaptation of Section 5.1: for a jointly stationary
`(c, h)` on the periodic plane graph `G` with harmonic coordinates `Φ`, almost surely
`h = s · Φ + h(o)`. The proof reduces to the 3-connected core (`core_reduction`: finite
pieces attached at one or two vertices are discarded or replaced by their effective conductances),
applies Lemma 5.5 there (`reduced_affine`: Lemmas 5.1, 5.3, 5.4 adapted and the polygon
argument at faces and at vertices), and extends the identity from the core to `G`: the function
`h - s · Φ - const` is harmonic on `G` and vanishes on the core, so it vanishes.

| Lean | Paper |
| --- | --- |
| `graphHarmonic_sub_affine` | `h - s · Φ - K` is harmonic |
| `planar_affine` | Lemma 5.5 on `G` |
-/

noncomputable section

open Finset MeasureTheory

namespace StationaryHarmonic.Lattice.PlanarPeriodic

variable {V : Type}

/-- `f - (a g₁ + b g₂) - K` is harmonic when `f`, `g₁`, `g₂` are. -/
theorem graphHarmonic_sub_affine {W : Type} (H : SimpleGraph W) [H.LocallyFinite]
    (c : W → W → ℝ) {f g₁ g₂ : W → ℝ} (hf : GraphHarmonic H c f) (h₁ : GraphHarmonic H c g₁)
    (h₂ : GraphHarmonic H c g₂) (a b K : ℝ) :
    GraphHarmonic H c (fun v => f v - (a * g₁ v + b * g₂ v) - K) := by
  intro v
  have e : ∀ w, c v w * ((f w - (a * g₁ w + b * g₂ w) - K) - (f v - (a * g₁ v + b * g₂ v) - K)) =
      c v w * (f w - f v) - a * (c v w * (g₁ w - g₁ v)) - b * (c v w * (g₂ w - g₂ v)) :=
    fun w => by ring
  simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, hf v, h₁ v, h₂ v]
  ring

/-- **Lemma 5.5 on `G`.** Almost surely there is `s ∈ ℝ²` with `h(v) = s · Φ(v) + h(o)` for every
vertex `v`. -/
theorem planar_affine (G : PeriodicPlaneGraph V) (o : V) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (c : Ω → V → V → ℝ) (hcm : ∀ v w, Measurable fun ω => c ω v w)
    (h : Ω → V → ℝ) (hmeas : ∀ v, Measurable fun ω => h ω v)
    (hbd : ∀ᵐ ω ∂P, GraphCondBounds G.graph Λ (c ω))
    (hharm : ∀ᵐ ω ∂P, GraphHarmonic G.graph (c ω) (h ω))
    (Φ : Ω → V → Fin 2 → ℝ) (hΦm : ∀ v k, Measurable fun ω => Φ ω v k) (hΦ0 : ∀ ω, Φ ω o = 0)
    (hΦ : ∀ᵐ ω ∂P, ∀ k, GraphHarmonic G.graph (c ω) (fun v => Φ ω v k))
    (hjoint : ∀ z : Pt 2, P.map (fun ω => (shiftCond G z (c ω), shiftFun G z (h ω),
        shiftIncr G z (incr (Φ ω)))) = P.map (fun ω => (c ω, h ω, incr (Φ ω))))
    (hsub : ∀ᵐ ω ∂P, PSublinear G (Φ ω)) :
    ∀ᵐ ω ∂P, ∃ s : Fin 2 → ℝ, ∀ v, h ω v = s 0 * Φ ω v 0 + s 1 * Φ ω v 1 + h ω o := by
  classical
  obtain ⟨V', N, ι, red, -, -, hpos, hshift, hred_shift, hred_meas, hred_pos, hred_harm,
    hred_zero⟩ := core_reduction G
  haveI := N.infinite
  obtain ⟨o'⟩ : Nonempty V' := inferInstance
  have hcmeas : Measurable c := measurable_pi_iff.2 fun v => measurable_pi_iff.2 fun w => hcm v w
  have hhmeas : Measurable h := measurable_pi_iff.2 hmeas
  -- positivity of the conductances
  have hΛ0 : (0 : ℝ) < Λ⁻¹ := inv_pos.2 (by linarith)
  have hpc : ∀ᵐ ω ∂P, PosCond G.graph (c ω) := by
    filter_upwards [hbd] with ω hω v w hvw
    obtain ⟨hs, h1, -⟩ := hω v w hvw
    exact ⟨lt_of_lt_of_le hΛ0 h1, hs⟩
  -- the transport map to the core
  set T : (V → V → ℝ) × (V → ℝ) × (V → V → Fin 2 → ℝ) →
      (V' → V' → ℝ) × (V' → ℝ) × (V' → V' → Fin 2 → ℝ) :=
    fun q => (red q.1, q.2.1 ∘ ι, fun x y => q.2.2 (ι x) (ι y)) with hT
  have hTm : Measurable T := by
    refine (hred_meas.comp measurable_fst).prodMk (Measurable.prodMk ?_ ?_)
    · exact measurable_pi_iff.2 fun x => (measurable_pi_apply (ι x)).comp
        (measurable_fst.comp measurable_snd)
    · exact measurable_pi_iff.2 fun x => measurable_pi_iff.2 fun y =>
        (measurable_pi_apply (ι y)).comp ((measurable_pi_apply (ι x)).comp
          (measurable_snd.comp measurable_snd))
  have hX : ∀ z : Pt 2, Measurable fun ω => (shiftCond G z (c ω), shiftFun G z (h ω),
      shiftIncr G z (incr (Φ ω))) := by
    intro z
    refine Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_)
    · exact measurable_pi_iff.2 fun v => measurable_pi_iff.2 fun w => hcm _ _
    · exact measurable_pi_iff.2 fun v => hmeas _
    · exact measurable_pi_iff.2 fun v => measurable_pi_iff.2 fun w => measurable_pi_iff.2
        fun k => (hΦm _ k).sub (hΦm _ k)
  have hX0 : Measurable fun ω => (c ω, h ω, incr (Φ ω)) := by
    refine hcmeas.prodMk (hhmeas.prodMk ?_)
    exact measurable_pi_iff.2 fun v => measurable_pi_iff.2 fun w => measurable_pi_iff.2
      fun k => (hΦm _ k).sub (hΦm _ k)
  have hjoint' : ∀ z : Pt 2, P.map (fun ω => (N.shiftCond z (red (c ω)), N.shiftFun z (h ω ∘ ι),
      N.shiftIncr z (incr fun x => Φ ω (ι x)))) =
      P.map (fun ω => (red (c ω), h ω ∘ ι, incr fun x => Φ ω (ι x))) := by
    intro z
    have e1 : (fun ω => (N.shiftCond z (red (c ω)), N.shiftFun z (h ω ∘ ι),
        N.shiftIncr z (incr fun x => Φ ω (ι x)))) =
        T ∘ fun ω => (shiftCond G z (c ω), shiftFun G z (h ω), shiftIncr G z (incr (Φ ω))) := by
      funext ω
      simp only [Function.comp_apply, hT, hred_shift]
      refine Prod.ext rfl (Prod.ext ?_ ?_)
      · funext x
        simp [ReducedNet.shiftFun, shiftFun, hshift]
      · funext x y
        simp [ReducedNet.shiftIncr, shiftIncr, incr, hshift]
    have e2 : (fun ω => (red (c ω), h ω ∘ ι, incr fun x => Φ ω (ι x))) =
        T ∘ fun ω => (c ω, h ω, incr (Φ ω)) := by
      funext ω
      simp only [Function.comp_apply, hT]
      refine Prod.ext rfl (Prod.ext rfl ?_)
      funext x y
      simp [incr]
    rw [e1, e2, ← Measure.map_map hTm (hX z), ← Measure.map_map hTm hX0, hjoint z]
  have hred := reduced_affine N o' P (fun ω => red (c ω))
    (fun x y => (measurable_pi_apply y).comp ((measurable_pi_apply x).comp
      (hred_meas.comp hcmeas)))
    (fun ω => h ω ∘ ι) (fun x => hmeas (ι x)) (fun ω x => Φ ω (ι x)) (fun x k => hΦm (ι x) k)
    (hpc.mono fun ω hω => hred_pos _ hω)
    ((hpc.and hharm).mono fun ω hω => hred_harm _ _ hω.1 hω.2)
    ((hpc.and hΦ).mono fun ω hω k => hred_harm _ (fun v => Φ ω v k) hω.1 (hω.2 k))
    hjoint'
    (hsub.mono fun ω hω ε hε => by
      obtain ⟨C, hC⟩ := hω ε hε
      exact ⟨C, fun x => by rw [hpos x]; exact hC (ι x)⟩)
  filter_upwards [hred, hpc, hharm, hΦ] with ω ⟨s, hs⟩ hpcω hhω hΦω
  refine ⟨s, ?_⟩
  set K := h ω (ι o') - (s 0 * Φ ω (ι o') 0 + s 1 * Φ ω (ι o') 1) with hK
  have hg := graphHarmonic_sub_affine G.graph (c ω) hhω (hΦω 0) (hΦω 1) (s 0) (s 1) K
  have hz := hred_zero (c ω) _ hpcω hg (fun x => by
    have := hs x
    simp only [Function.comp_apply] at this
    simp only [hK]
    linarith)
  intro v
  have hv := hz v
  have ho := hz o
  simp only [hΦ0 ω, Pi.zero_apply, mul_zero, add_zero] at ho
  linarith

end StationaryHarmonic.Lattice.PlanarPeriodic
