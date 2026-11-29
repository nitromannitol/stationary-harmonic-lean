import StationaryHarmonic.Lattice.PlanarPeriodic.CorrSub

/-!
# Formalization, first extension: harmonic coordinates on a periodic plane graph

Lemma 5.2 (Armstrong–Kuusi, Proposition 1.14 and Exercise 1.19) on the periodic graph `G` instead
of `ℤ²` the stationary corrector of each coordinate of the positions, by the
projection onto the closure of the stationary gradients in the `L²` space of stationary edge fields
(over the finitely many edge orbits), and the sublinearity (5.3) in the form `PSublinear`.

| Lean | Paper |
| --- | --- |
| `planar_harmonic_coordinates` | Lemma 5.2 on `G` |
-/

noncomputable section

open Finset MeasureTheory

namespace StationaryHarmonic.Lattice.PlanarPeriodic

variable {V : Type}

/-- **Lemma 5.2 on `G`.** For conductances `c` in `[Λ⁻¹, Λ]` jointly stationary with `h`, there is a
random map `Φ : V → ℝ²` with `Φ(o) = 0`, whose coordinates are `c`-harmonic, whose increments are
stationary jointly with `(c, h)`, and which is almost surely sublinear: `Φ(v) - pos(v) = o(|pos(v)|)`. -/
theorem planar_harmonic_coordinates (G : PeriodicPlaneGraph V) (o : V) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (c : Ω → V → V → ℝ) (hcm : ∀ v w, Measurable fun ω => c ω v w)
    (h : Ω → V → ℝ) (hmeas : ∀ v, Measurable fun ω => h ω v)
    (hjoint : ∀ z : Pt 2, P.map (fun ω => (shiftCond G z (c ω), shiftFun G z (h ω))) =
      P.map (fun ω => (c ω, h ω)))
    (hbd : ∀ᵐ ω ∂P, GraphCondBounds G.graph Λ (c ω)) :
    ∃ Φ : Ω → V → Fin 2 → ℝ, (∀ v k, Measurable fun ω => Φ ω v k) ∧ (∀ ω, Φ ω o = 0) ∧
      (∀ᵐ ω ∂P, ∀ k, GraphHarmonic G.graph (c ω) (fun v => Φ ω v k)) ∧
      (∀ z : Pt 2, P.map (fun ω => (shiftCond G z (c ω), shiftFun G z (h ω),
          shiftIncr G z (incr (Φ ω)))) = P.map (fun ω => (c ω, h ω, incr (Φ ω)))) ∧
      ∀ᵐ ω ∂P, PSublinear G (Φ ω) := by
  open CorrAux in
  have hcmeas : Measurable c :=
    measurable_pi_iff.2 fun v => measurable_pi_iff.2 fun w => hcm v w
  have hhmeas : Measurable h := measurable_pi_iff.2 hmeas
  have hpair : Measurable fun ω => (c ω, h ω) := hcmeas.prodMk hhmeas
  have hspair : ∀ z, Measurable fun ω => (shiftCond G z (c ω), shiftFun G z (h ω)) := fun z =>
    ((measurable_shiftCond G z).comp hcmeas).prodMk
      ((measurable_pi_lambda _ fun v => measurable_pi_apply _).comp hhmeas)
  set ν : Measure (Cond V) := P.map c with hνdef
  haveI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hcmeas.aemeasurable
  have hν : ∀ z, ν.map (shiftCond G z) = ν := by
    intro z
    have := congrArg (fun μ => μ.map Prod.fst) (hjoint z)
    rw [Measure.map_map measurable_fst (hspair z), Measure.map_map measurable_fst hpair] at this
    rw [hνdef, Measure.map_map (measurable_shiftCond G z) hcmeas]
    exact this
  have hbdν : ∀ᵐ a ∂ν, GraphCondBounds G.graph Λ a :=
    (ae_map_iff hcmeas.aemeasurable (measurableSet_bounds Λ)).2 hbd
  have hgood := ae_of_ae_map hcmeas.aemeasurable (good_ae (G := G) hΛ hν)
  refine ⟨fun ω => PhiE G Λ ν o (c ω), fun v k => (measurable_PhiE o v k).comp hcmeas,
    fun ω => PhiE_o o (c ω), ?_, ?_,
    ae_of_ae_map hcmeas.aemeasurable (PhiE_sublinear hΛ hν hbdν o)⟩
  · filter_upwards [hbd, hgood] with ω h1 h2 k
    exact PhiE_harmonic h1 k (fun z => (h2 k z).1) (fun z r _ => (h2 k z).2 r)
  · intro z
    set Ψ : Cond V → V → V → Fin 2 → ℝ := fun a => incr (PhiE G Λ ν o a)
    have hΨ : Measurable Ψ := measurable_pi_lambda _ fun v => measurable_pi_lambda _ fun w =>
      measurable_pi_lambda _ fun k => (measurable_PhiE o w k).sub (measurable_PhiE o v k)
    have hsh : ∀ᵐ ω ∂P, shiftIncr G z (incr (PhiE G Λ ν o (c ω))) = Ψ (shiftCond G z (c ω)) := by
      filter_upwards [hgood] with ω hω
      funext v w k
      have hc0 := (hω k 0).1
      rw [shiftCond_zero] at hc0
      simp only [shiftIncr, Ψ, incr, Pi.sub_apply]
      exact PhiE_incr_shift k z hc0 (hω k z).1 v w
    have hT : Measurable fun q : Cond V × (V → ℝ) => (q.1, q.2, Ψ q.1) :=
      measurable_fst.prodMk (measurable_snd.prodMk (hΨ.comp measurable_fst))
    calc P.map (fun ω => (shiftCond G z (c ω), shiftFun G z (h ω),
          shiftIncr G z (incr (PhiE G Λ ν o (c ω)))))
        = P.map ((fun q : Cond V × (V → ℝ) => (q.1, q.2, Ψ q.1)) ∘
            fun ω => (shiftCond G z (c ω), shiftFun G z (h ω))) := by
          refine Measure.map_congr ?_
          filter_upwards [hsh] with ω hω
          simp only [Function.comp_apply, hω]
      _ = (P.map fun ω => (shiftCond G z (c ω), shiftFun G z (h ω))).map
            (fun q : Cond V × (V → ℝ) => (q.1, q.2, Ψ q.1)) := (Measure.map_map hT (hspair z)).symm
      _ = (P.map fun ω => (c ω, h ω)).map (fun q : Cond V × (V → ℝ) => (q.1, q.2, Ψ q.1)) := by
          rw [hjoint z]
      _ = P.map (fun ω => (c ω, h ω, incr (PhiE G Λ ν o (c ω)))) := by
          rw [Measure.map_map hT hpair]; rfl

end StationaryHarmonic.Lattice.PlanarPeriodic
