import StationaryHarmonic.Lattice.Affine
import StationaryHarmonic.Lattice.PlanarPeriodic.Joint
import StationaryHarmonic.Lattice.PlanarPeriodic.Step2

/-!
# Formalization, first extension: Theorem 1.5(a) on planar periodic graphs

Paper: Section 1.6 (`s.formalization`), first extension: "Theorem 1.5(a)
on every connected, locally finite planar graph that is invariant under a lattice of translations
isomorphic to `ℤ²`, with finitely many vertex orbits." The paper gives no proof.

The graph is a periodic plane graph in the sense of the formalization of BCG
(nitromannitol/Unique-Continuation-Planar, `UCPlanar.PeriodicPlaneGraph`, adapted in `Lattice/Defs.lean`
as `PeriodicPlaneGraph`): a connected, locally finite simple graph with an action of `ℤ²` with
finitely many vertex orbits, drawn in the plane with polygonal noncrossing edge arcs, the action
being the translation by a lattice `period(ℤ²)`, with finitely many vertices and edges meeting each
bounded set, and with a uniform bound on the number of vertices and on the diameter of a face. These
are the hypotheses under which the plane-topology inputs of BCG are proved in that repository
(`UCPlanar.Support.edgeSplitting_holds`, `UCPlanar.Support.unicoherence_holds`). Every connected,
locally finite planar graph invariant under such a lattice with finitely many vertex orbits has such a
drawing; that reduction is not stated here.

Conductances are symmetric functions `c v w` on the edges, in `[λ⁻¹, λ]` (`GraphCondBounds`), and `h`
is harmonic if `Σ_{w ∼ v} c(v, w)(h(w) - h(v)) = 0` (`GraphHarmonic`). Multigraphs with loops reduce to
simple graphs by merging parallel edges (adding their conductances) and deleting loops
(`theorem_1_5_planar_multigraph`, `Lattice/PlanarMultigraph.lean`).

The proof follows Theorem 1.5: Step 1 on `G`
(`PlanarPeriodic.planar_joint_reduction`, `Lattice/PlanarPeriodic/Joint.lean`) gives a jointly stationary
pair whose second component has the law of `h`; Step 2 on `G` (`PlanarPeriodic.planar_step_2`,
`Lattice/PlanarPeriodic/Step2.lean`) shows that it is constant, from harmonic coordinates on `G` (Lemma 5.2
on `G`, `Lattice/PlanarPeriodic/Coordinates.lean`) and Lemma 5.5 on `G` (`Lattice/PlanarPeriodic/Affine.lean`).

The lemma numbers 5.1 to 5.5 in `Lattice/PlanarPeriodic/` are those of
`Lattice/Signs.lean`, `Lattice/Superlevel.lean`, `Lattice/Polygon.lean` and `Lattice/Affine.lean`,
not of the paper.

| Lean | Paper |
| --- | --- |
| `theorem_1_5_planar` | **Section 1.6, first extension** (Theorem 1.5, Steps 1 and 2, on `G`) |
-/

noncomputable section

open Finset MeasureTheory

namespace StationaryHarmonic.Lattice

/-- **Theorem 1.5(a) on planar periodic graphs.** Let `G` be a periodic plane graph (connected, locally
finite, drawn in the plane invariantly under a lattice of translations isomorphic to `ℤ²`, with
finitely many vertex orbits). A random function on the vertices whose law is invariant under the
lattice, and which is almost surely harmonic for some conductances in `[λ⁻¹, λ]` that depend
measurably on the randomness, is almost surely constant. -/
theorem theorem_1_5_planar {V : Type} (G : PeriodicPlaneGraph V) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (c : Ω → V → V → ℝ) (hcm : ∀ v w, Measurable fun ω => c ω v w)
    (h : Ω → V → ℝ) (hmeas : ∀ v, Measurable fun ω => h ω v)
    (hstat : ∀ z : Pt 2, P.map (fun ω v => h ω (G.shift z v)) = P.map h)
    (hch : ∀ᵐ ω ∂P, GraphCondBounds G.graph Λ (c ω) ∧ GraphHarmonic G.graph (c ω) (h ω)) :
    ∀ᵐ ω ∂P, ∀ v w, h ω v = h ω w := by
  classical
  haveI := PlanarPeriodic.countable_vertices G
  obtain ⟨Q, hQ, hQinv, hQch, hQh⟩ :=
    PlanarPeriodic.planar_joint_reduction G hΛ P c hcm h hmeas hstat hch
  -- Step 2 for the jointly stationary pair given by the coordinates under `Q`
  have hstep := PlanarPeriodic.planar_step_2 G hΛ Q (fun q => q.1)
    (fun v w => (measurable_pi_apply w).comp ((measurable_pi_apply v).comp measurable_fst))
    (fun q => q.2) (fun v => (measurable_pi_apply v).comp measurable_snd)
    (fun z => by rw [hQinv z]; exact (Measure.map_id' (μ := Q)).symm) hQch
  -- transfer to `h` through `Q.map Prod.snd = P.map h`
  set S : Set (V → ℝ) := {f | ∀ v w, f v = f w} with hSdef
  have hS : MeasurableSet S := by
    have : S = ⋂ v, ⋂ w, {f : V → ℝ | f v = f w} := by ext f; simp [hSdef]
    rw [this]
    exact MeasurableSet.iInter fun v => MeasurableSet.iInter fun w =>
      measurableSet_eq_fun (measurable_pi_apply v) (measurable_pi_apply w)
  have hh : Measurable h := measurable_pi_iff.2 hmeas
  have hQS : Q (Prod.snd ⁻¹' Sᶜ) = 0 := by
    rw [← ae_iff.1 hstep]
    rfl
  have hPS : P (h ⁻¹' Sᶜ) = 0 := by
    rw [← Measure.map_apply hh hS.compl, ← hQh, Measure.map_apply measurable_snd hS.compl, hQS]
  exact ae_iff.2 hPS

end StationaryHarmonic.Lattice
