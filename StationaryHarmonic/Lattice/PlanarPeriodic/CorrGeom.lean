import StationaryHarmonic.Lattice.PlanarPeriodic.CorrBox

/-!
# Harmonic coordinates on a periodic graph: lattice geometry

The lattice coordinate `zc x` of a vertex; boxes of vertices; edges change the lattice coordinate
by a bounded amount; positions are within bounded distance of the lattice points.
-/

noncomputable section

open Finset MeasureTheory Filter Topology

namespace StationaryHarmonic.Lattice.PlanarPeriodic.CorrAux

open StationaryHarmonic.Homogenization

variable {V : Type} {G : PeriodicPlaneGraph V}

theorem norm_cast_pt (z : Pt 2) : ‖(fun i => (z i : ℝ))‖ = ‖z‖ := by
  simp only [Pi.norm_def]
  congr 1

open Classical in
variable (G) in
/-- The vertices whose lattice coordinate is within `R` of `c`. -/
def vbox (c : Pt 2) (R : ℕ) : Finset V :=
  (R₀ G ×ˢ cube 2 R).image fun p => G.shift (c + p.2) p.1

theorem mem_vbox {c : Pt 2} {R : ℕ} {x : V} : x ∈ vbox G c R ↔ zc G x - c ∈ cube 2 R := by
  classical
  simp only [vbox, Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨r, w, ⟨hr, hw⟩, rfl⟩
    rw [zc_shift, zc_of_mem_R₀ G hr, add_zero, add_sub_cancel_left]; exact hw
  · intro h
    refine ⟨rep G x, zc G x - c, ⟨rep_mem_R₀ G x, h⟩, ?_⟩
    rw [add_sub_cancel, shift_zc]

/-- **Edges change the lattice coordinate by a bounded amount.** -/
theorem bounded_jump (G : PeriodicPlaneGraph V) :
    ∃ K : ℕ, ∀ x y, G.graph.Adj x y → ‖zc G y - zc G x‖ ≤ K := by
  refine ⟨⌈∑ d ∈ D0 G, ‖zc G d.2‖⌉₊, fun x y h => ?_⟩
  have hd := dartRep_mem G h
  have he : zc G y - zc G x = zc G (dartRep G x y).2 := by
    simp only [dartRep, zc_shift]; abel
  rw [he]
  refine le_trans ?_ (Nat.le_ceil _)
  exact Finset.single_le_sum (f := fun d : V × V => ‖zc G d.2‖) (fun _ _ => norm_nonneg _) hd

/-- The positions are within bounded distance of the lattice points. -/
theorem pos_bound (G : PeriodicPlaneGraph V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : V, ‖G.pos x - G.period (fun i => (zc G x i : ℝ))‖ ≤ C := by
  refine ⟨∑ r ∈ R₀ G, ‖G.pos r‖, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun x => ?_⟩
  have h : G.pos x = G.pos (rep G x) + G.period (fun i => (zc G x i : ℝ)) := by
    conv_lhs => rw [← shift_zc G x]
    rw [G.pos_shift]
  rw [h, add_sub_cancel_right]
  exact Finset.single_le_sum (f := fun r => ‖G.pos r‖) (fun _ _ => norm_nonneg _)
    (rep_mem_R₀ G x)

/-- The translation lattice is bi-Lipschitz. -/
theorem period_bounds (G : PeriodicPlaneGraph V) : ∃ C : ℝ, 0 < C ∧ ∀ v : Plane,
    ‖G.period v‖ ≤ C * ‖v‖ ∧ ‖v‖ ≤ C * ‖G.period v‖ := by
  set f := LinearMap.toContinuousLinearMap (G.period : Plane →ₗ[ℝ] Plane)
  set g := LinearMap.toContinuousLinearMap (G.period.symm : Plane →ₗ[ℝ] Plane)
  refine ⟨‖f‖ + ‖g‖ + 1, by positivity, fun v => ⟨?_, ?_⟩⟩
  · calc ‖G.period v‖ = ‖f v‖ := rfl
      _ ≤ ‖f‖ * ‖v‖ := f.le_opNorm v
      _ ≤ (‖f‖ + ‖g‖ + 1) * ‖v‖ := by gcongr; linarith [norm_nonneg g]
  · calc ‖v‖ = ‖g (G.period v)‖ := by simp [g]
      _ ≤ ‖g‖ * ‖G.period v‖ := g.le_opNorm _
      _ ≤ (‖f‖ + ‖g‖ + 1) * ‖G.period v‖ := by gcongr; linarith [norm_nonneg f]

end StationaryHarmonic.Lattice.PlanarPeriodic.CorrAux
