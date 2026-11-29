import StationaryHarmonic.Lattice.Defs

/-!
# Formalization, first extension: vocabulary

Shared vocabulary for the proof of `theorem_1_5_planar` (`Lattice/PlanarPeriodic.lean`); for a periodic plane graph `G`:

| Lean | Meaning |
| --- | --- |
| `shiftCond G z c`, `shiftFun G z f`, `shiftIncr G z g` | the translates `c(τ_z ·, τ_z ·)`, `f(τ_z ·)`, `g(τ_z ·, τ_z ·)` |
| `incr Φ` | the increments `(v, w) ↦ Φ(w) - Φ(v)` |
| `PSublinear G Φ` | `|Φ(v) - pos(v)| ≤ ε |pos(v)| + C_ε` for every `ε > 0` (the analogue of (5.3)) |
| `countable_vertices` | `V` is countable (finitely many orbits of the `ℤ²`-action) |
-/

noncomputable section

open Finset MeasureTheory

namespace StationaryHarmonic.Lattice.PlanarPeriodic

variable {V : Type}

/-- The translate `c(τ_z v, τ_z w)` of a conductance field. -/
def shiftCond (G : PeriodicPlaneGraph V) (z : Pt 2) (c : V → V → ℝ) : V → V → ℝ :=
  fun v w => c (G.shift z v) (G.shift z w)

/-- The translate `f(τ_z v)` of a function on the vertices. -/
def shiftFun (G : PeriodicPlaneGraph V) (z : Pt 2) (f : V → ℝ) : V → ℝ :=
  fun v => f (G.shift z v)

/-- The increments `Φ(w) - Φ(v)` of a map `Φ : V → ℝ²`. -/
def incr (Φ : V → Fin 2 → ℝ) : V → V → Fin 2 → ℝ := fun v w => Φ w - Φ v

/-- The translate `g(τ_z v, τ_z w)` of a field of increments. -/
def shiftIncr (G : PeriodicPlaneGraph V) (z : Pt 2) (g : V → V → Fin 2 → ℝ) :
    V → V → Fin 2 → ℝ :=
  fun v w => g (G.shift z v) (G.shift z w)

/-- Sublinearity of harmonic coordinates on `G`, the analogue of (5.3):
`|Φ(v) - pos(v)| ≤ ε |pos(v)| + C_ε` for every `ε > 0`. -/
def PSublinear (G : PeriodicPlaneGraph V) (Φ : V → Fin 2 → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ v, ‖Φ v - G.pos v‖ ≤ ε * ‖G.pos v‖ + C

/-- The vertex set of a periodic graph is countable: every vertex is a translate of one of the
finitely many representatives. -/
theorem countable_vertices (G : PeriodicPlaneGraph V) : Countable V := by
  have hsurj : Function.Surjective
      (fun p : {v // v ∈ G.representatives} × Pt 2 => G.shift p.2 p.1.1) := by
    intro x
    obtain ⟨v, hv, a, rfl⟩ := G.covers x
    exact ⟨(⟨v, hv⟩, a), rfl⟩
  exact hsurj.countable

end StationaryHarmonic.Lattice.PlanarPeriodic
