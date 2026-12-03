import StationaryHarmonic.OrbitCoordinates
import StationaryHarmonic.Homogenization.ThomeeWestergren

/-!
# Finite conductance range in orbit coordinates

Finite nonzero-neighbor sets at the representatives give a single cube containing every
coordinate displacement of a nonzero total conductance.
-/

noncomputable section

namespace StationaryHarmonic

variable {d : ℕ} {V : Type} [AddAction (Pt d) V]
variable [Fintype (OrbitIndex d V)]

/-- The shifts of all neighbors of the chosen orbit representatives. -/
def conductanceNeighborShifts (rep : OrbitIndex d V → V)
    (hrep : ∀ i, orbitIndex (d := d) (rep i) = i)
    (hfree : ∀ v : V, Function.Injective (fun a : Pt d => a +ᵥ v))
    (neighbors : V → Finset V) : Finset (Pt d) := by
  classical
  exact Finset.univ.biUnion fun i =>
    (neighbors (rep i)).image fun w => ((orbitCoordinates rep hrep hfree).symm w).1

/-- A common natural radius for the representative-neighbor shifts. -/
def conductanceRange (rep : OrbitIndex d V → V)
    (hrep : ∀ i, orbitIndex (d := d) (rep i) = i)
    (hfree : ∀ v : V, Function.Injective (fun a : Pt d => a +ᵥ v))
    (neighbors : V → Finset V) : ℕ :=
  Classical.choose (Homogenization.ThomeeAux.exists_cube_superset
    (conductanceNeighborShifts rep hrep hfree neighbors))

/-- A nonzero total conductance from a representative has a listed coordinate shift. -/
theorem mem_conductanceNeighborShifts_of_ne_zero
    (rep : OrbitIndex d V → V)
    (hrep : ∀ i, orbitIndex (d := d) (rep i) = i)
    (hfree : ∀ v : V, Function.Injective (fun a : Pt d => a +ᵥ v))
    (A : V → V → ℝ) (neighbors : V → Finset V)
    (hneighbors : ∀ v w, A v w ≠ 0 → w ∈ neighbors v)
    (i j : OrbitIndex d V) (b : Pt d)
    (h : A (rep i) (orbitCoordinates rep hrep hfree (b, j)) ≠ 0) :
    b ∈ conductanceNeighborShifts rep hrep hfree neighbors := by
  classical
  unfold conductanceNeighborShifts
  refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ?_⟩
  refine Finset.mem_image.mpr ⟨orbitCoordinates rep hrep hfree (b, j),
    hneighbors _ _ h, ?_⟩
  rw [Equiv.symm_apply_apply]

/-- All nonzero total conductances from the representatives have shifts in one cube. -/
theorem nonzero_conductance_shift_mem_cube
    (rep : OrbitIndex d V → V)
    (hrep : ∀ i, orbitIndex (d := d) (rep i) = i)
    (hfree : ∀ v : V, Function.Injective (fun a : Pt d => a +ᵥ v))
    (A : V → V → ℝ) (neighbors : V → Finset V)
    (hneighbors : ∀ v w, A v w ≠ 0 → w ∈ neighbors v)
    (i j : OrbitIndex d V) (b : Pt d)
    (h : A (rep i) (orbitCoordinates rep hrep hfree (b, j)) ≠ 0) :
    b ∈ cube d (conductanceRange rep hrep hfree neighbors) := by
  exact (Classical.choose_spec (Homogenization.ThomeeAux.exists_cube_superset
    (conductanceNeighborShifts rep hrep hfree neighbors)))
      (mem_conductanceNeighborShifts_of_ne_zero rep hrep hfree A neighbors hneighbors i j b h)

end StationaryHarmonic
