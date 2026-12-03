import StationaryHarmonic.Defs

/-!
Orbit coordinates for a free lattice action.
-/

noncomputable section

namespace StationaryHarmonic

variable {d : ℕ} {V : Type} [AddAction (Pt d) V]

/-- The space of vertex orbits for the lattice action. -/
abbrev OrbitIndex (d : ℕ) (V : Type) [AddAction (Pt d) V] :=
  AddAction.orbitRel.Quotient (Pt d) V

/-- The orbit containing a vertex. -/
def orbitIndex (v : V) : OrbitIndex d V :=
  Quotient.mk (AddAction.orbitRel (Pt d) V) v

theorem orbitIndex_vadd (a : Pt d) (v : V) :
    orbitIndex (d := d) (a +ᵥ v) = orbitIndex (d := d) v :=
  Quotient.sound (AddAction.mem_orbit v a)

/-- Chosen representatives of a free lattice action give unique lattice and orbit coordinates. -/
def orbitCoordinates (rep : OrbitIndex d V → V)
    (hrep : ∀ i, orbitIndex (d := d) (rep i) = i)
    (hfree : ∀ v : V, Function.Injective (fun a : Pt d => a +ᵥ v)) :
    (Pt d × OrbitIndex d V) ≃ V :=
  Equiv.ofBijective (fun p => p.1 +ᵥ rep p.2) (by
    constructor
    · rintro ⟨a, i⟩ ⟨b, j⟩ h
      change a +ᵥ rep i = b +ᵥ rep j at h
      have hij : i = j := by
        have horbits := congrArg (orbitIndex (d := d)) h
        simpa only [orbitIndex_vadd, hrep] using horbits
      subst j
      exact Prod.ext (hfree (rep i) h) rfl
    · intro v
      let i := orbitIndex (d := d) v
      have hsame : orbitIndex v = orbitIndex (d := d) (rep i) := (hrep i).symm
      have hrelated : AddAction.orbitRel (Pt d) V v (rep i) :=
        Quotient.exact hsame
      obtain ⟨a, ha⟩ := AddAction.mem_orbit_iff.mp
        (AddAction.orbitRel_apply.mp hrelated)
      exact ⟨(a, i), ha⟩)

/-- The forward coordinate map sends the index to the indicated translate of its representative. -/
theorem orbitCoordinates_apply (rep : OrbitIndex d V → V)
    (hrep : ∀ i, orbitIndex (d := d) (rep i) = i)
    (hfree : ∀ v : V, Function.Injective (fun a : Pt d => a +ᵥ v))
    (a : Pt d) (i : OrbitIndex d V) :
    orbitCoordinates rep hrep hfree (a, i) = a +ᵥ rep i :=
  rfl

/-- The lattice action adds to the first coordinate. -/
theorem orbitCoordinates_add (rep : OrbitIndex d V → V)
    (hrep : ∀ i, orbitIndex (d := d) (rep i) = i)
    (hfree : ∀ v : V, Function.Injective (fun a : Pt d => a +ᵥ v))
    (a b : Pt d) (i : OrbitIndex d V) :
    orbitCoordinates rep hrep hfree (a + b, i) =
      a +ᵥ orbitCoordinates rep hrep hfree (b, i) := by
  simp only [orbitCoordinates_apply, add_vadd]

/-- The quotient provides a representative in each orbit. -/
theorem orbitIndex_out (i : OrbitIndex d V) : orbitIndex (d := d) i.out = i :=
  Quotient.out_eq i

/-- A finite family meeting every orbit makes the orbit quotient finite. -/
theorem finite_orbitIndex_of_covers {ι : Type} [Finite ι] (rep : ι → V)
    (hcover : ∀ v, ∃ (i : ι) (a : Pt d), a +ᵥ rep i = v) :
    Finite (OrbitIndex d V) := by
  apply Finite.of_surjective (orbitIndex (d := d) ∘ rep)
  intro j
  obtain ⟨i, a, ha⟩ := hcover j.out
  refine ⟨i, ?_⟩
  change orbitIndex (d := d) (rep i) = j
  rw [← orbitIndex_vadd a (rep i), ha, orbitIndex_out]

/-- A nonempty vertex space has a nonempty orbit quotient. -/
theorem nonempty_orbitIndex [Nonempty V] : Nonempty (OrbitIndex d V) :=
  Nonempty.map (orbitIndex (d := d)) inferInstance

/-- The orbit coordinate of a vertex is its class in the orbit quotient. -/
theorem orbitCoordinates_symm_snd (rep : OrbitIndex d V → V)
    (hrep : ∀ i, orbitIndex (d := d) (rep i) = i)
    (hfree : ∀ v : V, Function.Injective (fun a : Pt d => a +ᵥ v)) (v : V) :
    ((orbitCoordinates rep hrep hfree).symm v).2 = orbitIndex (d := d) v := by
  let p := (orbitCoordinates rep hrep hfree).symm v
  change p.2 = orbitIndex (d := d) v
  have hp : p.1 +ᵥ rep p.2 = v := (orbitCoordinates rep hrep hfree).apply_symm_apply v
  have horbits := congrArg (orbitIndex (d := d)) hp
  simpa only [orbitIndex_vadd, hrep] using horbits

end StationaryHarmonic
