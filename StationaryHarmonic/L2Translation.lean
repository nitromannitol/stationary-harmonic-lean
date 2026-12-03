import StationaryHarmonic.Defs

/-!
# Translations on lattice ℓ²

Translations by lattice vectors act on real square-summable functions as linear isometries.
-/

noncomputable section

open scoped ENNReal

namespace StationaryHarmonic

/-- The real Hilbert space of square-summable functions on the lattice. -/
abbrev LatticeL2 (d : ℕ) := lp (fun _ : Pt d => ℝ) 2

private theorem memℓp_translate {d : ℕ} (b : Pt d) (g : LatticeL2 d) :
    Memℓp (fun x => g (x + b)) 2 := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  apply memℓp_gen
  exact (Equiv.addRight b).summable_iff.mpr ((lp.memℓp g).summable hp)

private def translateL2Fun {d : ℕ} (b : Pt d) (g : LatticeL2 d) : LatticeL2 d :=
  ⟨fun x => g (x + b), memℓp_translate b g⟩

/-- Translation by `b` on real lattice ℓ², with the convention `g(x + b)`. -/
def translateL2 {d : ℕ} (b : Pt d) : LatticeL2 d →ₗᵢ[ℝ] LatticeL2 d where
  toFun := translateL2Fun b
  map_add' := by
    intro f g
    apply lp.ext
    funext x
    rfl
  map_smul' := by
    intro c g
    apply lp.ext
    funext x
    rfl
  norm_map' := by
    intro g
    have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
    rw [lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp]
    congr 1
    change (∑' x : Pt d, ‖g (x + b)‖ ^ (2 : ℝ≥0∞).toReal) = _
    exact (Equiv.addRight b).tsum_eq (fun x => ‖g x‖ ^ (2 : ℝ≥0∞).toReal)

@[simp] theorem translateL2_apply {d : ℕ} (b : Pt d) (g : LatticeL2 d) (x : Pt d) :
    translateL2 b g x = g (x + b) := rfl

/-- Translation by `b`, as a continuous linear operator. -/
def translateL2CLM {d : ℕ} (b : Pt d) : LatticeL2 d →L[ℝ] LatticeL2 d :=
  (translateL2 b).toContinuousLinearMap

@[simp] theorem translateL2CLM_apply {d : ℕ} (b : Pt d) (g : LatticeL2 d) (x : Pt d) :
    translateL2CLM b g x = g (x + b) := rfl

@[simp] theorem translateL2_zero {d : ℕ} (g : LatticeL2 d) :
    translateL2 0 g = g := by
  apply lp.ext
  funext x
  simp only [translateL2_apply, add_zero]

theorem translateL2_add {d : ℕ} (a b : Pt d) (g : LatticeL2 d) :
    translateL2 (a + b) g = translateL2 a (translateL2 b g) := by
  apply lp.ext
  funext x
  simp only [translateL2_apply, add_assoc]

@[simp] theorem translateL2_neg_translateL2 {d : ℕ} (b : Pt d) (g : LatticeL2 d) :
    translateL2 (-b) (translateL2 b g) = g := by
  apply lp.ext
  funext x
  simp only [translateL2_apply, add_assoc, neg_add_cancel, add_zero]

@[simp] theorem translateL2_translateL2_neg {d : ℕ} (b : Pt d) (g : LatticeL2 d) :
    translateL2 b (translateL2 (-b) g) = g := by
  apply lp.ext
  funext x
  simp only [translateL2_apply, add_assoc, add_neg_cancel, add_zero]

end StationaryHarmonic
