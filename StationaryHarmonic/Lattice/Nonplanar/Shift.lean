import StationaryHarmonic.Lattice.Nonplanar.Bounds

/-!
# Formalization, second extension: the correction commutes with translations

Every quantity at a site `x` is a function of its phase
`U + ν(x)`, so translating the sites by `z` is the same as replacing `U` by `U + ν(z)`. This gives
the joint stationarity of `(c, h)`. First for the abstract correction of `Correct.lean`
(`cCorr_shift`), then for the glued data (`condU_shift`, `hU_shift`).

| Lean | Statement |
| --- | --- |
| `cCorr_shift` | the correction commutes with translations |
| `GlueData.condU_shift`, `GlueData.hU_shift` | "`(c, h)` is an equivariant function of the phase" |
-/

noncomputable section

open Finset

namespace StationaryHarmonic.Lattice.NonplanarAux

section Shift

variable (T : Finset (Pt 2)) (act : Pt 2 → Prop) (par : Pt 2 → Pt 2) (h : Pt 2 → ℝ)
  (c0 : Pt 2 → Pt 2 → ℝ) (G : Pt 2 → ℝ) (z : Pt 2)

open Classical

lemma TreeEdge_shift (x y : Pt 2) :
    TreeEdge (fun x => act (x + z)) (fun x => par (x + z) - z) x y ↔
      TreeEdge act par (x + z) (y + z) := by
  simp only [TreeEdge, sub_eq_iff_eq_add]

lemma cBase_shift (x y : Pt 2) :
    cBase (fun x => act (x + z)) (fun x => par (x + z) - z) (fun x y => c0 (x + z) (y + z)) x y =
      cBase act par c0 (x + z) (y + z) := by
  unfold cBase
  simp only [TreeEdge_shift]

lemma L0_shift (x : Pt 2) :
    L0 T (fun x => act (x + z)) (fun x => par (x + z) - z) (fun x => h (x + z))
        (fun x y => c0 (x + z) (y + z)) x = L0 T act par h c0 (x + z) := by
  unfold L0
  refine sum_congr rfl fun v _ => ?_
  rw [cBase_shift]
  show _ * (h (x + v + z) - h (x + z)) = _
  rw [add_right_comm]

lemma Jf_shift (n : ℕ) : ∀ x : Pt 2,
    Jf T (fun x => act (x + z)) (fun x => par (x + z) - z) (fun x => h (x + z))
        (fun x y => c0 (x + z) (y + z)) n x = Jf T act par h c0 n (x + z) := by
  induction n with
  | zero => intro x; rfl
  | succ n ih =>
    intro x
    rw [Jf, Jf, L0_shift]
    congr 1
    refine sum_congr rfl fun v _ => ?_
    simp only [ih, add_right_comm x v z, sub_eq_iff_eq_add]

lemma J_shift (x : Pt 2) :
    J T (fun x => act (x + z)) (fun x => par (x + z) - z) (fun x => h (x + z))
        (fun x y => c0 (x + z) (y + z)) (fun x => G (x + z)) x = J T act par h c0 G (x + z) := by
  unfold J
  exact Jf_shift T act par h c0 z _ x

/-- **The correction commutes with translations.** -/
theorem cCorr_shift (x y : Pt 2) :
    cCorr T (fun x => act (x + z)) (fun x => par (x + z) - z) (fun x => h (x + z))
        (fun x y => c0 (x + z) (y + z)) (fun x => G (x + z)) x y =
      cCorr T act par h c0 G (x + z) (y + z) := by
  unfold cCorr
  simp only [J_shift, sub_eq_iff_eq_add]

end Shift

namespace GlueData

variable {T : Finset (Pt 2)} (g : GlueData T)

lemma ph_shift (U : Ph) (z x : Pt 2) : g.ph (U + g.nu z) x = g.ph U (x + z) := by
  unfold ph; rw [g.nu_add]; abel

lemma actU_shift (U : Ph) (z : Pt 2) : g.actU (U + g.nu z) = fun x => g.actU U (x + z) := by
  funext x; unfold actU; rw [ph_shift]

lemma parU_shift (U : Ph) (z : Pt 2) : g.parU (U + g.nu z) = fun x => g.parU U (x + z) - z := by
  funext x; unfold parU; rw [ph_shift]; abel

lemma hU_shift (U : Ph) (z : Pt 2) : g.hU (U + g.nu z) = fun x => g.hU U (x + z) := by
  funext x; unfold hU; rw [ph_shift]

lemma c0U_shift (U : Ph) (z : Pt 2) :
    g.c0U (U + g.nu z) = fun x y => g.c0U U (x + z) (y + z) := by
  funext x y; unfold c0U; rw [ph_shift, ph_shift]

lemma GU_shift (U : Ph) (z : Pt 2) : g.GU (U + g.nu z) = fun x => g.GU U (x + z) := by
  funext x; unfold GU; rw [ph_shift]

/-- The glued conductances commute with translations. -/
theorem condU_shift (U : Ph) (z x y : Pt 2) :
    g.condU (U + g.nu z) x y = g.condU U (x + z) (y + z) := by
  unfold condU
  rw [actU_shift, parU_shift, hU_shift, c0U_shift, GU_shift]
  exact cCorr_shift T _ _ _ _ _ z x y

lemma phGood_shift_iff (U : Ph) (z : Pt 2) : PhGood (U + g.nu z) ↔ PhGood U := by
  constructor
  · intro h
    have := g.phGood_add h (-z)
    rwa [add_assoc, ← g.nu_add, add_neg_cancel, show g.nu 0 = 0 from by
      funext f; simp [nu, dot], add_zero] at this
  · intro h; exact g.phGood_add h z

end GlueData

end StationaryHarmonic.Lattice.NonplanarAux
