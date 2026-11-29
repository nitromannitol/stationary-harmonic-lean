import StationaryHarmonic.Planarity.Defs

/-!
# Section 5.1, proof of Theorem 1.5: stationarity tools

Helpers for `Planarity/Theorem15.lean` (owned by the same package): an event of the translate
`h(· + y)` has the probability of the same event of `h`; the hypotheses of Theorem 1.5 are preserved
by an affine map `h ↦ a h + b` (`a ≠ 0`) and by exchanging the coordinates of `ℤ²` ("after exchanging
the coordinates, reflecting `ℤ²` and applying an affine map to `h`").
-/

noncomputable section

open Finset MeasureTheory Filter Topology

namespace StationaryHarmonic.Planarity.Theorem15Aux

open StationaryHarmonic.Homogenization StationaryHarmonic.Lattice

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The hypotheses of Theorem 1.5 together with "almost surely nonconstant". -/
def Hyp (Λ : ℝ) (P : Measure Ω) (c : Ω → Pt 2 → Fin 2 → ℝ) (h : Ω → Pt 2 → ℝ) : Prop :=
  (∀ x, Measurable fun ω => h ω x) ∧
    (∀ y : Pt 2, P.map (fun ω x => h ω (x + y)) = P.map h) ∧
    (∀ᵐ ω ∂P, CondBounds Λ (c ω) ∧ CHarmonic (c ω) (h ω)) ∧
    ∀ᵐ ω ∂P, ∃ x, h ω x ≠ h ω 0

/-- By stationarity, an event of `h(· + y)` has the probability of the same event of `h`. -/
theorem prob_shift (P : Measure Ω) (h : Ω → Pt 2 → ℝ) (hmeas : ∀ x, Measurable fun ω => h ω x)
    (hstat : ∀ y : Pt 2, P.map (fun ω x => h ω (x + y)) = P.map h) (y : Pt 2)
    {S : Set (Pt 2 → ℝ)} (hS : MeasurableSet S) :
    P {ω | (fun x => h ω (x + y)) ∈ S} = P {ω | h ω ∈ S} := by
  have hh : Measurable h := measurable_pi_lambda _ hmeas
  have hhy : Measurable fun ω x => h ω (x + y) := measurable_pi_lambda _ fun x => hmeas (x + y)
  have := congrArg (fun μ : Measure (Pt 2 → ℝ) => μ S) (hstat y)
  rwa [Measure.map_apply hhy hS, Measure.map_apply hh hS] at this

/-- A measurable map `Φ` of functions that intertwines the translations preserves stationarity. -/
theorem stat_comp (P : Measure Ω) (h : Ω → Pt 2 → ℝ) (hmeas : ∀ x, Measurable fun ω => h ω x)
    (hstat : ∀ y : Pt 2, P.map (fun ω x => h ω (x + y)) = P.map h)
    (Φ : (Pt 2 → ℝ) → Pt 2 → ℝ) (hΦ : Measurable Φ)
    (hcomm : ∀ y, ∃ y', ∀ f : Pt 2 → ℝ, (fun x => Φ f (x + y)) = Φ fun x => f (x + y')) :
    ∀ y : Pt 2, P.map (fun ω x => Φ (h ω) (x + y)) = P.map fun ω => Φ (h ω) := by
  intro y
  obtain ⟨y', hy'⟩ := hcomm y
  have hh : Measurable h := measurable_pi_lambda _ hmeas
  have hhy : Measurable fun ω x => h ω (x + y') := measurable_pi_lambda _ fun x => hmeas (x + y')
  have e1 : (fun ω x => Φ (h ω) (x + y)) = Φ ∘ fun ω x => h ω (x + y') := by
    funext ω
    exact hy' (h ω)
  rw [e1, ← Measure.map_map hΦ hhy, hstat y', Measure.map_map hΦ hh]
  rfl

/-- The hypotheses are preserved by an affine map `h ↦ a h + b` with `a ≠ 0`. -/
theorem hyp_affine {Λ : ℝ} {P : Measure Ω} {c : Ω → Pt 2 → Fin 2 → ℝ} {h : Ω → Pt 2 → ℝ}
    (H : Hyp Λ P c h) {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    Hyp Λ P c fun ω x => a * h ω x + b := by
  obtain ⟨hmeas, hstat, hch, hnc⟩ := H
  refine ⟨fun x => ((hmeas x).const_mul a).add_const b, ?_, ?_, ?_⟩
  · exact stat_comp P h hmeas hstat (fun f x => a * f x + b)
      (measurable_pi_lambda _ fun x => by fun_prop)
      fun y => ⟨y, fun f => rfl⟩
  · filter_upwards [hch] with ω hω
    refine ⟨hω.1, fun x => ?_⟩
    have hx := hω.2 x
    simp only [condLap] at hx ⊢
    have : ∑ j, (c ω x j * (a * h ω (x + unitVec j) + b - (a * h ω x + b)) +
        c ω (x - unitVec j) j * (a * h ω (x - unitVec j) + b - (a * h ω x + b))) =
        a * ∑ j, (c ω x j * (h ω (x + unitVec j) - h ω x) +
          c ω (x - unitVec j) j * (h ω (x - unitVec j) - h ω x)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [this, hx, mul_zero]
  · filter_upwards [hnc] with ω ⟨x, hx⟩
    exact ⟨x, fun h' => hx (mul_left_cancel₀ ha (add_right_cancel h'))⟩

/-- The coordinate exchange `(x₁, x₂) ↦ (x₂, x₁)` of `ℤ²`. -/
def swapPt (x : Pt 2) : Pt 2 := fun i => x (Equiv.swap 0 1 i)

theorem swapPt_add (x y : Pt 2) : swapPt (x + y) = swapPt x + swapPt y := rfl

theorem swapPt_sub (x y : Pt 2) : swapPt (x - y) = swapPt x - swapPt y := rfl

theorem swapPt_zero : swapPt 0 = 0 := rfl

theorem swapPt_swapPt (x : Pt 2) : swapPt (swapPt x) = x := by
  funext i
  simp [swapPt]

theorem swapPt_unitVec (j : Fin 2) : swapPt (unitVec j) = unitVec (Equiv.swap 0 1 j) := by
  funext i
  simp only [swapPt, unitVec, Pi.single_apply, Equiv.swap_apply_eq_iff]

/-- The hypotheses are preserved by exchanging the coordinates: `h'(x) = h(swap x)`,
`c'(x, j) = c(swap x, swap j)`. -/
theorem hyp_swap {Λ : ℝ} {P : Measure Ω} {c : Ω → Pt 2 → Fin 2 → ℝ} {h : Ω → Pt 2 → ℝ}
    (H : Hyp Λ P c h) :
    Hyp Λ P (fun ω x j => c ω (swapPt x) (Equiv.swap 0 1 j)) fun ω x => h ω (swapPt x) := by
  obtain ⟨hmeas, hstat, hch, hnc⟩ := H
  refine ⟨fun x => hmeas _, ?_, ?_, ?_⟩
  · exact stat_comp P h hmeas hstat (fun f x => f (swapPt x))
      (measurable_pi_lambda _ fun x => measurable_pi_apply _)
      fun y => ⟨swapPt y, fun f => rfl⟩
  · filter_upwards [hch] with ω hω
    refine ⟨fun x j => hω.1 _ _, fun x => ?_⟩
    have hx := hω.2 (swapPt x)
    simp only [condLap] at hx ⊢
    rw [← Equiv.sum_comp (Equiv.swap (0 : Fin 2) 1)] at hx
    rw [← hx]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [swapPt_add, swapPt_sub, swapPt_unitVec]
  · filter_upwards [hnc] with ω ⟨x, hx⟩
    refine ⟨swapPt x, ?_⟩
    simpa only [swapPt_swapPt, swapPt_zero] using hx

/-- A function on `ℤ²` that is constant along every edge is constant. -/
theorem const_of_edges (f : Pt 2 → ℝ) (hf : ∀ x j, f (x + unitVec j) = f x) (x : Pt 2) :
    f x = f 0 := by
  have hline : ∀ (j : Fin 2) (k : ℤ) (z : Pt 2), f (z + k • unitVec j) = f z := by
    intro j k z
    induction k using Int.induction_on with
    | zero => simp
    | succ k ih =>
      rw [add_smul, one_smul, ← add_assoc, hf, ih]
    | pred k ih =>
      rw [← ih, ← hf (z + (-(k : ℤ) - 1) • unitVec j) j, add_assoc]
      congr 2
      rw [sub_smul, one_smul, sub_add_cancel]
  have hx : x = (0 + x 0 • unitVec 0) + x 1 • unitVec 1 := by
    funext i
    fin_cases i <;> simp [unitVec]
  rw [hx, hline, hline]

/-- "Since `h` is nonconstant and stationary, `h(e_i) ≠ h(0)` with positive probability for
some `i`." -/
theorem exists_edge_pos {Λ : ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {c : Ω → Pt 2 → Fin 2 → ℝ} {h : Ω → Pt 2 → ℝ} (H : Hyp Λ P c h) :
    ∃ j : Fin 2, 0 < P {ω | h ω (unitVec j) ≠ h ω 0} := by
  obtain ⟨hmeas, hstat, -, hnc⟩ := H
  by_contra hall
  push Not at hall
  -- every edge event has probability zero, by stationarity
  have hedge : ∀ (x : Pt 2) (j : Fin 2), P {ω | h ω (x + unitVec j) ≠ h ω x} = 0 := by
    intro x j
    have hS : MeasurableSet {f : Pt 2 → ℝ | f (unitVec j) ≠ f 0} :=
      (measurableSet_eq_fun (measurable_pi_apply (unitVec j)) (measurable_pi_apply 0)).compl
    have := prob_shift P h hmeas hstat x hS
    simp only [Set.mem_setOf_eq, zero_add] at this
    rw [show {ω | h ω (x + unitVec j) ≠ h ω x} = {ω | h ω (unitVec j + x) ≠ h ω x} by
      simp only [add_comm], this]
    exact nonpos_iff_eq_zero.1 (hall j)
  have hnull : P (⋃ x : Pt 2, ⋃ j : Fin 2, {ω | h ω (x + unitVec j) ≠ h ω x}) = 0 :=
    measure_iUnion_null fun x => measure_iUnion_null fun j => hedge x j
  have hae := measure_eq_zero_iff_ae_notMem.1 hnull
  haveI : (ae P).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero P)
  obtain ⟨ω, ⟨x, hx⟩, hω⟩ := (hnc.and hae).exists
  apply hx
  refine const_of_edges (h ω) (fun z j => ?_) x
  by_contra hz
  exact hω (Set.mem_iUnion.2 ⟨z, Set.mem_iUnion.2 ⟨j, hz⟩⟩)

/-- An event of positive probability on which `h(0) < h(e₁)` contains an event of positive
probability of the form `r - δ < h(0) < r`, `h(e₁) > r + δ` (countable cover by rationals). -/
theorem exists_window (P : Measure Ω) (h : Ω → Pt 2 → ℝ)
    (hpos : 0 < P {ω | h ω 0 < h ω e₁}) :
    ∃ r δ : ℝ, 0 < δ ∧ 0 < P {ω | r - δ < h ω 0 ∧ h ω 0 < r ∧ r + δ < h ω e₁} := by
  set E : ℚ × ℚ → Set Ω := fun q =>
    {ω | 0 < (q.2 : ℝ) ∧ (q.1 : ℝ) - q.2 < h ω 0 ∧ h ω 0 < q.1 ∧ (q.1 : ℝ) + q.2 < h ω e₁}
  have hcover : {ω | h ω 0 < h ω e₁} ⊆ ⋃ q, E q := by
    intro ω hω
    obtain ⟨δ, hδ0, hδ⟩ := exists_rat_btwn (half_pos (sub_pos.2 (show h ω 0 < h ω e₁ from hω)))
    obtain ⟨r, hr0, hr⟩ := exists_rat_btwn (lt_add_of_pos_right (h ω 0) hδ0)
    refine Set.mem_iUnion.2 ⟨(r, δ), hδ0, by linarith, hr0, by linarith⟩
  by_contra hall
  push Not at hall
  have hnull : P (⋃ q, E q) = 0 := measure_iUnion_null fun q => by
    by_cases hq : 0 < (q.2 : ℝ)
    · exact nonpos_iff_eq_zero.1 ((measure_mono fun ω hω => hω.2).trans (hall q.1 q.2 hq))
    · convert measure_empty (μ := P)
      exact Set.eq_empty_of_forall_notMem fun ω hω => hq hω.1
  exact (measure_mono_null hcover hnull ▸ hpos).ne' rfl

/-- After exchanging the coordinates if needed, `h(e₁) ≠ h(0)` with positive probability. -/
theorem exists_dir_zero {Λ : ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {c : Ω → Pt 2 → Fin 2 → ℝ} {h : Ω → Pt 2 → ℝ} (H : Hyp Λ P c h) :
    ∃ (c' : Ω → Pt 2 → Fin 2 → ℝ) (h' : Ω → Pt 2 → ℝ), Hyp Λ P c' h' ∧
      0 < P {ω | h' ω e₁ ≠ h' ω 0} := by
  obtain ⟨j, hj⟩ := exists_edge_pos H
  fin_cases j
  · exact ⟨c, h, H, hj⟩
  · refine ⟨_, _, hyp_swap H, ?_⟩
    convert hj using 4
    simp [swapPt_unitVec, swapPt_zero]

/-- After replacing `h` by `-h` if needed, `h(0) < h(e₁)` with positive probability. -/
theorem exists_up {Λ : ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {c : Ω → Pt 2 → Fin 2 → ℝ} {h : Ω → Pt 2 → ℝ} (H : Hyp Λ P c h) :
    ∃ (c' : Ω → Pt 2 → Fin 2 → ℝ) (h' : Ω → Pt 2 → ℝ), Hyp Λ P c' h' ∧
      0 < P {ω | h' ω 0 < h' ω e₁} := by
  obtain ⟨c₁, h₁, H₁, hpos⟩ := exists_dir_zero H
  by_cases hup : 0 < P {ω | h₁ ω 0 < h₁ ω e₁}
  · exact ⟨c₁, h₁, H₁, hup⟩
  · -- otherwise `h(e₁) < h(0)` with positive probability: replace `h` by `-h`
    refine ⟨c₁, _, hyp_affine H₁ (neg_ne_zero.2 one_ne_zero) 0, ?_⟩
    have hsub : {ω | h₁ ω e₁ ≠ h₁ ω 0} ⊆ {ω | h₁ ω 0 < h₁ ω e₁} ∪ {ω | h₁ ω e₁ < h₁ ω 0} :=
      fun ω hω => (lt_or_gt_of_ne hω).symm
    have h1 := (hpos.trans_le (measure_mono hsub)).trans_le (measure_union_le _ _)
    rw [not_lt, nonpos_iff_eq_zero] at hup
    rw [hup, zero_add] at h1
    refine h1.trans_le (measure_mono fun ω hω => ?_)
    simp only [Set.mem_setOf_eq] at hω ⊢
    linarith

end StationaryHarmonic.Planarity.Theorem15Aux
