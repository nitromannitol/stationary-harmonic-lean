import StationaryHarmonic.Planarity.Rectangles
import StationaryHarmonic.Planarity.Theorem15Geom
import StationaryHarmonic.Planarity.Theorem15.Stat
import StationaryHarmonic.Planarity.Theorem15.Interval

/-!
# Section 5.1: proof of Theorem 1.5

Paper, in the numbering of `Planarity/Defs.lean`: Section 5.1: the reduction to an almost surely nonconstant
`h` (first paragraph of Section 5.1), the proof of Theorem 1.5 (the normalization, marked sites, the
separation of the numbers `g(F_x)`, Steps 1–3), and Theorem 1.5.

`IsMarked h x` is "`x` is marked"; `z_x = (h(x), g(F_x))` is `(h x, g x)` (the face `F_x` has corner
`x`); `B_r = boxB s r`; `markedIn` and `bigIncr` count marked sites and the edges of `b_n`. Only the
stationarity of `h` is used (not the joint stationarity of `(a, h)`). Helpers (namespace
`Theorem15Aux`): `Planarity/Theorem15/Stat.lean` (events of translates, the hypotheses under `h ↦ ah + b`
and under the exchange of coordinates) and `Planarity/Theorem15/Interval.lean` (the shortest interval of
Step 1).

| Lean | Paper |
| --- | --- |
| `theorem_1_5_reduction` | "the event that `h` is nonconstant is invariant under translations, so if it has positive probability, then conditioning on it preserves the hypotheses" |
| `theorem_1_5_normalization` | "after exchanging the coordinates, reflecting `ℤ²` and applying an affine map to `h`, we may suppose that, with probability `p > 0`, `-1 < h(0) < 0` and `h(e₁) > 1`" |
| `marked_separation` | "the numbers `g(F_x)` with `x` marked differ pairwise by at least `λ⁻¹`" (Lemma 5.2) |
| `theorem_1_5_step_1` | Step 1: with probability at least `p/2`, there are `s` and `R ≥ cn²` with at least `cn²` marked `x ∈ Q_n` with `z_x ∈ B_R` and at least `cn²` with `z_x ∉ B_{2R}` |
| `theorem_1_5_step_2` | Step 2 (`Planarity/Theorem15Geom.lean`) |
| `theorem_1_5_step_3` | Step 3: `E b_n ≤ Cn² Σ_i P(|h(e_i) - h(0)| > √n) = o(n²)`, so `P(b_n ≥ cn²) → 0` |
| `theorem_1_5_contradiction` | Steps 1–3 contradict each other |
| `theorem_1_5_a_rectangles` | **Theorem 1.5** (same statement as `Lattice.theorem_1_5_a_polygons`) |
-/

noncomputable section

open Finset MeasureTheory Filter Topology

namespace StationaryHarmonic.Planarity

open StationaryHarmonic.Homogenization StationaryHarmonic.Lattice

namespace Theorem15Aux

/-- The event that `h` is nonconstant is measurable (a countable union). -/
theorem measurableSet_nonconst {Ω : Type*} [MeasurableSpace Ω] (h : Ω → Pt 2 → ℝ)
    (hmeas : ∀ x, Measurable fun ω => h ω x) : MeasurableSet {ω | ∃ x, h ω x ≠ h ω 0} := by
  have : {ω | ∃ x, h ω x ≠ h ω 0} = ⋃ x, {ω | h ω x ≠ h ω 0} := by
    ext ω
    simp
  rw [this]
  exact MeasurableSet.iUnion fun x => (measurableSet_eq_fun (hmeas x) (hmeas 0)).compl

/-- `f` is nonconstant iff its translate `f(· + y)` is. -/
theorem nonconst_shift (f : Pt 2 → ℝ) (y : Pt 2) :
    (∃ x, f (x + y) ≠ f (0 + y)) ↔ ∃ x, f x ≠ f 0 := by
  rw [zero_add]
  constructor
  · rintro ⟨x, hx⟩
    by_contra hall
    push Not at hall
    exact hx (by rw [hall, hall y])
  · rintro ⟨x, hx⟩
    by_cases hxy : f x = f y
    · refine ⟨-y, ?_⟩
      rw [neg_add_cancel]
      exact fun h0 => hx (hxy.trans h0.symm)
    · exact ⟨x - y, by rwa [sub_add_cancel]⟩

end Theorem15Aux

open Theorem15Aux

/-- First paragraph of Section 5.1: if `h` is nonconstant with positive probability, then
conditioning on this event (which is invariant under translations) preserves the hypotheses, and
`h` is then almost surely nonconstant. -/
theorem theorem_1_5_reduction {Λ : ℝ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (c : Ω → Pt 2 → Fin 2 → ℝ) (h : Ω → Pt 2 → ℝ)
    (hmeas : ∀ x, Measurable fun ω => h ω x)
    (hstat : ∀ y : Pt 2, P.map (fun ω x => h ω (x + y)) = P.map h)
    (hch : ∀ᵐ ω ∂P, CondBounds Λ (c ω) ∧ CHarmonic (c ω) (h ω))
    (hpos : 0 < P {ω | ∃ x, h ω x ≠ h ω 0}) :
    IsProbabilityMeasure (ProbabilityTheory.cond P {ω | ∃ x, h ω x ≠ h ω 0}) ∧
      (∀ y : Pt 2, (ProbabilityTheory.cond P {ω | ∃ x, h ω x ≠ h ω 0}).map
          (fun ω x => h ω (x + y)) =
        (ProbabilityTheory.cond P {ω | ∃ x, h ω x ≠ h ω 0}).map h) ∧
      (∀ᵐ ω ∂(ProbabilityTheory.cond P {ω | ∃ x, h ω x ≠ h ω 0}),
        CondBounds Λ (c ω) ∧ CHarmonic (c ω) (h ω)) ∧
      ∀ᵐ ω ∂(ProbabilityTheory.cond P {ω | ∃ x, h ω x ≠ h ω 0}), ∃ x, h ω x ≠ h ω 0 := by
  have hAm := measurableSet_nonconst h hmeas
  have hh : Measurable h := measurable_pi_lambda _ hmeas
  refine ⟨ProbabilityTheory.cond_isProbabilityMeasure hpos.ne', fun y => ?_,
    ProbabilityTheory.cond_absolutelyContinuous.ae_le hch, ProbabilityTheory.ae_cond_mem hAm⟩
  -- the event `S = {f nonconstant}` is invariant under translations
  have hhy : Measurable fun ω x => h ω (x + y) := measurable_pi_lambda _ fun x => hmeas (x + y)
  have hS : MeasurableSet {f : Pt 2 → ℝ | ∃ x, f x ≠ f 0} :=
    measurableSet_nonconst (fun f => f) fun x => measurable_pi_apply x
  ext B hB
  rw [Measure.map_apply hhy hB, Measure.map_apply hh hB, ProbabilityTheory.cond_apply hAm,
    ProbabilityTheory.cond_apply hAm]
  congr 1
  have e1 : {ω | ∃ x, h ω x ≠ h ω 0} ∩ (fun ω x => h ω (x + y)) ⁻¹' B =
      {ω | (fun x => h ω (x + y)) ∈ {f : Pt 2 → ℝ | ∃ x, f x ≠ f 0} ∩ B} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_preimage]
    rw [nonconst_shift (h ω) y]
  rw [e1, prob_shift P h hmeas hstat y (hS.inter hB)]
  rfl

/-- Proof of Theorem 1.5, first paragraph: since `h` is nonconstant and stationary, `h(e_i) ≠ h(0)`
with positive probability for some `i`; after exchanging the coordinates, reflecting `ℤ²` and
applying an affine map to `h`, we may suppose that, with probability `p > 0`, `-1 < h(0) < 0` and
`h(e₁) > 1`, that is, `0` is marked. -/
theorem theorem_1_5_normalization {Λ : ℝ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (c : Ω → Pt 2 → Fin 2 → ℝ) (h : Ω → Pt 2 → ℝ)
    (hmeas : ∀ x, Measurable fun ω => h ω x)
    (hstat : ∀ y : Pt 2, P.map (fun ω x => h ω (x + y)) = P.map h)
    (hch : ∀ᵐ ω ∂P, CondBounds Λ (c ω) ∧ CHarmonic (c ω) (h ω))
    (hnc : ∀ᵐ ω ∂P, ∃ x, h ω x ≠ h ω 0) :
    ∃ (c' : Ω → Pt 2 → Fin 2 → ℝ) (h' : Ω → Pt 2 → ℝ),
      (∀ x, Measurable fun ω => h' ω x) ∧
      (∀ y : Pt 2, P.map (fun ω x => h' ω (x + y)) = P.map h') ∧
      (∀ᵐ ω ∂P, CondBounds Λ (c' ω) ∧ CHarmonic (c' ω) (h' ω)) ∧
      (∀ᵐ ω ∂P, ∃ x, h' ω x ≠ h' ω 0) ∧ 0 < P {ω | IsMarked (h' ω) 0} := by
  -- exchange the coordinates and replace `h` by `-h` if needed
  obtain ⟨c₂, h₂, H₂, hup⟩ := exists_up (show Hyp Λ P c h from ⟨hmeas, hstat, hch, hnc⟩)
  -- a window `r - δ < h(0) < r`, `h(e₁) > r + δ` of positive probability
  obtain ⟨r, δ, hδ, hpos⟩ := exists_window P h₂ hup
  -- the affine map `h ↦ (h - r)/δ`
  obtain ⟨hm', hs', hch', hnc'⟩ := hyp_affine H₂ (inv_ne_zero hδ.ne') (-(δ⁻¹ * r))
  refine ⟨c₂, _, hm', hs', hch', hnc', hpos.trans_le (measure_mono fun ω hω => ?_)⟩
  obtain ⟨h1, h2, h3⟩ := hω
  have hδi : 0 < δ⁻¹ := inv_pos.2 hδ
  refine ⟨?_, ?_, ?_⟩
  · have : δ⁻¹ * (r - δ) < δ⁻¹ * h₂ ω 0 := mul_lt_mul_of_pos_left h1 hδi
    rw [mul_sub, inv_mul_cancel₀ hδ.ne'] at this
    linarith
  · have : δ⁻¹ * h₂ ω 0 < δ⁻¹ * r := mul_lt_mul_of_pos_left h2 hδi
    linarith
  · have : δ⁻¹ * (r + δ) < δ⁻¹ * h₂ ω e₁ := mul_lt_mul_of_pos_left h3 hδi
    rw [mul_add, inv_mul_cancel₀ hδ.ne'] at this
    simp only [zero_add]
    linarith

/-- Proof of Theorem 1.5: if `x` is marked, then `F_x` is the face to the left of the edge from `x`
to `x + e₁`, so `T_{x, x+e₁}` meets the vertical axis in a segment with upper endpoint `g(F_x)` and
length `a(x, x + e₁)(h(x + e₁) - h(x)) ≥ λ⁻¹`. By Lemma 5.2, these segments have disjoint
interiors, so the numbers `g(F_x)` with `x` marked differ pairwise by at least `λ⁻¹`. -/
theorem marked_separation {Λ : ℝ} (hΛ : 1 ≤ Λ) (c : Pt 2 → Fin 2 → ℝ) (hc : CondBounds Λ c)
    (h g : Pt 2 → ℝ) (hg : DualEq c h g) (hT : RectDisjoint h g) {x x' : Pt 2}
    (hx : IsMarked h x) (hx' : IsMarked h x') (hne : x ≠ x') : Λ⁻¹ ≤ |g x - g x'| := by
  have hΛpos : 0 < Λ⁻¹ := inv_pos.2 (by linarith)
  have hadj : ∀ z : Pt 2, ZAdj z (z + e₁) := fun z => ⟨0, Or.inl rfl⟩
  have hL : ∀ z : Pt 2, leftFace z (z + e₁) = z := fun z => by simp [leftFace]
  have hR : ∀ z : Pt 2, rightFace z (z + e₁) = z - e₂ := fun z => by simp [rightFace]
  -- by (5.1), `g(F_z) - g(z - e₂) = a(z, z + e₁)(h(z + e₁) - h(z)) > λ⁻¹` for marked `z`
  have hgap : ∀ z, IsMarked h z → Λ⁻¹ < g z - g (z - e₂) := by
    rintro z ⟨-, h2, h3⟩
    have := hg z (z + e₁) (hadj z)
    rw [hL, hR, show edgeCond c z (z + e₁) = c z 0 by simp [edgeCond]] at this
    rw [this]
    have hc0 := (hc z 0).1
    calc Λ⁻¹ = Λ⁻¹ * 1 := (mul_one _).symm
      _ < c z 0 * (h (z + e₁) - h z) :=
        mul_lt_mul' hc0 (by linarith) zero_le_one (hΛpos.trans_le hc0)
  -- `T_{z, z + e₁}` contains `(h(z), h(z + e₁)) × (g(z - e₂), g(F_z))` in its interior
  have hmem : ∀ z, IsMarked h z → ∀ u, g (z - e₂) < u → u < g z →
      ((0 : ℝ), u) ∈ interior (rect h g z (z + e₁)) := by
    rintro z ⟨-, h2, h3⟩ u hu1 hu2
    have hsub : Set.Ioo (h z) (h (z + e₁)) ×ˢ Set.Ioo (g (z - e₂)) (g z) ⊆
        rect h g z (z + e₁) := by
      rw [rect, hL, hR]
      exact Set.prod_mono (Set.Ioo_subset_Icc_self.trans Set.Icc_subset_uIcc)
        (Set.Ioo_subset_Icc_self.trans Set.Icc_subset_uIcc)
    exact interior_maximal hsub (isOpen_Ioo.prod isOpen_Ioo) ⟨⟨h2, by linarith⟩, hu1, hu2⟩
  have hedge : s(x, x + e₁) ≠ s(x', x' + e₁) := by
    rw [Ne, Sym2.eq_iff]
    rintro (⟨h1, -⟩ | ⟨h1, h2⟩)
    · exact hne h1
    · have := congrFun (h2.symm.trans (congrArg (· + e₁) h1)) 0
      simp [unitVec] at this
      omega
  by_contra hlt
  push Not at hlt
  obtain ⟨hl1, hl2⟩ := abs_lt.1 hlt
  have hgx := hgap x hx
  have hgx' := hgap x' hx'
  -- the point `(0, u)` with `u` just below `min(g(F_x), g(F_x'))` lies in both interiors
  have hM : max (g (x - e₂)) (g (x' - e₂)) < min (g x) (g x') :=
    max_lt (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith))
  obtain ⟨u, hu1, hu2⟩ := exists_between hM
  exact Set.disjoint_left.1 (hT x (x + e₁) x' (x' + e₁) (hadj x) (hadj x') hedge)
    (hmem x hx u ((le_max_left _ _).trans_lt hu1) (hu2.trans_le (min_le_left _ _)))
    (hmem x' hx' u ((le_max_right _ _).trans_lt hu1) (hu2.trans_le (min_le_right _ _)))

namespace Theorem15Aux

/-- `|Q_n| = (2n + 1)²`. -/
theorem card_cube2 (n : ℕ) : ((cube 2 n).card : ℝ) = (2 * n + 1) ^ 2 := by
  have : (cube 2 n).card = (2 * n + 1) ^ 2 := by
    simp only [cube, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    congr 1
    omega
  rw [this]
  push_cast
  ring

/-- By stationarity, `x` is marked with the probability that `0` is. -/
theorem prob_marked_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → Pt 2 → ℝ)
    (hmeas : ∀ x, Measurable fun ω => h ω x)
    (hstat : ∀ y : Pt 2, P.map (fun ω x => h ω (x + y)) = P.map h) (x : Pt 2) :
    P {ω | IsMarked (h ω) x} = P {ω | IsMarked (h ω) 0} := by
  have hS : MeasurableSet {f : Pt 2 → ℝ | IsMarked f 0} := by
    simp only [IsMarked, Set.setOf_and]
    exact (measurableSet_lt measurable_const (measurable_pi_apply _)).inter
      ((measurableSet_lt (measurable_pi_apply _) measurable_const).inter
        (measurableSet_lt measurable_const (measurable_pi_apply _)))
  have := prob_shift P h hmeas hstat x hS
  simp only [Set.mem_setOf_eq, IsMarked, zero_add, add_comm e₁ x] at this ⊢
  exact this

/-- The events `{x is marked}` are measurable. -/
theorem measurableSet_marked {Ω : Type*} [MeasurableSpace Ω] (h : Ω → Pt 2 → ℝ)
    (hmeas : ∀ x, Measurable fun ω => h ω x) (x : Pt 2) :
    MeasurableSet {ω | IsMarked (h ω) x} := by
  simp only [IsMarked, Set.setOf_and]
  exact (measurableSet_lt measurable_const (hmeas _)).inter
    ((measurableSet_lt (hmeas _) measurable_const).inter (measurableSet_lt measurable_const (hmeas _)))

open Classical in
/-- Step 1, the event: `m ≥ p|Q_n|/2` (with `m` the number of marked sites in `Q_n`) is measurable
and has probability at least `p/2`, since `E m = p|Q_n|` and `m ≤ |Q_n|`. -/
theorem step_1_event {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → Pt 2 → ℝ) (hmeas : ∀ x, Measurable fun ω => h ω x)
    (hstat : ∀ y : Pt 2, P.map (fun ω x => h ω (x + y)) = P.map h) {p : ℝ} (hp : 0 < p)
    (hpm : P {ω | IsMarked (h ω) 0} = ENNReal.ofReal p) (n : ℕ) :
    MeasurableSet {ω | p * ((cube 2 n).card : ℝ) / 2 ≤
        (((cube 2 n).filter fun x => IsMarked (h ω) x).card : ℝ)} ∧
      ENNReal.ofReal (p / 2) ≤ P {ω | p * ((cube 2 n).card : ℝ) / 2 ≤
        (((cube 2 n).filter fun x => IsMarked (h ω) x).card : ℝ)} := by
  set Q := cube 2 n
  set N : ℝ := (Q.card : ℝ)
  set A : Pt 2 → Set Ω := fun x => {ω | IsMarked (h ω) x}
  have hAm : ∀ x, MeasurableSet (A x) := measurableSet_marked h hmeas
  -- `m = Σ_{x ∈ Q_n} 1{x marked}`
  set mR : Ω → ℝ := fun ω => ∑ x ∈ Q, (A x).indicator 1 ω
  have hm : ∀ ω, (((Q.filter fun x => IsMarked (h ω) x).card : ℕ) : ℝ) = mR ω := fun ω => by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : IsMarked (h ω) x
    · rw [if_pos hx, Set.indicator_of_mem (show ω ∈ A x from hx)]
      simp
    · rw [if_neg hx, Set.indicator_of_notMem (show ω ∉ A x from hx)]
      simp
  have hint1 : ∀ x, Integrable ((A x).indicator (1 : Ω → ℝ)) P := fun x =>
    (integrable_const (1 : ℝ)).indicator (hAm x)
  have hmRi : Integrable mR P := integrable_finsetSum _ fun x _ => hint1 x
  set E := {ω | p * N / 2 ≤ (((Q.filter fun x => IsMarked (h ω) x).card : ℕ) : ℝ)}
  have hEeq : E = {ω | p * N / 2 ≤ mR ω} := by
    ext ω
    simp only [E, Set.mem_setOf_eq, hm]
  have hEm : MeasurableSet E := hEeq ▸ measurableSet_le measurable_const
    (Finset.measurable_sum _ fun x _ => measurable_one.indicator (hAm x))
  refine ⟨hEm, ?_⟩
  -- `E m = p|Q_n|` by stationarity
  have hp0 : P.real (A 0) = p := by
    simp only [measureReal_def, A, hpm, ENNReal.toReal_ofReal hp.le]
  have hint : ∫ ω, mR ω ∂P = N * p := by
    rw [integral_finsetSum _ fun x _ => hint1 x]
    simp only [integral_indicator_one (hAm _)]
    have : ∀ x, P.real (A x) = p := fun x => by
      rw [← hp0, measureReal_def, measureReal_def, prob_marked_eq P h hmeas hstat x]
    simp only [this, Finset.sum_const, nsmul_eq_mul, N]
  -- `m ≤ |Q_n| 1_E + p|Q_n|/2`
  have hle : ∀ ω, mR ω ≤ N * E.indicator 1 ω + p * N / 2 := fun ω => by
    by_cases hω : ω ∈ E
    · rw [Set.indicator_of_mem hω, Pi.one_apply, mul_one, ← hm]
      have : (((Q.filter fun x => IsMarked (h ω) x).card : ℕ) : ℝ) ≤ N := by
        show (((Q.filter fun x => IsMarked (h ω) x).card : ℕ) : ℝ) ≤ (Q.card : ℝ)
        exact_mod_cast Finset.card_filter_le Q _
      have : 0 ≤ p * N / 2 := by positivity
      linarith
    · rw [Set.indicator_of_notMem hω, mul_zero, zero_add, ← hm]
      exact (not_le.1 hω).le
  have hIE : Integrable (E.indicator (1 : Ω → ℝ)) P := (integrable_const (1 : ℝ)).indicator hEm
  have hint2 : ∫ ω, mR ω ∂P ≤ N * P.real E + p * N / 2 := by
    calc ∫ ω, mR ω ∂P ≤ ∫ ω, (N * E.indicator 1 ω + p * N / 2) ∂P :=
          integral_mono hmRi ((hIE.const_mul N).add (integrable_const _)) hle
      _ = N * P.real E + p * N / 2 := by
          rw [integral_add (hIE.const_mul N) (integrable_const _), integral_const_mul,
            integral_indicator_one hEm, integral_const]
          simp
  have hN : 0 < N := by
    simp only [N, Q, card_cube2]
    positivity
  have hPE : p / 2 ≤ P.real E := by
    have : N * (p / 2) ≤ N * P.real E := by linarith
    exact le_of_mul_le_mul_left this hN
  rwa [ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)]

/-- Membership in `markedIn`. -/
theorem mem_markedIn (h g : Pt 2 → ℝ) (n : ℕ) (B : Set (ℝ × ℝ)) (x : Pt 2) :
    x ∈ markedIn h g n B ↔ x ∈ cube 2 n ∧ IsMarked h x ∧ (h x, g x) ∈ B := by
  classical
  unfold markedIn
  exact Finset.mem_filter

open Classical in
/-- Step 1, the deterministic part: on the event `m ≥ p|Q_n|/2`, the shortest interval gives `s`
and `R`. -/
theorem step_1_det {Λ : ℝ} (hΛ : 1 ≤ Λ) {p : ℝ} (hp : 0 < p) {n : ℕ}
    (hn : 12 * Λ / p ≤ (n : ℝ)) (hn1 : 1 ≤ n) (h g : Pt 2 → ℝ)
    (hm : p * ((cube 2 n).card : ℝ) / 2 ≤ (((cube 2 n).filter fun x => IsMarked h x).card : ℝ))
    (hsep : ∀ x x', IsMarked h x → IsMarked h x' → x ≠ x' → Λ⁻¹ ≤ |g x - g x'|) :
    ∃ s R : ℝ, p / (12 * Λ) * (n : ℝ) ^ 2 ≤ R ∧
      p / (12 * Λ) * (n : ℝ) ^ 2 ≤ ((markedIn h g n (boxB s R)).card : ℝ) ∧
      p / (12 * Λ) * (n : ℝ) ^ 2 ≤ ((markedIn h g n (boxB s (2 * R))ᶜ).card : ℝ) := by
  set M := (cube 2 n).filter fun x => IsMarked h x
  have hΛ0 : 0 < Λ := by linarith
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hpn : 12 * Λ ≤ p * n := by
    rw [div_le_iff₀ hp] at hn
    linarith
  have hpn2 : 12 * Λ ≤ p * (n : ℝ) ^ 2 := by nlinarith
  -- `m ≥ p|Q_n|/2 ≥ 2pn²`
  have hmM : 2 * p * (n : ℝ) ^ 2 ≤ (M.card : ℝ) := by
    rw [card_cube2] at hm
    nlinarith
  have hsepM : ∀ x ∈ M, ∀ x' ∈ M, x ≠ x' → Λ⁻¹ ≤ |g x - g x'| := fun x hx x' hx' hne =>
    hsep x x' (Finset.mem_filter.1 hx).2 (Finset.mem_filter.1 hx').2 hne
  have hM6 : 6 < M.card := by
    have : (6 : ℝ) < M.card := by nlinarith
    exact_mod_cast this
  obtain ⟨s, R, hR, hin, hout⟩ := shortest_interval M g (inv_pos.2 hΛ0) hsepM hM6
  -- `R ≥ c₀n²` and `R ≥ 1`
  have hc₀R : p / (12 * Λ) * (n : ℝ) ^ 2 ≤ R := by
    have h1 : p * (n : ℝ) ^ 2 / 6 ≤ (M.card : ℝ) / 6 - 1 := by nlinarith
    have h2 : p * (n : ℝ) ^ 2 / 6 * Λ⁻¹ / 2 ≤ ((M.card : ℝ) / 6 - 1) * Λ⁻¹ / 2 := by
      have := inv_pos.2 hΛ0
      gcongr
    have : p / (12 * Λ) * (n : ℝ) ^ 2 = p * (n : ℝ) ^ 2 / 6 * Λ⁻¹ / 2 := by
      field_simp
      ring
    linarith
  have hR1 : 1 ≤ R := by
    refine le_trans ?_ hc₀R
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    linarith
  have hc₀ : p / (12 * Λ) * (n : ℝ) ^ 2 ≤ p * (n : ℝ) ^ 2 / 12 := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
  refine ⟨s, R, hc₀R, ?_, ?_⟩
  · -- `z_x ∈ B_R` when `g(F_x) ∈ [s - R, s + R]`, since `-1 < h(x) < 0` and `R ≥ 1`
    have hsub : M.filter (fun x => g x ∈ Set.Icc (s - R) (s + R)) ⊆ markedIn h g n (boxB s R) := by
      intro x hx
      obtain ⟨hxM, hgx⟩ := Finset.mem_filter.1 hx
      obtain ⟨hxQ, hmk⟩ := Finset.mem_filter.1 hxM
      refine Finset.mem_filter.2 ⟨hxQ, hmk, ?_⟩
      show (h x, g x) ∈ Set.Icc (-R) R ×ˢ Set.Icc (s - R) (s + R)
      exact Set.mk_mem_prod ⟨by linarith [hmk.1], by linarith [hmk.2.1]⟩ hgx
    have := Finset.card_le_card hsub
    have : ((M.filter fun x => g x ∈ Set.Icc (s - R) (s + R)).card : ℝ) ≤
        ((markedIn h g n (boxB s R)).card : ℝ) := by exact_mod_cast this
    linarith
  · have hsub : M.filter (fun x => g x ∉ Set.Icc (s - 2 * R) (s + 2 * R)) ⊆
        markedIn h g n (boxB s (2 * R))ᶜ := by
      intro x hx
      obtain ⟨hxM, hgx⟩ := Finset.mem_filter.1 hx
      obtain ⟨hxQ, hmk⟩ := Finset.mem_filter.1 hxM
      exact (mem_markedIn h g n _ x).2 ⟨hxQ, hmk, fun hb => hgx hb.2⟩
    have := Finset.card_le_card hsub
    have : ((M.filter fun x => g x ∉ Set.Icc (s - 2 * R) (s + 2 * R)).card : ℝ) ≤
        ((markedIn h g n (boxB s (2 * R))ᶜ).card : ℝ) := by exact_mod_cast this
    linarith

end Theorem15Aux

/-- **Theorem 1.5, Step 1.** For `λ ≥ 1` and `p > 0` there are `c₀ > 0` and `n₀` such that, if `h` is
stationary and `0` is marked with probability `p`, then for `n ≥ n₀` there is an event `E` of
probability at least `p/2` (the event `m ≥ p|Q_n|/2`, `m` the number of marked sites in `Q_n`) on
which, for every `g` whose values at marked sites are `λ⁻¹` apart, there are `s` and `R ≥ c₀n²` such
that at least `c₀n²` marked sites `x ∈ Q_n` have `z_x ∈ B_R`, and at least `c₀n²` have
`z_x ∉ B_{2R}`. -/
theorem theorem_1_5_step_1 {Λ : ℝ} (hΛ : 1 ≤ Λ) {p : ℝ} (hp : 0 < p) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ n₀ : ℕ, ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (h : Ω → Pt 2 → ℝ), (∀ x, Measurable fun ω => h ω x) →
      (∀ y : Pt 2, P.map (fun ω x => h ω (x + y)) = P.map h) →
      P {ω | IsMarked (h ω) 0} = ENNReal.ofReal p → ∀ n ≥ n₀,
      ∃ E : Set Ω, MeasurableSet E ∧ ENNReal.ofReal (p / 2) ≤ P E ∧ ∀ ω ∈ E, ∀ g : Pt 2 → ℝ,
        (∀ x x', IsMarked (h ω) x → IsMarked (h ω) x' → x ≠ x' → Λ⁻¹ ≤ |g x - g x'|) →
        ∃ s R : ℝ, c₀ * (n : ℝ) ^ 2 ≤ R ∧
          c₀ * (n : ℝ) ^ 2 ≤ ((markedIn (h ω) g n (boxB s R)).card : ℝ) ∧
          c₀ * (n : ℝ) ^ 2 ≤ ((markedIn (h ω) g n (boxB s (2 * R))ᶜ).card : ℝ) := by
  refine ⟨p / (12 * Λ), div_pos hp (by linarith), ⌈12 * Λ / p⌉₊ + 1, ?_⟩
  intro Ω _ P _ h hmeas hstat hpm n hn
  obtain ⟨hEm, hPE⟩ := step_1_event P h hmeas hstat hp hpm n
  refine ⟨_, hEm, hPE, fun ω hω g hsep => step_1_det hΛ hp ?_ (by omega) (h ω) g hω hsep⟩
  have h1 := Nat.le_ceil (12 * Λ / p)
  have h2 : ((⌈12 * Λ / p⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
  push_cast at h2
  linarith

namespace Theorem15Aux

/-- By stationarity, `P(|h(x + e_j) - h(x)| > √n) = P(|h(e_j) - h(0)| > √n)`. -/
theorem prob_incr_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → Pt 2 → ℝ)
    (hmeas : ∀ x, Measurable fun ω => h ω x)
    (hstat : ∀ y : Pt 2, P.map (fun ω x => h ω (x + y)) = P.map h) (t : ℝ) (x : Pt 2)
    (j : Fin 2) :
    P {ω | t < |h ω (x + unitVec j) - h ω x|} = P {ω | t < |h ω (unitVec j) - h ω 0|} := by
  have hS : MeasurableSet {f : Pt 2 → ℝ | t < |f (unitVec j) - f 0|} :=
    measurableSet_lt measurable_const (by fun_prop)
  have := prob_shift P h hmeas hstat x hS
  simp only [Set.mem_setOf_eq, zero_add, add_comm (unitVec j) x] at this
  exact this

/-- `P(|h(e_j) - h(0)| > √n) → 0` (continuity from above). -/
theorem tail_tendsto {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → Pt 2 → ℝ) (hmeas : ∀ x, Measurable fun ω => h ω x) (j : Fin 2) :
    Tendsto (fun n : ℕ => P {ω | Real.sqrt n < |h ω (unitVec j) - h ω 0|}) atTop (𝓝 0) := by
  set s : ℕ → Set Ω := fun n => {ω | Real.sqrt n < |h ω (unitVec j) - h ω 0|} with hs
  have hsm : ∀ n, MeasurableSet (s n) := fun n =>
    measurableSet_lt measurable_const ((hmeas _).sub (hmeas _)).abs
  have hanti : Antitone s := fun n m hnm ω hω =>
    lt_of_le_of_lt (Real.sqrt_le_sqrt (by exact_mod_cast hnm)) hω
  have hinter : ⋂ n, s n = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun ω hω => ?_
    obtain ⟨n, hn⟩ := exists_nat_ge (|h ω (unitVec j) - h ω 0| ^ 2)
    have hω' : Real.sqrt n < |h ω (unitVec j) - h ω 0| := Set.mem_iInter.1 hω n
    have : |h ω (unitVec j) - h ω 0| ≤ Real.sqrt n := by
      rw [← Real.sqrt_sq (abs_nonneg (h ω (unitVec j) - h ω 0))]
      exact Real.sqrt_le_sqrt hn
    exact absurd hω' (not_lt.2 this)
  have := tendsto_measure_iInter_atTop (μ := P) (fun n => (hsm n).nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  rwa [hinter, measure_empty] at this

/-- Markov's inequality for `b_n`: `P(b_n ≥ c₁n²) ≤ E b_n/(c₁n²) ≤ (25/c₁) Σ_j P(|h(e_j) - h(0)| > √n)`
for `n ≥ 1`. -/
theorem markov_bigIncr {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → Pt 2 → ℝ) (hmeas : ∀ x, Measurable fun ω => h ω x)
    (hstat : ∀ y : Pt 2, P.map (fun ω x => h ω (x + y)) = P.map h) {c₁ : ℝ} (hc₁ : 0 < c₁)
    (n : ℕ) (hn : 1 ≤ n) :
    P {ω | c₁ * (n : ℝ) ^ 2 ≤ (bigIncr (h ω) n : ℝ)} ≤
      ENNReal.ofReal (25 / c₁) * ∑ j : Fin 2, P {ω | Real.sqrt n < |h ω (unitVec j) - h ω 0|} := by
  classical
  set I := cube 2 (n + 1) ×ˢ (univ : Finset (Fin 2))
  set A : Pt 2 × Fin 2 → Set Ω := fun q => {ω | Real.sqrt n < |h ω (q.1 + unitVec q.2) - h ω q.1|}
  have hAm : ∀ q, MeasurableSet (A q) := fun q =>
    measurableSet_lt measurable_const ((hmeas _).sub (hmeas _)).abs
  set F : Ω → ENNReal := fun ω => ∑ q ∈ I, (A q).indicator 1 ω
  have hFm : Measurable F := Finset.measurable_sum _ fun q _ => measurable_one.indicator (hAm q)
  -- `b_n ≤ F`, the sum of the indicators of the edges with a large increment
  have hbF : ∀ ω, (bigIncr (h ω) n : ENNReal) ≤ F ω := fun ω => by
    simp only [bigIncr, Finset.card_filter, Nat.cast_sum, F]
    refine Finset.sum_le_sum fun q _ => ?_
    by_cases hq : q.1 + unitVec q.2 ∈ cube 2 (n + 1) ∧
        Real.sqrt n < |h ω (q.1 + unitVec q.2) - h ω q.1|
    · rw [if_pos hq, Set.indicator_of_mem (show ω ∈ A q from hq.2)]
      simp
    · rw [if_neg hq]
      simp
  -- `E b_n ≤ |Q_{n+1}| Σ_j P(|h(e_j) - h(0)| > √n)` by stationarity
  have hEF : ∫⁻ ω, F ω ∂P =
      ((cube 2 (n + 1)).card : ENNReal) *
        ∑ j : Fin 2, P {ω | Real.sqrt n < |h ω (unitVec j) - h ω 0|} := by
    rw [lintegral_finsetSum _ fun q _ => measurable_one.indicator (hAm q)]
    simp only [lintegral_indicator_one (hAm _)]
    rw [Finset.sum_product]
    simp only [A, prob_incr_eq P h hmeas hstat]
    rw [Finset.sum_const, nsmul_eq_mul]
  -- Markov's inequality
  set a := ENNReal.ofReal (c₁ * (n : ℝ) ^ 2)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have ha0 : a ≠ 0 := by
    simp only [a, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    positivity
  have hmk : a * P {ω | c₁ * (n : ℝ) ^ 2 ≤ (bigIncr (h ω) n : ℝ)} ≤ ∫⁻ ω, F ω ∂P := by
    refine (mul_le_mul_right (measure_mono fun ω hω => ?_) a).trans
      (mul_meas_ge_le_lintegral₀ hFm.aemeasurable a)
    simp only [Set.mem_setOf_eq] at hω ⊢
    exact (ENNReal.ofReal_le_ofReal hω).trans ((ENNReal.ofReal_natCast _).le.trans (hbF ω))
  -- `|Q_{n+1}| = (2n + 3)² ≤ 25 n² = a · 25/c₁`
  have hcard : ((cube 2 (n + 1)).card : ENNReal) ≤ a * ENNReal.ofReal (25 / c₁) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [card_cube2]
    have : c₁ * (n : ℝ) ^ 2 * (25 / c₁) = 25 * (n : ℝ) ^ 2 := by field_simp
    rw [this]
    push_cast
    nlinarith
  rw [← ENNReal.mul_le_mul_iff_right ha0 ENNReal.ofReal_ne_top, ← mul_assoc]
  exact (hmk.trans hEF.le).trans (mul_le_mul_left hcard _)

end Theorem15Aux

/-- **Theorem 1.5, Step 3.** By stationarity, `E b_n ≤ Cn² Σ_i P(|h(e_i) - h(0)| > √n)`, which is
`o(n²)`; so `P(b_n ≥ cn²) → 0` for every `c > 0`. -/
theorem theorem_1_5_step_3 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (h : Ω → Pt 2 → ℝ) (hmeas : ∀ x, Measurable fun ω => h ω x)
    (hstat : ∀ y : Pt 2, P.map (fun ω x => h ω (x + y)) = P.map h) {c₁ : ℝ} (hc₁ : 0 < c₁) :
    Tendsto (fun n : ℕ => P {ω | c₁ * (n : ℝ) ^ 2 ≤ (bigIncr (h ω) n : ℝ)}) atTop (𝓝 0) := by
  have hsum : Tendsto (fun n : ℕ => ∑ j : Fin 2, P {ω | Real.sqrt n < |h ω (unitVec j) - h ω 0|})
      atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (univ : Finset (Fin 2)) fun j _ => tail_tendsto P h hmeas j
  have hS := ENNReal.Tendsto.const_mul hsum (Or.inr (ENNReal.ofReal_ne_top (r := 25 / c₁)))
  rw [mul_zero] at hS
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hS
    (Eventually.of_forall fun n => zero_le) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact markov_bigIncr P h hmeas hstat hc₁ n hn

/-- Proof of Theorem 1.5: Steps 1–3 contradict each other when `h` is almost surely nonconstant and
`0` is marked with positive probability. -/
theorem theorem_1_5_contradiction {Λ : ℝ} (hΛ : 1 ≤ Λ) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (c : Ω → Pt 2 → Fin 2 → ℝ) (h : Ω → Pt 2 → ℝ)
    (hmeas : ∀ x, Measurable fun ω => h ω x)
    (hstat : ∀ y : Pt 2, P.map (fun ω x => h ω (x + y)) = P.map h)
    (hch : ∀ᵐ ω ∂P, CondBounds Λ (c ω) ∧ CHarmonic (c ω) (h ω))
    (hnc : ∀ᵐ ω ∂P, ∃ x, h ω x ≠ h ω 0) (hp : 0 < P {ω | IsMarked (h ω) 0}) : False := by
  classical
  set p : ℝ := (P {ω | IsMarked (h ω) 0}).toReal with hpdef
  have hp0 : 0 < p := ENNReal.toReal_pos hp.ne' (measure_ne_top _ _)
  have hpeq : P {ω | IsMarked (h ω) 0} = ENNReal.ofReal p := by
    rw [hpdef, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  -- the constants of Steps 1 and 2
  obtain ⟨c₀, hc₀, n₀, H1⟩ := theorem_1_5_step_1 hΛ hp0
  obtain ⟨c₁, hc₁, n₁, H2⟩ := theorem_1_5_step_2 hΛ hc₀
  -- a function `g` with (5.1) for every harmonic realization (Lemma 5.2)
  let G : Ω → Pt 2 → ℝ := fun ω =>
    if hω : CHarmonic (c ω) (h ω) then Classical.choose (lemma_5_2_dual (c ω) (h ω) hω) else 0
  have hG : ∀ ω, CHarmonic (c ω) (h ω) → DualEq (c ω) (h ω) (G ω) := fun ω hω => by
    simp only [G, dif_pos hω]
    exact Classical.choose_spec (lemma_5_2_dual (c ω) (h ω) hω)
  have hgood := lemma_5_2 hΛ P c h hmeas hstat hch hnc
  -- Steps 1 and 2: `P(b_n ≥ c₁ n²) ≥ p/2` for `n` large
  have hlow : ∀ n ≥ max n₀ n₁,
      ENNReal.ofReal (p / 2) ≤ P {ω | c₁ * (n : ℝ) ^ 2 ≤ (bigIncr (h ω) n : ℝ)} := by
    intro n hn
    obtain ⟨E, -, hE, hEprop⟩ := H1 P h hmeas hstat hpeq n (le_of_max_le_left hn)
    refine hE.trans (measure_mono_ae ?_)
    filter_upwards [hch, hgood] with ω hω hTω hωE
    have hgω := hG ω hω.2
    have hsep : ∀ x x', IsMarked (h ω) x → IsMarked (h ω) x' → x ≠ x' →
        Λ⁻¹ ≤ |G ω x - G ω x'| := fun x x' hx hx' hne =>
      marked_separation hΛ (c ω) hω.1 (h ω) (G ω) hgω (hTω _ hgω) hx hx' hne
    obtain ⟨s, R, hR, hin, hout⟩ := hEprop ω hωE (G ω) hsep
    exact H2 n (le_of_max_le_right hn) (c ω) (h ω) (G ω) hω.1 hgω (hTω _ hgω) s R hR hin hout
  -- Step 3: `P(b_n ≥ c₁ n²) → 0`
  have hT := theorem_1_5_step_3 P h hmeas hstat hc₁
  have hpos2 : (0 : ENNReal) < ENNReal.ofReal (p / 2) := ENNReal.ofReal_pos.2 (by linarith)
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_order.1 hT).2 _ hpos2)
  have h1 := hN (max N (max n₀ n₁)) (le_max_left _ _)
  have h2 := hlow (max N (max n₀ n₁)) (le_max_right _ _)
  exact absurd (lt_of_le_of_lt h2 h1) (lt_irrefl _)

set_option linter.unusedVariables false in
/-- **Theorem 1.5.** Let `λ ≥ 1`, and let `h` be a stationary random function on `ℤ²` that is almost
surely `a`-harmonic for some conductances `a` with `λ⁻¹ ≤ a ≤ λ` that depend measurably on the
randomness. Then almost surely `h(x) = h(0)` for every `x ∈ ℤ²`. -/
theorem theorem_1_5_a_rectangles {Λ : ℝ} (hΛ : 1 ≤ Λ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (c : Ω → Pt 2 → Fin 2 → ℝ) (hcm : ∀ x j, Measurable fun ω => c ω x j)
    (h : Ω → Pt 2 → ℝ) (hmeas : ∀ x, Measurable fun ω => h ω x)
    (hstat : ∀ y : Pt 2, P.map (fun ω x => h ω (x + y)) = P.map h)
    (hch : ∀ᵐ ω ∂P, CondBounds Λ (c ω) ∧ CHarmonic (c ω) (h ω)) :
    ∀ᵐ ω ∂P, ∀ x, h ω x = h ω 0 := by
  by_cases h0 : P {ω | ∃ x, h ω x ≠ h ω 0} = 0
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with ω hω x
    by_contra hx
    exact hω ⟨x, hx⟩
  · -- condition on the event that `h` is nonconstant
    obtain ⟨hprob, hstat', hch', hnc'⟩ :=
      theorem_1_5_reduction P c h hmeas hstat hch (pos_iff_ne_zero.2 h0)
    -- normalize so that `0` is marked with positive probability
    obtain ⟨c', h', hm', hs', hch'', hnc'', hp⟩ :=
      theorem_1_5_normalization _ c h hmeas hstat' hch' hnc'
    exact (theorem_1_5_contradiction hΛ _ c' h' hm' hs' hch'' hnc'' hp).elim

end StationaryHarmonic.Planarity
