import StationaryHarmonic.Lattice.PlanarPeriodic.CorrMax

/-!
# Harmonic coordinates on a periodic graph: `L²` sublinearity

Along the lattice orbit of the representative `r₀ = rep o`, the corrector is the path sum of its
sums along two fixed walks from `r₀` to `τ_{e_i} r₀`; these are approximated in `L²` by gradients,
so `ZAux.sublin_main` (Homogenization's maximal-inequality argument) applies.
-/

noncomputable section

open Finset MeasureTheory Filter Topology

namespace StationaryHarmonic.Lattice.PlanarPeriodic.CorrAux

open ZAux StationaryHarmonic.Homogenization
open StationaryHarmonic.Homogenization.Correctors (pathInt)

variable {V : Type} {G : PeriodicPlaneGraph V}

variable (G) in
/-- The action of `ℤ²` on the environments of `G`. -/
abbrev zact : ZAct (Cond V) :=
  ⟨shiftCond G, fun y z a => shiftCond_shiftCond G y z a, fun a => shiftCond_zero G a,
    measurable_shiftCond G⟩

/-- The corrector sums along walks are differences of the corrector, on cycle-free
environments. -/
theorem wsum_eq_chi {F : Cond V × Dart0 G → ℝ} {a : Cond V} (hc : Cyc F a) (o : V) {u v : V}
    (p : G.graph.Walk u v) :
    wsum G F a p = wsum G F a (walkFrom G o v) - wsum G F a (walkFrom G o u) := by
  have h := wsum_indep hc (walkFrom G o v) ((walkFrom G o u).append p)
  rw [wsum_append] at h
  linarith

variable (G) in
/-- A fixed walk from `rep o` to its translate by `e_i`. -/
def axisWalk (o : V) (i : Fin 2) : G.graph.Walk (rep G o) (G.shift (unitVec i) (rep G o)) :=
  walkFrom G _ _

variable {Λ : ℝ} {ν : Measure (Cond V)} [IsProbabilityMeasure ν]

variable (G Λ ν) in
/-- The component functions: the corrector sums along the axis walks. -/
def compF (k : Fin 2) (o : V) (i : Fin 2) (a : Cond V) : ℝ :=
  wsum G (cg Λ ν k) a (axisWalk G o i)

/-- The path sum of the component functions is the corrector along the orbit of `rep o`. -/
theorem pathInt_compF (k : Fin 2) (o : V) {a : Cond V}
    (hc : ∀ z, Cyc (cg (G := G) Λ ν k) (shiftCond G z a)) (x : Pt 2) :
    pathInt (fun y i => compF G Λ ν k o i (shiftCond G y a)) x =
      wsum G (cg Λ ν k) a (walkFrom G o (G.shift x (rep G o))) -
        wsum G (cg Λ ν k) a (walkFrom G o (rep G o)) := by
  have hc0 := hc 0
  rw [shiftCond_zero] at hc0
  set H : Pt 2 → ℝ := fun y => wsum G (cg Λ ν k) a (walkFrom G o (G.shift y (rep G o)))
  have hF : ∀ y i, compF G Λ ν k o i (shiftCond G y a) = H (y + unitVec i) - H y := by
    intro y i
    simp only [compF, H]
    rw [← wsum_map, wsum_eq_chi hc0 o]
    have e1 : (shiftHom G y) (G.shift (unitVec i) (rep G o)) = G.shift (y + unitVec i) (rep G o) :=
      (G.shift_add _ _ _).symm
    have e2 : (shiftHom G y) (rep G o) = G.shift y (rep G o) := rfl
    rw [e1, e2]
  have hfun : (fun y i => compF G Λ ν k o i (shiftCond G y a)) =
      fun y i => H (y + unitVec i) - H y := by funext y i; exact hF y i
  rw [hfun, Homogenization.Correctors.pathInt_grad H x]
  simp only [H]
  rw [G.shift_zero]

theorem fieldAt_sub (F H : Cond V × Dart0 G → ℝ) (a : Cond V) (x y : V) :
    fieldAt G (fun p => F p - H p) a x y = fieldAt G F a x y - fieldAt G H a x y := by
  unfold fieldAt; split_ifs <;> simp

theorem wsum_sub (F H : Cond V × Dart0 G → ℝ) (a : Cond V) {x y : V} (p : G.graph.Walk x y) :
    wsum G (fun p => F p - H p) a p = wsum G F a p - wsum G H a p := by
  induction p with
  | nil => simp [wsum_nil]
  | cons h p ih => rw [wsum_cons, wsum_cons, wsum_cons, ih, fieldAt_sub]; ring

variable (G) in
/-- The sum of the squares of a field along a walk. -/
def wsq (F : Cond V × Dart0 G → ℝ) (a : Cond V) {x y : V} (p : G.graph.Walk x y) : ℝ :=
  (p.darts.map fun d => fieldAt G F a d.fst d.snd ^ 2).sum

theorem wsq_nonneg (F : Cond V × Dart0 G → ℝ) (a : Cond V) {x y : V} (p : G.graph.Walk x y) :
    0 ≤ wsq G F a p :=
  List.sum_nonneg fun _ h => by
    obtain ⟨d, -, rfl⟩ := List.mem_map.1 h; exact sq_nonneg _

/-- Cauchy–Schwarz along a walk. -/
theorem wsum_sq_le (F : Cond V × Dart0 G → ℝ) (a : Cond V) {x y : V} (p : G.graph.Walk x y) :
    wsum G F a p ^ 2 ≤ p.length * wsq G F a p := by
  induction p with
  | nil => simp [wsum, wsq]
  | @cons u v w h p ih =>
    have e1 : wsum G F a (SimpleGraph.Walk.cons h p) = fieldAt G F a u v + wsum G F a p :=
      wsum_cons F a h p
    have e2 : wsq G F a (SimpleGraph.Walk.cons h p) = fieldAt G F a u v ^ 2 + wsq G F a p := by
      simp [wsq]
    rw [e1, e2, SimpleGraph.Walk.length_cons]
    push_cast
    set f := fieldAt G F a u v
    set S := wsum G F a p
    set Q := wsq G F a p
    have hQ : 0 ≤ Q := wsq_nonneg F a p
    set L : ℝ := (p.length : ℝ)
    have hL : 0 ≤ L := Nat.cast_nonneg _
    rcases hL.lt_or_eq with hL0 | hL0
    · have key : L * ((L + 1) * (f ^ 2 + Q) - (f + S) ^ 2) ≥ 0 := by
        nlinarith [sq_nonneg (L * f - S), mul_le_mul_of_nonneg_left ih (by linarith : (0:ℝ) ≤ L + 1)]
      have := (mul_nonneg_iff_of_pos_left hL0).1 key
      linarith
    · rw [← hL0] at ih ⊢
      have : S = 0 := by nlinarith [sq_nonneg S]
      rw [this]; nlinarith [sq_nonneg f]

omit [IsProbabilityMeasure ν] in
/-- The square of a field at a dart is integrable, with the bound of its components. -/
theorem fieldAt_sq (hν : ∀ z, ν.map (shiftCond G z) = ν) {D : Cond V × Dart0 G → ℝ}
    (hi : ∀ d, Integrable (fun a => D (a, d) ^ 2) ν) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ d, ∫ a, D (a, d) ^ 2 ∂ν ≤ B) (x y : V) :
    Integrable (fun a => fieldAt G D a x y ^ 2) ν ∧ ∫ a, fieldAt G D a x y ^ 2 ∂ν ≤ B := by
  by_cases h : G.graph.Adj x y
  · simp only [fieldAt, dif_pos h]
    set d : Dart0 G := ⟨dartRep G x y, dartRep_mem G h⟩
    have hmp : MeasurePreserving (shiftE G (zc G x)) ν ν := mp_shift hν (zc G x)
    refine ⟨integrable_comp_shift hν (hi d) _, ?_⟩
    have := hmp.integral_comp' (fun a => D (a, d) ^ 2)
    refine le_trans (le_of_eq ?_) (hB d)
    exact this
  · simp only [fieldAt, dif_neg h]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero]
    exact ⟨integrable_zero _ _ _, hB0⟩

omit [IsProbabilityMeasure ν] in
theorem wsq_int (hν : ∀ z, ν.map (shiftCond G z) = ν) {D : Cond V × Dart0 G → ℝ}
    (hi : ∀ d, Integrable (fun a => D (a, d) ^ 2) ν) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ d, ∫ a, D (a, d) ^ 2 ∂ν ≤ B) {x y : V} (p : G.graph.Walk x y) :
    Integrable (fun a => wsq G D a p) ν ∧ ∫ a, wsq G D a p ∂ν ≤ p.length * B := by
  induction p with
  | nil => simp [wsq]
  | @cons u v w h p ih =>
    obtain ⟨h1, h2⟩ := fieldAt_sq hν hi hB0 hB u v
    have e : (fun a => wsq G D a (SimpleGraph.Walk.cons h p)) =
        fun a => fieldAt G D a u v ^ 2 + wsq G D a p := by
      funext a; simp [wsq]
    rw [e, integral_add h1 ih.1, SimpleGraph.Walk.length_cons]
    refine ⟨h1.add ih.1, ?_⟩
    push_cast; linarith [ih.2]

/-- The gradient of a vertex function along an axis walk. -/
theorem wsum_grad_axis (ψ : V → Cond V → ℝ) (o : V) (i : Fin 2) (a : Cond V) :
    wsum G (gradF G ψ) a (axisWalk G o i) =
      ψ (rep G o) (shiftCond G (unitVec i) a) - ψ (rep G o) a := by
  rw [wsum_grad]
  simp only [vAt, rep_shift, rep_rep, zc_shift, zc_rep, add_zero, shiftCond_zero]

/-- **The component functions are approximated by gradients of bounded functions.** -/
theorem compF_approx (hΛ : 1 ≤ Λ) (hν : ∀ z, ν.map (shiftCond G z) = ν) (k : Fin 2) (o : V)
    {δ : ℝ} (hδ : 0 < δ) : ∃ φ : Cond V → ℝ, (Measurable φ ∧ ∃ C, ∀ a, |φ a| ≤ C) ∧
      ∀ i, Integrable (fun a => (compF G Λ ν k o i a -
        (φ (shiftCond G (unitVec i) a) - φ a)) ^ 2) ν ∧
      ∫ a, (compF G Λ ν k o i a - (φ (shiftCond G (unitVec i) a) - φ a)) ^ 2 ∂ν ≤ δ := by
  have hΛ0 : 0 < Λ := by linarith
  set M : ℝ := ((axisWalk G o 0).length : ℝ) + ((axisWalk G o 1).length : ℝ) + 1
  have hM : 0 < M := by positivity
  set ε := Real.sqrt (δ / (Λ * M ^ 2))
  have hε : 0 < ε := Real.sqrt_pos.2 (by positivity)
  obtain ⟨ψ, hψ, happ⟩ := corrL_approx (G := G) (ν := ν) hΛ k hε
  refine ⟨ψ (rep G o), ⟨hψ.1 _, hψ.2.choose, fun a => hψ.2.choose_spec _ a⟩, fun i => ?_⟩
  set D : Cond V × Dart0 G → ℝ := fun p => cg Λ ν k p - gradF G ψ p
  have hDm : Measurable D := (measurable_cg k).sub (measurable_gradF G hψ.1)
  have hid : ∀ a, compF G Λ ν k o i a - (ψ (rep G o) (shiftCond G (unitVec i) a) -
      ψ (rep G o) a) = wsum G D a (axisWalk G o i) := by
    intro a
    rw [wsum_sub, wsum_grad_axis]; rfl
  simp only [hid]
  have hB0 : 0 ≤ Λ * ε ^ 2 := by positivity
  obtain ⟨hint, hle⟩ := wsq_int (D := D) hν (fun d => (happ d).1) hB0 (fun d => (happ d).2)
    (axisWalk G o i)
  set L : ℝ := ((axisWalk G o i).length : ℝ)
  have hL : L ≤ M := by
    have h0 : (0 : ℝ) ≤ (axisWalk G o 0).length := Nat.cast_nonneg _
    have h1 : (0 : ℝ) ≤ (axisWalk G o 1).length := Nat.cast_nonneg _
    fin_cases i <;> simp [L, M] <;> linarith
  have hL0 : 0 ≤ L := Nat.cast_nonneg _
  have hpt : ∀ a, wsum G D a (axisWalk G o i) ^ 2 ≤ L * wsq G D a (axisWalk G o i) :=
    fun a => wsum_sq_le D a _
  have hmeas : Measurable fun a => wsum G D a (axisWalk G o i) ^ 2 :=
    (measurable_wsum hDm _).pow_const 2
  have hint2 : Integrable (fun a => wsum G D a (axisWalk G o i) ^ 2) ν :=
    (hint.const_mul L).mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun a => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt a)
  refine ⟨hint2, ?_⟩
  calc ∫ a, wsum G D a (axisWalk G o i) ^ 2 ∂ν
      ≤ ∫ a, L * wsq G D a (axisWalk G o i) ∂ν := integral_mono hint2 (hint.const_mul L) hpt
    _ = L * ∫ a, wsq G D a (axisWalk G o i) ∂ν := integral_const_mul _ _
    _ ≤ L * (L * (Λ * ε ^ 2)) := mul_le_mul_of_nonneg_left hle hL0
    _ ≤ M * (M * (Λ * ε ^ 2)) := by gcongr
    _ = δ := by
        have : ε ^ 2 = δ / (Λ * M ^ 2) := Real.sq_sqrt (by positivity)
        rw [this]; field_simp

variable (G Λ ν) in
/-- The corrector `χ(x) = Σ_{o → x} g^k` of an environment. -/
def chi (k : Fin 2) (o : V) (a : Cond V) (x : V) : ℝ := wsum G (cg Λ ν k) a (walkFrom G o x)

/-- **`L²` sublinearity along the orbit of `rep o`.** -/
theorem rms_orbit (hΛ : 1 ≤ Λ) (hν : ∀ z, ν.map (shiftCond G z) = ν) (k : Fin 2) (o : V) :
    ∀ᵐ a ∂ν, Tendsto (fun n : ℕ => ((cube 2 (2 * n)).card : ℝ)⁻¹ *
      (∑ x ∈ cube 2 (2 * n), (chi G Λ ν k o a (G.shift x (rep G o)) -
        chi G Λ ν k o a (rep G o)) ^ 2) / (n : ℝ) ^ 2) atTop (𝓝 0) := by
  letI : ZAct (Cond V) := zact G
  have hmain := ZAux.sublin_main (ν := ν) hν (G := fun i => compF G Λ ν k o i)
    (fun i => measurable_wsum (measurable_cg k) _) fun δ hδ => by
      obtain ⟨φ, hφ, h⟩ := compF_approx hΛ hν k o hδ
      exact ⟨φ, hφ, h⟩
  filter_upwards [hmain, good_ae (G := G) hΛ hν] with a ha hgood
  refine ha.congr fun n => ?_
  simp only [ZAux.Vavg]
  congr 2
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  exact pathInt_compF k o (fun z => (hgood k z).1) x

end StationaryHarmonic.Lattice.PlanarPeriodic.CorrAux
