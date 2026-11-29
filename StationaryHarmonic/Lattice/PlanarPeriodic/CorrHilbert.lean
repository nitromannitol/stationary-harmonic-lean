import StationaryHarmonic.Lattice.PlanarPeriodic.CorrSetup
import StationaryHarmonic.Homogenization.Correctors

/-!
# Harmonic coordinates on a periodic graph: the corrector in `L²`

The weighted space `L²(wmeas)` of stationary edge fields on the darts at the representatives
(`Dart0`), with weights the clamped conductances; the gradients of bounded stationary vertex
functions, and the corrector field `g^k = -P (e_k)`, `P` the projection onto their closure
(Armstrong–Kuusi, Proposition 1.14). Adapted from `Homogenization/Correctors.lean`, where the darts are `e₁, e₂`.
-/

noncomputable section

open Finset MeasureTheory Filter Topology

namespace StationaryHarmonic.Lattice.PlanarPeriodic.CorrAux

variable {V : Type} (G : PeriodicPlaneGraph V)

instance : MeasurableSpace (Dart0 G) := ⊤

instance : MeasurableSingletonClass (Dart0 G) := ⟨fun _ => trivial⟩

instance : DiscreteMeasurableSpace (Dart0 G) := ⟨fun _ => trivial⟩

/-- The clamped conductance of a dart at a representative. -/
def wt (Λ : ℝ) (d : Dart0 G) (a : Cond V) : ℝ := max Λ⁻¹ (min (a d.1.1 d.1.2) Λ)

theorem wt_ge (Λ : ℝ) (d : Dart0 G) (a : Cond V) : Λ⁻¹ ≤ wt G Λ d a := le_max_left _ _

theorem wt_le {Λ : ℝ} (hΛ : 1 ≤ Λ) (d : Dart0 G) (a : Cond V) : wt G Λ d a ≤ Λ := by
  unfold wt
  exact max_le ((inv_le_one_of_one_le₀ hΛ).trans hΛ) (min_le_right _ _)

theorem wt_pos {Λ : ℝ} (hΛ : 1 ≤ Λ) (d : Dart0 G) (a : Cond V) : 0 < wt G Λ d a :=
  lt_of_lt_of_le (inv_pos.2 (by linarith)) (wt_ge G Λ d a)

theorem wt_eq {Λ : ℝ} {a : Cond V} (h : GraphCondBounds G.graph Λ a) (d : Dart0 G) :
    wt G Λ d a = a d.1.1 d.1.2 := by
  have hd := ((mem_D0 G).1 d.2).2
  obtain ⟨-, h1, h2⟩ := h _ _ hd
  unfold wt; rw [min_eq_left h2, max_eq_right h1]

theorem measurable_wt (Λ : ℝ) (d : Dart0 G) : Measurable (wt G Λ d) :=
  measurable_const.max (((measurable_pi_apply _).comp (measurable_pi_apply _)).min
    measurable_const)

/-- The weight as a nonnegative real. -/
def wtN (Λ : ℝ) (d : Dart0 G) (a : Cond V) : NNReal := Real.toNNReal (wt G Λ d a)

theorem measurable_wtN (Λ : ℝ) (d : Dart0 G) : Measurable (wtN G Λ d) :=
  Measurable.real_toNNReal (measurable_wt G Λ d)

theorem coe_wtN {Λ : ℝ} (hΛ : 1 ≤ Λ) (d : Dart0 G) (a : Cond V) :
    (wtN G Λ d a : ℝ) = wt G Λ d a :=
  Real.coe_toNNReal _ (wt_pos G hΛ d a).le

/-- The weighted measure `Σ_d (w_d ν) ⊗ δ_d` on environments × darts. -/
def wmeas (Λ : ℝ) (ν : Measure (Cond V)) : Measure (Cond V × Dart0 G) :=
  ∑ d : Dart0 G, (ν.withDensity fun a => (wtN G Λ d a : ENNReal)).map fun a => (a, d)

theorem measurable_pairWith (d : Dart0 G) : Measurable fun a : Cond V => (a, d) :=
  measurable_id.prodMk measurable_const

instance isFiniteMeasure_wmeas (Λ : ℝ) (ν : Measure (Cond V)) [IsFiniteMeasure ν] :
    IsFiniteMeasure (wmeas G Λ ν) := by
  unfold wmeas
  refine ⟨?_⟩
  rw [Measure.coe_finsetSum, Finset.sum_apply]
  refine ENNReal.sum_lt_top.2 fun d _ => ?_
  rw [Measure.map_apply (measurable_pairWith G d) MeasurableSet.univ, Set.preimage_univ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  refine lt_of_le_of_lt (lintegral_mono (g := fun _ => ((Real.toNNReal (max Λ⁻¹ Λ)) : ENNReal))
    fun a => ?_) ?_
  · exact ENNReal.coe_le_coe.2 (Real.toNNReal_le_toNNReal
      (max_le_max le_rfl (min_le_right _ _)))
  · rw [lintegral_const]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top _ _)

theorem integrable_wmeas_iff {Λ : ℝ} (hΛ : 1 ≤ Λ) {ν : Measure (Cond V)}
    {F : Cond V × Dart0 G → ℝ} (hF : Measurable F) :
    Integrable F (wmeas G Λ ν) ↔ ∀ d, Integrable (fun a => wt G Λ d a * F (a, d)) ν := by
  unfold wmeas
  rw [integrable_finsetSum_measure]
  simp only [Finset.mem_univ, true_implies]
  refine forall_congr' fun d => ?_
  rw [integrable_map_measure hF.aestronglyMeasurable (measurable_pairWith G d).aemeasurable,
    integrable_withDensity_iff_integrable_smul (measurable_wtN G Λ d)]
  simp only [Function.comp_def, NNReal.smul_def, coe_wtN G hΛ, smul_eq_mul]

theorem integral_wmeas {Λ : ℝ} (hΛ : 1 ≤ Λ) {ν : Measure (Cond V)} {F : Cond V × Dart0 G → ℝ}
    (hF : Measurable F) (hi : Integrable F (wmeas G Λ ν)) :
    ∫ p, F p ∂(wmeas G Λ ν) = ∑ d, ∫ a, wt G Λ d a * F (a, d) ∂ν := by
  have hi' := hi
  unfold wmeas at hi' ⊢
  rw [integral_finsetSum_measure fun d _ => (integrable_finsetSum_measure.1 hi') d
    (Finset.mem_univ d)]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [integral_map (measurable_pairWith G d).aemeasurable hF.aestronglyMeasurable,
    integral_withDensity_eq_integral_smul (measurable_wtN G Λ d)]
  simp only [NNReal.smul_def, coe_wtN G hΛ, smul_eq_mul]

open Homogenization.Correctors (real_inner_L2 integrable_mul_L2 measurable_rep coeFn_eq_rep memLp_of_bdd)

/-- The inner product in the weighted space, computed with measurable representatives. -/
theorem inner_wmeas {Λ : ℝ} (hΛ : 1 ≤ Λ) {ν : Measure (Cond V)} (u v : Lp ℝ 2 (wmeas G Λ ν))
    {U W : Cond V × Dart0 G → ℝ} (hU : Measurable U) (hW : Measurable W)
    (hu : (u : Cond V × Dart0 G → ℝ) =ᵐ[wmeas G Λ ν] U)
    (hv : (v : Cond V × Dart0 G → ℝ) =ᵐ[wmeas G Λ ν] W) :
    inner ℝ u v = ∑ d, ∫ a, wt G Λ d a * (U (a, d) * W (a, d)) ∂ν := by
  have hcongr : (fun p => u p * v p) =ᵐ[wmeas G Λ ν] fun p => U p * W p := by
    filter_upwards [hu, hv] with p h1 h2; rw [h1, h2]
  rw [real_inner_L2, integral_congr_ae hcongr]
  exact integral_wmeas G hΛ (hU.mul hW) ((integrable_mul_L2 u v).congr hcongr)

/-- The components of an element of the weighted space are square integrable, with
`∫ U(·, d)² ≤ Λ ‖u‖²`. -/
theorem component_sq {Λ : ℝ} (hΛ : 1 ≤ Λ) {ν : Measure (Cond V)} (u : Lp ℝ 2 (wmeas G Λ ν))
    {U : Cond V × Dart0 G → ℝ} (hU : Measurable U)
    (hu : (u : Cond V × Dart0 G → ℝ) =ᵐ[wmeas G Λ ν] U) (d : Dart0 G) :
    Integrable (fun a => U (a, d) ^ 2) ν ∧ ∫ a, U (a, d) ^ 2 ∂ν ≤ Λ * ‖u‖ ^ 2 := by
  have hcongr : (fun p => u p * u p) =ᵐ[wmeas G Λ ν] fun p => U p * U p := by
    filter_upwards [hu] with p h1; rw [h1]
  have hint := (integrable_wmeas_iff G hΛ (hU.mul hU)).1 ((integrable_mul_L2 u u).congr hcongr)
  have hΛ0 : 0 < Λ := by linarith
  have hi : ∀ j, Integrable (fun a => U (a, j) ^ 2) ν := by
    intro j
    have := (hint j).bdd_mul (f := fun a => (wt G Λ j a)⁻¹) (c := Λ)
      ((measurable_wt G Λ j).inv.aestronglyMeasurable)
      (Eventually.of_forall fun a => by
        rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 (wt_pos G hΛ j a))]
        exact (inv_le_comm₀ hΛ0 (wt_pos G hΛ j a)).1 (wt_ge G Λ j a))
    refine this.congr (Eventually.of_forall fun a => ?_)
    simp only [Pi.mul_apply]
    field_simp [(wt_pos G hΛ j a).ne']
  refine ⟨hi d, ?_⟩
  have hnorm : ‖u‖ ^ 2 = ∑ j, ∫ a, wt G Λ j a * (U (a, j) * U (a, j)) ∂ν := by
    rw [← real_inner_self_eq_norm_sq, inner_wmeas G hΛ u u hU hU hu hu]
  have hle : ∫ a, U (a, d) ^ 2 ∂ν ≤ Λ * ∫ a, wt G Λ d a * (U (a, d) * U (a, d)) ∂ν := by
    rw [← integral_const_mul]
    refine integral_mono (hi d) ((hint d).const_mul Λ) fun a => ?_
    have h1 : 1 ≤ Λ * wt G Λ d a := by
      have := mul_le_mul_of_nonneg_left (wt_ge G Λ d a) hΛ0.le
      rwa [mul_inv_cancel₀ hΛ0.ne'] at this
    nlinarith [sq_nonneg (U (a, d))]
  have hsingle : ∫ a, wt G Λ d a * (U (a, d) * U (a, d)) ∂ν ≤
      ∑ j, ∫ a, wt G Λ j a * (U (a, j) * U (a, j)) ∂ν :=
    Finset.single_le_sum (f := fun j => ∫ a, wt G Λ j a * (U (a, j) * U (a, j)) ∂ν)
      (fun j _ => integral_nonneg fun a =>
        mul_nonneg (wt_pos G hΛ j a).le (mul_self_nonneg _)) (Finset.mem_univ d)
  rw [hnorm]
  exact hle.trans (mul_le_mul_of_nonneg_left hsingle hΛ0.le)

/-! ### Shifts, stationary vertex functions and their gradients -/

/-- The shift as a measurable equivalence. -/
def shiftE (z : Pt 2) : Cond V ≃ᵐ Cond V where
  toFun := shiftCond G z
  invFun := shiftCond G (-z)
  left_inv a := by simp [shiftCond_shiftCond]
  right_inv a := by simp [shiftCond_shiftCond]
  measurable_toFun := measurable_shiftCond G z
  measurable_invFun := measurable_shiftCond G (-z)

variable {G}

theorem mp_shift {ν : Measure (Cond V)} (hν : ∀ z, ν.map (shiftCond G z) = ν) (z : Pt 2) :
    MeasurePreserving (shiftCond G z) ν ν := ⟨measurable_shiftCond G z, hν z⟩

/-- The change of variables `∫ F(T_z a) H(T_w a) = ∫ F(a) H(T_{w - z} a)`. -/
theorem integral_shift_mul {ν : Measure (Cond V)} (hν : ∀ z, ν.map (shiftCond G z) = ν)
    (F H : Cond V → ℝ) (z w : Pt 2) :
    ∫ a, F (shiftCond G z a) * H (shiftCond G w a) ∂ν =
      ∫ a, F a * H (shiftCond G (w - z) a) ∂ν := by
  have hmp : MeasurePreserving (shiftE G (-z)) ν ν := mp_shift hν (-z)
  rw [← hmp.integral_comp' (fun a => F (shiftCond G z a) * H (shiftCond G w a))]
  simp only [shiftE, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, shiftCond_shiftCond, add_neg_cancel,
    shiftCond_zero, sub_eq_add_neg]

variable (G)

/-- Bounded measurable stationary vertex functions (one function of the environment per vertex;
only the representatives matter). -/
def IsBdd (ψ : V → Cond V → ℝ) : Prop := (∀ v, Measurable (ψ v)) ∧ ∃ C, ∀ v a, |ψ v a| ≤ C

/-- The value at `x` of the stationary vertex function `ψ` in the environment `a`. -/
def vAt (ψ : V → Cond V → ℝ) (a : Cond V) (x : V) : ℝ := ψ (rep G x) (shiftCond G (zc G x) a)

theorem vAt_shift (ψ : V → Cond V → ℝ) (z : Pt 2) (a : Cond V) (x : V) :
    vAt G ψ (shiftCond G z a) x = vAt G ψ a (G.shift z x) := by
  simp only [vAt, rep_shift, zc_shift, shiftCond_shiftCond, add_comm]

/-- The gradient of `ψ` on the darts at the representatives. -/
def gradF (ψ : V → Cond V → ℝ) (p : Cond V × Dart0 G) : ℝ :=
  vAt G ψ p.1 p.2.1.2 - vAt G ψ p.1 p.2.1.1

/-- The gradient field at any dart is the increment of the vertex function. -/
theorem fieldAt_gradF (ψ : V → Cond V → ℝ) (a : Cond V) {x y : V} (h : G.graph.Adj x y) :
    fieldAt G (gradF G ψ) a x y = vAt G ψ a y - vAt G ψ a x := by
  simp only [fieldAt, dif_pos h, gradF, dartRep, vAt_shift, shift_shift_neg, shift_zc]

theorem measurable_vAt {ψ : V → Cond V → ℝ} (hψ : ∀ v, Measurable (ψ v)) (x : V) :
    Measurable fun a => vAt G ψ a x :=
  (hψ _).comp (measurable_shiftCond G _)

theorem measurable_gradF {ψ : V → Cond V → ℝ} (hψ : ∀ v, Measurable (ψ v)) :
    Measurable (gradF G ψ) :=
  measurable_from_prod_countable_left fun d =>
    (measurable_vAt G hψ d.1.2).sub (measurable_vAt G hψ d.1.1)

theorem abs_gradF_le {ψ : V → Cond V → ℝ} {C : ℝ} (hC : ∀ v a, |ψ v a| ≤ C)
    (p : Cond V × Dart0 G) : |gradF G ψ p| ≤ 2 * C := by
  unfold gradF vAt
  refine (abs_sub _ _).trans ?_
  linarith [hC (rep G p.2.1.2) (shiftCond G (zc G p.2.1.2) p.1),
    hC (rep G p.2.1.1) (shiftCond G (zc G p.2.1.1) p.1)]

/-! ### The corrector field -/

/-- The gradients of bounded measurable stationary vertex functions. -/
def gradSub (Λ : ℝ) (ν : Measure (Cond V)) : Submodule ℝ (Lp ℝ 2 (wmeas G Λ ν)) where
  carrier := {u | ∃ ψ, IsBdd ψ ∧ (u : Cond V × Dart0 G → ℝ) =ᵐ[wmeas G Λ ν] gradF G ψ}
  zero_mem' := ⟨0, ⟨fun _ => measurable_const, 0, fun _ _ => by simp⟩, by
    filter_upwards [Lp.coeFn_zero ℝ 2 (wmeas G Λ ν)] with p hp
    rw [hp]; simp [gradF, vAt]⟩
  add_mem' := by
    rintro u v ⟨ψ, ⟨hψm, C, hC⟩, hu⟩ ⟨φ, ⟨hφm, D, hD⟩, hv⟩
    refine ⟨ψ + φ, ⟨fun w => (hψm w).add (hφm w), C + D, fun w a =>
      (abs_add_le _ _).trans (add_le_add (hC w a) (hD w a))⟩, ?_⟩
    filter_upwards [Lp.coeFn_add u v, hu, hv] with p h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3]; simp only [gradF, vAt, Pi.add_apply]; ring
  smul_mem' := by
    rintro c u ⟨ψ, ⟨hψm, C, hC⟩, hu⟩
    refine ⟨c • ψ, ⟨fun w => (hψm w).const_smul c, |c| * C, fun w a => by
      rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (hC w a) (abs_nonneg c)⟩, ?_⟩
    filter_upwards [Lp.coeFn_smul c u, hu] with p h1 h2
    rw [h1, Pi.smul_apply, h2]; simp only [gradF, vAt, Pi.smul_apply, smul_eq_mul]; ring

/-- The constant field `e_k`: the increment of the `k`-th coordinate of the positions. -/
def unitF (k : Fin 2) (p : Cond V × Dart0 G) : ℝ := G.pos p.2.1.2 k - G.pos p.2.1.1 k

theorem measurable_unitF (k : Fin 2) : Measurable (unitF G k) :=
  measurable_from_prod_countable_left fun _ => by simp only [unitF]; exact measurable_const

/-- A bound for the constant fields. -/
def unitB : ℝ := ∑ k : Fin 2, ∑ d : Dart0 G, |G.pos d.1.2 k - G.pos d.1.1 k|

theorem abs_unitF_le (k : Fin 2) (p : Cond V × Dart0 G) : |unitF G k p| ≤ unitB G := by
  unfold unitF unitB
  refine le_trans ?_ (Finset.single_le_sum (f := fun k => ∑ d : Dart0 G,
    |G.pos d.1.2 k - G.pos d.1.1 k|) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
    (Finset.mem_univ k))
  exact Finset.single_le_sum (f := fun d : Dart0 G => |G.pos d.1.2 k - G.pos d.1.1 k|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ p.2)

/-- `e_k` in the weighted space. -/
def unitL (Λ : ℝ) (ν : Measure (Cond V)) [IsFiniteMeasure ν] (k : Fin 2) :
    Lp ℝ 2 (wmeas G Λ ν) :=
  (memLp_of_bdd (measurable_unitF G k) (abs_unitF_le G k)).toLp _

/-- The corrector field `g^k = -P_V e_k`, `V` the closure of the gradients
(Armstrong–Kuusi, Proposition 1.14). -/
def corrL (Λ : ℝ) (ν : Measure (Cond V)) [IsFiniteMeasure ν] (k : Fin 2) :
    Lp ℝ 2 (wmeas G Λ ν) :=
  -((gradSub G Λ ν).topologicalClosure.starProjection (unitL G Λ ν k))

variable {G} {Λ : ℝ} {ν : Measure (Cond V)} [IsFiniteMeasure ν]

theorem corrL_mem (k : Fin 2) : corrL G Λ ν k ∈ (gradSub G Λ ν).topologicalClosure := by
  unfold corrL
  refine Submodule.neg_mem _ ?_
  rw [Submodule.starProjection_apply]
  exact Submodule.coe_mem _

theorem corrL_orth (k : Fin 2) {u : Lp ℝ 2 (wmeas G Λ ν)}
    (hu : u ∈ (gradSub G Λ ν).topologicalClosure) :
    inner ℝ (unitL G Λ ν k + corrL G Λ ν k) u = 0 := by
  refine Submodule.inner_left_of_mem_orthogonal hu ?_
  rw [corrL, ← sub_eq_add_neg]
  exact Submodule.sub_starProjection_mem_orthogonal _

variable (Λ ν) in
/-- The gradient of a bounded measurable stationary vertex function, in the weighted space. -/
def gradL {ψ : V → Cond V → ℝ} (hψ : IsBdd ψ) : Lp ℝ 2 (wmeas G Λ ν) :=
  (memLp_of_bdd (measurable_gradF G hψ.1) (abs_gradF_le G hψ.2.choose_spec)).toLp _

theorem gradL_mem {ψ : V → Cond V → ℝ} (hψ : IsBdd ψ) : gradL Λ ν hψ ∈ gradSub G Λ ν :=
  ⟨ψ, hψ, MemLp.coeFn_toLp _⟩

variable (Λ ν) in
/-- The components of the corrector field (a measurable representative). -/
def cg (k : Fin 2) (p : Cond V × Dart0 G) : ℝ := Homogenization.Correctors.rep (corrL G Λ ν k) p

theorem measurable_cg (k : Fin 2) : Measurable (cg Λ ν k : Cond V × Dart0 G → ℝ) :=
  measurable_rep _

omit [IsFiniteMeasure ν] in
/-- Almost everywhere for the weighted measure means almost everywhere for `ν` on each dart. -/
theorem ae_of_wmeas (hΛ : 1 ≤ Λ) {Q : Cond V × Dart0 G → Prop}
    (h : ∀ᵐ p ∂(wmeas G Λ ν), Q p) (d : Dart0 G) : ∀ᵐ a ∂ν, Q (a, d) := by
  unfold wmeas at h
  rw [ae_finsetSum_measure_iff] at h
  have h1 := ae_of_ae_map (measurable_pairWith G d).aemeasurable (h d (Finset.mem_univ d))
  rw [ae_withDensity_iff ((measurable_wtN G Λ d).coe_nnreal_ennreal)] at h1
  filter_upwards [h1] with a ha
  refine ha ?_
  simp only [ne_eq, ENNReal.coe_eq_zero]
  rw [← NNReal.coe_eq_zero, coe_wtN G hΛ]
  exact (wt_pos G hΛ d a).ne'

/-- **The corrector field is an almost everywhere limit of gradients.** -/
theorem corr_ae_limit (k : Fin 2) : ∃ ψ : ℕ → V → Cond V → ℝ, (∀ n, IsBdd (ψ n)) ∧
    ∀ᵐ p ∂(wmeas G Λ ν), Tendsto (fun n => gradF G (ψ n) p) atTop (𝓝 (cg Λ ν k p)) := by
  have hmem := corrL_mem (G := G) (Λ := Λ) (ν := ν) k
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, mem_closure_iff_seq_limit] at hmem
  obtain ⟨u, hu, hlim⟩ := hmem
  have hu' : ∀ n, ∃ ψ, IsBdd ψ ∧ (u n : Cond V × Dart0 G → ℝ) =ᵐ[wmeas G Λ ν] gradF G ψ :=
    fun n => hu n
  choose ψ hψ hue using hu'
  obtain ⟨ns, -, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  refine ⟨fun n => ψ (ns n), fun n => hψ _, ?_⟩
  have hall : ∀ᵐ p ∂(wmeas G Λ ν), ∀ n, (u n : Cond V × Dart0 G → ℝ) p = gradF G (ψ n) p :=
    ae_all_iff.2 hue
  filter_upwards [hae, hall, coeFn_eq_rep (corrL G Λ ν k)] with p h1 h2 h3
  simp only [h2] at h1
  rw [h3] at h1
  exact h1

/-- Almost every environment sees the corrector as a limit of gradients at all its translates. -/
theorem corr_ae_limit_shift (hΛ : 1 ≤ Λ) (hν : ∀ z, ν.map (shiftCond G z) = ν) (k : Fin 2) :
    ∃ ψ : ℕ → V → Cond V → ℝ, (∀ n, IsBdd (ψ n)) ∧ ∀ᵐ a ∂ν, ∀ z : Pt 2, ∀ d : Dart0 G,
      Tendsto (fun n => gradF G (ψ n) (shiftCond G z a, d)) atTop
        (𝓝 (cg Λ ν k (shiftCond G z a, d))) := by
  obtain ⟨ψ, hψ, hae⟩ := corr_ae_limit (G := G) (Λ := Λ) (ν := ν) k
  refine ⟨ψ, hψ, ?_⟩
  rw [ae_all_iff]; intro z
  rw [ae_all_iff]; intro d
  exact (mp_shift hν z).quasiMeasurePreserving.ae (ae_of_wmeas hΛ hae d)

/-- The corrector field is approximated by gradients of bounded functions, component by
component. -/
theorem corrL_approx (hΛ : 1 ≤ Λ) (k : Fin 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ, IsBdd ψ ∧ ∀ d : Dart0 G,
      Integrable (fun a => (cg Λ ν k (a, d) - gradF G ψ (a, d)) ^ 2) ν ∧
      ∫ a, (cg Λ ν k (a, d) - gradF G ψ (a, d)) ^ 2 ∂ν ≤ Λ * ε ^ 2 := by
  have hmem := corrL_mem (G := G) (Λ := Λ) (ν := ν) k
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff] at hmem
  obtain ⟨u, ⟨ψ, hψ, hu⟩, hdist⟩ := hmem ε hε
  refine ⟨ψ, hψ, fun d => ?_⟩
  have hU : Measurable fun p => cg Λ ν k p - gradF G ψ p :=
    (measurable_cg k).sub (measurable_gradF G hψ.1)
  have hae : ((corrL G Λ ν k - u : Lp ℝ 2 (wmeas G Λ ν)) : Cond V × Dart0 G → ℝ)
      =ᵐ[wmeas G Λ ν] fun p => cg Λ ν k p - gradF G ψ p := by
    filter_upwards [Lp.coeFn_sub (corrL G Λ ν k) u, coeFn_eq_rep (corrL G Λ ν k), hu]
      with p h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]; rfl
  obtain ⟨h1, h2⟩ := component_sq G hΛ _ hU hae d
  refine ⟨h1, h2.trans ?_⟩
  have : ‖corrL G Λ ν k - u‖ ^ 2 ≤ ε ^ 2 := by
    rw [← dist_eq_norm]
    exact pow_le_pow_left₀ dist_nonneg hdist.le 2
  exact mul_le_mul_of_nonneg_left this (by linarith)

/-! ### Sums along walks -/

variable (G) in
/-- The sum of a stationary edge field along a walk. -/
def wsum (F : Cond V × Dart0 G → ℝ) (a : Cond V) {x y : V} (p : G.graph.Walk x y) : ℝ :=
  (p.darts.map fun d => fieldAt G F a d.fst d.snd).sum

theorem wsum_nil (F : Cond V × Dart0 G → ℝ) (a : Cond V) (x : V) :
    wsum G F a (SimpleGraph.Walk.nil : G.graph.Walk x x) = 0 := by
  simp [wsum]

theorem wsum_cons (F : Cond V × Dart0 G → ℝ) (a : Cond V) {x y z : V} (h : G.graph.Adj x y)
    (p : G.graph.Walk y z) : wsum G F a (SimpleGraph.Walk.cons h p) = fieldAt G F a x y + wsum G F a p := by
  simp [wsum]

theorem wsum_grad (ψ : V → Cond V → ℝ) (a : Cond V) {x y : V} (p : G.graph.Walk x y) :
    wsum G (gradF G ψ) a p = vAt G ψ a y - vAt G ψ a x := by
  induction p with
  | nil => rw [wsum_nil, sub_self]
  | cons h p ih => rw [wsum_cons, ih, fieldAt_gradF G ψ a h]; ring

theorem tendsto_wsum {F : ℕ → Cond V × Dart0 G → ℝ} {F' : Cond V × Dart0 G → ℝ} {a : Cond V}
    (h : ∀ z d, Tendsto (fun n => F n (shiftCond G z a, d)) atTop (𝓝 (F' (shiftCond G z a, d))))
    {x y : V} (p : G.graph.Walk x y) :
    Tendsto (fun n => wsum G (F n) a p) atTop (𝓝 (wsum G F' a p)) := by
  induction p with
  | nil => simp only [wsum_nil]; exact tendsto_const_nhds
  | cons hxy p ih =>
    simp only [wsum_cons]
    refine Tendsto.add ?_ ih
    simp only [fieldAt, dif_pos hxy]
    exact h _ _

/-- **The corrector field sums to zero around closed walks**, almost surely. -/
theorem corr_cycle (hΛ : 1 ≤ Λ) (hν : ∀ z, ν.map (shiftCond G z) = ν) (k : Fin 2) :
    ∀ᵐ a ∂ν, ∀ x (p : G.graph.Walk x x), wsum G (cg Λ ν k) a p = 0 := by
  obtain ⟨ψ, -, hae⟩ := corr_ae_limit_shift hΛ hν k
  filter_upwards [hae] with a ha x p
  have h1 := tendsto_wsum ha p
  simp only [wsum_grad, sub_self] at h1
  exact tendsto_nhds_unique h1 tendsto_const_nhds

/-! ### The divergence equation -/

section Div

variable {Λ : ℝ} {ν : Measure (Cond V)} [IsProbabilityMeasure ν]

theorem integrable_cg (hΛ : 1 ≤ Λ) (k : Fin 2) (d : Dart0 G) :
    Integrable (fun a => cg Λ ν k (a, d)) ν := by
  have h := (component_sq G hΛ _ (measurable_rep _) (coeFn_eq_rep (corrL G Λ ν k)) d).1
  have hm : MemLp (fun a => cg Λ ν k (a, d)) 2 ν :=
    (memLp_two_iff_integrable_sq ((measurable_cg k).comp (measurable_pairWith G d)).aestronglyMeasurable).2 h
  exact hm.integrable one_le_two

variable (Λ ν) in
/-- The flux `w_d (e_k + g^k)` of the harmonic coordinate `k` along the dart `d`. -/
def flux (k : Fin 2) (d : Dart0 G) (a : Cond V) : ℝ :=
  wt G Λ d a * (unitF G k (a, d) + cg Λ ν k (a, d))

theorem measurable_flux (k : Fin 2) (d : Dart0 G) : Measurable (flux Λ ν k d) :=
  (measurable_wt G Λ d).mul (((measurable_unitF G k).comp (measurable_pairWith G d)).add
    ((measurable_cg k).comp (measurable_pairWith G d)))

theorem integrable_flux (hΛ : 1 ≤ Λ) (k : Fin 2) (d : Dart0 G) : Integrable (flux Λ ν k d) ν := by
  have h1 : Integrable (fun a => unitF G k (a, d) + cg Λ ν k (a, d)) ν := by
    refine Integrable.add ?_ (integrable_cg hΛ k d)
    exact Integrable.of_bound ((measurable_unitF G k).comp
      (measurable_pairWith G d)).aestronglyMeasurable (unitB G)
      (Eventually.of_forall fun a => by rw [Real.norm_eq_abs]; exact abs_unitF_le G k _)
  exact h1.bdd_mul (measurable_wt G Λ d).aestronglyMeasurable (Eventually.of_forall fun a => by
    rw [Real.norm_eq_abs, abs_of_pos (wt_pos G hΛ d a)]; exact wt_le G hΛ d a)

omit [IsProbabilityMeasure ν] in
theorem integrable_comp_shift (hν : ∀ z, ν.map (shiftCond G z) = ν) {F : Cond V → ℝ}
    (hF : Integrable F ν) (z : Pt 2) : Integrable (fun a => F (shiftCond G z a)) ν :=
  Homogenization.Correctors.integrable_comp_mp (T := shiftCond G z) (mp_shift hν z) hF

omit [IsProbabilityMeasure ν] in
theorem integrable_mul_bdd {F : Cond V → ℝ} (hF : Integrable F ν) {φ : Cond V → ℝ}
    (hφ : Measurable φ) {C : ℝ} (hC : ∀ a, |φ a| ≤ C) (z : Pt 2) :
    Integrable (fun a => F a * φ (shiftCond G z a)) ν := by
  have := hF.bdd_mul (f := fun a => φ (shiftCond G z a)) (c := C)
    (hφ.comp (measurable_shiftCond G z)).aestronglyMeasurable
    (Eventually.of_forall fun a => by rw [Real.norm_eq_abs]; exact hC _)
  simpa [mul_comm] using this

omit [IsProbabilityMeasure ν] in
/-- A function orthogonal to all bounded functions vanishes almost everywhere. -/
theorem ae_zero_of_test {D : Cond V → ℝ} (hD : Integrable D ν)
    (h : ∀ φ : Cond V → ℝ, Measurable φ → (∃ C, ∀ a, |φ a| ≤ C) → ∫ a, D a * φ a ∂ν = 0) :
    ∀ᵐ a ∂ν, D a = 0 := by
  have := hD.ae_eq_zero_of_forall_setIntegral_eq_zero fun s hs _ => by
    have h1 := h (s.indicator 1) (measurable_one.indicator hs)
      ⟨1, fun a => by by_cases ha : a ∈ s <;> simp [Set.indicator, ha]⟩
    rw [← integral_indicator hs]
    refine Eq.trans ?_ h1
    refine integral_congr_ae (Eventually.of_forall fun a => ?_)
    by_cases ha : a ∈ s <;> simp [Set.indicator, ha]
  filter_upwards [this] with a ha
  exact ha

theorem coeFn_unitL_add (k : Fin 2) :
    ((unitL G Λ ν k + corrL G Λ ν k : Lp ℝ 2 (wmeas G Λ ν)) : Cond V × Dart0 G → ℝ)
      =ᵐ[wmeas G Λ ν] fun p => unitF G k p + cg Λ ν k p := by
  have h2 : (unitL G Λ ν k : Cond V × Dart0 G → ℝ) =ᵐ[wmeas G Λ ν] unitF G k :=
    MemLp.coeFn_toLp _
  filter_upwards [Lp.coeFn_add (unitL G Λ ν k) (corrL G Λ ν k), h2,
    coeFn_eq_rep (corrL G Λ ν k)] with p h1 h2 h3
  rw [h1, Pi.add_apply, h2, h3]; rfl

theorem coeFn_gradL {ψ : V → Cond V → ℝ} (hψ : IsBdd ψ) :
    (gradL Λ ν hψ : Cond V × Dart0 G → ℝ) =ᵐ[wmeas G Λ ν] gradF G ψ := MemLp.coeFn_toLp _

open Classical in
variable (G Λ ν) in
/-- The weak divergence at the representative `r`: incoming minus outgoing fluxes. -/
def divF (k : Fin 2) (r : V) (a : Cond V) : ℝ :=
  ∑ d : Dart0 G, ((if rep G d.1.2 = r then flux Λ ν k d (shiftCond G (-(zc G d.1.2)) a) else 0) -
    (if d.1.1 = r then flux Λ ν k d a else 0))

theorem integrable_divF (hΛ : 1 ≤ Λ) (hν : ∀ z, ν.map (shiftCond G z) = ν) (k : Fin 2)
    (r : V) : Integrable (divF G Λ ν k r) ν := by
  classical
  have hd : ∀ d : Dart0 G, Integrable (fun a =>
      (if rep G d.1.2 = r then flux Λ ν k d (shiftCond G (-(zc G d.1.2)) a) else 0) -
        (if d.1.1 = r then flux Λ ν k d a else 0)) ν := by
    intro d
    refine Integrable.sub ?_ ?_
    · split_ifs
      · exact integrable_comp_shift hν (integrable_flux hΛ k d) _
      · exact integrable_zero _ _ _
    · split_ifs
      · exact integrable_flux hΛ k d
      · exact integrable_zero _ _ _
  have := integrable_finsetSum (μ := ν) (Finset.univ : Finset (Dart0 G)) fun d _ => hd d
  unfold divF
  exact this

/-- The weak divergence equation tested against a bounded function. -/
theorem div_test (hΛ : 1 ≤ Λ) (hν : ∀ z, ν.map (shiftCond G z) = ν) (k : Fin 2) {r : V}
    {φ : Cond V → ℝ} (hφ : Measurable φ) {C : ℝ} (hC : ∀ a, |φ a| ≤ C) :
    ∫ a, divF G Λ ν k r a * φ a ∂ν = 0 := by
  classical
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC fun _ _ => 0)
  set ψ : V → Cond V → ℝ := fun v a => if v = r then φ a else 0
  have hψ : IsBdd ψ := ⟨fun v => by
      by_cases h : v = r
      · simp only [ψ, h, if_true]; exact hφ
      · simp only [ψ, h, if_false]; exact measurable_const,
    C, fun v a => by
      by_cases h : v = r
      · simp only [ψ, h, if_true]; exact hC a
      · simp only [ψ, h, if_false, abs_zero]; exact hC0⟩
  have hinner := corrL_orth (G := G) (Λ := Λ) (ν := ν) k
    (Submodule.le_topologicalClosure _ (gradL_mem (Λ := Λ) (ν := ν) hψ))
  rw [inner_wmeas G hΛ _ _ ((measurable_unitF G k).add (measurable_cg k))
    (measurable_gradF G hψ.1) (coeFn_unitL_add k) (coeFn_gradL hψ)] at hinner
  have hgrad : ∀ a (d : Dart0 G), gradF G ψ (a, d) =
      (if rep G d.1.2 = r then φ (shiftCond G (zc G d.1.2) a) else 0) -
        (if d.1.1 = r then φ a else 0) := by
    intro a d
    have hd1 := ((mem_D0 G).1 d.2).1
    simp only [gradF, vAt, ψ, rep_of_mem_R₀ G hd1, zc_of_mem_R₀ G hd1, shiftCond_zero]
  have hterm : ∀ d : Dart0 G,
      ∫ a, wt G Λ d a * ((unitF G k (a, d) + cg Λ ν k (a, d)) * gradF G ψ (a, d)) ∂ν =
      ∫ a, ((if rep G d.1.2 = r then flux Λ ν k d (shiftCond G (-(zc G d.1.2)) a) else 0) -
        (if d.1.1 = r then flux Λ ν k d a else 0)) * φ a ∂ν := by
    intro d
    have hF := integrable_flux (ν := ν) hΛ k d
    have hcv : ∫ a, flux Λ ν k d a * φ (shiftCond G (zc G d.1.2) a) ∂ν =
        ∫ a, flux Λ ν k d (shiftCond G (-(zc G d.1.2)) a) * φ a ∂ν := by
      have := integral_shift_mul hν (flux Λ ν k d) φ (-(zc G d.1.2)) 0
      simp only [shiftCond_zero, zero_sub, neg_neg] at this
      exact this.symm
    have e : ∀ a, wt G Λ d a * ((unitF G k (a, d) + cg Λ ν k (a, d)) * gradF G ψ (a, d)) =
        (if rep G d.1.2 = r then flux Λ ν k d a * φ (shiftCond G (zc G d.1.2) a) else 0) -
          (if d.1.1 = r then flux Λ ν k d a * φ a else 0) := by
      intro a; rw [hgrad]; simp only [flux]; split_ifs <;> ring
    rw [integral_congr_ae (Eventually.of_forall e)]
    have i1 := integrable_mul_bdd (G := G) hF hφ hC (zc G d.1.2)
    have i2 := integrable_mul_bdd (G := G) hF hφ hC 0
    simp only [shiftCond_zero] at i2
    have i3 := integrable_mul_bdd (G := G) (integrable_comp_shift hν hF (-(zc G d.1.2))) hφ hC 0
    simp only [shiftCond_zero] at i3
    by_cases h1 : rep G d.1.2 = r <;> by_cases h2 : d.1.1 = r <;>
      simp only [h1, h2, if_true, if_false, sub_zero, zero_sub, zero_mul, sub_mul,
        integral_neg, integral_zero]
    · rw [integral_sub i1 i2, integral_sub i3 i2, hcv]
    · exact hcv
    · simp only [neg_mul, integral_neg]
  simp only [Pi.add_apply] at hinner
  rw [Finset.sum_congr rfl fun d _ => hterm d] at hinner
  refine Eq.trans ?_ hinner
  rw [← integral_finsetSum]
  · congr 1; funext a; rw [divF, Finset.sum_mul]
  · intro d _
    have hF := integrable_flux (ν := ν) hΛ k d
    have hA : Integrable (fun a => (if rep G d.1.2 = r then
        flux Λ ν k d (shiftCond G (-(zc G d.1.2)) a) else 0) * φ a) ν := by
      by_cases h1 : rep G d.1.2 = r
      · simp only [h1, if_true]
        simpa using integrable_mul_bdd (G := G) (integrable_comp_shift hν hF _) hφ hC 0
      · simp only [h1, if_false, zero_mul]; exact integrable_zero _ _ _
    have hB : Integrable (fun a => (if d.1.1 = r then flux Λ ν k d a else 0) * φ a) ν := by
      by_cases h2 : d.1.1 = r
      · simp only [h2, if_true]
        simpa using integrable_mul_bdd (G := G) hF hφ hC 0
      · simp only [h2, if_false, zero_mul]; exact integrable_zero _ _ _
    exact (hA.sub hB).congr (Eventually.of_forall fun a => by simp only [Pi.sub_apply]; ring)

/-- **The divergence equation** holds almost everywhere at every representative. -/
theorem div_ae (hΛ : 1 ≤ Λ) (hν : ∀ z, ν.map (shiftCond G z) = ν) (k : Fin 2) (r : V) :
    ∀ᵐ a ∂ν, divF G Λ ν k r a = 0 :=
  ae_zero_of_test (integrable_divF hΛ hν k r) fun _ hφ ⟨_, hC⟩ => div_test hΛ hν k hφ hC

end Div

end StationaryHarmonic.Lattice.PlanarPeriodic.CorrAux
