import StationaryHarmonic.Lattice.Nonplanar.Meas

/-!
# Formalization, second extension: the random construction

The 2-adic phases `U ∈ ℤ_[2]²` with the Haar measure,
the null event `U_f ∈ ℤ`, joint stationarity, measurability, and the assembly of the glued pair
`(c, h)`.

| Lean | Statement |
| --- | --- |
| `construction` | the construction of the jointly stationary pair by 2-adic gluing |
-/

noncomputable section

open Finset MeasureTheory

namespace StationaryHarmonic.Lattice.NonplanarAux

namespace GlueData

/-! ### The constants of the gluing -/

section OfStrips

variable {T : Finset (Pt 2)} (nn : Fin 2 → Pt 2) (sd : (f : Fin 2) → StripData T (nn f) (nn (f + 1)))

/-- The lower bound for the exponents. -/
def oKlo : ℤ := ∑ f : Fin 2, |(sd f).lam * dot (nn (f + 1)) (sd f).τ + (sd f).K|

/-- The upper bound for the exponents. -/
def oLhi : ℤ := ∑ f : Fin 2, |(sd f).lam + (sd f).K|

/-- The bound for the exponent differences. -/
def oC : ℤ := ∑ f : Fin 2, |2 * (sd f).lam * dot (nn (f + 1)) (sd (f + 1)).v₁ + 2 * (sd f).K|

/-- The smallest level. -/
def oN : ℕ := ∑ f : Fin 2, ((sd f).W + 3 * dot (nn f) (sd f).v₁).natAbs

/-- The base `B = 4 |T| + 4`. -/
def oB : ℕ := 4 * T.card + 4

/-- `B^C`. -/
def oBC : ℝ := ((oB (T := T) : ℕ) : ℝ) ^ oC nn sd

/-- The quantity that `B^M` must exceed. -/
def oX : ℝ := 2 * ((T.card : ℝ) + 1) * (1 + 2 * (2 * T.card * (1 + oBC nn sd) + 1)) * oBC nn sd

lemma oB_gt_one : (1 : ℝ) < (oB (T := T) : ℕ) := by
  unfold oB; push_cast; have : (0 : ℝ) ≤ T.card := Nat.cast_nonneg _; linarith

/-- `B^m > X`. -/
def om : ℕ := Classical.choose (pow_unbounded_of_one_lt (oX nn sd) (oB_gt_one (T := T)))

lemma om_spec : oX nn sd < ((oB (T := T) : ℕ) : ℝ) ^ om nn sd :=
  Classical.choose_spec (pow_unbounded_of_one_lt (oX nn sd) (oB_gt_one (T := T)))

/-- The amplitude gap. -/
def oM : ℤ := 2 + (om nn sd : ℤ)

/-- The glued data with the constants above. -/
def ofStrips : GlueData T where
  nn := nn
  sd := sd
  N := oN nn sd
  B := oB (T := T)
  E := oLhi nn sd + oM nn sd + oKlo nn sd + 1
  η := 1 / (16 * ((T.card : ℝ) + 1) * oBC nn sd ^ 2)
  Klo := oKlo nn sd
  Lhi := oLhi nn sd
  C := oC nn sd
  M := oM nn sd

lemma le_sum_abs (F : Fin 2 → ℤ) (f : Fin 2) : F f ≤ ∑ f' : Fin 2, |F f'| :=
  le_trans (le_abs_self _)
    (Finset.single_le_sum (f := fun f' => |F f'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ f))

/-- **The constants satisfy the hypotheses of the gluing.** -/
theorem ofStrips_hyp (hsymm : ∀ v ∈ T, -v ∈ T) (hzero : (0 : Pt 2) ∉ T) :
    (ofStrips nn sd).Hyp := by
  have hB1 := oB_gt_one (T := T)
  have hBC : 0 < oBC nn sd := by unfold oBC; exact zpow_pos (by linarith) _
  refine ⟨hsymm, hzero, fun f => ?_, fun f => ?_, fun f => ?_, fun f => ?_, ?_, le_rfl, ?_, ?_, ?_, ?_,
    ?_⟩
  · show (sd f).W + 3 * dot (nn f) (sd f).v₁ ≤ 2 ^ oN nn sd
    have h1 : (((sd f).W + 3 * dot (nn f) (sd f).v₁).natAbs : ℕ) ≤ oN nn sd :=
      Finset.single_le_sum (f := fun f' => ((sd f').W + 3 * dot (nn f') (sd f').v₁).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ f)
    have h2 := Nat.lt_two_pow_self (n := oN nn sd)
    have h3 : (sd f).W + 3 * dot (nn f) (sd f).v₁ ≤
        (((sd f).W + 3 * dot (nn f) (sd f).v₁).natAbs : ℤ) := Int.le_natAbs
    have h4 : ((oN nn sd : ℕ) : ℤ) < ((2 ^ oN nn sd : ℕ) : ℤ) := by exact_mod_cast h2
    push_cast at h4
    have h5 : (((sd f).W + 3 * dot (nn f) (sd f).v₁).natAbs : ℤ) ≤ (oN nn sd : ℤ) := by
      exact_mod_cast h1
    linarith
  · exact le_sum_abs (fun f => (sd f).lam * dot (nn (f + 1)) (sd f).τ + (sd f).K) f
  · exact le_sum_abs (fun f => (sd f).lam + (sd f).K) f
  · exact le_sum_abs (fun f => 2 * (sd f).lam * dot (nn (f + 1)) (sd (f + 1)).v₁ + 2 * (sd f).K) f
  · show (2 : ℤ) ≤ 2 + (om nn sd : ℤ); omega
  · show 4 ≤ 4 * T.card + 4; omega
  · show 4 * (T.card : ℝ) + 4 ≤ ((4 * T.card + 4 : ℕ) : ℝ); push_cast; exact le_rfl
  · show 0 < 1 / (16 * ((T.card : ℝ) + 1) * oBC nn sd ^ 2); positivity
  · show 1 / (16 * ((T.card : ℝ) + 1) * oBC nn sd ^ 2) *
      (16 * ((T.card : ℝ) + 1) * oBC nn sd ^ 2) ≤ 1
    rw [one_div_mul_cancel (by positivity)]
  · show oX nn sd ≤ ((oB (T := T) : ℕ) : ℝ) ^ (2 + (om nn sd : ℤ))
    have h1 := om_spec nn sd
    rw [zpow_add₀ (by linarith), zpow_natCast, zpow_ofNat]
    have : (1 : ℝ) ≤ ((oB (T := T) : ℕ) : ℝ) ^ 2 := one_le_pow₀ hB1.le
    have : (0 : ℝ) ≤ ((oB (T := T) : ℕ) : ℝ) ^ om nn sd := by positivity
    nlinarith

end OfStrips

end GlueData

/-! ### The random phase -/

/-- The two strip families of the construction. -/
def sdPair {T : Finset (Pt 2)} {n₀ n₁ : Pt 2} (sd₀ : StripData T n₀ n₁) (sd₁ : StripData T n₁ n₀) :
    (f : Fin 2) → StripData T (![n₀, n₁] f) (![n₀, n₁] (f + 1)) := fun f =>
  match f with
  | 0 => sd₀
  | 1 => sd₁

/-- The Haar probability measure on the phases. -/
def PP : Measure Ph := Measure.pi fun _ : Fin 2 => Homogenization.haar2

instance : IsProbabilityMeasure PP := by unfold PP; infer_instance

/-- Almost surely no coordinate of the phase is an integer. -/
lemma ae_phGood : ∀ᵐ U ∂PP, PhGood U := by
  rw [ae_iff]
  have : {U : Ph | ¬ PhGood U} = ⋃ f : Fin 2, ⋃ k : ℤ, Function.eval f ⁻¹' {(k : ℤ_[2])} := by
    ext U; simp only [PhGood, NotInt, Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_preimage,
      Function.eval, Set.mem_singleton_iff, not_forall, not_not]
  rw [this]
  refine measure_iUnion_null fun f => measure_iUnion_null fun k => ?_
  exact Measure.pi_eval_preimage_null _ (measure_singleton _)

namespace GlueData

variable {T : Finset (Pt 2)} (g : GlueData T)

/-- The phase measure is invariant under the translations. -/
lemma PP_shift (z : Pt 2) : PP.map (fun U => U + g.nu z) = PP := by
  have := measurePreserving_pi (fun _ : Fin 2 => Homogenization.haar2) (fun _ => Homogenization.haar2)
    (f := fun f a => a + g.nu z f)
    (fun f => ⟨(continuous_add_const _).measurable, Homogenization.haar2_add_int (dot (g.nn f) z)⟩)
  exact this.map_eq

open Classical in
/-- The conductances: the corrected ones on the good phases, `1` otherwise. -/
def cR (U : Ph) (x y : Pt 2) : ℝ := if PhGood U then g.condU U x y else 1

open Classical in
/-- The function: the glued one on the good phases, `0` otherwise. -/
def hR (U : Ph) (x : Pt 2) : ℝ := if PhGood U then g.hU U x else 0

open Classical in
lemma cR_shift (U : Ph) (z : Pt 2) :
    (fun x y => g.cR U (x + z) (y + z)) = g.cR (U + g.nu z) := by
  funext x y; unfold cR; simp only [g.phGood_shift_iff, g.condU_shift]

open Classical in
lemma hR_shift (U : Ph) (z : Pt 2) : shiftF z (g.hR U) = g.hR (U + g.nu z) := by
  funext x; unfold shiftF hR; simp only [g.phGood_shift_iff, g.hU_shift]

lemma cR_good {U : Ph} (hU : PhGood U) : g.cR U = g.condU U := by
  funext x y; simp [cR, hU]

lemma hR_good {U : Ph} (hU : PhGood U) : g.hR U = g.hU U := by
  funext x; simp [hR, hU]

variable {g}

lemma Hyp.measurable_cR (hg : g.Hyp) (x y : Pt 2) : Measurable fun U => g.cR U x y := by
  classical
  exact Measurable.ite measurableSet_phGood (hg.measurable_condU x y) measurable_const

lemma measurable_hR (x : Pt 2) : Measurable fun U => g.hR U x := by
  classical
  exact Measurable.ite measurableSet_phGood (measurable_hU x) measurable_const

lemma Hyp.measurable_pair (hg : g.Hyp) : Measurable fun U => (g.cR U, g.hR U) :=
  (measurable_pi_lambda _ fun x => measurable_pi_lambda _ fun y => hg.measurable_cR x y).prodMk
    (measurable_pi_lambda _ fun x => measurable_hR x)

/-- **Joint stationarity.** -/
theorem Hyp.stationary (hg : g.Hyp) (z : Pt 2) :
    PP.map (fun U => ((fun x y => g.cR U (x + z) (y + z)), shiftF z (g.hR U))) =
      PP.map (fun U => (g.cR U, g.hR U)) := by
  have e : (fun U => ((fun x y => g.cR U (x + z) (y + z)), shiftF z (g.hR U))) =
      (fun U => (g.cR U, g.hR U)) ∘ (fun U => U + g.nu z) := by
    funext U; simp only [Function.comp, cR_shift, hR_shift]
  rw [e, ← Measure.map_map hg.measurable_pair (g.measurable_add_nu z), PP_shift]

/-- Harmonicity on the good phases. -/
theorem Hyp.harmonic (hg : g.Hyp) {U : Ph} (hU : PhGood U) (x : Pt 2) :
    ∑ s ∈ T, g.cR U x (x + s) * (g.hR U (x + s) - g.hR U x) = 0 := by
  rw [g.cR_good hU, g.hR_good hU]
  exact (hg.corrHyp hU).cCorr_harmonic x

/-- There is an active site. -/
lemma Hyp.exists_act (hg : g.Hyp) (U : Ph) : ∃ x, g.actU U x := by
  set k : ℤ := g.H 0 - res g.N (U 0 + (g.H 0 : ℤ_[2])) with hk
  have hH := g.H_nonneg hg.symm 0
  have hN := hg.hN 0
  have hW := g.W_pos 0
  have hpos : g.pos 0 (g.ph U (k • (g.sd 0).σ)) = 0 := by
    unfold pos ph
    have e1 : (U + g.nu (k • (g.sd 0).σ)) 0 + (g.H 0 : ℤ_[2]) =
        (U 0 + (g.H 0 : ℤ_[2])) + (k : ℤ_[2]) := by
      rw [g.nu_apply, dot_smul, (g.sd 0).hσ, mul_one]; ring
    have e2 : res g.N (U 0 + (g.H 0 : ℤ_[2])) + k = g.H 0 := by rw [hk]; ring
    rw [e1, res_add_int, e2, Int.emod_eq_of_lt hH (by linarith), sub_self]
  have hs : g.inS 0 (g.ph U (k • (g.sd 0).σ)) := by
    unfold inS; rw [hpos]; exact ⟨le_rfl, hW⟩
  exact ⟨k • (g.sd 0).σ, hg.act_of_inC (g.inC_of_inS hs hH)⟩

/-- Nonconstancy on the good phases. -/
theorem Hyp.nonconst (hg : g.Hyp) {U : Ph} (hU : PhGood U) : ∃ x, g.hR U x ≠ g.hR U 0 := by
  rw [g.hR_good hU]
  obtain ⟨x, hx⟩ := hg.exists_act U
  have hne := (hg.corrHyp hU).par_ne x hx
  by_cases h0 : g.hU U x = g.hU U 0
  · exact ⟨g.parU U x, by rw [← h0]; exact hne⟩
  · exact ⟨x, h0⟩

variable (g) in
/-- The ellipticity constant. -/
def Lam : ℝ := max g.lamc (max g.η⁻¹ g.kint⁻¹)

lemma Hyp.one_lt_Lam (hg : g.Hyp) : 1 < g.Lam := by
  have h1 := hg.card_two
  have h2 := hg.BC_one
  have : 1 < g.lamc := by unfold lamc; nlinarith
  exact lt_of_lt_of_le this (le_max_left _ _)

/-- **The conductances are symmetric with values in `[Λ⁻¹, Λ]`.** -/
theorem Hyp.cR_bounds (hg : g.Hyp) (U : Ph) (x y : Pt 2) :
    g.cR U x y = g.cR U y x ∧ g.Lam⁻¹ ≤ g.cR U x y ∧ g.cR U x y ≤ g.Lam := by
  have hL := hg.one_lt_Lam
  by_cases hU : PhGood U
  · rw [g.cR_good hU]
    obtain ⟨a, b⟩ := hg.cond_edge hU x y
    refine ⟨(hg.corrHyp hU).cCorr_symm x y, le_trans ?_ a, le_trans b (le_max_left _ _)⟩
    have he : g.Lam⁻¹ ≤ g.η :=
      inv_le_of_inv_le₀ hg.hη0 (le_trans (le_max_left _ _) (le_max_right _ _))
    have hk : g.Lam⁻¹ ≤ g.kint :=
      inv_le_of_inv_le₀ hg.kint_pos (le_trans (le_max_right _ _) (le_max_right _ _))
    exact le_min he hk
  · have e : ∀ x y, g.cR U x y = 1 := fun x y => by simp [cR, hU]
    rw [e, e]
    exact ⟨rfl, inv_le_one_of_one_le₀ hL.le, hL.le⟩

end GlueData

/-- **The glued construction**: strip data for two normals (independent,
as `m · τ > 0`) give a jointly stationary pair `(c, h)` with `h` almost surely harmonic and
nonconstant. -/
theorem construction (S : Finset (Pt 2)) (n₀ n₁ : Pt 2) (sd₀ : StripData (cayleySteps S) n₀ n₁)
    (sd₁ : StripData (cayleySteps S) n₁ n₀) :
    ∃ Λ : ℝ, 1 < Λ ∧ ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (c : Ω → Pt 2 → Pt 2 → ℝ) (h : Ω → Pt 2 → ℝ),
      (∀ x y, Measurable fun ω => c ω x y) ∧ (∀ x, Measurable fun ω => h ω x) ∧
      (∀ z : Pt 2, P.map (fun ω => ((fun x y => c ω (x + z) (y + z)), shiftF z (h ω))) =
        P.map (fun ω => (c ω, h ω))) ∧
      (∀ ω, GraphCondBounds (cayleyGraph S) Λ (c ω)) ∧
      (∀ᵐ ω ∂P, CayleyHarmonic S (c ω) (h ω)) ∧ ∀ᵐ ω ∂P, ∃ x, h ω x ≠ h ω 0 := by
  have hsymm : ∀ v ∈ cayleySteps S, -v ∈ cayleySteps S := by
    intro v hv
    simp only [cayleySteps, mem_erase, mem_union, mem_image] at hv ⊢
    obtain ⟨h0, h1 | ⟨w, hw, rfl⟩⟩ := hv
    · exact ⟨neg_ne_zero.2 h0, Or.inr ⟨v, h1, rfl⟩⟩
    · exact ⟨neg_ne_zero.2 h0, Or.inl (by rw [neg_neg]; exact hw)⟩
  have hzero : (0 : Pt 2) ∉ cayleySteps S := by simp [cayleySteps]
  set g := GlueData.ofStrips ![n₀, n₁] (sdPair sd₀ sd₁)
  have hg : g.Hyp := GlueData.ofStrips_hyp _ _ hsymm hzero
  refine ⟨g.Lam, hg.one_lt_Lam, Ph, inferInstance, PP, inferInstance, g.cR, g.hR,
    fun x y => hg.measurable_cR x y, fun x => GlueData.measurable_hR x,
    fun z => hg.stationary z, fun U v w _ => hg.cR_bounds U v w, ?_, ?_⟩
  · filter_upwards [ae_phGood] with U hU
    exact hg.harmonic hU
  · filter_upwards [ae_phGood] with U hU
    exact hg.nonconst hU

end StationaryHarmonic.Lattice.NonplanarAux
