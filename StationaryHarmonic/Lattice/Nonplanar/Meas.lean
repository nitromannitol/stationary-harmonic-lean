import StationaryHarmonic.Lattice.Nonplanar.Shift
import StationaryHarmonic.Homogenization.Counterexample

/-!
# Formalization, second extension: measurability of the glued construction

Every quantity at a phase `ξ` is a
function of the countable data `φ(ξ) = (pos, lev, rho)` (`phi`) at `ξ` and at the neighbouring
phases `ξ + ν(v)`, `v ∈ T`; `φ` is measurable (residues are locally constant, valuations have
measurable fibres: `Homogenization.CounterexampleAux.measurable_nu2_sub`). A function constant on the fibres of a
measurable map to a countable space is measurable (`measurable_of_factor`). The flux `J` is a
recursion with measurable fuel.

| Lean | Statement |
| --- | --- |
| `Meas.measurable_of_factor` | functions of countable measurable data are measurable |
| `GlueData.measurable_phi` | the phase data `(pos, lev, rho)` is measurable |
| `GlueData.Hyp.measurable_condU` | measurability of the corrected conductances |
-/

noncomputable section

open Finset MeasureTheory

namespace StationaryHarmonic.Lattice.NonplanarAux

namespace Meas

/-- A function constant on the fibres of a measurable map to a countable space is measurable. -/
lemma measurable_of_factor {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [Countable γ] [MeasurableSingletonClass γ] {Φ : α → γ}
    (hΦ : Measurable Φ) {F : α → β} (hF : ∀ a b, Φ a = Φ b → F a = F b) : Measurable F := by
  intro s _
  have : F ⁻¹' s = Φ ⁻¹' (Φ '' (F ⁻¹' s)) := by
    ext a
    constructor
    · intro ha; exact ⟨a, ha, rfl⟩
    · rintro ⟨b, hb, he⟩
      show F a ∈ s
      rw [hF a b he.symm]; exact hb
  rw [this]
  exact hΦ (Set.to_countable _).measurableSet

/-- The set version of `measurable_of_factor`. -/
lemma measurableSet_of_factor {α γ : Type*} [MeasurableSpace α] [MeasurableSpace γ] [Countable γ]
    [MeasurableSingletonClass γ] {Φ : α → γ} (hΦ : Measurable Φ) {P : α → Prop}
    (hP : ∀ a b, Φ a = Φ b → (P a ↔ P b)) : MeasurableSet {a | P a} := by
  have : {a | P a} = Φ ⁻¹' (Φ '' {a | P a}) := by
    ext a
    constructor
    · intro ha; exact ⟨a, ha, rfl⟩
    · rintro ⟨b, hb, he⟩; exact (hP a b he.symm).2 hb
  rw [this]
  exact hΦ (Set.to_countable _).measurableSet

/-- Residues are locally constant. -/
lemma measurable_res (n : ℕ) : Measurable (res n) := by
  apply measurable_to_countable'
  intro m
  apply IsOpen.measurableSet
  rw [Metric.isOpen_iff]
  intro z hz
  refine ⟨(2 : ℝ) ^ (-(n : ℤ)), by positivity, fun z' hz' => ?_⟩
  simp only [Set.mem_preimage, Set.mem_singleton_iff, res] at hz ⊢
  rw [← hz]
  congr 2
  apply Homogenization.CounterexampleAux.toZModPow_eq_of_norm_lt
  rw [Metric.mem_ball, dist_eq_norm] at hz'
  exact hz'

lemma valuation_neg' (a : ℤ_[2]) : (-a).valuation = a.valuation := by
  by_cases ha : a = 0
  · rw [ha, neg_zero]
  have hna : -a ≠ 0 := neg_ne_zero.2 ha
  have h1 := PadicInt.norm_eq_zpow_neg_valuation ha
  have h2 := PadicInt.norm_eq_zpow_neg_valuation hna
  rw [norm_neg, h1] at h2
  have := zpow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num) h2
  exact_mod_cast (neg_inj.1 this).symm

lemma measurable_val_sub (p : ℤ) : Measurable fun a : ℤ_[2] => (a - (p : ℤ_[2])).valuation := by
  have e : (fun a : ℤ_[2] => (a - (p : ℤ_[2])).valuation) =
      fun z => Homogenization.nu2 ((p : ℤ_[2]) - z) := by
    funext a
    show (a - (p : ℤ_[2])).valuation = (((p : ℤ_[2]) - a)).valuation
    rw [← valuation_neg', neg_sub]
  rw [e]
  exact Homogenization.CounterexampleAux.measurable_nu2_sub p

end Meas

open Meas

namespace GlueData

variable {T : Finset (Pt 2)} (g : GlueData T)

/-- The countable data of a phase. -/
def phi (ξ : Ph) : Fin 2 → ℤ × ℕ × ℤ := fun f => (g.pos f ξ, g.lev f ξ, g.rho f ξ)

lemma measurable_pos (f : Fin 2) : Measurable (g.pos f) := by
  have : Measurable fun ξ : Ph => res g.N (ξ f + (g.H f : ℤ_[2])) :=
    (measurable_res g.N).comp ((continuous_add_const _).measurable.comp (measurable_pi_apply f))
  exact (measurable_of_countable (fun r : ℤ => r - g.H f)).comp this

lemma measurable_lev (f : Fin 2) : Measurable (g.lev f) := by
  have hv := measurable_val_sub
  have hpos := g.measurable_pos f
  have h1 : Measurable fun q : Ph × ℤ => (q.1 f - (q.2 : ℤ_[2])).valuation := by
    refine measurable_from_prod_countable_left fun p => ?_
    exact (hv p).comp (measurable_pi_apply f)
  have h2 : Measurable fun ξ : Ph => (ξ, g.pos f ξ) := measurable_id.prodMk hpos
  have h3 := h1.comp h2
  exact h3

lemma measurable_rho (f : Fin 2) : Measurable (g.rho f) := by
  have hr := measurable_res
  have hlev := g.measurable_lev f
  have h1 : Measurable fun q : Ph × ℕ => res (q.2 + f.val) (q.1 (f + 1)) := by
    refine measurable_from_prod_countable_left fun k => ?_
    exact (hr (k + f.val)).comp (measurable_pi_apply (f + 1))
  have h2 : Measurable fun ξ : Ph => (ξ, g.lev f ξ) := measurable_id.prodMk hlev
  have h3 := h1.comp h2
  exact h3

lemma measurable_phi : Measurable g.phi :=
  measurable_pi_lambda _ fun f =>
    (g.measurable_pos f).prodMk ((g.measurable_lev f).prodMk (g.measurable_rho f))

lemma measurable_add_nu (v : Pt 2) : Measurable fun ξ : Ph => ξ + g.nu v :=
  measurable_pi_lambda _ fun f =>
    (continuous_add_const _).measurable.comp (measurable_pi_apply f)

/-! ### Everything factors through `φ` -/

section Congr

variable {g}
variable {ξ ξ' : Ph} (h : g.phi ξ = g.phi ξ')
include h

lemma phi_pos (f : Fin 2) : g.pos f ξ = g.pos f ξ' := congrArg Prod.fst (congrFun h f)

lemma phi_lev (f : Fin 2) : g.lev f ξ = g.lev f ξ' :=
  congrArg (fun q : ℤ × ℕ × ℤ => q.2.1) (congrFun h f)

lemma phi_rho (f : Fin 2) : g.rho f ξ = g.rho f ξ' :=
  congrArg (fun q : ℤ × ℕ × ℤ => q.2.2) (congrFun h f)

open Classical in
lemma hv_congr : g.hv ξ = g.hv ξ' := by
  simp only [GlueData.hv, model, TopS, inS, prio, Ymod, phi_pos h, phi_lev h, phi_rho h]

lemma TopC_congr (f : Fin 2) : g.TopC f ξ ↔ g.TopC f ξ' := by
  simp only [TopC, inC, prio, phi_pos h, phi_lev h]

lemma TopS_congr (f : Fin 2) : g.TopS f ξ ↔ g.TopS f ξ' := by
  simp only [TopS, inS, prio, phi_pos h, phi_lev h]

lemma Act_congr : g.Act ξ ↔ g.Act ξ' := by
  simp only [Act, TopC_congr h]

lemma Interior_congr : g.Interior ξ ↔ g.Interior ξ' := by
  simp only [Interior, TopC_congr h, inS, phi_pos h]

lemma ex1_congr (f : Fin 2) : g.ex1 f ξ = g.ex1 f ξ' := by
  simp only [ex1, eps, phi_pos h]

lemma ex2_congr (f : Fin 2) : g.ex2 f ξ = g.ex2 f ξ' := by
  simp only [ex2, eps, phi_pos h]

end Congr

open Classical in
lemma c0p_congr {ξ₁ ξ₁' ξ₂ ξ₂' : Ph} (h1 : g.phi ξ₁ = g.phi ξ₁') (h2 : g.phi ξ₂ = g.phi ξ₂') :
    g.c0p ξ₁ ξ₂ = g.c0p ξ₁' ξ₂' := by
  simp only [c0p, SameTop, TopS_congr h1, TopS_congr h2, prio, phi_lev h1, phi_lev h2,
    hv_congr h1, hv_congr h2]
  congr 1

variable {g}

open Classical in
lemma Hyp.parOffF_congr (hg : g.Hyp) {ξ ξ' : Ph} (h : g.phi ξ = g.phi ξ')
    (hnb : ∀ v ∈ T, g.phi (ξ + g.nu v) = g.phi (ξ' + g.nu v)) (f : Fin 2) :
    g.parOffF f ξ = g.parOffF f ξ' := by
  have hS : g.Sother f ξ = g.Sother f ξ' := by
    unfold Sother
    refine sum_congr rfl fun v hv => ?_
    simp only [InO, phi_pos h, ex1_congr h, ex2_congr h, hv_congr (hnb v hv)]
    congr 1
  have hx : g.hv (ξ + g.nu (g.ex1 f ξ')) = g.hv (ξ' + g.nu (g.ex1 f ξ')) :=
    hv_congr (hnb _ (hg.ex1_mem f ξ'))
  simp only [parOffF, inS, phi_pos h, Ymod, phi_rho h, hS, ex1_congr h, ex2_congr h, hx]

open Classical in
lemma Hyp.parOff_congr (hg : g.Hyp) {ξ ξ' : Ph} (h : g.phi ξ = g.phi ξ')
    (hnb : ∀ v ∈ T, g.phi (ξ + g.nu v) = g.phi (ξ' + g.nu v)) :
    g.parOff ξ = g.parOff ξ' := by
  simp only [parOff, TopC_congr h, hg.parOffF_congr h hnb]

lemma nu_zero : g.nu 0 = 0 := by funext f; simp [nu, dot]

lemma parOff_of_not_act {ξ : Ph} (h : ¬ g.Act ξ) : g.parOff ξ = 0 := by
  unfold Act at h
  unfold parOff
  rw [if_neg (fun h' => h (Or.inl h')), if_neg (fun h' => h (Or.inr h'))]

open Classical in
lemma Hyp.Gp_congr (hg : g.Hyp) {ξ ξ' : Ph} (h : g.phi ξ = g.phi ξ')
    (hnb : ∀ v ∈ T, g.phi (ξ + g.nu v) = g.phi (ξ' + g.nu v)) : g.Gp ξ = g.Gp ξ' := by
  have hp : g.hv (ξ + g.nu (g.parOff ξ)) = g.hv (ξ' + g.nu (g.parOff ξ')) := by
    rw [hg.parOff_congr h hnb]
    by_cases ha : g.Act ξ'
    · obtain ⟨f, htc⟩ := Act_cases ha
      exact hv_congr (hnb _ (hg.par_strip htc).1)
    · rw [parOff_of_not_act ha, nu_zero, add_zero, add_zero]; exact hv_congr h
  simp only [Gp, Interior_congr h, hv_congr h, hp]

/-! ### Measurability at the sites -/

variable (g) in
/-- The data of the phase of `x` and of its neighbours. -/
def nbData (U : Ph) (x : Pt 2) : (Fin 2 → ℤ × ℕ × ℤ) × (T → Fin 2 → ℤ × ℕ × ℤ) :=
  (g.phi (g.ph U x), fun v => g.phi (g.ph U x + g.nu v))

variable (g) in
lemma measurable_ph (x : Pt 2) : Measurable fun U : Ph => g.ph U x := g.measurable_add_nu x

variable (g) in
lemma measurable_phi_ph (x : Pt 2) : Measurable fun U : Ph => g.phi (g.ph U x) :=
  g.measurable_phi.comp (g.measurable_ph x)

variable (g) in
lemma measurable_nbData (x : Pt 2) : Measurable fun U => g.nbData U x :=
  (g.measurable_phi_ph x).prodMk (measurable_pi_lambda _ fun v =>
    g.measurable_phi.comp ((g.measurable_add_nu v).comp (g.measurable_ph x)))

lemma nbData_fst {a b : Ph} {x : Pt 2} (h : g.nbData a x = g.nbData b x) :
    g.phi (g.ph a x) = g.phi (g.ph b x) := congrArg Prod.fst h

lemma nbData_snd {a b : Ph} {x : Pt 2} (h : g.nbData a x = g.nbData b x) :
    ∀ v ∈ T, g.phi (g.ph a x + g.nu v) = g.phi (g.ph b x + g.nu v) := fun v hv =>
  congrFun (congrArg Prod.snd h) ⟨v, hv⟩

lemma measurable_hU (x : Pt 2) : Measurable fun U => g.hU U x :=
  measurable_of_factor (g.measurable_phi_ph x) fun _ _ h => hv_congr h

lemma measurableSet_actU (x : Pt 2) : MeasurableSet {U | g.actU U x} :=
  measurableSet_of_factor (g.measurable_phi_ph x) fun _ _ h => Act_congr h

lemma Hyp.measurableSet_parU (hg : g.Hyp) (x y : Pt 2) : MeasurableSet {U | g.parU U x = y} :=
  measurableSet_of_factor (g.measurable_nbData x) fun _ _ h => by
    unfold parU; rw [hg.parOff_congr (nbData_fst h) (nbData_snd h)]

lemma measurable_c0U (x y : Pt 2) : Measurable fun U => g.c0U U x y :=
  measurable_of_factor ((g.measurable_phi_ph x).prodMk (g.measurable_phi_ph y))
    fun _ _ h => g.c0p_congr (congrArg Prod.fst h) (congrArg Prod.snd h)

lemma Hyp.measurable_GU (hg : g.Hyp) (x : Pt 2) : Measurable fun U => g.GU U x :=
  measurable_of_factor (g.measurable_nbData x) fun _ _ h =>
    hg.Gp_congr (nbData_fst h) (nbData_snd h)

lemma Hyp.measurableSet_child (hg : g.Hyp) (x y : Pt 2) :
    MeasurableSet {U | g.actU U x ∧ g.parU U x = y} :=
  (measurableSet_actU x).inter (hg.measurableSet_parU x y)

lemma Hyp.measurableSet_tree (hg : g.Hyp) (x y : Pt 2) :
    MeasurableSet {U | TreeEdge (g.actU U) (g.parU U) x y} :=
  (hg.measurableSet_child x y).union (hg.measurableSet_child y x)

/-! ### Measurability of the correction -/

open Classical in
lemma Hyp.measurable_cBase (hg : g.Hyp) (x y : Pt 2) :
    Measurable fun U => cBase (g.actU U) (g.parU U) (g.c0U U) x y :=
  Measurable.ite (hg.measurableSet_tree x y) measurable_const (measurable_c0U x y)

lemma Hyp.measurable_L0 (hg : g.Hyp) (x : Pt 2) :
    Measurable fun U => L0 T (g.actU U) (g.parU U) (g.hU U) (g.c0U U) x :=
  Finset.measurable_sum T fun v _ =>
    (hg.measurable_cBase x (x + v)).mul ((measurable_hU (x + v)).sub (measurable_hU x))

open Classical in
lemma Hyp.measurable_Jf (hg : g.Hyp) (n : ℕ) : ∀ x : Pt 2,
    Measurable fun U => Jf T (g.actU U) (g.parU U) (g.hU U) (g.c0U U) n x := by
  induction n with
  | zero => intro x; exact measurable_const
  | succ n ih =>
    intro x
    have e : (fun U => Jf T (g.actU U) (g.parU U) (g.hU U) (g.c0U U) (n + 1) x) = fun U =>
        - L0 T (g.actU U) (g.parU U) (g.hU U) (g.c0U U) x +
          ∑ v ∈ T, if g.actU U (x + v) ∧ g.parU U (x + v) = x then
            Jf T (g.actU U) (g.parU U) (g.hU U) (g.c0U U) n (x + v) else 0 := by
      funext U; rw [Jf]
    rw [e]
    exact (hg.measurable_L0 x).neg.add (Finset.measurable_sum T fun v _ =>
      Measurable.ite (hg.measurableSet_child (x + v) x) (ih (x + v)) measurable_const)

lemma Hyp.measurable_J (hg : g.Hyp) (x : Pt 2) :
    Measurable fun U => J T (g.actU U) (g.parU U) (g.hU U) (g.c0U U) (g.GU U) x := by
  have hJf := hg.measurable_Jf
  have h1 : Measurable fun q : Ph × ℕ =>
      Jf T (g.actU q.1) (g.parU q.1) (g.hU q.1) (g.c0U q.1) q.2 x := by
    refine measurable_from_prod_countable_left fun n => ?_
    exact hJf n x
  have hG := hg.measurable_GU x
  have h2 : Measurable fun U : Ph => (U, ⌈g.GU U x⌉₊ + 1) :=
    measurable_id.prodMk ((measurable_of_countable fun n : ℕ => n + 1).comp hG.nat_ceil)
  have h3 := h1.comp h2
  exact h3

open Classical in
/-- **The corrected conductances are measurable.** -/
theorem Hyp.measurable_condU (hg : g.Hyp) (x y : Pt 2) : Measurable fun U => g.condU U x y := by
  unfold condU cCorr
  exact Measurable.ite (hg.measurableSet_child x y)
    ((hg.measurable_J x).div ((measurable_hU y).sub (measurable_hU x)))
    (Measurable.ite (hg.measurableSet_child y x)
      ((hg.measurable_J y).div ((measurable_hU x).sub (measurable_hU y))) (measurable_c0U x y))

end GlueData

/-- The phases with no integer coordinate form a measurable set. -/
lemma measurableSet_phGood : MeasurableSet {U : Ph | PhGood U} := by
  have : {U : Ph | PhGood U} = ⋂ f : Fin 2, ⋂ k : ℤ, (fun U : Ph => U f) ⁻¹' {(k : ℤ_[2])}ᶜ := by
    ext U; simp [PhGood, NotInt]
  rw [this]
  exact MeasurableSet.iInter fun f => MeasurableSet.iInter fun k =>
    measurable_pi_apply f (measurableSet_singleton _).compl

end StationaryHarmonic.Lattice.NonplanarAux
