import StationaryHarmonic.Elliptic.Sharp.Basic
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Distributions.Uniform
import Mathlib.MeasureTheory.Constructions.UnitInterval

/-!
# Theorem 1.5(b): the probability space and the probabilistic steps

Paper: Section 5.2 (`\label{s.examples}`), "Proof of Theorem 1.5(b)".
The labels of the rows and columns of blocks are independent and uniform on `[0, 1]` (`PL`, the
product of the Lebesgue measures on `unitInterval`), and the random shift is uniform on `{0,1}²`
(`PS`, on `Fin 2 → Bool`) and independent of the labels.

| Lean | Paper |
| --- | --- |
| `PL`, `PS`, `P` | the law of the labels, of the shift, and their product |
| `hF`, `cF` | `h` and `a` translated by the random shift |
| `ae_frequently` | Step 1: the second Borel–Cantelli lemma (`ProbabilityTheory.measure_limsup_eq_one`) |
| `ae_desc_finite` | Step 1: `𝒟(x) < ∞` almost surely |
| `Tz`, `P_map_Tz` | Step 3: the translation by `z` on the sample space, `z + s = 2t + s'`, preserves the law |
| `liftF`, `liftC`, `stationary_lift` | Step 3: fields built from the patterns and translated by the shift are jointly stationary |
| `stationary` | Step 3: `(a, h)` is jointly stationary |
| `nonconst` | Step 3: `h` is not constant |
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter

namespace StationaryHarmonic.Elliptic.Sharp

open StationaryHarmonic.Homogenization

/-- The law of the labels: independent and uniform on `[0, 1]`. -/
def PL : Measure Labels := Measure.infinitePi fun _ => volume

instance : IsProbabilityMeasure PL := by
  unfold PL; infer_instance

/-- The law of the random shift: uniform on `{0,1}²`. -/
def PS : Measure (Fin 2 → Bool) := (PMF.uniformOfFintype (Fin 2 → Bool)).toMeasure

instance : IsProbabilityMeasure PS := by
  unfold PS; infer_instance

/-- The sample space: the labels and the shift. -/
abbrev Ωs := Labels × (Fin 2 → Bool)

/-- The labels and, independently, the shift. -/
def P : Measure Ωs := PL.prod PS

instance : IsProbabilityMeasure P := by
  unfold P; infer_instance

/-- `0` or `1`. -/
def bitZ (b : Bool) : ℤ := if b then 1 else 0

/-- The shift in `{0,1}²`. -/
def sv (s : Fin 2 → Bool) : Pt 2 := fun i => bitZ (s i)

/-- `h`, translated by the random shift. -/
def hF (ω : Ωs) (x : Pt 2) : ℝ := hgt (patOf ω.1) (x + sv ω.2)

/-- The conductances, translated by the random shift. -/
def cF (ω : Ωs) (x : Pt 2) (j : Fin 2) : ℝ := cond (patOf ω.1) (x + sv ω.2) j

/-! ## Measurability -/

lemma measurable_patOf : Measurable patOf := by
  refine measurable_pi_lambda _ fun b => ?_
  have hs : MeasurableSet {L : Labels | L (0, b 0) < L (1, b 1)} :=
    measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _)
  refine measurable_to_countable' fun v => ?_
  cases v
  · convert hs.compl using 1; ext L; simp [patOf]
  · convert hs using 1; ext L; simp [patOf]

lemma measurable_par (x : Pt 2) : Measurable fun pat : Pt 2 → Bool => par pat x := by
  have : (fun pat : Pt 2 → Bool => par pat x) = (fun b : Bool => x + (if b then
      (if x 1 % 2 = 0 then Dir.E else Dir.W) else (if x 0 % 2 = 0 then Dir.N else Dir.S)).vec) ∘
        (fun pat => pat (blk x)) := rfl
  rw [this]; exact (measurable_of_countable _).comp (measurable_pi_apply _)

lemma measurable_sgn (x : Pt 2) : Measurable fun pat : Pt 2 → Bool => sgn pat x := by
  have : (fun pat : Pt 2 → Bool => sgn pat x) = (fun b : Bool => (if b then
      (if x 1 % 2 = 0 then Dir.E else Dir.W) else (if x 0 % 2 = 0 then Dir.N else Dir.S)).sgn) ∘
        (fun pat => pat (blk x)) := rfl
  rw [this]; exact (measurable_of_countable _).comp (measurable_pi_apply _)

lemma measurable_iter (w : Pt 2) (k : ℕ) :
    Measurable fun pat : Pt 2 → Bool => (par pat)^[k] w := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    have hm : Measurable fun p : (Pt 2 → Bool) × Pt 2 => par p.1 p.2 :=
      measurable_from_prod_countable_left (fun y => measurable_par y)
    exact hm.comp (measurable_id.prodMk ih)

lemma measurableSet_mem_desc (x w : Pt 2) :
    MeasurableSet {pat : Pt 2 → Bool | w ∈ desc pat x} := by
  have : {pat : Pt 2 → Bool | w ∈ desc pat x} =
      ⋃ k : ℕ, (fun pat : Pt 2 → Bool => (par pat)^[k] w) ⁻¹' {x} := by
    ext pat; simp [desc]
  rw [this]; exact MeasurableSet.iUnion fun k => measurable_iter w k (measurableSet_singleton x)

lemma measurable_N (x : Pt 2) : Measurable fun pat : Pt 2 → Bool => N pat x := by
  apply measurable_to_countable'
  intro n
  have hEq : ∀ F : Finset (Pt 2), MeasurableSet {pat : Pt 2 → Bool | desc pat x = ↑F} := by
    intro F
    have : {pat : Pt 2 → Bool | desc pat x = ↑F} =
        ⋂ w : Pt 2, {pat : Pt 2 → Bool | w ∈ desc pat x ↔ w ∈ F} := by
      ext pat; simp [Set.ext_iff]
    rw [this]
    refine MeasurableSet.iInter fun w => ?_
    by_cases hw : w ∈ F
    · simp only [hw, iff_true]; exact measurableSet_mem_desc x w
    · simp only [hw, iff_false]; exact (measurableSet_mem_desc x w).compl
  have : (fun pat : Pt 2 → Bool => N pat x) ⁻¹' {n} =
      (⋃ F : Finset (Pt 2), {pat : Pt 2 → Bool | desc pat x = ↑F} ∩ {_pat | F.card = n}) ∪
      ((⋃ F : Finset (Pt 2), {pat : Pt 2 → Bool | desc pat x = ↑F})ᶜ ∩ {_pat | n = 0}) := by
    ext pat
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_iUnion,
      Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_compl_iff, not_exists, N]
    constructor
    · intro h
      by_cases hf : (desc pat x).Finite
      · left
        exact ⟨hf.toFinset, by simp, by rw [← h, Set.ncard_eq_toFinset_card _ hf]⟩
      · right
        refine ⟨fun F hF => hf (hF ▸ F.finite_toSet), ?_⟩
        rw [← h]; exact Set.Infinite.ncard hf
    · rintro (⟨F, hF, hc⟩ | ⟨hF, hn⟩)
      · rw [hF, Set.ncard_coe_finset, hc]
      · have : ¬ (desc pat x).Finite := fun hf => hF hf.toFinset (by simp)
        rw [Set.Infinite.ncard this, hn]
  rw [this]
  exact (MeasurableSet.iUnion fun F => (hEq F).inter (MeasurableSet.const _)).union
    ((MeasurableSet.iUnion hEq).compl.inter (MeasurableSet.const _))

lemma measurable_Nr (x : Pt 2) : Measurable fun pat : Pt 2 → Bool => (N pat x : ℝ) :=
  (measurable_of_countable _).comp (measurable_N x)

lemma measurable_hgt (x : Pt 2) : Measurable fun pat : Pt 2 → Bool => hgt pat x := by
  unfold hgt
  exact ((measurable_of_countable _).comp (measurable_sgn x)).mul ((measurable_Nr x).pow_const 2)

lemma measurable_edgeA (x y : Pt 2) : Measurable fun pat : Pt 2 → Bool => edgeA pat x y := by
  unfold edgeA
  refine Measurable.ite (measurable_par x (measurableSet_singleton y))
    ((((measurable_Nr x).const_mul 2).add_const 1).div
      (((measurable_Nr y).pow_const 2).sub ((measurable_Nr x).pow_const 2)))
    (Measurable.ite (measurable_par y (measurableSet_singleton x))
      ((((measurable_Nr y).const_mul 2).add_const 1).div
        (((measurable_Nr x).pow_const 2).sub ((measurable_Nr y).pow_const 2)))
      (measurable_const.div (((measurable_Nr x).pow_const 2).add ((measurable_Nr y).pow_const 2))))

lemma measurable_cond (x : Pt 2) (j : Fin 2) : Measurable fun pat : Pt 2 → Bool => cond pat x j := by
  unfold cond
  have hm := measurable_edgeA x (x + unitVec j)
  exact Measurable.ite ((measurableSet_lt measurable_const hm).inter
    (measurableSet_le hm measurable_const)) hm measurable_const

lemma measurable_sv : Measurable sv := measurable_of_countable _

lemma measurable_hF (x : Pt 2) : Measurable fun ω => hF ω x := by
  have hm : Measurable fun p : (Pt 2 → Bool) × Pt 2 => hgt p.1 p.2 :=
    measurable_from_prod_countable_left (fun y => measurable_hgt y)
  exact hm.comp ((measurable_patOf.comp measurable_fst).prodMk
    ((measurable_of_countable (fun s => x + sv s)).comp measurable_snd))

lemma measurable_cF (x : Pt 2) (j : Fin 2) : Measurable fun ω => cF ω x j := by
  have hm : Measurable fun p : (Pt 2 → Bool) × Pt 2 => cond p.1 p.2 j :=
    measurable_from_prod_countable_left (fun y => measurable_cond y j)
  exact hm.comp ((measurable_patOf.comp measurable_fst).prodMk
    ((measurable_of_countable (fun s => x + sv s)).comp measurable_snd))

/-! ## Step 1 -/

lemma PL_eval (p : Fin 2 × ℤ) {A : Set unitInterval} (hA : MeasurableSet A) :
    PL {L | L p ∈ A} = volume A := by
  rw [show {L : Labels | L p ∈ A} = (fun L : Labels => L p) ⁻¹' A from rfl,
    ← Measure.map_apply (measurable_pi_apply p) hA, PL, Measure.infinitePi_map_eval]

lemma ae_lt_one : ∀ᵐ L ∂PL, ∀ p, L p < 1 := by
  rw [ae_all_iff]
  intro p
  have h0 : PL {L | L p ∈ ({1} : Set unitInterval)} = 0 := by
    rw [PL_eval p (measurableSet_singleton _)]; exact measure_singleton _
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with L hL
  exact lt_of_le_of_ne (unitInterval.le_one _) hL

/-- The second Borel–Cantelli lemma: for a threshold `q < 1` and distinct indices `f n` of
columns (`k = 0`) or rows (`k = 1`), almost surely infinitely many of the labels `L (k, f n)` exceed
`q`. -/
lemma ae_frequently (q : unitInterval) (hq : q < 1) (k : Fin 2) {f : ℕ → ℤ}
    (hf : Function.Injective f) : ∀ᵐ L ∂PL, ∃ᶠ n in atTop, q < L (k, f n) := by
  set s : ℕ → Set Labels := fun n => {L | L (k, f n) ∈ Set.Ioi q} with hs
  have hsm : ∀ n, MeasurableSet (s n) := fun n => measurable_pi_apply _ measurableSet_Ioi
  have hind : iIndepSet s PL := by
    rw [iIndepSet_iff_meas_biInter hsm]
    intro S
    have hX : iIndepFun (fun n (L : Labels) => L (k, f n)) PL :=
      (iIndepFun_infinitePi (P := fun _ : Fin 2 × ℤ => (volume : Measure unitInterval))
        (X := fun _ x => x) (fun _ => measurable_id)).precomp
        (g := fun n => (k, f n)) (fun a b h => hf (Prod.ext_iff.1 h).2)
    exact (iIndepFun_iff_measure_inter_preimage_eq_mul.1 hX) S (sets := fun _ => Set.Ioi q)
      (fun _ _ => measurableSet_Ioi)
  have hsum : ∑' n, PL (s n) = ⊤ := by
    have : ∀ n, PL (s n) = ENNReal.ofReal (1 - q) := fun n => by
      rw [hs, PL_eval _ measurableSet_Ioi, unitInterval.volume_Ioi]
    simp only [this]
    refine ENNReal.tsum_const_eq_top_of_ne_zero ?_
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le, sub_pos]
    exact hq
  have h1 := measure_limsup_eq_one hsm hind hsum
  have hlm : MeasurableSet (limsup s atTop) := by
    rw [Filter.limsup_eq_iInf_iSup_of_nat]
    exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun i =>
      MeasurableSet.iUnion fun _ => hsm i
  have hae : ∀ᵐ L ∂PL, L ∈ limsup s atTop := by
    rw [ae_iff]
    exact (prob_compl_eq_zero_iff hlm).2 h1
  filter_upwards [hae] with L hL
  exact Filter.mem_limsup_iff_frequently_mem.1 hL

/-- The thresholds `1 - 1/(n + 2)`. -/
def thr (n : ℕ) : unitInterval :=
  ⟨1 - 1 / ((n : ℝ) + 2), by
    have h : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    have h2 : 1 / ((n : ℝ) + 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    constructor <;> linarith⟩

lemma thr_lt_one (n : ℕ) : thr n < 1 := by
  show (1 - 1 / ((n : ℝ) + 2)) < 1
  have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
  linarith

lemma exists_thr {r : unitInterval} (hr : r < 1) : ∃ n, r < thr n := by
  have hr' : (r : ℝ) < 1 := hr
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hr')
  refine ⟨n, ?_⟩
  show (r : ℝ) < 1 - 1 / ((n : ℝ) + 2)
  have : 1 / ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  linarith

/-- **Step 1.** Almost surely, every site has finitely many descendants. -/
lemma ae_desc_finite : ∀ᵐ L ∂PL, ∀ x, (desc (patOf L) x).Finite := by
  have hpos : ∀ᵐ L ∂PL, ∀ n k, ∃ᶠ m in atTop, thr n < L (k, ((m : ℕ) : ℤ)) := by
    rw [ae_all_iff]; intro n; rw [ae_all_iff]; intro k
    exact ae_frequently _ (thr_lt_one n) k Nat.cast_injective
  have hneg : ∀ᵐ L ∂PL, ∀ n k, ∃ᶠ m in atTop, thr n < L (k, -((m : ℕ) : ℤ)) := by
    rw [ae_all_iff]; intro n; rw [ae_all_iff]; intro k
    exact ae_frequently _ (thr_lt_one n) k (fun a b h => by simpa using h)
  filter_upwards [ae_lt_one, hpos, hneg] with L h1 hp hn x
  obtain ⟨n, hn'⟩ := exists_thr (max_lt (h1 (0, blk x 0)) (h1 (1, blk x 1)))
  obtain ⟨m₁, hm₁, hc₁⟩ := frequently_atTop.1 (hn n 0) ((-blk x 0).toNat + 1)
  obtain ⟨m₂, hm₂, hc₂⟩ := frequently_atTop.1 (hp n 0) ((blk x 0).toNat + 1)
  obtain ⟨m₃, hm₃, hc₃⟩ := frequently_atTop.1 (hn n 1) ((-blk x 1).toNat + 1)
  obtain ⟨m₄, hm₄, hc₄⟩ := frequently_atTop.1 (hp n 1) ((blk x 1).toNat + 1)
  exact desc_finite_of_barriers L x (by omega) (by omega) (by omega) (by omega)
    (hn'.trans hc₁) (hn'.trans hc₂) (hn'.trans hc₃) (hn'.trans hc₄)

lemma ae_desc_finite_P : ∀ᵐ ω ∂P, ∀ x, (desc (patOf ω.1) x).Finite :=
  (Measure.quasiMeasurePreserving_fst (μ := PL) (ν := PS)).ae ae_desc_finite

/-! ## Step 3 -/

/-- The block translation and the new shift: `z + s = 2 t + s'`. -/
def tz (z : Pt 2) (s : Fin 2 → Bool) : Pt 2 := fun i => (z i + bitZ (s i)) / 2

/-- The new shift `s' = (z + s) mod 2`. -/
def fz (z : Pt 2) (s : Fin 2 → Bool) : Fin 2 → Bool := fun i => xor (s i) (decide (z i % 2 = 1))

lemma split_shift (z : Pt 2) (s : Fin 2 → Bool) : z + sv s = (2 : ℤ) • tz z s + sv (fz z s) := by
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sv, tz, fz, bitZ]
  rcases Int.emod_two_eq_zero_or_one (z i) with h | h <;>
    rcases Bool.eq_false_or_eq_true (s i) with hb | hb <;> simp [h, hb] <;> omega

lemma fz_involutive (z : Pt 2) : Function.Involutive (fz z) := by
  intro s; funext i; simp [fz]

lemma PS_map_equiv (e : (Fin 2 → Bool) ≃ (Fin 2 → Bool)) : PS.map e = PS := by
  ext A hA
  rw [Measure.map_apply (measurable_of_countable _) hA, PS, PMF.toMeasure_apply_fintype,
    PMF.toMeasure_apply_fintype]
  conv_rhs => rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Set.indicator, PMF.uniformOfFintype_apply]
  split_ifs <;> simp_all

lemma PL_map_shL (t : Pt 2) : PL.map (shL t) = PL :=
  Measure.map_infinitePi_infinitePi_of_inj (f := fun p : Fin 2 × ℤ => (p.1, p.2 + t p.1))
    (fun a b h => by
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      rw [h1] at h2
      exact Prod.ext h1 (add_right_cancel h2))

lemma measurable_shL (t : Pt 2) : Measurable (shL t) :=
  measurable_pi_lambda _ fun _ => measurable_pi_apply _

/-- The map of the sample space that realizes the translation by `z`. -/
def Tz (z : Pt 2) (ω : Ωs) : Ωs := (shL (tz z ω.2) ω.1, fz z ω.2)

lemma measurable_Tz (z : Pt 2) : Measurable (Tz z) :=
  measurable_from_prod_countable_left fun s => by
    show Measurable fun L : Labels => (shL (tz z s) L, fz z s)
    exact (measurable_shL _).prodMk measurable_const

/-- The law of the labels and the shift is invariant under `Tz z`. -/
lemma P_map_Tz (z : Pt 2) : P.map (Tz z) = P := by
  show P.map (Tz z) = PL.prod PS
  refine (Measure.prod_eq (μ := PL) (ν := PS) fun A B hA hB => ?_).symm
  rw [Measure.map_apply (measurable_Tz z) (hA.prod hB), P,
    Measure.prod_apply_symm (measurable_Tz z (hA.prod hB))]
  have hsl : ∀ s : Fin 2 → Bool, PL ((fun L => (L, s)) ⁻¹' (Tz z ⁻¹' A ×ˢ B)) =
      (fz z ⁻¹' B).indicator (fun _ => PL A) s := by
    intro s
    by_cases hs : fz z s ∈ B
    · have : (fun L => (L, s)) ⁻¹' (Tz z ⁻¹' A ×ˢ B) = shL (tz z s) ⁻¹' A := by
        ext L; simp [Tz, hs]
      rw [this, Set.indicator_of_mem (show s ∈ fz z ⁻¹' B from hs),
        ← Measure.map_apply (measurable_shL _) hA, PL_map_shL]
    · have : (fun L => (L, s)) ⁻¹' (Tz z ⁻¹' A ×ˢ B) = ∅ := by
        ext L; simp [Tz, hs]
      rw [this, Set.indicator_of_notMem (show s ∉ fz z ⁻¹' B from hs), measure_empty]
  simp only [hsl]
  rw [lintegral_indicator_const ((measurable_of_countable _) hB),
    ← Measure.map_apply (measurable_of_countable _) hB,
    show (fz z) = ⇑((fz_involutive z).toPerm) from rfl, PS_map_equiv]

/-- A field built from the pattern assignment and translated by the random shift. -/
def liftF (H : (Pt 2 → Bool) → Pt 2 → ℝ) (ω : Ωs) (x : Pt 2) : ℝ := H (patOf ω.1) (x + sv ω.2)

/-- Conductances built from the pattern assignment and translated by the random shift. -/
def liftC (C : (Pt 2 → Bool) → Pt 2 → Fin 2 → ℝ) (ω : Ωs) (x : Pt 2) (j : Fin 2) : ℝ :=
  C (patOf ω.1) (x + sv ω.2) j

lemma measurable_liftF {H : (Pt 2 → Bool) → Pt 2 → ℝ} (hH : ∀ y, Measurable fun pat => H pat y)
    (x : Pt 2) : Measurable fun ω => liftF H ω x := by
  have hm : Measurable fun p : (Pt 2 → Bool) × Pt 2 => H p.1 p.2 :=
    measurable_from_prod_countable_left hH
  exact hm.comp ((measurable_patOf.comp measurable_fst).prodMk
    ((measurable_of_countable (fun s => x + sv s)).comp measurable_snd))

lemma measurable_liftC {C : (Pt 2 → Bool) → Pt 2 → Fin 2 → ℝ}
    (hC : ∀ y j, Measurable fun pat => C pat y j) (x : Pt 2) (j : Fin 2) :
    Measurable fun ω => liftC C ω x j :=
  measurable_liftF (H := fun pat y => C pat y j) (fun y => hC y j) x

/-- **Step 3** (stationarity), for any fields built from the pattern assignment by a rule that
commutes with the translations by `2ℤ²`: translations by `2ℤ²` shift the rows and columns of blocks
and preserve the law of the labels, so translating by the independent uniform shift in `{0,1}²`
makes the pair jointly stationary. -/
lemma stationary_lift (C : (Pt 2 → Bool) → Pt 2 → Fin 2 → ℝ) (H : (Pt 2 → Bool) → Pt 2 → ℝ)
    (hC : ∀ pat t x j, C pat (x + (2 : ℤ) • t) j = C (shPat t pat) x j)
    (hH : ∀ pat t x, H pat (x + (2 : ℤ) • t) = H (shPat t pat) x)
    (hCm : ∀ y j, Measurable fun pat => C pat y j) (hHm : ∀ y, Measurable fun pat => H pat y)
    (z : Pt 2) :
    P.map (fun ω => (shiftC z (liftC C ω), shiftF z (liftF H ω))) =
      P.map (fun ω => (liftC C ω, liftF H ω)) := by
  have hF : Measurable fun ω : Ωs => (liftC C ω, liftF H ω) :=
    Measurable.prodMk (measurable_pi_lambda _ fun x => measurable_pi_lambda _ fun j =>
      measurable_liftC hCm x j) (measurable_pi_lambda _ fun x => measurable_liftF hHm x)
  have key : ∀ (ω : Ωs) (x : Pt 2), x + z + sv ω.2 = x + sv (fz z ω.2) + (2 : ℤ) • tz z ω.2 :=
    fun ω x => by rw [add_assoc, split_shift]; abel
  have hpt : (fun ω => (shiftC z (liftC C ω), shiftF z (liftF H ω))) =
      (fun ω : Ωs => (liftC C ω, liftF H ω)) ∘ Tz z := by
    funext ω
    simp only [Function.comp_apply, Prod.mk.injEq]
    refine ⟨funext fun x => funext fun j => ?_, funext fun x => ?_⟩
    · show C (patOf ω.1) (x + z + sv ω.2) j =
        C (patOf (shL (tz z ω.2) ω.1)) (x + sv (fz z ω.2)) j
      rw [key, hC, patOf_shL]
    · show H (patOf ω.1) (x + z + sv ω.2) = H (patOf (shL (tz z ω.2) ω.1)) (x + sv (fz z ω.2))
      rw [key, hH, patOf_shL]
  rw [hpt, ← Measure.map_map hF (measurable_Tz z), P_map_Tz]

lemma stationary (z : Pt 2) :
    P.map (fun ω => (shiftC z (cF ω), shiftF z (hF ω))) = P.map (fun ω => (cF ω, hF ω)) :=
  stationary_lift cond hgt cond_sh hgt_sh measurable_cond measurable_hgt z

lemma blk_sv (s : Fin 2 → Bool) : blk (sv s) = 0 := by
  funext i; simp only [blk, sv, bitZ]; split_ifs <;> rfl

lemma sgn_zero (pat : Pt 2 → Bool) : sgn pat 0 = 1 := by
  simp only [sgn, dir]; split_ifs <;> simp_all [Dir.sgn]

lemma sgn_one_one (pat : Pt 2 → Bool) : sgn pat ![1, 1] = -1 := by
  simp only [sgn, dir]; split_ifs <;> simp_all [Dir.sgn]

/-- **Step 3** (nonconstancy): each block contains sites of both signs, so `h` is not constant. -/
lemma nonconst (ω : Ωs) (hfin : ∀ x, (desc (patOf ω.1) x).Finite) : ∃ x, hF ω x ≠ hF ω 0 := by
  set pat := patOf ω.1
  have hpos : 0 < hgt pat 0 := by
    have : (1 : ℝ) ≤ N pat 0 := by exact_mod_cast N_pos pat hfin 0
    unfold hgt; rw [sgn_zero]; push_cast; positivity
  have hneg : hgt pat ![1, 1] < 0 := by
    have : (1 : ℝ) ≤ N pat ![1, 1] := by exact_mod_cast N_pos pat hfin _
    unfold hgt; rw [sgn_one_one]; push_cast; nlinarith
  by_cases h : hgt pat (sv ω.2) = hgt pat 0
  · refine ⟨![1, 1] - sv ω.2, ?_⟩
    simp only [hF, sub_add_cancel, zero_add]
    rw [h]; exact (hneg.trans hpos).ne
  · refine ⟨-sv ω.2, ?_⟩
    simp only [hF, neg_add_cancel, zero_add]
    exact fun e => h e.symm

lemma condLap_lift (C : (Pt 2 → Bool) → Pt 2 → Fin 2 → ℝ) (H : (Pt 2 → Bool) → Pt 2 → ℝ)
    (ω : Ωs) (x : Pt 2) :
    condLap (liftC C ω) (liftF H ω) x = condLap (C (patOf ω.1)) (H (patOf ω.1)) (x + sv ω.2) := by
  unfold condLap liftC liftF
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [add_right_comm x, sub_add_eq_add_sub]

lemma harmonic_F (ω : Ωs) (hfin : ∀ x, (desc (patOf ω.1) x).Finite) :
    CHarmonic (cF ω) (hF ω) := fun x => by
  rw [show cF ω = liftC cond ω from rfl, show hF ω = liftF hgt ω from rfl, condLap_lift]
  exact harmonic _ hfin _

lemma cF_mem (ω : Ωs) (x : Pt 2) (j : Fin 2) : 0 < cF ω x j ∧ cF ω x j ≤ 1 := by
  unfold cF cond
  split_ifs with h
  · exact h
  · exact ⟨one_pos, le_rfl⟩

end StationaryHarmonic.Elliptic.Sharp
