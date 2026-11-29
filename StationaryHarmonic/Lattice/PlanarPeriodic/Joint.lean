import StationaryHarmonic.Lattice.PlanarPeriodic.Basic
import StationaryHarmonic.Homogenization.Correctors

/-!
# Formalization, first extension: the reduction to joint stationarity

Theorem 1.5, Step 1 (Section 5.1, proof of Theorem 1.5), on a
periodic plane graph: average the laws of the translated pairs `(c, h)` over `z ∈ Q_n` and pass to a
weak limit. This is Homogenization's `joint_stationary_reduction` with the sites `ℤ²` replaced by the vertices of
`G`.

The conductances are first set to `0` off the edges, so that the first marginals live on a compact
product; the admissible pairs (`JointAux.Adm`) form a closed, translation-invariant set. The Følner
estimate is Homogenization's `Correctors.avg_shift_bound` (boxes `Q_n` of `ℤ²` indexing the translations).

| Lean | Paper |
| --- | --- |
| `JointAux.shiftPair`, `JointAux.Adm` | the translated pairs; the admissible pairs |
| `JointAux.sum_neighbor_shift` | the translation maps the neighbours of `v` onto those of `τ_z v` |
| `planar_joint_reduction` | proof of Theorem 1.5, Step 1, on `G` |
-/

noncomputable section

open Finset MeasureTheory Filter Topology

namespace StationaryHarmonic.Lattice.PlanarPeriodic

variable {V : Type}

namespace JointAux

/-- The translation of pairs `(c, h)`. -/
def shiftPair (G : PeriodicPlaneGraph V) (z : Pt 2) (q : (V → V → ℝ) × (V → ℝ)) :
    (V → V → ℝ) × (V → ℝ) := (shiftCond G z q.1, shiftFun G z q.2)

theorem shift_shift (G : PeriodicPlaneGraph V) (y z : Pt 2) (v : V) :
    G.shift y (G.shift z v) = G.shift (y + z) v := (G.shift_add y z v).symm

theorem shift_neg_shift (G : PeriodicPlaneGraph V) (z : Pt 2) (v : V) :
    G.shift (-z) (G.shift z v) = v := by
  rw [shift_shift, neg_add_cancel, G.shift_zero]

theorem shiftPair_shiftPair (G : PeriodicPlaneGraph V) (y z : Pt 2) (q : (V → V → ℝ) × (V → ℝ)) :
    shiftPair G y (shiftPair G z q) = shiftPair G (y + z) q := by
  simp only [shiftPair, Prod.mk.injEq]
  constructor
  · funext v w
    show q.1 (G.shift z (G.shift y v)) (G.shift z (G.shift y w)) =
      q.1 (G.shift (y + z) v) (G.shift (y + z) w)
    rw [shift_shift, shift_shift, add_comm z y]
  · funext v
    show q.2 (G.shift z (G.shift y v)) = q.2 (G.shift (y + z) v)
    rw [shift_shift, add_comm z y]

theorem continuous_shiftPair (G : PeriodicPlaneGraph V) (z : Pt 2) :
    Continuous (shiftPair G z) := by
  refine Continuous.prodMk ?_ ?_
  · exact continuous_pi fun v => continuous_pi fun w =>
      (continuous_apply _).comp ((continuous_apply _).comp continuous_fst)
  · exact continuous_pi fun v => (continuous_apply _).comp continuous_snd

theorem measurable_shiftPair (G : PeriodicPlaneGraph V) (z : Pt 2) :
    Measurable (shiftPair G z) := by
  refine Measurable.prodMk ?_ ?_
  · exact measurable_pi_iff.2 fun v => measurable_pi_iff.2 fun w =>
      (measurable_pi_apply _).comp ((measurable_pi_apply _).comp measurable_fst)
  · exact measurable_pi_iff.2 fun v => (measurable_pi_apply _).comp measurable_snd

/-- The translation by `z` maps the neighbours of `v` onto those of `τ_z v`. -/
theorem sum_neighbor_shift (G : PeriodicPlaneGraph V) (z : Pt 2) (v : V) (f : V → ℝ) :
    ∑ w ∈ G.graph.neighborFinset (G.shift z v), f w =
      ∑ w ∈ G.graph.neighborFinset v, f (G.shift z w) := by
  symm
  refine Finset.sum_nbij' (fun w => G.shift z w) (fun w => G.shift (-z) w) ?_ ?_ ?_ ?_ ?_
  · intro w hw
    simp only [SimpleGraph.mem_neighborFinset] at hw ⊢
    exact (G.shift_adj z v w).2 hw
  · intro w hw
    simp only [SimpleGraph.mem_neighborFinset] at hw ⊢
    rw [← G.shift_adj z, shift_shift, add_neg_cancel, G.shift_zero]
    exact hw
  · intro w _
    exact shift_neg_shift G z w
  · intro w _
    rw [shift_shift, add_neg_cancel, G.shift_zero]
  · intro w _
    rfl

/-- The admissible pairs: `c` in `[Λ⁻¹, Λ]` and symmetric on the edges, `0` off the edges, and `h`
`c`-harmonic. -/
def Adm (G : PeriodicPlaneGraph V) (Λ : ℝ) : Set ((V → V → ℝ) × (V → ℝ)) :=
  {q | GraphCondBounds G.graph Λ q.1 ∧ GraphHarmonic G.graph q.1 q.2 ∧
    ∀ v w, ¬ G.graph.Adj v w → q.1 v w = 0}

theorem isClosed_adm (G : PeriodicPlaneGraph V) (Λ : ℝ) : IsClosed (Adm G Λ) := by
  classical
  have hc : ∀ v w, Continuous fun a : (V → V → ℝ) × (V → ℝ) => a.1 v w := fun v w =>
    (continuous_apply w).comp ((continuous_apply v).comp continuous_fst)
  have hf : ∀ v, Continuous fun a : (V → V → ℝ) × (V → ℝ) => a.2 v := fun v =>
    (continuous_apply v).comp continuous_snd
  have e : Adm G Λ = (⋂ v, ⋂ w, {q : (V → V → ℝ) × (V → ℝ) | G.graph.Adj v w →
        q.1 v w = q.1 w v ∧ Λ⁻¹ ≤ q.1 v w ∧ q.1 v w ≤ Λ}) ∩
      ((⋂ v, {q : (V → V → ℝ) × (V → ℝ) |
        ∑ w ∈ G.graph.neighborFinset v, q.1 v w * (q.2 w - q.2 v) = 0}) ∩
      ⋂ v, ⋂ w, {q : (V → V → ℝ) × (V → ℝ) | ¬ G.graph.Adj v w → q.1 v w = 0}) := by
    ext q
    simp only [Adm, GraphCondBounds, GraphHarmonic, Set.mem_setOf_eq, Set.mem_inter_iff,
      Set.mem_iInter]
  rw [e]
  refine IsClosed.inter (isClosed_iInter fun v => isClosed_iInter fun w => ?_)
    (IsClosed.inter (isClosed_iInter fun v => ?_)
      (isClosed_iInter fun v => isClosed_iInter fun w => ?_))
  · by_cases hvw : G.graph.Adj v w
    · simp only [hvw, true_implies, Set.setOf_and]
      exact (isClosed_eq (hc v w) (hc w v)).inter
        ((isClosed_le continuous_const (hc v w)).inter (isClosed_le (hc v w) continuous_const))
    · simp only [hvw, false_implies, Set.setOf_true, isClosed_univ]
  · exact isClosed_eq (continuous_finsetSum _ fun w _ => (hc v w).mul ((hf w).sub (hf v)))
      continuous_const
  · by_cases hvw : G.graph.Adj v w
    · simp only [hvw, not_true_eq_false, false_implies, Set.setOf_true, isClosed_univ]
    · simp only [hvw, not_false_eq_true, true_implies]
      exact isClosed_eq (hc v w) continuous_const

theorem shiftPair_mem_adm (G : PeriodicPlaneGraph V) {Λ : ℝ} (z : Pt 2)
    {q : (V → V → ℝ) × (V → ℝ)} (hq : q ∈ Adm G Λ) : shiftPair G z q ∈ Adm G Λ := by
  obtain ⟨hb, hh, h0⟩ := hq
  refine ⟨fun v w hvw => hb _ _ ((G.shift_adj z v w).2 hvw), fun v => ?_,
    fun v w hvw => h0 _ _ (fun h => hvw ((G.shift_adj z v w).1 h))⟩
  have := hh (G.shift z v)
  rw [sum_neighbor_shift G z v] at this
  exact this

end JointAux

open JointAux Homogenization.Correctors

/-- **Theorem 1.5, Step 1, on `G`.** If `h` is stationary and almost surely harmonic for random
conductances in `[Λ⁻¹, Λ]`, there is a translation-invariant probability measure on pairs `(c', h')`,
carried by the pairs with `c'` in `[Λ⁻¹, Λ]` and `h'` `c'`-harmonic, whose second marginal is the law
of `h`. -/
theorem planar_joint_reduction (G : PeriodicPlaneGraph V) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (c : Ω → V → V → ℝ) (hcm : ∀ v w, Measurable fun ω => c ω v w)
    (h : Ω → V → ℝ) (hmeas : ∀ v, Measurable fun ω => h ω v)
    (hstat : ∀ z : Pt 2, P.map (fun ω v => h ω (G.shift z v)) = P.map h)
    (hch : ∀ᵐ ω ∂P, GraphCondBounds G.graph Λ (c ω) ∧ GraphHarmonic G.graph (c ω) (h ω)) :
    ∃ Q : Measure ((V → V → ℝ) × (V → ℝ)), IsProbabilityMeasure Q ∧
      (∀ z : Pt 2, Q.map (fun q => (shiftCond G z q.1, shiftFun G z q.2)) = Q) ∧
      (∀ᵐ q ∂Q, GraphCondBounds G.graph Λ q.1 ∧ GraphHarmonic G.graph q.1 q.2) ∧
      Q.map Prod.snd = P.map h := by
  classical
  have _ := hΛ
  haveI : Countable V := countable_vertices G
  -- the conductances, set to `0` off the edges
  set c' : Ω → V → V → ℝ := fun ω v w => if G.graph.Adj v w then c ω v w else 0 with hc'
  have hc'm : Measurable c' := by
    refine measurable_pi_iff.2 fun v => measurable_pi_iff.2 fun w => ?_
    by_cases hvw : G.graph.Adj v w
    · simp only [hc', hvw, if_true]; exact hcm v w
    · simp only [hc', hvw, if_false]; exact measurable_const
  have hhmeas : Measurable h := measurable_pi_iff.2 hmeas
  have hadm : ∀ᵐ ω ∂P, (c' ω, h ω) ∈ Adm G Λ := by
    filter_upwards [hch] with ω ⟨hb, hh⟩
    refine ⟨fun v w hvw => ?_, fun v => ?_, fun v w hvw => ?_⟩
    · simp only [hc', hvw, hvw.symm, if_true]; exact hb v w hvw
    · rw [← hh v]
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [SimpleGraph.mem_neighborFinset] at hw
      simp only [hc', hw, if_true]
    · simp only [hc', hvw, if_false]
  have hpair : ∀ z, Measurable fun ω => shiftPair G z (c' ω, h ω) := fun z =>
    (measurable_shiftPair G z).comp (hc'm.prodMk hhmeas)
  set L : Pt 2 → Measure ((V → V → ℝ) × (V → ℝ)) :=
    fun z => P.map fun ω => shiftPair G z (c' ω, h ω) with hL
  have hLprob : ∀ z, IsProbabilityMeasure (L z) := fun z =>
    Measure.isProbabilityMeasure_map (hpair z).aemeasurable
  set Pn : ℕ → Measure ((V → V → ℝ) × (V → ℝ)) :=
    fun n => ((cube 2 n).card : ENNReal)⁻¹ • ∑ z ∈ cube 2 n, L z with hPn
  have hcard0 : ∀ n, ((cube 2 n).card : ENNReal) ≠ 0 := fun n => by
    have : (0 : ℝ) < (cube 2 n).card := by rw [card_cube]; positivity
    exact_mod_cast (Nat.cast_pos.1 this).ne'
  have hPn_apply : ∀ n A, Pn n A = ((cube 2 n).card : ENNReal)⁻¹ * ∑ z ∈ cube 2 n, L z A := by
    intro n A
    simp only [hPn, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply, smul_eq_mul]
  have hPnprob : ∀ n, IsProbabilityMeasure (Pn n) := fun n => ⟨by
    rw [hPn_apply]
    simp only [measure_univ, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact ENNReal.inv_mul_cancel (hcard0 n) (ENNReal.natCast_ne_top _)⟩
  set Pn' : ℕ → ProbabilityMeasure ((V → V → ℝ) × (V → ℝ)) :=
    fun n => ⟨Pn n, hPnprob n⟩ with hPn'
  -- the closed set of admissible pairs
  have hFc : IsClosed (Adm G Λ) := isClosed_adm G Λ
  have hLF : ∀ z, L z (Adm G Λ)ᶜ = 0 := by
    intro z
    rw [hL, Measure.map_apply (hpair z) hFc.measurableSet.compl]
    refine measure_mono_null ?_ (ae_iff.1 hadm)
    intro ω hω hgood
    exact hω (shiftPair_mem_adm G z hgood)
  have hPnF : ∀ n, Pn n (Adm G Λ)ᶜ = 0 := fun n => by simp [hPn_apply, hLF]
  -- the second marginals
  have hLsnd : ∀ z, (L z).map Prod.snd = P.map h := by
    intro z
    rw [hL, Measure.map_map measurable_snd (hpair z)]
    exact hstat z
  have hPnsnd : ∀ n, (Pn n).map Prod.snd = P.map h := by
    intro n
    ext A hA
    rw [Measure.map_apply measurable_snd hA, hPn_apply]
    have : ∀ z, L z (Prod.snd ⁻¹' A) = (P.map h) A := fun z => by
      rw [← Measure.map_apply measurable_snd hA, hLsnd]
    simp only [this, Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
    rw [ENNReal.inv_mul_cancel (hcard0 n) (ENNReal.natCast_ne_top _), one_mul]
  -- tightness
  have hK₁ : IsCompact (Set.pi Set.univ fun _ : V =>
      Set.pi Set.univ fun _ : V => Set.Icc (0 : ℝ) Λ) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hΛ0 : (0 : ℝ) < Λ := by linarith
  have htight : IsTightMeasureSet
      {x | ∃ μ ∈ Set.range Pn', (μ : Measure ((V → V → ℝ) × (V → ℝ))) = x} := by
    apply IsTightMeasureSet.prodMk
    · rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
      intro ε _
      refine ⟨_, hK₁, ?_⟩
      rintro μ ⟨ν, ⟨μ', ⟨n, rfl⟩, rfl⟩, rfl⟩
      rw [Measure.fst_apply hK₁.isClosed.measurableSet.compl]
      refine le_of_eq_of_le ?_ bot_le
      refine measure_mono_null ?_ (hPnF n)
      intro q hq hqF
      apply hq
      intro v _ w _
      by_cases hvw : G.graph.Adj v w
      · obtain ⟨-, h1, h2⟩ := hqF.1 v w hvw
        exact ⟨le_trans (inv_nonneg.2 hΛ0.le) h1, h2⟩
      · rw [hqF.2.2 v w hvw]
        exact ⟨le_rfl, hΛ0.le⟩
    · refine (isTightMeasureSet_singleton (μ := P.map h)).subset ?_
      rintro μ ⟨ν, ⟨μ', ⟨n, rfl⟩, rfl⟩, rfl⟩
      exact Set.mem_singleton_iff.2 (hPnsnd n)
  -- a cluster point
  have hK := isCompact_closure_of_isTightMeasureSet htight
  obtain ⟨Q, -, hQ⟩ := hK.exists_clusterPt (f := map Pn' atTop)
    (le_principal_iff.2 (mem_map.2 (univ_mem' fun n => subset_closure ⟨n, rfl⟩)))
  have hQ' : MapClusterPt Q atTop Pn' := hQ
  have key : ∀ C : Set (ProbabilityMeasure ((V → V → ℝ) × (V → ℝ))), IsClosed C →
      ∀ N, (∀ n, N ≤ n → Pn' n ∈ C) → Q ∈ C := by
    intro C hC N hN
    exact closure_minimal (by rintro _ ⟨n, hn, rfl⟩; exact hN n hn) hC
      ((mapClusterPt_atTop_iff_forall_mem_closure.1 hQ') N)
  refine ⟨Q, inferInstance, ?_, ?_, ?_⟩
  · -- invariance under translations
    intro y
    change (Q : Measure _).map (shiftPair G y) = Q
    have hint : ∀ f : BoundedContinuousFunction ((V → V → ℝ) × (V → ℝ)) ℝ,
        ∫ q, f (shiftPair G y q) ∂(Q : Measure _) = ∫ q, f q ∂(Q : Measure _) := by
      intro f
      refine eq_of_forall_dist_le fun ε hε => ?_
      set fy := f.compContinuous ⟨shiftPair G y, continuous_shiftPair G y⟩ with hfy
      set m := ⌈‖y‖⌉₊ with hm
      set N := max m ⌈8 * m * ‖f‖ / ε⌉₊ with hNdef
      have hC : IsClosed {μ : ProbabilityMeasure ((V → V → ℝ) × (V → ℝ)) |
          |∫ q, fy q ∂(μ : Measure _) - ∫ q, f q ∂(μ : Measure _)| ≤ ε} :=
        isClosed_le (continuous_abs.comp
          ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction fy).sub
            (ProbabilityMeasure.continuous_integral_boundedContinuousFunction f)))
          continuous_const
      have hmem := key _ hC N (fun n hn => by
        simp only [Set.mem_setOf_eq, hPn']
        change |∫ q, fy q ∂(Pn n) - ∫ q, f q ∂(Pn n)| ≤ ε
        rw [hPn, integral_avg _ _ _ (fun z => fy.integrable _),
          integral_avg _ _ _ (fun z => f.integrable _)]
        have hI : ∀ z, ∫ q, fy q ∂(L z) = ∫ ω, f (shiftPair G (y + z) (c' ω, h ω)) ∂P :=
          fun z => by
            rw [hL, integral_map (hpair z).aemeasurable fy.continuous.aestronglyMeasurable]
            simp [hfy, shiftPair_shiftPair]
        have hI' : ∀ z, ∫ q, f q ∂(L z) = ∫ ω, f (shiftPair G z (c' ω, h ω)) ∂P := fun z => by
          rw [hL, integral_map (hpair z).aemeasurable f.continuous.aestronglyMeasurable]
        simp only [hI, hI']
        have hbd : ∀ w, |∫ ω, f (shiftPair G w (c' ω, h ω)) ∂P| ≤ ‖f‖ := fun w => by
          rw [← Real.norm_eq_abs]
          refine (norm_integral_le_of_norm_le_const (C := ‖f‖)
            (Eventually.of_forall fun ω => f.norm_coe_le_norm _)).trans ?_
          simp
        have hmn : m ≤ n := (le_max_left _ _).trans hn
        refine (avg_shift_bound _ hbd y m n (Nat.le_ceil _) hmn).trans ?_
        rw [div_le_iff₀ (by positivity)]
        have h1 : 8 * (m : ℝ) * ‖f‖ / ε ≤ n := by
          refine (Nat.le_ceil _).trans ?_
          exact_mod_cast (le_max_right _ _).trans hn
        rw [div_le_iff₀ hε] at h1
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        nlinarith)
      rw [Real.dist_eq]
      exact hmem
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
    rw [integral_map (measurable_shiftPair G y).aemeasurable f.continuous.aestronglyMeasurable]
    exact hint f
  · -- the support
    have hLf : Tendsto (id : ProbabilityMeasure ((V → V → ℝ) × (V → ℝ)) → _)
        (𝓝 Q ⊓ map Pn' atTop) (𝓝 Q) := tendsto_id.mono_left inf_le_left
    haveI : NeBot (𝓝 Q ⊓ map Pn' atTop) := hQ
    have h1 := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hLf hFc.isOpen_compl
    have h2 : (𝓝 Q ⊓ map Pn' atTop).liminf
        (fun μ => ((id μ : ProbabilityMeasure _) : Measure _) (Adm G Λ)ᶜ) = 0 := by
      have : ∀ᶠ μ in 𝓝 Q ⊓ map Pn' atTop,
          ((id μ : ProbabilityMeasure ((V → V → ℝ) × (V → ℝ))) : Measure _) (Adm G Λ)ᶜ = 0 :=
        Filter.mem_inf_of_right (mem_map.2 (univ_mem' fun n => hPnF n))
      rw [Filter.liminf_congr this, liminf_const]
    rw [h2, nonpos_iff_eq_zero] at h1
    filter_upwards [ae_iff.2 h1] with q hq
    exact ⟨hq.1, hq.2.1⟩
  · -- the second marginal
    set μh : ProbabilityMeasure (V → ℝ) :=
      ⟨P.map h, Measure.isProbabilityMeasure_map hhmeas.aemeasurable⟩ with hμh
    have hC : IsClosed {μ : ProbabilityMeasure ((V → V → ℝ) × (V → ℝ)) |
        μ.map measurable_snd.aemeasurable = μh} :=
      isClosed_eq (ProbabilityMeasure.continuous_map continuous_snd) continuous_const
    have hmem := key _ hC 0 (fun n _ => by
      apply Subtype.ext
      change (Pn n).map Prod.snd = P.map h
      exact hPnsnd n)
    have := congrArg (fun μ : ProbabilityMeasure (V → ℝ) => (μ : Measure (V → ℝ))) hmem
    simpa [hμh] using this

end StationaryHarmonic.Lattice.PlanarPeriodic
