import StationaryHarmonic.Homogenization.Construction

/-!
# Section 6.2: the random construction and Theorem 1.6

Paper: Section 6.2, proof of Theorem 1.6: the Haar measure on
`ℤ_[2]`, "almost surely these numbers are all finite", joint stationarity ("Translating by `z` ...
preserves their joint law"), the reduction to `d = 3`, and Theorem 1.6 itself (stated in
Section 1.3). The deterministic part of the construction is in `Construction.lean`. The numbers in this file (Section 6.2, Remark 6.8) are those of the text this proof was first written from, not of the paper.

| Lean | Paper |
| --- | --- |
| `haar2_add_int` | the Haar measure is invariant under adding integers |
| `construction_ae` | "almost surely these numbers are all finite" (`ζ_i ∉ ℤ`) |
| `P3_shift` | "which preserves their joint law" |
| `theorem_1_5_ii_three` | the case `d = 3`, for the construction |
| `extend_dim` | "for `d > 3`, extend `h` and the conductances ... constant in the other coordinates" |
| `theorem_1_6_construction` | **Theorem 1.6** |

Helpers (namespace `CounterexampleAux`): the instances saying that `haar2` is an additive Haar probability
measure without atoms; the measurability of `ζ ↦ ν_2(s - ζ)` and `ζ ↦ [s - ζ]_{2^k}`, hence of
`(ζ, σ) ↦ h(x)`; the invariance of a uniform sign under a flip; `ValidDirs stdDirs`; and the
projection `ℤ^d → ℤ^{d₀}` onto the first `d₀` coordinates used in `extend_dim`.
-/

noncomputable section

open Finset MeasureTheory Filter Topology

namespace StationaryHarmonic.Homogenization

open LSA

namespace CounterexampleAux

/-! ### The Haar measure on `ℤ_[2]` -/

instance haar2_isAddHaarMeasure : haar2.IsAddHaarMeasure := by
  unfold haar2; infer_instance

instance haar2_isProbabilityMeasure : IsProbabilityMeasure haar2 :=
  ⟨by rw [haar2, ← TopologicalSpace.PositiveCompacts.coe_top, Measure.addHaarMeasure_self]⟩

/-- `0` is not isolated in `ℤ_[2]`: `2^n → 0`. -/
instance nhdsNE_zero_neBot : (𝓝[≠] (0 : ℤ_[2])).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot]
  have ht : Tendsto (fun n : ℕ => (2 : ℤ_[2]) ^ n) atTop (𝓝 0) := by
    apply tendsto_pow_atTop_nhds_zero_of_norm_lt_one
    have := PadicInt.norm_p (p := 2)
    push_cast at this
    rw [this]; norm_num
  exact mem_closure_of_tendsto ht (Eventually.of_forall fun n => pow_ne_zero n two_ne_zero)

/-- The Haar measure on `ℤ_[2]` has no atoms. -/
instance haar2_nullSingleton : NullSingletonClass haar2 := inferInstance

instance P3_isProbabilityMeasure : IsProbabilityMeasure P3 := by
  unfold P3; infer_instance

end CounterexampleAux

open CounterexampleAux

/-- The Haar probability measure on `ℤ_[2]` is invariant under adding integers. -/
theorem haar2_add_int (n : ℤ) : haar2.map (fun z => z + (n : ℤ_[2])) = haar2 := by
  have := map_add_left_eq_self haar2 (n : ℤ_[2])
  simpa only [add_comm] using this

/-- Almost surely the numbers `r_i(s)` are all finite: no `ζ_i` is an integer. -/
theorem construction_ae : ∀ᵐ ω ∂P3, ∀ (i : Fin 3) (s : ℤ), (s : ℤ_[2]) ≠ ω.1 i := by
  rw [ae_all_iff]
  intro i
  rw [ae_all_iff]
  intro s
  have h1 : ∀ᵐ ζ ∂(Measure.pi fun _ : Fin 3 => haar2), ζ i ≠ (s : ℤ_[2]) :=
    Measure.ae_eval_ne (fun _ : Fin 3 => haar2) i _
  have h2 := (Measure.quasiMeasurePreserving_fst (μ := Measure.pi fun _ : Fin 3 => haar2)
    (ν := Measure.pi fun _ : Fin 3 => (PMF.uniformOfFintype Bool).toMeasure)).ae h1
  unfold P3
  filter_upwards [h2] with ω hω using Ne.symm hω

namespace CounterexampleAux

/-- A uniform sign is invariant under a flip. -/
theorem unifBool_map_not : (PMF.uniformOfFintype Bool).toMeasure.map (fun b => !b) =
    (PMF.uniformOfFintype Bool).toMeasure := by
  ext s hs
  rw [Measure.map_apply (measurable_of_countable _) hs, PMF.toMeasure_apply_fintype,
    PMF.toMeasure_apply_fintype]
  simp only [Fintype.sum_bool, Set.indicator, Set.mem_preimage, Bool.not_true, Bool.not_false,
    PMF.uniformOfFintype_apply]
  rw [add_comm]
  rfl

end CounterexampleAux

/-- "... which preserves their joint law." -/
theorem P3_shift (z : Pt 3) :
    P3.map (fun ω : Omega3 => ((fun i => ω.1 i - (uLin i z : ℤ_[2])),
      (fun i => if Even (z (i + 1)) then ω.2 i else !ω.2 i))) = P3 := by
  have hz : ∀ i : Fin 3, haar2.map (fun t => t - (uLin i z : ℤ_[2])) = haar2 := fun i => by
    have := haar2_add_int (-uLin i z)
    simpa only [Int.cast_neg, ← sub_eq_add_neg] using this
  have hb : ∀ i : Fin 3, (PMF.uniformOfFintype Bool).toMeasure.map
      (fun b => if Even (z (i + 1)) then b else !b) = (PMF.uniformOfFintype Bool).toMeasure := by
    intro i
    by_cases he : Even (z (i + 1))
    · simp only [he, if_true]; exact Measure.map_id'
    · simp only [he, if_false]; exact unifBool_map_not
  have hzm : ∀ i : Fin 3, Measurable fun t : ℤ_[2] => t - (uLin i z : ℤ_[2]) :=
    fun i => (continuous_sub_right _).measurable
  have hbm : ∀ i : Fin 3, Measurable fun b : Bool => if Even (z (i + 1)) then b else !b :=
    fun i => measurable_of_countable _
  have hF := Measure.pi_map_pi (μ := fun _ : Fin 3 => haar2)
    (f := fun i t => t - (uLin i z : ℤ_[2])) (fun i => (hzm i).aemeasurable)
  have hG := Measure.pi_map_pi (μ := fun _ : Fin 3 => (PMF.uniformOfFintype Bool).toMeasure)
    (f := fun i b => if Even (z (i + 1)) then b else !b) (fun i => (hbm i).aemeasurable)
  simp only [hz, hb] at hF hG
  have e : (fun ω : Omega3 => ((fun i => ω.1 i - (uLin i z : ℤ_[2])),
      (fun i => if Even (z (i + 1)) then ω.2 i else !ω.2 i))) =
      Prod.map (fun (ζ : Fin 3 → ℤ_[2]) i => ζ i - (uLin i z : ℤ_[2]))
        (fun (σ : Fin 3 → Bool) i => if Even (z (i + 1)) then σ i else !σ i) := rfl
  rw [e, P3, ← Measure.map_prod_map _ _
    (measurable_pi_lambda (fun (ζ : Fin 3 → ℤ_[2]) i => ζ i - (uLin i z : ℤ_[2])) fun i =>
      (hzm i).comp (measurable_pi_apply i))
    (measurable_pi_lambda (fun (σ : Fin 3 → Bool) i => if Even (z (i + 1)) then σ i else !σ i)
      fun i => (hbm i).comp (measurable_pi_apply i)), hF, hG]

namespace CounterexampleAux

/-! ### Measurability of the construction -/

theorem toZModPow_eq_of_norm_lt (k : ℕ) {a b : ℤ_[2]} (hab : ‖a - b‖ < (2 : ℝ) ^ (-(k : ℤ))) :
    PadicInt.toZModPow k a = PadicInt.toZModPow k b := by
  have hmem : a - b ∈ Ideal.span {((2 : ℕ) : ℤ_[2]) ^ k} :=
    (PadicInt.norm_le_pow_iff_mem_span_pow (a - b) k).1 (by exact_mod_cast hab.le)
  rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, sub_eq_zero] at hmem
  exact hmem

/-- `ζ ↦ [s - ζ]_{2^k}` is locally constant, hence measurable. -/
theorem measurable_residue_sub (k : ℕ) (s : ℤ) :
    Measurable fun z : ℤ_[2] => residue k ((s : ℤ_[2]) - z) := by
  apply measurable_to_countable'
  intro m
  apply IsOpen.measurableSet
  rw [Metric.isOpen_iff]
  intro z hz
  refine ⟨(2 : ℝ) ^ (-(k : ℤ)), by positivity, fun z' hz' => ?_⟩
  simp only [Set.mem_preimage, Set.mem_singleton_iff, residue] at hz ⊢
  rw [← hz]
  congr 1
  apply toZModPow_eq_of_norm_lt
  rw [Metric.mem_ball, dist_eq_norm] at hz'
  rwa [sub_sub_sub_cancel_left, norm_sub_rev]

/-- `ζ ↦ ν_2(s - ζ)`: its fibres are `{s}` (for `0`) and the spheres `‖s - ζ‖ = 2^{-n}`. -/
theorem measurable_nu2_sub (s : ℤ) : Measurable fun z : ℤ_[2] => nu2 ((s : ℤ_[2]) - z) := by
  apply measurable_to_countable'
  intro n
  have : (fun z : ℤ_[2] => nu2 ((s : ℤ_[2]) - z)) ⁻¹' {n} =
      ({z | (s : ℤ_[2]) - z = 0} ∩ {_z | n = 0}) ∪
        ({z | (s : ℤ_[2]) - z ≠ 0} ∩ {z | ‖(s : ℤ_[2]) - z‖ = (2 : ℝ) ^ (-(n : ℤ))}) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_inter_iff,
      Set.mem_setOf_eq, nu2]
    by_cases hz : (s : ℤ_[2]) - z = 0
    · simp [hz, eq_comm]
    · rw [PadicInt.norm_eq_zpow_neg_valuation hz]
      simp only [hz, false_and, false_or, ne_eq, not_false_eq_true, true_and]
      push_cast
      constructor
      · rintro rfl; rfl
      · intro he
        have := zpow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num) he
        omega
  rw [this]
  refine MeasurableSet.union (MeasurableSet.inter ?_ (MeasurableSet.const _))
    (MeasurableSet.inter ?_ ?_)
  · exact (isClosed_eq (by fun_prop) continuous_const).measurableSet
  · exact (isClosed_eq (by fun_prop) continuous_const).measurableSet.compl
  · exact (isClosed_eq (by fun_prop) continuous_const).measurableSet

theorem measurable_rTop (x : Pt 3) : Measurable fun ζ : Fin 3 → ℤ_[2] => rTop ζ x := by
  have h1 : Measurable fun ζ : Fin 3 → ℤ_[2] => fun i => rIdx ζ i (uLin i x) :=
    measurable_pi_lambda _ fun i =>
      (measurable_from_nat (f := fun n => 3 * n + (i.val + 1))).comp
        ((measurable_nu2_sub _).comp (measurable_pi_apply i))
  exact (measurable_of_countable (fun r : Fin 3 → ℕ => Finset.univ.sup r)).comp h1

/-- `h(x)` with `r(x)` replaced by `r`. -/
def hR (A : ℝ) (x : Pt 3) (r : ℕ) (ω : Omega3) : ℝ :=
  signOf (ω.2 ⟨(r + 2) % 3, Nat.mod_lt _ (by norm_num)⟩) *
    (-1 : ℝ) ^ (x (⟨(r + 2) % 3, Nat.mod_lt _ (by norm_num)⟩ + 1)) *
    mu ^ (A * (2 : ℝ) ^ ((r : ℝ) / 3) +
      (((residue ((r - 1) / 3 + 1) ((uLin (⟨(r + 2) % 3, Nat.mod_lt _ (by norm_num)⟩ + 1) x :
          ℤ_[2]) - ω.1 (⟨(r + 2) % 3, Nat.mod_lt _ (by norm_num)⟩ + 1)) : ℕ) : ℝ) +
        ((residue ((r - 1) / 3 + 1) ((uLin (⟨(r + 2) % 3, Nat.mod_lt _ (by norm_num)⟩ + 2) x :
          ℤ_[2]) - ω.1 (⟨(r + 2) % 3, Nat.mod_lt _ (by norm_num)⟩ + 2)) : ℕ) : ℝ)) / 2)

theorem measurable_hR (A : ℝ) (x : Pt 3) (r : ℕ) : Measurable (hR A x r) := by
  unfold hR
  have hs : Measurable fun ω : Omega3 => signOf (ω.2 ⟨(r + 2) % 3, Nat.mod_lt _ (by norm_num)⟩) :=
    (measurable_of_countable signOf).comp ((measurable_pi_apply _).comp measurable_snd)
  have hres : ∀ (k : ℕ) (s : ℤ) (i : Fin 3),
      Measurable fun ω : Omega3 => ((residue k ((s : ℤ_[2]) - ω.1 i) : ℕ) : ℝ) :=
    fun k s i => measurable_from_nat.comp
      ((measurable_residue_sub k s).comp ((measurable_pi_apply i).comp measurable_fst))
  have h1 := hres ((r - 1) / 3 + 1) (uLin (⟨(r + 2) % 3, Nat.mod_lt _ (by norm_num)⟩ + 1) x)
    (⟨(r + 2) % 3, Nat.mod_lt _ (by norm_num)⟩ + 1)
  have h2 := hres ((r - 1) / 3 + 1) (uLin (⟨(r + 2) % 3, Nat.mod_lt _ (by norm_num)⟩ + 2) x)
    (⟨(r + 2) % 3, Nat.mod_lt _ (by norm_num)⟩ + 2)
  exact (hs.mul measurable_const).mul (measurable_const.pow
    (measurable_const.add ((h1.add h2).div_const _)))

/-- `ω ↦ h(x)` is measurable. -/
theorem measurable_hCons (A : ℝ) (x : Pt 3) : Measurable fun ω : Omega3 => hCons A ω.1 ω.2 x := by
  have h1 : Measurable fun p : Omega3 × ℕ => hR A x p.2 p.1 := by
    apply measurable_from_prod_countable_left
    intro r
    exact measurable_hR A x r
  have h2 : Measurable fun ω : Omega3 => (ω, rTop ω.1 x) :=
    measurable_id.prodMk ((measurable_rTop x).comp measurable_fst)
  have h3 := h1.comp h2
  have e : ((fun p : Omega3 × ℕ => hR A x p.2 p.1) ∘ fun ω : Omega3 => (ω, rTop ω.1 x)) =
      fun ω => hCons A ω.1 ω.2 x := by
    funext ω; rfl
  rwa [e] at h3

/-! ### The case `d = 3` -/

theorem validDirs_std : ValidDirs stdDirs := by
  refine ⟨?_, ?_⟩
  · intro a b hab
    have h0 := congrFun hab 0
    have h1 := congrFun hab 1
    have h2 := congrFun hab 2
    clear hab
    fin_cases a <;> fin_cases b <;> simp [stdDirs, unitVec] at h0 h1 h2 ⊢
  · intro k
    fin_cases k
    exacts [⟨0, .inl rfl⟩, ⟨1, .inl rfl⟩, ⟨2, .inl rfl⟩, ⟨0, .inr rfl⟩, ⟨1, .inr rfl⟩,
      ⟨2, .inr rfl⟩]

/-- No `ζ_i` is an integer (the event of `construction_ae`). -/
def NoInt (ω : Omega3) : Prop := ∀ (i : Fin 3) (s : ℤ), (s : ℤ_[2]) ≠ ω.1 i

theorem measurableSet_noInt : MeasurableSet {ω : Omega3 | NoInt ω} := by
  simp only [NoInt, Set.setOf_forall]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun s => ?_
  have : {ω : Omega3 | (s : ℤ_[2]) ≠ ω.1 i} = (fun ω : Omega3 => ω.1 i) ⁻¹' {(s : ℤ_[2])}ᶜ := by
    ext ω; simp [eq_comm]
  rw [this]
  exact ((measurable_pi_apply i).comp measurable_fst) (measurableSet_singleton _).compl

/-- The event is invariant under the translation of `(ζ, σ)`. -/
theorem noInt_shift (z : Pt 3) (ω : Omega3) :
    NoInt ((fun i => ω.1 i - (uLin i z : ℤ_[2])),
      (fun i => if Even (z (i + 1)) then ω.2 i else !ω.2 i)) ↔ NoInt ω := by
  constructor
  · intro h i s hs
    apply h i (s - uLin i z)
    push_cast
    rw [hs]
  · intro h i s hs
    apply h i (s + uLin i z)
    push_cast
    rw [hs]
    ring

theorem one_sub_inv_le {Λ : ℝ} (hΛ : 1 < Λ) : 1 - Λ⁻¹ ≤ Λ - 1 := by
  have hΛ0 : 0 < Λ := by linarith
  have h1 : Λ * Λ⁻¹ = 1 := mul_inv_cancel₀ hΛ0.ne'
  nlinarith [mul_nonneg (inv_pos.2 hΛ0).le (sq_nonneg (Λ - 1))]

theorem five_lt_mu : 5 < mu := by
  have : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  unfold mu; linarith

end CounterexampleAux

/-- **Theorem 1.6 for `d = 3`, by the construction**: for `λ > 1` there are `M ≥ 1`,
`A > (M + 2)/(2^{1/3} - 1)` and random conductances `c` on `Omega3` such that, for
`h = hCons A ζ σ`, `(c, h)` is jointly stationary under `P3`, `λ⁻¹ < c < λ`, and `h` is almost
surely `c`-harmonic and not constant. -/
theorem theorem_1_5_ii_three {Λ : ℝ} (hΛ : 1 < Λ) :
    ∃ M : ℕ, 1 ≤ M ∧ ∃ A : ℝ, (M + 2) / ((2 : ℝ) ^ ((1 : ℝ) / 3) - 1) < A ∧
      ∃ c : Omega3 → Pt 3 → Fin 3 → ℝ, (∀ x j, Measurable fun ω => c ω x j) ∧
        (∀ x, Measurable fun ω : Omega3 => hCons A ω.1 ω.2 x) ∧
        (∀ z : Pt 3, P3.map (fun ω => (shiftC z (c ω), shiftF z (hCons A ω.1 ω.2))) =
          P3.map (fun ω => (c ω, hCons A ω.1 ω.2))) ∧
        (∀ ω x j, Λ⁻¹ < c ω x j ∧ c ω x j < Λ) ∧
        (∀ᵐ ω ∂P3, CHarmonic (c ω) (hCons A ω.1 ω.2)) ∧
        ∀ᵐ ω ∂P3, ∃ x, hCons A ω.1 ω.2 x ≠ hCons A ω.1 ω.2 0 := by
  classical
  have hmu5 := five_lt_mu
  have hmu1 : 1 < mu := by linarith
  have hmu0 : 0 < mu := by linarith
  have hK0 : 0 < (1 - 5 / mu) * (1 - 1 / mu) :=
    mul_pos (by rw [sub_pos, div_lt_one hmu0]; exact hmu5) (by rw [sub_pos, div_lt_one hmu0]; linarith)
  have hΛ0 : 0 < Λ := by linarith
  have hε : 0 < 1 - Λ⁻¹ := by rw [sub_pos]; exact inv_lt_one_of_one_lt₀ hΛ
  -- "For `M` large, `β < min{1 - λ⁻¹, λ - 1}`"
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (10 / ((1 - Λ⁻¹) * ((1 - 5 / mu) * (1 - 1 / mu)))) hmu1
  obtain ⟨M, hM, hMn⟩ : ∃ M : ℕ, 1 ≤ M ∧
      10 / ((1 - Λ⁻¹) * ((1 - 5 / mu) * (1 - 1 / mu))) < mu ^ M :=
    ⟨max n 1, le_max_right _ _, hn.trans_le (pow_le_pow_right₀ hmu1.le (le_max_left _ _))⟩
  have hη0 : 0 < 10 * (mu ^ M)⁻¹ := by positivity
  have hβΛ : 10 * (mu ^ M)⁻¹ / ((1 - 5 / mu) * (1 - 1 / mu)) < 1 - Λ⁻¹ := by
    rw [div_lt_iff₀ hK0, ← div_eq_mul_inv, div_lt_iff₀ (by positivity)]
    have := (div_lt_iff₀ (mul_pos hε hK0)).1 hMn
    linarith
  have hβ1 : 10 * (mu ^ M)⁻¹ / ((1 - 5 / mu) * (1 - 1 / mu)) < 1 :=
    hβΛ.trans (by linarith [inv_pos.2 hΛ0])
  have h2pos : 0 < (2 : ℝ) ^ ((1 : ℝ) / 3) - 1 := by
    rw [sub_pos]; exact Real.one_lt_rpow (by norm_num) (by norm_num)
  set A : ℝ := (M + 2) / ((2 : ℝ) ^ ((1 : ℝ) / 3) - 1) + 1 with hAdef
  have hA : (M + 2) / ((2 : ℝ) ^ ((1 : ℝ) / 3) - 1) < A := lt_add_one _
  have hA0 : 0 < A := lt_of_le_of_lt (div_nonneg (by positivity) h2pos.le) hA
  -- Lemma 6.6 with `θ = μ`, `η = 10 μ^{-M}`
  obtain ⟨Φ, hΦm, hΦ⟩ := lemma_6_6 hmu5 hη0 hβ1 stdDirs validDirs_std
  have hhyp : ∀ ω, NoInt ω → (∀ x, 1 ≤ |hCons A ω.1 ω.2 x|) ∧
      ∀ x, mu * |hCons A ω.1 ω.2 x| ≤ |hCons A ω.1 ω.2 (parent stdDirs (hCons A ω.1 ω.2) x)| ∧
        6 * |discreteLaplacian (hCons A ω.1 ω.2) x| ≤
          10 * (mu ^ M)⁻¹ * |hCons A ω.1 ω.2 (parent stdDirs (hCons A ω.1 ω.2) x)| :=
    fun ω hω => ⟨fun x => by
        obtain ⟨_, -, -, -, h1⟩ := construction_exponent hA0 ω.1 hω ω.2 x; exact h1,
      fun x => construction_eq_6_4 hM hA ω.1 hω ω.2 stdDirs validDirs_std x⟩
  -- the conductances: `Φ(h)` on the almost sure event `ζ_i ∉ ℤ`, and `1` elsewhere
  let c : Omega3 → Pt 3 → Fin 3 → ℝ := fun ω =>
    if NoInt ω then Φ (hCons A ω.1 ω.2) else fun _ _ => 1
  have hHm : Measurable fun ω : Omega3 => hCons A ω.1 ω.2 :=
    measurable_pi_lambda _ fun x => measurable_hCons A x
  have hcm : Measurable c := Measurable.ite measurableSet_noInt (hΦm.comp hHm) measurable_const
  refine ⟨M, hM, A, hA, c, fun x j => (measurable_pi_apply j).comp ((measurable_pi_apply x).comp hcm),
    fun x => measurable_hCons A x, ?_, ?_, ?_, ?_⟩
  · -- joint stationarity
    intro z
    let T : Omega3 → Omega3 := fun ω => ((fun i => ω.1 i - (uLin i z : ℤ_[2])),
      (fun i => if Even (z (i + 1)) then ω.2 i else !ω.2 i))
    have hTm : Measurable T := by
      refine Measurable.prodMk (measurable_pi_lambda _ fun i => ?_)
        (measurable_pi_lambda _ fun i => ?_)
      · exact ((continuous_sub_right _).measurable).comp ((measurable_pi_apply i).comp measurable_fst)
      · exact (measurable_of_countable (fun b : Bool => if Even (z (i + 1)) then b else !b)).comp
          ((measurable_pi_apply i).comp measurable_snd)
    have hpt : (fun ω => (shiftC z (c ω), shiftF z (hCons A ω.1 ω.2))) =
        (fun ω => (c ω, hCons A ω.1 ω.2)) ∘ T := by
      funext ω
      have hh : shiftF z (hCons A ω.1 ω.2) = hCons A (T ω).1 (T ω).2 :=
        funext fun x => construction_shift A ω.1 ω.2 z x
      simp only [Function.comp_apply, Prod.mk.injEq]
      refine ⟨?_, hh⟩
      by_cases hω : NoInt ω
      · have hTω : NoInt (T ω) := (noInt_shift z ω).2 hω
        simp only [c, if_pos hω, if_pos hTω]
        rw [← hh]
        exact ((hΦ _ (hhyp ω hω).1 (hhyp ω hω).2).2.2 z).symm
      · have hTω : ¬ NoInt (T ω) := fun h => hω ((noInt_shift z ω).1 h)
        simp only [c, if_neg hω, if_neg hTω]
        rfl
    rw [hpt, ← Measure.map_map (hcm.prodMk hHm) hTm]
    congr 1
    exact P3_shift z
  · -- `λ⁻¹ < c < λ`
    intro ω x j
    by_cases hω : NoInt ω
    · have hb := abs_le.1 ((hΦ _ (hhyp ω hω).1 (hhyp ω hω).2).1 x j)
      have hΛ2 := one_sub_inv_le hΛ
      simp only [c, if_pos hω]
      constructor <;> linarith [hb.1, hb.2]
    · simp only [c, if_neg hω]
      exact ⟨inv_lt_one_of_one_lt₀ hΛ, hΛ⟩
  · -- `h` is almost surely `c`-harmonic
    filter_upwards [construction_ae] with ω hω
    have hω' : NoInt ω := hω
    simp only [c, if_pos hω']
    exact (hΦ _ (hhyp ω hω').1 (hhyp ω hω').2).2.1
  · -- "Since `|h(p(x))| > |h(x)|`, `h` is not constant"
    filter_upwards [construction_ae] with ω hω
    refine ⟨parent stdDirs (hCons A ω.1 ω.2) 0, fun he => ?_⟩
    have h1 := ((hhyp ω hω).2 0).1
    have h2 := (hhyp ω hω).1 0
    rw [he] at h1
    nlinarith

namespace CounterexampleAux

variable {d₀ d : ℕ}

/-- The projection `ℤ^d → ℤ^{d₀}` onto the first `d₀` coordinates. -/
def proj (hdd : d₀ ≤ d) (x : Pt d) : Pt d₀ := fun i => x (Fin.castLE hdd i)

theorem proj_add (hdd : d₀ ≤ d) (x y : Pt d) : proj hdd (x + y) = proj hdd x + proj hdd y := rfl

theorem proj_sub (hdd : d₀ ≤ d) (x y : Pt d) : proj hdd (x - y) = proj hdd x - proj hdd y := rfl

theorem proj_unitVec_castLE (hdd : d₀ ≤ d) (j : Fin d₀) :
    proj hdd (unitVec (Fin.castLE hdd j)) = unitVec j := by
  funext i
  simp [proj, unitVec, Pi.single_apply, (Fin.castLE_injective hdd).eq_iff]

theorem proj_unitVec_of_not_lt (hdd : d₀ ≤ d) (j : Fin d) (hj : ¬ j.val < d₀) :
    proj hdd (unitVec j) = 0 := by
  funext i
  simp only [proj, unitVec, Pi.single_apply, Pi.zero_apply]
  rw [if_neg]
  intro hij
  apply hj
  rw [← hij, Fin.val_castLE]
  exact i.isLt

/-- The embedding `ℤ^{d₀} → ℤ^d`, with `0` in the other coordinates. -/
def emb (d : ℕ) (x : Pt d₀) : Pt d := fun i => if hi : i.val < d₀ then x ⟨i.val, hi⟩ else 0

theorem proj_emb (hdd : d₀ ≤ d) (x : Pt d₀) : proj hdd (emb d x) = x := by
  funext i
  simp [proj, emb]

end CounterexampleAux

/-- The extension of `extend_dim` below, with the bounds `λ⁻¹ < c < λ` assumed, and concluded, only
almost surely; this is the form used for Remark 6.8 in dimension `d > 4`. -/
theorem extend_dim_ae {d₀ d : ℕ} (hdd : d₀ ≤ d) {Λ : ℝ} (hΛ : 1 < Λ) {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (c : Ω → Pt d₀ → Fin d₀ → ℝ)
    (h : Ω → Pt d₀ → ℝ) (hcm : ∀ x j, Measurable fun ω => c ω x j)
    (hhm : ∀ x, Measurable fun ω => h ω x)
    (hjoint : ∀ z : Pt d₀, P.map (fun ω => (shiftC z (c ω), shiftF z (h ω))) =
      P.map (fun ω => (c ω, h ω)))
    (hbd : ∀ᵐ ω ∂P, ∀ x j, Λ⁻¹ < c ω x j ∧ c ω x j < Λ)
    (hharm : ∀ᵐ ω ∂P, CHarmonic (c ω) (h ω))
    (hnc : ∀ᵐ ω ∂P, ∃ x, h ω x ≠ h ω 0) :
    ∃ (c' : Ω → Pt d → Fin d → ℝ) (h' : Ω → Pt d → ℝ),
      (∀ ω x, h' ω x = h ω (fun i => x (Fin.castLE hdd i))) ∧
      (∀ ω x j, c' ω x j =
        if hj : j.val < d₀ then c ω (fun i => x (Fin.castLE hdd i)) ⟨j.val, hj⟩ else 1) ∧
      (∀ x j, Measurable fun ω => c' ω x j) ∧ (∀ x, Measurable fun ω => h' ω x) ∧
      (∀ z : Pt d, P.map (fun ω => (shiftC z (c' ω), shiftF z (h' ω))) =
        P.map (fun ω => (c' ω, h' ω))) ∧
      (∀ᵐ ω ∂P, ∀ x j, Λ⁻¹ < c' ω x j ∧ c' ω x j < Λ) ∧ (∀ᵐ ω ∂P, CHarmonic (c' ω) (h' ω)) ∧
      ∀ᵐ ω ∂P, ∃ x, h' ω x ≠ h' ω 0 := by
  refine ⟨fun ω x j => if hj : j.val < d₀ then c ω (proj hdd x) ⟨j.val, hj⟩ else 1,
    fun ω x => h ω (proj hdd x), fun ω x => rfl, fun ω x j => rfl, ?_, fun x => hhm _, ?_, ?_, ?_,
    ?_⟩
  · intro x j
    by_cases hj : j.val < d₀
    · simp only [dif_pos hj]; exact hcm _ _
    · simp only [dif_neg hj]; exact measurable_const
  · -- joint stationarity, from that in dimension `d₀`
    intro z
    let Ext : (Pt d₀ → Fin d₀ → ℝ) × (Pt d₀ → ℝ) → (Pt d → Fin d → ℝ) × (Pt d → ℝ) := fun p =>
      (fun x j => if hj : j.val < d₀ then p.1 (proj hdd x) ⟨j.val, hj⟩ else 1,
        fun x => p.2 (proj hdd x))
    have hExt : Measurable Ext := by
      refine Measurable.prodMk (measurable_pi_lambda _ fun x => measurable_pi_lambda _ fun j => ?_)
        (measurable_pi_lambda _ fun x => (measurable_pi_apply _).comp measurable_snd)
      by_cases hj : j.val < d₀
      · simp only [dif_pos hj]
        exact (measurable_pi_apply _).comp ((measurable_pi_apply _).comp measurable_fst)
      · simp only [dif_neg hj]; exact measurable_const
    have hF : ∀ z' : Pt d₀, Measurable fun ω => (shiftC z' (c ω), shiftF z' (h ω)) := fun z' =>
      Measurable.prodMk (measurable_pi_lambda _ fun x => measurable_pi_lambda _ fun j => hcm _ _)
        (measurable_pi_lambda _ fun x => hhm _)
    have hF0 : Measurable fun ω => (c ω, h ω) :=
      Measurable.prodMk (measurable_pi_lambda _ fun x => measurable_pi_lambda _ fun j => hcm _ _)
        (measurable_pi_lambda _ fun x => hhm _)
    change P.map (Ext ∘ fun ω => (shiftC (proj hdd z) (c ω), shiftF (proj hdd z) (h ω))) =
      P.map (Ext ∘ fun ω => (c ω, h ω))
    rw [← Measure.map_map hExt (hF _), ← Measure.map_map hExt hF0, hjoint (proj hdd z)]
  · filter_upwards [hbd] with ω hω
    intro x j
    by_cases hj : j.val < d₀
    · simp only [dif_pos hj]; exact hω _ _
    · simp only [dif_neg hj]; exact ⟨inv_lt_one_of_one_lt₀ hΛ, hΛ⟩
  · -- harmonicity: the edges in the other directions do not contribute
    filter_upwards [hharm] with ω hω
    intro x
    have key := hω (proj hdd x)
    unfold condLap at key ⊢
    rw [← key]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map (Fin.castLEEmb hdd))),
      Finset.sum_map]
    · refine Finset.sum_congr rfl (fun j' _ => ?_)
      have hj : (Fin.castLE hdd j').val < d₀ := by rw [Fin.val_castLE]; exact j'.isLt
      have hj' : (⟨(Fin.castLE hdd j').val, hj⟩ : Fin d₀) = j' := Fin.ext (Fin.val_castLE hdd j')
      simp only [Fin.coe_castLEEmb, dif_pos hj, hj', proj_add, proj_sub, proj_unitVec_castLE]
    · intro j _ hjm
      have hj : ¬ j.val < d₀ := by
        intro hj
        apply hjm
        refine Finset.mem_map.2 ⟨⟨j.val, hj⟩, Finset.mem_univ _, ?_⟩
        exact Fin.ext (by simp)
      simp only [proj_add, proj_sub, proj_unitVec_of_not_lt hdd j hj, add_zero, sub_zero, sub_self,
        mul_zero, add_zero]
  · filter_upwards [hnc] with ω hω
    obtain ⟨x, hx⟩ := hω
    refine ⟨CounterexampleAux.emb d x, ?_⟩
    show h ω (proj hdd (CounterexampleAux.emb d x)) ≠ h ω (proj hdd 0)
    rw [proj_emb]
    exact hx

/-- Proof of Theorem 1.6: "It suffices to treat `d = 3`: for `d > 3`, extend `h` and the
conductances in the first three directions to be constant in the other coordinates, and give the
other edges conductance `1`." Stated for any `d₀ ≤ d`, with `λ⁻¹ < c < λ` (`λ > 1`); the extension
`h'` and the conductances `c'` on every edge are given explicitly. -/
theorem extend_dim {d₀ d : ℕ} (hdd : d₀ ≤ d) {Λ : ℝ} (hΛ : 1 < Λ) {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (c : Ω → Pt d₀ → Fin d₀ → ℝ)
    (h : Ω → Pt d₀ → ℝ) (hcm : ∀ x j, Measurable fun ω => c ω x j)
    (hhm : ∀ x, Measurable fun ω => h ω x)
    (hjoint : ∀ z : Pt d₀, P.map (fun ω => (shiftC z (c ω), shiftF z (h ω))) =
      P.map (fun ω => (c ω, h ω)))
    (hbd : ∀ ω x j, Λ⁻¹ < c ω x j ∧ c ω x j < Λ) (hharm : ∀ᵐ ω ∂P, CHarmonic (c ω) (h ω))
    (hnc : ∀ᵐ ω ∂P, ∃ x, h ω x ≠ h ω 0) :
    ∃ (c' : Ω → Pt d → Fin d → ℝ) (h' : Ω → Pt d → ℝ),
      (∀ ω x, h' ω x = h ω (fun i => x (Fin.castLE hdd i))) ∧
      (∀ ω x j, c' ω x j =
        if hj : j.val < d₀ then c ω (fun i => x (Fin.castLE hdd i)) ⟨j.val, hj⟩ else 1) ∧
      (∀ x j, Measurable fun ω => c' ω x j) ∧ (∀ x, Measurable fun ω => h' ω x) ∧
      (∀ z : Pt d, P.map (fun ω => (shiftC z (c' ω), shiftF z (h' ω))) =
        P.map (fun ω => (c' ω, h' ω))) ∧
      (∀ ω x j, Λ⁻¹ < c' ω x j ∧ c' ω x j < Λ) ∧ (∀ᵐ ω ∂P, CHarmonic (c' ω) (h' ω)) ∧
      ∀ᵐ ω ∂P, ∃ x, h' ω x ≠ h' ω 0 := by
  obtain ⟨c', h', hh', hc', hc'm, hh'm, hjoint', -, hharm', hnc'⟩ :=
    extend_dim_ae hdd hΛ P c h hcm hhm hjoint (ae_of_all _ hbd) hharm hnc
  refine ⟨c', h', hh', hc', hc'm, hh'm, hjoint', fun ω x j => ?_, hharm', hnc'⟩
  rw [hc']
  by_cases hj : j.val < d₀
  · simp only [dif_pos hj]; exact hbd _ _ _
  · simp only [dif_neg hj]; exact ⟨inv_lt_one_of_one_lt₀ hΛ, hΛ⟩

/-- **Theorem 1.6.** If `d ≥ 3` and `λ > 1`, there are random conductances `c` and a random
function `h` on `ℤ^d` such that `(c, h)` is jointly stationary, `λ⁻¹ < c < λ`, and `h` is almost
surely `c`-harmonic and not constant. -/
theorem theorem_1_6_construction {d : ℕ} (hd : 3 ≤ d) {Λ : ℝ} (hΛ : 1 < Λ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (c : Ω → Pt d → Fin d → ℝ) (h : Ω → Pt d → ℝ),
      (∀ x j, Measurable fun ω => c ω x j) ∧ (∀ x, Measurable fun ω => h ω x) ∧
      (∀ z : Pt d, P.map (fun ω => (shiftC z (c ω), shiftF z (h ω))) =
        P.map (fun ω => (c ω, h ω))) ∧
      (∀ ω x j, Λ⁻¹ < c ω x j ∧ c ω x j < Λ) ∧ (∀ᵐ ω ∂P, CHarmonic (c ω) (h ω)) ∧
      ∀ᵐ ω ∂P, ∃ x, h ω x ≠ h ω 0 := by
  obtain ⟨M, -, A, -, c, hcm, hhm, hjoint, hbd, hharm, hnc⟩ := theorem_1_5_ii_three hΛ
  obtain ⟨c', h', -, -, hc'm, hh'm, hjoint', hbd', hharm', hnc'⟩ :=
    extend_dim hd hΛ P3 c (fun ω => hCons A ω.1 ω.2) hcm hhm hjoint hbd hharm hnc
  exact ⟨Omega3, inferInstance, P3, inferInstance, c', h', hc'm, hh'm, hjoint', hbd', hharm', hnc'⟩

end StationaryHarmonic.Homogenization
