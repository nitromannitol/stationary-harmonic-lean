import StationaryHarmonic.Lattice.PlanarPeriodic.Coordinates
import StationaryHarmonic.Lattice.PlanarPeriodic.Affine

/-!
# Formalization, first extension: Theorem 1.5, Step 2, on `G`

Paper: Section 5.1, proof of Theorem 1.5, Step 2, on the
periodic plane graph `G`: with `Φ` from `planar_harmonic_coordinates` (Lemma 5.2 on
`G`) and `h = s · Φ + h(o)` from `planar_affine` (Lemma 5.5 on `G`), along `v_m = τ_{m e_i} o` the
quotient `(h(v_m) - h(o))/m` tends to `0` in probability (stationarity) and to `s · period(e_i)`
almost surely (sublinearity), so `s = 0`.

| Lean | Paper |
| --- | --- |
| `law_eval_shift` | stationarity of `h(v)` under the action |
| `tendsto_measure_gt_abs` | `P(|h(o)| > tm) → 0` |
| `slope_lim` | `Φ(v_m)/m → period(e_i)` (sublinearity) |
| `lim_zero_of_tendsto` | the almost sure limit of `(h(v_m) - h(o))/m` vanishes |
| `planar_step_2` | proof of Theorem 1.5, Step 2, on `G` |
-/

noncomputable section

open Finset MeasureTheory Filter Topology

namespace StationaryHarmonic.Lattice.PlanarPeriodic

variable {V : Type}

/-- Stationarity of the values: `h(τ_z v)` has the law of `h(v)`. -/
theorem law_eval_shift (G : PeriodicPlaneGraph V) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (c : Ω → V → V → ℝ) (hcm : ∀ v w, Measurable fun ω => c ω v w)
    (h : Ω → V → ℝ) (hmeas : ∀ v, Measurable fun ω => h ω v)
    (hjoint : ∀ z : Pt 2, P.map (fun ω => (shiftCond G z (c ω), shiftFun G z (h ω))) =
      P.map (fun ω => (c ω, h ω))) (z : Pt 2) (v : V) :
    P.map (fun ω => h ω (G.shift z v)) = P.map (fun ω => h ω v) := by
  have hc : Measurable c := measurable_pi_iff.2 fun v => measurable_pi_iff.2 fun w => hcm v w
  have hh : Measurable h := measurable_pi_iff.2 hmeas
  have h1 : Measurable fun ω => (shiftCond G z (c ω), shiftFun G z (h ω)) := by
    refine Measurable.prodMk ?_ ?_
    · exact measurable_pi_iff.2 fun v => measurable_pi_iff.2 fun w => hcm _ _
    · exact measurable_pi_iff.2 fun v => hmeas _
  have h2 : Measurable fun ω => (c ω, h ω) := hc.prodMk hh
  have hev : Measurable fun q : (V → V → ℝ) × (V → ℝ) => q.2 v :=
    (measurable_pi_apply v).comp measurable_snd
  have := congrArg (fun μ : Measure ((V → V → ℝ) × (V → ℝ)) => μ.map fun q => q.2 v) (hjoint z)
  rw [Measure.map_map hev h1, Measure.map_map hev h2] at this
  exact this

/-- `P(|X| > t m) → 0` as `m → ∞`, for `t > 0` and a real random variable `X`. -/
theorem tendsto_measure_gt_abs {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] {X : Ω → ℝ} (hX : Measurable X) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun m : ℕ => P {ω | t * m < |X ω|}) atTop (𝓝 0) := by
  have hanti : Antitone fun m : ℕ => {ω | t * m < |X ω|} := by
    intro m n hmn ω hω
    simp only [Set.mem_setOf_eq] at hω ⊢
    have : t * (m : ℝ) ≤ t * n := mul_le_mul_of_nonneg_left (by exact_mod_cast hmn) ht.le
    linarith
  have hempty : (⋂ m : ℕ, {ω | t * m < |X ω|}) = ∅ := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_forall,
      not_lt]
    obtain ⟨m, hm⟩ := exists_nat_ge (|X ω| / t)
    refine ⟨m, ?_⟩
    rw [div_le_iff₀ ht] at hm
    linarith
  have hmeas : ∀ m : ℕ, NullMeasurableSet {ω | t * m < |X ω|} P := fun m =>
    (measurableSet_lt measurable_const hX.abs).nullMeasurableSet
  have := tendsto_measure_iInter_atTop hmeas hanti ⟨0, measure_ne_top P _⟩
  rwa [hempty, measure_empty] at this

/-- Sublinearity along `v_m = τ_{m y} o`: `Φ(v_m)/m → period(y)`. -/
theorem slope_lim (G : PeriodicPlaneGraph V) (Φ : V → Fin 2 → ℝ) (hsub : PSublinear G Φ) (o : V)
    (y : Pt 2) :
    Tendsto (fun m : ℕ => (m : ℝ)⁻¹ • Φ (G.shift ((m : ℤ) • y) o)) atTop
      (𝓝 (G.period fun j => (y j : ℝ))) := by
  set p : Plane := G.period fun j => (y j : ℝ) with hp
  have hpos : ∀ m : ℕ, G.pos (G.shift ((m : ℤ) • y) o) = G.pos o + (m : ℝ) • p := by
    intro m
    rw [G.pos_shift, hp, ← map_smul]
    congr 2
    ext j
    simp [Pi.smul_apply]
  rw [Metric.tendsto_atTop]
  intro η hη
  have hp1 : 0 < ‖p‖ + 1 := by positivity
  obtain ⟨C, hC⟩ := hsub (η / (2 * (‖p‖ + 1))) (by positivity)
  set A : ℝ := η / (2 * (‖p‖ + 1)) * ‖G.pos o‖ + |C| + ‖G.pos o‖ with hA
  have hA0 : 0 ≤ A := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * A / η)
  refine ⟨N + 1, fun m hm => ?_⟩
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast le_trans (Nat.le_add_left 1 N) hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hNm : (N : ℝ) + 1 ≤ m := by exact_mod_cast hm
  have hbound := hC (G.shift ((m : ℤ) • y) o)
  rw [hpos m] at hbound
  rw [dist_eq_norm]
  have hkey : (m : ℝ)⁻¹ • Φ (G.shift ((m : ℤ) • y) o) - p =
      (m : ℝ)⁻¹ • ((Φ (G.shift ((m : ℤ) • y) o) - (G.pos o + (m : ℝ) • p)) + G.pos o) := by
    rw [smul_add, smul_sub, smul_add, smul_smul, inv_mul_cancel₀ hm0.ne', one_smul]
    abel
  rw [hkey, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hm0]
  have h1 : ‖(Φ (G.shift ((m : ℤ) • y) o) - (G.pos o + (m : ℝ) • p)) + G.pos o‖ ≤
      A + m * (η / (2 * (‖p‖ + 1)) * ‖p‖) := by
    calc _ ≤ ‖Φ (G.shift ((m : ℤ) • y) o) - (G.pos o + (m : ℝ) • p)‖ + ‖G.pos o‖ := norm_add_le _ _
      _ ≤ η / (2 * (‖p‖ + 1)) * ‖G.pos o + (m : ℝ) • p‖ + C + ‖G.pos o‖ := by linarith
      _ ≤ η / (2 * (‖p‖ + 1)) * (‖G.pos o‖ + m * ‖p‖) + |C| + ‖G.pos o‖ := by
          gcongr
          · calc ‖G.pos o + (m : ℝ) • p‖ ≤ ‖G.pos o‖ + ‖(m : ℝ) • p‖ := norm_add_le _ _
              _ = ‖G.pos o‖ + m * ‖p‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hm0]
          · exact le_abs_self C
      _ = A + m * (η / (2 * (‖p‖ + 1)) * ‖p‖) := by rw [hA]; ring
  have h2 : (m : ℝ)⁻¹ * A < η / 2 := by
    rw [inv_mul_lt_iff₀ hm0]
    have : 2 * A / η < m := by linarith
    rw [div_lt_iff₀ hη] at this
    linarith
  have h3 : η / (2 * (‖p‖ + 1)) * ‖p‖ < η / 2 := by
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [norm_nonneg p]
  calc (m : ℝ)⁻¹ * ‖(Φ (G.shift ((m : ℤ) • y) o) - (G.pos o + (m : ℝ) • p)) + G.pos o‖
      ≤ (m : ℝ)⁻¹ * (A + m * (η / (2 * (‖p‖ + 1)) * ‖p‖)) := by gcongr
    _ = (m : ℝ)⁻¹ * A + η / (2 * (‖p‖ + 1)) * ‖p‖ := by field_simp
    _ < η := by linarith

/-- If `X_m → 0` in probability and almost surely `X_m(ω) → L(ω)`, then almost surely `L = 0` (no
measurability of `L` is needed). -/
theorem lim_zero_of_tendsto {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℕ → Ω → ℝ)
    (hprob : ∀ δ : ℝ, 0 < δ → Tendsto (fun m => P {ω | δ < |X m ω|}) atTop (𝓝 0))
    (L : Ω → ℝ) (hL : ∀ᵐ ω ∂P, Tendsto (fun m => X m ω) atTop (𝓝 (L ω))) :
    ∀ᵐ ω ∂P, L ω = 0 := by
  have hB : ∀ k : ℕ, P (⋃ M : ℕ, ⋂ m ≥ M, {ω | 1 / ((k : ℝ) + 1) < |X m ω|}) = 0 := by
    intro k
    refine measure_iUnion_null fun M => le_antisymm ?_ (zero_le)
    refine ge_of_tendsto (hprob (1 / ((k : ℝ) + 1)) (by positivity)) ?_
    filter_upwards [eventually_ge_atTop M] with m hm
    exact measure_mono (Set.biInter_subset_of_mem hm)
  have hae : ∀ᵐ ω ∂P, ∀ k : ℕ,
      ω ∉ ⋃ M : ℕ, ⋂ m ≥ M, {ω | 1 / ((k : ℝ) + 1) < |X m ω|} := by
    rw [ae_all_iff]
    intro k
    rw [ae_iff]
    simpa only [not_not, Set.setOf_mem_eq] using hB k
  filter_upwards [hae, hL] with ω hω hLω
  by_contra hne
  have hpos : 0 < |L ω| / 2 := by have := abs_pos.2 hne; positivity
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpos
  apply hω k
  have hev : ∀ᶠ m in atTop, |L ω| / 2 < |X m ω| := by
    have hlim := (continuous_abs.tendsto (L ω)).comp hLω
    exact hlim.eventually (lt_mem_nhds (by linarith [abs_pos.2 hne]))
  obtain ⟨M, hM⟩ := eventually_atTop.1 hev
  exact Set.mem_iUnion.2 ⟨M, Set.mem_iInter₂.2 fun m hm => lt_trans hk (hM m hm)⟩

/-- A vector `s ∈ ℝ²` orthogonal to `period(e₁)` and `period(e₂)` vanishes. -/
theorem eq_zero_of_period (G : PeriodicPlaneGraph V) (s : Fin 2 → ℝ)
    (hs : ∀ i : Fin 2, s 0 * G.period (fun j => ((unitVec i : Pt 2) j : ℝ)) 0 +
      s 1 * G.period (fun j => ((unitVec i : Pt 2) j : ℝ)) 1 = 0) : s = 0 := by
  have hb : ∀ x : Plane, x = x 0 • (fun j => ((unitVec (0 : Fin 2) : Pt 2) j : ℝ)) +
      x 1 • (fun j => ((unitVec (1 : Fin 2) : Pt 2) j : ℝ)) := by
    intro x
    ext j
    fin_cases j <;> simp [unitVec, Pi.single_apply]
  ext k
  set x := G.period.symm (Pi.single k 1) with hx
  have hk : (Pi.single k 1 : Plane) = x 0 • G.period (fun j => ((unitVec (0 : Fin 2) : Pt 2) j : ℝ)) +
      x 1 • G.period (fun j => ((unitVec (1 : Fin 2) : Pt 2) j : ℝ)) := by
    rw [← map_smul, ← map_smul, ← map_add, ← hb x, hx, LinearEquiv.apply_symm_apply]
  have h0 := hs 0
  have h1 := hs 1
  have e0 := congrFun hk 0
  have e1 := congrFun hk 1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at e0 e1
  have : s k = s 0 * (Pi.single k 1 : Plane) 0 + s 1 * (Pi.single k 1 : Plane) 1 := by
    fin_cases k <;> simp
  rw [this, e0, e1, Pi.zero_apply]
  linear_combination x 0 * h0 + x 1 * h1

/-- **Theorem 1.5, Step 2, on `G`.** If `(c, h)` is jointly stationary, `c` in `[Λ⁻¹, Λ]` and `h`
`c`-harmonic almost surely, then `h` is almost surely constant. -/
theorem planar_step_2 (G : PeriodicPlaneGraph V) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (c : Ω → V → V → ℝ) (hcm : ∀ v w, Measurable fun ω => c ω v w)
    (h : Ω → V → ℝ) (hmeas : ∀ v, Measurable fun ω => h ω v)
    (hjoint : ∀ z : Pt 2, P.map (fun ω => (shiftCond G z (c ω), shiftFun G z (h ω))) =
      P.map (fun ω => (c ω, h ω)))
    (hch : ∀ᵐ ω ∂P, GraphCondBounds G.graph Λ (c ω) ∧ GraphHarmonic G.graph (c ω) (h ω)) :
    ∀ᵐ ω ∂P, ∀ v w, h ω v = h ω w := by
  classical
  rcases isEmpty_or_nonempty V with hV | ⟨⟨o⟩⟩
  · exact Filter.Eventually.of_forall fun ω v => isEmptyElim v
  obtain ⟨Φ, hΦm, hΦ0, hΦ, hjΦ, hsub⟩ := planar_harmonic_coordinates G o hΛ P c hcm h hmeas hjoint
    (hch.mono fun _ h => h.1)
  have haff := planar_affine G o hΛ P c hcm h hmeas (hch.mono fun _ h => h.1)
    (hch.mono fun _ h => h.2) Φ hΦm hΦ0 hΦ hjΦ hsub
  -- the affine relation, as a predicate
  set Aff : Ω → (Fin 2 → ℝ) → Prop :=
    fun ω s => ∀ v, h ω v = s 0 * Φ ω v 0 + s 1 * Φ ω v 1 + h ω o with hAff
  have hdir : ∀ y : Pt 2, ∀ᵐ ω ∂P, ∀ s, Aff ω s →
      s 0 * G.period (fun j => (y j : ℝ)) 0 + s 1 * G.period (fun j => (y j : ℝ)) 1 = 0 := by
    intro y
    set p : Plane := G.period fun j => (y j : ℝ) with hp
    set X : ℕ → Ω → ℝ := fun m ω => (m : ℝ)⁻¹ * (h ω (G.shift ((m : ℤ) • y) o) - h ω o) with hX
    have hprob : ∀ δ : ℝ, 0 < δ → Tendsto (fun m => P {ω | δ < |X m ω|}) atTop (𝓝 0) := by
      intro δ hδ
      have h0 := tendsto_measure_gt_abs P (hmeas o) (half_pos hδ)
      have hlaw : ∀ m : ℕ, P {ω | δ / 2 * m < |h ω (G.shift ((m : ℤ) • y) o)|} =
          P {ω | δ / 2 * m < |h ω o|} := by
        intro m
        have hS : MeasurableSet {x : ℝ | δ / 2 * m < |x|} :=
          measurableSet_lt measurable_const measurable_abs
        have := congrArg (fun μ : Measure ℝ => μ {x : ℝ | δ / 2 * m < |x|})
          (law_eval_shift G P c hcm h hmeas hjoint ((m : ℤ) • y) o)
        rwa [Measure.map_apply (hmeas _) hS, Measure.map_apply (hmeas _) hS] at this
      have hle : ∀ m : ℕ, 1 ≤ m → P {ω | δ < |X m ω|} ≤
          P {ω | δ / 2 * m < |h ω o|} + P {ω | δ / 2 * m < |h ω o|} := by
        intro m hm
        have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
        calc P {ω | δ < |X m ω|}
            ≤ P ({ω | δ / 2 * m < |h ω (G.shift ((m : ℤ) • y) o)|} ∪
                {ω | δ / 2 * m < |h ω o|}) := by
              refine measure_mono fun ω hω => ?_
              simp only [Set.mem_setOf_eq, Set.mem_union, hX] at hω ⊢
              by_contra hcon
              simp only [not_or, not_lt] at hcon
              rw [abs_mul, abs_inv, abs_of_pos hm0] at hω
              have hω' := mul_lt_mul_of_pos_left hω hm0
              rw [← mul_assoc, mul_inv_cancel₀ hm0.ne', one_mul] at hω'
              have := abs_sub (h ω (G.shift ((m : ℤ) • y) o)) (h ω o)
              nlinarith
          _ ≤ P {ω | δ / 2 * m < |h ω (G.shift ((m : ℤ) • y) o)|} +
                P {ω | δ / 2 * m < |h ω o|} := measure_union_le _ _
          _ = _ := by rw [hlaw m]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa using h0.add h0) (Filter.Eventually.of_forall fun _ => zero_le) ?_
      filter_upwards [eventually_ge_atTop 1] with m hm
      exact hle m hm
    -- the almost sure limit
    set L : Ω → ℝ := fun ω => if H : ∃ s, Aff ω s ∧ PSublinear G (Φ ω) then
      (Classical.choose H) 0 * p 0 + (Classical.choose H) 1 * p 1 else 0 with hL
    have hconv : ∀ ω, ∀ s, Aff ω s → PSublinear G (Φ ω) →
        Tendsto (fun m => X m ω) atTop (𝓝 (s 0 * p 0 + s 1 * p 1)) := by
      intro ω s hs hsω
      have hlim := slope_lim G (Φ ω) hsω o y
      have hcont : Continuous fun x : Plane => s 0 * x 0 + s 1 * x 1 := by fun_prop
      have := (hcont.tendsto p).comp hlim
      refine this.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with m hm
      simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, hX]
      rw [hs (G.shift ((m : ℤ) • y) o)]
      ring
    have hLlim : ∀ᵐ ω ∂P, Tendsto (fun m => X m ω) atTop (𝓝 (L ω)) := by
      filter_upwards [haff, hsub] with ω ⟨s, hs⟩ hsω
      have H : ∃ s, Aff ω s ∧ PSublinear G (Φ ω) := ⟨s, hs, hsω⟩
      simp only [hL, dif_pos H]
      exact hconv ω _ (Classical.choose_spec H).1 hsω
    have hL0 := lim_zero_of_tendsto P X hprob L hLlim
    filter_upwards [hL0, hLlim, hsub] with ω hω hωlim hsω s hs
    rw [← hω]
    exact tendsto_nhds_unique (hconv ω s hs hsω) hωlim
  have hall := ae_all_iff.2 fun i : Fin 2 => hdir (unitVec i)
  filter_upwards [haff, hall] with ω ⟨s, hs⟩ hω v w
  have hs0 : s = 0 := eq_zero_of_period G s fun i => hω i s hs
  rw [hs v, hs w, hs0]
  simp

end StationaryHarmonic.Lattice.PlanarPeriodic
