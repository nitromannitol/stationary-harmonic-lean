import StationaryHarmonic.Lattice.PlanarPeriodic.CorrRms

/-!
# Harmonic coordinates on a periodic graph: `L²` sublinearity on boxes

The ergodic sums of an integrable function over the lattice boxes `Q_N` are `o(N⁴)` almost surely
(Markov's inequality and the Borel–Cantelli lemma); with `rms_orbit` this gives the `L²`
sublinearity of the corrector over all vertices of the boxes.
-/

noncomputable section

open Finset MeasureTheory Filter Topology

namespace StationaryHarmonic.Lattice.PlanarPeriodic.CorrAux

open StationaryHarmonic.Homogenization
open StationaryHarmonic.Homogenization.Correctors (measurable_rep coeFn_eq_rep)

variable {V : Type} {G : PeriodicPlaneGraph V} {ν : Measure (Cond V)} [IsProbabilityMeasure ν]

theorem card_cube_le (N : ℕ) : ((cube 2 (N + 1)).card : ℝ) ≤ 9 * ((N : ℝ) + 1) ^ 2 := by
  rw [Homogenization.Correctors.card_cube]; push_cast
  have h : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  nlinarith

/-- **Ergodic sums over boxes are `o(N⁴)`.** -/
theorem bc_box (hν : ∀ z, ν.map (shiftCond G z) = ν) {f : Cond V → ℝ} (hf : Integrable f ν)
    (hf0 : ∀ a, 0 ≤ f a) :
    ∀ᵐ a ∂ν, Tendsto (fun N : ℕ => (∑ x ∈ cube 2 (N + 1), f (shiftCond G x a)) /
      ((N : ℝ) + 1) ^ 4) atTop (𝓝 0) := by
  set S : ℕ → Cond V → ℝ := fun N a => ∑ x ∈ cube 2 (N + 1), f (shiftCond G x a)
  have hS0 : ∀ N a, 0 ≤ S N a := fun N a => Finset.sum_nonneg fun x _ => hf0 _
  have hSi : ∀ N, Integrable (S N) ν := fun N =>
    integrable_finsetSum _ fun x _ => integrable_comp_shift hν hf x
  have hI0 : 0 ≤ ∫ a, f a ∂ν := integral_nonneg hf0
  have hSint : ∀ N, ∫ a, S N a ∂ν ≤ 9 * ((N : ℝ) + 1) ^ 2 * ∫ a, f a ∂ν := by
    intro N
    have : ∫ a, S N a ∂ν = (cube 2 (N + 1)).card * ∫ a, f a ∂ν := by
      simp only [S]
      rw [integral_finsetSum _ fun x _ => integrable_comp_shift hν hf x]
      have he : ∀ x : Pt 2, ∫ a, f (shiftCond G x a) ∂ν = ∫ a, f a ∂ν := by
        intro x
        have hmp : MeasurePreserving (shiftE G x) ν ν := mp_shift hν x
        exact hmp.integral_comp' f
      simp only [he, Finset.sum_const, nsmul_eq_mul]
    rw [this]
    exact mul_le_mul_of_nonneg_right (card_cube_le N) hI0
  have hlev : ∀ j : ℕ, ∀ᵐ a ∂ν, ∀ᶠ N : ℕ in atTop,
      S N a / ((N : ℝ) + 1) ^ 4 ≤ 1 / ((j : ℝ) + 1) := by
    intro j
    set η : ℝ := 1 / ((j : ℝ) + 1)
    have hη : 0 < η := by positivity
    set s : ℕ → Set (Cond V) := fun N => {a | η * ((N : ℝ) + 1) ^ 4 ≤ S N a}
    have hs : ∀ N, ν (s N) ≤ ENNReal.ofReal (9 * (∫ a, f a ∂ν) / η / ((N : ℝ) + 1) ^ 2) := by
      intro N
      have hε : 0 < η * ((N : ℝ) + 1) ^ 4 := by positivity
      have hm := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall (hS0 N)) (hSi N)
        (η * ((N : ℝ) + 1) ^ 4)
      have h1 : (ν (s N)).toReal ≤ (∫ a, S N a ∂ν) / (η * ((N : ℝ) + 1) ^ 4) := by
        rw [le_div_iff₀ hε, mul_comm]; exact hm
      rw [← ENNReal.ofReal_toReal (measure_ne_top ν (s N))]
      refine ENNReal.ofReal_le_ofReal (h1.trans ?_)
      rw [div_le_div_iff₀ hε (by positivity)]
      have := hSint N
      have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      calc (∫ a, S N a ∂ν) * ((N : ℝ) + 1) ^ 2
          ≤ 9 * ((N : ℝ) + 1) ^ 2 * (∫ a, f a ∂ν) * ((N : ℝ) + 1) ^ 2 := by gcongr
        _ = 9 * (∫ a, f a ∂ν) / η * (η * ((N : ℝ) + 1) ^ 4) := by field_simp
    have hsumR : Summable fun N : ℕ => 9 * (∫ a, f a ∂ν) / η / ((N : ℝ) + 1) ^ 2 := by
      have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2))
      refine (this.mul_left (9 * (∫ a, f a ∂ν) / η)).congr fun N => ?_
      push_cast; ring
    have hsum : ∑' N, ν (s N) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hs)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun N => by positivity) hsumR]
      exact ENNReal.ofReal_ne_top
    filter_upwards [ae_eventually_notMem hsum] with a ha
    filter_upwards [ha] with N hN
    simp only [s, Set.mem_setOf_eq, not_le] at hN
    rw [div_le_iff₀ (by positivity)]
    linarith
  filter_upwards [ae_all_iff.2 hlev] with a ha
  rw [tendsto_order]
  refine ⟨fun ε hε => Eventually.of_forall fun N =>
    lt_of_lt_of_le hε (div_nonneg (hS0 N a) (by positivity)), fun ε hε => ?_⟩
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
  filter_upwards [ha j] with N hN
  exact lt_of_le_of_lt hN hj

theorem bc_box' (hν : ∀ z, ν.map (shiftCond G z) = ν) {f : Cond V → ℝ} (hf : Integrable f ν)
    (hf0 : ∀ a, 0 ≤ f a) :
    ∀ᵐ a ∂ν, ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      ∑ x ∈ cube 2 N, f (shiftCond G x a) ≤ ε * (N : ℝ) ^ 4 := by
  filter_upwards [bc_box hν hf hf0] with a ha ε hε
  have h1 := (ha.eventually (gt_mem_nhds hε))
  rw [Filter.eventually_atTop] at h1 ⊢
  obtain ⟨N₀, hN₀⟩ := h1
  refine ⟨N₀ + 1, fun N hN => ?_⟩
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have := hN₀ M (by omega)
  rw [div_lt_iff₀ (by positivity)] at this
  push_cast; linarith

variable {Λ : ℝ}

theorem rms_orbit' (hΛ : 1 ≤ Λ) (hν : ∀ z, ν.map (shiftCond G z) = ν) (k : Fin 2) (o : V) :
    ∀ᵐ a ∂ν, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∑ x ∈ cube 2 (2 * n), (chi G Λ ν k o a (G.shift x (rep G o)) -
        chi G Λ ν k o a (rep G o)) ^ 2 ≤ ε * (n : ℝ) ^ 4 := by
  filter_upwards [rms_orbit hΛ hν k o] with a ha ε hε
  filter_upwards [ha.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 25 by positivity)),
    eventually_ge_atTop 1] with n hn hn1
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hc : ((cube 2 (2 * n)).card : ℝ) = (4 * (n : ℝ) + 1) ^ 2 := by
    rw [Homogenization.Correctors.card_cube]; push_cast; ring
  rw [hc] at hn
  rw [div_lt_iff₀ (by positivity), inv_mul_lt_iff₀ (by positivity)] at hn
  have : (4 * (n : ℝ) + 1) ^ 2 * (ε / 25 * (n : ℝ) ^ 2) ≤ ε * (n : ℝ) ^ 4 := by
    have h5 : (4 * (n : ℝ) + 1) ^ 2 ≤ 25 * (n : ℝ) ^ 2 := by nlinarith
    calc (4 * (n : ℝ) + 1) ^ 2 * (ε / 25 * (n : ℝ) ^ 2)
        ≤ 25 * (n : ℝ) ^ 2 * (ε / 25 * (n : ℝ) ^ 2) := by gcongr
      _ = ε * (n : ℝ) ^ 4 := by ring
  linarith

/-- The corrector sum from `rep o` to the representative `r`. -/
def Kr (G : PeriodicPlaneGraph V) (Λ : ℝ) (ν : Measure (Cond V)) [IsFiniteMeasure ν] (k : Fin 2)
    (o r : V) (b : Cond V) : ℝ :=
  wsum G (cg Λ ν k) b (walkFrom G (rep G o) r)

theorem integrable_Kr_sq (hΛ : 1 ≤ Λ) (hν : ∀ z, ν.map (shiftCond G z) = ν) (k : Fin 2)
    (o r : V) : Integrable (fun b => Kr G Λ ν k o r b ^ 2) ν := by
  set B := Λ * ‖corrL G Λ ν k‖ ^ 2
  have hB0 : 0 ≤ B := by positivity
  have hc := fun d => component_sq G hΛ (corrL G Λ ν k) (measurable_rep _)
    (coeFn_eq_rep (corrL G Λ ν k)) d
  obtain ⟨hint, -⟩ := wsq_int (D := cg Λ ν k) hν (fun d => (hc d).1) hB0 (fun d => (hc d).2)
    (walkFrom G (rep G o) r)
  have hmeas : Measurable fun b => Kr G Λ ν k o r b ^ 2 :=
    (measurable_wsum (measurable_cg k) _).pow_const 2
  exact (hint.const_mul _).mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun b => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact wsum_sq_le _ b _)

/-- **`L²` sublinearity of the corrector over all vertices of the boxes.** -/
theorem rms_all (hΛ : 1 ≤ Λ) (hν : ∀ z, ν.map (shiftCond G z) = ν) (k : Fin 2) (o : V) :
    ∀ᵐ a ∂ν, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ r ∈ R₀ G,
      ∑ x ∈ cube 2 (2 * n), (chi G Λ ν k o a (G.shift x r) -
        chi G Λ ν k o a (rep G o)) ^ 2 ≤ ε * (n : ℝ) ^ 4 := by
  haveI := countable_vertices G
  have hK : ∀ᵐ a ∂ν, ∀ r : V, ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      ∑ x ∈ cube 2 N, Kr G Λ ν k o r (shiftCond G x a) ^ 2 ≤ ε * (N : ℝ) ^ 4 :=
    ae_all_iff.2 fun r => bc_box' (f := fun b => Kr G Λ ν k o r b ^ 2) hν
      (integrable_Kr_sq hΛ hν k o r) fun _ => sq_nonneg _
  filter_upwards [rms_orbit' hΛ hν k o, hK, good_ae (G := G) hΛ hν] with a h1 h2 hgood ε hε
  have hc0 := (hgood k 0).1
  rw [shiftCond_zero] at hc0
  have h2n : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
    Filter.tendsto_atTop_atTop.2 fun b => ⟨b, fun c hc => by omega⟩
  have hKr : ∀ r ∈ R₀ G, ∀ᶠ n : ℕ in atTop,
      ∑ x ∈ cube 2 (2 * n), Kr G Λ ν k o r (shiftCond G x a) ^ 2 ≤ ε / 4 * (n : ℝ) ^ 4 := by
    intro r _
    filter_upwards [h2n.eventually (h2 r (ε / 64) (by positivity))] with n hn
    push_cast at hn
    nlinarith
  filter_upwards [h1 (ε / 4) (by positivity), (Filter.eventually_all_finset _).2 hKr] with n hn hn'
  intro r hr
  have hid : ∀ x : Pt 2, chi G Λ ν k o a (G.shift x r) - chi G Λ ν k o a (rep G o) =
      Kr G Λ ν k o r (shiftCond G x a) + (chi G Λ ν k o a (G.shift x (rep G o)) -
        chi G Λ ν k o a (rep G o)) := by
    intro x
    have := wsum_eq_chi hc0 o ((walkFrom G (rep G o) r).map (shiftHom G x))
    rw [wsum_map] at this
    simp only [Kr, chi]
    rw [this]
    have e1 : (shiftHom G x) r = G.shift x r := rfl
    have e2 : (shiftHom G x) (rep G o) = G.shift x (rep G o) := rfl
    rw [e1, e2]; ring
  calc ∑ x ∈ cube 2 (2 * n), (chi G Λ ν k o a (G.shift x r) - chi G Λ ν k o a (rep G o)) ^ 2
      ≤ ∑ x ∈ cube 2 (2 * n), (2 * Kr G Λ ν k o r (shiftCond G x a) ^ 2 +
          2 * (chi G Λ ν k o a (G.shift x (rep G o)) - chi G Λ ν k o a (rep G o)) ^ 2) := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [hid]
        nlinarith [sq_nonneg (Kr G Λ ν k o r (shiftCond G x a) -
          (chi G Λ ν k o a (G.shift x (rep G o)) - chi G Λ ν k o a (rep G o)))]
    _ = 2 * ∑ x ∈ cube 2 (2 * n), Kr G Λ ν k o r (shiftCond G x a) ^ 2 +
          2 * ∑ x ∈ cube 2 (2 * n), (chi G Λ ν k o a (G.shift x (rep G o)) -
            chi G Λ ν k o a (rep G o)) ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ 2 * (ε / 4 * (n : ℝ) ^ 4) + 2 * (ε / 4 * (n : ℝ) ^ 4) := by
        gcongr
        · exact hn' r hr
    _ ≤ ε * (n : ℝ) ^ 4 := by nlinarith [pow_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) 4]

end StationaryHarmonic.Lattice.PlanarPeriodic.CorrAux
