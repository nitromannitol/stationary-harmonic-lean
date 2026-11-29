import StationaryHarmonic.Lattice.PlanarPeriodic.CorrSel

/-!
# Harmonic coordinates on a periodic graph: sublinearity

The harmonic coordinates of almost every environment are sublinear in the sup norm.
-/

noncomputable section

open Finset MeasureTheory Filter Topology

namespace StationaryHarmonic.Lattice.PlanarPeriodic.CorrAux

variable {V : Type} {G : PeriodicPlaneGraph V}

theorem measurableSet_bounds (Λ : ℝ) : MeasurableSet {a : Cond V | GraphCondBounds G.graph Λ a} := by
  haveI := countable_vertices G
  have : {a : Cond V | GraphCondBounds G.graph Λ a} = ⋂ v : V, ⋂ w : V,
      {a | G.graph.Adj v w → a v w = a w v ∧ Λ⁻¹ ≤ a v w ∧ a v w ≤ Λ} := by
    ext a; simp [GraphCondBounds]
  rw [this]
  refine MeasurableSet.iInter fun v => MeasurableSet.iInter fun w => ?_
  by_cases h : G.graph.Adj v w
  · simp only [h, true_implies]
    have hm : Measurable fun a : Cond V => a v w := (measurable_pi_apply _).comp (measurable_pi_apply _)
    have hm' : Measurable fun a : Cond V => a w v := (measurable_pi_apply _).comp (measurable_pi_apply _)
    exact (measurableSet_eq_fun hm hm').inter ((measurableSet_le measurable_const hm).inter
      (measurableSet_le hm measurable_const))
  · simp only [h, false_implies, Set.setOf_true, MeasurableSet.univ]

theorem degree_bound' (G : PeriodicPlaneGraph V) :
    ∃ Δ : ℕ, ∀ v, (G.graph.neighborFinset v).card ≤ Δ := by
  classical
  refine ⟨(R₀ G).sup fun v => (G.graph.neighborFinset v).card, fun x => ?_⟩
  have : G.graph.neighborFinset x = (G.graph.neighborFinset (rep G x)).image (G.shift (zc G x)) := by
    ext y
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_image]
    constructor
    · intro h
      refine ⟨G.shift (-(zc G x)) y, ?_, shift_shift_neg G _ y⟩
      rw [← G.shift_adj (zc G x), shift_shift_neg, shift_zc]; exact h
    · rintro ⟨y', hy', rfl⟩
      have := (G.shift_adj (zc G x) (rep G x) y').2 hy'
      rwa [shift_zc] at this
  rw [this]
  exact Finset.card_image_le.trans (Finset.le_sup (f := fun v => (G.graph.neighborFinset v).card)
    (rep_mem_R₀ G x))

open StationaryHarmonic.Homogenization.Correctors (mem_cube_iff_norm card_cube) in
open Filter in
/-- **The energy on the boxes is `O(n²)`**, by Caccioppoli's inequality and the `L²` bound. -/
theorem energy_eventually {Λ : ℝ} (hΛ : 1 ≤ Λ) {c : V → V → ℝ} (hc : GraphCondBounds G.graph Λ c)
    {u : V → ℝ} (hu : GraphHarmonic G.graph c u) (o : V) (k : Fin 2)
    (hrms : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ r ∈ R₀ G, ∑ x ∈ cube 2 (2 * n),
      (u (G.shift x r) - G.pos (G.shift x r) k - (u (rep G o) - G.pos (rep G o) k)) ^ 2 ≤
        ε * (n : ℝ) ^ 4) :
    ∃ Ē : ℝ, 0 ≤ Ē ∧ ∀ᶠ n : ℕ in atTop, ∑ x ∈ vbox G 0 (2 * n),
      ∑ y ∈ G.graph.neighborFinset x, (u y - u x) ^ 2 ≤ Ē * (n : ℝ) ^ 2 := by
  classical
  obtain ⟨K, hK⟩ := bounded_jump G
  obtain ⟨Δ, hΔ⟩ := degree_bound' G
  obtain ⟨C₁, C₂, hC₁, hC₂, hpos⟩ := pos_diff G
  set r₀ := rep G o
  set R := ((R₀ G).card : ℝ)
  set C₃ : ℝ := 242 * R * (5 * C₁ + C₂) ^ 2 + 162 * R
  refine ⟨2 * Λ ^ 2 * K ^ 2 * Δ * C₃, by positivity, ?_⟩
  have h2n : Tendsto (fun n : ℕ => 2 * n + K) atTop atTop :=
    Filter.tendsto_atTop_atTop.2 fun b => ⟨b, fun c hc => by omega⟩
  filter_upwards [h2n.eventually (hrms 1 one_pos), eventually_ge_atTop (max 1 K)] with n hrm hn
  have hn1 : 1 ≤ n := le_of_max_le_left hn
  have hnK : K ≤ n := le_of_max_le_right hn
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hnKr : (K : ℝ) ≤ n := by exact_mod_cast hnK
  have hR2 : 1 ≤ 2 * n := by omega
  have hcac := cacc_box G hΛ hc hu (u r₀) hK hΔ 0 hR2
  -- the mean square on the larger box
  have hbox : ∑ x ∈ vbox G 0 (2 * (2 * n) + K), (u x - u r₀) ^ 2 ≤ C₃ * (n : ℝ) ^ 4 := by
    set R' := 2 * (2 * n) + K
    have hinj : Set.InjOn (fun p : V × Pt 2 => G.shift (0 + p.2) p.1) ((R₀ G ×ˢ cube 2 R' :
        Finset (V × Pt 2)) : Set (V × Pt 2)) := by
      rintro ⟨r, w⟩ hrw ⟨r', w'⟩ hrw' h
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at hrw hrw'
      simp only [zero_add] at h
      have h1 : r = r' := by
        have := congrArg (rep G) h
        rwa [rep_shift, rep_shift, rep_of_mem_R₀ G hrw.1, rep_of_mem_R₀ G hrw'.1] at this
      subst h1
      exact Prod.ext rfl (shift_inj G h)
    have hpt : ∀ r ∈ R₀ G, ∀ w ∈ cube 2 R', (u (G.shift w r) - u r₀) ^ 2 ≤
        2 * ((5 * C₁ + C₂) * n) ^ 2 + 2 * (u (G.shift w r) - G.pos (G.shift w r) k -
          (u r₀ - G.pos r₀ k)) ^ 2 := by
      intro r hr w hw
      have hzc : zc G (G.shift w r) - zc G r₀ = w := by
        rw [zc_shift, zc_of_mem_R₀ G hr, zc_rep, add_zero, sub_zero]
      have hw' : ‖w‖ ≤ R' := (mem_cube_iff_norm).1 hw
      have hpk : |G.pos (G.shift w r) k - G.pos r₀ k| ≤ (5 * C₁ + C₂) * n := by
        have h1 := norm_le_pi_norm (G.pos (G.shift w r) - G.pos r₀) k
        rw [Real.norm_eq_abs, Pi.sub_apply] at h1
        refine h1.trans ((hpos _ _).trans ?_)
        rw [hzc]
        have : (R' : ℝ) ≤ 5 * n := by simp only [R']; push_cast; linarith
        nlinarith
      have hsq : (G.pos (G.shift w r) k - G.pos r₀ k) ^ 2 ≤ ((5 * C₁ + C₂) * n) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hpk 2
      nlinarith [sq_nonneg ((G.pos (G.shift w r) k - G.pos r₀ k) - (u (G.shift w r) -
        G.pos (G.shift w r) k - (u r₀ - G.pos r₀ k)))]
    have hsub : cube 2 R' ⊆ cube 2 (2 * (2 * n + K)) := fun w hw => by
      rw [mem_cube_iff_norm] at hw ⊢
      exact hw.trans (by simp only [R']; push_cast; linarith)
    have hrr : ∀ r ∈ R₀ G, ∑ w ∈ cube 2 R', (u (G.shift w r) - u r₀) ^ 2 ≤
        (242 * (5 * C₁ + C₂) ^ 2 + 162) * (n : ℝ) ^ 4 := by
      intro r hr
      have hc : ((cube 2 R').card : ℝ) ≤ 121 * (n : ℝ) ^ 2 := by
        rw [card_cube]
        have : (R' : ℝ) ≤ 5 * n := by simp only [R']; push_cast; linarith
        nlinarith
      have hD := (Finset.sum_le_sum_of_subset_of_nonneg hsub fun w _ _ => sq_nonneg _).trans
        (hrm r hr)
      have h81 : ((2 * n + K : ℕ) : ℝ) ^ 4 ≤ 81 * (n : ℝ) ^ 4 := by
        push_cast
        have : (2 * (n : ℝ) + K) ≤ 3 * n := by linarith
        calc (2 * (n : ℝ) + K) ^ 4 ≤ (3 * n) ^ 4 := pow_le_pow_left₀ (by positivity) this 4
          _ = 81 * (n : ℝ) ^ 4 := by ring
      calc ∑ w ∈ cube 2 R', (u (G.shift w r) - u r₀) ^ 2
          ≤ ∑ w ∈ cube 2 R', (2 * ((5 * C₁ + C₂) * n) ^ 2 + 2 * (u (G.shift w r) -
              G.pos (G.shift w r) k - (u r₀ - G.pos r₀ k)) ^ 2) :=
            Finset.sum_le_sum fun w hw => hpt r hr w hw
        _ = (cube 2 R').card * (2 * ((5 * C₁ + C₂) * n) ^ 2) + 2 * ∑ w ∈ cube 2 R',
              (u (G.shift w r) - G.pos (G.shift w r) k - (u r₀ - G.pos r₀ k)) ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
        _ ≤ 121 * (n : ℝ) ^ 2 * (2 * ((5 * C₁ + C₂) * n) ^ 2) + 2 * (1 * (81 * (n : ℝ) ^ 4)) := by
            gcongr
            exact hD.trans (by linarith)
        _ = (242 * (5 * C₁ + C₂) ^ 2 + 162) * (n : ℝ) ^ 4 := by ring
    rw [vbox, Finset.sum_image hinj, Finset.sum_product]
    simp only [zero_add]
    calc ∑ r ∈ R₀ G, ∑ w ∈ cube 2 R', (u (G.shift w r) - u r₀) ^ 2
        ≤ ∑ r ∈ R₀ G, (242 * (5 * C₁ + C₂) ^ 2 + 162) * (n : ℝ) ^ 4 :=
          Finset.sum_le_sum fun r hr => hrr r hr
      _ = C₃ * (n : ℝ) ^ 4 := by
          rw [Finset.sum_const, nsmul_eq_mul]; simp only [C₃, R]; ring
  calc ∑ x ∈ vbox G 0 (2 * n), ∑ y ∈ G.graph.neighborFinset x, (u y - u x) ^ 2
      ≤ 8 * Λ ^ 2 * K ^ 2 * Δ / ((2 * n : ℕ) : ℝ) ^ 2 * (C₃ * (n : ℝ) ^ 4) :=
        hcac.trans (mul_le_mul_of_nonneg_left hbox (by positivity))
    _ = 2 * Λ ^ 2 * K ^ 2 * Δ * C₃ * (n : ℝ) ^ 2 := by push_cast; field_simp; ring

/-- **Sublinearity of the harmonic coordinates.** -/
theorem PhiE_sublinear {Λ : ℝ} (hΛ : 1 ≤ Λ) {ν : Measure (Cond V)} [IsProbabilityMeasure ν]
    (hν : ∀ z, ν.map (shiftCond G z) = ν) (hbd : ∀ᵐ a ∂ν, GraphCondBounds G.graph Λ a) (o : V) :
    ∀ᵐ a ∂ν, PSublinear G (PhiE G Λ ν o a) := by
  filter_upwards [hbd, good_ae (G := G) hΛ hν, ae_all_iff.2 fun k => rms_all (G := G) hΛ hν k o]
    with a hba hgood hrms
  set r₀ := rep G o
  -- the corrector in terms of the coordinates
  have hid : ∀ k (v : V), PhiE G Λ ν o a v k - G.pos v k =
      chi G Λ ν k o a v - wsum G (cg Λ ν k) a (walkFrom G o o) - G.pos o k := by
    intro k v; simp only [PhiE, chi]; ring
  have hk : ∀ k : Fin 2, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ x : V, ‖zc G x‖ ≤ n →
      |(PhiE G Λ ν o a x k - G.pos x k) - (PhiE G Λ ν o a r₀ k - G.pos r₀ k)| ≤ ε * n := by
    intro k
    have hu := PhiE_harmonic (o := o) hba k (fun z => (hgood k z).1) (fun z r _ => (hgood k z).2 r)
    have hrk : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ r ∈ R₀ G, ∑ x ∈ cube 2 (2 * n),
        (PhiE G Λ ν o a (G.shift x r) k - G.pos (G.shift x r) k -
          (PhiE G Λ ν o a r₀ k - G.pos r₀ k)) ^ 2 ≤ ε * (n : ℝ) ^ 4 := by
      intro ε hε
      filter_upwards [hrms k ε hε] with n hn r hr
      refine le_of_eq_of_le (Finset.sum_congr rfl fun x _ => ?_) (hn r hr)
      rw [hid, hid]; ring
    obtain ⟨Ē, hĒ, hE⟩ := energy_eventually hΛ hba hu o k hrk
    exact sup_main hΛ hba hu o k hĒ hE fun ε hε => by
      filter_upwards [hrk ε hε] with n hn using hn r₀ (rep_mem_R₀ G o)
  -- from the boxes to the positions
  intro ε hε
  obtain ⟨Cb, hCb0, hCb⟩ := pos_bound G
  obtain ⟨Cper, hCper0, hCper⟩ := period_bounds G
  set ε₁ := ε / (Cper + 1)
  have hε₁ : 0 < ε₁ := by positivity
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 ((hk 0 ε₁ hε₁).and (hk 1 ε₁ hε₁))
  set M := |PhiE G Λ ν o a r₀ 0 - G.pos r₀ 0| + |PhiE G Λ ν o a r₀ 1 - G.pos r₀ 1|
  refine ⟨ε₁ * ((N : ℝ) + 1 + Cper * Cb) + M, fun v => ?_⟩
  have hzv : ‖zc G v‖ ≤ Cper * (‖G.pos v‖ + Cb) := by
    rw [← norm_cast_pt]
    refine ((hCper _).2).trans (mul_le_mul_of_nonneg_left ?_ hCper0.le)
    calc ‖G.period (fun i => (zc G v i : ℝ))‖
        = ‖G.pos v - (G.pos v - G.period (fun i => (zc G v i : ℝ)))‖ := by rw [sub_sub_cancel]
      _ ≤ ‖G.pos v‖ + ‖G.pos v - G.period (fun i => (zc G v i : ℝ))‖ := norm_sub_le _ _
      _ ≤ ‖G.pos v‖ + Cb := by gcongr; exact hCb v
  set n := max N ⌈‖zc G v‖⌉₊
  have hn : N ≤ n := le_max_left _ _
  have hvn : ‖zc G v‖ ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
  have hnle : (n : ℝ) ≤ N + ‖zc G v‖ + 1 := by
    have h1 : (n : ℝ) ≤ max (N : ℝ) (⌈‖zc G v‖⌉₊ : ℝ) := by simp [n]
    have h2 : (⌈‖zc G v‖⌉₊ : ℝ) ≤ ‖zc G v‖ + 1 := (Nat.ceil_lt_add_one (norm_nonneg _)).le
    refine h1.trans (max_le (by linarith [norm_nonneg (zc G v)]) (by linarith))
  obtain ⟨h0, h1⟩ := hN n hn
  have hM0 : 0 ≤ M := by positivity
  have hfin : ∀ k : Fin 2, |PhiE G Λ ν o a v k - G.pos v k| ≤
      ε * ‖G.pos v‖ + (ε₁ * ((N : ℝ) + 1 + Cper * Cb) + M) := by
    intro k
    have hb : |(PhiE G Λ ν o a v k - G.pos v k) - (PhiE G Λ ν o a r₀ k - G.pos r₀ k)| ≤ ε₁ * n := by
      fin_cases k
      · exact h0 v hvn
      · exact h1 v hvn
    have hMk : |PhiE G Λ ν o a r₀ k - G.pos r₀ k| ≤ M := by
      fin_cases k
      · exact le_add_of_nonneg_right (abs_nonneg _)
      · exact le_add_of_nonneg_left (abs_nonneg _)
    have hε₁C : ε₁ * Cper ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
    calc |PhiE G Λ ν o a v k - G.pos v k|
        ≤ |(PhiE G Λ ν o a v k - G.pos v k) - (PhiE G Λ ν o a r₀ k - G.pos r₀ k)| +
            |PhiE G Λ ν o a r₀ k - G.pos r₀ k| := by
          have := abs_add_le ((PhiE G Λ ν o a v k - G.pos v k) -
            (PhiE G Λ ν o a r₀ k - G.pos r₀ k)) (PhiE G Λ ν o a r₀ k - G.pos r₀ k)
          rwa [sub_add_cancel] at this
      _ ≤ ε₁ * ((N : ℝ) + ‖zc G v‖ + 1) + M := by
          gcongr
          exact hb.trans (mul_le_mul_of_nonneg_left hnle hε₁.le)
      _ ≤ ε₁ * ((N : ℝ) + Cper * (‖G.pos v‖ + Cb) + 1) + M := by gcongr
      _ = ε₁ * Cper * ‖G.pos v‖ + (ε₁ * ((N : ℝ) + 1 + Cper * Cb) + M) := by ring
      _ ≤ ε * ‖G.pos v‖ + (ε₁ * ((N : ℝ) + 1 + Cper * Cb) + M) := by
          gcongr
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
  rw [Real.norm_eq_abs]
  simpa using hfin k

end StationaryHarmonic.Lattice.PlanarPeriodic.CorrAux
