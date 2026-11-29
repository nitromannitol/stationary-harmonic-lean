import StationaryHarmonic.Lattice.PlanarPeriodic.CorrGeom

/-!
# Harmonic coordinates on a periodic graph: Caccioppoli's inequality

For a harmonic function `u`, a cutoff `η` supported in a finite set `S` and a finite set `T`
containing `S` and its neighbours, `Σ A (η_x² + η_y²)(u_y - u_x)² ≤ 2 Σ A (η_y - η_x)² (v_x + v_y)²`,
`v = u - b`, the sums over ordered pairs of `T` with `A = c 1_{x ∼ y}`.
-/

noncomputable section

open Finset

namespace StationaryHarmonic.Lattice.PlanarPeriodic.CorrAux

variable {V : Type} {G : SimpleGraph V} [G.LocallyFinite]

open Classical in
/-- The conductances, extended by zero off the edges. -/
def Aw (G : SimpleGraph V) (c : V → V → ℝ) (x y : V) : ℝ := if G.Adj x y then c x y else 0

omit [G.LocallyFinite] in
theorem Aw_symm {c : V → V → ℝ} (hc : ∀ x y, G.Adj x y → c x y = c y x) (x y : V) :
    Aw G c x y = Aw G c y x := by
  unfold Aw
  by_cases h : G.Adj x y
  · rw [if_pos h, if_pos h.symm, hc x y h]
  · rw [if_neg h, if_neg (fun h' => h h'.symm)]

omit [G.LocallyFinite] in
theorem Aw_nonneg {c : V → V → ℝ} (hc : ∀ x y, G.Adj x y → 0 ≤ c x y) (x y : V) :
    0 ≤ Aw G c x y := by
  unfold Aw; split_ifs with h
  · exact hc x y h
  · exact le_rfl

/-- The harmonic sum at `x`, over a finite set containing the neighbours of `x`. -/
theorem harm_sum {c : V → V → ℝ} {u : V → ℝ} (hu : GraphHarmonic G c u) {T : Finset V} {x : V}
    (hT : G.neighborFinset x ⊆ T) : ∑ y ∈ T, Aw G c x y * (u y - u x) = 0 := by
  classical
  rw [← hu x]
  have : ∑ y ∈ T, Aw G c x y * (u y - u x) =
      ∑ y ∈ T.filter (G.Adj x ·), c x y * (u y - u x) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ => ?_
    unfold Aw; split_ifs <;> simp
  rw [this]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext y
  simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
  exact ⟨fun h => h.2, fun h => ⟨hT ((SimpleGraph.mem_neighborFinset _ _ _).2 h), h⟩⟩

/-- The pointwise inequality behind Caccioppoli's inequality. -/
theorem cacc_pt (p q a b : ℝ) :
    (p ^ 2 + q ^ 2) / 2 * (b - a) ^ 2 + (q ^ 2 - p ^ 2) * ((a + b) / 2) * (b - a) ≥
      (p ^ 2 + q ^ 2) / 4 * (b - a) ^ 2 - (q - p) ^ 2 * (a + b) ^ 2 / 2 := by
  nlinarith [sq_nonneg ((p + q) * (b - a) / 4 + (q - p) * (a + b) / 2),
    sq_nonneg (p - q), sq_nonneg (b - a)]

/-- **Caccioppoli's inequality**, as a finite sum. -/
theorem cacc_sum {c : V → V → ℝ} (hc : ∀ x y, G.Adj x y → c x y = c y x)
    (hc0 : ∀ x y, G.Adj x y → 0 ≤ c x y) {u : V → ℝ} (hu : GraphHarmonic G c u) (b : ℝ)
    {η : V → ℝ} {T : Finset V} (hT : ∀ x ∈ T, η x ≠ 0 → G.neighborFinset x ⊆ T) :
    ∑ x ∈ T, ∑ y ∈ T, Aw G c x y * ((η x ^ 2 + η y ^ 2) / 4 * (u y - u x) ^ 2) ≤
      ∑ x ∈ T, ∑ y ∈ T, Aw G c x y * ((η y - η x) ^ 2 * (u x - b + (u y - b)) ^ 2 / 2) := by
  set v : V → ℝ := fun x => u x - b
  have hv : ∀ x y, u y - u x = v y - v x := fun x y => by simp only [v]; ring
  -- the tested equation
  have h1 : ∑ x ∈ T, ∑ y ∈ T, Aw G c x y * (η x ^ 2 * v x * (v y - v x)) = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    by_cases hη : η x = 0
    · simp [hη]
    · have := harm_sum hu (hT x hx hη)
      simp only [hv] at this
      calc ∑ y ∈ T, Aw G c x y * (η x ^ 2 * v x * (v y - v x))
          = η x ^ 2 * v x * ∑ y ∈ T, Aw G c x y * (v y - v x) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
        _ = 0 := by rw [this, mul_zero]
  have h2 : ∑ x ∈ T, ∑ y ∈ T, Aw G c x y * (η y ^ 2 * v y * (v x - v y)) = 0 := by
    rw [Finset.sum_comm]
    simp only [Aw_symm hc]
    exact h1
  have h3 : ∑ x ∈ T, ∑ y ∈ T, Aw G c x y * ((η x ^ 2 + η y ^ 2) / 2 * (v y - v x) ^ 2 +
      (η y ^ 2 - η x ^ 2) * ((v x + v y) / 2) * (v y - v x)) = 0 := by
    have e : ∀ x y, Aw G c x y * ((η x ^ 2 + η y ^ 2) / 2 * (v y - v x) ^ 2 +
        (η y ^ 2 - η x ^ 2) * ((v x + v y) / 2) * (v y - v x)) =
        -(Aw G c x y * (η x ^ 2 * v x * (v y - v x)) +
          Aw G c x y * (η y ^ 2 * v y * (v x - v y))) := fun x y => by ring
    simp only [e, Finset.sum_neg_distrib, Finset.sum_add_distrib, h1, h2, add_zero, neg_zero]
  have h4 : ∀ x y, Aw G c x y * ((η x ^ 2 + η y ^ 2) / 4 * (v y - v x) ^ 2) -
      Aw G c x y * ((η y - η x) ^ 2 * (v x + v y) ^ 2 / 2) ≤
      Aw G c x y * ((η x ^ 2 + η y ^ 2) / 2 * (v y - v x) ^ 2 +
        (η y ^ 2 - η x ^ 2) * ((v x + v y) / 2) * (v y - v x)) := by
    intro x y
    have := cacc_pt (η x) (η y) (v x) (v y)
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (by linarith) (Aw_nonneg hc0 x y)
  have h5 := Finset.sum_le_sum fun x (_ : x ∈ T) => Finset.sum_le_sum fun y (_ : y ∈ T) => h4 x y
  rw [h3] at h5
  simp only [Finset.sum_sub_distrib] at h5
  simp only [hv]
  linarith

/-! ### Caccioppoli's inequality on boxes -/

/-- The cutoff `t ↦ max 0 (min 1 (2 - t / R))`. -/
def cut (R t : ℝ) : ℝ := max 0 (min 1 (2 - t / R))

theorem cut_lip {R : ℝ} (hR : 0 < R) (s t : ℝ) : |cut R s - cut R t| ≤ |s - t| / R := by
  unfold cut
  rw [max_comm 0, max_comm 0]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero]
  refine max_le (div_nonneg (abs_nonneg _) hR.le) (le_of_eq ?_)
  rw [show 2 - s / R - (2 - t / R) = -(s - t) / R by field_simp; ring, abs_div, abs_neg,
    abs_of_pos hR]

theorem cut_one {R t : ℝ} (hR : 0 < R) (ht : t ≤ R) : cut R t = 1 := by
  unfold cut
  have : 1 ≤ 2 - t / R := by have := (div_le_one hR).2 ht; linarith
  rw [min_eq_left this, max_eq_right zero_le_one]

theorem cut_zero {R t : ℝ} (hR : 0 < R) (ht : 2 * R ≤ t) : cut R t = 0 := by
  unfold cut
  have : 2 - t / R ≤ 0 := by
    have := (le_div_iff₀ hR).2 (by linarith : 2 * R ≤ t); linarith
  rw [min_eq_right (this.trans zero_le_one), max_eq_left this]

theorem cut_mem (R t : ℝ) : 0 ≤ cut R t ∧ cut R t ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

section Box

variable {V : Type}

open StationaryHarmonic.Homogenization.Correctors (mem_cube_iff_norm)

open Classical in
/-- The degree-weighted double sum. -/
theorem double_sum_le {H : SimpleGraph V} [H.LocallyFinite] {Δ : ℕ}
    (hΔ : ∀ x, (H.neighborFinset x).card ≤ Δ) (T : Finset V) (f : V → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ T, ∑ y ∈ T, (if H.Adj x y then f x + f y else 0) ≤ 2 * Δ * ∑ x ∈ T, f x := by
  classical
  have h1 : ∀ x, ∑ y ∈ T, (if H.Adj x y then f x else 0) ≤ Δ * f x := by
    intro x
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (hf x)
    have : (T.filter (H.Adj x ·)).card ≤ (H.neighborFinset x).card :=
      Finset.card_le_card fun y hy => (H.mem_neighborFinset _ _).2 (Finset.mem_filter.1 hy).2
    exact_mod_cast this.trans (hΔ x)
  have e : ∀ x y, (if H.Adj x y then f x + f y else 0) =
      (if H.Adj x y then f x else 0) + (if H.Adj y x then f y else 0) := by
    intro x y
    by_cases h : H.Adj x y
    · rw [if_pos h, if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg h, if_neg (fun h' => h h'.symm), add_zero]
  simp only [e, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun x y => if H.Adj y x then f y else 0)]
  have := Finset.sum_le_sum fun x (_ : x ∈ T) => h1 x
  rw [← Finset.mul_sum] at this
  linarith

open Classical in
/-- **Caccioppoli's inequality on boxes.** -/
theorem cacc_box (G : PeriodicPlaneGraph V) {Λ : ℝ} (hΛ : 1 ≤ Λ) {c : V → V → ℝ}
    (hc : GraphCondBounds G.graph Λ c) {u : V → ℝ} (hu : GraphHarmonic G.graph c u) (b : ℝ)
    {K Δ : ℕ} (hK : ∀ x y, G.graph.Adj x y → ‖zc G y - zc G x‖ ≤ K)
    (hΔ : ∀ x, (G.graph.neighborFinset x).card ≤ Δ) (cen : Pt 2) {R : ℕ} (hR : 1 ≤ R) :
    ∑ x ∈ vbox G cen R, ∑ y ∈ G.graph.neighborFinset x, (u y - u x) ^ 2 ≤
      8 * Λ ^ 2 * K ^ 2 * Δ / (R : ℝ) ^ 2 * ∑ x ∈ vbox G cen (2 * R + K), (u x - b) ^ 2 := by
  have hΛ0 : 0 < Λ := by linarith
  have hRr : (0 : ℝ) < R := by exact_mod_cast hR
  set T := vbox G cen (2 * R + K)
  set η : V → ℝ := fun x => cut R ‖zc G x - cen‖
  have hcs : ∀ x y, G.graph.Adj x y → c x y = c y x := fun x y h => (hc x y h).1
  have hc0 : ∀ x y, G.graph.Adj x y → 0 ≤ c x y := fun x y h =>
    (inv_nonneg.2 hΛ0.le).trans (hc x y h).2.1
  have hT : ∀ x ∈ T, η x ≠ 0 → G.graph.neighborFinset x ⊆ T := by
    intro x _ hx y hy
    rw [SimpleGraph.mem_neighborFinset] at hy
    have h1 : ‖zc G x - cen‖ < 2 * R := by
      by_contra h; push Not at h; exact hx (cut_zero hRr h)
    rw [mem_vbox, mem_cube_iff_norm]
    have := hK x y hy
    calc ‖zc G y - cen‖ = ‖(zc G y - zc G x) + (zc G x - cen)‖ := by abel_nf
      _ ≤ ‖zc G y - zc G x‖ + ‖zc G x - cen‖ := norm_add_le _ _
      _ ≤ ((2 * R + K : ℕ) : ℝ) := by push_cast; linarith
  have main := cacc_sum hcs hc0 hu b hT
  -- the left side
  have hA : ∑ x ∈ vbox G cen R, ∑ y ∈ G.graph.neighborFinset x, (u y - u x) ^ 2 ≤
      4 * Λ * ∑ x ∈ T, ∑ y ∈ T, Aw G.graph c x y * ((η x ^ 2 + η y ^ 2) / 4 * (u y - u x) ^ 2) := by
    have hsub : vbox G cen R ⊆ T := fun x hx => by
      rw [mem_vbox, mem_cube_iff_norm] at hx ⊢
      push_cast; linarith [norm_nonneg (zc G x - cen)]
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun x hx => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg hsub
      fun x _ _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun y _ =>
        mul_nonneg (Aw_nonneg hc0 x y) (by positivity)))
    have hη1 : η x = 1 := cut_one hRr (by
      rw [mem_vbox, mem_cube_iff_norm] at hx; exact hx)
    have hN := hT x (hsub hx) (by rw [hη1]; norm_num)
    rw [Finset.mul_sum, ← Finset.sum_subset hN (fun y _ hy => by
      rw [SimpleGraph.mem_neighborFinset] at hy
      simp only [Aw, if_neg hy, zero_mul, mul_zero])]
    refine Finset.sum_le_sum fun y hy => ?_
    rw [SimpleGraph.mem_neighborFinset] at hy
    simp only [Aw, if_pos hy, hη1]
    have h1 : 1 ≤ Λ * c x y := by
      have := mul_le_mul_of_nonneg_left (hc x y hy).2.1 hΛ0.le
      rwa [mul_inv_cancel₀ hΛ0.ne'] at this
    have h2 : 0 ≤ η y ^ 2 := sq_nonneg _
    have h3 : 1 ≤ Λ * c x y * (1 + η y ^ 2) := by nlinarith
    calc (u y - u x) ^ 2 ≤ Λ * c x y * (1 + η y ^ 2) * (u y - u x) ^ 2 :=
          le_mul_of_one_le_left (sq_nonneg _) h3
      _ = 4 * Λ * (c x y * ((1 ^ 2 + η y ^ 2) / 4 * (u y - u x) ^ 2)) := by ring
  -- the right side
  have hB : ∑ x ∈ T, ∑ y ∈ T, Aw G.graph c x y * ((η y - η x) ^ 2 * (u x - b + (u y - b)) ^ 2 / 2) ≤
      Λ * ((K : ℝ) / R) ^ 2 * ∑ x ∈ T, ∑ y ∈ T,
        (if G.graph.Adj x y then (u x - b) ^ 2 + (u y - b) ^ 2 else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    by_cases hxy : G.graph.Adj x y
    · simp only [Aw, if_pos hxy]
      have hlip : (η y - η x) ^ 2 ≤ ((K : ℝ) / R) ^ 2 := by
        have h1 := cut_lip hRr ‖zc G y - cen‖ ‖zc G x - cen‖
        have h2 : |‖zc G y - cen‖ - ‖zc G x - cen‖| ≤ K := by
          refine (abs_norm_sub_norm_le _ _).trans ?_
          rw [show zc G y - cen - (zc G x - cen) = zc G y - zc G x by abel]
          exact hK x y hxy
        have h3 : |η y - η x| ≤ K / R := h1.trans (div_le_div_of_nonneg_right h2 hRr.le)
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h3 2
      have hc1 := (hc x y hxy).2.2
      have hcx := hc0 x y hxy
      have hsq : (u x - b + (u y - b)) ^ 2 / 2 ≤ (u x - b) ^ 2 + (u y - b) ^ 2 := by
        nlinarith [sq_nonneg (u x - b - (u y - b))]
      calc c x y * ((η y - η x) ^ 2 * (u x - b + (u y - b)) ^ 2 / 2)
          = c x y * (η y - η x) ^ 2 * ((u x - b + (u y - b)) ^ 2 / 2) := by ring
        _ ≤ Λ * ((K : ℝ) / R) ^ 2 * ((u x - b) ^ 2 + (u y - b) ^ 2) := by
            gcongr
    · simp [Aw, hxy]
  have hC := double_sum_le (H := G.graph) hΔ T (fun x => (u x - b) ^ 2) fun _ => sq_nonneg _
  calc ∑ x ∈ vbox G cen R, ∑ y ∈ G.graph.neighborFinset x, (u y - u x) ^ 2
      ≤ 4 * Λ * (Λ * ((K : ℝ) / R) ^ 2 * (2 * Δ * ∑ x ∈ T, (u x - b) ^ 2)) := by
        refine hA.trans ?_
        gcongr
        exact main.trans (hB.trans (by gcongr))
    _ = _ := by field_simp; ring

end Box

end StationaryHarmonic.Lattice.PlanarPeriodic.CorrAux
