import StationaryHarmonic.Planarity.Theorem15Geom.Paths
import StationaryHarmonic.Planarity.Theorem15Geom.Area

/-!
# Section 5.1: proof of Theorem 1.5, Step 2 (grid paths, strip areas, Cauchy–Schwarz)

Paper, in the numbering of `Planarity/Defs.lean`: Section 5.1, proof of Theorem 1.5, Step 2. The statement is
deterministic: it holds for every realization of the event of Step 1.

`z_x = (h(x), g(F_x))` with `F_x = x + [0, 1]²` the face with corner `x`, so `z_x = (h x, g x)`;
`B_r = boxB s r`; `markedIn h g n B` is the set of marked `x ∈ Q_n` with `z_x ∈ B`; `bigIncr h n` is
`b_n`. Below, `c₀` is the constant of Step 1 and `c₁` the constant produced here (the paper's `c`,
which depends only on `p` and `λ`).

| Lean | Paper |
| --- | --- |
| `Theorem15GeomAux.edge_bound` (`Theorem15Geom/Sides.lean`) | the two segments replacing an edge are sides of `T_{x,y}` and `T_{y,y+e_{3-i}}`; each `T_e` arises at most twice (`sum_edgeW_le`) |
| `Theorem15GeomAux.path_bound`, `length_sum_bound` (`Theorem15Geom/Paths.lean`, `Length.lean`) | the horizontal-then-vertical paths; the length inside `B_{2R}`; `cn⁴R ≤ 2(2n+1)³ Σ ℓ_e` |
| `Theorem15GeomAux.sum_sideLen_sq_le` (`Theorem15Geom/Area.lean`) | `Σ ℓ_e² ≤ λ(12R)²` |
| `Theorem15GeomAux.sum_small_le`, `sq_sum_big_le`, `final_arith` | the Cauchy–Schwarz inequality and the conclusion for `n` large |
| `theorem_1_5_step_2` | Step 2: at least `cn²` edges `{x, y}` in `Q_{n+1}` have `|h(y) - h(x)| > √n`, for `n` large (the two sides of rectangles along each edge; the horizontal-then-vertical paths; the length of a curve from `B_R` to the outside of `B_{2R}`; `cn⁴R ≤ 2(2n+1)³ Σ ℓ_e`; `Σ ℓ_e² ≤ λ(12R)²`; the Cauchy–Schwarz inequality) |
-/

noncomputable section

open Finset MeasureTheory

namespace StationaryHarmonic.Planarity

open StationaryHarmonic.Homogenization StationaryHarmonic.Lattice

namespace Theorem15GeomAux

theorem card_edgesQ_le (m : ℕ) : ((edgesQ m).card : ℝ) ≤ 2 * (2 * m + 1) ^ 2 := by
  have h1 : (edgesQ m).card ≤ (cube 2 m ×ˢ (univ : Finset (Fin 2))).card := card_filter_le _ _
  rw [card_product, card_univ, Fintype.card_fin] at h1
  have h2 : ((edgesQ m).card : ℝ) ≤ (cube 2 m).card * 2 := by exact_mod_cast h1
  rw [card_cube_two] at h2
  linarith

open Classical in
theorem bigIncr_eq (h : Pt 2 → ℝ) (n : ℕ) :
    bigIncr h n = ((edgesQ (n + 1)).filter
      fun e => Real.sqrt n < |h (e.1 + unitVec e.2) - h e.1|).card := by
  simp only [bigIncr, edgesQ, filter_filter]

open Classical in
/-- The edges with `|h(y) - h(x)| ≤ √n`: their sides have length at most `λ√n`. -/
theorem sum_small_le {Λ : ℝ} (hΛ : 1 ≤ Λ) {c : Pt 2 → Fin 2 → ℝ} {h g : Pt 2 → ℝ}
    (hc : CondBounds Λ c) (hd : DualEq c h g) (s R : ℝ) (n : ℕ) :
    ∑ e ∈ (edgesQ (n + 1)).filter (fun e => ¬ Real.sqrt n < |h (e.1 + unitVec e.2) - h e.1|),
      sideLen h g s R e.1 e.2 ≤ 2 * (2 * n + 3) ^ 2 * Λ * Real.sqrt n := by
  have hX : 0 ≤ Λ * Real.sqrt n := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  calc _ ≤ ∑ e ∈ (edgesQ (n + 1)).filter
          (fun e => ¬ Real.sqrt n < |h (e.1 + unitVec e.2) - h e.1|), Λ * Real.sqrt n :=
        sum_le_sum fun e he => (sideLen_le hΛ hc hd e.1 e.2).trans
          (mul_le_mul_of_nonneg_left (not_lt.1 (mem_filter.1 he).2) (by linarith))
    _ ≤ (edgesQ (n + 1)).card * (Λ * Real.sqrt n) := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_filter_le _ _) hX
    _ ≤ 2 * (2 * ((n + 1 : ℕ) : ℝ) + 1) ^ 2 * (Λ * Real.sqrt n) :=
        mul_le_mul_of_nonneg_right (card_edgesQ_le _) hX
    _ = _ := by push_cast; ring

open Classical in
/-- The Cauchy–Schwarz inequality on the edges with `|h(y) - h(x)| > √n`. -/
theorem sq_sum_big_le {Λ : ℝ} (hΛ : 1 ≤ Λ) {c : Pt 2 → Fin 2 → ℝ} {h g : Pt 2 → ℝ}
    (hc : CondBounds Λ c) (hd : DualEq c h g) (hdisj : RectDisjoint h g) (s : ℝ) {R : ℝ}
    (hR : 0 ≤ R) (n : ℕ) :
    (∑ e ∈ (edgesQ (n + 1)).filter (fun e => Real.sqrt n < |h (e.1 + unitVec e.2) - h e.1|),
      sideLen h g s R e.1 e.2) ^ 2 ≤ (bigIncr h n : ℝ) * (Λ * (12 * R) ^ 2) := by
  rw [bigIncr_eq]
  refine sq_sum_le_card_mul_sum_sq.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _).trans
    (sum_sideLen_sq_le hΛ hc hd hdisj s hR _)

/-- The conclusion for `n` large: `cn⁴R ≤ 2(2n+1)³(Σ_small + Σ_big)`, `Σ_small ≤ Cn^{5/2}`,
`Σ_big ≤ 12R√(λ b_n)` and `R ≥ c₀n²` give `b_n ≥ c₁n²`. -/
theorem final_arith {n c₀ Λ R Ssm Sbg B : ℝ} (hn : 1 ≤ n) (hc₀ : 0 < c₀) (hΛ : 1 ≤ Λ)
    (hR : c₀ * n ^ 2 ≤ R)
    (h1 : c₀ ^ 2 * n ^ 4 * R ≤ 2 * (2 * n + 1) ^ 3 * (Ssm + Sbg))
    (h2 : Ssm ≤ 2 * (2 * n + 3) ^ 2 * Λ * Real.sqrt n)
    (h3 : Sbg ^ 2 ≤ B * (Λ * (12 * R) ^ 2))
    (h4 : 5400 * Λ / c₀ ^ 3 ≤ Real.sqrt n) :
    c₀ ^ 4 / (1679616 * Λ) * n ^ 2 ≤ B := by
  have hn0 : 0 < n := by linarith
  have hR0 : 0 < R := lt_of_lt_of_le (by positivity) hR
  have hΛ0 : 0 < Λ := by linarith
  have hs0 : 0 ≤ Real.sqrt n := Real.sqrt_nonneg n
  have hss : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn0.le
  have ha : (2 * n + 1) ^ 3 ≤ 27 * n ^ 3 := by
    calc (2 * n + 1) ^ 3 ≤ (3 * n) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
      _ = 27 * n ^ 3 := by ring
  have hb : (2 * n + 3) ^ 2 ≤ 25 * n ^ 2 := by
    calc (2 * n + 3) ^ 2 ≤ (5 * n) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      _ = 25 * n ^ 2 := by ring
  have hX : 0 ≤ Λ * Real.sqrt n := by positivity
  have hd : 5400 * (Λ * Real.sqrt n) ≤ c₀ ^ 3 * n := by
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < c₀ ^ 3)).1 h4
    calc 5400 * (Λ * Real.sqrt n) = (5400 * Λ) * Real.sqrt n := by ring
      _ ≤ (Real.sqrt n * c₀ ^ 3) * Real.sqrt n := mul_le_mul_of_nonneg_right this hs0
      _ = c₀ ^ 3 * (Real.sqrt n * Real.sqrt n) := by ring
      _ = c₀ ^ 3 * n := by rw [hss]
  have hc : Ssm ≤ 50 * n ^ 2 * (Λ * Real.sqrt n) := by
    have := mul_le_mul_of_nonneg_right hb hX
    nlinarith
  have hsum0 : 0 ≤ Ssm + Sbg := by
    by_contra hneg
    have h5 : 2 * (2 * n + 1) ^ 3 * (Ssm + Sbg) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) (not_le.1 hneg)
    have h6 : 0 ≤ c₀ ^ 2 * n ^ 4 * R := by positivity
    linarith
  have he : n ^ 3 * (c₀ ^ 2 * n * R) ≤ n ^ 3 * (54 * (Ssm + Sbg)) := by
    calc n ^ 3 * (c₀ ^ 2 * n * R) = c₀ ^ 2 * n ^ 4 * R := by ring
      _ ≤ 2 * (2 * n + 1) ^ 3 * (Ssm + Sbg) := h1
      _ ≤ 2 * (27 * n ^ 3) * (Ssm + Sbg) := by gcongr
      _ = _ := by ring
  have he' := le_of_mul_le_mul_left he (by positivity)
  have h5 : c₀ ^ 3 * n ^ 3 ≤ c₀ ^ 2 * n * R := by
    calc c₀ ^ 3 * n ^ 3 = c₀ ^ 2 * n * (c₀ * n ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hR (by positivity)
  have h6 := mul_le_mul_of_nonneg_left hd (sq_nonneg n)
  have hg : c₀ ^ 2 * n * R / 108 ≤ Sbg := by nlinarith
  have hh := (pow_le_pow_left₀ (by positivity) hg 2).trans h3
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have h7 : R ^ 2 * (c₀ ^ 4 * n ^ 2) ≤ R ^ 2 * (B * (1679616 * Λ)) := by nlinarith
  exact le_of_mul_le_mul_left h7 (by positivity)

end Theorem15GeomAux

open Theorem15GeomAux in
/-- **Theorem 1.5, Step 2.** For `λ ≥ 1` and `c₀ > 0` there are `c₁ > 0` and `n₀` such that for
`n ≥ n₀`: if `λ⁻¹ ≤ a ≤ λ`, `g` satisfies (5.1), the rectangles `T_e` have disjoint interiors, and
for some `s` and `R ≥ c₀n²` at least `c₀n²` marked sites `x ∈ Q_n` have `z_x ∈ B_R` and at least
`c₀n²` have `z_x ∉ B_{2R}`, then at least `c₁n²` edges `{x, y}` in `Q_{n+1}` have
`|h(y) - h(x)| > √n`. -/
theorem theorem_1_5_step_2 {Λ : ℝ} (hΛ : 1 ≤ Λ) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (c : Pt 2 → Fin 2 → ℝ) (h g : Pt 2 → ℝ),
      CondBounds Λ c → DualEq c h g → RectDisjoint h g → ∀ s R : ℝ, c₀ * (n : ℝ) ^ 2 ≤ R →
      c₀ * (n : ℝ) ^ 2 ≤ ((markedIn h g n (boxB s R)).card : ℝ) →
      c₀ * (n : ℝ) ^ 2 ≤ ((markedIn h g n (boxB s (2 * R))ᶜ).card : ℝ) →
      c₁ * (n : ℝ) ^ 2 ≤ (bigIncr h n : ℝ) := by
  classical
  refine ⟨c₀ ^ 4 / (1679616 * Λ), by positivity, max 1 ⌈(5400 * Λ / c₀ ^ 3) ^ 2⌉₊, ?_⟩
  intro n hn c h g hc hd hdisj s R hR hin hout
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast le_of_max_le_left hn
  have hsq : 5400 * Λ / c₀ ^ 3 ≤ Real.sqrt n := by
    refine Real.le_sqrt_of_sq_le ((Nat.le_ceil _).trans ?_)
    exact_mod_cast le_of_max_le_right hn
  have hR0 : 0 ≤ R := le_trans (by positivity) hR
  have hlen := length_sum_bound h g s hR0 n
  have hpairs : c₀ ^ 2 * (n : ℝ) ^ 4 ≤ ((markedIn h g n (boxB s R)).card : ℝ) *
      ((markedIn h g n (boxB s (2 * R))ᶜ).card : ℝ) := by
    have := mul_le_mul hin hout (by positivity) (by positivity)
    nlinarith
  rw [← sum_filter_add_sum_filter_not (edgesQ (n + 1))
    (fun e => Real.sqrt n < |h (e.1 + unitVec e.2) - h e.1|)] at hlen
  refine final_arith hn1 hc₀ hΛ hR ?_ (sum_small_le hΛ hc hd s R n)
    (sq_sum_big_le hΛ hc hd hdisj s hR0 n) hsq
  rw [add_comm (∑ e ∈ _ with ¬ _, _)]
  calc c₀ ^ 2 * (n : ℝ) ^ 4 * R ≤ _ * R := mul_le_mul_of_nonneg_right hpairs hR0
    _ ≤ _ := hlen

end StationaryHarmonic.Planarity
