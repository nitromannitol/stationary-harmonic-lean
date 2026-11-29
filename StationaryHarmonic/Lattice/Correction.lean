import StationaryHarmonic.Lattice.Defs
import StationaryHarmonic.Homogenization.Correction
import StationaryHarmonic.Homogenization.Counterexample

/-!
# Section 5.3: Lemma 5.3 (correcting the conductances)

Paper: Section 5.3: Lemma 5.3, (5.1), and its proof
(Step 1: the recursive correction `J` and its bound `ε|h(p(x))|/(10√2 - 14)`; Step 2: the
conductances `a(x, p(x)) = 1 + J(x)/(h(p(x)) - h(x))`). The declaration names keep the numbers of
the text this file was first written from, where the lemma is Lemma 5.6.
`Planarity/Higher.lean` restates the lemma and its two Steps (`Planarity.lemma_5_3`,
`Planarity.lemma_5_3_step_1`, `Planarity.lemma_5_3_step_2`). Here `μ = 3 + 2√2` (`mu`), so `1 - 5/μ = 10√2 - 14`
and `1 - 1/μ = 2√2 - 2`.

The parent `p(x)` is Homogenization's `parent dir h x` for an order `dir` of the six directions (`ValidDirs`);
`J` is `corrJ dir h` (the recursion of `corrJFuel` with enough fuel), and the conductances are
`corrCond dir h` (`c x j` on `{x, x + e_j}`). `6 Δh(x) = Σ_{y ∼ x} (h(y) - h(x))` since `Δ` is
normalized (`LSA.discreteLaplacian`).

| Lean | Paper |
| --- | --- |
| `parent_parent_ne` | "the parent of `x` is not a child of `x`" |
| `card_children_le` | "each site has at most five children" |
| `corrJ_eq` | Step 1: the recursion `J(x) = -6Δh(x) + Σ_{p(y) = x} J(y)`, which defines `J` (each site has finitely many descendants; induction on `⌊log_μ |h(x)|⌋`) |
| `corrJ_bound` | Step 1: `|J(x)| ≤ ε|h(p(x))| + 5ε|h(x)|/(10√2 - 14) ≤ ε|h(p(x))|/(10√2 - 14)`, with `(1 - 5/μ)⁻¹ = (10√2 - 14)⁻¹` |
| `corrCond_bound` | Step 2: `|a(x, p(x)) - 1| ≤ 9ε` |
| `corrCond_harmonic` | Step 2, the last display: `Σ_{|y - x| = 1} a(x, y)(h(y) - h(x)) = 0` |
| `corrCond_shift`, `corrCond_measurable` | "These are given by an explicit formula in `h`, and replacing `h` by `h(· + z)` replaces `a(x, y)` by `a(x + z, y + z)`" |
| `lemma_5_6` | **Lemma 5.3** |

The helpers are in the namespace `CorrectionAux`:

| Lean | Paper (proof of Lemma 5.3) |
| --- | --- |
| `lvl`, `lvl_lt_parent` | "`|h| ≥ 1` grows by a factor at least `3 + 2√2` from a child to its parent": the integer `⌊log_μ |h(x)|⌋ ≥ 0` is smaller at each child |
| `corrJFuel_stable` | the induction on that integer: enough fuel does not change the value |
| `five_lt_mu`, `mu_lt_six`, `prod_eq`, `prod_gt` | `(10√2 - 14)(2√2 - 2) = (1 - 5/μ)(1 - 1/μ) = 4/μ² > 1/9` |
| `abs_corrJ_div_le` | Step 2: `|h(p(x)) - h(x)| ≥ (2√2 - 2)|h(p(x))|` and the bound `9ε` |
| `sum_dir` | the sum over the six directions is the sum over the six neighbours |
| `corrCond_mul_fwd`, `corrCond_mul_bwd` | the terms `a(x, y)(h(y) - h(x))` of the last display |
| `corrJ_shift`, `measurable_corrJ` | measurability and translation of `J` |

Reused from Homogenization: in `Homogenization.CorrectionLemma`, only facts on the six neighbours and on shifts and measurability of
`parent` and `6Δh`; also `Homogenization.CounterexampleAux.five_lt_mu` and `mu_add_inv`. Homogenization's `lemma_6_6` states the lemma with growth factor `θ > 5`, bound
`η / ((1 - 5/θ)(1 - 1/θ))` and descendant sums; it is not used.
-/

noncomputable section

open Finset MeasureTheory

namespace StationaryHarmonic.Lattice

open StationaryHarmonic.LSA (discreteLaplacian)

namespace CorrectionAux

variable {dir : Fin 6 → Pt 3} {h : Pt 3 → ℝ}

/-! ### The constant `μ` -/

theorem five_lt_mu : 5 < mu := Homogenization.CounterexampleAux.five_lt_mu

theorem mu_pos : 0 < mu := by linarith [five_lt_mu]

theorem one_lt_mu : 1 < mu := by linarith [five_lt_mu]

theorem mu_lt_six : mu < 6 := by
  have h6 := Homogenization.mu_add_inv
  have : 0 < mu⁻¹ := inv_pos.2 mu_pos
  linarith

theorem one_sub_five_pos : 0 < 1 - 5 / mu := by
  rw [sub_pos, div_lt_one mu_pos]; exact five_lt_mu

theorem one_sub_one_pos : 0 < 1 - 1 / mu := by
  rw [sub_pos, div_lt_one mu_pos]; exact one_lt_mu

/-- `(1 - 5/μ)(1 - 1/μ) = 4/μ²`. -/
theorem prod_eq : (1 - 5 / mu) * (1 - 1 / mu) = 4 / mu ^ 2 := by
  have h6 := Homogenization.mu_add_inv
  have h0 : mu ≠ 0 := mu_pos.ne'
  have e : mu ^ 2 + 1 = 6 * mu := by
    have := congrArg (fun t => t * mu) h6
    simp only [add_mul, inv_mul_cancel₀ h0] at this
    rw [sq]; exact this
  field_simp
  linear_combination e

/-- `(1 - 5/μ)(1 - 1/μ) = 4/μ² > 1/9`. -/
theorem prod_gt : 1 / 9 < (1 - 5 / mu) * (1 - 1 / mu) := by
  rw [prod_eq, div_lt_div_iff₀ (by norm_num) (pow_pos mu_pos 2)]
  nlinarith [mu_lt_six, mu_pos]

/-! ### The integer `⌊log_μ |h(x)|⌋` -/

/-- The integer `⌊log_μ |h(x)|⌋`. -/
def lvl (h : Pt 3 → ℝ) (x : Pt 3) : ℕ := ⌊Real.logb mu |h x|⌋₊

/-- The integer `⌊log_μ |h(x)|⌋` is smaller at each child than at its parent. -/
theorem lvl_lt_parent (h1 : ∀ x, 1 ≤ |h x|)
    (hgrowth : ∀ x, mu * |h x| ≤ |h (parent dir h x)|) (y : Pt 3) :
    lvl h y < lvl h (parent dir h y) := by
  have hy0 : 0 < |h y| := lt_of_lt_of_le one_pos (h1 y)
  have hlog0 : 0 ≤ Real.logb mu |h y| := Real.logb_nonneg one_lt_mu (h1 y)
  have hstep : Real.logb mu |h y| + 1 ≤ Real.logb mu |h (parent dir h y)| := by
    have := Real.logb_le_logb_of_le one_lt_mu (mul_pos mu_pos hy0) (hgrowth y)
    rwa [Real.logb_mul mu_pos.ne' hy0.ne', Real.logb_self_eq_one one_lt_mu, add_comm] at this
  calc lvl h y < ⌊Real.logb mu |h y|⌋₊ + 1 := Nat.lt_succ_self _
    _ = ⌊Real.logb mu |h y| + 1⌋₊ := (Nat.floor_add_one hlog0).symm
    _ ≤ _ := Nat.floor_le_floor hstep

theorem lvl_lt_of_child (h1 : ∀ x, 1 ≤ |h x|)
    (hgrowth : ∀ x, mu * |h x| ≤ |h (parent dir h x)|) {x y : Pt 3}
    (hy : parent dir h y = x) : lvl h y < lvl h x :=
  hy ▸ lvl_lt_parent h1 hgrowth y

/-- With more than `⌊log_μ |h(x)|⌋` units of fuel, the value of the recursion does not depend on
the fuel. -/
theorem corrJFuel_stable (h1 : ∀ x, 1 ≤ |h x|)
    (hgrowth : ∀ x, mu * |h x| ≤ |h (parent dir h x)|) (k k' : ℕ) (x : Pt 3)
    (hk : lvl h x < k) (hk' : lvl h x < k') : corrJFuel dir h k x = corrJFuel dir h k' x := by
  induction k generalizing k' x with
  | zero => omega
  | succ k ih =>
    cases k' with
    | zero => omega
    | succ k' =>
      simp only [corrJFuel]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs with hi
      · have := lvl_lt_of_child h1 hgrowth hi
        exact ih k' _ (by omega) (by omega)
      · rfl

/-! ### The six neighbours -/

/-- A sum over the six directions `dir` is a sum over the six neighbours. -/
theorem sum_dir (hdir : ValidDirs dir) (x : Pt 3) (F : Pt 3 → ℝ) :
    ∑ i : Fin 6, F (x + dir i) = ∑ j : Fin 3, (F (x + unitVec j) + F (x - unitVec j)) := by
  choose q hq using fun i => Homogenization.CorrectionLemma.dir_cases hdir i
  have hinj : Function.Injective q := by
    intro a b hab
    apply hdir.1
    have : (0 : Pt 3) + dir a = 0 + dir b := by rw [hq a 0, hq b 0, hab]
    simpa using this
  have hbij : Function.Bijective q :=
    (Fintype.bijective_iff_injective_and_card q).2 ⟨hinj, by simp⟩
  rw [Homogenization.CorrectionLemma.sum_nb]
  exact Fintype.sum_bijective q hbij _ _ fun i => by rw [hq]

end CorrectionAux

open CorrectionAux

set_option linter.unusedVariables false in
/-- The parent of `x` is not a child of `x`, when `|h|` grows by `μ` from a child to its parent. -/
theorem parent_parent_ne (dir : Fin 6 → Pt 3) (hdir : ValidDirs dir) (h : Pt 3 → ℝ)
    (h1 : ∀ x, 1 ≤ |h x|) (hgrowth : ∀ x, mu * |h x| ≤ |h (parent dir h x)|) (x : Pt 3) :
    parent dir h (parent dir h x) ≠ x := by
  intro hpp
  have e1 := lvl_lt_parent h1 hgrowth x
  have e2 := lvl_lt_parent h1 hgrowth (parent dir h x)
  rw [hpp] at e2
  omega

open Classical in
/-- Each site has at most five children. -/
theorem card_children_le (dir : Fin 6 → Pt 3) (hdir : ValidDirs dir) (h : Pt 3 → ℝ)
    (h1 : ∀ x, 1 ≤ |h x|) (hgrowth : ∀ x, mu * |h x| ≤ |h (parent dir h x)|) (x : Pt 3) :
    (univ.filter fun i : Fin 6 => parent dir h (x + dir i) = x).card ≤ 5 := by
  -- the parent `x + dir i₀` of `x` is not a child of `x`
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, parent dir h x = x + dir i₀ := ⟨_, rfl⟩
  have hsub : (univ.filter fun i : Fin 6 => parent dir h (x + dir i) = x) ⊆ univ.erase i₀ := by
    intro i hi
    refine Finset.mem_erase.2 ⟨?_, Finset.mem_univ _⟩
    rintro rfl
    rw [Finset.mem_filter] at hi
    exact parent_parent_ne dir hdir h h1 hgrowth x (by rw [hi₀]; exact hi.2)
  refine (Finset.card_le_card hsub).trans ?_
  rw [Finset.card_erase_of_mem (Finset.mem_univ _)]
  simp

set_option linter.unusedVariables false in
/-- Lemma 5.3, Step 1: the recursion `J(x) = -6Δh(x) + Σ_{p(y) = x} J(y)`. -/
theorem corrJ_eq (dir : Fin 6 → Pt 3) (hdir : ValidDirs dir) (h : Pt 3 → ℝ)
    (h1 : ∀ x, 1 ≤ |h x|) (hgrowth : ∀ x, mu * |h x| ≤ |h (parent dir h x)|) (x : Pt 3) :
    corrJ dir h x = -(6 * discreteLaplacian h x) +
      ∑ i : Fin 6, if parent dir h (x + dir i) = x then corrJ dir h (x + dir i) else 0 := by
  change corrJFuel dir h (lvl h x + 1) x = _
  simp only [corrJFuel]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with hi
  · have := lvl_lt_of_child h1 hgrowth hi
    exact corrJFuel_stable h1 hgrowth _ _ _ this (Nat.lt_succ_self _)
  · rfl

/-- Lemma 5.3, Step 1: `|J(x)| ≤ ε|h(p(x))|/(10√2 - 14)` (here `(1 - 5/μ)⁻¹ = (10√2 - 14)⁻¹`), under
(5.1). -/
theorem corrJ_bound {ε : ℝ} (hε : 0 < ε) (dir : Fin 6 → Pt 3) (hdir : ValidDirs dir)
    (h : Pt 3 → ℝ) (h1 : ∀ x, 1 ≤ |h x|)
    (h54 : ∀ x, mu * |h x| ≤ |h (parent dir h x)| ∧
      6 * |discreteLaplacian h x| ≤ ε * |h (parent dir h x)|) (x : Pt 3) :
    |corrJ dir h x| ≤ (1 - 5 / mu)⁻¹ * ε * |h (parent dir h x)| := by
  classical
  have hgrowth : ∀ x, mu * |h x| ≤ |h (parent dir h x)| := fun x => (h54 x).1
  set c : ℝ := (1 - 5 / mu)⁻¹ with hc
  have hc0 : 0 < c := inv_pos.2 one_sub_five_pos
  have hcε : 0 ≤ c * ε := (mul_pos hc0 hε).le
  -- `c = 1 + 5c/μ`
  have hceq : c = 1 + 5 * c / mu := by
    have : c * (1 - 5 / mu) = 1 := inv_mul_cancel₀ one_sub_five_pos.ne'
    linear_combination this
  -- induction on `⌊log_μ |h(x)|⌋`
  suffices key : ∀ n x, lvl h x = n → |corrJ dir h x| ≤ c * ε * |h (parent dir h x)| from
    key _ x rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hxn
    -- each child `y` of `x` satisfies `|J(y)| ≤ cε|h(x)|`
    have hchild : ∀ i : Fin 6,
        |if parent dir h (x + dir i) = x then corrJ dir h (x + dir i) else 0| ≤
          if parent dir h (x + dir i) = x then c * ε * |h x| else 0 := by
      intro i
      split_ifs with hi
      · have hlt : lvl h (x + dir i) < n := hxn ▸ lvl_lt_of_child h1 hgrowth hi
        have := ih _ hlt (x + dir i) rfl
        rwa [hi] at this
      · simp
    have hsum : ∑ i : Fin 6, (if parent dir h (x + dir i) = x then c * ε * |h x| else 0) ≤
        5 * (c * ε * |h x|) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hcε (abs_nonneg _))
      exact_mod_cast card_children_le dir hdir h h1 hgrowth x
    have hL : |-(6 * discreteLaplacian h x)| ≤ ε * |h (parent dir h x)| := by
      rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
      exact (h54 x).2
    have hx : |h x| ≤ |h (parent dir h x)| / mu := by
      rw [le_div_iff₀ mu_pos, mul_comm]; exact hgrowth x
    calc |corrJ dir h x|
        ≤ |-(6 * discreteLaplacian h x)| +
            ∑ i : Fin 6, |if parent dir h (x + dir i) = x then corrJ dir h (x + dir i) else 0| := by
          rw [corrJ_eq dir hdir h h1 hgrowth x]
          exact (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
      _ ≤ ε * |h (parent dir h x)| + 5 * (c * ε * |h x|) :=
          add_le_add hL ((Finset.sum_le_sum fun i _ => hchild i).trans hsum)
      _ ≤ ε * |h (parent dir h x)| + 5 * (c * ε * (|h (parent dir h x)| / mu)) := by
          gcongr
      _ = (1 + 5 * c / mu) * (ε * |h (parent dir h x)|) := by ring
      _ = c * ε * |h (parent dir h x)| := by rw [← hceq, mul_assoc]

namespace CorrectionAux

variable {dir : Fin 6 → Pt 3} {h : Pt 3 → ℝ}

/-- `|J(y)/(h(p(y)) - h(y))| ≤ 9ε`, since `|h(p(y)) - h(y)| ≥ (1 - 1/μ)|h(p(y))|` and
`(1 - 5/μ)(1 - 1/μ) > 1/9`. -/
theorem abs_corrJ_div_le {ε : ℝ} (hε : 0 < ε) (hdir : ValidDirs dir) (h1 : ∀ x, 1 ≤ |h x|)
    (h54 : ∀ x, mu * |h x| ≤ |h (parent dir h x)| ∧
      6 * |discreteLaplacian h x| ≤ ε * |h (parent dir h x)|) (y : Pt 3) :
    |corrJ dir h y / (h (parent dir h y) - h y)| ≤ 9 * ε := by
  have hy : mu * |h y| ≤ |h (parent dir h y)| := (h54 y).1
  have hp0 : 0 < |h (parent dir h y)| := lt_of_lt_of_le one_pos (h1 _)
  have hden : (1 - 1 / mu) * |h (parent dir h y)| ≤ |h (parent dir h y) - h y| := by
    have h2 : |h y| ≤ |h (parent dir h y)| / mu := by
      rw [le_div_iff₀ mu_pos, mul_comm]; exact hy
    calc (1 - 1 / mu) * |h (parent dir h y)|
        = |h (parent dir h y)| - |h (parent dir h y)| / mu := by ring
      _ ≤ |h (parent dir h y)| - |h y| := by linarith
      _ ≤ _ := abs_sub_abs_le_abs_sub _ _
  have hden0 : 0 < |h (parent dir h y) - h y| :=
    lt_of_lt_of_le (mul_pos one_sub_one_pos hp0) hden
  have hc : (1 - 5 / mu)⁻¹ ≤ 9 * (1 - 1 / mu) := by
    rw [inv_le_iff_one_le_mul₀ one_sub_five_pos]
    have := prod_gt
    nlinarith
  rw [abs_div, div_le_iff₀ hden0]
  calc |corrJ dir h y| ≤ (1 - 5 / mu)⁻¹ * ε * |h (parent dir h y)| :=
        corrJ_bound hε dir hdir h h1 h54 y
    _ ≤ 9 * (1 - 1 / mu) * ε * |h (parent dir h y)| := by gcongr
    _ = 9 * ε * ((1 - 1 / mu) * |h (parent dir h y)|) := by ring
    _ ≤ 9 * ε * |h (parent dir h y) - h y| := by
        exact mul_le_mul_of_nonneg_left hden (by positivity)

end CorrectionAux

/-- Lemma 5.3, Step 2: `|a - 1| ≤ 9ε` on every edge, under (5.1). -/
theorem corrCond_bound {ε : ℝ} (hε : 0 < ε) (dir : Fin 6 → Pt 3) (hdir : ValidDirs dir)
    (h : Pt 3 → ℝ) (h1 : ∀ x, 1 ≤ |h x|)
    (h54 : ∀ x, mu * |h x| ≤ |h (parent dir h x)| ∧
      6 * |discreteLaplacian h x| ≤ ε * |h (parent dir h x)|) :
    ∀ x j, |corrCond dir h x j - 1| ≤ 9 * ε := by
  intro x j
  unfold corrCond
  split_ifs with hx hy
  · rw [add_sub_cancel_left, ← hx]
    exact abs_corrJ_div_le hε hdir h1 h54 x
  · rw [add_sub_cancel_left]
    have := abs_corrJ_div_le hε hdir h1 h54 (x + unitVec j)
    rwa [hy] at this
  · rw [sub_self, abs_zero]; positivity

namespace CorrectionAux

variable {dir : Fin 6 → Pt 3} {h : Pt 3 → ℝ}

/-! ### The last display -/

/-- `h(p(x)) ≠ h(x)`. -/
theorem sub_parent_ne (h1 : ∀ x, 1 ≤ |h x|)
    (hgrowth : ∀ x, mu * |h x| ≤ |h (parent dir h x)|) {x y : Pt 3}
    (hy : parent dir h x = y) : h y - h x ≠ 0 := by
  intro he
  have h2 := hgrowth x
  rw [hy, sub_eq_zero.1 he] at h2
  nlinarith [h1 x, one_lt_mu]

/-- `a(x, y)(h(y) - h(x))` for the neighbour `y = x + e_j`: it is `h(y) - h(x)`, plus `J(x)` if
`y = p(x)`, minus `J(y)` if `p(y) = x`. -/
theorem corrCond_mul_fwd (hdir : ValidDirs dir) (h1 : ∀ x, 1 ≤ |h x|)
    (hgrowth : ∀ x, mu * |h x| ≤ |h (parent dir h x)|) (x : Pt 3) (j : Fin 3) :
    corrCond dir h x j * (h (x + unitVec j) - h x) = (h (x + unitVec j) - h x) +
      (if parent dir h x = x + unitVec j then corrJ dir h x else 0) -
      (if parent dir h (x + unitVec j) = x then corrJ dir h (x + unitVec j) else 0) := by
  unfold corrCond
  by_cases hx : parent dir h x = x + unitVec j
  · have hy : ¬ parent dir h (x + unitVec j) = x := fun hy =>
      parent_parent_ne dir hdir h h1 hgrowth x (by rw [hx]; exact hy)
    have hne := sub_parent_ne h1 hgrowth hx
    rw [if_pos hx, if_pos hx, if_neg hy]
    field_simp
    ring
  · rw [if_neg hx, if_neg hx]
    by_cases hy : parent dir h (x + unitVec j) = x
    · have hne := sub_parent_ne h1 hgrowth hy
      rw [if_pos hy, if_pos hy]
      field_simp
      ring
    · rw [if_neg hy, if_neg hy]; ring

/-- The same for the neighbour `y = x - e_j`. -/
theorem corrCond_mul_bwd (hdir : ValidDirs dir) (h1 : ∀ x, 1 ≤ |h x|)
    (hgrowth : ∀ x, mu * |h x| ≤ |h (parent dir h x)|) (x : Pt 3) (j : Fin 3) :
    corrCond dir h (x - unitVec j) j * (h (x - unitVec j) - h x) = (h (x - unitVec j) - h x) +
      (if parent dir h x = x - unitVec j then corrJ dir h x else 0) -
      (if parent dir h (x - unitVec j) = x then corrJ dir h (x - unitVec j) else 0) := by
  unfold corrCond
  rw [sub_add_cancel]
  by_cases hy : parent dir h (x - unitVec j) = x
  · have hx : ¬ parent dir h x = x - unitVec j := fun hx =>
      parent_parent_ne dir hdir h h1 hgrowth _ (by rw [hy]; exact hx)
    have hne := sub_parent_ne h1 hgrowth hy
    rw [if_pos hy, if_pos hy, if_neg hx]
    field_simp
    ring
  · rw [if_neg hy, if_neg hy]
    by_cases hx : parent dir h x = x - unitVec j
    · have hne := sub_parent_ne h1 hgrowth hx
      rw [if_pos hx, if_pos hx]
      field_simp
      ring
    · rw [if_neg hx, if_neg hx]; ring

end CorrectionAux

/-- `h` is `a`-harmonic for the conductances `a = corrCond dir h`. -/
theorem corrCond_harmonic (dir : Fin 6 → Pt 3) (hdir : ValidDirs dir) (h : Pt 3 → ℝ)
    (h1 : ∀ x, 1 ≤ |h x|) (hgrowth : ∀ x, mu * |h x| ≤ |h (parent dir h x)|) :
    CHarmonic (corrCond dir h) h := by
  intro x
  have e1 : ∑ j : Fin 3, ((h (x + unitVec j) - h x) + (h (x - unitVec j) - h x)) =
      6 * discreteLaplacian h x := by
    unfold discreteLaplacian; push_cast; ring
  -- exactly one neighbour of `x` is its parent
  have e2 : ∑ j : Fin 3, ((if parent dir h x = x + unitVec j then corrJ dir h x else 0) +
      (if parent dir h x = x - unitVec j then corrJ dir h x else 0)) = corrJ dir h x := by
    rw [← sum_dir hdir x (fun y => if parent dir h x = y then corrJ dir h x else 0)]
    obtain ⟨i₀, hi₀⟩ : ∃ i₀, parent dir h x = x + dir i₀ := ⟨_, rfl⟩
    simp only [hi₀, add_right_inj, hdir.1.eq_iff]
    simp
  -- the sum over the children of `x`
  have e3 : ∑ j : Fin 3,
      ((if parent dir h (x + unitVec j) = x then corrJ dir h (x + unitVec j) else 0) +
        (if parent dir h (x - unitVec j) = x then corrJ dir h (x - unitVec j) else 0)) =
      ∑ i : Fin 6, if parent dir h (x + dir i) = x then corrJ dir h (x + dir i) else 0 :=
    (sum_dir hdir x (fun y => if parent dir h y = x then corrJ dir h y else 0)).symm
  have hrec := corrJ_eq dir hdir h h1 hgrowth x
  unfold condLap
  simp only [corrCond_mul_fwd hdir h1 hgrowth, corrCond_mul_bwd hdir h1 hgrowth]
  calc _ = ∑ j : Fin 3, ((h (x + unitVec j) - h x) + (h (x - unitVec j) - h x)) +
        ∑ j : Fin 3, ((if parent dir h x = x + unitVec j then corrJ dir h x else 0) +
          (if parent dir h x = x - unitVec j then corrJ dir h x else 0)) -
        ∑ j : Fin 3,
          ((if parent dir h (x + unitVec j) = x then corrJ dir h (x + unitVec j) else 0) +
            (if parent dir h (x - unitVec j) = x then corrJ dir h (x - unitVec j) else 0)) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun j _ => by ring)
    _ = 0 := by rw [e1, e2, e3]; linear_combination hrec

namespace CorrectionAux

variable {dir : Fin 6 → Pt 3} {h : Pt 3 → ℝ}

/-! ### Translations and measurability -/

theorem parent_shift_eq (dir : Fin 6 → Pt 3) (h : Pt 3 → ℝ) (z x y : Pt 3) :
    parent dir (shiftF z h) x = y ↔ parent dir h (x + z) = y + z := by
  rw [← add_left_inj z, Homogenization.CorrectionLemma.parent_shift]

theorem corrJFuel_shift (dir : Fin 6 → Pt 3) (h : Pt 3 → ℝ) (z : Pt 3) (k : ℕ) (x : Pt 3) :
    corrJFuel dir (shiftF z h) k x = corrJFuel dir h k (x + z) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [corrJFuel]
    congr 1
    · simp only [discreteLaplacian, shiftF, add_right_comm _ (unitVec _) z, sub_add_eq_add_sub]
    · refine Finset.sum_congr rfl fun i _ => if_congr ?_ ?_ rfl
      · rw [parent_shift_eq, add_right_comm x (dir i) z]
      · rw [ih, add_right_comm x (dir i) z]

theorem corrJ_shift (dir : Fin 6 → Pt 3) (h : Pt 3 → ℝ) (z x : Pt 3) :
    corrJ dir (shiftF z h) x = corrJ dir h (x + z) :=
  corrJFuel_shift dir h z _ x

theorem measurable_corrJFuel (dir : Fin 6 → Pt 3) (k : ℕ) (x : Pt 3) :
    Measurable fun h : Pt 3 → ℝ => corrJFuel dir h k x := by
  induction k generalizing x with
  | zero => exact measurable_const
  | succ k ih =>
    simp only [corrJFuel]
    refine Measurable.add ?_ (Finset.measurable_sum _ fun i _ => ?_)
    · exact (Homogenization.CorrectionLemma.measurable_g6 x).neg
    · exact Measurable.ite
        (Homogenization.CorrectionLemma.measurable_parent dir _ (measurableSet_singleton x))
        (ih _) measurable_const

theorem measurable_corrJ (dir : Fin 6 → Pt 3) (x : Pt 3) :
    Measurable fun h : Pt 3 → ℝ => corrJ dir h x := by
  have h2 : Measurable fun p : (Pt 3 → ℝ) × ℕ => corrJFuel dir p.1 p.2 x :=
    measurable_from_prod_countable_left fun k => measurable_corrJFuel dir k x
  have h3 : Measurable fun h : Pt 3 → ℝ => ⌊Real.logb mu |h x|⌋₊ + 1 := by
    have : Measurable fun h : Pt 3 → ℝ => Real.logb mu |h x| := by
      unfold Real.logb; fun_prop
    exact (Nat.measurable_floor.comp this).add_const 1
  exact h2.comp (measurable_id.prodMk h3)

end CorrectionAux

/-- Translating `h` translates the conductances. -/
theorem corrCond_shift (dir : Fin 6 → Pt 3) (h : Pt 3 → ℝ) (z : Pt 3) :
    corrCond dir (shiftF z h) = shiftC z (corrCond dir h) := by
  funext x j
  change corrCond dir (shiftF z h) x j = corrCond dir h (x + z) j
  have e1 : parent dir (shiftF z h) x = x + unitVec j ↔
      parent dir h (x + z) = x + z + unitVec j := by
    rw [parent_shift_eq, add_right_comm x (unitVec j) z]
  have e2 : parent dir (shiftF z h) (x + unitVec j) = x ↔
      parent dir h (x + z + unitVec j) = x + z := by
    rw [parent_shift_eq, add_right_comm x (unitVec j) z]
  unfold corrCond
  refine if_congr e1 ?_ (if_congr e2 ?_ rfl)
  · rw [corrJ_shift]; simp only [shiftF, add_right_comm x (unitVec j) z]
  · rw [corrJ_shift]; simp only [shiftF, add_right_comm x (unitVec j) z]

/-- The conductances are a measurable function of `h`. -/
theorem corrCond_measurable (dir : Fin 6 → Pt 3) :
    Measurable fun h : Pt 3 → ℝ => corrCond dir h := by
  refine measurable_pi_lambda _ fun x => measurable_pi_lambda _ fun j => ?_
  have hP : ∀ y z : Pt 3, MeasurableSet {h : Pt 3 → ℝ | parent dir h y = z} := fun y z =>
    Homogenization.CorrectionLemma.measurable_parent dir y (measurableSet_singleton z)
  unfold corrCond
  refine Measurable.ite (hP _ _) ?_ (Measurable.ite (hP _ _) ?_ measurable_const)
  · exact measurable_const.add ((measurable_corrJ dir x).div (by fun_prop))
  · exact measurable_const.add ((measurable_corrJ dir (x + unitVec j)).div (by fun_prop))

set_option linter.unusedVariables false in
/-- **Lemma 5.3**. Let `0 < ε < 1/9`, and let `h : ℤ³ → ℝ` satisfy
`|h| ≥ 1` and (5.1): `|h(p(x))| ≥ (3 + 2√2)|h(x)|` and `6|Δh(x)| ≤ ε|h(p(x))|` for every `x`, where
`p(x)` is a neighbour of `x` at which `|h|` is largest, ties broken by a fixed order `dir` of the six
directions. Then `h` is `a`-harmonic for conductances `a` with `|a - 1| ≤ 9ε`. These are given by an
explicit (measurable) formula in `h`, and replacing `h` by `h(· + z)` replaces `a(x, y)` by
`a(x + z, y + z)`. -/
theorem lemma_5_6 {ε : ℝ} (hε : 0 < ε) (hε9 : ε < 1 / 9) (dir : Fin 6 → Pt 3)
    (hdir : ValidDirs dir) :
    ∃ Φ : (Pt 3 → ℝ) → (Pt 3 → Fin 3 → ℝ), Measurable Φ ∧
      ∀ h : Pt 3 → ℝ, (∀ x, 1 ≤ |h x|) →
        (∀ x, mu * |h x| ≤ |h (parent dir h x)| ∧
          6 * |discreteLaplacian h x| ≤ ε * |h (parent dir h x)|) →
        (∀ x j, |Φ h x j - 1| ≤ 9 * ε) ∧ CHarmonic (Φ h) h ∧
          ∀ z : Pt 3, Φ (shiftF z h) = shiftC z (Φ h) := by
  refine ⟨corrCond dir, corrCond_measurable dir, fun h h1 h54 => ⟨?_, ?_, ?_⟩⟩
  · exact corrCond_bound hε dir hdir h h1 h54
  · exact corrCond_harmonic dir hdir h h1 fun x => (h54 x).1
  · exact corrCond_shift dir h

end StationaryHarmonic.Lattice
