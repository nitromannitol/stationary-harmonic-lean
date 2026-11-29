import Mathlib

/-!
# The Remez inequality

The numbers in this file (Section 4, Step 3) are those of the text this proof was first written from, not of the paper.

The discrete Remez inequality of Buhovsky–Logunov–Malinnikova–Sodin (*A discrete harmonic function
bounded on a large portion of `ℤ²` is constant*, Duke Math. J. 171 (2022), Corollary 2.2, p. 1354),
cited in Section 4, Step 3, together with the Remez inequality in the simplified form
of their Lemma 2.1 (p. 1354), from which they deduce it.

* `remez` (BLMS, Lemma 2.1): if `p` is a real polynomial of degree at most `k`, `I` a closed
  interval and `E ⊆ I` measurable with `|E| > 0`, then `max_I |p| ≤ (4|I|/|E|)^k sup_E |p|`. The
  sharp form (Remez 1936) is `max_I |p| ≤ T_k((2|I| - |E|)/|E|) sup_E |p|` with the Chebyshev
  polynomial `T_k`, and `T_k(y) ≤ (2y)^k` for `y ≥ 1`. The proof below compares with `T_k` by
  Lagrange interpolation; it does not use the measurability of `E`.
* `remez_discrete` (BLMS, Corollary 2.2): if `|p| ≤ M` at `k + ℓ` integer points of `I`, `ℓ ≥ 1`,
  then `max_I |p| ≤ (4|I|/ℓ)^k M`. Proof (BLMS): between consecutive points where `p'` has no root,
  `|p| ≤ M`; `p'` has at most `k - 1` roots, so `{|p| ≤ M} ∩ I` has length at least `ℓ`.

## Proof of Lemma 2.1

Write `c_i = cos (iπ/k)`, `0 ≤ i ≤ k`, for the extremal points of `T_k` on `[-1, 1]`
(`Polynomial.Chebyshev.node`): `c_0 > c_1 > ⋯ > c_k`, `T_k(c_i) = (-1)^i`, and
`(-1)^i ∏_{j ≠ i} (c_i - c_j) > 0`. We prove the sharp bound at an endpoint by Lagrange
interpolation at points of `{|p| ≤ M}` that are spread at least as much as the `c_i`.

1. (`chebyshev_T_le`) For `y ≥ 1`, `T_k(y) ≤ (2y)^k`. By induction, `0 ≤ T_n(y) ≤ T_{n+1}(y)`, so
   `T_{n+2}(y) = 2y T_{n+1}(y) - T_n(y) ≤ 2y T_{n+1}(y)`.
2. (`lagrange_bound`) Let `β > 0`, `y ≥ 1`, and `τ_0, …, τ_k` with `|p(τ_i)| ≤ M`,
   `|x₀ - τ_j| ≤ β (y - c_j)` and `β |c_i - c_j| ≤ |τ_i - τ_j|`. Then `|p(x₀)| ≤ T_k(y) M`.
   The `τ_i` are distinct, and Lagrange interpolation gives
   `p(x₀) = ∑_i p(τ_i) ∏_{j ≠ i} (x₀ - τ_j)/(τ_i - τ_j)`, so
   `|p(x₀)| ≤ M ∑_i ∏_{j ≠ i} (y - c_j)/|c_i - c_j|`. By the sign of `∏_{j ≠ i} (c_i - c_j)`, the
   last sum is `∑_i T_k(c_i) ∏_{j ≠ i} (y - c_j)/(c_i - c_j)`, which is `T_k(y)` by Lagrange
   interpolation of `T_k` at the `c_i`.
3. (`exists_level`) Let `K` be closed and `g(t) = |K ∩ [a, t]|`. Then `g` is nondecreasing and
   `1`-Lipschitz, and for `0 ≤ w < g(b)` some `t ∈ K ∩ [a, b]` has `g(t) = w`: take
   `t = sup {s ∈ [a, b] : g(s) ≤ w}`; then `g(t) = w` by the intermediate value theorem on
   `[t, b]`, and `t ∈ K`, since otherwise `g` would be constant on a right neighbourhood of `t`.
4. (`remez_endpoint`) Let `K = {|p| ≤ M}` and `0 < μ ≤ |K ∩ [x₀ - L, x₀]|`. Then
   `|p(x₀)| ≤ (4L/μ)^k M`. Indeed `μ ≤ L`; let `ν = 2Lμ/(2L + μ) < μ` and
   `w_i = (ν/2)(1 + c_i) ∈ [0, ν]`. Step 3 gives `τ_i ∈ K ∩ [x₀ - L, x₀]` with `g(τ_i) = w_i`, where
   `g(t) = |K ∩ [x₀ - L, t]|`. Since `g(t) ≤ t - (x₀ - L)`,
   `x₀ - τ_i ≤ L - w_i = (ν/2)(2L/μ - c_i)`, and since `g` is `1`-Lipschitz,
   `|τ_i - τ_j| ≥ |w_i - w_j| = (ν/2)|c_i - c_j|`. Steps 2 and 1 with `β = ν/2` and `y = 2L/μ`
   give `|p(x₀)| ≤ T_k(2L/μ) M ≤ (4L/μ)^k M`.
5. (`remez`) Let `x ∈ [a, b]`, `μ = |E|`, `μ₁ = |E ∩ [a, x]|`, `μ₂ = |E ∩ [x, b]|`, so
   `μ ≤ μ₁ + μ₂`. Then either `μ₁ > 0` and `μ (x - a) ≤ μ₁ (b - a)`, or `μ₂ > 0` and
   `μ (b - x) ≤ μ₂ (b - a)`. In the first case Step 4 with `x₀ = x`, `L = x - a` gives
   `|p(x)| ≤ (4(x - a)/μ₁)^k M ≤ (4(b - a)/μ)^k M`; in the second, Step 4 for `p(-t)` at `-x`
   (reflection preserves Lebesgue measure) does the same.

## Proof of Corollary 2.2

6. (`abs_le_of_no_crit`) If `s < t`, `|p(s)|, |p(t)| ≤ M` and `p'` has no root in `(s, t)`, then
   `|p| ≤ M` on `[s, t]`: otherwise `p` or `-p` has an interior maximum on `[s, t]`, where `p' = 0`.
7. (`card_le_measure`) Let `K = {|p| ≤ M}` and `R` the finite set of real roots of `p'`. For a
   finite set `T` of integers `t ≥ a` with `|p(t)| ≤ M`, every `t ∈ T` satisfies
   `#{s ∈ T : s ≤ t} ≤ |K ∩ [a, t]| + #{r ∈ R : r < t} + 1`. Induction on `T`, adding a new
   maximum `m` after `s = max T`: if `R` meets `(s, m)`, the root count grows by one; otherwise
   `[s, m] ⊆ K` by Step 6, and `|K ∩ [a, m]| ≥ |K ∩ [a, s]| + (m - s) ≥ |K ∩ [a, s]| + 1`.
8. (`remez_discrete`) If `k = 0`, `p` is constant. If `k ≥ 1`, `#R ≤ deg p' ≤ k - 1`, so Step 7
   at `max T` gives `|K ∩ [a, b]| ≥ (k + ℓ) - (k - 1) - 1 = ℓ`, and Lemma 2.1 with
   `E = K ∩ [a, b]` gives `max_I |p| ≤ (4|I|/ℓ)^k M`.
-/

noncomputable section

open MeasureTheory Polynomial Polynomial.Chebyshev

namespace StationaryHarmonic.LSA

/-- Step 1: for `y ≥ 1`, `0 ≤ T_n(y) ≤ T_{n+1}(y)`. -/
private lemma chebyshev_T_mono {y : ℝ} (hy : 1 ≤ y) (n : ℕ) :
    0 ≤ (T ℝ n).eval y ∧ (T ℝ n).eval y ≤ (T ℝ (n + 1 : ℕ)).eval y := by
  induction n with
  | zero => simp [T_zero, T_one]; linarith
  | succ n ih =>
    obtain ⟨h0, h1⟩ := ih
    refine ⟨h0.trans h1, ?_⟩
    have h2 : (T ℝ ((n + 1 + 1 : ℕ) : ℤ)) = 2 * X * T ℝ ((n + 1 : ℕ) : ℤ) - T ℝ (n : ℤ) := by
      rw [show ((n + 1 + 1 : ℕ) : ℤ) = (n : ℤ) + 2 by push_cast; ring,
        show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by push_cast; ring]
      exact T_add_two ℝ (n : ℤ)
    rw [h2]
    simp only [eval_sub, eval_mul, eval_ofNat, eval_X]
    nlinarith

/-- Step 1: for `y ≥ 1`, `T_n(y) ≤ (2y)^n`. -/
private lemma chebyshev_T_le {y : ℝ} (hy : 1 ≤ y) (n : ℕ) : (T ℝ n).eval y ≤ (2 * y) ^ n := by
  have step : ∀ n : ℕ, (T ℝ (n + 1 : ℕ)).eval y ≤ 2 * y * (T ℝ n).eval y := by
    intro n
    rcases n with _ | n
    · simp [T_zero, T_one]; linarith
    · have h2 : (T ℝ ((n + 1 + 1 : ℕ) : ℤ)) = 2 * X * T ℝ ((n + 1 : ℕ) : ℤ) - T ℝ (n : ℤ) := by
        rw [show ((n + 1 + 1 : ℕ) : ℤ) = (n : ℤ) + 2 by push_cast; ring,
          show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by push_cast; ring]
        exact T_add_two ℝ (n : ℤ)
      rw [h2]
      simp only [eval_sub, eval_mul, eval_ofNat, eval_X]
      linarith [(chebyshev_T_mono hy n).1]
  induction n with
  | zero => simp [T_zero]
  | succ n ih =>
    calc (T ℝ (n + 1 : ℕ)).eval y ≤ 2 * y * (T ℝ n).eval y := step n
      _ ≤ 2 * y * (2 * y) ^ n := by gcongr
      _ = (2 * y) ^ (n + 1) := by ring


open Finset in
/-- Lagrange interpolation at the points `v i`, `i ≤ k`, evaluated at `z`. -/
private lemma eval_eq_sum_lagrange {k : ℕ} (v : ℕ → ℝ) (hv : Set.InjOn v (range (k + 1))) (f : ℝ[X])
    (hf : f.natDegree ≤ k) (z : ℝ) :
    f.eval z = ∑ i ∈ range (k + 1),
      f.eval (v i) * ∏ j ∈ (range (k + 1)).erase i, ((z - v j) / (v i - v j)) := by
  have hdeg : f.degree < (range (k + 1)).card := by
    rw [card_range]
    exact (degree_le_natDegree).trans_lt (by exact_mod_cast Nat.lt_succ_of_le hf)
  conv_lhs => rw [Lagrange.eq_interpolate hv hdeg]
  simp [Lagrange.interpolate_apply, eval_finsetSum, Lagrange.basis, eval_prod,
    Lagrange.basisDivisor, div_eq_inv_mul]

open Finset in
/-- Step 2: Lagrange interpolation at points spread at least as much as the Chebyshev nodes. -/
private lemma lagrange_bound (p : ℝ[X]) {k : ℕ} (hp : p.natDegree ≤ k) (τ : ℕ → ℝ) {x₀ β y M : ℝ}
    (hβ : 0 < β) (hy : 1 ≤ y)
    (hM : ∀ i ≤ k, |p.eval (τ i)| ≤ M)
    (hx : ∀ j ≤ k, |x₀ - τ j| ≤ β * (y - node k j))
    (hsep : ∀ i ≤ k, ∀ j ≤ k, β * |node k i - node k j| ≤ |τ i - τ j|) :
    |p.eval x₀| ≤ (T ℝ k).eval y * M := by
  have mem : ∀ {i}, i ∈ range (k + 1) → i ≤ k := fun hi => Nat.lt_succ_iff.mp (mem_range.mp hi)
  have hc : Set.InjOn (node k ·) (range (k + 1)) := (strictAntiOn_node k).injOn
  have hcpos : ∀ i ∈ range (k + 1), ∀ j ∈ (range (k + 1)).erase i,
      0 < |node k i - node k j| := by
    intro i hi j hj
    refine abs_pos.mpr (sub_ne_zero.mpr fun h => (ne_of_mem_erase hj) ?_)
    exact (hc (mem_of_mem_erase hj) hi h.symm)
  have hτ : Set.InjOn τ (range (k + 1)) := by
    intro i hi j hj hij
    by_contra hne
    have h1 := hsep i (mem hi) j (mem hj)
    rw [hij, sub_self, abs_zero] at h1
    have h2 := hcpos i hi j (mem_erase.mpr ⟨fun h => hne h.symm, hj⟩)
    nlinarith
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 (Nat.zero_le k))
  -- the signs of the Lagrange coefficients at the Chebyshev nodes
  have hsign : ∀ i ∈ range (k + 1), (T ℝ k).eval (node k i) *
      ∏ j ∈ (range (k + 1)).erase i, ((y - node k j) / (node k i - node k j)) =
      ∏ j ∈ (range (k + 1)).erase i, ((y - node k j) / |node k i - node k j|) := by
    intro i hi
    rw [eval_T_real_node (mem_Iic.mpr (mem hi)), prod_div_distrib, prod_div_distrib,
      ← abs_prod]
    set D := ∏ j ∈ (range (k + 1)).erase i, (node k i - node k j)
    have hD : 0 < (-1) ^ i * D := zero_lt_prod_node_sub_node (mem hi)
    have habs : |D| = (-1) ^ i * D := by
      rw [← abs_of_pos hD, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have hsq : ((-1 : ℝ) ^ i) * (-1) ^ i = 1 := by rw [← mul_pow]; simp
    have hD0 : D ≠ 0 := by rintro h; rw [h, mul_zero] at hD; exact lt_irrefl _ hD
    rw [habs]
    field_simp
    rw [sq, hsq, one_mul]
  have hTy : (T ℝ k).eval y = ∑ i ∈ range (k + 1),
      ∏ j ∈ (range (k + 1)).erase i, ((y - node k j) / |node k i - node k j|) := by
    rw [eval_eq_sum_lagrange (node k ·) hc (T ℝ k) (by simp) y]
    exact sum_congr rfl hsign
  rw [eval_eq_sum_lagrange τ hτ p hp x₀, hTy, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  rw [abs_mul, abs_prod, mul_comm _ M]
  refine mul_le_mul (hM i (mem hi)) (prod_le_prod (fun j _ => abs_nonneg _) fun j hj => ?_)
    (prod_nonneg fun j _ => abs_nonneg _) hM0
  have hjk := mem (mem_of_mem_erase hj)
  have hcj := hcpos i hi j hj
  rw [abs_div, ← mul_div_mul_left (y - node k j) _ hβ.ne']
  exact div_le_div₀ (mul_nonneg hβ.le (sub_nonneg.mpr ((Real.cos_le_one _).trans hy)))
    (hx j hjk) (mul_pos hβ hcj) (hsep i (mem hi) j hjk)


/-- Step 3: `g(t) = |K ∩ [a, t]|` is nondecreasing and grows at most like `t`. -/
private lemma measureReal_inter_Icc_le (K : Set ℝ) (a : ℝ) {s t : ℝ} (hst : s ≤ t) :
    volume.real (K ∩ Set.Icc a s) ≤ volume.real (K ∩ Set.Icc a t) ∧
    volume.real (K ∩ Set.Icc a t) ≤ volume.real (K ∩ Set.Icc a s) + (t - s) := by
  have hfin : ∀ u, volume (K ∩ Set.Icc a u) ≠ ⊤ := fun u =>
    ((measure_mono Set.inter_subset_right).trans_lt measure_Icc_lt_top).ne
  constructor
  · exact measureReal_mono (Set.inter_subset_inter_right _ (Set.Icc_subset_Icc_right hst)) (hfin t)
  · calc volume.real (K ∩ Set.Icc a t) ≤ volume.real ((K ∩ Set.Icc a s) ∪ Set.Ioc s t) := by
          refine measureReal_mono ?_ ?_
          · rintro x ⟨hxK, hxa, hxt⟩
            by_cases hxs : x ≤ s
            · exact Or.inl ⟨hxK, hxa, hxs⟩
            · exact Or.inr ⟨lt_of_not_ge hxs, hxt⟩
          · exact (measure_union_lt_top (lt_top_iff_ne_top.mpr (hfin s)) measure_Ioc_lt_top).ne
      _ ≤ _ := measureReal_union_le _ _
      _ = _ := by rw [Real.volume_real_Ioc_of_le hst]

/-- Step 3: `g(t) = |K ∩ [a, t]|` is `1`-Lipschitz. -/
private lemma lipschitz_measureReal_inter_Icc (K : Set ℝ) (a : ℝ) :
    LipschitzWith 1 (fun t => volume.real (K ∩ Set.Icc a t)) := by
  refine LipschitzWith.of_le_add fun x y => ?_
  rcases le_total x y with hxy | hxy
  · exact (measureReal_inter_Icc_le K a hxy).1.trans (le_add_of_nonneg_right dist_nonneg)
  · have := (measureReal_inter_Icc_le K a hxy).2
    rwa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hxy)]

/-- Step 3: for closed `K` and `0 ≤ w < |K ∩ [a, b]|`, some `t ∈ K ∩ [a, b]` has
`|K ∩ [a, t]| = w`. -/
private lemma exists_level {K : Set ℝ} (hK : IsClosed K) {a b w : ℝ} (hab : a ≤ b) (hw0 : 0 ≤ w)
    (hw : w < volume.real (K ∩ Set.Icc a b)) :
    ∃ t ∈ K, t ∈ Set.Icc a b ∧ volume.real (K ∩ Set.Icc a t) = w := by
  set g := fun t => volume.real (K ∩ Set.Icc a t) with hg
  have hgc : Continuous g := (lipschitz_measureReal_inter_Icc K a).continuous
  have hfin : ∀ u, volume (K ∩ Set.Icc a u) ≠ ⊤ := fun u =>
    ((measure_mono Set.inter_subset_right).trans_lt measure_Icc_lt_top).ne
  set S := {t | t ∈ Set.Icc a b ∧ g t ≤ w} with hS
  have hSc : IsClosed S := isClosed_Icc.inter (isClosed_le hgc continuous_const)
  have haS : a ∈ S := by
    refine ⟨⟨le_rfl, hab⟩, ?_⟩
    have : g a ≤ volume.real (Set.Icc a a) :=
      measureReal_mono Set.inter_subset_right measure_Icc_lt_top.ne
    rw [Real.volume_real_Icc, sub_self, max_self] at this
    linarith
  have hSb : BddAbove S := ⟨b, fun t ht => ht.1.2⟩
  set t := sSup S
  have htS : t ∈ S := hSc.csSup_mem ⟨a, haS⟩ hSb
  have hgt : g t = w := by
    obtain ⟨t', ht', hgt'⟩ := intermediate_value_Icc htS.1.2 hgc.continuousOn ⟨htS.2, hw.le⟩
    have : t' ≤ t := le_csSup hSb ⟨⟨htS.1.1.trans ht'.1, ht'.2⟩, hgt'.le⟩
    rw [← le_antisymm this ht'.1, hgt']
  refine ⟨t, ?_, htS.1, hgt⟩
  by_contra htK
  have htb : t < b := by
    refine lt_of_le_of_ne htS.1.2 fun h => ?_
    have : g b = w := h ▸ hgt
    exact hw.ne' this
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hK.isOpen_compl t htK
  set t' := min (t + ε / 2) b
  have htt' : t < t' := lt_min (by linarith) htb
  have hgt' : g t' ≤ g t := by
    refine measureReal_mono ?_ (hfin t)
    rintro x ⟨hxK, hxa, hxt'⟩
    refine ⟨hxK, hxa, ?_⟩
    by_contra! hxt
    have hx1 : x ≤ t + ε / 2 := hxt'.trans (min_le_left _ _)
    refine hball ?_ hxK
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith
  have : t' ≤ t := le_csSup hSb ⟨⟨htS.1.1.trans htt'.le, min_le_right _ _⟩, hgt'.trans hgt.le⟩
  linarith


/-- Step 4: the Remez inequality at the right endpoint `x₀` of `[x₀ - L, x₀]`. -/
private lemma remez_endpoint (p : ℝ[X]) {k : ℕ} (hp : p.natDegree ≤ k) {x₀ L μ M : ℝ}
    (hμ : 0 < μ) (hK : μ ≤ volume.real ({t | |p.eval t| ≤ M} ∩ Set.Icc (x₀ - L) x₀)) :
    |p.eval x₀| ≤ (4 * L / μ) ^ k * M := by
  set K := {t | |p.eval t| ≤ M} with hKdef
  have hKc : IsClosed K := isClosed_le (continuous_abs.comp p.continuous) continuous_const
  have hμL : μ ≤ L := by
    have h1 : volume.real (K ∩ Set.Icc (x₀ - L) x₀) ≤ volume.real (Set.Icc (x₀ - L) x₀) :=
      measureReal_mono Set.inter_subset_right measure_Icc_lt_top.ne
    rw [Real.volume_real_Icc, sub_sub_cancel] at h1
    rcases le_total L 0 with h | h
    · rw [max_eq_right h] at h1; linarith
    · rw [max_eq_left h] at h1; linarith
  have hL : 0 < L := hμ.trans_le hμL
  set ν := 2 * L * μ / (2 * L + μ) with hν
  have hν0 : 0 < ν := by positivity
  have hνμ : ν < μ := by rw [hν, div_lt_iff₀ (by positivity)]; nlinarith
  have hνL : ν / 2 * (2 * L / μ) + ν / 2 = L := by rw [hν]; field_simp
  set w : ℕ → ℝ := fun i => ν / 2 * (1 + node k i) with hw
  have hw0 : ∀ i, 0 ≤ w i := fun i =>
    mul_nonneg (by positivity) (by linarith [(node_mem_Icc (n := k) (i := i)).1])
  have hwν : ∀ i, w i < volume.real (K ∩ Set.Icc (x₀ - L) x₀) := fun i => by
    have : w i ≤ ν := by
      have := (node_mem_Icc (n := k) (i := i)).2
      simp only [hw]; nlinarith
    linarith
  choose τ hτK hτI hτg using
    fun i => exists_level hKc (by linarith : x₀ - L ≤ x₀) (hw0 i) (hwν i)
  have hlip := lipschitz_measureReal_inter_Icc K (x₀ - L)
  have hM : ∀ i ≤ k, |p.eval (τ i)| ≤ M := fun i _ => hτK i
  have hx : ∀ j ≤ k, |x₀ - τ j| ≤ ν / 2 * (2 * L / μ - node k j) := by
    intro j _
    have h1 : volume.real (K ∩ Set.Icc (x₀ - L) (τ j)) ≤ τ j - (x₀ - L) := by
      have := measureReal_mono (μ := volume)
        (Set.inter_subset_right : K ∩ Set.Icc (x₀ - L) (τ j) ⊆ _) measure_Icc_lt_top.ne
      rwa [Real.volume_real_Icc, max_eq_left (sub_nonneg.mpr (hτI j).1)] at this
    rw [hτg j] at h1
    rw [abs_of_nonneg (sub_nonneg.mpr (hτI j).2)]
    have e1 : w j = ν / 2 + ν / 2 * node k j := by simp only [hw]; ring
    have e2 : ν / 2 * (2 * L / μ - node k j) = ν / 2 * (2 * L / μ) - ν / 2 * node k j := by ring
    linarith
  have hsep : ∀ i ≤ k, ∀ j ≤ k, ν / 2 * |node k i - node k j| ≤ |τ i - τ j| := by
    intro i _ j _
    have := hlip.dist_le_mul (τ i) (τ j)
    rw [Real.dist_eq, Real.dist_eq, hτg i, hτg j, NNReal.coe_one, one_mul] at this
    calc ν / 2 * |node k i - node k j| = |w i - w j| := by
          rw [show w i - w j = ν / 2 * (node k i - node k j) by simp only [hw]; ring, abs_mul,
            abs_of_pos (by positivity : 0 < ν / 2)]
      _ ≤ _ := this
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hτK 0)
  have hy : 1 ≤ 2 * L / μ := by rw [le_div_iff₀ hμ]; linarith
  calc |p.eval x₀| ≤ (T ℝ k).eval (2 * L / μ) * M :=
        lagrange_bound p hp τ (by positivity) hy hM hx hsep
    _ ≤ (2 * (2 * L / μ)) ^ k * M := by gcongr; exact chebyshev_T_le hy k
    _ = (4 * L / μ) ^ k * M := by ring_nf


/-- The Remez inequality (BLMS, Lemma 2.1). -/
theorem remez (p : Polynomial ℝ) {k : ℕ} (hp : p.natDegree ≤ k) {a b : ℝ} (E : Set ℝ)
    (hE : E ⊆ Set.Icc a b) (hEm : MeasurableSet E) (hpos : 0 < volume E) {M : ℝ}
    (hM : ∀ x ∈ E, |p.eval x| ≤ M) :
    ∀ x ∈ Set.Icc a b, |p.eval x| ≤ (4 * (b - a) / (volume E).toReal) ^ k * M := by
  -- the measurability of `E`, part of BLMS's statement, is not needed: the proof uses outer measure
  have _ := hEm
  intro x hx
  have fin : ∀ {S : Set ℝ} {u v : ℝ}, S ⊆ Set.Icc u v → volume S ≠ ⊤ := fun h =>
    ((measure_mono h).trans_lt measure_Icc_lt_top).ne
  set μ := (volume E).toReal with hμdef
  have hμ : 0 < μ := ENNReal.toReal_pos hpos.ne' (fin hE)
  obtain ⟨e, he⟩ := nonempty_of_measure_ne_zero hpos.ne'
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM e he)
  have hEK : E ⊆ {t | |p.eval t| ≤ M} := fun t ht => hM t ht
  set μ₁ := volume.real (E ∩ Set.Icc a x)
  set μ₂ := volume.real (E ∩ Set.Icc x b)
  have hsplit : μ ≤ μ₁ + μ₂ := by
    have hsub : E ⊆ (E ∩ Set.Icc a x) ∪ (E ∩ Set.Icc x b) := by
      intro t ht
      rcases le_total t x with h | h
      · exact Or.inl ⟨ht, (hE ht).1, h⟩
      · exact Or.inr ⟨ht, h, (hE ht).2⟩
    calc μ = volume.real E := rfl
      _ ≤ volume.real ((E ∩ Set.Icc a x) ∪ (E ∩ Set.Icc x b)) :=
        measureReal_mono hsub (fin (Set.union_subset (Set.inter_subset_left.trans hE)
          (Set.inter_subset_left.trans hE)))
      _ ≤ μ₁ + μ₂ := measureReal_union_le _ _
  have hμ₁0 : 0 ≤ μ₁ := measureReal_nonneg
  have hμ₂0 : 0 ≤ μ₂ := measureReal_nonneg
  have hab : 0 ≤ b - a := by linarith [hx.1, hx.2]
  have key : ∀ {L ν : ℝ}, 0 < ν → 0 ≤ L → μ * L ≤ ν * (b - a) →
      |p.eval x| ≤ (4 * L / ν) ^ k * M → |p.eval x| ≤ (4 * (b - a) / μ) ^ k * M := by
    intro L ν hν hL hLν h
    refine h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ k) hM0)
    rw [div_le_div_iff₀ hν hμ]
    nlinarith
  by_cases h1 : 0 < μ₁ ∧ μ * (x - a) ≤ μ₁ * (b - a)
  · refine key h1.1 (sub_nonneg.mpr hx.1) h1.2 (remez_endpoint p hp h1.1 ?_)
    rw [sub_sub_cancel]
    exact measureReal_mono (Set.inter_subset_inter_left _ hEK) (fin Set.inter_subset_right)
  · have h2 : 0 < μ₂ ∧ μ * (b - x) ≤ μ₂ * (b - a) := by
      rw [not_and_or, not_lt, not_le] at h1
      have hs := mul_le_mul_of_nonneg_right hsplit hab
      rcases h1 with h1 | h1
      · have : μ₁ = 0 := le_antisymm h1 hμ₁0
        constructor
        · linarith
        · nlinarith [hx.1]
      · have h3 : μ * (b - x) < μ₂ * (b - a) := by nlinarith
        refine ⟨lt_of_le_of_ne hμ₂0 fun h => ?_, h3.le⟩
        rw [← h, zero_mul] at h3
        nlinarith [hx.2]
    have hq : (p.comp (-X)).natDegree ≤ k := by
      rw [natDegree_comp, natDegree_neg, natDegree_X, mul_one]; exact hp
    have hqe : ∀ t, (p.comp (-X)).eval t = p.eval (-t) := fun t => by simp
    have h4 := remez_endpoint (p.comp (-X)) hq (x₀ := -x) (L := b - x) (M := M) h2.1 ?_
    · rw [hqe, neg_neg] at h4
      exact key h2.1 (sub_nonneg.mpr hx.2) h2.2 h4
    · have hsub : Neg.neg ⁻¹' (E ∩ Set.Icc x b) ⊆
          {t | |(p.comp (-X)).eval t| ≤ M} ∩ Set.Icc (-x - (b - x)) (-x) := by
        rintro t ⟨htE, htx, htb⟩
        refine ⟨?_, by linarith, by linarith⟩
        simp only [Set.mem_setOf_eq, hqe]
        exact hM _ htE
      calc μ₂ = volume.real (Neg.neg ⁻¹' (E ∩ Set.Icc x b)) := by
            simp only [μ₂, measureReal_def, Measure.measure_preimage_neg]
        _ ≤ _ := measureReal_mono hsub (fin Set.inter_subset_right)

/-- Step 6: if `p'` has no root in `(s, t)`, then `|p| ≤ M` on `[s, t]` as soon as it holds at the
endpoints. -/
private lemma abs_le_of_no_crit (p : ℝ[X]) {s t M : ℝ} (hs : |p.eval s| ≤ M)
    (ht : |p.eval t| ≤ M) (hcrit : ∀ z ∈ Set.Ioo s t, z ∉ p.derivative.roots) :
    ∀ y ∈ Set.Icc s t, |p.eval y| ≤ M := by
  by_cases hp' : p.derivative = 0
  · intro y _
    rw [eq_C_of_derivative_eq_zero hp', eval_C]
    rwa [eq_C_of_derivative_eq_zero hp', eval_C] at hs
  have crit : ∀ q : ℝ[X], q.derivative ≠ 0 → (∀ z ∈ Set.Ioo s t, z ∉ q.derivative.roots) →
      q.eval s ≤ M → q.eval t ≤ M → ∀ y ∈ Set.Icc s t, q.eval y ≤ M := by
    intro q hq' hcr hqs hqt y hy
    by_contra! hy'
    obtain ⟨z, hz, hzmax⟩ :=
      isCompact_Icc.exists_isMaxOn ⟨y, hy⟩ (q.continuous (R := ℝ)).continuousOn
    have hzM : M < q.eval z := hy'.trans_le (hzmax hy)
    have hzs : z ≠ s := by rintro rfl; linarith
    have hzt : z ≠ t := by rintro rfl; linarith
    have hzI : z ∈ Set.Ioo s t := ⟨lt_of_le_of_ne hz.1 hzs.symm, lt_of_le_of_ne hz.2 hzt⟩
    have hloc : IsLocalMax (fun x => q.eval x) z :=
      hzmax.isLocalMax (Icc_mem_nhds hzI.1 hzI.2)
    have h0 := hloc.deriv_eq_zero
    rw [Polynomial.deriv] at h0
    exact hcr z hzI ((mem_roots hq').mpr h0)
  intro y hy
  rw [abs_le]
  constructor
  · have h := crit (-p) (by rwa [derivative_neg, neg_ne_zero])
      (by simpa only [derivative_neg, roots_neg] using hcrit)
      (by rw [eval_neg]; linarith [neg_abs_le (p.eval s)])
      (by rw [eval_neg]; linarith [neg_abs_le (p.eval t)]) y hy
    rw [eval_neg] at h
    linarith
  · exact crit p hp' hcrit (le_of_abs_le hs) (le_of_abs_le ht) y hy

open Finset in
/-- Step 7: counting the points of `T` against the length of `{|p| ≤ M}` and the roots of `p'`. -/
private lemma card_le_measure (p : ℝ[X]) {a M : ℝ} (T : Finset ℤ)
    (hT : ∀ t ∈ T, a ≤ (t : ℝ) ∧ |p.eval (t : ℝ)| ≤ M) :
    ∀ t ∈ T, ((T.filter (· ≤ t)).card : ℝ) ≤
      volume.real ({x | |p.eval x| ≤ M} ∩ Set.Icc a t) +
      ((p.derivative.roots.toFinset.filter (· < (t : ℝ))).card : ℝ) + 1 := by
  set K := {x | |p.eval x| ≤ M} with hK
  set R := p.derivative.roots.toFinset with hR
  induction T using Finset.induction_on_max with
  | empty => simp
  | insert m T hm ih =>
    have hT' : ∀ t ∈ T, a ≤ (t : ℝ) ∧ |p.eval (t : ℝ)| ≤ M := fun t ht =>
      hT t (mem_insert_of_mem ht)
    intro t ht
    rcases mem_insert.mp ht with rfl | ht
    · have hfilt : (insert t T).filter (· ≤ t) = insert t T :=
        filter_true_of_mem fun x hx => by
          rcases mem_insert.mp hx with rfl | hx
          · exact le_rfl
          · exact (hm x hx).le
      rw [hfilt, card_insert_of_notMem fun h => lt_irrefl _ (hm t h)]
      rcases T.eq_empty_or_nonempty with rfl | hne
      · simp only [card_empty, zero_add, Nat.cast_one]
        have : (0 : ℝ) ≤ volume.real (K ∩ Set.Icc a t) := measureReal_nonneg
        linarith [(Nat.cast_nonneg (α := ℝ) (R.filter (· < (t : ℝ))).card)]
      set s := T.max' hne
      have hsT : s ∈ T := max'_mem T hne
      have hs := ih hT' s hsT
      rw [filter_true_of_mem fun x hx => le_max' T x hx] at hs
      have hsm : s < t := hm s hsT
      have hsmR : (s : ℝ) < t := by exact_mod_cast hsm
      have hRsub : R.filter (· < (s : ℝ)) ⊆ R.filter (· < (t : ℝ)) := fun x hx => by
        rw [mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.trans hsmR⟩
      have hvol := (measureReal_inter_Icc_le K a hsmR.le).1
      push_cast
      by_cases hroot : ∃ r ∈ R, (s : ℝ) < r ∧ r < t
      · obtain ⟨r, hr, hsr, hrt⟩ := hroot
        have hrn : r ∉ R.filter (· < (s : ℝ)) := by
          rw [mem_filter, not_and, not_lt]; exact fun _ => hsr.le
        have hcard : (R.filter (· < (s : ℝ))).card + 1 ≤ (R.filter (· < (t : ℝ))).card := by
          rw [← card_insert_of_notMem hrn]
          exact card_le_card (insert_subset (mem_filter.mpr ⟨hr, hrt⟩) hRsub)
        have hcard' : ((R.filter (· < (s : ℝ))).card : ℝ) + 1 ≤
            ((R.filter (· < (t : ℝ))).card : ℝ) := by exact_mod_cast hcard
        linarith
      · push Not at hroot
        have hIcc : Set.Icc (s : ℝ) t ⊆ K :=
          abs_le_of_no_crit p (hT' s hsT).2 (hT t (mem_insert_self _ _)).2 fun z hz hzr =>
            (hroot z (Multiset.mem_toFinset.mpr hzr) hz.1).not_gt hz.2
        have hsub : (K ∩ Set.Icc a s) ∪ Set.Ioc (s : ℝ) t ⊆ K ∩ Set.Icc a t := by
          rintro x (⟨hxK, hxa, hxs⟩ | ⟨hxs, hxt⟩)
          · exact ⟨hxK, hxa, hxs.trans hsmR.le⟩
          · exact ⟨hIcc ⟨hxs.le, hxt⟩, (hT' s hsT).1.trans hxs.le, hxt⟩
        have hfin : volume (K ∩ Set.Icc a t) ≠ ⊤ :=
          ((measure_mono Set.inter_subset_right).trans_lt measure_Icc_lt_top).ne
        have hvol2 : volume.real (K ∩ Set.Icc a s) + (t - s) ≤ volume.real (K ∩ Set.Icc a t) := by
          have h := measureReal_mono hsub hfin
          rwa [measureReal_union (Set.disjoint_left.mpr fun x hx hx' => not_lt.mpr hx.2.2 hx'.1)
            measurableSet_Ioc ((measure_mono Set.inter_subset_right).trans_lt
              measure_Icc_lt_top).ne measure_Ioc_lt_top.ne, Real.volume_real_Ioc_of_le hsmR.le] at h
        have hts : (1 : ℝ) ≤ t - s := by
          have : s + 1 ≤ t := hsm
          exact_mod_cast (by omega : (1 : ℤ) ≤ t - s)
        have hcard' : ((R.filter (· < (s : ℝ))).card : ℝ) ≤
            ((R.filter (· < (t : ℝ))).card : ℝ) := by
          exact_mod_cast card_le_card hRsub
        linarith
    · have hfilt : (insert m T).filter (· ≤ t) = T.filter (· ≤ t) := by
        rw [filter_insert, if_neg (not_le.mpr (hm t ht))]
      rw [hfilt]
      exact ih hT' t ht

/-- The discrete Remez inequality (BLMS, Corollary 2.2). -/
theorem remez_discrete (p : Polynomial ℝ) {k ℓ : ℕ} (hp : p.natDegree ≤ k) (hℓ : 1 ≤ ℓ) {a b M : ℝ}
    (T : Finset ℤ) (hT : T.card = k + ℓ) (hTI : ∀ t ∈ T, (t : ℝ) ∈ Set.Icc a b)
    (hM : ∀ t ∈ T, |p.eval (t : ℝ)| ≤ M) :
    ∀ x ∈ Set.Icc a b, |p.eval x| ≤ (4 * (b - a) / ℓ) ^ k * M := by
  intro x hx
  have hTne : T.Nonempty := by rw [← Finset.card_pos, hT]; omega
  obtain ⟨t₀, ht₀⟩ := hTne
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM t₀ ht₀)
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hc : p = C (p.coeff 0) := eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hp)
    have h := hM t₀ ht₀
    rw [hc, eval_C] at h
    rwa [pow_zero, one_mul, hc, eval_C]
  set K := {y | |p.eval y| ≤ M} with hK
  set R := p.derivative.roots.toFinset with hR
  have hRk : R.card ≤ k - 1 :=
    (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
      ((natDegree_derivative_le p).trans (Nat.sub_le_sub_right hp 1)))
  set m := T.max' ⟨t₀, ht₀⟩
  have hmT : m ∈ T := Finset.max'_mem _ _
  have h7 := card_le_measure p T (fun t ht => ⟨(hTI t ht).1, hM t ht⟩) m hmT
  rw [Finset.filter_true_of_mem fun t ht => Finset.le_max' T t ht, hT] at h7
  have hvol : volume.real (K ∩ Set.Icc a m) ≤ volume.real (K ∩ Set.Icc a b) :=
    measureReal_mono (Set.inter_subset_inter_right _ (Set.Icc_subset_Icc_right (hTI m hmT).2))
      ((measure_mono Set.inter_subset_right).trans_lt measure_Icc_lt_top).ne
  have hRm : (R.filter (· < (m : ℝ))).card ≤ k - 1 := (Finset.card_filter_le _ _).trans hRk
  have hRm' : ((R.filter (· < (m : ℝ))).card : ℝ) + 1 ≤ k := by
    have : (R.filter (· < (m : ℝ))).card + 1 ≤ k := by omega
    exact_mod_cast this
  have hℓvol : (ℓ : ℝ) ≤ volume.real (K ∩ Set.Icc a b) := by
    push_cast at h7
    linarith
  have hℓ0 : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hpos : 0 < volume (K ∩ Set.Icc a b) := by
    refine pos_iff_ne_zero.mpr fun h => ?_
    rw [measureReal_def, h, ENNReal.toReal_zero] at hℓvol
    linarith
  have hKm : MeasurableSet (K ∩ Set.Icc a b) :=
    (isClosed_le (continuous_abs.comp p.continuous) continuous_const).measurableSet.inter
      measurableSet_Icc
  refine (remez p hp (K ∩ Set.Icc a b) Set.inter_subset_right hKm hpos (fun y hy => hy.1) x
    hx).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ?_ ?_ k) hM0)
  · exact div_nonneg (by linarith [hx.1, hx.2]) ENNReal.toReal_nonneg
  · exact div_le_div_of_nonneg_left (by linarith [hx.1, hx.2]) hℓ0 hℓvol

end StationaryHarmonic.LSA
