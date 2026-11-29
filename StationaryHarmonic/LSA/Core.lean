import StationaryHarmonic.LSA.Analyticity
import StationaryHarmonic.LSA.Roots
import StationaryHarmonic.LSA.Mask

/-!
# Steps 2–4 of the proof of the theorems

The numbers in this file (Section 4, Lemma 2.2, Lemma 3.1, (3.1), (4.1)) are those of the text this proof was first written from, not of the paper.

Section 4, Steps 2–4, for one realization. Let `K` and `c = c(G, 1/2)` be the
constants of Lemma 3.1 for `α = 1/2`, fixed before `p` (the hypothesis `hA` is the conclusion (3.1)
of Lemma 3.1 for these constants), and for `N ≥ 1` let `q = ⌊cN⌋`, `n = 2q + 1`, `m = ⌊pq/2⌋`. Let `S f = 0`, and let `E = {x ∈ Q_{3N} : |f(x)| > e^{√N}}` have at most
`ε_N (6N + 1)^d` elements, `ε_N → 0`.

* Step 2: `k = max {1, ⌈|E|^{1/d}⌉}`, so `|E| < (k + 1)^d` and `k ≤ 1 + ε_N^{1/d} (6N + 1)`, whence
  `k/N → 0` (`card_lt_succ_pow`, `k_le`). A polynomial `F` of degree at most `k` in each variable
  vanishes on `E`, with `max_{[-3N, 3N]^d} |F| = 1` (`exists_vanishing_poly`); `v = F² f`
  satisfies `|v| ≤ e^{√N}` on `Q_{3N}`, and `S^r v = 0` with `r = 2dk + 1` by Lemma 2.2
  (`apply_pow_mul_eq_zero`), since `F²` has total degree at most `2dk` (`isPolyDeg_eval`,
  `IsPolyDeg.mul`).
* Step 3: with `Λ = 2 (24N/k)^k`, at most `2dk n^{d-1}` sites of `Q_q` have `|F| ≤ Λ^{-d}`
  (`few_small_sites`, the discrete Remez inequality of BLMS, Corollary 2.2), and they belong to at
  most `4dk n^{d-1}` pairs `{x, x + e_j}` (`card_split_le`).
* Step 4: since `r/N → 0` and `m/N → pc/2`, for `N` large `1 ≤ r ≤ m ≤ q ≤ cN` (`params`), and
  Lemma 3.1 with `α = 1/2` (`hA`) gives a polynomial `P` of total degree `< m` with
  `‖v - P‖_{L^∞(Q_q)} ≤ 2^{-m} (KN/m)^{2(r-1)} e^{√N} < a Λ^{-2d}`, because `KN/m` is bounded and
  `r`, `√N` and `log Λ` are `o(N)` (`Lambda_le_exp`, `error_le`). At a pair satisfying (4.1) with
  `|F| > Λ^{-d}` at both sites, `P` has strict opposite signs (`sign_of_approx`), so
  `ξ ↦ P(x + ξ e_j)` has a root in `(0, 1)`; each of the `n^{d-1}` lines carries at most `m - 1`
  such pairs (`card_sign_changes_le`, `card_good_le`), whence
  `X ≤ ((m - 1) n^{d-1} + 4dk n^{d-1}) / ((n - 1) n^{d-1}) ≤ p/4 + 2dk/q < p/2` for `N` large
  (`count_lt`).
-/

noncomputable section

open Finset

namespace StationaryHarmonic.LSA

namespace CoreAux

variable {d : ℕ}

private lemma mem_cube {n : ℕ} {x : Pt d} : x ∈ cube d n ↔ ∀ i, -(n : ℤ) ≤ x i ∧ x i ≤ n := by
  simp [cube, Fintype.mem_piFinset]

private lemma update_add_one (j : Fin d) (x : Pt d) :
    Function.update x j (x j + 1) = x + unitVec j := by
  ext i
  by_cases hi : i = j
  · subst hi; simp [unitVec]
  · simp [unitVec, hi]

/-! ### Step 2 -/

/-- Step 2: `k = max {1, ⌈|E|^{1/d}⌉}` satisfies `|E| < (k + 1)^d`. -/
private lemma card_lt_succ_pow (hd : 0 < d) (e : ℕ) :
    e < (max 1 ⌈(e : ℝ) ^ (1 / (d : ℝ))⌉₊ + 1) ^ d := by
  set x := (e : ℝ) ^ (1 / (d : ℝ)) with hx
  have hx0 : 0 ≤ x := Real.rpow_nonneg (Nat.cast_nonneg e) _
  have hxe : x ^ d = e := by
    rw [hx, one_div]; exact Real.rpow_inv_natCast_pow (Nat.cast_nonneg e) hd.ne'
  have hxk : x < ((max 1 ⌈x⌉₊ + 1 : ℕ) : ℝ) := by
    have h1 := Nat.le_ceil x
    have h2 : ((⌈x⌉₊ : ℕ) : ℝ) ≤ ((max 1 ⌈x⌉₊ : ℕ) : ℝ) := by exact_mod_cast le_max_right _ _
    push_cast at h2 ⊢
    linarith
  have : (e : ℝ) < ((max 1 ⌈x⌉₊ + 1 : ℕ) : ℝ) ^ d := by
    rw [← hxe]; exact pow_lt_pow_left₀ hxk hx0 hd.ne'
  exact_mod_cast this

/-- Step 2: if `|E| ≤ ε (6N + 1)^d`, then `k = max {1, ⌈|E|^{1/d}⌉} ≤ 1 + ε^{1/d} (6N + 1)`
(here `M = 6N + 1`). -/
private lemma k_le (hd : 0 < d) {e : ℕ} {ε M : ℝ} (hε : 0 ≤ ε) (hM : 0 ≤ M)
    (he : (e : ℝ) ≤ ε * M ^ d) :
    ((max 1 ⌈(e : ℝ) ^ (1 / (d : ℝ))⌉₊ : ℕ) : ℝ) ≤ 1 + ε ^ (1 / (d : ℝ)) * M := by
  set x := (e : ℝ) ^ (1 / (d : ℝ)) with hx
  have hx0 : 0 ≤ x := Real.rpow_nonneg (Nat.cast_nonneg e) _
  have hxle : x ≤ ε ^ (1 / (d : ℝ)) * M := by
    calc x ≤ (ε * M ^ d) ^ (1 / (d : ℝ)) :=
          Real.rpow_le_rpow (Nat.cast_nonneg e) he (by positivity)
      _ = ε ^ (1 / (d : ℝ)) * M := by
        rw [Real.mul_rpow hε (by positivity), one_div, Real.pow_rpow_inv_natCast hM hd.ne']
  have hc := Nat.ceil_lt_add_one (R := ℝ) hx0
  have h1 : 0 ≤ ε ^ (1 / (d : ℝ)) * M := mul_nonneg (Real.rpow_nonneg hε _) hM
  push_cast
  rcases le_total 1 (⌈x⌉₊ : ℝ) with h | h
  · rw [max_eq_right h]; linarith
  · rw [max_eq_left h]; linarith

/-! ### Step 3 -/

/-- Step 3: the pairs `{x, x + e_j} ⊂ Q_q` of `C` with `|g| ≤ τ` at an endpoint number at most twice
the sites of `Q_q` with `|g| ≤ τ`. -/
private lemma card_split_le (j : Fin d) (n : ℕ) (g : Pt d → ℝ) (τ : ℝ) (C : Finset (Pt d))
    (hC : ∀ x ∈ C, x ∈ cube d n ∧ x + unitVec j ∈ cube d n) :
    C.card ≤ (C.filter (fun x => τ < |g x| ∧ τ < |g (x + unitVec j)|)).card +
      2 * ((cube d n).filter (fun x => |g x| ≤ τ)).card := by
  set Bad := (cube d n).filter (fun x => |g x| ≤ τ) with hBad
  rw [← Finset.card_filter_add_card_filter_not
    (fun x => τ < |g x| ∧ τ < |g (x + unitVec j)|)]
  gcongr
  calc (C.filter (fun x => ¬ (τ < |g x| ∧ τ < |g (x + unitVec j)|))).card
      ≤ (Bad ∪ Bad.image (fun y => y - unitVec j)).card := by
        apply Finset.card_le_card
        intro x hx
        rw [Finset.mem_filter] at hx
        obtain ⟨hxC, hx⟩ := hx
        rw [not_and_or, not_lt, not_lt] at hx
        rcases hx with h | h
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨(hC x hxC).1, h⟩)
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨x + unitVec j, Finset.mem_filter.mpr ⟨(hC x hxC).2, h⟩, by simp⟩)
    _ ≤ Bad.card + (Bad.image (fun y => y - unitVec j)).card := Finset.card_union_le _ _
    _ ≤ Bad.card + Bad.card := Nat.add_le_add_left Finset.card_image_le _
    _ = 2 * Bad.card := by ring

/-! ### Step 4 -/

/-- Step 4: if `|F| > τ ≥ 0` and `|F² f - P| < a τ²`, then `f ≤ -a` forces `P < 0` and `f ≥ a`
forces `P > 0`: for instance `F² f ≤ -a F² < -a τ²`. -/
private lemma sign_of_approx {F f P τ a : ℝ} (hτ : 0 ≤ τ) (ha : 0 < a) (hF : τ < |F|)
    (hP : |F * F * f - P| < a * τ ^ 2) :
    (f ≤ -a → P < 0) ∧ (a ≤ f → 0 < P) := by
  have h1 : τ ^ 2 < F * F := by
    calc τ ^ 2 < |F| ^ 2 := pow_lt_pow_left₀ hF hτ two_ne_zero
      _ = F * F := by rw [sq_abs, sq]
  have h2 := abs_lt.mp hP
  have h3 : a * τ ^ 2 < a * (F * F) := mul_lt_mul_of_pos_left h1 ha
  constructor
  · intro hf
    have : F * F * f ≤ F * F * (-a) := mul_le_mul_of_nonneg_left hf (mul_self_nonneg F)
    linarith
  · intro hf
    have : F * F * a ≤ F * F * f := mul_le_mul_of_nonneg_left hf (mul_self_nonneg F)
    linarith

/-- The sites of `Q_n` with `y_j = 0`, one on each line in direction `e_j`, number `n^{d-1}`. -/
private lemma card_slice_le (j : Fin d) (n : ℕ) :
    ((cube d n).filter (fun y => y j = 0)).card ≤ (2 * n + 1) ^ (d - 1) := by
  have h : (cube d n).filter (fun y => y j = 0) =
      Fintype.piFinset (fun i => if i = j then ({0} : Finset ℤ) else Finset.Icc (-(n : ℤ)) n) := by
    ext y
    simp only [Finset.mem_filter, cube, Fintype.mem_piFinset]
    constructor
    · rintro ⟨h1, h2⟩ i
      by_cases hi : i = j
      · subst hi; simp [h2]
      · simp [hi, h1 i]
    · intro h
      have hj : y j = 0 := by simpa using h j
      refine ⟨fun i => ?_, hj⟩
      by_cases hi : i = j
      · subst hi; simp [hj]
      · simpa [hi] using h i
  rw [h, Fintype.card_piFinset, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  rw [if_pos rfl, Finset.card_singleton, one_mul]
  rw [Finset.prod_congr rfl (fun i hi => by rw [if_neg (Finset.ne_of_mem_erase hi)]),
    Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
    Fintype.card_fin, Int.card_Icc]
  apply le_of_eq
  congr 1
  omega

/-- Step 4: the strict sign changes `P(x) P(x + e_j) < 0` of a polynomial of degree at most `D` at
pairs in `Q_n` number at most `D` on each of the `n^{d-1}` lines in direction `e_j`
(`card_sign_changes_le`). -/
private lemma card_good_le (j : Fin d) (n D : ℕ) {P : Pt d → ℝ} (hP : IsPolyDeg D P)
    (G : Finset (Pt d)) (hG : ∀ x ∈ G, x ∈ cube d n ∧ P x * P (x + unitVec j) < 0) :
    G.card ≤ D * (2 * n + 1) ^ (d - 1) := by
  have hmaps : ∀ x ∈ G, Function.update x j 0 ∈ (cube d n).filter (fun y => y j = 0) := by
    intro x hx
    refine Finset.mem_filter.mpr ⟨?_, by simp⟩
    have h := (hG x hx).1
    rw [mem_cube] at h ⊢
    intro i
    by_cases hi : i = j
    · subst hi; simp
    · rw [Function.update_of_ne hi]; exact h i
  refine (Finset.card_le_mul_card_image_of_maps_to hmaps D ?_).trans
    (Nat.mul_le_mul_left _ (card_slice_le j n))
  intro b _
  have hinj : Set.InjOn (fun x : Pt d => x j) (G.filter (fun x => Function.update x j 0 = b)) := by
    intro x hx y hy hxy
    have hx' := (Finset.mem_filter.mp hx).2
    have hy' := (Finset.mem_filter.mp hy).2
    simp only at hxy
    calc x = Function.update (Function.update x j 0) j (x j) := by simp
      _ = Function.update (Function.update y j 0) j (y j) := by rw [hx', hy', hxy]
      _ = y := by simp
  rw [← Finset.card_image_of_injOn hinj]
  apply card_sign_changes_le hP b j
  intro t ht
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
  have hxG := (Finset.mem_filter.mp hx).1
  have hb := (Finset.mem_filter.mp hx).2
  have h := (hG x hxG).2
  rw [← hb, Function.update_idem, Function.update_idem, Function.update_eq_self,
    update_add_one]
  exact h

/-- Step 4, the parameters: since `r/N → 0` and `m/N → pc/2`, for `N` large (here `4 ≤ cN` and
`16d + 16 ≤ pcN`) and `k ≤ 7w²N + 1` with `112 d w ≤ pc`, we have `k < q`, `r = 2dk + 1 ≤ m`,
`m ≥ pcN/4`, `m ≤ cN` and `8dk < pq`, where `q = ⌊cN⌋` and `m = ⌊pq/2⌋`. -/
private lemma params {p c w : ℝ} {N k : ℕ} (hd : 0 < d) (hp : 0 < p) (hp1 : p ≤ 1) (hc : 0 < c)
    (hw0 : 0 < w) (hw1 : w ≤ 1) (hwc : 112 * d * w ≤ p * c)
    (hk : (k : ℝ) ≤ 7 * w ^ 2 * N + 1) (h4 : 4 ≤ c * N) (hpcN : 16 * d + 16 ≤ p * c * N) :
    k < ⌊c * N⌋₊ ∧ 2 * d * k + 1 ≤ ⌊p * ⌊c * N⌋₊ / 2⌋₊ ∧
      p * c * N / 4 ≤ (⌊p * ⌊c * N⌋₊ / 2⌋₊ : ℝ) ∧ (⌊p * ⌊c * N⌋₊ / 2⌋₊ : ℝ) ≤ c * N ∧
      8 * d * k < p * ⌊c * N⌋₊ := by
  set q := ⌊c * N⌋₊ with hq
  set m := ⌊p * q / 2⌋₊ with hm
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hcN0 : 0 ≤ c * N := by positivity
  have hq1 : (q : ℝ) ≤ c * N := Nat.floor_le hcN0
  have hq2 : c * N - 1 < q := by have := Nat.lt_floor_add_one (c * N); linarith
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hpq0 : 0 ≤ p * q / 2 := by positivity
  have hm1 : (m : ℝ) ≤ p * q / 2 := Nat.floor_le hpq0
  have hm2 : p * q / 2 - 1 < m := by have := Nat.lt_floor_add_one (p * q / 2); linarith
  have hpq : p * (c * N - 1) < p * q := mul_lt_mul_of_pos_left hq2 hp
  have hww : w ^ 2 ≤ w := pow_le_of_le_one hw0.le hw1 two_ne_zero
  have hpc1 : p * c ≤ c := by nlinarith
  -- `d w² N` is a small multiple of `pcN`
  have hw2N : 112 * d * w ^ 2 * N ≤ p * c * N := by
    have h1 : (112 * d) * w ^ 2 ≤ (112 * d) * w := mul_le_mul_of_nonneg_left hww (by positivity)
    have h2 : (112 * d * w ^ 2) * N ≤ (p * c) * N := mul_le_mul_of_nonneg_right (by linarith) hN0
    linarith
  have hw2N' : 7 * w ^ 2 * N ≤ c * N / 16 := by
    have h1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have h2 : 112 * w ^ 2 * N ≤ 112 * d * w ^ 2 * N := by
      have := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 112 * w ^ 2 * N)
      linarith
    have h3 : p * c * N ≤ c * N := mul_le_mul_of_nonneg_right hpc1 hN0
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- `k ≤ 7w²N + 1 ≤ cN - 1 < q`
    have : (k : ℝ) < q := by linarith
    exact_mod_cast this
  · -- `r = 2dk + 1 ≤ 14 d w² N + 2d + 1 ≤ pcN/2 - p/2 < pq/2`
    apply Nat.le_floor
    push_cast
    have h1 : (2 * d) * (k : ℝ) ≤ (2 * d) * (7 * w ^ 2 * N + 1) :=
      mul_le_mul_of_nonneg_left hk (by positivity)
    linarith
  · linarith
  · have : p * q ≤ 1 * q := mul_le_mul_of_nonneg_right hp1 hq0
    linarith
  · have h1 : (8 * d) * (k : ℝ) ≤ (8 * d) * (7 * w ^ 2 * N + 1) :=
      mul_le_mul_of_nonneg_left hk (by positivity)
    linarith

private lemma le_exp_two_mul_sqrt {x : ℝ} (hx : 0 ≤ x) : x ≤ Real.exp (2 * √x) := by
  have h1 : √x ≤ Real.exp √x := by linarith [Real.add_one_le_exp √x]
  calc x = √x ^ 2 := (Real.sq_sqrt hx).symm
    _ ≤ Real.exp √x ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg x) h1 2
    _ = Real.exp (2 * √x) := by rw [← Real.exp_nat_mul]; norm_num

/-- Step 4, `log Λ = o(N)`: `Λ = 2 (24N/k)^k ≤ exp (1 + 2 √(24Nk))`. -/
private lemma Lambda_le_exp {N k : ℕ} (hk : 1 ≤ k) :
    2 * (24 * (N : ℝ) / k) ^ k ≤ Real.exp (1 + 2 * √(24 * N * k)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hy : 0 ≤ 24 * (N : ℝ) / k := by positivity
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have hsq : (k : ℝ) * √(24 * N / k) = √(24 * N * k) := by
    rw [← Real.sqrt_sq hk0.le, ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hk0.le]
    congr 1
    field_simp
  calc 2 * (24 * (N : ℝ) / k) ^ k
      ≤ Real.exp 1 * Real.exp (2 * √(24 * N / k)) ^ k := by
        gcongr
        exact le_exp_two_mul_sqrt hy
    _ = Real.exp (1 + 2 * ((k : ℝ) * √(24 * N / k))) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf
    _ = _ := by rw [hsq]

/-- The exponent of the error is at most `log a` (pure real inequality). -/
private lemma exponent_le {d L lam u s n a : ℝ} (hd : 1 ≤ d) (hL : 0 ≤ L) (hlam : 0 < lam)
    (hu0 : 0 < u) (hu1 : u ≤ 1) (hu : u * (28 * d * L + 72 * d) ≤ lam / 2) (hsn : s ^ 2 = n)
    (hs1 : 1 ≤ s) (hs : 2 * (1 + 28 * d + (4 * d * L + 2 * d + |Real.log a|)) / lam ≤ s) :
    -(lam * n) + 4 * d * L * (7 * u ^ 2 * n + 1) + s + 2 * d * (1 + 2 * (18 * u * n + 7 * s)) ≤
      Real.log a := by
  set C' := 4 * d * L + 2 * d + |Real.log a| with hC'
  have hC'0 : 0 ≤ C' := by positivity
  have hn0 : 0 ≤ n := by rw [← hsn]; positivity
  have huu : u ^ 2 ≤ u := by nlinarith
  have hdL : 0 ≤ d * L := by positivity
  have f1 : d * L * (u ^ 2 * n) ≤ d * L * (u * n) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right huu hn0) hdL
  have f2 : u * (28 * d * L + 72 * d) * n ≤ lam / 2 * n := mul_le_mul_of_nonneg_right hu hn0
  have f3 : 2 * (1 + 28 * d + C') ≤ lam * s := by rw [div_le_iff₀ hlam] at hs; linarith
  have f4 : 2 * (1 + 28 * d + C') * s ≤ lam * s * s :=
    mul_le_mul_of_nonneg_right f3 (by linarith)
  have f5 : C' * 1 ≤ C' * s := mul_le_mul_of_nonneg_left hs1 hC'0
  have f6 : s * s = n := by rw [← hsn]; ring
  have f7 : -Real.log a ≤ |Real.log a| := neg_le_abs _
  have f8 : lam * s * s = lam * n := by rw [mul_assoc, f6]
  linarith

/-- Step 4, the error of Lemma 3.1: `2^{-m} (KN/m)^{2(r-1)} e^{√N} ≤ a Λ^{-2d}` with
`r - 1 = 2dk`, since `m ≥ pcN/4` (so `KN/m ≤ 4K/(pc)` is bounded), `k ≤ 7w²N + 1` and
`log Λ ≤ 1 + 2 √(24Nk)` are small multiples of `N` plus `O(√N)`, and `√N` is large. -/
private lemma error_le {K p c a u : ℝ} (hd : 0 < d) (hK : 1 ≤ K) (hp : 0 < p) (hp1 : p ≤ 1)
    (hc : 0 < c) (hc2 : c ≤ 1 / 2) (ha : 0 < a) (hu0 : 0 < u) (hu1 : u ≤ 1)
    (hu : u * (28 * d * Real.log (4 * K / (p * c)) + 72 * d) ≤ p * c * Real.log 2 / 4 / 2)
    {N k m : ℕ} (hk1 : 1 ≤ k) (hk : (k : ℝ) ≤ 7 * u ^ 2 * N + 1) (hm : p * c * N / 4 ≤ m)
    (hN1 : 1 ≤ (N : ℝ))
    (hNs : 2 * (1 + 28 * d + (4 * d * Real.log (4 * K / (p * c)) + 2 * d + |Real.log a|)) /
      (p * c * Real.log 2 / 4) ≤ √(N : ℝ)) :
    (1 / 2 : ℝ) ^ m * (K * N / m) ^ (2 * (2 * d * k)) * Real.exp (√(N : ℝ)) ≤
      a * (((2 * (24 * (N : ℝ) / k) ^ k)⁻¹) ^ d) ^ 2 := by
  set Λ := 2 * (24 * (N : ℝ) / k) ^ k with hΛ
  set lam := p * c * Real.log 2 / 4 with hlam
  set B := 4 * K / (p * c) with hB
  set L := Real.log B with hL
  set s := √(N : ℝ) with hs
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hpc : 0 < p * c := by positivity
  have hlam0 : 0 < lam := by rw [hlam]; have := Real.log_pos one_lt_two; positivity
  have hB1 : 1 ≤ B := by
    rw [hB, le_div_iff₀ hpc]
    nlinarith
  have hB0 : 0 < B := by linarith
  have hL0 : 0 ≤ L := Real.log_nonneg hB1
  have hN0 : (0 : ℝ) ≤ N := by linarith
  have hsn : s ^ 2 = N := Real.sq_sqrt hN0
  have hs1 : 1 ≤ s := by rw [hs]; exact Real.one_le_sqrt.mpr hN1
  have hm0 : (0 : ℝ) < m := by
    have : 0 < p * c * N / 4 := by positivity
    linarith
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  -- `2^{-m} ≤ e^{-lam N}`: `m log 2` is of order `N`
  have e1 : (1 / 2 : ℝ) ^ m ≤ Real.exp (-(lam * N)) := by
    have h2 : (1 / 2 : ℝ) ^ m = Real.exp (-(m * Real.log 2)) := by
      rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log two_pos, one_div, inv_pow]
    rw [h2, Real.exp_le_exp, hlam]
    have := Real.log_pos one_lt_two
    nlinarith
  -- `KN/m ≤ B` is bounded and `r - 1 = 2dk = o(N)`
  have e2 : (K * N / m) ^ (2 * (2 * d * k)) ≤ Real.exp (4 * d * L * (7 * u ^ 2 * N + 1)) := by
    have h1 : K * N / m ≤ B := by
      rw [hB, div_le_div_iff₀ hm0 hpc]
      nlinarith
    have h2 : 0 ≤ K * N / m := by positivity
    calc (K * N / m) ^ (2 * (2 * d * k)) ≤ B ^ (2 * (2 * d * k)) :=
          pow_le_pow_left₀ h2 h1 _
      _ = Real.exp ((2 * (2 * d * k) : ℕ) * L) := by
          rw [Real.exp_nat_mul, hL, Real.exp_log hB0]
      _ ≤ _ := by
          rw [Real.exp_le_exp]
          push_cast
          have := mul_le_mul_of_nonneg_left hk (by positivity : (0 : ℝ) ≤ 4 * d * L)
          linarith
  -- `log Λ = o(N)`
  have e3 : √(24 * N * k) ≤ 18 * u * N + 7 * s := by
    rw [Real.sqrt_le_left (by positivity)]
    have hNk : 0 ≤ (N : ℝ) * k := by positivity
    have g2 : (N : ℝ) * k ≤ N * (7 * u ^ 2 * N + 1) := mul_le_mul_of_nonneg_left hk hN0
    have g3 : 0 ≤ u * N * s := by positivity
    have g4 : (18 * u * N + 7 * s) ^ 2 = 324 * (u * N) ^ 2 + 252 * (u * N * s) + 49 * N := by
      rw [← hsn]; ring
    rw [g4]
    nlinarith [sq_nonneg (u * N)]
  have e4 : Λ ^ (2 * d) ≤ Real.exp (2 * d * (1 + 2 * (18 * u * N + 7 * s))) := by
    have hA0 : 0 ≤ Λ := by rw [hΛ]; positivity
    have h1 := Lambda_le_exp (N := N) hk1
    rw [← hΛ] at h1
    calc Λ ^ (2 * d) ≤ Real.exp (1 + 2 * √(24 * N * k)) ^ (2 * d) :=
          pow_le_pow_left₀ hA0 h1 _
      _ = Real.exp ((2 * d : ℕ) * (1 + 2 * √(24 * N * k))) := by
          rw [Real.exp_nat_mul]
      _ ≤ _ := by
          rw [Real.exp_le_exp]
          push_cast
          have := mul_le_mul_of_nonneg_left e3 (by positivity : (0 : ℝ) ≤ 4 * d)
          linarith
  have hA : 0 < Λ := by rw [hΛ]; positivity
  rw [inv_pow, inv_pow, ← pow_mul, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hA _), mul_comm d 2]
  have hexp := exponent_le hd1 hL0 hlam0 hu0 hu1 hu hsn hs1 hNs
  have h0 : 0 ≤ (1 / 2 : ℝ) ^ m := by positivity
  have h0' : 0 ≤ (K * N / m) ^ (2 * (2 * d * k)) := by positivity
  calc (1 / 2 : ℝ) ^ m * (K * N / m) ^ (2 * (2 * d * k)) * Real.exp s * Λ ^ (2 * d)
      ≤ Real.exp (-(lam * N)) * Real.exp (4 * d * L * (7 * u ^ 2 * N + 1)) * Real.exp s *
          Real.exp (2 * d * (1 + 2 * (18 * u * N + 7 * s))) := by
        gcongr
    _ = Real.exp (-(lam * N) + 4 * d * L * (7 * u ^ 2 * N + 1) + s +
          2 * d * (1 + 2 * (18 * u * N + 7 * s))) := by
        simp only [← Real.exp_add]
    _ ≤ Real.exp (Real.log a) := Real.exp_le_exp.mpr hexp
    _ = a := Real.exp_log ha

/-- Step 4, the count: if `X' ≤ (m - 1) n^{d-1} + 4dk n^{d-1}` with `n = 2q + 1`, `m ≤ pq/2` and
`8dk < pq`, then `X'/((n - 1) n^{d-1}) ≤ p/4 + 2dk/q < p/2`. -/
private lemma count_lt {p X : ℝ} {m k q : ℕ} (hp : 0 < p) (hq : 1 ≤ q)
    (hm : (m : ℝ) ≤ p * q / 2) (hk : 8 * d * k < p * q)
    (hX : X ≤ ((m : ℝ) - 1) * (2 * q + 1) ^ (d - 1) + 4 * d * k * (2 * q + 1) ^ (d - 1)) :
    X < p / 2 * (2 * q * (2 * q + 1) ^ (d - 1)) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  set n' : ℝ := (2 * q + 1) ^ (d - 1) with hn'
  have hn0 : 0 < n' := by positivity
  have hden : 0 < 2 * q * n' := by positivity
  have h1 : (((m : ℝ) - 1) * n' + 4 * d * k * n') / (2 * q * n') ≤ p / 4 + 2 * d * k / q := by
    rw [div_le_iff₀ hden]
    have e : (p / 4 + 2 * d * k / q) * (2 * q * n') = (p * q / 2 + 4 * d * k) * n' := by
      field_simp; ring
    rw [e]
    have : ((m : ℝ) - 1) + 4 * d * k ≤ p * q / 2 + 4 * d * k := by linarith
    nlinarith
  have h2 : p / 4 + 2 * d * k / q < p / 2 := by
    have : 2 * d * k / q < p / 4 := by
      rw [div_lt_iff₀ hq0]; linarith
    linarith
  have h3 : ((m : ℝ) - 1) * n' + 4 * d * k * n' < p / 2 * (2 * q * n') :=
    (div_lt_iff₀ hden).mp (h1.trans_lt h2)
  linarith

end CoreAux

variable {d : ℕ}

set_option maxHeartbeats 400000 in
/-- Section 4, Steps 2–4. Let `K, c` be constants of Lemma 3.1 for `α = 1/2` (`hA` is its
conclusion (3.1)); as in the paper they are fixed first. For `p, a > 0` and `ε_N → 0`, for all large
`N`, every direction `e_j` and every `f` with `S f = 0` such that at most `ε_N (6N + 1)^d` sites of
`Q_{3N}` have `|f| > e^{√N}`: fewer than a fraction `p/2` of the `(n - 1) n^{d-1}` pairs
`{x, x + e_j} ⊂ Q_q`, `q = ⌊cN⌋`, `n = 2q + 1`, satisfy (4.1). -/
theorem steps_2_to_4 (hd : 0 < d) (S : Op d) {K c : ℝ} (hK : 1 ≤ K) (hc : 0 < c) (hc2 : c ≤ 1 / 2)
    (hA : ∀ N r m : ℕ, 1 ≤ r → r ≤ m → (m : ℝ) ≤ c * N →
      ∀ v : Pt d → ℝ, (∀ x ∈ cube d (3 * N), (S ^ r).apply v x = 0) →
      ∀ B : ℝ, (∀ x ∈ cube d (3 * N), |v x| ≤ B) →
      ∃ P : Pt d → ℝ, IsPolyDeg (m - 1) P ∧
        ∀ x ∈ cube d ⌊c * N⌋₊, |v x - P x| ≤ (1 / 2) ^ m * (K * N / m) ^ (2 * (r - 1)) * B)
    (p a : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) (ha : 0 < a) (ε : ℕ → ℝ)
    (hε : Filter.Tendsto ε Filter.atTop (nhds 0)) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (j : Fin d) (f : Pt d → ℝ), S.apply f = 0 →
      (((cube d (3 * N)).filter fun x => Real.exp (Real.sqrt N) < |f x|).card : ℝ) ≤
          ε N * (6 * (N : ℝ) + 1) ^ d →
      (((cube d ⌊c * N⌋₊).filter fun x =>
          x + unitVec j ∈ cube d ⌊c * N⌋₊ ∧ pairCond a f j x).card : ℝ) <
        p / 2 * (((2 * ⌊c * N⌋₊) * (2 * ⌊c * N⌋₊ + 1) ^ (d - 1) : ℕ) : ℝ) := by
  classical
  have hpc : 0 < p * c := mul_pos hp hc
  set lam := p * c * Real.log 2 / 4 with hlam
  have hlam0 : 0 < lam := by rw [hlam]; have := Real.log_pos one_lt_two; positivity
  set L := Real.log (4 * K / (p * c)) with hL
  have hL0 : 0 ≤ L := by
    rw [hL]; apply Real.log_nonneg; rw [le_div_iff₀ hpc]
    have : p * c ≤ 1 * (1 / 2) := mul_le_mul hp1 hc2 hc.le zero_le_one
    linarith
  -- the smallness `w` of `ε_N^{1/d}`: `k ≤ 7 w² N + 1`
  set D₁ := 28 * (d : ℝ) * L + 72 * d with hD₁
  have hD₁0 : 0 < D₁ := by positivity
  set w := min (1 / 3) (min (lam / 2 / D₁) (p * c / (112 * d))) with hw
  have hw0 : 0 < w := by
    rw [hw]
    have : 0 < 112 * (d : ℝ) := by positivity
    exact lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hw1 : w ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hwerr : w * D₁ ≤ lam / 2 := by
    have : w ≤ lam / 2 / D₁ := (min_le_right _ _).trans (min_le_left _ _)
    rwa [le_div_iff₀ hD₁0] at this
  have hwc : 112 * d * w ≤ p * c := by
    have : w ≤ p * c / (112 * d) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this; linarith
  -- `ε_N < (w²)^d` for large `N`
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1
    (hε.eventually (gt_mem_nhds (show (0 : ℝ) < (w ^ 2) ^ d by positivity)))
  -- the threshold `N₀`
  set T := 2 * (1 + 28 * d + (4 * d * L + 2 * d + |Real.log (a / 2)|)) / lam with hT
  set A₀ := 4 / c + (16 * d + 16) / (p * c) + T ^ 2 + 1 with hA₀
  refine ⟨max N₁ ⌈A₀⌉₊, ?_⟩
  intro N hN j f hf hEcard
  have hNN₁ : N₁ ≤ N := le_of_max_le_left hN
  have hNA : A₀ ≤ N := (Nat.le_ceil _).trans (by exact_mod_cast le_of_max_le_right hN)
  have h1c : 0 ≤ 4 / c := by positivity
  have h2c : 0 ≤ (16 * d + 16) / (p * c) := by positivity
  have hT2 : 0 ≤ T ^ 2 := sq_nonneg T
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hN1' : 1 ≤ N := by exact_mod_cast hN1
  have h4 : 4 ≤ c * N := by
    have : 4 / c ≤ N := by linarith
    rw [div_le_iff₀ hc] at this; linarith
  have hpcN : 16 * d + 16 ≤ p * c * N := by
    have : (16 * d + 16) / (p * c) ≤ N := by linarith
    rw [div_le_iff₀ hpc] at this; linarith
  have hNs : T ≤ √(N : ℝ) := Real.le_sqrt_of_sq_le (by linarith)
  -- Step 2: the set `E`, `k = max {1, ⌈|E|^{1/d}⌉}`, the polynomial `F` and `v = F² f`
  set E := (cube d (3 * N)).filter fun x => Real.exp (Real.sqrt N) < |f x| with hEdef
  have hεN0 : 0 ≤ ε N := by
    by_contra h
    push Not at h
    have : ε N * (6 * (N : ℝ) + 1) ^ d < 0 := mul_neg_of_neg_of_pos h (by positivity)
    have : (0 : ℝ) ≤ E.card := Nat.cast_nonneg _
    linarith
  set k := max 1 ⌈(E.card : ℝ) ^ (1 / (d : ℝ))⌉₊
  have hk1 : 1 ≤ k := le_max_left _ _
  have hkE : E.card < (k + 1) ^ d := CoreAux.card_lt_succ_pow hd E.card
  have hkle : (k : ℝ) ≤ 1 + ε N ^ (1 / (d : ℝ)) * (6 * N + 1) :=
    CoreAux.k_le hd hεN0 (by positivity) hEcard
  -- `k/N → 0`: `ε_N^{1/d} ≤ w²`, so `k ≤ 7 w² N + 1`
  have hεw : ε N ^ (1 / (d : ℝ)) ≤ w ^ 2 := by
    calc ε N ^ (1 / (d : ℝ)) ≤ ((w ^ 2) ^ d) ^ (1 / (d : ℝ)) :=
          Real.rpow_le_rpow hεN0 (hN₁ N hNN₁).le (by positivity)
      _ = w ^ 2 := by rw [one_div, Real.pow_rpow_inv_natCast (sq_nonneg w) hd.ne']
  have hk7 : (k : ℝ) ≤ 7 * w ^ 2 * N + 1 := by
    have : ε N ^ (1 / (d : ℝ)) * (6 * N + 1) ≤ w ^ 2 * (6 * N + 1) :=
      mul_le_mul_of_nonneg_right hεw (by positivity)
    have : w ^ 2 * 1 ≤ w ^ 2 * N := mul_le_mul_of_nonneg_left hN1 (sq_nonneg w)
    linarith only [this, hkle, ‹ε N ^ (1 / (d : ℝ)) * (6 * N + 1) ≤ w ^ 2 * (6 * N + 1)›]
  obtain ⟨F, hFdeg, hFE, hF1, hFatt⟩ := exists_vanishing_poly N k hN1' E hkE
  set Fz : Pt d → ℝ := fun x => MvPolynomial.eval (fun i => (x i : ℝ)) F
  have hFzdeg : IsPolyDeg (d * k) Fz := isPolyDeg_eval F hFdeg
  have hF2 : IsPolyDeg (2 * d * k) (Fz * Fz) := by
    have := hFzdeg.mul hFzdeg
    rwa [show d * k + d * k = 2 * d * k by ring] at this
  set r := 2 * d * k + 1 with hr
  set v : Pt d → ℝ := (Fz * Fz) * f with hv
  have hSv : (S ^ r).apply v = 0 := apply_pow_mul_eq_zero S hF2 hf
  have hreal : ∀ x ∈ cube d (3 * N), (fun i => (x i : ℝ)) ∈
      Set.pi Set.univ (fun _ : Fin d => Set.Icc (-(3 * N : ℝ)) (3 * N)) := by
    intro x hx
    rw [CoreAux.mem_cube] at hx
    refine Set.mem_univ_pi.2 fun i => ⟨?_, ?_⟩
    · have h := (hx i).1
      push_cast at h
      exact_mod_cast h
    · have h := (hx i).2
      push_cast at h
      exact_mod_cast h
  have hvb : ∀ x ∈ cube d (3 * N), |v x| ≤ Real.exp (Real.sqrt N) := by
    intro x hx
    simp only [hv, Pi.mul_apply]
    by_cases hxE : x ∈ E
    · rw [show Fz x = 0 from hFE x hxE]; simp only [zero_mul, abs_zero]; positivity
    · have hfx : |f x| ≤ Real.exp (Real.sqrt N) := by
        simp only [hEdef, Finset.mem_filter, not_and, not_lt] at hxE; exact hxE hx
      rw [abs_mul, abs_mul]
      have : |Fz x| ≤ 1 := hF1 _ (hreal x hx)
      calc |Fz x| * |Fz x| * |f x| ≤ 1 * 1 * Real.exp (Real.sqrt N) := by gcongr
        _ = _ := by ring
  -- the parameters `q = ⌊cN⌋`, `n = 2q + 1`, `m = ⌊pq/2⌋`
  set q := ⌊c * N⌋₊
  set m := ⌊p * q / 2⌋₊
  obtain ⟨hkq, hrm, hm4, hmc, h8dk⟩ := CoreAux.params hd hp hp1 hc hw0 hw1 hwc hk7 h4 hpcN
  have hq1 : 1 ≤ q := hk1.trans hkq.le
  have hm1 : 1 ≤ m := (Nat.le_add_left 1 _).trans hrm
  have hq3N : q ≤ 3 * N := by
    have h1 : (q : ℝ) ≤ c * N := Nat.floor_le (by positivity)
    have h2 : c * N ≤ 1 / 2 * N := mul_le_mul_of_nonneg_right hc2 (by linarith)
    have : (q : ℝ) ≤ 3 * N := by linarith only [h1, h2, hN1]
    exact_mod_cast this
  have hmq : (m : ℝ) ≤ p * q / 2 := Nat.floor_le (by positivity)
  -- Step 3: at most `2dk n^{d-1}` sites of `Q_q` have `|F| ≤ Λ^{-d}`, `Λ = 2 (24N/k)^k`
  set Λ := 2 * (24 * (N : ℝ) / k) ^ k with hΛ
  set τ := (Λ⁻¹) ^ d with hτ
  have hΛ0 : 0 < Λ := by rw [hΛ]; positivity
  have hτ0 : 0 < τ := by rw [hτ]; positivity
  have hbad : ((cube d q).filter fun x => |Fz x| ≤ τ).card ≤ 2 * d * k * (2 * q + 1) ^ (d - 1) :=
    few_small_sites hd hk1 hq3N (by omega) F hFdeg hF1 hFatt
  -- Step 4: Lemma 3.1 with `α = 1/2`
  obtain ⟨P, hPdeg, hPv⟩ := hA N r m (Nat.le_add_left 1 _) hrm hmc v
    (fun x _ => by rw [hSv]; rfl) (Real.exp (Real.sqrt N)) hvb
  have herr : (1 / 2 : ℝ) ^ m * (K * N / m) ^ (2 * (r - 1)) * Real.exp (Real.sqrt N) <
      a * τ ^ 2 := by
    rw [show 2 * (r - 1) = 2 * (2 * d * k) by rw [hr, Nat.add_sub_cancel]]
    have h := CoreAux.error_le hd hK hp hp1 hc hc2 (half_pos ha) hw0 hw1 hwerr hk1 hk7 hm4
      hN1 hNs
    rw [← hΛ, ← hτ] at h
    have : a / 2 * τ ^ 2 < a * τ ^ 2 := by
      have := pow_pos hτ0 2
      nlinarith
    exact h.trans_lt this
  have hPu : ∀ x ∈ cube d q, |Fz x * Fz x * f x - P x| < a * τ ^ 2 :=
    fun x hx => (hPv x hx).trans_lt herr
  -- the pairs satisfying (4.1)
  set C := (cube d q).filter fun x => x + unitVec j ∈ cube d q ∧ pairCond a f j x with hCdef
  have hC : ∀ x ∈ C, x ∈ cube d q ∧ x + unitVec j ∈ cube d q := fun x hx =>
    ⟨(Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2.1⟩
  -- with `|F| > Λ^{-d}` at both sites, `P` has strict opposite signs
  have hG : ∀ x ∈ C.filter (fun x => τ < |Fz x| ∧ τ < |Fz (x + unitVec j)|),
      x ∈ cube d q ∧ P x * P (x + unitVec j) < 0 := by
    intro x hx
    rw [Finset.mem_filter] at hx
    obtain ⟨hxC, hF0, hF1'⟩ := hx
    obtain ⟨hxN, hxN'⟩ := hC x hxC
    refine ⟨hxN, ?_⟩
    have hcr : pairCond a f j x := (Finset.mem_filter.mp hxC).2.2
    have s0 := CoreAux.sign_of_approx hτ0.le ha hF0 (hPu x hxN)
    have s1 := CoreAux.sign_of_approx hτ0.le ha hF1' (hPu _ hxN')
    obtain ⟨hmin, hmax⟩ := hcr
    rcases min_le_iff.mp hmin with h1 | h1 <;> rcases le_max_iff.mp hmax with h2 | h2
    · linarith
    · exact mul_neg_of_neg_of_pos (s0.1 h1) (s1.2 h2)
    · exact mul_neg_of_pos_of_neg (s0.2 h2) (s1.1 h1)
    · linarith
  have htot : C.card ≤ (m - 1) * (2 * q + 1) ^ (d - 1) +
      2 * (2 * d * k * (2 * q + 1) ^ (d - 1)) :=
    (CoreAux.card_split_le j q Fz τ C hC).trans (Nat.add_le_add
      (CoreAux.card_good_le j q (m - 1) hPdeg _ hG) (Nat.mul_le_mul_left 2 hbad))
  have htotR : (C.card : ℝ) ≤ ((m : ℝ) - 1) * (2 * q + 1) ^ (d - 1) +
      4 * d * k * (2 * q + 1) ^ (d - 1) := by
    have := (Nat.cast_le (α := ℝ)).mpr htot
    push_cast [Nat.cast_sub hm1] at this
    linarith only [this]
  have hfin := CoreAux.count_lt hp hq1 hmq h8dk htotR
  push_cast
  exact hfin

end StationaryHarmonic.LSA
