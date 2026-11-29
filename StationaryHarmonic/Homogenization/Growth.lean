import StationaryHarmonic.Homogenization.Products
import StationaryHarmonic.LSA.Remez
import StationaryHarmonic.LSA.Roots
import StationaryHarmonic.LSA.Mask

/-!
# Section 4: the Remez inequality and the proof of Theorem 1.2

Paper: Section 4: Lemma 4.1 and its proof (BLMS, Corollary 2.2,
which is `LSA.remez_discrete`), the proof of Theorem 1.2 ((4.1), the polynomial `F`, the count of
small values of `F`, the root count) and Theorem 1.2 itself (stated in Section 1.1). The numbers in this file (Section 4, Lemma 4.1, (4.1), Lemma 3.1) are those of the text this proof was first written from, not of the paper.

The proof of Theorem 1.2 uses only (3.1) (in the form for `S^s`, Section 1.6, third extension), Lemma 4.1 and the
conclusion of Lemma 3.1 at `α = 1/2`; Section 5 applies it to `S = det H`, and Section 1.6 (third extension and a further extension: other operators) to `Δ^s` and
to `S^s`. So `growth_of_approx` is stated for any `S : Op d` satisfying `PolyApprox S (1/2) ρ N₁`,
with the paper's `b = ρ log 2 / 8`.

| Lean | Paper |
| --- | --- |
| `lemma_4_1` | Lemma 4.1 |
| `eq_4_1` | (4.1): the choice of `γ = γ(d, p)` |
| `vanishing_poly` | the nonzero `F` of degree `≤ k` in each variable vanishing on `E`, `max_{[-3N,3N]^d} |F| = 1` |
| `few_small_F` | "Fewer than `δ n^d` sites of `Q_q` satisfy `|F| ≤ (2B^k)^{-1}`" |
| `growth_of_approx` | the proof of Theorem 1.2, for `S^s u = 0` and any `S` with the conclusion of Lemma 3.1 |
| `theorem_1_2` | **Theorem 1.2**, for the edges in one direction `e_j`; the paper's form, for all the edges of `Q_{ρN}`, is `theorem_1_2_edges` (`Homogenization/Edges.lean`) |

Private helpers (namespace `GrowthAux`):

* `remez_all`: Lemma 4.1 in every dimension, by induction; `remez_succ` is the paper's step
  (lines in the first coordinate direction, split off with `MvPolynomial.finSuccEquiv`; on each
  line `LSA.remez_discrete` with `ℓ ≥ δn/4`; then dimension `d - 1` with density `δ/2`), with
  `C_{d+1} = max (2 C_d) 96`.
* `card_split_le`, `card_slice_le`, `card_good_le`: the edge count of the last two paragraphs
  (as in `LSA/Core`, where they are private), the last one by `LSA.card_sign_changes_le`.
* `params`, `exp_le_two_rpow`, `err_lt`, `count_contra`: the arithmetic ("for `N` sufficiently
  large", `2^{-m} e^{bpN} ≤ 2^{-3m/4} < (2B^k)^{-1}`, and "`p(n - 1) - 2δn > 3pq/2`" against the
  degree `m + dk ≤ 5m/4`); `N` large means `pρN ≥ 4s + 10`.
-/

noncomputable section

open Finset

namespace StationaryHarmonic.Homogenization

open LSA

variable {d : ℕ}

namespace GrowthAux

private lemma mem_cube_iff {n : ℕ} {x : Pt d} :
    x ∈ cube d n ↔ ∀ i, -(n : ℤ) ≤ x i ∧ x i ≤ n := by
  simp [cube, Fintype.mem_piFinset]

/-- The number of sites of `Q_n`. -/
private lemma card_cube (d n : ℕ) : ((cube d n).card : ℝ) = ((2 * n + 1 : ℕ) : ℝ) ^ d := by
  rw [cube, Fintype.card_piFinset]
  simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have : ((n : ℤ) + 1 - -(n : ℤ)).toNat = 2 * n + 1 := by omega
  rw [this]
  push_cast
  ring

/-- The restriction of `F` to the line `t ↦ (t, z)` in the first coordinate direction. -/
private lemma line_poly (F : MvPolynomial (Fin (d + 1)) ℝ) (z : Fin d → ℝ) :
    ((MvPolynomial.finSuccEquiv ℝ d F).map (MvPolynomial.eval z)).natDegree ≤ F.degreeOf 0 ∧
      ∀ t : ℝ, ((MvPolynomial.finSuccEquiv ℝ d F).map (MvPolynomial.eval z)).eval t =
        MvPolynomial.eval (Fin.cons t z : Fin (d + 1) → ℝ) F := by
  refine ⟨(Polynomial.natDegree_map_le).trans (MvPolynomial.natDegree_finSuccEquiv F).le,
    fun t => (MvPolynomial.eval_eq_eval_mv_eval' z t F).symm⟩

/-- The polynomial `z ↦ F(s, z)` in the remaining variables. -/
private lemma slice_poly (F : MvPolynomial (Fin (d + 1)) ℝ) (s : ℝ) :
    (∀ i : Fin d, ((MvPolynomial.finSuccEquiv ℝ d F).eval (MvPolynomial.C s)).degreeOf i ≤
        F.degreeOf i.succ) ∧
      ∀ z : Fin d → ℝ, MvPolynomial.eval z ((MvPolynomial.finSuccEquiv ℝ d F).eval
        (MvPolynomial.C s)) = MvPolynomial.eval (Fin.cons s z : Fin (d + 1) → ℝ) F := by
  refine ⟨fun i => ?_, fun z => ?_⟩
  · rw [Polynomial.eval_eq_sum_range]
    refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun n _ => ?_)
    refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
    rw [← map_pow, MvPolynomial.degreeOf_C, add_zero]
    exact MvPolynomial.degreeOf_coeff_finSuccEquiv F i n
  · rw [MvPolynomial.eval_eq_eval_mv_eval', Polynomial.eval_map, ← Polynomial.eval₂_hom,
      MvPolynomial.eval_C]

/-- The conclusion of Lemma 4.1 in dimension `d` with the constant `C`. -/
private def RemezBody (d : ℕ) (C : ℝ) : Prop :=
  ∀ (N : ℝ) (q : ℕ), 1 ≤ q → (q : ℝ) ≤ N → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
    ∀ A : Finset (Pt d), A ⊆ cube d q → δ * ((2 * q + 1 : ℕ) : ℝ) ^ d ≤ (A.card : ℝ) →
    ∀ (F : MvPolynomial (Fin d) ℝ) (k : ℕ), (∀ i, F.degreeOf i ≤ k) →
      (k : ℝ) ≤ (2 : ℝ) ^ (-((d : ℝ) + 1)) * δ * ((2 * q + 1 : ℕ) : ℝ) →
    ∀ M : ℝ, (∀ x ∈ A, |evalZ F x| ≤ M) →
      ∀ y : Fin d → ℝ, (∀ i, |y i| ≤ 3 * N) →
        |MvPolynomial.eval y F| ≤ (C * N / (δ * ((2 * q + 1 : ℕ) : ℝ))) ^ (d * k) * M

/-- Lemma 4.1 in dimension `0`: `F` is a constant. -/
private lemma remez_zero : RemezBody 0 1 := by
  intro N q hq hqN δ hδ hδ1 A hA hAc F k hF hk M hM y hy
  have hA0 : 0 < A.card := by
    have h : (0 : ℝ) < A.card := lt_of_lt_of_le (by simpa using hδ) hAc
    exact_mod_cast h
  obtain ⟨x, hx⟩ := Finset.card_pos.1 hA0
  have hyx : y = fun i => (x i : ℝ) := Subsingleton.elim _ _
  rw [hyx, zero_mul, pow_zero, one_mul]
  exact hM x hx


private lemma rpow_succ_eq (d : ℕ) :
    (2 : ℝ) ^ (-(((d + 1 : ℕ) : ℝ) + 1)) = (2 : ℝ) ^ (-((d : ℝ) + 1)) / 2 := by
  rw [show -(((d + 1 : ℕ) : ℝ) + 1) = -((d : ℝ) + 1) + (-1) by push_cast; ring,
    Real.rpow_add two_pos, Real.rpow_neg_one]
  ring

private lemma rpow_le_half (d : ℕ) : (2 : ℝ) ^ (-((d : ℝ) + 1)) ≤ 1 / 2 := by
  calc (2 : ℝ) ^ (-((d : ℝ) + 1)) ≤ (2 : ℝ) ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)])
    _ = 1 / 2 := by rw [Real.rpow_neg_one]; norm_num

private lemma cast_cons (x : Pt (d + 1)) :
    (fun i => (x i : ℝ)) = (Fin.cons (x 0 : ℝ) (fun i => (Fin.tail x i : ℝ)) : Fin (d + 1) → ℝ) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [Fin.tail]

/-- Lemma 4.1 in dimension `d + 1` from dimension `d`: at least `(δ/2) n^d` lines in the first
coordinate direction contain at least `δ n / 2` sites of `A`; on each of them the one-dimensional
inequality (BLMS, Corollary 2.2) applies with `ℓ ≥ δ n / 4`; then fix the first coordinate and apply
dimension `d` with density `δ/2`. -/
private lemma remez_succ {C : ℝ} (hC : 0 < C) (ih : RemezBody d C) :
    RemezBody (d + 1) (max (2 * C) 96) := by
  classical
  intro N q hq hqN δ hδ hδ1 A hA hAc F k hF hk M hM y hy
  set n : ℝ := ((2 * q + 1 : ℕ) : ℝ) with hn
  have hn0 : 0 < n := by rw [hn]; positivity
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hN0 : 0 ≤ N := by linarith
  -- `M ≥ 0`, since `A` is nonempty
  have hA0 : 0 < A.card := by
    have h : (0 : ℝ) < A.card := lt_of_lt_of_le (by positivity) hAc
    exact_mod_cast h
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.1 hA0
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x₀ hx₀)
  -- `k ≤ 2^{-d-1} (δ/2) n` and `k ≤ δ n / 4`
  rw [rpow_succ_eq] at hk
  have hk' : (k : ℝ) ≤ (2 : ℝ) ^ (-((d : ℝ) + 1)) * (δ / 2) * n := by
    calc (k : ℝ) ≤ (2 : ℝ) ^ (-((d : ℝ) + 1)) / 2 * δ * n := hk
      _ = _ := by ring
  have hk4 : (k : ℝ) ≤ δ * n / 4 := by
    have h := rpow_le_half d
    have : (2 : ℝ) ^ (-((d : ℝ) + 1)) * (δ / 2) * n ≤ 1 / 2 * (δ / 2) * n := by gcongr
    linarith
  -- the lines `{(t, z)}` in the first coordinate direction, `z ∈ Q_q^d`
  set fib : Pt d → Finset (Pt (d + 1)) := fun z => A.filter fun x => Fin.tail x = z with hfib
  have htail : ∀ x ∈ A, Fin.tail x ∈ cube d q := by
    intro x hx
    have h := mem_cube_iff.1 (hA hx)
    exact mem_cube_iff.2 fun i => h i.succ
  have hsum : A.card = ∑ z ∈ cube d q, (fib z).card :=
    Finset.card_eq_sum_card_fiberwise htail
  have hinj : ∀ z, Set.InjOn (fun x : Pt (d + 1) => x 0) (fib z) := by
    intro z x hx x' hx' h
    have h1 := (Finset.mem_filter.1 hx).2
    have h2 := (Finset.mem_filter.1 hx').2
    rw [← Fin.cons_self_tail x, ← Fin.cons_self_tail x', h1, h2]
    simp only at h
    rw [h]
  have hfib_le : ∀ z, ((fib z).card : ℝ) ≤ n := by
    intro z
    have hsub : (fib z).image (fun x : Pt (d + 1) => x 0) ⊆ Finset.Icc (-(q : ℤ)) q := by
      intro t ht
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ht
      exact Finset.mem_Icc.2 (mem_cube_iff.1 (hA (Finset.mem_filter.1 hx).1) 0)
    have h := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn (hinj z), Int.card_Icc] at h
    have : ((q : ℤ) + 1 - -(q : ℤ)).toNat = 2 * q + 1 := by omega
    rw [this] at h
    rw [hn]
    exact_mod_cast h
  -- at least `(δ/2) n^d` lines contain at least `δ n / 2` sites of `A`
  set G := (cube d q).filter fun z => δ * n / 2 ≤ ((fib z).card : ℝ) with hG
  have hGcard : δ / 2 * n ^ d ≤ (G.card : ℝ) := by
    have h1 : (A.card : ℝ) = ∑ z ∈ G, ((fib z).card : ℝ) +
        ∑ z ∈ (cube d q).filter (fun z => ¬ δ * n / 2 ≤ ((fib z).card : ℝ)),
          ((fib z).card : ℝ) := by
      rw [hsum, Nat.cast_sum, Finset.sum_filter_add_sum_filter_not]
    have h2 : ∑ z ∈ G, ((fib z).card : ℝ) ≤ G.card * n := by
      calc ∑ z ∈ G, ((fib z).card : ℝ) ≤ ∑ z ∈ G, n := Finset.sum_le_sum fun z _ => hfib_le z
        _ = G.card * n := by rw [Finset.sum_const, nsmul_eq_mul]
    have h3 : ∑ z ∈ (cube d q).filter (fun z => ¬ δ * n / 2 ≤ ((fib z).card : ℝ)),
        ((fib z).card : ℝ) ≤ n ^ d * (δ * n / 2) := by
      calc _ ≤ ∑ z ∈ (cube d q).filter (fun z => ¬ δ * n / 2 ≤ ((fib z).card : ℝ)),
              δ * n / 2 :=
            Finset.sum_le_sum fun z hz => (not_le.1 (Finset.mem_filter.1 hz).2).le
        _ = ((cube d q).filter (fun z => ¬ δ * n / 2 ≤ ((fib z).card : ℝ))).card *
              (δ * n / 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((cube d q).card : ℝ) * (δ * n / 2) := by
            gcongr
            exact Finset.filter_subset _ _
        _ = n ^ d * (δ * n / 2) := by rw [card_cube]
    have h4 : δ * n ^ (d + 1) ≤ A.card := hAc
    rw [pow_succ] at h4
    have : δ / 2 * n ^ d * n ≤ G.card * n := by nlinarith
    exact le_of_mul_le_mul_right this hn0
  -- on each of these lines, the one-dimensional inequality with `ℓ ≥ δ n / 4`
  set M' := (96 * N / (δ * n)) ^ k * M with hM'
  have hline : ∀ z ∈ G, ∀ s : ℝ, |s| ≤ 3 * N →
      |MvPolynomial.eval (Fin.cons s (fun i => (z i : ℝ)) : Fin (d + 1) → ℝ) F| ≤ M' := by
    intro z hz s hs
    have hzc : δ * n / 2 ≤ ((fib z).card : ℝ) := (Finset.mem_filter.1 hz).2
    obtain ⟨hdeg, heval⟩ := line_poly F (fun i => (z i : ℝ))
    set g := (MvPolynomial.finSuccEquiv ℝ d F).map (MvPolynomial.eval fun i => (z i : ℝ))
    set T := (fib z).image (fun x : Pt (d + 1) => x 0) with hT
    have hTcard : T.card = (fib z).card := Finset.card_image_of_injOn (hinj z)
    have hkT : k < T.card := by
      have : (k : ℝ) < T.card := by rw [hTcard]; nlinarith
      exact_mod_cast this
    set ℓ := T.card - k with hℓ
    have hℓ1 : 1 ≤ ℓ := by omega
    have hℓR : δ * n / 4 ≤ (ℓ : ℝ) := by
      rw [hℓ, Nat.cast_sub hkT.le, hTcard]
      linarith
    have hR := remez_discrete g (hdeg.trans (hF 0)) hℓ1 (a := -(3 * N)) (b := 3 * N) (M := M) T
      (by omega)
      (fun t ht => by
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ht
        have h := mem_cube_iff.1 (hA (Finset.mem_filter.1 hx).1) 0
        have h1 : (-(q : ℝ)) ≤ (x 0 : ℝ) := by exact_mod_cast h.1
        have h2 : (x 0 : ℝ) ≤ q := by exact_mod_cast h.2
        exact ⟨by linarith, by linarith⟩)
      (fun t ht => by
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ht
        have hx' := Finset.mem_filter.1 hx
        rw [heval]
        have e : (Fin.cons ((x 0 : ℤ) : ℝ) (fun i => (z i : ℝ)) : Fin (d + 1) → ℝ) =
            fun i => (x i : ℝ) := by
          rw [cast_cons x, hx'.2]
        rw [e]
        exact hM x hx'.1)
      s (abs_le.1 hs)
    have hℓ0 : (0 : ℝ) < ℓ := by exact_mod_cast hℓ1
    rw [← heval]
    refine hR.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (div_nonneg (by linarith) hℓ0.le) ?_ k) hM0)
    calc 4 * (3 * N - -(3 * N)) / (ℓ : ℝ) ≤ 4 * (3 * N - -(3 * N)) / (δ * n / 4) :=
          div_le_div_of_nonneg_left (by linarith) (by positivity) hℓR
      _ = 96 * N / (δ * n) := by field_simp; ring
  -- fix the first coordinate and apply the lemma in dimension `d` with density `δ/2`
  obtain ⟨hGsdeg, hGseval⟩ := slice_poly F (y 0)
  have h := ih N q hq hqN (δ / 2) (by positivity) (by linarith) G (Finset.filter_subset _ _)
    hGcard _ k (fun i => (hGsdeg i).trans (hF i.succ)) hk' M'
    (fun z hz => by
      rw [evalZ, hGseval]
      exact hline z hz (y 0) (hy 0))
    (Fin.tail y) (fun i => hy i.succ)
  rw [hGseval, Fin.cons_self_tail] at h
  refine h.trans ?_
  set X := max (2 * C) 96 * N / (δ * n) with hX
  have hND : 0 ≤ N / (δ * n) := by positivity
  have ha : C * N / (δ / 2 * n) ≤ X := by
    have e : C * N / (δ / 2 * n) = 2 * C * (N / (δ * n)) := by field_simp
    rw [e, hX, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hND
  have hb : 96 * N / (δ * n) ≤ X := by
    rw [hX, mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hND
  rw [hM', show (d + 1) * k = d * k + k by ring, pow_add, mul_assoc]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) ha _)
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hb _) hM0)
    (by positivity) (by positivity)

private lemma remez_all (d : ℕ) : ∃ C : ℝ, 0 < C ∧ RemezBody d C := by
  induction d with
  | zero => exact ⟨1, one_pos, remez_zero⟩
  | succ d ih =>
    obtain ⟨C, hC, h⟩ := ih
    exact ⟨max (2 * C) 96, lt_of_lt_of_le (by positivity) (le_max_left _ _), remez_succ hC h⟩

end GrowthAux

open GrowthAux

/-- **Lemma 4.1.** Let `q` be a positive integer with `q ≤ N`, and put `n = 2q + 1`. Let `A ⊂ Q_q`
contain at least `δ n^d` sites, where `0 < δ ≤ 1`. Let `F` be a real polynomial of degree at most `k`
in each variable, where `k` is a nonnegative integer. If `k ≤ 2^{-d-1} δ n`, then
`max_{[-3N, 3N]^d} |F| ≤ (C_d N/(δ n))^{dk} max_A |F|`. (`max_A |F|` is written as any bound `M` for
`|F|` on `A`.) -/
theorem lemma_4_1 (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℝ) (q : ℕ), 1 ≤ q → (q : ℝ) ≤ N → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∀ A : Finset (Pt d), A ⊆ cube d q → δ * ((2 * q + 1 : ℕ) : ℝ) ^ d ≤ (A.card : ℝ) →
      ∀ (F : MvPolynomial (Fin d) ℝ) (k : ℕ), (∀ i, F.degreeOf i ≤ k) →
        (k : ℝ) ≤ (2 : ℝ) ^ (-((d : ℝ) + 1)) * δ * ((2 * q + 1 : ℕ) : ℝ) →
      ∀ M : ℝ, (∀ x ∈ A, |evalZ F x| ≤ M) →
        ∀ y : Fin d → ℝ, (∀ i, |y i| ≤ 3 * N) →
          |MvPolynomial.eval y F| ≤ (C * N / (δ * ((2 * q + 1 : ℕ) : ℝ))) ^ (d * k) * M := by
  have _ := hd  -- the statement holds in every dimension
  exact remez_all d

/-- **(4.1).** With `q = ⌊ρN⌋`, `n = 2q + 1`, `m = ⌊pq⌋`, `δ = p/16` and
`B = max {2, (C_d/(δρ))^d}`, there is `γ = γ(d, p) > 0` such that `k = ⌊γ m⌋` satisfies
`dk ≤ m/4`, `k ≤ 2^{-d-1} δ n` and `B^k ≤ 2^{m/4}` ("possible since `m ≤ pn/2`"). -/
theorem eq_4_1 (hd : 1 ≤ d) {C ρ p : ℝ} (hC : 0 < C) (hρ : 0 < ρ) (hp : 0 < p) (hp1 : p ≤ 1) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ N : ℝ, 0 ≤ N →
      ((d * ⌊γ * (⌊p * (⌊ρ * N⌋₊ : ℝ)⌋₊ : ℝ)⌋₊ : ℕ) : ℝ) ≤ (⌊p * (⌊ρ * N⌋₊ : ℝ)⌋₊ : ℝ) / 4 ∧
      ((⌊γ * (⌊p * (⌊ρ * N⌋₊ : ℝ)⌋₊ : ℝ)⌋₊ : ℕ) : ℝ) ≤
        (2 : ℝ) ^ (-((d : ℝ) + 1)) * (p / 16) * ((2 * ⌊ρ * N⌋₊ + 1 : ℕ) : ℝ) ∧
      (max 2 ((C / (p / 16 * ρ)) ^ d)) ^ ⌊γ * (⌊p * (⌊ρ * N⌋₊ : ℝ)⌋₊ : ℝ)⌋₊ ≤
        (2 : ℝ) ^ ((⌊p * (⌊ρ * N⌋₊ : ℝ)⌋₊ : ℝ) / 4) := by
  -- (4.1) does not need `C > 0`, `ρ > 0` or `p ≤ 1`
  have _ := hC
  have _ := hρ
  have _ := hp1
  set B := max 2 ((C / (p / 16 * ρ)) ^ d) with hB
  have hB2 : 2 ≤ B := le_max_left _ _
  have hlogB : 0 < Real.log B := Real.log_pos (by linarith)
  set c := (2 : ℝ) ^ (-((d : ℝ) + 1)) with hc
  have hc0 : 0 < c := by positivity
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set γ := min (1 / (4 * (d : ℝ))) (min (c / 8) (Real.log 2 / (4 * Real.log B))) with hγ
  have hγ0 : 0 < γ := lt_min (by positivity)
    (lt_min (by positivity) (div_pos (Real.log_pos one_lt_two) (by positivity)))
  refine ⟨γ, hγ0, fun N hN => ?_⟩
  set q := ⌊ρ * N⌋₊
  set m := ⌊p * (q : ℝ)⌋₊
  set k := ⌊γ * (m : ℝ)⌋₊
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have hkγ : (k : ℝ) ≤ γ * m := Nat.floor_le (by positivity)
  have hmpq : (m : ℝ) ≤ p * q := Nat.floor_le (by positivity)
  refine ⟨?_, ?_, ?_⟩
  · -- `dk ≤ dγm ≤ m/4`
    have h1 : γ ≤ 1 / (4 * (d : ℝ)) := min_le_left _ _
    push_cast
    calc (d : ℝ) * k ≤ d * (γ * m) := by gcongr
      _ ≤ d * (1 / (4 * d) * m) := by gcongr
      _ = m / 4 := by field_simp
  · -- `k ≤ γm ≤ (c/8) pq ≤ c (p/16) n`, since `m ≤ pq ≤ pn/2`
    have h1 : γ ≤ c / 8 := (min_le_right _ _).trans (min_le_left _ _)
    push_cast
    calc (k : ℝ) ≤ γ * m := hkγ
      _ ≤ c / 8 * (p * q) := mul_le_mul h1 hmpq hm0 (by positivity)
      _ ≤ c * (p / 16) * (2 * q + 1) := by nlinarith
  · -- `B^k ≤ B^{γm} ≤ 2^{m/4}`
    have hγB : γ * Real.log B ≤ Real.log 2 / 4 := by
      have h1 : γ ≤ Real.log 2 / (4 * Real.log B) := (min_le_right _ _).trans (min_le_right _ _)
      calc γ * Real.log B ≤ Real.log 2 / (4 * Real.log B) * Real.log B := by gcongr
        _ = Real.log 2 / 4 := by field_simp
    rw [← Real.rpow_natCast]
    calc B ^ (k : ℝ) ≤ B ^ (γ * m) := Real.rpow_le_rpow_of_exponent_le (by linarith) hkγ
      _ = Real.exp (Real.log B * (γ * m)) := Real.rpow_def_of_pos (by linarith) _
      _ ≤ Real.exp (Real.log 2 * (m / 4)) := by
          apply Real.exp_le_exp.2
          nlinarith
      _ = 2 ^ ((m : ℝ) / 4) := (Real.rpow_def_of_pos two_pos _).symm

namespace GrowthAux

/-- The polynomial `Σ_e c_e x^e` of `StationaryHarmonic.Mask.exists_coeff`, as an `MvPolynomial`
(as in `LSA/Mask`). -/
private lemma exists_mvPoly_of_coeff {k : ℕ} (c : (Fin d → Fin (k + 1)) → ℝ) (hc : c ≠ 0) :
    ∃ P : MvPolynomial (Fin d) ℝ, (∀ i, P.degreeOf i ≤ k) ∧
      (∀ x : Pt d, MvPolynomial.eval (fun i => (x i : ℝ)) P = Mask.poly c x) ∧ P ≠ 0 := by
  classical
  obtain ⟨e₀, he₀⟩ := Function.ne_iff.1 hc
  let toF : (Fin d → Fin (k + 1)) → (Fin d →₀ ℕ) :=
    fun e => Finsupp.equivFunOnFinite.symm (fun i => (e i : ℕ))
  have htoF : Function.Injective toF := by
    intro e e' h
    have h' := congrArg Finsupp.equivFunOnFinite h
    simp only [toF, Equiv.apply_symm_apply] at h'
    funext i
    exact Fin.ext (congr_fun h' i)
  let P : MvPolynomial (Fin d) ℝ := ∑ e, MvPolynomial.monomial (toF e) (c e)
  have hcoeff : ∀ m, P.coeff m = ∑ e, if toF e = m then c e else 0 := by
    intro m
    simp only [P, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  have hcoeff₀ : P.coeff (toF e₀) = c e₀ := by
    rw [hcoeff, Finset.sum_eq_single e₀]
    · simp
    · intro b _ hb; simp [htoF.ne hb]
    · simp
  refine ⟨P, fun i => ?_, fun x => ?_, fun hP => he₀ ?_⟩
  · refine MvPolynomial.degreeOf_le_iff.2 fun m hm => ?_
    rw [MvPolynomial.mem_support_iff, hcoeff] at hm
    obtain ⟨e, _, he⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
    have hem : toF e = m := by by_contra h; simp [h] at he
    rw [← hem]
    simpa [toF] using Nat.lt_succ_iff.1 (e i).isLt
  · simp only [P, map_sum, MvPolynomial.eval_monomial, Mask.poly, Mask.mono]
    apply Finset.sum_congr rfl
    intro e _
    rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
    simp [toF]
  · rw [← hcoeff₀, hP, MvPolynomial.coeff_zero]; rfl

end GrowthAux

/-- Proof of Theorem 1.2: if `|E| < (k + 1)^d`, there is a nonzero real polynomial `F` of degree at
most `k` in each variable that vanishes on `E`, normalized to have maximum modulus one on
`[-3N, 3N]^d`. -/
theorem vanishing_poly (N : ℝ) (hN : 0 < N) (k : ℕ) (E : Finset (Pt d))
    (hE : E.card < (k + 1) ^ d) :
    ∃ F : MvPolynomial (Fin d) ℝ, (∀ i, F.degreeOf i ≤ k) ∧ (∀ x ∈ E, evalZ F x = 0) ∧
      (∀ y : Fin d → ℝ, (∀ i, |y i| ≤ 3 * N) → |MvPolynomial.eval y F| ≤ 1) ∧
      ∃ y : Fin d → ℝ, (∀ i, |y i| ≤ 3 * N) ∧ |MvPolynomial.eval y F| = 1 := by
  classical
  -- vanishing on `E` imposes fewer than `(k + 1)^d` linear conditions
  obtain ⟨c, hc0, hcE⟩ := Mask.exists_coeff E hE
  obtain ⟨P, hPdeg, hPeval, hP0⟩ := exists_mvPoly_of_coeff c hc0
  set K := Set.pi Set.univ (fun _ : Fin d => Set.Icc (-(3 * N)) (3 * N)) with hKdef
  have hmemK : ∀ y : Fin d → ℝ, y ∈ K ↔ ∀ i, |y i| ≤ 3 * N := by
    intro y
    simp only [hKdef, Set.mem_univ_pi, Set.mem_Icc, abs_le]
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  have hKne : K.Nonempty := ⟨0, (hmemK 0).2 fun i => by simp only [Pi.zero_apply, abs_zero]; linarith⟩
  -- `P` does not vanish on the cube: it would vanish on a grid of `k + 1` points per coordinate
  obtain ⟨y₀, hy₀K, hy₀⟩ : ∃ y ∈ K, MvPolynomial.eval y P ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hP0
    have hk1 : (0 : ℝ) < k + 1 := by positivity
    have hinj : Function.Injective fun j : ℕ => (j : ℝ) * N / (k + 1) := by
      intro a b h
      simp only at h
      rw [div_left_inj' hk1.ne', mul_left_inj' hN.ne'] at h
      exact_mod_cast h
    apply MvPolynomial.eq_zero_of_eval_zero_at_prod_finset P
      (fun _ => (Finset.range (k + 1)).image fun j : ℕ => (j : ℝ) * N / (k + 1))
    · intro i
      rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
      exact Nat.lt_succ_of_le (hPdeg i)
    · intro x hx
      apply hall
      rw [hmemK]
      intro i
      obtain ⟨j, hj, hjx⟩ := Finset.mem_image.1 (hx i)
      rw [← hjx]
      have hj' : (j : ℝ) < k + 1 := by exact_mod_cast Finset.mem_range.1 hj
      have h0 : 0 ≤ (j : ℝ) * N / (k + 1) := by positivity
      have h1 : (j : ℝ) * N / (k + 1) ≤ N := by
        rw [div_le_iff₀ hk1]; nlinarith
      rw [abs_of_nonneg h0]
      linarith
  -- normalize by the maximum of `|P|` on the compact cube
  obtain ⟨y, hyK, hymax⟩ := hK.exists_isMaxOn hKne
    (continuous_abs.comp (MvPolynomial.continuous_eval P)).continuousOn
  have hymax' := isMaxOn_iff.1 hymax
  set M := |MvPolynomial.eval y P| with hMdef
  have hM : 0 < M := lt_of_lt_of_le (abs_pos.2 hy₀) (hymax' y₀ hy₀K)
  refine ⟨MvPolynomial.C M⁻¹ * P, fun i => (MvPolynomial.degreeOf_C_mul_le P i _).trans (hPdeg i),
    ?_, ?_, y, (hmemK y).1 hyK, ?_⟩
  · intro x hx
    rw [evalZ, map_mul, hPeval, hcE x hx, mul_zero]
  · intro z hz
    rw [map_mul, MvPolynomial.eval_C, abs_mul, abs_inv, abs_of_pos hM]
    exact (inv_mul_le_one₀ hM).2 (hymax' z ((hmemK z).2 hz))
  · rw [map_mul, MvPolynomial.eval_C, abs_mul, abs_inv, abs_of_pos hM, ← hMdef]
    exact inv_mul_cancel₀ hM.ne'

/-- Proof of Theorem 1.2: with `C` from Lemma 4.1 and `q ≥ 1`, `q ≤ N`, `n = 2q + 1`, `0 < δ ≤ 1`,
`k ≤ 2^{-d-1} δ n`, `B ≥ (C/(δρ))^d` and `n ≥ ρN`, if `F` has degree at most `k` in each variable and
maximum modulus one on `[-3N, 3N]^d`, then fewer than `δ n^d` sites of `Q_q` satisfy
`|F| ≤ (2B^k)^{-1}` ("otherwise Lemma 4.1 and `n ≥ ρN` would give `max |F| ≤ 1/2`"). -/
theorem few_small_F (hd : 1 ≤ d) {C : ℝ} (hC : 0 < C)
    (hRemez : ∀ (N : ℝ) (q : ℕ), 1 ≤ q → (q : ℝ) ≤ N → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∀ A : Finset (Pt d), A ⊆ cube d q → δ * ((2 * q + 1 : ℕ) : ℝ) ^ d ≤ (A.card : ℝ) →
      ∀ (F : MvPolynomial (Fin d) ℝ) (k : ℕ), (∀ i, F.degreeOf i ≤ k) →
        (k : ℝ) ≤ (2 : ℝ) ^ (-((d : ℝ) + 1)) * δ * ((2 * q + 1 : ℕ) : ℝ) →
      ∀ M : ℝ, (∀ x ∈ A, |evalZ F x| ≤ M) →
        ∀ y : Fin d → ℝ, (∀ i, |y i| ≤ 3 * N) →
          |MvPolynomial.eval y F| ≤ (C * N / (δ * ((2 * q + 1 : ℕ) : ℝ))) ^ (d * k) * M)
    {N ρ δ B : ℝ} {q k : ℕ} (hq : 1 ≤ q) (hqN : (q : ℝ) ≤ N) (hρ : 0 < ρ)
    (hnρ : ρ * N ≤ ((2 * q + 1 : ℕ) : ℝ)) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hk : (k : ℝ) ≤ (2 : ℝ) ^ (-((d : ℝ) + 1)) * δ * ((2 * q + 1 : ℕ) : ℝ))
    (hB : (C / (δ * ρ)) ^ d ≤ B) (hB2 : 2 ≤ B)
    (F : MvPolynomial (Fin d) ℝ) (hF : ∀ i, F.degreeOf i ≤ k)
    (hmax : ∃ y : Fin d → ℝ, (∀ i, |y i| ≤ 3 * N) ∧ |MvPolynomial.eval y F| = 1) :
    (((cube d q).filter fun x => |evalZ F x| ≤ (2 * B ^ k)⁻¹).card : ℝ) <
      δ * ((2 * q + 1 : ℕ) : ℝ) ^ d := by
  have _ := hd  -- `d ≥ 1` is not needed here
  -- otherwise Lemma 4.1 and `n ≥ ρN` would give `max_{[-3N, 3N]^d} |F| ≤ 1/2`
  by_contra hcon
  push Not at hcon
  obtain ⟨y, hy, hFy⟩ := hmax
  set n : ℝ := ((2 * q + 1 : ℕ) : ℝ) with hn
  have hn0 : 0 < n := by rw [hn]; positivity
  have hN0 : 0 < N := lt_of_lt_of_le (by exact_mod_cast hq) hqN
  have h := hRemez N q hq hqN δ hδ hδ1 _ (Finset.filter_subset _ _) hcon F k hF hk _
    (fun x hx => (Finset.mem_filter.1 hx).2) y hy
  rw [hFy] at h
  have h1 : C * N / (δ * n) ≤ C / (δ * ρ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : C * δ * (ρ * N) ≤ C * δ * n := mul_le_mul_of_nonneg_left hnρ (by positivity)
    nlinarith
  have h2 : (C * N / (δ * n)) ^ (d * k) ≤ B ^ k := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) ((pow_le_pow_left₀ (by positivity) h1 d).trans hB) k
  have hBk : 0 < B ^ k := pow_pos (by linarith) k
  have h3 : (C * N / (δ * n)) ^ (d * k) * (2 * B ^ k)⁻¹ ≤ B ^ k * (2 * B ^ k)⁻¹ :=
    mul_le_mul_of_nonneg_right h2 (by positivity)
  have h4 : B ^ k * (2 * B ^ k)⁻¹ = 1 / 2 := by field_simp
  linarith

namespace GrowthAux

private lemma cube_mono {a b : ℕ} (h : a ≤ b) : cube d a ⊆ cube d b := by
  intro x hx
  rw [mem_cube_iff] at hx ⊢
  intro i
  have := hx i
  constructor <;> omega

/-- The number of edges `{x, x + e_j} ⊂ Q_n`. -/
private lemma card_edgesIn (j : Fin d) (n : ℕ) :
    ((edgesIn (cube d n) j).card : ℝ) = 2 * (n : ℝ) * (2 * (n : ℝ) + 1) ^ (d - 1) := by
  have e : edgesIn (cube d n) j =
      Fintype.piFinset fun i =>
        if i = j then Finset.Icc (-(n : ℤ)) (n - 1) else Finset.Icc (-(n : ℤ)) n := by
    ext x
    simp only [edgesIn, cube, Finset.mem_filter, Fintype.mem_piFinset, ← forall_and]
    refine forall_congr' fun i => ?_
    by_cases hi : i = j
    · subst hi
      simp only [Pi.add_apply, unitVec, Pi.single_eq_same, if_true, Finset.mem_Icc]
      omega
    · simp only [Pi.add_apply, unitVec, Pi.single_eq_of_ne hi, add_zero, if_neg hi, and_self]
  rw [e, Fintype.card_piFinset, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), if_pos rfl]
  have h2 : ∀ i ∈ (Finset.univ : Finset (Fin d)).erase j,
      (if i = j then Finset.Icc (-(n : ℤ)) (n - 1) else Finset.Icc (-(n : ℤ)) n).card =
        2 * n + 1 := by
    intro i hi
    rw [if_neg (Finset.ne_of_mem_erase hi), Int.card_Icc]
    omega
  rw [Finset.prod_congr rfl h2, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j),
    Finset.card_univ, Fintype.card_fin, Int.card_Icc]
  have : ((n : ℤ) - 1 + 1 - -(n : ℤ)).toNat = 2 * n := by omega
  rw [this]
  push_cast
  ring

/-- A real polynomial of total degree at most `m` is, on `ℤ^d`, a polynomial function of total
degree at most `m`. -/
private lemma isPolyDeg_total {m : ℕ} (P : MvPolynomial (Fin d) ℝ) (hP : P.totalDegree ≤ m) :
    IsPolyDeg m (evalZ P) := by
  have h : evalZ P = fun x : Pt d => ∑ e ∈ P.support, P.coeff e * ∏ i, ((x i : ℤ) : ℝ) ^ e i := by
    funext x
    exact MvPolynomial.eval_eq' _ P
  rw [h]
  refine Mask.isPolyDeg_sum _ fun e he => Mask.isPolyDeg_const_mul _ ?_
  refine IsPolyDeg.mono (Mask.isPolyDeg_monomial fun i => e i) ?_
  calc ∑ i, e i = e.sum fun _ n => n := (Finsupp.sum_fintype e (fun _ n => n) (fun _ => rfl)).symm
    _ ≤ P.totalDegree := MvPolynomial.le_totalDegree he
    _ ≤ m := hP

private lemma linfNorm_le {Q : Finset (Pt d)} {f : Pt d → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ x ∈ Q, |f x| ≤ B) : linfNorm Q f ≤ B := by
  unfold linfNorm
  have : (Q.sup fun x => ‖f x‖₊) ≤ (⟨B, hB⟩ : NNReal) := Finset.sup_le fun x hx => by
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs]
    exact h x hx
  exact_mod_cast this

private lemma update_add_one (j : Fin d) (x : Pt d) :
    Function.update x j (x j + 1) = x + unitVec j := by
  ext i
  by_cases hi : i = j
  · subst hi; simp [unitVec]
  · simp [unitVec, hi]

/-- The edges `{x, x + e_j} ⊂ Q_q` of `C` with `|g| ≤ τ` at an endpoint number at most twice the
sites of `Q_q` with `|g| ≤ τ` ("each site belongs to at most two edges in direction `e_j`"; as in
`LSA/Core`). -/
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

/-- The edges of `Q_n` in direction `e_j` at which a polynomial function `J` of degree at most `D`
changes sign strictly number at most `D` on each of the `n^{d-1}` lines in direction `e_j`
(`LSA.card_sign_changes_le`: "more roots than its degree"; as in `LSA/Core`). -/
private lemma card_good_le (j : Fin d) (n D : ℕ) {J : Pt d → ℝ} (hJ : IsPolyDeg D J)
    (G : Finset (Pt d)) (hG : ∀ x ∈ G, x ∈ cube d n ∧ J x * J (x + unitVec j) < 0) :
    G.card ≤ D * (2 * n + 1) ^ (d - 1) := by
  have hmaps : ∀ x ∈ G, Function.update x j 0 ∈ (cube d n).filter (fun y => y j = 0) := by
    intro x hx
    refine Finset.mem_filter.mpr ⟨?_, by simp⟩
    have h := (hG x hx).1
    rw [mem_cube_iff] at h ⊢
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
  apply card_sign_changes_le hJ b j
  intro t ht
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
  have hxG := (Finset.mem_filter.mp hx).1
  have hb := (Finset.mem_filter.mp hx).2
  have h := (hG x hxG).2
  rw [← hb, Function.update_idem, Function.update_idem, Function.update_eq_self,
    update_add_one]
  exact h

/-- A site of `Q_{⌊3N⌋}` lies in the real box `[-3N, 3N]^d`. -/
private lemma cast_mem_box {N : ℝ} (hN : 0 ≤ N) {x : Pt d} (hx : x ∈ cube d ⌊3 * N⌋₊) :
    ∀ i, |((x i : ℤ) : ℝ)| ≤ 3 * N := by
  intro i
  have h := mem_cube_iff.1 hx i
  have h3 : ((⌊3 * N⌋₊ : ℕ) : ℝ) ≤ 3 * N := Nat.floor_le (by positivity)
  have h1 : (-((⌊3 * N⌋₊ : ℕ) : ℤ) : ℝ) ≤ ((x i : ℤ) : ℝ) := by exact_mod_cast h.1
  have h2 : ((x i : ℤ) : ℝ) ≤ (((⌊3 * N⌋₊ : ℕ) : ℤ) : ℝ) := by exact_mod_cast h.2
  push_cast at h1 h2
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-- Proof of Theorem 1.2, the parameters: if `pρN ≥ 4s + 10` (with `p ≤ 1`, `ρ ≤ 1/4`, `s ≥ 1`),
then `N > 0`, `q = ⌊ρN⌋ ≥ 1`, `q ≤ N`, `n = 2q + 1 ≥ ρN`, and `m = ⌊pq⌋` satisfies
`pρN/2 ≤ m ≤ ρN` and `m ≥ 2s + 5`. -/
private lemma params {p ρ N s : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hρ : 0 < ρ) (hρ4 : ρ ≤ 1 / 4)
    (hs1 : 1 ≤ s) (h : 4 * s + 10 ≤ p * ρ * N) :
    0 < N ∧ 1 ≤ ⌊ρ * N⌋₊ ∧ (⌊ρ * N⌋₊ : ℝ) ≤ N ∧ ρ * N ≤ ((2 * ⌊ρ * N⌋₊ + 1 : ℕ) : ℝ) ∧
      p * ρ * N / 2 ≤ (⌊p * (⌊ρ * N⌋₊ : ℝ)⌋₊ : ℝ) ∧ (⌊p * (⌊ρ * N⌋₊ : ℝ)⌋₊ : ℝ) ≤ ρ * N ∧
      2 * s + 5 ≤ (⌊p * (⌊ρ * N⌋₊ : ℝ)⌋₊ : ℝ) := by
  have hpρ : 0 < p * ρ := mul_pos hp hρ
  have hN0 : 0 < N := by
    by_contra hN
    push Not at hN
    have := mul_nonpos_of_nonneg_of_nonpos hpρ.le hN
    linarith
  have hρN0 : 0 < ρ * N := mul_pos hρ hN0
  have hpρN : p * ρ * N ≤ ρ * N := by
    have := mul_le_mul_of_nonneg_right hp1 hρN0.le
    rw [one_mul, ← mul_assoc] at this
    exact this
  have hρN : ρ * N ≤ N := by
    have := mul_le_mul_of_nonneg_right hρ4 hN0.le
    linarith
  set q := ⌊ρ * N⌋₊ with hq
  have hq1 : (q : ℝ) ≤ ρ * N := Nat.floor_le hρN0.le
  have hq2 : ρ * N < q + 1 := Nat.lt_floor_add_one _
  have hq1' : 1 ≤ q := by
    have : (1 : ℝ) ≤ q := by linarith
    exact_mod_cast this
  set m := ⌊p * (q : ℝ)⌋₊ with hm
  have hm1 : (m : ℝ) ≤ p * q := Nat.floor_le (by positivity)
  have hm2 : p * q < m + 1 := Nat.lt_floor_add_one _
  have hpq : p * (ρ * N - 1) < p * q := mul_lt_mul_of_pos_left (by linarith) hp
  have hpq' : p * q ≤ q := by
    have := mul_le_mul_of_nonneg_right hp1 (Nat.cast_nonneg q : (0 : ℝ) ≤ q)
    linarith
  refine ⟨hN0, hq1', by linarith, by push_cast; linarith, ?_, by linarith, ?_⟩
  · have : p * (ρ * N - 1) = p * ρ * N - p := by ring
    linarith
  · have : p * (ρ * N - 1) = p * ρ * N - p := by ring
    linarith

/-- `e^{bpN} ≤ 2^{m/4}` with `b = ρ log 2 / 8`, if `m ≥ pρN/2`. -/
private lemma exp_le_two_rpow {ρ p N : ℝ} {m : ℕ} (h : p * ρ * N / 2 ≤ m) :
    Real.exp (ρ * Real.log 2 / 8 * p * N) ≤ (2 : ℝ) ^ ((m : ℝ) / 4) := by
  rw [Real.rpow_def_of_pos two_pos]
  apply Real.exp_le_exp.2
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have e : ρ * Real.log 2 / 8 * p * N = Real.log 2 * (p * ρ * N / 8) := by ring
  rw [e]
  exact mul_le_mul_of_nonneg_left (by linarith) hl.le

/-- `2^{-m} X ≤ 2^{-3m/4} < (2B^k)^{-1}` if `X ≤ 2^{m/4}`, `B^k ≤ 2^{m/4}` and `m ≥ 3`. -/
private lemma err_lt {m k : ℕ} {B X : ℝ} (hm : 3 ≤ m) (hB : 0 < B)
    (hX : X ≤ (2 : ℝ) ^ ((m : ℝ) / 4)) (hBk : B ^ k ≤ (2 : ℝ) ^ ((m : ℝ) / 4)) :
    (1 / 2 : ℝ) ^ m * X < (2 * B ^ k)⁻¹ := by
  set y := (2 : ℝ) ^ ((m : ℝ) / 4) with hy
  have hy0 : 0 < y := by positivity
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hy4 : (2 : ℝ) ^ m = y ^ 4 := by
    rw [hy, ← Real.rpow_natCast ((2 : ℝ) ^ ((m : ℝ) / 4)) 4, ← Real.rpow_mul two_pos.le,
      ← Real.rpow_natCast]
    congr 1
    push_cast
    ring
  have hy2 : 2 < y ^ 2 := by
    have e : y ^ 2 = (2 : ℝ) ^ ((m : ℝ) / 2) := by
      rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
      congr 1
      push_cast
      ring
    rw [e]
    calc (2 : ℝ) = 2 ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ < 2 ^ ((m : ℝ) / 2) := Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith)
  have hτ : (2 * y)⁻¹ ≤ (2 * B ^ k)⁻¹ := inv_anti₀ (by positivity) (by linarith)
  calc (1 / 2 : ℝ) ^ m * X ≤ (1 / 2) ^ m * y := by gcongr
    _ = (y ^ 3)⁻¹ := by
        rw [one_div_pow, hy4]
        field_simp
    _ < (2 * y)⁻¹ := by
        rw [inv_lt_inv₀ (by positivity) (by positivity)]
        have : y ^ 3 = y * y ^ 2 := by ring
        rw [this]
        nlinarith
    _ ≤ (2 * B ^ k)⁻¹ := hτ

/-- The count at the end of the proof of Theorem 1.2: with `w = n^{d-1}`, the `2q w` edges, a
fraction `p` of which satisfy (1.1), fewer than `(p/16) n w` bad sites, and at most `dk + m` good
edges per line, `dk ≤ m/4` and `m ≤ pq` are incompatible ("some line still has at least
`p(n - 1) - 2δn > 3pq/2` edges satisfying (1.1)" and the degree of `FP` is at most `5m/4`). -/
private lemma count_contra {p q w dk m bad good sp e0 : ℝ} (hp : 0 < p) (hq : 1 ≤ q)
    (hw : 0 < w) (he0 : e0 = 2 * q * w) (hfrac : p * e0 ≤ sp) (hsplit : sp ≤ good + 2 * bad)
    (hgood : good ≤ (dk + m) * w) (hbad : bad < p / 16 * ((2 * q + 1) * w))
    (hdk : dk ≤ m / 4) (hm : m ≤ p * q) : False := by
  rw [he0] at hfrac
  have h1 : (2 * p * q - (dk + m) - p / 8 * (2 * q + 1)) * w < 0 := by linarith
  have hpq : p ≤ p * q := by
    have := mul_le_mul_of_nonneg_left hq hp.le
    linarith
  have h2 : 0 < 2 * p * q - (dk + m) - p / 8 * (2 * q + 1) := by linarith
  linarith [mul_pos h2 hw]

/-- At both ends of an edge, `P` has the sign of `Fu`; so `FP` changes sign where `u` does. -/
private lemma sign_change {a b U U' Pa Pb : ℝ} (h1 : 0 < a * U * Pa) (h2 : 0 < b * U' * Pb)
    (hs : U * U' < 0) : a * Pa * (b * Pb) < 0 := by
  have hpos : 0 < a * Pa * (b * Pb) * (U * U') := by
    have e : a * Pa * (b * Pb) * (U * U') = a * U * Pa * (b * U' * Pb) := by ring
    rw [e]
    exact mul_pos h1 h2
  rcases mul_pos_iff.1 hpos with h | h
  · exact absurd h.2 (not_lt.2 hs.le)
  · exact h.1

/-- If `|a - b| < τ < |a|`, then `b` has the sign of `a`. -/
private lemma mul_pos_of_close {a b τ : ℝ} (h : |a - b| < τ) (ha : τ < |a|) : 0 < a * b := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  rcases le_or_gt 0 a with h0 | h0
  · rw [abs_of_nonneg h0] at ha
    exact mul_pos (by linarith) (by linarith)
  · rw [abs_of_neg h0] at ha
    exact mul_pos_of_neg_of_neg h0 (by linarith)

end GrowthAux

/-- **The proof of Theorem 1.2**, for solutions of `S^s u = 0` (`s ≥ 1`) where `S` satisfies the
conclusion of Lemma 3.1 at `α = 1/2` with some `ρ ≤ 1/4` (Lemma 3.1 for `S = L`, `s = 1`; Section 5
for `S = det H`; Section 1.6, third extension, for `Δ^s` and `S^s`). Here `b = ρ log 2 / 8`, and `κ = (γpρ/14)^d` does
not depend on `s`; only `N₀` does (third extension of Section 1.6: `r = s + dk ≤ m + 1` for `N` large depending on `s`). -/
theorem growth_of_approx (hd : 1 ≤ d) (S : Op d) {ρ N₁ : ℝ} (hρ : 0 < ρ)
    (hρ4 : ρ ≤ 1 / 4) (hA : PolyApprox S (1 / 2) ρ N₁) :
    ∀ p : ℝ, 0 < p → p ≤ 1 → ∃ κ : ℝ, 0 < κ ∧ ∀ s : ℕ, 1 ≤ s → ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
      ∀ u : Pt d → ℝ, (∀ x, (S ^ s).apply u x = 0) → ∀ j : Fin d,
        AtLeastFraction (edgesIn (cube d ⌊ρ * N⌋₊) j) (SignPair u j) p →
        AtLeastFraction (cube d ⌊3 * N⌋₊)
          (fun x => Real.exp (ρ * Real.log 2 / 8 * p * N) < |u x|) κ := by
  classical
  intro p hp hp1
  -- `C_d` of Lemma 4.1, `δ = p/16`, `B = max {2, (C_d/(δρ))^d}` and `γ` of (4.1)
  obtain ⟨C, hC, hRemez⟩ := lemma_4_1 hd
  obtain ⟨γ, hγ, hγprop⟩ := eq_4_1 hd hC hρ hp hp1
  have hB2 : (2 : ℝ) ≤ max 2 ((C / (p / 16 * ρ)) ^ d) := le_max_left _ _
  have hBC : (C / (p / 16 * ρ)) ^ d ≤ max 2 ((C / (p / 16 * ρ)) ^ d) := le_max_right _ _
  refine ⟨(γ * p * ρ / 14) ^ d, by positivity, fun s hs => ?_⟩
  -- `N` large depending on `d`, `p` and `s`: `pρN ≥ 4s + 10`
  refine ⟨max N₁ ((4 * s + 10) / (p * ρ)), fun N hN u hu j hfrac => ?_⟩
  have hNN₁ : N₁ ≤ N := le_of_max_le_left hN
  have hpρN : 4 * (s : ℝ) + 10 ≤ p * ρ * N := by
    have h := le_of_max_le_right hN
    rw [div_le_iff₀ (mul_pos hp hρ)] at h
    linarith
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  obtain ⟨hN0, hq1, hqN, hnρ, hm2, hmρ, hms⟩ := params hp hp1 hρ hρ4 hs1 hpρN
  obtain ⟨hdk, hkn, hBk⟩ := hγprop N hN0.le
  -- `q = ⌊ρN⌋`, `n = 2q + 1`, `m = ⌊pq⌋`, `k = ⌊γm⌋`
  set B := max 2 ((C / (p / 16 * ρ)) ^ d) with hB
  set q := ⌊ρ * N⌋₊ with hq
  set m := ⌊p * (q : ℝ)⌋₊ with hm
  set k := ⌊γ * (m : ℝ)⌋₊ with hk
  push_cast at hdk
  -- `E = {x ∈ Q_{3N} : |u(x)| > e^{bpN}}` has at least `(k + 1)^d` sites
  set E := (cube d ⌊3 * N⌋₊).filter fun x => Real.exp (ρ * Real.log 2 / 8 * p * N) < |u x|
    with hE
  have hEk : (k + 1) ^ d ≤ E.card := by
    by_contra hlt
    push Not at hlt
    -- a nonzero `F` of degree at most `k` in each variable vanishing on `E`, `max |F| = 1`
    obtain ⟨F, hFdeg, hFE, hF1, hFmax⟩ := vanishing_poly N hN0 k E hlt
    have hFzdeg : IsPolyDeg (d * k) (evalZ F) := LSA.isPolyDeg_eval F hFdeg
    -- `Fu` satisfies `|Fu| ≤ e^{bpN}` on `Q_{3N}` and `S^{s+dk}(Fu) = 0` (by (3.1), in the
    -- form for `S^s`)
    have hSv : (S ^ (s + d * k)).apply (evalZ F * u) = 0 :=
      funext (eq_3_1_pow S s (d * k) hu F (Products.totalDegree_le_of_degreeOf_le F hFdeg))
    have hvb : ∀ x ∈ cube d ⌊3 * N⌋₊,
        |(evalZ F * u) x| ≤ Real.exp (ρ * Real.log 2 / 8 * p * N) := by
      intro x hx
      rw [Pi.mul_apply]
      by_cases hxE : x ∈ E
      · rw [hFE x hxE, zero_mul, abs_zero]
        positivity
      · have hux : |u x| ≤ Real.exp (ρ * Real.log 2 / 8 * p * N) := by
          simp only [hE, Finset.mem_filter, not_and, not_lt] at hxE
          exact hxE hx
        have hFx : |evalZ F x| ≤ 1 := hF1 _ (cast_mem_box hN0.le hx)
        rw [abs_mul]
        calc |evalZ F x| * |u x| ≤ 1 * Real.exp (ρ * Real.log 2 / 8 * p * N) :=
              mul_le_mul hFx hux (abs_nonneg _) zero_le_one
          _ = _ := one_mul _
    -- Lemma 3.1 (here `hA`) with `r = s + dk ≤ m + 1`
    have hm1 : 1 ≤ m := by
      have : (1 : ℝ) ≤ m := by linarith
      exact_mod_cast this
    have hm3 : 3 ≤ m := by
      have : (3 : ℝ) ≤ m := by linarith
      exact_mod_cast this
    have hrm : s + d * k ≤ m + 1 := by
      have : ((s + d * k : ℕ) : ℝ) ≤ m + 1 := by push_cast; linarith
      exact_mod_cast this
    obtain ⟨P, hPdeg, hPv⟩ := hA N hNN₁ m (s + d * k) hm1 hmρ (by omega) hrm (evalZ F * u)
      (fun x _ => by rw [hSv]; rfl)
    have hlinf := linfNorm_le (by positivity) hvb
    -- `‖Fu - P‖_{L^∞(Q_q)} ≤ 2^{-m} e^{bpN} ≤ 2^{-3m/4} < (2B^k)^{-1}`
    have herr := err_lt (k := k) hm3 (by linarith : (0 : ℝ) < B) (exp_le_two_rpow hm2) hBk
    have hclose : ∀ x ∈ cube d q, |(evalZ F * u) x - evalZ P x| < (2 * B ^ k)⁻¹ := fun x hx =>
      ((hPv x hx).trans (mul_le_mul_of_nonneg_left hlinf (by positivity))).trans_lt herr
    -- fewer than `δ n^d` sites of `Q_q` satisfy `|F| ≤ (2B^k)^{-1}`
    have hbad := few_small_F hd hC hRemez hq1 hqN hρ hnρ (by positivity : (0 : ℝ) < p / 16)
      (by linarith : p / 16 ≤ 1) hkn hBC hB2 F hFdeg hFmax
    -- discard the edges with an endpoint at one of these sites
    have hSPC : ∀ x ∈ (edgesIn (cube d q) j).filter (SignPair u j),
        x ∈ cube d q ∧ x + unitVec j ∈ cube d q := fun x hx =>
      Finset.mem_filter.1 (Finset.mem_filter.1 hx).1
    have hsplit := card_split_le j q (evalZ F) (2 * B ^ k)⁻¹ _ hSPC
    -- at both ends of the remaining edges, `P` has the sign of `Fu` and `FP` the sign of `u`
    have hG : ∀ x ∈ ((edgesIn (cube d q) j).filter (SignPair u j)).filter
        (fun x => (2 * B ^ k)⁻¹ < |evalZ F x| ∧ (2 * B ^ k)⁻¹ < |evalZ F (x + unitVec j)|),
        x ∈ cube d q ∧
          (evalZ F * evalZ P) x * (evalZ F * evalZ P) (x + unitVec j) < 0 := by
      intro x hx
      obtain ⟨hxSP, hFx, hFx'⟩ := Finset.mem_filter.1 hx
      obtain ⟨hxq, hxq'⟩ := hSPC x hxSP
      obtain ⟨hsign, hu1, hu1'⟩ : SignPair u j x := (Finset.mem_filter.1 hxSP).2
      refine ⟨hxq, ?_⟩
      have hv1 : (2 * B ^ k)⁻¹ < |(evalZ F * u) x| := by
        rw [Pi.mul_apply, abs_mul]
        exact lt_of_lt_of_le hFx (le_mul_of_one_le_right (abs_nonneg _) hu1)
      have hv2 : (2 * B ^ k)⁻¹ < |(evalZ F * u) (x + unitVec j)| := by
        rw [Pi.mul_apply, abs_mul]
        exact lt_of_lt_of_le hFx' (le_mul_of_one_le_right (abs_nonneg _) hu1')
      have h1 := mul_pos_of_close (hclose x hxq) hv1
      have h2 := mul_pos_of_close (hclose _ hxq') hv2
      simp only [Pi.mul_apply] at h1 h2 ⊢
      exact sign_change h1 h2 hsign
    -- on each line, at most `deg(FP) ≤ dk + m` such edges ("more roots than its degree")
    have hgood := card_good_le j q (d * k + m) (hFzdeg.mul (isPolyDeg_total P hPdeg)) _ hG
    -- the count
    have hnd : ((2 * q + 1 : ℕ) : ℝ) ^ d = (2 * q + 1) * (2 * (q : ℝ) + 1) ^ (d - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hd]
      push_cast
      ring
    rw [hnd] at hbad
    have hsplitR := (Nat.cast_le (α := ℝ)).2 hsplit
    have hgoodR := (Nat.cast_le (α := ℝ)).2 hgood
    push_cast at hsplitR hgoodR
    exact count_contra hp (by exact_mod_cast hq1) (by positivity) (card_edgesIn j q) hfrac
      hsplitR hgoodR hbad hdk (Nat.floor_le (by positivity))
  -- `κ |Q_{3N}| ≤ (γpρN/2)^d ≤ (γm)^d < (k + 1)^d ≤ |E|`
  have hQ : ((cube d ⌊3 * N⌋₊).card : ℝ) ≤ (7 * N) ^ d := by
    rw [card_cube]
    apply pow_le_pow_left₀ (by positivity)
    have : ((⌊3 * N⌋₊ : ℕ) : ℝ) ≤ 3 * N := Nat.floor_le (by positivity)
    have hq1R : (1 : ℝ) ≤ q := by exact_mod_cast hq1
    push_cast
    linarith
  have hkγ : γ * m < k + 1 := Nat.lt_floor_add_one _
  have hEk' : ((k : ℝ) + 1) ^ d ≤ E.card := by exact_mod_cast hEk
  have hγm : γ * (p * ρ * N / 2) ≤ (k : ℝ) + 1 := by
    have := mul_le_mul_of_nonneg_left hm2 hγ.le
    linarith
  unfold AtLeastFraction
  calc (γ * p * ρ / 14) ^ d * ((cube d ⌊3 * N⌋₊).card : ℝ)
      ≤ (γ * p * ρ / 14) ^ d * (7 * N) ^ d := by gcongr
    _ = (γ * (p * ρ * N / 2)) ^ d := by rw [← mul_pow]; ring_nf
    _ ≤ ((k : ℝ) + 1) ^ d := pow_le_pow_left₀ (by positivity) hγm d
    _ ≤ E.card := hEk'
    _ = _ := by rw [hE]

namespace GrowthAux

/-- `L = -2dΔ`: a harmonic function satisfies `L u = 0`. -/
private lemma lapOp_apply_eq_zero (hd : 1 ≤ d) {u : Pt d → ℝ}
    (hu : ∀ x, discreteLaplacian u x = 0) (x : Pt d) : ((lapOp d) ^ 1).apply u x = 0 := by
  have h := hu x
  unfold discreteLaplacian at h
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hsum := (mul_eq_zero.1 h).resolve_left (by positivity)
  rw [pow_one, lapOp, Op.apply_sum, Finset.sum_apply]
  simp only [Op.apply_sub, Pi.sub_apply, Op.apply_single, add_zero, one_mul]
  rw [← neg_eq_zero, ← hsum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sub_eq_add_neg x (unitVec j)]
  ring

/-- The conclusion of Lemma 3.1 persists for a smaller `ρ' ≤ ρ` ("take `ρ ≤ 1/4`"). -/
private lemma polyApprox_mono {S : Op d} {α ρ ρ' N₀ : ℝ} (hρρ : ρ' ≤ ρ)
    (h : PolyApprox S α ρ N₀) : PolyApprox S α ρ' (max N₀ 0) := by
  intro N hN m r hm hmρ hr hrm v hv
  have hN0 : 0 ≤ N := le_of_max_le_right hN
  have hle : ρ' * N ≤ ρ * N := mul_le_mul_of_nonneg_right hρρ hN0
  obtain ⟨P, hP, hPv⟩ := h N (le_of_max_le_left hN) m r hm (hmρ.trans hle) hr hrm v hv
  exact ⟨P, hP, fun x hx => hPv x (cube_mono (Nat.floor_mono hle) hx)⟩

end GrowthAux

/-- **Theorem 1.2.** Let `d ≥ 1`. There are `ρ > 0` and `b > 0`, depending only on `d`, such that for
every `p ∈ (0, 1]` there are `κ > 0` and `N₀`, depending only on `d` and `p`, with the following
property. Let `N ≥ N₀`, let `u : ℤ^d → ℝ` be harmonic, and suppose that, for some `j`, at least a
fraction `p` of the edges `{x, x + e_j} ⊂ Q_{ρN}` satisfy (1.1). Then `|u(x)| > e^{bpN}` for at least
a fraction `κ` of the sites `x ∈ Q_{3N}`. -/
theorem theorem_1_2 (hd : 1 ≤ d) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ b : ℝ, 0 < b ∧ ∀ p : ℝ, 0 < p → p ≤ 1 →
      ∃ κ : ℝ, 0 < κ ∧ ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
        ∀ u : Pt d → ℝ, (∀ x, discreteLaplacian u x = 0) → ∀ j : Fin d,
          AtLeastFraction (edgesIn (cube d ⌊ρ * N⌋₊) j) (SignPair u j) p →
          AtLeastFraction (cube d ⌊3 * N⌋₊) (fun x => Real.exp (b * p * N) < |u x|) κ := by
  -- `ρ ≤ 1/4` from Lemma 3.1 with `α = 1/2`, and `b = ρ log 2 / 8`
  obtain ⟨ρ₀, hρ₀, N₁, hA⟩ := lemma_3_1 hd (1 / 2) (by norm_num) (by norm_num)
  have hρ0 : 0 < min ρ₀ (1 / 4) := lt_min hρ₀ (by norm_num)
  have hA' : PolyApprox (lapOp d) (1 / 2) (min ρ₀ (1 / 4)) (max N₁ 0) :=
    polyApprox_mono (min_le_left _ _) hA
  refine ⟨min ρ₀ (1 / 4), hρ0, min ρ₀ (1 / 4) * Real.log 2 / 8,
    by have := Real.log_pos one_lt_two; positivity, fun p hp hp1 => ?_⟩
  -- the proof of Theorem 1.2 for `S = L` and `s = 1`
  obtain ⟨κ, hκ, hrest⟩ := growth_of_approx hd (lapOp d) hρ0 (min_le_right _ _) hA' p hp hp1
  obtain ⟨N₀, hN₀⟩ := hrest 1 le_rfl
  exact ⟨κ, hκ, N₀, fun N hN u hu j hfrac => hN₀ N hN u (lapOp_apply_eq_zero hd hu) j hfrac⟩

end StationaryHarmonic.Homogenization
