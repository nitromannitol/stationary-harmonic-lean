import StationaryHarmonic.Homogenization.Interior
import StationaryHarmonic.LSA.Newton
import StationaryHarmonic.LSA.Iterate
import StationaryHarmonic.LSA.Roots

/-!
# Section 2: large-scale analyticity, Lemma 2.1

Paper: Section 2: Lemma 2.1, its proof (the estimates (2.2),
the discrete Taylor polynomial and the telescoping bound), and the paragraph after it (the weaker
form of Theorem 1.2). The numbers in this file (Lemma 2.1, (2.1), (2.2)) are those of the text this proof was first written from, not of the paper.

The proof of Lemma 2.1 uses only the two interior estimates (2.1) and the fact that differences
commute with the operator, and Section 5 applies it to other operators ("The proof of Lemma 2.1 now
applies to `𝒮f = 0`"). So `eq_2_2_of_interior` and `lemma_2_1_of_interior` are stated for any
`S : Op D` with `InteriorEstimates S C w₀`; `eq_2_2` and `lemma_2_1` are the harmonic case, from
(2.1) (`eq_2_1`).

| Lean | Paper |
| --- | --- |
| `taylorPoly_totalDegree` | the Taylor polynomial has total degree at most `m` |
| `taylor_diff_zero` | "Pascal's identity gives `D^ν(f - P)(0) = 0` for `|ν| ≤ m`" |
| `taylor_remainder` | the telescoping bound: `|f(x) - P(x)| ≤ binom(|x|₁ + m, m + 1) max |D^{m+1} f|` |
| `eq_2_2_of_interior` | (2.2) for solutions of `S f = 0`, from (2.1)-type estimates |
| `lemma_2_1_of_interior` | Lemma 2.1 for solutions of `S f = 0`, from (2.1)-type estimates |
| `eq_2_2` | (2.2) |
| `lemma_2_1` | Lemma 2.1 |
| `weak_growth` | the paragraph after Lemma 2.1: `max_{Q_{3N}} |u| ≥ 2^m` |

Proof notes (helpers in `Homogenization.Sec2`).

* Taylor polynomial: `P(x) = nsum (m + 1) f x`, where `nsum k v c = Σ_{|β| < k} D^β v(0)
  Π_i binom(c_i, β_i)` for `c ∈ ℤ^d`. Pascal's identity `binom(t + 1, k + 1) = binom(t, k + 1) +
  binom(t, k)` gives `D_j (v - nsum (k + 1) v) = D_j v - nsum k (D_j v)` (`fwdDiff_rem`), hence
  `D^ν(f - P)(0) = 0` for `|ν| ≤ m`.
* Telescoping (`rem_bound`): peel the last step of a shortest coordinate path from `0` to `c`. A
  positive step `c = c' + e_j` gives `rem_{k+1} v (c) = rem_{k+1} v (c') + rem_k (D_j v) (c')`, a
  negative step `c = c' - e_j` gives `rem_{k+1} v (c) = rem_{k+1} v (c') - rem_k (D_j v) (c)`, so the
  number of terms is at most `binom(|c|₁ + k - 1, k)`, and every evaluation point stays in `Q_q`.
* (2.2): the second estimate of (2.1) for `D^ν f` with `t = w = R`, then the first estimate `s`
  times with gaps `w = ⌊R/(2s)⌋` (`cacc_iter`), with `c₀ = [2(|w₀| + 2)]⁻¹`, so that `w ≥ w₀`,
  `w ≥ R/(4s)` and `2R + sw + s ≤ 3R`; finally `|Q_{3R}| ≤ (7R)^D`.
* Lemma 2.1: `c = min {c₀/2, 1, α/(e(D+1)C₂)}`, `binom(h, s) ≤ (eh/s)^s` with `s = m + 1` and
  `h = |x|₁ + m ≤ (D+1)cR`.
* `weak_growth`: if `|u| < 2^m` on `Q_{3N}`, then `|u - P| < 1` on `Q_q`; averaging over the lines
  in direction `e_j` gives a line with at least `2pq ≥ 2m` edges satisfying (1.1), each a sign
  change of `P`, against `LSA.card_sign_changes_le`.
-/

noncomputable section

open Finset

namespace StationaryHarmonic.Homogenization

open LSA

variable {d : ℕ}

namespace Sec2

/-! ### The discrete Taylor polynomial and the Newton remainder -/

/-- `binom(t, k) = t (t - 1) ⋯ (t - k + 1) / k!` at an integer `t`. -/
def gb (t : ℤ) (k : ℕ) : ℝ := ((k.factorial : ℝ))⁻¹ * ∏ l ∈ range k, ((t : ℝ) - l)

theorem gb_zero_right (t : ℤ) : gb t 0 = 1 := by simp [gb]

theorem gb_zero_succ (k : ℕ) : gb 0 (k + 1) = 0 := by
  simp [gb, prod_range_succ']

/-- Pascal's identity `binom(t + 1, k + 1) = binom(t, k + 1) + binom(t, k)`. -/
theorem gb_succ_succ (t : ℤ) (k : ℕ) : gb (t + 1) (k + 1) = gb t (k + 1) + gb t k := by
  simp only [gb]
  rw [prod_range_succ' (fun l : ℕ => (((t + 1 : ℤ)) : ℝ) - l),
    prod_range_succ (fun l : ℕ => (t : ℝ) - l), Nat.factorial_succ]
  have e : ∀ l : ℕ, (((t + 1 : ℤ)) : ℝ) - ((l + 1 : ℕ) : ℝ) = (t : ℝ) - l := by
    intro l; push_cast; ring
  simp_rw [e]
  have hk : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  push_cast
  field_simp
  ring

/-- `binom(X_j, k)` evaluated at `x` is `binom(x_j, k)`. -/
theorem eval_binomMv (j : Fin d) (k : ℕ) (x : Pt d) :
    MvPolynomial.eval (fun i => (x i : ℝ)) (binomMv j k) = gb (x j) k := by
  simp [binomMv, gb, MvPolynomial.smul_eval]

theorem binomMv_totalDegree (j : Fin d) (k : ℕ) : (binomMv j k).totalDegree ≤ k := by
  unfold binomMv
  have h1 : ∀ l : ℕ,
      (MvPolynomial.X j - MvPolynomial.C (l : ℝ) : MvPolynomial (Fin d) ℝ).totalDegree ≤ 1 :=
    fun l => (MvPolynomial.totalDegree_sub_C_le _ _).trans (MvPolynomial.totalDegree_X j).le
  have h2 : (∏ l ∈ range k, (MvPolynomial.X j - MvPolynomial.C (l : ℝ)) :
      MvPolynomial (Fin d) ℝ).totalDegree ≤ k := by
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    calc _ ≤ ∑ _l ∈ range k, 1 := sum_le_sum fun l _ => h1 l
      _ = k := by simp
  exact (MvPolynomial.totalDegree_smul_le _ _).trans h2

/-- The Newton sum `Σ_{|β| < k} D^β v(0) Π_i binom(c_i, β_i)` at a site `c`. -/
def nsum (k : ℕ) (v : Pt d → ℝ) (c : Pt d) : ℝ :=
  ∑ β ∈ Newton.lowIdx d k, (∏ i, gb (c i) (β i)) * iterDiff β v 0

/-- The remainder `v - nsum k v`. -/
def rem (k : ℕ) (v : Pt d → ℝ) : Pt d → ℝ := fun c => v c - nsum k v c

/-- The Taylor polynomial of order `m` is the Newton sum over `|ν| < m + 1`. -/
theorem evalZ_taylorPoly (f : Pt d → ℝ) (m : ℕ) (x : Pt d) :
    evalZ (taylorPoly f m) x = nsum (m + 1) f x := by
  simp only [evalZ, taylorPoly, nsum, map_sum, map_mul, MvPolynomial.eval_C, map_prod,
    eval_binomMv]
  have hs : ((Fintype.piFinset fun _ : Fin d => range (m + 1)).filter fun ν => ∑ i, ν i ≤ m) =
      Newton.lowIdx d (m + 1) := by
    unfold Newton.lowIdx
    refine filter_congr fun ν _ => ?_
    omega
  rw [hs]
  refine sum_congr rfl fun ν _ => ?_
  ring

theorem mem_cube_iff {n : ℕ} {x : Pt d} : x ∈ cube d n ↔ ∀ i, -(n : ℤ) ≤ x i ∧ x i ≤ n := by
  simp [cube, Fintype.mem_piFinset, mem_Icc]

theorem zero_mem_cube (n : ℕ) : (0 : Pt d) ∈ cube d n := mem_cube_iff.2 fun i => by simp

/-- Pascal's identity for the product of binomials: one more step in direction `j`. -/
theorem prod_gb_add_unitVec (c : Pt d) (β : Fin d → ℕ) (j : Fin d) :
    (∏ i, gb ((c + unitVec j) i) (β i)) = (∏ i, gb (c i) (β i)) +
      if 1 ≤ β j then ∏ i, gb (c i) ((β - Pi.single j 1 : Fin d → ℕ) i) else 0 := by
  rw [← Finset.mul_prod_erase univ _ (mem_univ j), ← Finset.mul_prod_erase univ _ (mem_univ j)]
  have h1 : ∏ i ∈ univ.erase j, gb ((c + unitVec j) i) (β i) =
      ∏ i ∈ univ.erase j, gb (c i) (β i) := by
    refine prod_congr rfl fun i hi => ?_
    rw [Pi.add_apply, unitVec, Pi.single_eq_of_ne (ne_of_mem_erase hi), add_zero]
  rw [h1]
  split_ifs with hb
  · rw [← Finset.mul_prod_erase univ _ (mem_univ j)]
    have h2 : ∏ i ∈ univ.erase j, gb (c i) ((β - Pi.single j 1 : Fin d → ℕ) i) =
        ∏ i ∈ univ.erase j, gb (c i) (β i) := by
      refine prod_congr rfl fun i hi => ?_
      rw [Pi.sub_apply, Pi.single_eq_of_ne (ne_of_mem_erase hi), Nat.sub_zero]
    rw [h2, ← add_mul]
    congr 1
    simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same, unitVec]
    obtain ⟨k, hk⟩ : ∃ k, β j = k + 1 := ⟨β j - 1, by omega⟩
    rw [hk, gb_succ_succ, Nat.add_sub_cancel]
  · have : β j = 0 := by omega
    simp [this, gb_zero_right]

/-- Pascal's identity for the Newton sum:
`nsum (m + 1) v (c + e_j) = nsum (m + 1) v c + nsum m (D_j v) c`. -/
theorem nsum_add_unitVec (m : ℕ) (v : Pt d → ℝ) (c : Pt d) (j : Fin d) :
    nsum (m + 1) v (c + unitVec j) = nsum (m + 1) v c + nsum m (LSA.fwdDiff j v) c := by
  unfold nsum
  simp_rw [prod_gb_add_unitVec, add_mul, sum_add_distrib]
  congr 1
  simp_rw [ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun β => β - Pi.single j 1) (fun β => β + Pi.single j 1)
    ?_ ?_ ?_ ?_ ?_
  · intro β hβ
    rw [mem_filter, Newton.mem_lowIdx] at hβ
    rw [Newton.mem_lowIdx]
    have := Newton.sum_add_single (β - Pi.single j 1) j
    rw [Newton.sub_add_single hβ.2] at this
    omega
  · intro β hβ
    rw [Newton.mem_lowIdx] at hβ
    rw [mem_filter, Newton.mem_lowIdx, Newton.sum_add_single]
    refine ⟨by omega, ?_⟩
    simp
  · intro β hβ
    rw [mem_filter] at hβ
    exact Newton.sub_add_single hβ.2
  · intro β _
    exact Newton.add_single_sub_single β j
  · intro β hβ
    rw [mem_filter] at hβ
    rw [Newton.iterDiff_fwdDiff, Newton.sub_add_single hβ.2]

/-- `D_j (v - nsum (m + 1) v) = D_j v - nsum m (D_j v)`. -/
theorem fwdDiff_rem (m : ℕ) (v : Pt d → ℝ) (j : Fin d) :
    fwdDiff j (rem (m + 1) v) = rem m (LSA.fwdDiff j v) := by
  funext c
  have h := nsum_add_unitVec m v c j
  simp only [LSA.fwdDiff, rem] at h ⊢
  rw [h]
  ring

theorem nsum_zero_order (v : Pt d → ℝ) (c : Pt d) : nsum 0 v c = 0 :=
  Finset.sum_eq_zero fun _ hβ => absurd (Newton.mem_lowIdx.1 hβ) (Nat.not_lt_zero _)

theorem rem_zero_order (v : Pt d → ℝ) : rem 0 v = v := by
  funext c; simp [rem, nsum_zero_order]

theorem nsum_at_zero (m : ℕ) (v : Pt d → ℝ) : nsum (m + 1) v 0 = v 0 := by
  unfold nsum
  rw [Finset.sum_eq_single (0 : Fin d → ℕ)]
  · simp [Newton.iterDiff_zero, gb_zero_right]
  · intro β _ hβ
    obtain ⟨i, hi⟩ : ∃ i, β i ≠ 0 := by
      by_contra h
      push Not at h
      exact hβ (funext h)
    rw [Finset.prod_eq_zero (mem_univ i), zero_mul]
    obtain ⟨k, hk⟩ : ∃ k, β i = k + 1 := ⟨β i - 1, by omega⟩
    rw [hk, Pi.zero_apply, gb_zero_succ]
  · intro h
    exact absurd (Newton.mem_lowIdx.2 (by simp)) h

theorem rem_at_zero (m : ℕ) (v : Pt d → ℝ) : rem (m + 1) v 0 = 0 := by
  simp [rem, nsum_at_zero]

/-- `D^ν (v - nsum k v) = D^ν v - nsum (k - |ν|) (D^ν v)` for `|ν| ≤ k`. -/
theorem iterDiff_rem (k : ℕ) (v : Pt d → ℝ) : ∀ ℓ : ℕ, ∀ ν : Fin d → ℕ, ∑ i, ν i = ℓ → ℓ ≤ k →
    iterDiff ν (rem k v) = rem (k - ℓ) (iterDiff ν v) := by
  intro ℓ
  induction ℓ with
  | zero =>
    intro ν hν _
    rw [Iterate.eq_zero_of_sum_eq_zero hν, Iterate.iterDiff_zero, Iterate.iterDiff_zero,
      Nat.sub_zero]
  | succ ℓ ih =>
    intro ν hν hk
    obtain ⟨j, ν', rfl, hν'⟩ := Iterate.exists_pred ν hν
    rw [Iterate.iterDiff_succ, ih ν' hν' (by omega), Iterate.iterDiff_succ]
    have : k - ℓ = (k - (ℓ + 1)) + 1 := by omega
    rw [this, fwdDiff_rem]

/-- A step `c ↦ c ± e_j` towards `0` lowers `|c|₁` by one. -/
theorem natAbs_sum_step (c c' : Pt d) (j : Fin d) (hj : (c j).natAbs = (c' j).natAbs + 1)
    (hne : ∀ i, i ≠ j → c' i = c i) : ∑ i, (c i).natAbs = ∑ i, (c' i).natAbs + 1 := by
  have hpt : ∀ i, (c i).natAbs = (c' i).natAbs + if i = j then 1 else 0 := by
    intro i
    by_cases hi : i = j
    · subst hi; simp [hj]
    · simp [hi, hne i hi]
  rw [sum_congr rfl fun i _ => hpt i, sum_add_distrib]
  simp

/-- The telescoping bound for the Newton remainder of order `k` at `c ∈ Q_q` with `|c|₁ = n`:
`|v(c) - nsum k v c| ≤ binom(n + k - 1, k) δ` if all `k`-th differences of `v` are at most `δ` on
`Q_q`. The path from `0` to `c` is peeled off at its last step: a positive step evaluates the
difference at the initial vertex, a negative step at the final vertex with a minus sign. -/
theorem rem_bound (q : ℕ) (δ : ℝ) : ∀ k n : ℕ, ∀ c ∈ cube d q, ∑ i, (c i).natAbs = n →
    ∀ v : Pt d → ℝ, (∀ ν : Fin d → ℕ, ∑ i, ν i = k → ∀ z ∈ cube d q, |iterDiff ν v z| ≤ δ) →
    |rem k v c| ≤ ((n + k - 1).choose k : ℝ) * δ := by
  intro k
  induction k with
  | zero =>
    intro n c hc _ v hv
    rw [rem_zero_order, Nat.choose_zero_right, Nat.cast_one, one_mul]
    have := hv 0 (by simp) c hc
    rwa [Iterate.iterDiff_zero] at this
  | succ k ihk =>
    intro n
    induction n with
    | zero =>
      intro c hc hn v hv
      have hc0 : c = 0 := funext fun i => by
        have := (Finset.sum_eq_zero_iff.1 hn) i (mem_univ i)
        simpa using this
      subst hc0
      rw [rem_at_zero, abs_zero, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
    | succ n ihn =>
      intro c hc hn v hv
      obtain ⟨j, hj⟩ : ∃ j, c j ≠ 0 := by
        by_contra h
        push Not at h
        simp [h] at hn
      have hδ : 0 ≤ δ := le_trans (abs_nonneg _)
        (hv (Pi.single j (k + 1)) (by simp) 0 (zero_mem_cube q))
      have hv' : ∀ ν : Fin d → ℕ, ∑ i, ν i = k → ∀ z ∈ cube d q,
          |iterDiff ν (LSA.fwdDiff j v) z| ≤ δ := by
        intro ν hν z hz
        rw [Newton.iterDiff_fwdDiff]
        exact hv _ (by rw [Newton.sum_add_single, hν]) z hz
      have hcq := mem_cube_iff.1 hc
      rcases lt_or_gt_of_ne hj with hneg | hpos
      · -- a negative step: `c = c' - e_j`, the difference evaluated at the final vertex `c`
        set c' : Pt d := c + unitVec j with hc'
        have hc'i : ∀ i, c' i = c i + if i = j then 1 else 0 := fun i => by
          simp [hc', unitVec, Pi.single_apply]
        have hc'q : c' ∈ cube d q := mem_cube_iff.2 fun i => by
          rw [hc'i]
          have := hcq i
          split_ifs with hi
          · subst hi; omega
          · omega
        have hn' : ∑ i, (c' i).natAbs = n := by
          have := natAbs_sum_step c c' j (by rw [hc'i]; simp; omega)
            (fun i hi => by rw [hc'i]; simp [hi])
          omega
        have hrec : rem (k + 1) v c = rem (k + 1) v c' - rem k (LSA.fwdDiff j v) c := by
          rw [← congrFun (fwdDiff_rem k v j) c]
          simp only [LSA.fwdDiff]
          rw [← hc']
          ring
        rw [hrec]
        have e1 := ihn c' hc'q hn' v hv
        have e2 := ihk (n + 1) c hc hn (LSA.fwdDiff j v) hv'
        have h1 : n + (k + 1) - 1 = n + k := by omega
        have h2 : n + 1 + k - 1 = n + k := by omega
        have h3 : n + 1 + (k + 1) - 1 = n + k + 1 := by omega
        rw [h1] at e1
        rw [h2] at e2
        rw [h3]
        calc |rem (k + 1) v c' - rem k (LSA.fwdDiff j v) c|
            ≤ |rem (k + 1) v c'| + |rem k (LSA.fwdDiff j v) c| := abs_sub _ _
          _ ≤ ((n + k).choose (k + 1) : ℝ) * δ + ((n + k).choose k : ℝ) * δ := add_le_add e1 e2
          _ = ((n + k + 1).choose (k + 1) : ℝ) * δ := by
            rw [Nat.choose_succ_succ' (n + k) k]; push_cast; ring
      · -- a positive step: `c = c' + e_j`, the difference evaluated at the initial vertex `c'`
        set c' : Pt d := c - unitVec j with hc'
        have hc'i : ∀ i, c' i = c i - if i = j then 1 else 0 := fun i => by
          simp [hc', unitVec, Pi.single_apply]
        have hc'q : c' ∈ cube d q := mem_cube_iff.2 fun i => by
          rw [hc'i]
          have := hcq i
          split_ifs with hi
          · subst hi; omega
          · omega
        have hn' : ∑ i, (c' i).natAbs = n := by
          have := natAbs_sum_step c c' j (by rw [hc'i]; simp; omega)
            (fun i hi => by rw [hc'i]; simp [hi])
          omega
        have hcc : c' + unitVec j = c := by rw [hc']; abel
        have hrec : rem (k + 1) v c = rem (k + 1) v c' + rem k (LSA.fwdDiff j v) c' := by
          rw [← congrFun (fwdDiff_rem k v j) c']
          simp only [LSA.fwdDiff]
          rw [hcc]
          ring
        rw [hrec]
        have e1 := ihn c' hc'q hn' v hv
        have e2 := ihk n c' hc'q hn' (LSA.fwdDiff j v) hv'
        have h1 : n + (k + 1) - 1 = n + k := by omega
        have h3 : n + 1 + (k + 1) - 1 = n + k + 1 := by omega
        rw [h1] at e1
        rw [h3]
        have hle : ((n + k - 1).choose k : ℝ) ≤ ((n + k).choose k : ℝ) := by
          exact_mod_cast Nat.choose_le_choose k (by omega)
        calc |rem (k + 1) v c' + rem k (LSA.fwdDiff j v) c'|
            ≤ |rem (k + 1) v c'| + |rem k (LSA.fwdDiff j v) c'| := abs_add_le _ _
          _ ≤ ((n + k).choose (k + 1) : ℝ) * δ + ((n + k).choose k : ℝ) * δ :=
            add_le_add e1 (e2.trans (mul_le_mul_of_nonneg_right hle hδ))
          _ = ((n + k + 1).choose (k + 1) : ℝ) * δ := by
            rw [Nat.choose_succ_succ' (n + k) k]; push_cast; ring

end Sec2

namespace Sec2

/-! ### Norms on boxes and the iterated interior estimates -/

theorem card_cube (D n : ℕ) : ((cube D n).card : ℝ) = (2 * (n : ℝ) + 1) ^ D := by
  rw [cube, Fintype.card_piFinset]
  simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have : ((n : ℤ) + 1 - -(n : ℤ)).toNat = 2 * n + 1 := by omega
  rw [this]
  push_cast
  ring

theorem l2Norm_mono {D : ℕ} {Q Q' : Finset (Pt D)} (h : Q ⊆ Q') (f : Pt D → ℝ) :
    l2Norm Q f ≤ l2Norm Q' f :=
  Real.sqrt_le_sqrt (sum_le_sum_of_subset_of_nonneg h fun _ _ _ => sq_nonneg _)

theorem l2Norm_eq {D : ℕ} (Q : Finset (Pt D)) (hQ : Q.Nonempty) (f : Pt D → ℝ) :
    l2Norm Q f = Real.sqrt Q.card * avgL2 Q f := by
  unfold l2Norm avgL2
  rw [← Real.sqrt_mul (Nat.cast_nonneg _), ← mul_assoc,
    mul_inv_cancel₀ (by exact_mod_cast hQ.card_pos.ne'), one_mul]

theorem add_unitVec_mem_cube {D n : ℕ} {x : Pt D} (hx : x ∈ cube D n) (j : Fin D) :
    x + unitVec j ∈ cube D (n + 1) := by
  rw [mem_cube_iff] at hx ⊢
  intro i
  have := hx i
  simp only [Pi.add_apply, unitVec, Pi.single_apply]
  split_ifs <;> push_cast <;> omega

/-- `D^ν h` vanishes on `Q_n` if `h` vanishes on `Q_{n + |ν|}`. -/
theorem iterDiff_vanish {D : ℕ} (h : Pt D → ℝ) : ∀ s : ℕ, ∀ ν : Fin D → ℕ, ∑ i, ν i = s →
    ∀ n : ℕ, (∀ x ∈ cube D (n + s), h x = 0) → ∀ x ∈ cube D n, iterDiff ν h x = 0 := by
  intro s
  induction s with
  | zero =>
    intro ν hν n hh x hx
    rw [Iterate.eq_zero_of_sum_eq_zero hν, Iterate.iterDiff_zero]
    exact hh x hx
  | succ s ih =>
    intro ν hν n hh x hx
    obtain ⟨j, ν', rfl, hν'⟩ := Iterate.exists_pred ν hν
    rw [Iterate.iterDiff_succ]
    have hh' : ∀ y ∈ cube D (n + 1 + s), h y = 0 := fun y hy =>
      hh y (by rwa [show n + (s + 1) = n + 1 + s by omega])
    have h1 := ih ν' hν' (n + 1) hh' (x + unitVec j) (add_unitVec_mem_cube hx j)
    have h2 := ih ν' hν' (n + 1) hh' x (Iterate.cube_mono (Nat.le_succ n) hx)
    simp only [LSA.fwdDiff, h1, h2, sub_self]

/-- The first estimate of (2.1) applied `s` times with gaps `w` ("then the first estimate `s`
times with gaps `w`"): `‖D^ν f‖_{L²(Q_t)} ≤ (C/w)^s ‖f‖_{L²(Q_{t+sw})}` for `|ν| = s`, provided the
translated equations hold, i.e. `S f = 0` on `Q_M` with `⌊t + sw⌋ + s ≤ M`. -/
theorem cacc_iter {D : ℕ} (S : Op D) {C w₀ : ℝ} (hC : 0 < C) (hS : InteriorEstimates S C w₀)
    {w : ℝ} (hw : w₀ ≤ w) (hw0 : 0 < w) : ∀ s : ℕ, ∀ ν : Fin D → ℕ, ∑ i, ν i = s → ∀ t : ℝ,
    0 ≤ t → ∀ (M : ℕ) (f : Pt D → ℝ), ⌊t + s * w⌋₊ + s ≤ M → (∀ x ∈ cube D M, S.apply f x = 0) →
    l2Norm (cube D ⌊t⌋₊) (iterDiff ν f) ≤ (C / w) ^ s * l2Norm (cube D ⌊t + s * w⌋₊) f := by
  intro s
  induction s with
  | zero =>
    intro ν hν t _ M f _ _
    rw [Iterate.eq_zero_of_sum_eq_zero hν, Iterate.iterDiff_zero]
    simp
  | succ s ih =>
    intro ν hν t ht M f hM hf
    obtain ⟨j, ν', rfl, hν'⟩ := Iterate.exists_pred ν hν
    rw [Iterate.iterDiff_succ]
    have e : t + w + (s : ℝ) * w = t + ((s + 1 : ℕ) : ℝ) * w := by push_cast; ring
    have hfl : ⌊t + w⌋₊ ≤ ⌊t + ((s + 1 : ℕ) : ℝ) * w⌋₊ := Nat.floor_mono (by
      have : (0 : ℝ) ≤ s * w := by positivity
      push_cast; nlinarith)
    have hg : ∀ x ∈ cube D ⌊t + w⌋₊, S.apply (iterDiff ν' f) x = 0 := by
      intro x hx
      rw [Iterate.apply_iterDiff]
      exact iterDiff_vanish _ s ν' hν' ⌊t + w⌋₊
        (fun y hy => hf y (Iterate.cube_mono (by omega) hy)) x hx
    have h1 := (hS t w ht hw (iterDiff ν' f) hg).1 j
    have h2 := ih ν' hν' (t + w) (by linarith) M f (by rw [e]; omega) hf
    rw [e] at h2
    calc l2Norm (cube D ⌊t⌋₊) (LSA.fwdDiff j (iterDiff ν' f))
        ≤ C / w * l2Norm (cube D ⌊t + w⌋₊) (iterDiff ν' f) := h1
      _ ≤ C / w * ((C / w) ^ s * l2Norm (cube D ⌊t + ((s + 1 : ℕ) : ℝ) * w⌋₊) f) := by gcongr
      _ = (C / w) ^ (s + 1) * l2Norm (cube D ⌊t + ((s + 1 : ℕ) : ℝ) * w⌋₊) f := by ring

/-- `C(n, m) ≤ (en/m)^m`, from `C(n, m) ≤ n^m / m!` and `m^m / m! ≤ e^m`. -/
theorem choose_le_exp_mul_div_pow (n m : ℕ) (hm : 1 ≤ m) :
    (n.choose m : ℝ) ≤ (Real.exp 1 * n / m) ^ m := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hexp := Real.pow_div_factorial_le_exp _ hmpos.le m
  rw [← Real.exp_one_pow] at hexp
  have hfac : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  calc (n.choose m : ℝ) ≤ (n : ℝ) ^ m / m.factorial := Nat.choose_le_pow_div m n
    _ = ((n : ℝ) / m) ^ m * ((m : ℝ) ^ m / m.factorial) := by
        rw [div_pow]; field_simp
    _ ≤ ((n : ℝ) / m) ^ m * Real.exp 1 ^ m := by gcongr
    _ = (Real.exp 1 * n / m) ^ m := by rw [← mul_pow]; ring

end Sec2

/-- The discrete Taylor polynomial `P = Σ_{|ν| ≤ m} D^ν f(0) Π_j binom(x_j, ν_j)` has total degree
at most `m`. -/
theorem taylorPoly_totalDegree (f : Pt d → ℝ) (m : ℕ) : (taylorPoly f m).totalDegree ≤ m := by
  unfold taylorPoly
  refine MvPolynomial.totalDegree_finsetSum_le fun ν hν => ?_
  have hνm := (mem_filter.1 hν).2
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  exact (sum_le_sum fun j _ => Sec2.binomMv_totalDegree j (ν j)).trans hνm

/-- Proof of Lemma 2.1: "Pascal's identity gives `D^ν(f - P)(0) = 0` for `|ν| ≤ m`." -/
theorem taylor_diff_zero (f : Pt d → ℝ) (m : ℕ) (ν : Fin d → ℕ) (hν : ∑ i, ν i ≤ m) :
    iterDiff ν (fun x => f x - evalZ (taylorPoly f m) x) 0 = 0 := by
  have e : (fun x => f x - evalZ (taylorPoly f m) x) = Sec2.rem (m + 1) f := by
    funext x; rw [Sec2.evalZ_taylorPoly]; rfl
  rw [e, Sec2.iterDiff_rem (m + 1) f _ ν rfl (by omega)]
  have : m + 1 - ∑ i, ν i = (m - ∑ i, ν i) + 1 := by omega
  rw [this, Sec2.rem_at_zero]

/-- Proof of Lemma 2.1, the telescoping estimate: if every `(m+1)`-st difference `D^ν f`,
`|ν| = m + 1`, is at most `δ` in absolute value on `Q_q`, then for `x ∈ Q_q`,
`|f(x) - P(x)| ≤ binom(|x|₁ + m, m + 1) δ`. -/
theorem taylor_remainder (f : Pt d → ℝ) (m q : ℕ) (δ : ℝ)
    (hδ : ∀ ν : Fin d → ℕ, ∑ i, ν i = m + 1 → ∀ z ∈ cube d q, |iterDiff ν f z| ≤ δ) :
    ∀ x ∈ cube d q, |f x - evalZ (taylorPoly f m) x| ≤
      (((∑ i, (x i).natAbs) + m).choose (m + 1) : ℝ) * δ := by
  intro x hx
  have h := Sec2.rem_bound q δ (m + 1) _ x hx rfl f hδ
  rw [Nat.add_sub_assoc (by omega), Nat.add_sub_cancel] at h
  rw [Sec2.evalZ_taylorPoly]
  exact h

/-- **(2.2)** for solutions of `S f = 0`, from the two interior estimates (2.1) for `S`: there are
`c₀ > 0`, `C₁` and `C₂` such that for real `R`, `f` with `S f = 0` in `Q_{3R}` and `|ν| = s` with
`1 ≤ s ≤ c₀ R`,
`‖D^ν f‖_{L^∞(Q_R)} ≤ C₁ R^{-D/2} ‖D^ν f‖_{L²(Q_{2R})} ≤ (C₂s/R)^s ‖f‖_{L̲²(Q_{3R})}` (the paper's
two generic constants `C` are different: one constant cannot serve both when `s = 1`). -/
theorem eq_2_2_of_interior {D : ℕ} (hD : 1 ≤ D) (S : Op D) {C w₀ : ℝ} (hC : 0 < C)
    (hS : InteriorEstimates S C w₀) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ C₁ : ℝ, 0 < C₁ ∧ ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ (R : ℝ) (f : Pt D → ℝ),
      (∀ x ∈ cube D ⌊3 * R⌋₊, S.apply f x = 0) → ∀ ν : Fin D → ℕ, 1 ≤ ∑ i, ν i →
      ((∑ i, ν i : ℕ) : ℝ) ≤ c₀ * R →
      (∀ x ∈ cube D ⌊R⌋₊, |iterDiff ν f x| ≤
          C₁ * R ^ (-(D : ℝ) / 2) * l2Norm (cube D ⌊2 * R⌋₊) (iterDiff ν f)) ∧
        C₁ * R ^ (-(D : ℝ) / 2) * l2Norm (cube D ⌊2 * R⌋₊) (iterDiff ν f) ≤
          (C₂ * ((∑ i, ν i : ℕ) : ℝ) / R) ^ (∑ i, ν i) * avgL2 (cube D ⌊3 * R⌋₊) f := by
  -- `1 ≤ D` is not needed for (2.2)
  have _hD := hD
  set c₀ : ℝ := 1 / (2 * (|w₀| + 2)) with hc₀
  have hA : (0 : ℝ) < 2 * (|w₀| + 2) := by positivity
  have hc₀pos : 0 < c₀ := by positivity
  set K : ℝ := C * Real.sqrt 7 ^ D with hK
  refine ⟨c₀, hc₀pos, C, hC, 4 * C * max K 1, by positivity, ?_⟩
  intro R f hf ν hν1 hνR
  set s : ℕ := ∑ i, ν i with hs
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hν1
  have hs0 : (0 : ℝ) < s := by linarith
  have hsR : (s : ℝ) * (2 * (|w₀| + 2)) ≤ R := by
    have : c₀ * R = R / (2 * (|w₀| + 2)) := by rw [hc₀]; ring
    rwa [this, le_div_iff₀ hA] at hνR
  have hw₀abs : w₀ ≤ |w₀| := le_abs_self w₀
  have habs0 : 0 ≤ |w₀| := abs_nonneg w₀
  have h4s : 4 * (s : ℝ) ≤ R := by nlinarith
  have hR0 : 0 < R := by linarith
  have hRw₀ : w₀ ≤ R := by nlinarith
  -- the equations for `D^ν f` hold on `Q_n` if `n + s ≤ ⌊3R⌋`
  have hfD : ∀ n : ℕ, n + s ≤ ⌊3 * R⌋₊ → ∀ x ∈ cube D n, S.apply (iterDiff ν f) x = 0 := by
    intro n hn x hx
    rw [Iterate.apply_iterDiff]
    exact Sec2.iterDiff_vanish _ s ν rfl n (fun y hy => hf y (Iterate.cube_mono hn hy)) x hx
  -- (2.1), second estimate, for `D^ν f` between `Q_R` and `Q_{2R}`
  have hLinf := (hS R R hR0.le hRw₀ (iterDiff ν f) (hfD _ (by
    apply Nat.le_floor
    have := Nat.floor_le (show 0 ≤ R + R by positivity)
    push_cast
    linarith))).2
  rw [← two_mul] at hLinf
  -- (2.1), first estimate, `s` times with gaps `w = ⌊R/(2s)⌋`
  set w : ℝ := (⌊R / (2 * s)⌋₊ : ℝ) with hw
  have hq : |w₀| + 2 ≤ R / (2 * s) := by rw [le_div_iff₀ (by positivity)]; nlinarith
  have hwlt : R / (2 * s) < w + 1 := Nat.lt_floor_add_one _
  have hwle : w ≤ R / (2 * s) := Nat.floor_le (by positivity)
  have hwpos : 0 < w := by linarith
  have hww₀ : w₀ ≤ w := by linarith
  have hw4 : R ≤ 4 * s * w := by
    have : R / (2 * s) = 2 * (R / (4 * s)) := by field_simp; ring
    have h' : R / (4 * s) ≤ w := by linarith
    rwa [div_le_iff₀ (by positivity), mul_comm] at h'
  have hsw : (s : ℝ) * w ≤ R / 2 := by
    calc (s : ℝ) * w ≤ s * (R / (2 * s)) := by gcongr
      _ = R / 2 := by field_simp
  have hM : ⌊2 * R + s * w⌋₊ + s ≤ ⌊3 * R⌋₊ := by
    apply Nat.le_floor
    have := Nat.floor_le (show 0 ≤ 2 * R + s * w by positivity)
    push_cast
    linarith
  have hcacc := Sec2.cacc_iter S hC hS hww₀ hwpos s ν rfl (2 * R) (by positivity) ⌊3 * R⌋₊ f hM hf
  have hmono : l2Norm (cube D ⌊2 * R + s * w⌋₊) f ≤ l2Norm (cube D ⌊3 * R⌋₊) f :=
    Sec2.l2Norm_mono (Iterate.cube_mono (Nat.floor_mono (by linarith))) f
  -- `‖f‖_{L²(Q_{3R})} ≤ (7R)^{D/2} ‖f‖_{L̲²(Q_{3R})}`
  have hav : 0 ≤ avgL2 (cube D ⌊3 * R⌋₊) f := Real.sqrt_nonneg _
  have hvol : l2Norm (cube D ⌊3 * R⌋₊) f ≤
      Real.sqrt 7 ^ D * Real.sqrt R ^ D * avgL2 (cube D ⌊3 * R⌋₊) f := by
    rw [Sec2.l2Norm_eq _ ⟨0, Sec2.zero_mem_cube _⟩]
    refine mul_le_mul_of_nonneg_right ?_ hav
    have hsq : (Real.sqrt 7 ^ D * Real.sqrt R ^ D) ^ 2 = (7 * R) ^ D := by
      rw [← mul_pow, ← pow_mul, mul_comm D 2, pow_mul, ← Real.sqrt_mul (by norm_num),
        Real.sq_sqrt (by positivity)]
    have hcard : ((cube D ⌊3 * R⌋₊).card : ℝ) ≤ (Real.sqrt 7 ^ D * Real.sqrt R ^ D) ^ 2 := by
      rw [Sec2.card_cube, hsq]
      refine pow_le_pow_left₀ (by positivity) ?_ D
      have := Nat.floor_le (show 0 ≤ 3 * R by positivity)
      linarith
    calc Real.sqrt ((cube D ⌊3 * R⌋₊).card : ℝ)
        ≤ Real.sqrt ((Real.sqrt 7 ^ D * Real.sqrt R ^ D) ^ 2) := Real.sqrt_le_sqrt hcard
      _ = Real.sqrt 7 ^ D * Real.sqrt R ^ D := Real.sqrt_sq (by positivity)
  have hRpow : R ^ (-(D : ℝ) / 2) * Real.sqrt R ^ D = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hR0.le, ← Real.rpow_add hR0]
    have : -(D : ℝ) / 2 + 1 / 2 * D = 0 := by ring
    rw [this, Real.rpow_zero]
  have hCw : (C / w) ^ s ≤ (4 * C * s / R) ^ s := by
    refine pow_le_pow_left₀ (by positivity) ?_ s
    rw [div_le_div_iff₀ hwpos hR0]
    nlinarith
  have hKmax : K * (4 * C * s / R) ^ s ≤ (4 * C * max K 1 * s / R) ^ s := by
    have e : 4 * C * max K 1 * s / R = max K 1 * (4 * C * s / R) := by ring
    rw [e, mul_pow]
    have h1 : K ≤ max K 1 := le_max_left _ _
    have h2 : max K 1 ≤ max K 1 ^ s := le_self_pow₀ (le_max_right _ _) (by omega)
    have h3 : 0 ≤ (4 * C * s / R) ^ s := by positivity
    nlinarith
  have hRD : 0 ≤ R ^ (-(D : ℝ) / 2) := Real.rpow_nonneg hR0.le _
  refine ⟨hLinf, ?_⟩
  calc C * R ^ (-(D : ℝ) / 2) * l2Norm (cube D ⌊2 * R⌋₊) (iterDiff ν f)
      ≤ C * R ^ (-(D : ℝ) / 2) * ((C / w) ^ s *
          (Real.sqrt 7 ^ D * Real.sqrt R ^ D * avgL2 (cube D ⌊3 * R⌋₊) f)) := by
        refine mul_le_mul_of_nonneg_left (hcacc.trans ?_) (by positivity)
        exact mul_le_mul_of_nonneg_left (hmono.trans hvol) (by positivity)
    _ = K * (C / w) ^ s * avgL2 (cube D ⌊3 * R⌋₊) f * (R ^ (-(D : ℝ) / 2) * Real.sqrt R ^ D) := by
        rw [hK]; ring
    _ = K * (C / w) ^ s * avgL2 (cube D ⌊3 * R⌋₊) f := by rw [hRpow, mul_one]
    _ ≤ K * (4 * C * s / R) ^ s * avgL2 (cube D ⌊3 * R⌋₊) f := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCw (by positivity)) hav
    _ ≤ (4 * C * max K 1 * s / R) ^ s * avgL2 (cube D ⌊3 * R⌋₊) f :=
        mul_le_mul_of_nonneg_right hKmax hav

/-- **Lemma 2.1** for solutions of `S f = 0`, from the two interior estimates (2.1) for `S`
("The proof of Lemma 2.1 now applies to `𝒮f = 0`, since differences commute with `𝒮`",
Section 5). -/
theorem lemma_2_1_of_interior {D : ℕ} (hD : 1 ≤ D) (S : Op D) {C w₀ : ℝ} (hC : 0 < C)
    (hS : InteriorEstimates S C w₀) :
    ∀ α : ℝ, 0 < α → α < 1 → ∃ c : ℝ, 0 < c ∧ ∃ R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R →
      ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ c * R → ∀ f : Pt D → ℝ,
        (∀ x ∈ cube D ⌊3 * R⌋₊, S.apply f x = 0) →
        ∃ P : MvPolynomial (Fin D) ℝ, P.totalDegree ≤ m ∧
          ∀ x ∈ cube D ⌊c * R⌋₊, |f x - evalZ P x| ≤ α ^ m * avgL2 (cube D ⌊3 * R⌋₊) f := by
  intro α hα0 hα1
  obtain ⟨c₀, hc₀, C₁, hC₁, C₂, hC₂, h22⟩ := eq_2_2_of_interior hD S hC hS
  have hE : 0 < Real.exp 1 * ((D : ℝ) + 1) * C₂ := by positivity
  set c : ℝ := min (min (c₀ / 2) 1) (α / (Real.exp 1 * ((D : ℝ) + 1) * C₂)) with hc
  have hcpos : 0 < c := lt_min (lt_min (by positivity) one_pos) (div_pos hα0 hE)
  have hcc₀ : c ≤ c₀ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hc1 : c ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hcα : c * (Real.exp 1 * ((D : ℝ) + 1) * C₂) ≤ α := by
    have := min_le_right (min (c₀ / 2) 1) (α / (Real.exp 1 * ((D : ℝ) + 1) * C₂))
    rwa [← hc, le_div_iff₀ hE] at this
  refine ⟨c, hcpos, 0, fun R _ m hm1 hmR f hf => ?_⟩
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hR0 : 0 < R := by
    by_contra h
    push Not at h
    nlinarith
  refine ⟨taylorPoly f m, taylorPoly_totalDegree f m, fun x hx => ?_⟩
  set A := avgL2 (cube D ⌊3 * R⌋₊) f with hAdef
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  set δ : ℝ := (C₂ * ((m + 1 : ℕ) : ℝ) / R) ^ (m + 1) * A with hδdef
  have hδ0 : 0 ≤ δ := mul_nonneg (pow_nonneg (by positivity) _) hA
  -- (2.2) with `s = m + 1` bounds the `(m+1)`-st differences on `Q_{cR} ⊂ Q_R`
  have hδ : ∀ ν : Fin D → ℕ, ∑ i, ν i = m + 1 → ∀ z ∈ cube D ⌊c * R⌋₊, |iterDiff ν f z| ≤ δ := by
    intro ν hν z hz
    have hs : ((∑ i, ν i : ℕ) : ℝ) ≤ c₀ * R := by
      rw [hν]
      push_cast
      nlinarith
    obtain ⟨ha, hb⟩ := h22 R f hf ν (by omega) hs
    have hz' : z ∈ cube D ⌊R⌋₊ := Iterate.cube_mono (Nat.floor_mono (by nlinarith)) hz
    have := (ha z hz').trans hb
    rwa [hν] at this
  -- the telescoping bound
  have hrem := taylor_remainder f m ⌊c * R⌋₊ δ hδ x hx
  refine hrem.trans ?_
  set h : ℕ := (∑ i, (x i).natAbs) + m with hhdef
  have hh : (h : ℝ) ≤ ((D : ℝ) + 1) * c * R := by
    have hxi : ∀ i, ((x i).natAbs : ℝ) ≤ c * R := fun i => by
      have := (Sec2.mem_cube_iff.1 hx) i
      have h1 : (x i).natAbs ≤ ⌊c * R⌋₊ := by omega
      calc ((x i).natAbs : ℝ) ≤ ⌊c * R⌋₊ := by exact_mod_cast h1
        _ ≤ c * R := Nat.floor_le (by positivity)
    have hsum : ((∑ i, (x i).natAbs : ℕ) : ℝ) ≤ D * (c * R) := by
      push_cast
      calc ∑ i, ((x i).natAbs : ℝ) ≤ ∑ _i : Fin D, c * R := sum_le_sum fun i _ => hxi i
        _ = D * (c * R) := by simp
    rw [hhdef]
    push_cast at hsum ⊢
    nlinarith
  -- `binom(h, m + 1) ≤ (eh/(m+1))^{m+1}` and `h ≤ (D+1)cR`
  have hchoose := Sec2.choose_le_exp_mul_div_pow h (m + 1) (by omega)
  have hm1' : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  calc (h.choose (m + 1) : ℝ) * δ
      ≤ (Real.exp 1 * h / ((m + 1 : ℕ) : ℝ)) ^ (m + 1) * δ :=
        mul_le_mul_of_nonneg_right hchoose hδ0
    _ = (Real.exp 1 * h * C₂ / R) ^ (m + 1) * A := by
        rw [hδdef, ← mul_assoc, ← mul_pow]
        congr 2
        field_simp
    _ ≤ α ^ (m + 1) * A := by
        refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ _) hA
        rw [div_le_iff₀ hR0]
        calc Real.exp 1 * h * C₂ ≤ Real.exp 1 * (((D : ℝ) + 1) * c * R) * C₂ := by gcongr
          _ = c * (Real.exp 1 * ((D : ℝ) + 1) * C₂) * R := by ring
          _ ≤ α * R := by gcongr
    _ ≤ α ^ m * A :=
        mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hα0.le hα1.le (by omega)) hA

/-- **(2.2)**: for `f` harmonic in `Q_{3R}` and `|ν| = s` with `1 ≤ s ≤ c₀ R`,
`‖D^ν f‖_{L^∞(Q_R)} ≤ C₁ R^{-d/2} ‖D^ν f‖_{L²(Q_{2R})} ≤ (C₂s/R)^s ‖f‖_{L̲²(Q_{3R})}` (the paper's
generic `C`, written as two constants). -/
theorem eq_2_2 (hd : 1 ≤ d) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ C₁ : ℝ, 0 < C₁ ∧ ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ (R : ℝ) (f : Pt d → ℝ),
      (∀ x ∈ cube d ⌊3 * R⌋₊, discreteLaplacian f x = 0) → ∀ ν : Fin d → ℕ, 1 ≤ ∑ i, ν i →
      ((∑ i, ν i : ℕ) : ℝ) ≤ c₀ * R →
      (∀ x ∈ cube d ⌊R⌋₊, |iterDiff ν f x| ≤
          C₁ * R ^ (-(d : ℝ) / 2) * l2Norm (cube d ⌊2 * R⌋₊) (iterDiff ν f)) ∧
        C₁ * R ^ (-(d : ℝ) / 2) * l2Norm (cube d ⌊2 * R⌋₊) (iterDiff ν f) ≤
          (C₂ * ((∑ i, ν i : ℕ) : ℝ) / R) ^ (∑ i, ν i) * avgL2 (cube d ⌊3 * R⌋₊) f := by
  obtain ⟨C, hC, hS⟩ := eq_2_1 hd
  obtain ⟨c₀, hc₀, C₁, hC₁, C₂, hC₂, h⟩ := eq_2_2_of_interior hd (lapOp d) hC hS
  refine ⟨c₀, hc₀, C₁, hC₁, C₂, hC₂, fun R f hf => h R f fun x hx => ?_⟩
  rw [lapOp_apply, hf x hx, mul_zero]

/-- **Lemma 2.1.** For every `α ∈ (0, 1)` there is `c = c(d, α) > 0` with the following property.
Let `R` be sufficiently large, let `1 ≤ m ≤ cR` be an integer, and let `f : ℤ^d → ℝ` be harmonic in
`Q_{3R}`. There is a real polynomial `P` of total degree at most `m` such that
`‖f - P‖_{L^∞(Q_{cR})} ≤ α^m ‖f‖_{L̲²(Q_{3R})}`. -/
theorem lemma_2_1 (hd : 1 ≤ d) :
    ∀ α : ℝ, 0 < α → α < 1 → ∃ c : ℝ, 0 < c ∧ ∃ R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R →
      ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ c * R → ∀ f : Pt d → ℝ,
        (∀ x ∈ cube d ⌊3 * R⌋₊, discreteLaplacian f x = 0) →
        ∃ P : MvPolynomial (Fin d) ℝ, P.totalDegree ≤ m ∧
          ∀ x ∈ cube d ⌊c * R⌋₊, |f x - evalZ P x| ≤ α ^ m * avgL2 (cube d ⌊3 * R⌋₊) f := by
  obtain ⟨C, hC, hS⟩ := eq_2_1 hd
  intro α hα0 hα1
  obtain ⟨c, hc, R₀, h⟩ := lemma_2_1_of_interior hd (lapOp d) hC hS α hα0 hα1
  refine ⟨c, hc, R₀, fun R hR m hm hmR f hf => h R hR m hm hmR f fun x hx => ?_⟩
  rw [lapOp_apply, hf x hx, mul_zero]

namespace Sec2

/-! ### Root counting for the weaker form of Theorem 1.2 -/

/-- A real polynomial of total degree at most `m`, evaluated on `ℤ^d`, has degree at most `m` in
the sense of finite differences. -/
theorem isPolyDeg_evalZ (P : MvPolynomial (Fin d) ℝ) {m : ℕ} (hP : P.totalDegree ≤ m) :
    IsPolyDeg m (evalZ P) := by
  have e : evalZ P = fun x : Pt d => ∑ e ∈ P.support, P.coeff e * ∏ i, ((x i : ℤ) : ℝ) ^ e i := by
    funext x
    exact MvPolynomial.eval_eq' _ _
  rw [e]
  refine Mask.isPolyDeg_sum _ fun e he => Mask.isPolyDeg_const_mul _ ?_
  refine IsPolyDeg.mono (Mask.isPolyDeg_monomial (fun i => e i)) ?_
  have := MvPolynomial.le_totalDegree he
  rw [Finsupp.sum_fintype _ _ (by simp)] at this
  omega

/-- If `|a - b| < 1`, `|a' - b'| < 1`, `|a|, |a'| ≥ 1` and `a a' < 0`, then `b b' < 0`. -/
theorem mul_neg_of_close {a a' b b' : ℝ} (hab : |a - b| < 1) (hab' : |a' - b'| < 1)
    (ha : 1 ≤ |a|) (ha' : 1 ≤ |a'|) (h : a * a' < 0) : b * b' < 0 := by
  have hne : a ≠ 0 := fun h0 => by rw [h0, abs_zero] at ha; linarith
  rw [abs_lt] at hab hab'
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have ha1 : a ≤ -1 := by rw [abs_of_neg hneg] at ha; linarith
    have ha'pos : 0 < a' := by
      by_contra hc
      push Not at hc
      nlinarith
    have ha'1 : 1 ≤ a' := by rwa [abs_of_pos ha'pos] at ha'
    exact mul_neg_of_neg_of_pos (by linarith) (by linarith)
  · have ha1 : 1 ≤ a := by rwa [abs_of_pos hpos] at ha
    have ha'neg : a' < 0 := by
      by_contra hc
      push Not at hc
      nlinarith
    have ha'1 : a' ≤ -1 := by rw [abs_of_neg ha'neg] at ha'; linarith
    exact mul_neg_of_pos_of_neg (by linarith) (by linarith)

end Sec2

/-- **The weaker form of Theorem 1.2** (the paragraph after Lemma 2.1): with `c` from Lemma 2.1 at
`α = 1/2`, `q = ⌊cN⌋` and `m = ⌊pq⌋`, if a fraction `p` of the edges in direction `e_j` in `Q_q`
satisfy (1.1), then `max_{Q_{3N}} |u| ≥ 2^m`, for `N` large. -/
theorem weak_growth (hd : 1 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∀ p : ℝ, 0 < p → p ≤ 1 → ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
      ∀ u : Pt d → ℝ, (∀ x, discreteLaplacian u x = 0) → ∀ j : Fin d,
        AtLeastFraction (edgesIn (cube d ⌊c * N⌋₊) j) (SignPair u j) p →
        ∃ x ∈ cube d ⌊3 * N⌋₊, (2 : ℝ) ^ ⌊p * (⌊c * N⌋₊ : ℝ)⌋₊ ≤ |u x| := by
  classical
  obtain ⟨c, hc, R₀, hL⟩ := lemma_2_1 hd (1 / 2) (by norm_num) (by norm_num)
  refine ⟨c, hc, fun p hp hp1 => ⟨max R₀ ((1 / p + 1) / c), fun N hN u hu j hfrac => ?_⟩⟩
  set q : ℕ := ⌊c * N⌋₊ with hq
  set m : ℕ := ⌊p * (q : ℝ)⌋₊ with hm
  -- `N` is large enough that `m ≥ 1`
  have hNR : R₀ ≤ N := le_trans (le_max_left _ _) hN
  have hN2 : (1 / p + 1) / c ≤ N := le_trans (le_max_right _ _) hN
  have hcN : 1 / p + 1 ≤ c * N := by rwa [div_le_iff₀ hc, mul_comm] at hN2
  have hqlt : c * N < q + 1 := Nat.lt_floor_add_one _
  have hq1p : 1 / p ≤ q := by linarith
  have hpq : 1 ≤ p * q := by rwa [div_le_iff₀ hp, mul_comm] at hq1p
  have hm1 : 1 ≤ m := Nat.le_floor (by simpa using hpq)
  have hm1r : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hmpq : (m : ℝ) ≤ p * q := Nat.floor_le (by positivity)
  have hp0 : (0 : ℝ) < 1 / p := by positivity
  have hqcN : (q : ℝ) ≤ c * N := Nat.floor_le (by linarith)
  have hq1 : 1 ≤ q := by exact_mod_cast (show (1 : ℝ) ≤ q by nlinarith)
  have hmcN : (m : ℝ) ≤ c * N := by nlinarith
  by_contra hcon
  push Not at hcon
  -- the polynomial of Lemma 2.1 with `α = 1/2`
  obtain ⟨P, hPdeg, hP⟩ := hL N hNR m hm1 hmcN u (fun x _ => hu x)
  have hQne : (cube d ⌊3 * N⌋₊).Nonempty := ⟨0, Sec2.zero_mem_cube _⟩
  have havg : avgL2 (cube d ⌊3 * N⌋₊) u < 2 ^ m := by
    unfold avgL2
    rw [Real.sqrt_lt' (by positivity)]
    have hcard : (0 : ℝ) < (cube d ⌊3 * N⌋₊).card := by exact_mod_cast hQne.card_pos
    rw [inv_mul_lt_iff₀ hcard]
    calc ∑ x ∈ cube d ⌊3 * N⌋₊, u x ^ 2 < ∑ _x ∈ cube d ⌊3 * N⌋₊, ((2 : ℝ) ^ m) ^ 2 :=
          sum_lt_sum_of_nonempty hQne fun x hx => by
            rw [← sq_abs]
            exact pow_lt_pow_left₀ (hcon x hx) (abs_nonneg _) two_ne_zero
      _ = ((cube d ⌊3 * N⌋₊).card : ℝ) * ((2 : ℝ) ^ m) ^ 2 := by
          rw [sum_const, nsmul_eq_mul]
  -- `P` differs from `u` by less than one on `Q_q`
  have hclose : ∀ x ∈ cube d q, |u x - evalZ P x| < 1 := by
    intro x hx
    calc |u x - evalZ P x| ≤ (1 / 2) ^ m * avgL2 (cube d ⌊3 * N⌋₊) u := hP x hx
      _ < (1 / 2) ^ m * 2 ^ m := mul_lt_mul_of_pos_left havg (by positivity)
      _ = 1 := by rw [← mul_pow]; norm_num
  set E := edgesIn (cube d q) j with hE
  set G := E.filter (SignPair u j) with hG
  have hGE : G ⊆ E := filter_subset _ _
  -- on the edges satisfying (1.1), `P` has opposite, nonzero signs at the endpoints
  have hPsign : ∀ x ∈ G, evalZ P x * evalZ P (x + unitVec j) < 0 := by
    intro x hx
    rw [hG, mem_filter, hE, edgesIn, mem_filter] at hx
    obtain ⟨⟨hxq, hxq'⟩, hs1, hs2, hs3⟩ := hx
    exact Sec2.mul_neg_of_close (hclose x hxq) (hclose _ hxq') hs2 hs3 hs1
  -- lines in direction `e_j`, indexed by `x ↦ x` with `x_j` replaced by `0`
  set π : Pt d → Pt d := fun x => Function.update x j 0 with hπ
  set L := E.image π with hLdef
  have hE0 : (0 : Pt d) ∈ E := by
    rw [hE, edgesIn, mem_filter]
    refine ⟨Sec2.zero_mem_cube q, ?_⟩
    have := Sec2.add_unitVec_mem_cube (Sec2.zero_mem_cube (d := d) (q - 1)) j
    rwa [Nat.sub_add_cancel hq1] at this
  -- some line contains at least a fraction `p` of its edges satisfying (1.1)
  obtain ⟨y, hyL, hy⟩ : ∃ y ∈ L, p * ((E.filter fun x => π x = y).card : ℝ) ≤
      ((G.filter fun x => π x = y).card : ℝ) := by
    by_contra hno
    push Not at hno
    have hLne : L.Nonempty := ⟨π 0, mem_image_of_mem π hE0⟩
    have h1 : (G.card : ℝ) = ∑ y ∈ L, ((G.filter fun x => π x = y).card : ℝ) := by
      rw [card_eq_sum_card_fiberwise (fun x hx => mem_image_of_mem π (hGE hx))]
      push_cast
      rfl
    have h2 : (E.card : ℝ) = ∑ y ∈ L, ((E.filter fun x => π x = y).card : ℝ) := by
      rw [card_eq_sum_card_fiberwise (fun x hx => mem_image_of_mem π hx)]
      push_cast
      rfl
    have h3 : (G.card : ℝ) < p * E.card := by
      rw [h1, h2, mul_sum]
      exact sum_lt_sum_of_nonempty hLne hno
    have h4 : p * (E.card : ℝ) ≤ G.card := hfrac
    linarith
  obtain ⟨x₀, hx₀E, hyx⟩ := mem_image.1 hyL
  have hx₀c := Sec2.mem_cube_iff.1 (mem_filter.1 hx₀E).1
  have hyj : y j = 0 := by rw [← hyx]; simp [hπ]
  have hyi : ∀ i, -(q : ℤ) ≤ y i ∧ y i ≤ q := by
    intro i
    rw [← hyx]
    by_cases hi : i = j
    · subst hi; simp [hπ]
    · simp only [hπ, Function.update_of_ne hi]; exact hx₀c i
  have hupd_mem : ∀ t : ℤ, -(q : ℤ) ≤ t → t ≤ q → Function.update y j t ∈ cube d q := by
    intro t h1 h2
    refine Sec2.mem_cube_iff.2 fun i => ?_
    by_cases hi : i = j
    · subst hi; simp only [Function.update_self]; exact ⟨h1, h2⟩
    · rw [Function.update_of_ne hi]; exact hyi i
  have hπupd : ∀ t : ℤ, π (Function.update y j t) = y := by
    intro t
    simp only [hπ]
    rw [Function.update_idem, Function.update_eq_self_iff.2 hyj.symm]
  -- the line through `y` has `2q` edges
  have hFy : (2 * q : ℝ) ≤ ((E.filter fun x => π x = y).card : ℝ) := by
    have hsub : ((Ico (-(q : ℤ)) q).image fun t => Function.update y j t) ⊆
        E.filter fun x => π x = y := by
      intro x hx
      obtain ⟨t, ht, rfl⟩ := mem_image.1 hx
      rw [mem_Ico] at ht
      rw [mem_filter, hE, edgesIn, mem_filter]
      refine ⟨⟨hupd_mem t (by omega) (by omega), ?_⟩, hπupd t⟩
      rw [← Roots.update_add_one]
      exact hupd_mem (t + 1) (by omega) (by omega)
    have hcard := card_le_card hsub
    rw [card_image_of_injective _ (Function.update_injective y j), Int.card_Ico] at hcard
    have : ((q : ℤ) - -(q : ℤ)).toNat = 2 * q := by omega
    rw [this] at hcard
    exact_mod_cast hcard
  -- so it has at least `2pq ≥ 2m > m` sign changes of `P`, more than its degree allows
  set Gy := G.filter fun x => π x = y with hGy
  have hGy_eq : ∀ x ∈ Gy, x = Function.update y j (x j) := by
    intro x hx
    have hπx : π x = y := (mem_filter.1 hx).2
    rw [← hπx]
    simp only [hπ]
    rw [Function.update_idem, Function.update_eq_self]
  set T := Gy.image fun x => x j with hT
  have hTcard : T.card = Gy.card := card_image_of_injOn fun x hx x' hx' hxx => by
    rw [hGy_eq x hx, hGy_eq x' hx']
    rw [hxx]
  have hTsign : ∀ t ∈ T,
      evalZ P (Function.update y j t) * evalZ P (Function.update y j (t + 1)) < 0 := by
    intro t ht
    obtain ⟨x, hx, rfl⟩ := mem_image.1 ht
    rw [Roots.update_add_one, ← hGy_eq x hx]
    exact hPsign x (mem_filter.1 hx).1
  have hTle := card_sign_changes_le (Sec2.isPolyDeg_evalZ P hPdeg) y j T hTsign
  have hTle' : (T.card : ℝ) ≤ m := by exact_mod_cast hTle
  rw [hTcard] at hTle'
  nlinarith

end StationaryHarmonic.Homogenization
