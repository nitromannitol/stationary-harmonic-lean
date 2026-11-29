import StationaryHarmonic.LSA.Defs
import StationaryHarmonic.PolyDeg
import StationaryHarmonic.Mask

/-!
# Newton interpolation from a corner

The numbers in this file (Lemma 3.1, (3.4)) are those of the text this proof was first written from, not of the paper.

Proof of Lemma 3.1, Step 4. Let `y = (-q, …, -q)` and `x ∈ Q_q`. Write
`T^{x-y} = Π_j (I + D_j)^{x_j - y_j}` as a product of `H = |x - y|_1 ≤ 2dq` factors `I + D_j` in a
fixed order and expand. The terms with fewer than `m` factors `D_j` add up to the Newton polynomial
`P(x) = Σ_{|β| < m} D^β v(y) Π_j C(x_j - y_j, β_j)`, of total degree `< m`. Group the other terms by
the positions of their first `m` factors `D_j`: each group equals `D^β v(z)` with `|β| = m` and
`y ≤ z ≤ x` coordinatewise, so `z ∈ Q_q`; there are `C(H, m) ≤ C(2dq, m)` groups.

In the formalization the expansion is organised as an induction on `H`: peeling one factor
`T^{e_j} = I + D_j` gives `v(y + c + e_j) = v(y + c) + D_j v(y + c)`, and the Newton sum obeys the
same recursion (`Newton.newtonSum_add_single`, Pascal's rule), so the remainders add and their
bounds `C(H - 1, m) δ + C(H - 1, m - 1) δ = C(H, m) δ` follow Pascal's rule too.
-/

noncomputable section

open Finset

namespace StationaryHarmonic.LSA

variable {d : ℕ}

namespace Newton

/-! ### Commuting differences -/

theorem fwdDiff_comm (i j : Fin d) (u : Pt d → ℝ) :
    fwdDiff i (fwdDiff j u) = fwdDiff j (fwdDiff i u) := by
  funext x
  simp only [fwdDiff]
  rw [add_right_comm x (unitVec i) (unitVec j)]
  ring

theorem commute_fwdDiff (i j : Fin d) : Function.Commute (fwdDiff i) (fwdDiff j) :=
  fun u => fwdDiff_comm i j u

/-- The fold defining `iterDiff`, over an arbitrary list of directions. -/
def foldDiff (l : List (Fin d)) (β : Fin d → ℕ) (u : Pt d → ℝ) : Pt d → ℝ :=
  l.foldr (fun j g => (fwdDiff j)^[β j] g) u

theorem foldDiff_cons (i : Fin d) (l : List (Fin d)) (β : Fin d → ℕ) (u : Pt d → ℝ) :
    foldDiff (i :: l) β u = (fwdDiff i)^[β i] (foldDiff l β u) := rfl

theorem iterDiff_eq_foldDiff (β : Fin d → ℕ) (u : Pt d → ℝ) :
    iterDiff β u = foldDiff (List.finRange d) β u := rfl

theorem foldDiff_zero (l : List (Fin d)) (u : Pt d → ℝ) : foldDiff l 0 u = u := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [foldDiff_cons, ih]; rfl

theorem iterDiff_zero (u : Pt d → ℝ) : iterDiff 0 u = u := foldDiff_zero _ u

theorem foldDiff_fwdDiff (l : List (Fin d)) (β : Fin d → ℕ) (j : Fin d) (u : Pt d → ℝ) :
    foldDiff l β (fwdDiff j u) = fwdDiff j (foldDiff l β u) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [foldDiff_cons, foldDiff_cons, ih]
    exact (Function.Commute.iterate_left (commute_fwdDiff i j) (β i)) _

theorem foldDiff_add_single (j : Fin d) (l : List (Fin d)) (β : Fin d → ℕ) (u : Pt d → ℝ) :
    foldDiff l (β + Pi.single j 1) u = (fwdDiff j)^[l.count j] (foldDiff l β u) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [foldDiff_cons, foldDiff_cons, ih, List.count_cons]
    by_cases h : i = j
    · subst h
      simp only [Pi.add_apply, Pi.single_eq_same, beq_self_eq_true, if_true]
      simp only [← Function.iterate_add_apply]
      congr 1
      omega
    · have hb : (β + Pi.single j 1 : Fin d → ℕ) i = β i := by simp [Pi.single_eq_of_ne h]
      have hbe : (i == j) = false := by simpa using h
      rw [hb, hbe]
      simp only [Bool.false_eq_true, if_false, Nat.add_zero]
      exact (Function.Commute.iterate_iterate (commute_fwdDiff i j) (β i) (l.count j)) _

theorem iterDiff_add_single (β : Fin d → ℕ) (j : Fin d) (u : Pt d → ℝ) :
    iterDiff (β + Pi.single j 1) u = fwdDiff j (iterDiff β u) := by
  rw [iterDiff_eq_foldDiff, foldDiff_add_single,
    List.count_eq_one_of_mem (List.nodup_finRange d) (List.mem_finRange j)]
  rfl

/-- `D^β D_j v = D^{β + e_j} v`. -/
theorem iterDiff_fwdDiff (β : Fin d → ℕ) (j : Fin d) (u : Pt d → ℝ) :
    iterDiff β (fwdDiff j u) = iterDiff (β + Pi.single j 1) u := by
  rw [iterDiff_add_single]
  exact foldDiff_fwdDiff _ _ _ _

/-! ### Multi-indices -/

theorem sum_add_single (β : Fin d → ℕ) (j : Fin d) :
    ∑ i, (β + Pi.single j 1 : Fin d → ℕ) i = ∑ i, β i + 1 := by
  simp [Finset.sum_add_distrib]

theorem sub_add_single {β : Fin d → ℕ} {j : Fin d} (h : 1 ≤ β j) :
    β - Pi.single j 1 + Pi.single j 1 = β := by
  funext i
  by_cases hi : i = j
  · subst hi; simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]; omega
  · simp [Pi.single_eq_of_ne hi]

theorem add_single_sub_single (β : Fin d → ℕ) (j : Fin d) :
    β + Pi.single j 1 - Pi.single j 1 = β := by
  funext i; simp

/-- Multi-indices of total order `< m`. -/
def lowIdx (d m : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ => range m).filter fun β => ∑ i, β i < m

theorem mem_lowIdx {m : ℕ} {β : Fin d → ℕ} : β ∈ lowIdx d m ↔ ∑ i, β i < m := by
  simp only [lowIdx, mem_filter, Fintype.mem_piFinset, mem_range]
  exact ⟨fun h => h.2, fun h => ⟨fun i => lt_of_le_of_lt
    (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)) h, h⟩⟩

/-! ### The Newton sum -/

/-- The Newton sum `Σ_{|β| < m} (Π_i C(c_i, β_i)) D^β v(y)`, the Newton polynomial at `y + c`. -/
def newtonSum (y : Pt d) (m : ℕ) (v : Pt d → ℝ) (c : Fin d → ℕ) : ℝ :=
  ∑ β ∈ lowIdx d m, (∏ i, ((c i).choose (β i) : ℝ)) * iterDiff β v y

theorem newtonSum_zero_order (y : Pt d) (v : Pt d → ℝ) (c : Fin d → ℕ) :
    newtonSum y 0 v c = 0 := by
  unfold newtonSum
  refine Finset.sum_eq_zero fun β hβ => ?_
  exact absurd (mem_lowIdx.1 hβ) (Nat.not_lt_zero _)

theorem newtonSum_zero (y : Pt d) (m : ℕ) (v : Pt d → ℝ) : newtonSum y (m + 1) v 0 = v y := by
  unfold newtonSum
  rw [Finset.sum_eq_single (0 : Fin d → ℕ)]
  · simp [iterDiff_zero]
  · intro β _ hβ
    obtain ⟨i, hi⟩ : ∃ i, β i ≠ 0 := by
      by_contra h
      push Not at h
      exact hβ (funext h)
    rw [Finset.prod_eq_zero (mem_univ i), zero_mul]
    simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hi)]
  · intro h
    exact absurd (mem_lowIdx.2 (by simp)) h

/-- Pascal's rule for the product of binomial coefficients. -/
theorem prod_choose_add_single (c β : Fin d → ℕ) (j : Fin d) :
    (∏ i, (((c + Pi.single j 1 : Fin d → ℕ) i).choose (β i) : ℝ)) = (∏ i, ((c i).choose (β i) : ℝ)) +
      if 1 ≤ β j then ∏ i, ((c i).choose ((β - Pi.single j 1 : Fin d → ℕ) i) : ℝ) else 0 := by
  rw [← Finset.mul_prod_erase univ _ (mem_univ j), ← Finset.mul_prod_erase univ _ (mem_univ j)]
  have h1 : ∏ i ∈ univ.erase j, (((c + Pi.single j 1 : Fin d → ℕ) i).choose (β i) : ℝ) =
      ∏ i ∈ univ.erase j, ((c i).choose (β i) : ℝ) := by
    refine prod_congr rfl fun i hi => ?_
    rw [Pi.add_apply, Pi.single_eq_of_ne (ne_of_mem_erase hi), add_zero]
  rw [h1]
  split_ifs with hb
  · rw [← Finset.mul_prod_erase univ _ (mem_univ j)]
    have h2 : ∏ i ∈ univ.erase j, ((c i).choose ((β - Pi.single j 1 : Fin d → ℕ) i) : ℝ) =
        ∏ i ∈ univ.erase j, ((c i).choose (β i) : ℝ) := by
      refine prod_congr rfl fun i hi => ?_
      rw [Pi.sub_apply, Pi.single_eq_of_ne (ne_of_mem_erase hi), Nat.sub_zero]
    rw [h2, ← add_mul]
    congr 1
    simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
    obtain ⟨k, hk⟩ : ∃ k, β j = k + 1 := ⟨β j - 1, by omega⟩
    rw [hk, Nat.choose_succ_succ', Nat.add_sub_cancel]
    push_cast
    ring
  · have : β j = 0 := by omega
    simp [this]

/-- Pascal's rule for the Newton sum: one more step in direction `j`. -/
theorem newtonSum_add_single (y : Pt d) (m : ℕ) (v : Pt d → ℝ) (c : Fin d → ℕ) (j : Fin d) :
    newtonSum y (m + 1) v (c + Pi.single j 1) =
      newtonSum y (m + 1) v c + newtonSum y m (fwdDiff j v) c := by
  unfold newtonSum
  simp_rw [prod_choose_add_single, add_mul, sum_add_distrib]
  congr 1
  simp_rw [ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun β => β - Pi.single j 1) (fun β => β + Pi.single j 1)
    ?_ ?_ ?_ ?_ ?_
  · intro β hβ
    rw [mem_filter, mem_lowIdx] at hβ
    rw [mem_lowIdx]
    have := sum_add_single (β - Pi.single j 1) j
    rw [sub_add_single hβ.2] at this
    omega
  · intro β hβ
    rw [mem_lowIdx] at hβ
    rw [mem_filter, mem_lowIdx, sum_add_single]
    refine ⟨by omega, ?_⟩
    simp
  · intro β hβ
    rw [mem_filter] at hβ
    exact sub_add_single hβ.2
  · intro β _
    exact add_single_sub_single β j
  · intro β hβ
    rw [mem_filter] at hβ
    rw [iterDiff_fwdDiff, sub_add_single hβ.2]

/-! ### The remainder -/

/-- The remainder of Newton interpolation: if all differences of order `m` are bounded by `δ` on
the box `y ≤ z ≤ y + c`, then `|v(y + c) - newtonSum| ≤ C(|c|, m) δ`. -/
theorem remainder (y : Pt d) (δ : ℝ) (n : ℕ) : ∀ (c : Fin d → ℕ), ∑ i, c i = n →
    ∀ (m : ℕ) (v : Pt d → ℝ),
    (∀ β : Fin d → ℕ, ∑ i, β i = m → ∀ z : Pt d, (∀ i, y i ≤ z i ∧ z i ≤ y i + c i) →
      |iterDiff β v z| ≤ δ) →
    |v (fun i => y i + c i) - newtonSum y m v c| ≤ (n.choose m : ℝ) * δ := by
  induction n with
  | zero =>
    intro c hc m v hv
    have hc0 : c = 0 := funext fun i => (Finset.sum_eq_zero_iff.1 hc) i (mem_univ i)
    subst hc0
    have hy : (fun i => y i + (((0 : Fin d → ℕ) i : ℕ) : ℤ)) = y := by funext i; simp
    rw [hy]
    rcases m with _ | m
    · rw [newtonSum_zero_order, sub_zero, Nat.choose_zero_right, Nat.cast_one, one_mul]
      have := hv 0 (by simp) y (fun i => by simp)
      rwa [iterDiff_zero] at this
    · rw [newtonSum_zero, sub_self, abs_zero, Nat.choose_zero_succ, Nat.cast_zero, zero_mul]
  | succ n ih =>
    intro c hc m v hv
    rcases m with _ | m
    · rw [newtonSum_zero_order, sub_zero, Nat.choose_zero_right, Nat.cast_one, one_mul]
      have := hv 0 (by simp) _ (fun i => ⟨by simp, le_rfl⟩)
      rwa [iterDiff_zero] at this
    · obtain ⟨j, hj⟩ : ∃ j, c j ≠ 0 := by
        by_contra h
        push Not at h
        simp [h] at hc
      obtain ⟨c', rfl⟩ : ∃ c', c = c' + Pi.single j 1 :=
        ⟨c - Pi.single j 1, (sub_add_single (Nat.one_le_iff_ne_zero.2 hj)).symm⟩
      have hsum : ∑ i, c' i = n := by rw [sum_add_single] at hc; omega
      have hle : ∀ i, (c' i : ℤ) ≤ ((c' + Pi.single j 1 : Fin d → ℕ) i : ℕ) := fun i => by
        exact_mod_cast (show c' i ≤ (c' + Pi.single j 1 : Fin d → ℕ) i by simp)
      rw [newtonSum_add_single]
      have hpt : (fun i => y i + (((c' + Pi.single j 1 : Fin d → ℕ) i : ℕ) : ℤ)) =
          (fun i => y i + (c' i : ℤ)) + unitVec j := by
        funext i
        by_cases hi : i = j
        · subst hi; simp [unitVec]; ring
        · simp [unitVec, Pi.single_eq_of_ne hi]
      have hv' : v ((fun i => y i + (c' i : ℤ)) + unitVec j) =
          v (fun i => y i + (c' i : ℤ)) + fwdDiff j v (fun i => y i + (c' i : ℤ)) := by
        simp only [fwdDiff]; ring
      rw [hpt, hv']
      have e1 := ih c' hsum (m + 1) v (fun β hβ z hz => hv β hβ z fun i =>
        ⟨(hz i).1, (hz i).2.trans (by have := hle i; omega)⟩)
      have e2 := ih c' hsum m (fwdDiff j v) (fun β hβ z hz => by
        rw [iterDiff_fwdDiff]
        exact hv _ (by rw [sum_add_single, hβ]) z fun i =>
          ⟨(hz i).1, (hz i).2.trans (by have := hle i; omega)⟩)
      calc |v (fun i => y i + (c' i : ℤ)) + fwdDiff j v (fun i => y i + (c' i : ℤ)) -
            (newtonSum y (m + 1) v c' + newtonSum y m (fwdDiff j v) c')|
          = |(v (fun i => y i + (c' i : ℤ)) - newtonSum y (m + 1) v c') +
            (fwdDiff j v (fun i => y i + (c' i : ℤ)) - newtonSum y m (fwdDiff j v) c')| := by
            ring_nf
        _ ≤ |v (fun i => y i + (c' i : ℤ)) - newtonSum y (m + 1) v c'| +
            |fwdDiff j v (fun i => y i + (c' i : ℤ)) - newtonSum y m (fwdDiff j v) c'| :=
            abs_add_le _ _
        _ ≤ (n.choose (m + 1) : ℝ) * δ + (n.choose m : ℝ) * δ := add_le_add e1 e2
        _ = ((n + 1).choose (m + 1) : ℝ) * δ := by
            rw [Nat.choose_succ_succ', Nat.cast_add]; ring

/-! ### The Newton polynomial -/

/-- The real binomial polynomial `t ↦ t (t - 1) ⋯ (t - k + 1) / k!`. -/
def binomR (t : ℝ) (k : ℕ) : ℝ := (∏ l ∈ range k, (t - l)) / k.factorial

theorem binomR_nat (n k : ℕ) : binomR n k = n.choose k := by
  rw [binomR, Nat.cast_choose_eq_descPochhammer_div, descPochhammer_eval_eq_prod_range]

theorem isPolyDeg_binomR (i : Fin d) (a : ℝ) (k : ℕ) :
    IsPolyDeg k (fun x : Pt d => binomR ((x i : ℝ) - a) k) := by
  have hprod : IsPolyDeg k (fun x : Pt d => ∏ l ∈ range k, ((x i : ℝ) - a - l)) := by
    induction k with
    | zero => simpa using Mask.isPolyDeg_const 0 (1 : ℝ)
    | succ k ih =>
      simp only [prod_range_succ]
      have hlin : IsPolyDeg 1 (fun x : Pt d => (x i : ℝ) - a - k) := by
        have := Mask.isPolyDeg_add (Mask.isPolyDeg_coord i) (Mask.isPolyDeg_const 1 (-a - k))
        convert this using 1
        funext x
        ring
      exact IsPolyDeg.mul ih hlin
  have := Mask.isPolyDeg_const_mul (1 / (k.factorial : ℝ)) hprod
  convert this using 1
  funext x
  rw [binomR]
  ring

theorem isPolyDeg_prod (s : Finset (Fin d)) (e : Fin d → ℕ) (F : Fin d → Pt d → ℝ)
    (hF : ∀ i ∈ s, IsPolyDeg (e i) (F i)) :
    IsPolyDeg (∑ i ∈ s, e i) (fun x => ∏ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Mask.isPolyDeg_const 0 (1 : ℝ)
  | insert a s ha ih =>
    simp only [sum_insert ha, prod_insert ha]
    exact IsPolyDeg.mul (hF a (mem_insert_self a s)) (ih fun i hi => hF i (mem_insert_of_mem hi))

end Newton

open Newton in
/-- Newton interpolation: if all differences of order `m` of `v` are bounded by `δ` on `Q_q`, then
`v` is within `C(2dq, m) δ` of a polynomial of total degree at most `m - 1` on `Q_q`. -/
theorem newton (q m : ℕ) (hm : 1 ≤ m) (v : Pt d → ℝ) (δ : ℝ)
    (hδ : ∀ β : Fin d → ℕ, ∑ i, β i = m → ∀ z ∈ cube d q, |iterDiff β v z| ≤ δ) :
    ∃ P : Pt d → ℝ, IsPolyDeg (m - 1) P ∧
      ∀ x ∈ cube d q, |v x - P x| ≤ ((2 * d * q).choose m : ℝ) * δ := by
  set y : Pt d := fun _ => -(q : ℤ) with hy
  refine ⟨fun x => ∑ β ∈ lowIdx d m, iterDiff β v y * ∏ i, binomR ((x i : ℝ) - (y i : ℝ)) (β i),
    ?_, ?_⟩
  · apply Mask.isPolyDeg_sum
    intro β hβ
    apply Mask.isPolyDeg_const_mul
    refine IsPolyDeg.mono (isPolyDeg_prod univ β _ fun i _ => isPolyDeg_binomR i _ _) ?_
    have := mem_lowIdx.1 hβ
    omega
  · intro x hx
    have hxi : ∀ i, -(q : ℤ) ≤ x i ∧ x i ≤ q := fun i => by
      have := Fintype.mem_piFinset.1 hx i
      simpa using this
    set c : Fin d → ℕ := fun i => (x i + q).toNat with hc
    have hyc : ∀ i, y i + (c i : ℤ) = x i := fun i => by
      have := hxi i
      simp only [hc, hy]
      omega
    have hcx : (fun i => y i + (c i : ℤ)) = x := funext hyc
    have hP : (∑ β ∈ lowIdx d m, iterDiff β v y * ∏ i, binomR ((x i : ℝ) - (y i : ℝ)) (β i)) =
        newtonSum y m v c := by
      unfold newtonSum
      refine sum_congr rfl fun β _ => ?_
      rw [mul_comm]
      congr 1
      refine prod_congr rfl fun i _ => ?_
      have : ((x i : ℝ) - (y i : ℝ)) = ((c i : ℕ) : ℝ) := by
        rw [← hyc i]; push_cast; ring
      rw [this, binomR_nat]
    have hbound := remainder y δ (∑ i, c i) c rfl m v (fun β hβ z hz => hδ β hβ z (by
      simp only [cube, Fintype.mem_piFinset, mem_Icc]
      intro i
      have h1 := hz i
      have h2 := hxi i
      have h3 := hyc i
      simp only [hy] at h1 h3
      omega))
    rw [hcx, ← hP] at hbound
    have hsum : ∑ i, c i ≤ 2 * d * q := by
      calc ∑ i, c i ≤ ∑ _i : Fin d, 2 * q := sum_le_sum fun i _ => by
            have := hxi i
            simp only [hc]
            omega
        _ = 2 * d * q := by simp [sum_const, card_univ, Fintype.card_fin]; ring
    rcases Nat.eq_zero_or_pos d with hd | hd
    · subst hd
      simpa using hbound
    · have h0 : (0 : Pt d) ∈ cube d q := by
        simp only [cube, Fintype.mem_piFinset, mem_Icc]
        intro i
        simp
      have hδ0 : 0 ≤ δ := le_trans (abs_nonneg _)
        (hδ (Pi.single ⟨0, hd⟩ m) (by simp) 0 h0)
      calc |v x - _| ≤ ((∑ i, c i).choose m : ℝ) * δ := hbound
        _ ≤ ((2 * d * q).choose m : ℝ) * δ :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_choose m hsum) hδ0

end StationaryHarmonic.LSA
