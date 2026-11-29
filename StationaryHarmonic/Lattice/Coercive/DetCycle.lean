import StationaryHarmonic.Lattice.Coercive.Cycles

/-!
# `det (I - P)` for a matrix with one entry in each row (helper for `Lattice/Coercive.lean`)

Helper for the matrix-tree proof of Lemma 4.1, in which (4.1) is the oriented sum over choices of one edge out of every vertex (a display of that proof, not of the paper). Expanding
`det H` by multilinearity in the rows gives a sum over the choices `σ` of one edge out of every vertex
of `G/ℤ^d` of `a(σ) det (I - P_σ)`, where `P_σ` has the single entry `T_{y(σ i)}` in row `i`, column
`crsfSucc σ i`. Here: for any self-map `s` and weights `t` in a commutative ring,
`det (I - P) = Π_C (1 - Π_{i ∈ C} t_i)` over the cycles `C` of `s` (`det_one_sub_funMat`): vertices off
the cycles contribute `1`, and a cycle contributes `1 - Π_{i ∈ C} t_i`. The proof removes the weights
one at a time by row operations (induction on the number of nonzero `t_i`).
-/

noncomputable section

open Finset Function Matrix

namespace StationaryHarmonic.Lattice.CoerciveAux

variable {ι : Type} [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R]

/-- The matrix with the single entry `t i` in row `i`, column `s i`. -/
def funMat (s : ι → ι) (t : ι → R) : Matrix ι ι R := fun i j => if j = s i then t i else 0

omit [Fintype ι] in
theorem one_sub_funMat_row (s : ι → ι) (t : ι → R) (i : ι) :
    (1 - funMat s t) i = Pi.single i 1 - t i • Pi.single (s i) 1 := by
  funext j
  have e1 : (1 : Matrix ι ι R) i j = (Pi.single i (1 : R) : ι → R) j := by
    rw [Matrix.one_apply, Pi.single_apply]
    by_cases h : i = j
    · subst h; simp
    · rw [if_neg h, if_neg (Ne.symm h)]
  have e2 : funMat s t i j = t i * (Pi.single (s i) (1 : R) : ι → R) j := by
    show (if j = s i then t i else 0) = _
    rw [Pi.single_apply]
    split_ifs <;> simp
  rw [Matrix.sub_apply, e1, e2, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]

/-- A row operation: for `a ≠ i`, replacing row `i` of `I - P` by `e_a` or by `t_a e_{s a}` gives
the same determinant. -/
theorem det_updateRow_single (s : ι → ι) (t : ι → R) {i a : ι} (ha : a ≠ i) :
    ((1 - funMat s t).updateRow i (Pi.single a 1)).det =
      t a * ((1 - funMat s t).updateRow i (Pi.single (s a) 1)).det := by
  have h : Pi.single a (1 : R) = (1 - funMat s t) a + t a • Pi.single (s a) 1 := by
    rw [one_sub_funMat_row]; abel
  rw [h, det_updateRow_add, det_updateRow_smul, det_updateRow_eq_zero ha, zero_add]

/-- The row operation along the forward orbit of `i`, as long as it does not return to `i`. -/
theorem det_updateRow_iterate (s : ι → ι) (t : ι → R) (i : ι) (K : ℕ)
    (hK : ∀ m, 1 ≤ m → m ≤ K → s^[m] i ≠ i) :
    ((1 - funMat s t).updateRow i (Pi.single (s i) 1)).det =
      (∏ m ∈ range K, t (s^[m + 1] i)) *
        ((1 - funMat s t).updateRow i (Pi.single (s^[K + 1] i) 1)).det := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [ih (fun m h1 h2 => hK m h1 (by omega)), prod_range_succ, mul_assoc,
      det_updateRow_single s t (hK (K + 1) (by omega) le_rfl), ← iterate_succ_apply' s]

/-- Setting `t i` to `0`: `det (I - P) = det (I - P') - t_i det (I - P' with row i := e_{s i})`. -/
theorem det_one_sub_funMat_update (s : ι → ι) (t : ι → R) (i : ι) :
    (1 - funMat s t).det = (1 - funMat s (update t i 0)).det -
      t i * ((1 - funMat s (update t i 0)).updateRow i (Pi.single (s i) 1)).det := by
  set t' := update t i 0 with ht'
  have hrow : (1 - funMat s t') i = Pi.single i 1 := by
    rw [one_sub_funMat_row]; simp [t']
  have h1 : 1 - funMat s t =
      (1 - funMat s t').updateRow i (Pi.single i 1 + (-t i) • Pi.single (s i) 1) := by
    funext j
    by_cases hj : j = i
    · subst hj
      rw [updateRow_self, one_sub_funMat_row, neg_smul, ← sub_eq_add_neg]
    · rw [updateRow_ne hj, one_sub_funMat_row, one_sub_funMat_row, ht', update_of_ne hj]
  rw [h1, det_updateRow_add, det_updateRow_smul, ← hrow, updateRow_eq_self, neg_mul,
    ← sub_eq_add_neg]

/-- `det (I - P) = Π_C (1 - Π_{i ∈ C} t_i)`, the product over the cycles of `s`. -/
theorem det_one_sub_funMat (s : ι → ι) (t : ι → R) :
    (1 - funMat s t).det = ∏ C ∈ cycSet s, (1 - ∏ i ∈ C, t i) := by
  classical
  suffices H : ∀ n, ∀ t : ι → R, (univ.filter fun i => t i ≠ 0).card = n →
      (1 - funMat s t).det = ∏ C ∈ cycSet s, (1 - ∏ i ∈ C, t i) from H _ t rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro t hn
  by_cases h0 : ∀ i, t i = 0
  · have : funMat s t = 0 := by funext i j; simp [funMat, h0]
    rw [this, sub_zero, det_one]
    symm
    refine prod_eq_one fun C hC => ?_
    obtain ⟨i, hi⟩ := nonempty_of_mem_cycSet hC
    rw [prod_eq_zero hi (h0 i), sub_zero]
  -- removing one nonzero weight lowers the count
  have hcard : ∀ i, t i ≠ 0 → (univ.filter fun j => update t i 0 j ≠ 0).card < n := by
    intro i hti
    rw [← hn]
    apply card_lt_card
    rw [ssubset_iff_of_subset]
    · exact ⟨i, by simp [hti], by simp⟩
    · intro j hj
      simp only [mem_filter, mem_univ, true_and] at hj ⊢
      rcases eq_or_ne j i with rfl | h
      · simp at hj
      · rwa [update_of_ne h] at hj
  by_cases hper : ∃ i ∈ periodicPts s, t i ≠ 0
  · -- a weight on a cycle: the row operations go around the cycle
    obtain ⟨i, hi, hti⟩ := hper
    set t' := update t i 0 with ht'
    have IH := ih _ (hcard i hti) t' rfl
    have hp : 0 < minimalPeriod s i := minimalPeriod_pos_of_mem_periodicPts hi
    have hne : ∀ m, 1 ≤ m → m < minimalPeriod s i → s^[m] i ≠ i := fun m h1 h2 =>
      not_isPeriodicPt_of_pos_of_lt_minimalPeriod (by omega) h2
    have hrow : (1 - funMat s t') i = Pi.single i 1 := by
      rw [one_sub_funMat_row]; simp [t']
    have hiter := det_updateRow_iterate s t' i (minimalPeriod s i - 1)
      (fun m h1 h2 => hne m h1 (by omega))
    rw [Nat.sub_add_cancel hp, iterate_minimalPeriod, ← hrow, updateRow_eq_self] at hiter
    have hQ' : ∏ C ∈ cycSet s, (1 - ∏ j ∈ C, t' j) =
        ∏ C ∈ (cycSet s).erase (orb s i), (1 - ∏ j ∈ C, t j) := by
      rw [← mul_prod_erase _ _ (orb_mem_cycSet hi),
        prod_eq_zero (self_mem_orb s i) (by simp [t']), sub_zero, one_mul]
      refine prod_congr rfl fun C hC => ?_
      obtain ⟨hCne, hCmem⟩ := mem_erase.1 hC
      congr 1
      refine prod_congr rfl fun j hj => ?_
      have hji : j ≠ i := by
        rintro rfl
        exact hCne (mem_of_mem_cycSet hCmem hj).2.symm
      simp [t', update_of_ne hji]
    have hP : t i * ∏ m ∈ range (minimalPeriod s i - 1), t' (s^[m + 1] i) =
        ∏ j ∈ orb s i, t j := by
      rw [prod_orb hi]
      conv_rhs => rw [← Nat.sub_add_cancel hp, prod_range_succ']
      rw [mul_comm]
      congr 1
      refine prod_congr rfl fun m hm => ?_
      have : s^[m + 1] i ≠ i := hne (m + 1) (by omega) (by simp at hm; omega)
      rw [ht', update_of_ne this]
    rw [det_one_sub_funMat_update s t i, ← ht', hiter, IH, hQ', ← mul_assoc, hP,
      ← mul_prod_erase _ _ (orb_mem_cycSet hi)]
    ring
  · -- all weights off the cycles: the row operations reach a cycle, where the weights vanish
    simp only [not_exists, not_and, not_not] at hper
    simp only [not_forall] at h0
    obtain ⟨i, hti⟩ := h0
    have hi : i ∉ periodicPts s := fun h => hti (hper i h)
    set t' := update t i 0 with ht'
    have IH := ih _ (hcard i hti) t' rfl
    obtain ⟨N, hN⟩ : ∃ N, s^[N + 1] i ∈ periodicPts s := by
      have key : ∀ a b, a < b → s^[a] i = s^[b] i → ∃ N, s^[N + 1] i ∈ periodicPts s := by
        intro a b hab he
        refine ⟨a, ?_⟩
        have hpa : IsPeriodicPt s (b - a) (s^[a] i) := by
          show s^[b - a] (s^[a] i) = s^[a] i
          rw [← iterate_add_apply, Nat.sub_add_cancel hab.le, he]
        rw [iterate_succ_apply']
        exact mem_periodicPts.2 ⟨b - a, Nat.sub_pos_of_lt hab, hpa.apply⟩
      obtain ⟨a, b, hab, he⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => s^[n] i)
      rcases lt_or_gt_of_ne hab with h | h
      · exact key a b h he
      · exact key b a h he.symm
    have hiter := det_updateRow_iterate s t' i (N + 1)
      (fun m h1 _ h => hi (mem_periodicPts.2 ⟨m, h1, h⟩))
    have hz : t' (s^[N + 1] i) = 0 := by
      rcases eq_or_ne (s^[N + 1] i) i with h | h
      · rw [ht', h, update_self]
      · rw [ht', update_of_ne h, hper _ hN]
    rw [prod_range_succ, hz, mul_zero, zero_mul] at hiter
    rw [det_one_sub_funMat_update s t i, ← ht', hiter, mul_zero, sub_zero, IH]
    refine prod_congr rfl fun C hC => ?_
    congr 1
    refine prod_congr rfl fun j hj => ?_
    have hji : j ≠ i := by
      rintro rfl
      exact hi (mem_of_mem_cycSet hC hj).1
    simp [t', update_of_ne hji]

end StationaryHarmonic.Lattice.CoerciveAux
