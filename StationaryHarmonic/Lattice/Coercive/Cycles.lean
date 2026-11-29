import StationaryHarmonic.Lattice.Defs

/-!
# Cycles of a self-map of a finite set, and their reversal (helpers for `Lattice/Coercive.lean`)

Helpers for the matrix-tree proof of Lemma 4.1, in which (4.1) is the oriented sum over choices of one edge out of every vertex (a display of that proof, not of the paper). A
choice `σ ∈ crsfChoices G` of one directed edge of `G/ℤ^d` out of every vertex has the successor map
`s = crsfSucc σ`; its cycles `crsfCycles σ` are the orbits of the periodic points of `s`
(`cycSet s`). Reversing the orientation of some of the cycles of `σ` (`revChoice σ A`) does not
change its cycles nor its weight, and changes the displacement `y_C` of each reversed cycle into
`-y_C`; it is an involution. This is how the oriented sum (4.1) pairs each cycle with its reversal.

* `orb s i`, `cycSet s`: the orbit of `i` and the set of cycles (`crsfCycles σ = cycSet (crsfSucc σ)`).
* `pred s j`: the predecessor of a periodic point on its cycle.
* `revSucc s A`: the successor map with the cycles in `A` reversed; `cycSet_revSucc`.
* `revChoice σ A`: the choice with the cycles in `A` reversed; `revChoice_mem`,
  `crsfCycles_revChoice`, `crsfWeight_revChoice`, `crsfDisp_revChoice`, `revChoice_revChoice`.
-/

noncomputable section

open Finset Function

namespace StationaryHarmonic.Lattice.CoerciveAux

/-! ### Orbits and cycles of a self-map -/

section Cycles

variable {ι : Type} [Fintype ι]

open Classical in
/-- The orbit `{s^[n] i : n ∈ ℕ}` of `i` under `s` (as in `crsfCycles`). -/
def orb (s : ι → ι) (i : ι) : Finset ι := univ.filter fun j => ∃ n, s^[n] i = j

open Classical in
/-- The cycles of `s`: the orbits of its periodic points. -/
def cycSet (s : ι → ι) : Finset (Finset ι) :=
  (univ.filter fun i => ∃ n, 0 < n ∧ s^[n] i = i).image fun i => orb s i

theorem crsfCycles_eq {d : ℕ} (σ : ι → ι × Pt d × ι) : crsfCycles σ = cycSet (crsfSucc σ) := rfl

variable {s : ι → ι}

theorem mem_orb {i j : ι} : j ∈ orb s i ↔ ∃ n, s^[n] i = j := by
  simp [orb]

theorem mem_cycSet {C : Finset ι} : C ∈ cycSet s ↔ ∃ i ∈ periodicPts s, orb s i = C := by
  simp only [cycSet, mem_image, mem_filter, mem_univ, true_and, mem_periodicPts]
  rfl

theorem iterate_mem_orb (s : ι → ι) (i : ι) (n : ℕ) : s^[n] i ∈ orb s i := mem_orb.2 ⟨n, rfl⟩

theorem self_mem_orb (s : ι → ι) (i : ι) : i ∈ orb s i := iterate_mem_orb s i 0

theorem apply_mem_orb {i j : ι} (h : j ∈ orb s i) : s j ∈ orb s i := by
  obtain ⟨n, rfl⟩ := mem_orb.1 h
  exact mem_orb.2 ⟨n + 1, iterate_succ_apply' s n i⟩

/-- On the orbit of a periodic point, every point is periodic, with the same orbit. -/
theorem orb_eq_of_mem {i j : ι} (hi : i ∈ periodicPts s) (hj : j ∈ orb s i) :
    j ∈ periodicPts s ∧ orb s j = orb s i := by
  obtain ⟨n, rfl⟩ := mem_orb.1 hj
  obtain ⟨p, hp, hpi⟩ := mem_periodicPts.1 hi
  refine ⟨mem_periodicPts.2 ⟨p, hp, hpi.apply_iterate n⟩, ?_⟩
  ext k
  simp only [mem_orb]
  constructor
  · rintro ⟨m, rfl⟩
    exact ⟨m + n, iterate_add_apply s m n i⟩
  · rintro ⟨m, rfl⟩
    refine ⟨m + p * n - n, ?_⟩
    rw [← iterate_add_apply]
    have h1 : m + p * n - n + n = m + p * n := by
      have : n ≤ p * n := Nat.le_mul_of_pos_left n hp
      omega
    have h2 : s^[p * n] i = i := hpi.mul_const n
    rw [h1, iterate_add_apply, h2]

theorem orb_iterate {i : ι} (hi : i ∈ periodicPts s) (n : ℕ) : orb s (s^[n] i) = orb s i :=
  (orb_eq_of_mem hi (iterate_mem_orb s i n)).2

theorem orb_apply {i : ι} (hi : i ∈ periodicPts s) : orb s (s i) = orb s i :=
  orb_iterate hi 1

theorem mem_of_mem_cycSet {C : Finset ι} (hC : C ∈ cycSet s) {j : ι} (hj : j ∈ C) :
    j ∈ periodicPts s ∧ orb s j = C := by
  obtain ⟨i, hi, rfl⟩ := mem_cycSet.1 hC
  exact orb_eq_of_mem hi hj

theorem orb_mem_cycSet {i : ι} (hi : i ∈ periodicPts s) : orb s i ∈ cycSet s :=
  mem_cycSet.2 ⟨i, hi, rfl⟩

theorem nonempty_of_mem_cycSet {C : Finset ι} (hC : C ∈ cycSet s) : C.Nonempty := by
  obtain ⟨i, -, rfl⟩ := mem_cycSet.1 hC
  exact ⟨i, self_mem_orb s i⟩

/-- A periodic point is periodic for the orbit it generates (`orb s j ∈ cycSet s`). -/
theorem periodic_of_orb_mem {j : ι} (h : orb s j ∈ cycSet s) : j ∈ periodicPts s :=
  (mem_of_mem_cycSet h (self_mem_orb s j)).1

/-- The orbit of a periodic point is the image of its first `minimalPeriod` iterates. -/
theorem orb_eq_image [DecidableEq ι] {i : ι} (hi : i ∈ periodicPts s) :
    orb s i = (range (minimalPeriod s i)).image fun m => s^[m] i := by
  ext j
  simp only [mem_orb, mem_image, mem_range]
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨n % minimalPeriod s i, Nat.mod_lt _ (minimalPeriod_pos_of_mem_periodicPts hi),
      iterate_mod_minimalPeriod_eq⟩
  · rintro ⟨m, -, rfl⟩
    exact ⟨m, rfl⟩

/-- The product over the orbit of a periodic point, as a product over its first iterates. -/
theorem prod_orb [DecidableEq ι] {R : Type*} [CommMonoid R] {i : ι} (hi : i ∈ periodicPts s)
    (t : ι → R) : ∏ j ∈ orb s i, t j = ∏ m ∈ range (minimalPeriod s i), t (s^[m] i) := by
  rw [orb_eq_image hi, prod_image]
  intro a ha b hb hab
  exact iterate_injOn_Iio_minimalPeriod (by simpa using ha) (by simpa using hb) hab

/-! ### The predecessor on a cycle -/

/-- The predecessor `s^[p - 1] j` of `j` (`p` the minimal period); `s (pred s j) = j` if `j` is
periodic. -/
def pred (s : ι → ι) (j : ι) : ι := s^[minimalPeriod s j - 1] j

omit [Fintype ι] in
theorem apply_pred {j : ι} (hj : j ∈ periodicPts s) : s (pred s j) = j := by
  have hp := minimalPeriod_pos_of_mem_periodicPts hj
  rw [pred, ← iterate_succ_apply' s, Nat.succ_eq_add_one, Nat.sub_add_cancel hp]
  exact iterate_minimalPeriod

theorem pred_mem_orb (s : ι → ι) (j : ι) : pred s j ∈ orb s j := iterate_mem_orb s j _

theorem pred_periodic {j : ι} (hj : j ∈ periodicPts s) : pred s j ∈ periodicPts s :=
  (orb_eq_of_mem hj (pred_mem_orb s j)).1

theorem orb_pred {j : ι} (hj : j ∈ periodicPts s) : orb s (pred s j) = orb s j :=
  (orb_eq_of_mem hj (pred_mem_orb s j)).2

/-- The predecessor is the only periodic point mapped to `j`. -/
theorem pred_eq {j k : ι} (hk : k ∈ periodicPts s) (h : s k = j) : pred s j = k := by
  have hj : j ∈ periodicPts s := h ▸ (orb_eq_of_mem hk (iterate_mem_orb s k 1)).1
  obtain ⟨n, hn, hkn⟩ := mem_periodicPts.1 hk
  obtain ⟨m, hm, hpm⟩ := mem_periodicPts.1 (pred_periodic hj)
  exact hpm.eq_of_apply_eq hkn hm hn (by rw [apply_pred hj, h])

theorem pred_apply {j : ι} (hj : j ∈ periodicPts s) : pred s (s j) = j := pred_eq hj rfl

end Cycles

/-! ### Reversing some cycles of a self-map -/

section Reverse

variable {ι : Type} [Fintype ι] [DecidableEq ι] {s : ι → ι} {A : Finset (Finset ι)}

/-- The successor map with the cycles in `A` reversed: `pred s` on them, `s` elsewhere. -/
def revSucc (s : ι → ι) (A : Finset (Finset ι)) (j : ι) : ι :=
  if orb s j ∈ A then pred s j else s j

omit [DecidableEq ι] in
theorem periodic_of_orb_mem_A (hA : A ⊆ cycSet s) {j : ι} (h : orb s j ∈ A) :
    j ∈ periodicPts s :=
  periodic_of_orb_mem (hA h)

omit [DecidableEq ι] in
theorem orb_mem_A_apply (hA : A ⊆ cycSet s) {j : ι} (h : orb s j ∈ A) : orb s (s j) ∈ A := by
  rwa [orb_apply (periodic_of_orb_mem_A hA h)]

/-- `revSucc s A` undoes `s` on the reversed cycles. -/
theorem revSucc_iterate_iterate (hA : A ⊆ cycSet s) {j : ι} (h : orb s j ∈ A) (n : ℕ) :
    (revSucc s A)^[n] (s^[n] j) = j := by
  have hj := periodic_of_orb_mem_A hA h
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply, iterate_succ_apply' s]
    have h1 : revSucc s A (s (s^[n] j)) = s^[n] j := by
      have hn : orb s (s (s^[n] j)) = orb s j := by
        rw [← iterate_succ_apply' s]; exact orb_iterate hj _
      rw [revSucc, if_pos (hn ▸ h), pred_apply (orb_eq_of_mem hj (iterate_mem_orb s j n)).1]
    rw [h1, ih]

theorem revSucc_mapsTo (hA : A ⊆ cycSet s) {j k : ι} (h : orb s j ∈ A) (hk : k ∈ orb s j) :
    revSucc s A k ∈ orb s j := by
  have hj := periodic_of_orb_mem_A hA h
  obtain ⟨-, hko⟩ := orb_eq_of_mem hj hk
  rw [revSucc, if_pos (hko ▸ h), ← hko]
  exact pred_mem_orb s k

theorem revSucc_iterate_mem (hA : A ⊆ cycSet s) {j : ι} (h : orb s j ∈ A) (n : ℕ) :
    (revSucc s A)^[n] j ∈ orb s j := by
  induction n with
  | zero => exact self_mem_orb s j
  | succ n ih => rw [iterate_succ_apply']; exact revSucc_mapsTo hA h ih

theorem orb_revSucc_of_mem (hA : A ⊆ cycSet s) {j : ι} (h : orb s j ∈ A) :
    orb (revSucc s A) j = orb s j := by
  have hj := periodic_of_orb_mem_A hA h
  ext k
  constructor
  · intro hk
    obtain ⟨n, rfl⟩ := mem_orb.1 hk
    exact revSucc_iterate_mem hA h n
  · intro hk
    obtain ⟨-, hko⟩ := orb_eq_of_mem hj hk
    have hjk : j ∈ orb s k := hko ▸ self_mem_orb s j
    obtain ⟨m, hm⟩ := mem_orb.1 hjk
    exact mem_orb.2 ⟨m, by rw [← hm]; exact revSucc_iterate_iterate hA (hko ▸ h) m⟩

theorem revSucc_periodic_of_mem (hA : A ⊆ cycSet s) {j : ι} (h : orb s j ∈ A) :
    j ∈ periodicPts (revSucc s A) := by
  have hj := periodic_of_orb_mem_A hA h
  refine mem_periodicPts.2 ⟨minimalPeriod s j, minimalPeriod_pos_of_mem_periodicPts hj, ?_⟩
  have := revSucc_iterate_iterate hA h (minimalPeriod s j)
  rwa [iterate_minimalPeriod] at this

theorem revSucc_iterate_of_notMem {j : ι} (hj : j ∈ periodicPts s)
    (h : orb s j ∉ A) (n : ℕ) : (revSucc s A)^[n] j = s^[n] j := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply', iterate_succ_apply', ih, revSucc, if_neg (by rwa [orb_iterate hj n])]

theorem revSucc_not_periodic (hA : A ⊆ cycSet s) {j : ι} (hj : j ∉ periodicPts s) :
    j ∉ periodicPts (revSucc s A) := by
  intro hj'
  obtain ⟨n, hn, hjn⟩ := mem_periodicPts.1 hj'
  by_cases hU : ∃ m, orb s ((revSucc s A)^[m] j) ∈ A
  · obtain ⟨m, hm⟩ := hU
    have h1 : ∀ k, orb s ((revSucc s A)^[k + m] j) = orb s ((revSucc s A)^[m] j) := by
      intro k
      rw [iterate_add_apply]
      exact (orb_eq_of_mem (periodic_of_orb_mem_A hA hm) (revSucc_iterate_mem hA hm k)).2
    have hle : m ≤ n * (m + 1) := le_trans (Nat.le_succ m) (Nat.le_mul_of_pos_left _ hn)
    have h3 : (revSucc s A)^[n * (m + 1) - m + m] j = j := by
      rw [Nat.sub_add_cancel hle]; exact hjn.mul_const (m + 1)
    exact hj (periodic_of_orb_mem_A hA (by rw [← h3, h1]; exact hm))
  · simp only [not_exists] at hU
    have h1 : ∀ k, (revSucc s A)^[k] j = s^[k] j := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => rw [iterate_succ_apply', iterate_succ_apply', ← ih, revSucc, if_neg (hU k)]
    exact hj (mem_periodicPts.2 ⟨n, hn, by
      show s^[n] j = j
      rw [← h1]; exact hjn⟩)

theorem periodic_revSucc_iff (hA : A ⊆ cycSet s) {j : ι} :
    j ∈ periodicPts (revSucc s A) ↔ j ∈ periodicPts s := by
  constructor
  · intro h
    by_contra hj
    exact revSucc_not_periodic hA hj h
  · intro hj
    by_cases h : orb s j ∈ A
    · exact revSucc_periodic_of_mem hA h
    · obtain ⟨n, hn, hjn⟩ := mem_periodicPts.1 hj
      refine mem_periodicPts.2 ⟨n, hn, ?_⟩
      show (revSucc s A)^[n] j = j
      rw [revSucc_iterate_of_notMem hj h]; exact hjn

theorem orb_revSucc (hA : A ⊆ cycSet s) {j : ι} (hj : j ∈ periodicPts s) :
    orb (revSucc s A) j = orb s j := by
  by_cases h : orb s j ∈ A
  · exact orb_revSucc_of_mem hA h
  · ext k
    simp only [mem_orb, revSucc_iterate_of_notMem hj h]

/-- Reversing cycles does not change the cycles. -/
theorem cycSet_revSucc (hA : A ⊆ cycSet s) : cycSet (revSucc s A) = cycSet s := by
  ext C
  simp only [mem_cycSet]
  constructor
  · rintro ⟨j, hj, rfl⟩
    have hj' := (periodic_revSucc_iff hA).1 hj
    exact ⟨j, hj', (orb_revSucc hA hj').symm⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, (periodic_revSucc_iff hA).2 hj, orb_revSucc hA hj⟩

theorem orb_revSucc_mem_iff (hA : A ⊆ cycSet s) {j : ι} :
    orb (revSucc s A) j ∈ A ↔ orb s j ∈ A := by
  constructor
  · intro h
    have hj' : j ∈ periodicPts (revSucc s A) :=
      periodic_of_orb_mem (by rw [cycSet_revSucc hA]; exact hA h)
    have hj := (periodic_revSucc_iff hA).1 hj'
    rwa [orb_revSucc hA hj] at h
  · intro h
    rwa [orb_revSucc hA (periodic_of_orb_mem_A hA h)]

theorem pred_revSucc (hA : A ⊆ cycSet s) {j : ι} (h : orb s j ∈ A) :
    pred (revSucc s A) j = s j := by
  have hj := periodic_of_orb_mem_A hA h
  have hsj : s j ∈ periodicPts s := (orb_eq_of_mem hj (iterate_mem_orb s j 1)).1
  refine pred_eq ((periodic_revSucc_iff hA).2 hsj) ?_
  rw [revSucc, if_pos (orb_mem_A_apply hA h), pred_apply hj]

/-- `j ↦ pred s j` on the reversed cycles and the identity elsewhere is a permutation. -/
def revPerm (hA : A ⊆ cycSet s) : Equiv.Perm ι where
  toFun j := if orb s j ∈ A then pred s j else j
  invFun j := if orb s j ∈ A then s j else j
  left_inv j := by
    by_cases h : orb s j ∈ A
    · have hj := periodic_of_orb_mem_A hA h
      simp only [h, if_true, orb_pred hj, apply_pred hj]
    · simp only [h, if_false]
  right_inv j := by
    by_cases h : orb s j ∈ A
    · have hj := periodic_of_orb_mem_A hA h
      simp only [h, if_true, orb_apply hj, pred_apply hj]
    · simp only [h, if_false]

omit [DecidableEq ι] in
/-- Summing `f ∘ pred` over a cycle. -/
theorem sum_pred {M : Type*} [AddCommMonoid M] {C : Finset ι} (hC : C ∈ cycSet s) (f : ι → M) :
    ∑ j ∈ C, f (pred s j) = ∑ j ∈ C, f j := by
  refine Finset.sum_nbij' (pred s) s ?_ ?_ ?_ ?_ ?_
  · intro j hj
    obtain ⟨-, hjo⟩ := mem_of_mem_cycSet hC hj
    rw [← hjo]; exact pred_mem_orb s j
  · intro j hj
    obtain ⟨-, hjo⟩ := mem_of_mem_cycSet hC hj
    rw [← hjo]; exact apply_mem_orb (self_mem_orb s j)
  · intro j hj; exact apply_pred (mem_of_mem_cycSet hC hj).1
  · intro j hj; exact pred_apply (mem_of_mem_cycSet hC hj).1
  · intro j _; rfl

end Reverse

/-! ### Reversing some cycles of a choice of edges of `G/ℤ^d` -/

section Choice

variable {d : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem mem_qEdges (G : Network d ι) {e : ι × Pt d × ι} :
    e ∈ qEdges G ↔ 0 < G.c e.1 e.2.2 e.2.1 := by
  unfold qEdges
  rw [mem_filter]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  simp only [mem_product, mem_univ, true_and, and_true]
  exact G.finiteRange _ _ _ h.ne'

theorem mem_crsfChoices (G : Network d ι) {σ : ι → ι × Pt d × ι} :
    σ ∈ crsfChoices G ↔ ∀ i, σ i ∈ qEdges G ∧ (σ i).1 = i := by
  simp [crsfChoices, Fintype.mem_piFinset]

omit [Fintype ι] [DecidableEq ι] in
theorem c_qRev (G : Network d ι) (e : ι × Pt d × ι) :
    G.c (qRev e).1 (qRev e).2.2 (qRev e).2.1 = G.c e.1 e.2.2 e.2.1 :=
  (G.symm _ _ _).symm

omit [DecidableEq ι] in
theorem qRev_mem (G : Network d ι) {e : ι × Pt d × ι} (he : e ∈ qEdges G) :
    qRev e ∈ qEdges G := by
  rw [mem_qEdges] at he ⊢
  rwa [c_qRev]

omit [Fintype ι] [DecidableEq ι] in
theorem qRev_qRev (e : ι × Pt d × ι) : qRev (qRev e) = e := by simp [qRev]

/-- `σ` with the cycles in `A` reversed: on such a cycle, the edge out of `j` is the reversal of the
edge into `j`. -/
def revChoice (σ : ι → ι × Pt d × ι) (A : Finset (Finset ι)) (j : ι) : ι × Pt d × ι :=
  if orb (crsfSucc σ) j ∈ A then qRev (σ (pred (crsfSucc σ) j)) else σ j

variable {G : Network d ι} {σ : ι → ι × Pt d × ι} {A : Finset (Finset ι)}

theorem crsfSucc_revChoice (hσ : σ ∈ crsfChoices G) :
    crsfSucc (revChoice σ A) = revSucc (crsfSucc σ) A := by
  funext j
  simp only [crsfSucc, revChoice, revSucc]
  split_ifs with h
  · simp [qRev, ((mem_crsfChoices G).1 hσ _).2]
  · rfl

theorem revChoice_mem (hσ : σ ∈ crsfChoices G) (hA : A ⊆ crsfCycles σ) :
    revChoice σ A ∈ crsfChoices G := by
  rw [crsfCycles_eq] at hA
  rw [mem_crsfChoices] at hσ ⊢
  intro j
  simp only [revChoice]
  split_ifs with h
  · refine ⟨qRev_mem G (hσ _).1, ?_⟩
    exact apply_pred (periodic_of_orb_mem_A hA h)
  · exact hσ j

theorem crsfCycles_revChoice (hσ : σ ∈ crsfChoices G) (hA : A ⊆ crsfCycles σ) :
    crsfCycles (revChoice σ A) = crsfCycles σ := by
  rw [crsfCycles_eq] at hA
  rw [crsfCycles_eq, crsfCycles_eq, crsfSucc_revChoice hσ, cycSet_revSucc hA]

theorem crsfWeight_revChoice (hA : A ⊆ crsfCycles σ) :
    crsfWeight G (revChoice σ A) = crsfWeight G σ := by
  rw [crsfCycles_eq] at hA
  unfold crsfWeight
  refine Fintype.prod_equiv (revPerm hA) _ _ fun j => ?_
  simp only [revChoice, revPerm, Equiv.coe_fn_mk]
  split_ifs with h
  · exact c_qRev G _
  · rfl

theorem crsfDisp_revChoice {C : Finset ι} (hC : C ∈ crsfCycles σ) :
    crsfDisp (revChoice σ A) C = if C ∈ A then -crsfDisp σ C else crsfDisp σ C := by
  rw [crsfCycles_eq] at hC
  unfold crsfDisp
  split_ifs with hCA
  · rw [← sum_pred hC (fun k => (σ k).2.1), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    obtain ⟨-, hjo⟩ := mem_of_mem_cycSet hC hj
    simp only [revChoice, hjo, hCA, if_true, qRev]
  · refine Finset.sum_congr rfl fun j hj => ?_
    obtain ⟨-, hjo⟩ := mem_of_mem_cycSet hC hj
    simp only [revChoice, hjo, hCA, if_false]

/-- Reversing the same cycles twice gives back `σ`. -/
theorem revChoice_revChoice (hσ : σ ∈ crsfChoices G) (hA : A ⊆ crsfCycles σ) :
    revChoice (revChoice σ A) A = σ := by
  rw [crsfCycles_eq] at hA
  funext j
  rw [revChoice, crsfSucc_revChoice hσ]
  by_cases h : orb (crsfSucc σ) j ∈ A
  · have hj := periodic_of_orb_mem_A hA h
    rw [if_pos ((orb_revSucc_mem_iff hA).2 h), pred_revSucc hA h, revChoice,
      if_pos (orb_mem_A_apply hA h), pred_apply hj, qRev_qRev]
  · rw [if_neg (mt (orb_revSucc_mem_iff hA).1 h), revChoice, if_neg h]

end Choice

end StationaryHarmonic.Lattice.CoerciveAux
