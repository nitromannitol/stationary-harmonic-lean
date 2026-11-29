import StationaryHarmonic.Planarity.Defs
import StationaryHarmonic.Homogenization.FaceGraph

/-!
# Section 5.1: the Jordan curve theorem for closed lattice trails

Paper, in the numbering of `Planarity/Defs.lean`: Section 5.1, proof of Lemma 5.2: "Summing over the
finitely many faces inside the cycle, which exist by the Jordan curve theorem". Stated in the instance
used: for a closed trail `γ` of `ℤ²` (a cycle, in the paper), there is a finite set `I` of faces (the
faces inside `γ`) such that the two faces on either side of an edge lie on different sides of `I`
exactly when the edge is an edge of `γ`. The proof uses the
crossing parity `Homogenization.FaceGraph.ind` with `ind_jump_h` and `ind_jump_v`. The proof
of Lemma 5.1, Step 2 (Euler's formula, `Planarity/Euler.lean`) uses this statement as well.

| Lean | Paper |
| --- | --- |
| `jordan_faces` | the Jordan curve theorem, in the form used in the proof of Lemma 5.2 |

Proof (helpers in `JordanAux`): `I` is the set of cells of odd crossing parity `Homogenization.FaceGraph.ind` with
respect to the list walk `γ.support.tail`. By `ind_jump_h` and `ind_jump_v`, the parities of the two
faces of an edge differ by the number of traversals of the edge mod 2 (the end terms cancel since `γ`
is closed), which is `1` exactly for the edges of the trail. The parity vanishes outside the bounding
box of `γ`, so `I` is finite.
-/

noncomputable section

open Finset

namespace StationaryHarmonic.Planarity

open StationaryHarmonic.Homogenization StationaryHarmonic.Lattice

/-! ### Helpers (`JordanAux`): faces of an edge, list walks of Mathlib walks, crossing parity -/

namespace JordanAux

/-- The corners of the face `z + [0, 1]²`, counterclockwise from `z`. -/
def corner (z : Pt 2) : Fin 4 → Pt 2 := ![z, z + e₁, z + e₁ + e₂, z + e₂]

lemma e_ne {x : Pt 2} :
    x + e₂ ≠ x + e₁ ∧ x - e₁ ≠ x + e₁ ∧ x - e₁ ≠ x + e₂ ∧ x - e₂ ≠ x + e₁ ∧ x - e₂ ≠ x + e₂ ∧
      x - e₂ ≠ x - e₁ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [ne_eq, FaceGraph.pt_ext_iff', FaceGraph.add_e1_0, FaceGraph.add_e1_1,
      FaceGraph.add_e2_0, FaceGraph.add_e2_1, FaceGraph.sub_e1_0, FaceGraph.sub_e1_1,
      FaceGraph.sub_e2_0, FaceGraph.sub_e2_1] <;> omega

lemma zadj_cases {x y : Pt 2} (h : ZAdj x y) :
    y = x + e₁ ∨ y = x + e₂ ∨ y = x - e₁ ∨ y = x - e₂ := by
  obtain ⟨j, h | h⟩ := h
  · match j with
    | 0 => exact Or.inl h
    | 1 => exact Or.inr (Or.inl h)
  · match j with
    | 0 => exact Or.inr (Or.inr (Or.inl h))
    | 1 => exact Or.inr (Or.inr (Or.inr h))

lemma zadj_add_e1 (x : Pt 2) : ZAdj x (x + e₁) := ⟨0, Or.inl rfl⟩
lemma zadj_add_e2 (x : Pt 2) : ZAdj x (x + e₂) := ⟨1, Or.inl rfl⟩
lemma zadj_sub_e1 (x : Pt 2) : ZAdj x (x - e₁) := ⟨0, Or.inr rfl⟩
lemma zadj_sub_e2 (x : Pt 2) : ZAdj x (x - e₂) := ⟨1, Or.inr rfl⟩

@[scoped simp] lemma leftFace_add_e1 (x : Pt 2) : leftFace x (x + e₁) = x := by simp [leftFace]
@[scoped simp] lemma rightFace_add_e1 (x : Pt 2) : rightFace x (x + e₁) = x - e₂ := by simp [rightFace]
@[scoped simp] lemma leftFace_add_e2 (x : Pt 2) : leftFace x (x + e₂) = x - e₁ := by
  simp [leftFace, e_ne.1]
@[scoped simp] lemma rightFace_add_e2 (x : Pt 2) : rightFace x (x + e₂) = x := by
  simp [rightFace, e_ne.1]
@[scoped simp] lemma leftFace_sub_e1 (x : Pt 2) : leftFace x (x - e₁) = x - e₁ - e₂ := by
  simp [leftFace, e_ne.2.1, e_ne.2.2.1]
@[scoped simp] lemma rightFace_sub_e1 (x : Pt 2) : rightFace x (x - e₁) = x - e₁ := by
  simp [rightFace, e_ne.2.1, e_ne.2.2.1]
@[scoped simp] lemma leftFace_sub_e2 (x : Pt 2) : leftFace x (x - e₂) = x - e₂ := by
  simp [leftFace, e_ne.2.2.2.1, e_ne.2.2.2.2.1, e_ne.2.2.2.2.2]
@[scoped simp] lemma rightFace_sub_e2 (x : Pt 2) : rightFace x (x - e₂) = x - e₁ - e₂ := by
  simp [rightFace, e_ne.2.2.2.1, e_ne.2.2.2.2.1, e_ne.2.2.2.2.2]

lemma dir_add_e1 {x y : Pt 2} (h : y = x + e₁) :
    ZAdj x y ∧ leftFace x y = x ∧ rightFace x y = x - e₂ := by
  subst h; exact ⟨zadj_add_e1 x, by simp, by simp⟩

lemma dir_add_e2 {x y : Pt 2} (h : y = x + e₂) :
    ZAdj x y ∧ leftFace x y = x - e₁ ∧ rightFace x y = x := by
  subst h; exact ⟨zadj_add_e2 x, by simp, by simp⟩

lemma dir_sub_e1 {x y : Pt 2} (h : y = x - e₁) :
    ZAdj x y ∧ leftFace x y = x - e₁ - e₂ ∧ rightFace x y = x - e₁ := by
  subst h; exact ⟨zadj_sub_e1 x, by simp, by simp⟩

lemma dir_sub_e2 {x y : Pt 2} (h : y = x - e₂) :
    ZAdj x y ∧ leftFace x y = x - e₂ ∧ rightFace x y = x - e₁ - e₂ := by
  subst h; exact ⟨zadj_sub_e2 x, by simp, by simp⟩

/-- The edges with left face `z` are the four counterclockwise boundary edges of `z`. -/
lemma left_eq_iff {x y z : Pt 2} :
    (ZAdj x y ∧ leftFace x y = z) ↔ ∃ i, x = corner z i ∧ y = corner z (i + 1) := by
  constructor
  · rintro ⟨hxy, rfl⟩
    rcases zadj_cases hxy with rfl | rfl | rfl | rfl
    · exact ⟨0, by simp [corner]⟩
    · refine ⟨1, ?_, ?_⟩ <;> simp [corner]
    · exact ⟨2, by simp [corner]; abel, by simp [corner]⟩
    · refine ⟨3, ?_, ?_⟩ <;> simp [corner]
  · rintro ⟨i, rfl, rfl⟩
    fin_cases i
    · exact ⟨zadj_add_e1 _, by simp [corner]⟩
    · show ZAdj (z + e₁) (z + e₁ + e₂) ∧ leftFace (z + e₁) (z + e₁ + e₂) = z
      obtain ⟨h1, h2, -⟩ := dir_add_e2 (x := z + e₁) rfl
      exact ⟨h1, h2.trans (by abel)⟩
    · show ZAdj (z + e₁ + e₂) (z + e₂) ∧ leftFace (z + e₁ + e₂) (z + e₂) = z
      obtain ⟨h1, h2, -⟩ := dir_sub_e1 (x := z + e₁ + e₂) (y := z + e₂) (by abel)
      exact ⟨h1, h2.trans (by abel)⟩
    · show ZAdj (z + e₂) z ∧ leftFace (z + e₂) z = z
      obtain ⟨h1, h2, -⟩ := dir_sub_e2 (x := z + e₂) (y := z) (by abel)
      exact ⟨h1, h2.trans (by abel)⟩

/-- The edges with right face `z` are the reversals of the boundary edges of `z`. -/
lemma right_eq_iff {x y z : Pt 2} :
    (ZAdj x y ∧ rightFace x y = z) ↔ ∃ i, x = corner z (i + 1) ∧ y = corner z i := by
  constructor
  · rintro ⟨hxy, rfl⟩
    rcases zadj_cases hxy with rfl | rfl | rfl | rfl
    · exact ⟨2, by simp [corner], by simp [corner]; abel⟩
    · refine ⟨3, ?_, ?_⟩ <;> simp [corner]
    · refine ⟨0, ?_, ?_⟩ <;> simp [corner]
    · refine ⟨1, ?_, ?_⟩ <;> simp [corner] <;> abel
  · rintro ⟨i, rfl, rfl⟩
    fin_cases i
    · show ZAdj (z + e₁) z ∧ rightFace (z + e₁) z = z
      obtain ⟨h1, -, h2⟩ := dir_sub_e1 (x := z + e₁) (y := z) (by abel)
      exact ⟨h1, h2.trans (by abel)⟩
    · show ZAdj (z + e₁ + e₂) (z + e₁) ∧ rightFace (z + e₁ + e₂) (z + e₁) = z
      obtain ⟨h1, -, h2⟩ := dir_sub_e2 (x := z + e₁ + e₂) (y := z + e₁) (by abel)
      exact ⟨h1, h2.trans (by abel)⟩
    · show ZAdj (z + e₂) (z + e₁ + e₂) ∧ rightFace (z + e₂) (z + e₁ + e₂) = z
      obtain ⟨h1, -, h2⟩ := dir_add_e1 (x := z + e₂) (y := z + e₁ + e₂) (by abel)
      exact ⟨h1, h2.trans (by abel)⟩
    · exact ⟨zadj_add_e2 _, by simp [corner]⟩

lemma leftFace_swap {x y : Pt 2} (h : ZAdj x y) : leftFace y x = rightFace x y := by
  rcases zadj_cases h with rfl | rfl | rfl | rfl
  · rw [(dir_sub_e1 (x := x + e₁) (y := x) (by abel)).2.1, (dir_add_e1 rfl).2.2]; abel
  · rw [(dir_sub_e2 (x := x + e₂) (y := x) (by abel)).2.1, (dir_add_e2 rfl).2.2]; abel
  · rw [(dir_add_e1 (x := x - e₁) (y := x) (by abel)).2.1, (dir_sub_e1 rfl).2.2]
  · rw [(dir_add_e2 (x := x - e₂) (y := x) (by abel)).2.1, (dir_sub_e2 rfl).2.2]; abel

lemma rightFace_swap {x y : Pt 2} (h : ZAdj x y) : rightFace y x = leftFace x y := by
  rcases zadj_cases h with rfl | rfl | rfl | rfl
  · rw [(dir_sub_e1 (x := x + e₁) (y := x) (by abel)).2.2, (dir_add_e1 rfl).2.1]; abel
  · rw [(dir_sub_e2 (x := x + e₂) (y := x) (by abel)).2.2, (dir_add_e2 rfl).2.1]; abel
  · rw [(dir_add_e1 (x := x - e₁) (y := x) (by abel)).2.2, (dir_sub_e1 rfl).2.1]
  · rw [(dir_add_e2 (x := x - e₂) (y := x) (by abel)).2.2, (dir_sub_e2 rfl).2.1]

open FaceGraph

/-- The faces on either side of an edge, in the terms of `Homogenization.FaceGraph`: their crossing parities
with respect to a closed list walk differ by the number of traversals of the edge. -/
lemma ind_left_add_right {u : Pt 2} {l : List (Pt 2)} (hl : IsWalk u l) (hu : wend u l = u)
    {x y : Pt 2} (h : ZAdj x y) :
    ind (leftFace x y) u l + ind (rightFace x y) u l = cnt x y u l := by
  rcases zadj_cases h with rfl | rfl | rfl | rfl
  · have := ind_jump_v (x - e₂) u l hl
    rw [hu, sub_add_cancel, add_assoc, zmod2_add_self, add_zero] at this
    simp only [leftFace_add_e1, rightFace_add_e1]
    rw [add_comm]; exact this
  · have := ind_jump_h (x - e₁) u l
    rw [sub_add_cancel] at this
    simpa only [leftFace_add_e2, rightFace_add_e2] using this
  · have := ind_jump_v (x - e₁ - e₂) u l hl
    rw [hu, sub_add_cancel, sub_add_cancel, add_assoc, zmod2_add_self, add_zero] at this
    simp only [leftFace_sub_e1, rightFace_sub_e1]
    rw [this, cnt_comm]
  · have := ind_jump_h (x - e₁ - e₂) u l
    rw [show x - e₁ - e₂ + e₁ = x - e₂ by abel, sub_add_cancel] at this
    simp only [leftFace_sub_e2, rightFace_sub_e2]
    rw [add_comm, this, cnt_comm]

lemma isWalk_support_tail {u v : Pt 2} (γ : gridGraph.Walk u v) : IsWalk u γ.support.tail := by
  induction γ with
  | nil => trivial
  | cons hadj γ ih =>
    rw [SimpleGraph.Walk.support_cons, List.tail_cons, ← SimpleGraph.Walk.cons_tail_support]
    exact ⟨hadj, ih⟩

lemma wend_support_tail {u v : Pt 2} (γ : gridGraph.Walk u v) : wend u γ.support.tail = v := by
  induction γ with
  | nil => rfl
  | cons hadj γ ih =>
    rw [SimpleGraph.Walk.support_cons, List.tail_cons, ← SimpleGraph.Walk.cons_tail_support]
    exact ih

lemma cnt_support_tail (p q : Pt 2) {u v : Pt 2} (γ : gridGraph.Walk u v) :
    cnt p q u γ.support.tail = (γ.edges.count s(p, q) : ZMod 2) := by
  induction γ with
  | nil => simp [cnt]
  | @cons a b _ hadj γ ih =>
    rw [SimpleGraph.Walk.support_cons, List.tail_cons, ← SimpleGraph.Walk.cons_tail_support]
    simp only [cnt, SimpleGraph.Walk.edges_cons, List.count_cons, ih, stepIs, beq_iff_eq,
      Sym2.eq_iff]
    push_cast
    exact add_comm _ _

/-- The crossing parity vanishes for cells to the right of the walk. -/
lemma ind_eq_zero_right (c : Pt 2) : ∀ (a : Pt 2) (l : List (Pt 2)),
    (∀ v ∈ a :: l, v 0 ≤ c 0) → ind c a l = 0
  | _, [], _ => rfl
  | a, b :: l, h => by
    have ha := h a List.mem_cons_self
    show cross c a b + ind c b l = 0
    rw [ind_eq_zero_right c b l (fun v hv => h v (List.mem_cons_of_mem _ hv)), add_zero, cross,
      if_neg (by omega)]

/-- The crossing parity vanishes for cells in a row the walk does not meet. -/
lemma ind_eq_zero_row (c : Pt 2) : ∀ (a : Pt 2) (l : List (Pt 2)),
    (∀ v ∈ a :: l, v 1 ≠ c 1) → ind c a l = 0
  | _, [], _ => rfl
  | a, b :: l, h => by
    have ha := h a List.mem_cons_self
    have hb := h b (List.mem_cons_of_mem _ List.mem_cons_self)
    show cross c a b + ind c b l = 0
    rw [ind_eq_zero_row c b l (fun v hv => h v (List.mem_cons_of_mem _ hv)), add_zero, cross,
      if_neg (by omega)]

/-- For cells to the left of the walk, the crossing parity counts the crossings of a full line, so it
is the change of side between the ends. -/
lemma ind_left (c : Pt 2) : ∀ (a : Pt 2) (l : List (Pt 2)), IsWalk a l →
    (∀ v ∈ a :: l, c 0 < v 0) →
      ind c a l = (if a 1 ≤ c 1 then 0 else 1) + (if wend a l 1 ≤ c 1 then 0 else 1)
  | a, [], _, _ => by
    show (0 : ZMod 2) = _ + _
    rw [show wend a [] = a from rfl, zmod2_add_self]
  | a, b :: l, hw, hv => by
    have ha := hv a List.mem_cons_self
    have hstep : cross c a b = (if a 1 ≤ c 1 then 0 else 1) + (if b 1 ≤ c 1 then 0 else 1) := by
      have := zadj_coords hw.1
      simp only [cross]
      split_ifs <;> first | decide | omega
    show cross c a b + ind c b l = _ + (if wend b l 1 ≤ c 1 then 0 else 1)
    rw [hstep, ind_left c b l hw.2 (fun v hv' => hv v (List.mem_cons_of_mem _ hv'))]
    linear_combination zmod2_add_self (if b 1 ≤ c 1 then (0 : ZMod 2) else 1)

/-- The cells of odd crossing parity with respect to a closed walk form a finite set. -/
lemma ind_finite {u : Pt 2} {l : List (Pt 2)} (hl : IsWalk u l) (hu : wend u l = u) :
    {c : Pt 2 | ind c u l = 1}.Finite := by
  classical
  set B : ℤ := ∑ v ∈ (u :: l).toFinset, (|v 0| + |v 1|)
  have hB : ∀ v ∈ u :: l, |v 0| ≤ B ∧ |v 1| ≤ B := by
    intro v hv
    have := Finset.single_le_sum (f := fun v : Pt 2 => |v 0| + |v 1|)
      (fun w _ => by positivity) (List.mem_toFinset.2 hv)
    constructor <;> linarith [abs_nonneg (v 0), abs_nonneg (v 1)]
  refine (Fintype.piFinset fun _ : Fin 2 => Finset.Icc (-B - 1) (B + 1)).finite_toSet.subset ?_
  intro c hc
  simp only [Set.mem_setOf_eq] at hc
  simp only [Finset.mem_coe, Fintype.mem_piFinset, Fin.forall_fin_two, Finset.mem_Icc]
  have h01 : ∀ x : ZMod 2, x = 0 → x = 1 → False := fun x h0 h1 => by
    rw [h0] at h1; exact absurd h1 (by decide)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> by_contra hlt <;> rw [not_le] at hlt
  · refine h01 _ ?_ hc
    rw [ind_left c u l hl (fun v hv => ?_), hu, zmod2_add_self]
    have := (hB v hv).1; have := neg_abs_le (v 0); linarith
  · refine h01 _ (ind_eq_zero_right c u l (fun v hv => ?_)) hc
    have := (hB v hv).1; have := le_abs_self (v 0); linarith
  · refine h01 _ (ind_eq_zero_row c u l (fun v hv => ?_)) hc
    have := (hB v hv).2; have := neg_abs_le (v 1); omega
  · refine h01 _ (ind_eq_zero_row c u l (fun v hv => ?_)) hc
    have := (hB v hv).2; have := le_abs_self (v 1); omega

lemma zmod2_iff (a b : ZMod 2) : ((a = 1 ↔ b = 1) ↔ a + b = 0) := by
  revert a b; decide

end JordanAux

open JordanAux FaceGraph in
/-- **The Jordan curve theorem** for closed trails of `ℤ²`, in the form used in the proof of
Lemma 5.2: there is a finite set `I` of faces (the faces inside `γ`) such that, for every edge from
`x` to `y`, its left and right faces lie on different sides of `I` if and only if `{x, y}` is an edge
of `γ`. -/
theorem jordan_faces {u : Pt 2} (γ : gridGraph.Walk u u) (hγ : γ.IsTrail) :
    ∃ I : Finset (Pt 2), ∀ x y, ZAdj x y →
      ((leftFace x y ∈ I ↔ rightFace x y ∈ I) ↔ s(x, y) ∉ γ.edges) := by
  classical
  have hl := isWalk_support_tail γ
  have hu := wend_support_tail γ
  refine ⟨(ind_finite hl hu).toFinset, fun x y hxy => ?_⟩
  simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq]
  rw [zmod2_iff, ind_left_add_right hl hu hxy, cnt_support_tail]
  by_cases hm : s(x, y) ∈ γ.edges
  · rw [List.count_eq_one_of_mem hγ.edges_nodup hm]
    simp only [hm, not_true_eq_false, iff_false, Nat.cast_one]
    decide
  · rw [List.count_eq_zero_of_not_mem hm]
    simp [hm]

end StationaryHarmonic.Planarity
