import StationaryHarmonic.Homogenization.Defs

/-!
# Section 6.1: the enlarged planar graph in the proof of Lemma 6.3

Paper: Section 6.1, proof of Lemma 6.3: `ℤ²` with a vertex `z₀`
added inside a face and joined to three of its vertices (`FaceGraphAdj y`, with `z₀ = none`). The
proof uses that removing at most two vertices does not disconnect this graph, and that it is planar
(the "`K_{3,3}`-minor argument used in proofs of Tutte's embedding theorem"). Mathlib has no
planarity, so planarity is stated in the form used: no `K_{3,3}` minor with three single-vertex
branch sets. The numbers in this file (Section 6.1, Lemma 6.3) are those of the text this proof was first written from, not of the paper.

| Lean | Paper |
| --- | --- |
| `face_graph_three_connected` | "Removing at most two vertices does not disconnect the enlarged graph" |
| `face_graph_no_K33` | planarity of the enlarged graph: no `K_{3,3}` minor |

Proofs (helpers in `FaceGraph`). Three-connectivity: a vertex off `X` has a ray free of `X` (each
vertex of `X` lies on at most one of its four rays) that reaches the boundary of a large box, which
avoids `X` and is connected. No `K_{3,3}` minor: the enlarged graph is a minor of `ℤ²` (scale 3:
`some x` ↦ the plus around `3x`, `none` ↦ the block `3z + {1,2}²`, see `psi`), and `ℤ²` has none
(`noK33_Z2`). For the latter, a tripod in one branch set gives three walks from a vertex `x` to a
common end; crossing parities of rays (`ind`, `typ`) are constant on the cells around the sixth
branch set, constant up to `v_k` along the private part of the `k`-th walk, and the three cosets
met at `x` have empty intersection (`wedge`), a discrete Jordan-curve argument (`core`).
-/

noncomputable section

open Finset

namespace StationaryHarmonic.Homogenization

namespace FaceGraph

/-- The point `(u, v)` of `ℤ²`. -/
abbrev pt (u v : ℤ) : Pt 2 := ![u, v]

lemma pt_eta (x : Pt 2) : pt (x 0) (x 1) = x := by
  funext i; fin_cases i <;> rfl

/-- One step of a walk in the enlarged graph avoiding `X`. -/
def Rel (y : Fin 3 → Pt 2) (X : Finset (Option (Pt 2))) (a b : Option (Pt 2)) : Prop :=
  a ∉ X ∧ b ∉ X ∧ FaceGraphAdj y a b

lemma zadj_symm {x x' : Pt 2} (h : ZAdj x x') : ZAdj x' x := by
  obtain ⟨j, h | h⟩ := h
  · exact ⟨j, Or.inr (by rw [h]; abel)⟩
  · exact ⟨j, Or.inl (by rw [h]; abel)⟩

lemma faceGraphAdj_symm {y : Fin 3 → Pt 2} {a b : Option (Pt 2)} (h : FaceGraphAdj y a b) :
    FaceGraphAdj y b a := by
  match a, b with
  | some a, some b => exact zadj_symm h
  | none, some b => exact h
  | some a, none => exact h
  | none, none => exact h.elim

lemma rtg_symm {y : Fin 3 → Pt 2} {X : Finset (Option (Pt 2))} {a b : Option (Pt 2)}
    (h : Relation.ReflTransGen (Rel y X) a b) : Relation.ReflTransGen (Rel y X) b a :=
  by
    induction h with
    | refl => exact .refl
    | tail _ hbc ih =>
      exact Relation.ReflTransGen.head ⟨hbc.2.1, hbc.1, faceGraphAdj_symm hbc.2.2⟩ ih

lemma zadj_h (u v : ℤ) : ZAdj (pt u v) (pt (u + 1) v) :=
  ⟨0, Or.inl (by funext i; fin_cases i <;> simp [unitVec])⟩

lemma zadj_v (u v : ℤ) : ZAdj (pt u v) (pt u (v + 1)) :=
  ⟨1, Or.inl (by funext i; fin_cases i <;> simp [unitVec])⟩

variable {y : Fin 3 → Pt 2} {X : Finset (Option (Pt 2))}

lemma seg_h (v u : ℤ) : ∀ u', u ≤ u' → (∀ i, u ≤ i → i ≤ u' → some (pt i v) ∉ X) →
    Relation.ReflTransGen (Rel y X) (some (pt u v)) (some (pt u' v)) := by
  intro u' hu'
  induction u', hu' using Int.leInduction with
  | base => intro _; exact .refl
  | succ n hn ih =>
    intro h
    exact (ih fun i h1 h2 => h i h1 (by omega)).tail
      ⟨h n hn (by omega), h (n + 1) (by omega) le_rfl, zadj_h n v⟩

lemma seg_v (u v : ℤ) : ∀ v', v ≤ v' → (∀ i, v ≤ i → i ≤ v' → some (pt u i) ∉ X) →
    Relation.ReflTransGen (Rel y X) (some (pt u v)) (some (pt u v')) := by
  intro v' hv'
  induction v', hv' using Int.leInduction with
  | base => intro _; exact .refl
  | succ n hn ih =>
    intro h
    exact (ih fun i h1 h2 => h i h1 (by omega)).tail
      ⟨h n hn (by omega), h (n + 1) (by omega) le_rfl, zadj_v u n⟩

/-- A horizontal segment avoiding `X` connects its ends, in either order. -/
lemma seg_h' (v u u' : ℤ) (h : ∀ i, min u u' ≤ i → i ≤ max u u' → some (pt i v) ∉ X) :
    Relation.ReflTransGen (Rel y X) (some (pt u v)) (some (pt u' v)) := by
  rcases le_total u u' with hu | hu
  · exact seg_h v u u' hu fun i h1 h2 => h i (by omega) (by omega)
  · exact rtg_symm (seg_h v u' u hu fun i h1 h2 => h i (by omega) (by omega))

/-- A vertical segment avoiding `X` connects its ends, in either order. -/
lemma seg_v' (u v v' : ℤ) (h : ∀ i, min v v' ≤ i → i ≤ max v v' → some (pt u i) ∉ X) :
    Relation.ReflTransGen (Rel y X) (some (pt u v)) (some (pt u v')) := by
  rcases le_total v v' with hv | hv
  · exact seg_v u v v' hv fun i h1 h2 => h i (by omega) (by omega)
  · exact rtg_symm (seg_v u v' v hv fun i h1 h2 => h i (by omega) (by omega))

section Frame

variable {M : ℤ} (hM : ∀ x, some x ∈ X → |x 0| < M ∧ |x 1| < M)
include hM

lemma not_mem_of_big {x : Pt 2} (h : M ≤ |x 0| ∨ M ≤ |x 1|) : some x ∉ X := fun hx => by
  have := hM x hx
  rcases h with h | h <;> linarith [this.1, this.2]

/-- The top side of the frame `∂[-M, M]²` reaches the corner `(M, M)`. -/
lemma top_reach (i : ℤ) : Relation.ReflTransGen (Rel y X) (some (pt i M)) (some (pt M M)) :=
  seg_h' M i M fun j _ _ => not_mem_of_big hM (Or.inr (by simp [le_abs_self]))

lemma right_reach (i : ℤ) : Relation.ReflTransGen (Rel y X) (some (pt M i)) (some (pt M M)) :=
  seg_v' M i M fun j _ _ => not_mem_of_big hM (Or.inl (by simp [le_abs_self]))

lemma bottom_reach (i : ℤ) :
    Relation.ReflTransGen (Rel y X) (some (pt i (-M))) (some (pt M M)) :=
  (seg_h' (-M) i M fun j _ _ => not_mem_of_big hM (Or.inr (by simp [le_abs_self]))).trans
    (right_reach hM (-M))

lemma left_reach (i : ℤ) :
    Relation.ReflTransGen (Rel y X) (some (pt (-M) i)) (some (pt M M)) :=
  (seg_v' (-M) i M fun j _ _ => not_mem_of_big hM (Or.inl (by simp [le_abs_self]))).trans
    (top_reach hM (-M))

/-- The ray from `p` (up, down, right, left) on which a vertex lies (`0` if on none). -/
def dirOf (p : Pt 2) : Option (Pt 2) → Fin 4
  | none => 0
  | some x =>
    if x 0 = p 0 ∧ p 1 < x 1 then 0 else if x 0 = p 0 ∧ x 1 < p 1 then 1
    else if x 1 = p 1 ∧ p 0 < x 0 then 2 else 3

omit hM in
lemma not_mem_of_dir {p x : Pt 2} {d : Fin 4} (hd : d ∉ X.image (dirOf p))
    (hx : dirOf p (some x) = d) : some x ∉ X :=
  fun h => hd (hx ▸ Finset.mem_image_of_mem _ h)

/-- A vertex `some p ∉ X` of the box `[-M, M]²` reaches the corner `(M, M)` when `X` has at most two
vertices: one of the four rays from `p` avoids `X` and leads to the frame. -/
lemma reach (hX : X.card ≤ 2) (p : Pt 2) (hp : some p ∉ X) (hp0 : |p 0| ≤ M) (hp1 : |p 1| ≤ M) :
    Relation.ReflTransGen (Rel y X) (some p) (some (pt M M)) := by
  obtain ⟨d, -, hd⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := X.image (dirOf p))
    (t := Finset.univ) (by simp; exact (Finset.card_image_le).trans_lt (by omega))
  have hp' : some (pt (p 0) (p 1)) ∉ X := by rwa [pt_eta]
  rw [← pt_eta p]
  have h0 := abs_le.1 hp0
  have h1 := abs_le.1 hp1
  fin_cases d
  · refine (seg_v' (p 0) (p 1) M fun i hi1 hi2 => ?_).trans (top_reach hM _)
    rcases eq_or_lt_of_le (show p 1 ≤ i by omega) with h | h
    · rwa [← h]
    · exact not_mem_of_dir hd (by simp [dirOf, h])
  · refine (seg_v' (p 0) (p 1) (-M) fun i hi1 hi2 => ?_).trans (bottom_reach hM _)
    rcases eq_or_lt_of_le (show i ≤ p 1 by omega) with h | h
    · rwa [h]
    · exact not_mem_of_dir hd (by simp [dirOf, h, h.not_gt])
  · refine (seg_h' (p 1) (p 0) M fun i hi1 hi2 => ?_).trans (right_reach hM _)
    rcases eq_or_lt_of_le (show p 0 ≤ i by omega) with h | h
    · rwa [← h]
    · exact not_mem_of_dir hd (by simp [dirOf, h, h.ne'])
  · refine (seg_h' (p 1) (p 0) (-M) fun i hi1 hi2 => ?_).trans (left_reach hM _)
    rcases eq_or_lt_of_le (show i ≤ p 0 by omega) with h | h
    · rwa [h]
    · exact not_mem_of_dir hd (by simp [dirOf, h.ne, h.not_gt])

end Frame

end FaceGraph

/-- Proof of Lemma 6.3: removing at most two vertices does not disconnect the enlarged graph (`ℤ²`
with a vertex `z₀ = none` inside the face `z + [0, 1]²` joined to three of its vertices). -/
theorem face_graph_three_connected (z : Pt 2) (y : Fin 3 → Pt 2)
    (hy : ∀ k, ∃ l, y k = faceVertex z l) (hyinj : Function.Injective y)
    (X : Finset (Option (Pt 2))) (hX : X.card ≤ 2) :
    ∀ a b, a ∉ X → b ∉ X →
      Relation.ReflTransGen (fun a b => a ∉ X ∧ b ∉ X ∧ FaceGraphAdj y a b) a b := by
  classical
  have _ := hy  -- the three vertices may be anywhere for this statement
  intro a b ha hb
  let f : Option (Pt 2) → ℤ := fun o => o.elim 0 (fun x => |x 0| + |x 1|)
  let S := insert a (insert b (X ∪ Finset.univ.image (fun k => some (y k))))
  let M := 1 + ∑ o ∈ S, f o
  have hf : ∀ o, 0 ≤ f o := by
    intro o; cases o <;> simp only [f, Option.elim] <;> positivity
  have hS : ∀ x, some x ∈ S → |x 0| < M ∧ |x 1| < M := by
    intro x hx
    have h1 : f (some x) ≤ ∑ o ∈ S, f o := Finset.single_le_sum (fun o _ => hf o) hx
    have h2 : f (some x) = |x 0| + |x 1| := rfl
    have h3 : M = 1 + ∑ o ∈ S, f o := rfl
    constructor <;> linarith [abs_nonneg (x 0), abs_nonneg (x 1)]
  have hM : ∀ x, some x ∈ X → |x 0| < M ∧ |x 1| < M := fun x hx => hS x (by simp [S, hx])
  have key : ∀ c ∈ S, c ∉ X → Relation.ReflTransGen (FaceGraph.Rel y X) c (some (FaceGraph.pt M M)) := by
    intro c hcS hc
    cases c with
    | some p => exact FaceGraph.reach hM hX p hc (hS p hcS).1.le (hS p hcS).2.le
    | none =>
      obtain ⟨k, hk⟩ : ∃ k, some (y k) ∉ X := by
        by_contra hcon
        push Not at hcon
        have h3 : (Finset.univ.image (fun k => some (y k))).card ≤ X.card :=
          Finset.card_le_card (by
            intro o ho
            obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 ho
            exact hcon k)
        rw [Finset.card_image_of_injective (f := fun k => some (y k)) _
          ((Option.some_injective _).comp hyinj)] at h3
        simp at h3
        omega
      have hkS : some (y k) ∈ S := by simp [S]
      exact Relation.ReflTransGen.head ⟨hc, hk, k, rfl⟩
        (FaceGraph.reach hM hX (y k) hk (hS _ hkS).1.le (hS _ hkS).2.le)
  exact (key a (by simp [S]) ha).trans (FaceGraph.rtg_symm (key b (by simp [S]) hb))

namespace FaceGraph

/-! ### Walks in `ℤ²` and their crossing index (for `face_graph_no_K33`) -/

lemma pt_ext_iff' {a b : Pt 2} : a = b ↔ a 0 = b 0 ∧ a 1 = b 1 := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h0, h1⟩; funext i; fin_cases i <;> assumption

@[simp] lemma add_e1_0 (c : Pt 2) : (c + e₁) 0 = c 0 + 1 := by simp [unitVec]
@[simp] lemma add_e1_1 (c : Pt 2) : (c + e₁) 1 = c 1 := by simp [unitVec]
@[simp] lemma add_e2_0 (c : Pt 2) : (c + e₂) 0 = c 0 := by simp [unitVec]
@[simp] lemma add_e2_1 (c : Pt 2) : (c + e₂) 1 = c 1 + 1 := by simp [unitVec]
@[simp] lemma sub_e1_0 (c : Pt 2) : (c - e₁) 0 = c 0 - 1 := by simp [unitVec]
@[simp] lemma sub_e1_1 (c : Pt 2) : (c - e₁) 1 = c 1 := by simp [unitVec]
@[simp] lemma sub_e2_0 (c : Pt 2) : (c - e₂) 0 = c 0 := by simp [unitVec]
@[simp] lemma sub_e2_1 (c : Pt 2) : (c - e₂) 1 = c 1 - 1 := by simp [unitVec]

lemma zadj_coords {a b : Pt 2} (h : ZAdj a b) :
    (b 0 = a 0 ∧ (b 1 = a 1 + 1 ∨ b 1 = a 1 - 1)) ∨
      (b 1 = a 1 ∧ (b 0 = a 0 + 1 ∨ b 0 = a 0 - 1)) := by
  obtain ⟨j, h | h⟩ := h <;> fin_cases j <;> subst h <;> simp [unitVec]

lemma zadj_of_coords {a b : Pt 2}
    (h : (b 0 = a 0 ∧ (b 1 = a 1 + 1 ∨ b 1 = a 1 - 1)) ∨
      (b 1 = a 1 ∧ (b 0 = a 0 + 1 ∨ b 0 = a 0 - 1))) : ZAdj a b := by
  rcases h with ⟨h0, h1 | h1⟩ | ⟨h1, h0 | h0⟩
  · exact ⟨1, Or.inl (pt_ext_iff'.2 ⟨by simp [h0, unitVec], by simp [h1, unitVec]⟩)⟩
  · exact ⟨1, Or.inr (pt_ext_iff'.2 ⟨by simp [h0, unitVec], by simp [h1, unitVec]⟩)⟩
  · exact ⟨0, Or.inl (pt_ext_iff'.2 ⟨by simp [h0, unitVec], by simp [h1, unitVec]⟩)⟩
  · exact ⟨0, Or.inr (pt_ext_iff'.2 ⟨by simp [h0, unitVec], by simp [h1, unitVec]⟩)⟩

/-- A walk in `ℤ²` from `a` through the vertices of `l`. -/
def IsWalk : Pt 2 → List (Pt 2) → Prop
  | _, [] => True
  | a, b :: l => ZAdj a b ∧ IsWalk b l

/-- The end of the walk from `a` through `l`. -/
def wend : Pt 2 → List (Pt 2) → Pt 2
  | a, [] => a
  | _, b :: l => wend b l

/-- `1` if the step `a b` is the vertical edge `{(i, c₁), (i, c₁+1)}` with `i > c₀`, which crosses the
ray from the centre of the cell `c + [0,1]²` to the right. -/
def cross (c a b : Pt 2) : ZMod 2 :=
  if a 0 = b 0 ∧ c 0 < a 0 ∧ ((a 1 = c 1 ∧ b 1 = c 1 + 1) ∨ (b 1 = c 1 ∧ a 1 = c 1 + 1)) then 1
  else 0

/-- The crossing index of the cell `c` with respect to a walk. -/
def ind (c : Pt 2) : Pt 2 → List (Pt 2) → ZMod 2
  | _, [] => 0
  | a, b :: l => cross c a b + ind c b l

/-- `1` if the step `a b` traverses the edge `{p, q}`. -/
def stepIs (p q a b : Pt 2) : ZMod 2 := if (a = p ∧ b = q) ∨ (a = q ∧ b = p) then 1 else 0

/-- The number of traversals of the edge `{p, q}` by a walk, mod 2. -/
def cnt (p q : Pt 2) : Pt 2 → List (Pt 2) → ZMod 2
  | _, [] => 0
  | a, b :: l => stepIs p q a b + cnt p q b l

/-- `1` if `p` lies on the half-line `{(i, c₁ + 1) : i > c₀}`. -/
def onL (c p : Pt 2) : ZMod 2 := if p 1 = c 1 + 1 ∧ c 0 < p 0 then 1 else 0

/-- Crossing a vertical edge of the dual lattice: the index of a step jumps by the traversal of the
edge `{c + e₁, c + e₁ + e₂}` between the cells `c` and `c + e₁`. -/
lemma cross_jump_h (c a b : Pt 2) :
    cross c a b + cross (c + e₁) a b = stepIs (c + e₁) (c + e₁ + e₂) a b := by
  simp only [cross, stepIs, pt_ext_iff', add_e1_0, add_e1_1, add_e2_0, add_e2_1]
  split_ifs <;> first | decide | omega

/-- Crossing a horizontal edge of the dual lattice, between the cells `c` and `c + e₂`. -/
lemma cross_jump_v (c : Pt 2) {a b : Pt 2} (h : ZAdj a b) :
    cross c a b + cross (c + e₂) a b = stepIs (c + e₂) (c + e₂ + e₁) a b + onL c a + onL c b := by
  have := zadj_coords h
  simp only [cross, stepIs, onL, pt_ext_iff', add_e1_0, add_e1_1, add_e2_0, add_e2_1]
  split_ifs <;> first | decide | omega

lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by fin_cases x <;> decide

/-- The index of a walk jumps across the vertical edge between the cells `c` and `c + e₁` by the
number of traversals of that edge. -/
lemma ind_jump_h (c : Pt 2) : ∀ (a : Pt 2) (l : List (Pt 2)),
    ind c a l + ind (c + e₁) a l = cnt (c + e₁) (c + e₁ + e₂) a l
  | _, [] => by simp [ind, cnt]
  | a, b :: l => by
    simp only [ind, cnt]
    linear_combination cross_jump_h c a b + ind_jump_h c b l

/-- The index of a walk jumps across the horizontal edge between the cells `c` and `c + e₂` by the
number of traversals of that edge, up to the ends of the walk on the half-line `L c`. -/
lemma ind_jump_v (c : Pt 2) : ∀ (a : Pt 2) (l : List (Pt 2)), IsWalk a l →
    ind c a l + ind (c + e₂) a l = cnt (c + e₂) (c + e₂ + e₁) a l + onL c a + onL c (wend a l)
  | a, [], _ => by
    simp only [ind, cnt, wend]
    linear_combination -(zmod2_add_self (onL c a))
  | a, b :: l, h => by
    simp only [ind, cnt, wend]
    linear_combination cross_jump_v c h.1 + ind_jump_v c b l h.2 + zmod2_add_self (onL c b)

lemma stepIs_comm (p q a b : Pt 2) : stepIs p q a b = stepIs q p a b := by
  unfold stepIs; congr 1; exact propext (by tauto)

lemma cnt_comm (p q : Pt 2) : ∀ (a : Pt 2) (l : List (Pt 2)), cnt p q a l = cnt q p a l
  | _, [] => rfl
  | a, b :: l => by simp only [cnt]; rw [stepIs_comm, cnt_comm p q b l]

/-! ### The type of a cell with respect to three walks -/

/-- The cells around the vertex `v`: NE, NW, SW, SE. -/
def cellAt (v : Pt 2) : Fin 4 → Pt 2 := ![v, v - e₁, v - e₁ - e₂, v - e₂]

/-- The neighbours of `v`: E, N, W, S. The edge to `nb v i` separates `cellAt v (i - 1)` and
`cellAt v i`. -/
def nb (v : Pt 2) : Fin 4 → Pt 2 := ![v + e₁, v + e₂, v - e₁, v - e₂]

section Typ

variable (x : Pt 2) (π : Fin 3 → List (Pt 2))

/-- The type of the cell `c` with respect to three walks from `x`. -/
def typ (c : Pt 2) : ZMod 2 × ZMod 2 :=
  (ind c x (π 0) + ind c x (π 1), ind c x (π 1) + ind c x (π 2))

/-- The jump of the type across the edge `{p, q}`. -/
def jvec (p q : Pt 2) : ZMod 2 × ZMod 2 :=
  (cnt p q x (π 0) + cnt p q x (π 1), cnt p q x (π 1) + cnt p q x (π 2))

lemma typ_jump_h (c : Pt 2) : typ x π c + typ x π (c + e₁) = jvec x π (c + e₁) (c + e₁ + e₂) := by
  ext
  · simp only [typ, jvec, Prod.fst_add]
    linear_combination ind_jump_h c x (π 0) + ind_jump_h c x (π 1)
  · simp only [typ, jvec, Prod.snd_add]
    linear_combination ind_jump_h c x (π 1) + ind_jump_h c x (π 2)

lemma jvec_comm (p q : Pt 2) : jvec x π p q = jvec x π q p := by
  simp only [jvec, cnt_comm p q]

variable {x π} {e : Pt 2} (hw : ∀ k, IsWalk x (π k)) (he : ∀ k, wend x (π k) = e)
include hw he

lemma typ_jump_v (c : Pt 2) : typ x π c + typ x π (c + e₂) = jvec x π (c + e₂) (c + e₂ + e₁) := by
  have j := fun k => ind_jump_v c x (π k) (hw k)
  simp only [he] at j
  ext
  · simp only [typ, jvec, Prod.fst_add]
    linear_combination j 0 + j 1 + zmod2_add_self (onL c x) + zmod2_add_self (onL c e)
  · simp only [typ, jvec, Prod.snd_add]
    linear_combination j 1 + j 2 + zmod2_add_self (onL c x) + zmod2_add_self (onL c e)

/-- Around a vertex `v`, the type jumps across the edge to `nb v i` by `jvec x π v (nb v i)`. -/
lemma vertex_jump (v : Pt 2) (i : Fin 4) :
    typ x π (cellAt v (i - 1)) + typ x π (cellAt v i) = jvec x π v (nb v i) := by
  fin_cases i
  · have h := typ_jump_v hw he (v - e₂)
    simp only [sub_add_cancel] at h
    simpa [cellAt, nb] using h
  · have h := typ_jump_h x π (v - e₁)
    simp only [sub_add_cancel] at h
    simpa [cellAt, nb, add_comm] using h
  · have h := typ_jump_v hw he (v - e₁ - e₂)
    simp only [sub_add_cancel] at h
    rw [jvec_comm] at h
    simpa [cellAt, nb, add_comm] using h
  · have h := typ_jump_h x π (v - e₁ - e₂)
    rw [show v - e₁ - e₂ + e₁ = v - e₂ by abel, sub_add_cancel] at h
    rw [jvec_comm] at h
    simpa [cellAt, nb] using h

end Typ

lemma cnt_eq_zero {p q : Pt 2} : ∀ (a : Pt 2) (l : List (Pt 2)), p ≠ a → p ∉ l → cnt p q a l = 0
  | _, [], _, _ => rfl
  | a, b :: l, ha, hl => by
    have hb : p ≠ b := fun h => hl (h ▸ List.mem_cons_self ..)
    simp only [cnt]
    rw [cnt_eq_zero b l hb (fun h => hl (List.mem_cons_of_mem _ h))]
    simp [stepIs, Ne.symm ha, Ne.symm hb]

lemma cnt_head {x q b : Pt 2} {l : List (Pt 2)} (hx : x ∉ b :: l) (hq : q ≠ x) :
    cnt x q x (b :: l) = if b = q then 1 else 0 := by
  have hb : x ≠ b := fun h => hx (h ▸ List.mem_cons_self ..)
  simp only [cnt]
  rw [cnt_eq_zero b l hb (fun h => hx (List.mem_cons_of_mem _ h))]
  simp [stepIs, Ne.symm hq]

/-- The jump vectors `v₀ = (1, 0)`, `v₁ = (1, 1)`, `v₂ = (0, 1)` of the three walks. -/
def vk : Fin 3 → ZMod 2 × ZMod 2 := ![(1, 0), (1, 1), (0, 1)]

/-- `a` and `b` lie in the same coset of `{0, w}`. -/
def rel (w a b : ZMod 2 × ZMod 2) : Prop := a = b ∨ a = b + w

lemma prod_add_self (a : ZMod 2 × ZMod 2) : a + a = 0 := by
  ext <;> simp [zmod2_add_self]

lemma rel_symm {w a b : ZMod 2 × ZMod 2} (h : rel w a b) : rel w b a := by
  rcases h with rfl | rfl
  · exact Or.inl rfl
  · right; rw [add_assoc, prod_add_self, add_zero]

lemma rel_trans {w a b c : ZMod 2 × ZMod 2} (h : rel w a b) (h' : rel w b c) : rel w a c := by
  rcases h with rfl | rfl <;> rcases h' with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inr rfl
  · left; rw [add_assoc, prod_add_self, add_zero]

lemma rel_of_add {w a b : ZMod 2 × ZMod 2} (h : a + b = 0 ∨ a + b = w) : rel w a b := by
  rcases h with h | h
  · left; rw [← add_zero a, ← prod_add_self b, ← add_assoc, h, zero_add]
  · right; rw [← h, add_comm a b, ← add_assoc, prod_add_self, zero_add]

/-- If each jump around a vertex is `0` or `w`, the four cells around it lie in one coset. -/
lemma rel_around {w : ZMod 2 × ZMod 2} {t : Fin 4 → ZMod 2 × ZMod 2}
    (h : ∀ i, t (i - 1) + t i = 0 ∨ t (i - 1) + t i = w) (i j : Fin 4) : rel w (t i) (t j) := by
  have h0 : ∀ i, rel w (t i) (t 0) := by
    have r1 : rel w (t 1) (t 0) := rel_symm (rel_of_add (h 1))
    have r2 : rel w (t 2) (t 1) := rel_symm (rel_of_add (h 2))
    have r3 : rel w (t 3) (t 0) := rel_of_add (h 0)
    intro i; fin_cases i
    · exact Or.inl rfl
    · exact r1
    · exact rel_trans r2 r1
    · exact r3
  exact rel_trans (h0 i) (rel_symm (h0 j))

lemma zadj_nb {u u' : Pt 2} (h : ZAdj u u') : ∃ i, u' = nb u i := by
  obtain ⟨j, h | h⟩ := h <;> fin_cases j
  · exact ⟨0, h⟩
  · exact ⟨1, h⟩
  · exact ⟨2, h⟩
  · exact ⟨3, h⟩

lemma nb_zadj (u : Pt 2) (i : Fin 4) : ZAdj u (nb u i) := by
  fin_cases i
  · exact ⟨0, Or.inl rfl⟩
  · exact ⟨1, Or.inl rfl⟩
  · exact ⟨0, Or.inr rfl⟩
  · exact ⟨1, Or.inr rfl⟩

/-- The cell `cellAt u i` flanks the edge to `nb u i`, so it is also around `nb u i`. -/
lemma cell_shared (u : Pt 2) (i : Fin 4) : cellAt u i = cellAt (nb u i) (i + 1) := by
  fin_cases i <;> simp [cellAt, nb]
  abel

lemma nb_injective (u : Pt 2) : Function.Injective (nb u) := by
  intro i j h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  fin_cases i <;> fin_cases j <;> simp [nb, unitVec] at h0 h1 ⊢ <;> omega

/-- The jump at the start `x` across the edge in direction `i`, when the three walks leave `x` in the
directions `d₀, d₁, d₂`. -/
def J (d0 d1 d2 i : Fin 4) : ZMod 2 × ZMod 2 :=
  ((if d0 = i then 1 else 0) + (if d1 = i then 1 else 0),
   (if d1 = i then 1 else 0) + (if d2 = i then 1 else 0))

/-- The types of the four cells around `x`, determined by the type `t0` of the first one. -/
def T (d0 d1 d2 : Fin 4) (t0 : ZMod 2 × ZMod 2) : Fin 4 → ZMod 2 × ZMod 2 :=
  ![t0, t0 + J d0 d1 d2 1, t0 + J d0 d1 d2 1 + J d0 d1 d2 2,
    t0 + J d0 d1 d2 1 + J d0 d1 d2 2 + J d0 d1 d2 3]

set_option maxRecDepth 10000 in
/-- The local picture at the start of the three walks: no type lies in all three cosets attached
to the three first edges (a finite check). -/
lemma wedge : ∀ (d0 d1 d2 : Fin 4), d0 ≠ d1 → d0 ≠ d2 → d1 ≠ d2 → ∀ (t0 τ : ZMod 2 × ZMod 2),
    ¬ (rel (vk 0) τ (T d0 d1 d2 t0 d0) ∧ rel (vk 1) τ (T d0 d1 d2 t0 d1) ∧
      rel (vk 2) τ (T d0 d1 d2 t0 d2)) := by
  unfold rel
  decide

lemma isWalk_append_left : ∀ (a : Pt 2) (l₁ l₂ : List (Pt 2)), IsWalk a (l₁ ++ l₂) → IsWalk a l₁
  | _, [], _, _ => trivial
  | _, b :: l₁, l₂, h => ⟨h.1, isWalk_append_left b l₁ l₂ h.2⟩

lemma nb_ne (x : Pt 2) (i : Fin 4) : nb x i ≠ x := by
  intro h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  fin_cases i <;> simp [nb, unitVec] at h0 h1

section Local

variable {x : Pt 2} {π : Fin 3 → List (Pt 2)}

/-- At a vertex used by no walk except `π k`, every jump is `0` or `v_k`. -/
lemma jvec_private {v : Pt 2} (k : Fin 3) (hvx : v ≠ x) (hv : ∀ m, m ≠ k → v ∉ π m) (q : Pt 2) :
    jvec x π v q = 0 ∨ jvec x π v q = vk k := by
  have hz : ∀ m, m ≠ k → cnt v q x (π m) = 0 := fun m hm => cnt_eq_zero x (π m) hvx (hv m hm)
  unfold jvec
  fin_cases k
  · rw [hz 1 (by decide), hz 2 (by decide)]
    generalize cnt v q x (π 0) = c; fin_cases c <;> decide
  · rw [hz 0 (by decide), hz 2 (by decide)]
    generalize cnt v q x (π 1) = c; fin_cases c <;> decide
  · rw [hz 0 (by decide), hz 1 (by decide)]
    generalize cnt v q x (π 2) = c; fin_cases c <;> decide

/-- At a vertex used by no walk, every jump is `0`. -/
lemma jvec_free {v : Pt 2} (hvx : v ≠ x) (hv : ∀ m, v ∉ π m) (q : Pt 2) : jvec x π v q = 0 := by
  simp [jvec, cnt_eq_zero x _ hvx (hv _)]

variable {e : Pt 2} (hw : ∀ k, IsWalk x (π k)) (he : ∀ k, wend x (π k) = e)
include hw he

/-- Around a vertex used by no walk, all four cells have the same type. -/
lemma around_free {v : Pt 2} (hvx : v ≠ x) (hv : ∀ m, v ∉ π m) (i j : Fin 4) :
    typ x π (cellAt v i) = typ x π (cellAt v j) := by
  have h := rel_around (w := 0) (t := fun i => typ x π (cellAt v i))
    (fun i => Or.inl ((vertex_jump hw he v i).trans (jvec_free hvx hv _))) i j
  rcases h with h | h
  · exact h
  · simpa using h

/-- Around a vertex used only by `π k`, all four cells lie in one coset of `{0, v_k}`. -/
lemma around_private {v : Pt 2} (k : Fin 3) (hvx : v ≠ x) (hv : ∀ m, m ≠ k → v ∉ π m)
    (i j : Fin 4) : rel (vk k) (typ x π (cellAt v i)) (typ x π (cellAt v j)) :=
  rel_around (t := fun i => typ x π (cellAt v i))
    (fun i => by rw [vertex_jump hw he v i]; exact jvec_private k hvx hv _) i j

/-- Along a walk of vertices used only by `π k`, all cells around lie in one coset. -/
lemma coset_walk (k : Fin 3) : ∀ (a : Pt 2) (l : List (Pt 2)), IsWalk a l →
    (∀ v ∈ a :: l, v ≠ x ∧ ∀ m, m ≠ k → v ∉ π m) →
    ∀ v ∈ a :: l, ∀ i j, rel (vk k) (typ x π (cellAt a i)) (typ x π (cellAt v j))
  | a, [], _, hp, v, hv, i, j => by
    obtain rfl : v = a := by simpa using hv
    exact around_private hw he k (hp v hv).1 (hp v hv).2 i j
  | a, b :: l, hl, hp, v, hv, i, j => by
    obtain ⟨i₀, hb⟩ := zadj_nb hl.1
    have ha := hp a (List.mem_cons_self ..)
    have hab : rel (vk k) (typ x π (cellAt a i)) (typ x π (cellAt b (i₀ + 1))) := by
      rw [hb, ← cell_shared]; exact around_private hw he k ha.1 ha.2 i i₀
    rcases List.mem_cons.1 hv with rfl | hv
    · exact around_private hw he k ha.1 ha.2 i j
    · exact rel_trans hab (coset_walk k b l hl.2 (fun u hu => hp u (List.mem_cons_of_mem _ hu))
        v hv (i₀ + 1) j)

omit hw he in
lemma jvec_start {d : Fin 3 → Fin 4} (hx : ∀ m, x ∉ π m)
    (hd : ∀ m, ∃ l, π m = nb x (d m) :: l) (i : Fin 4) :
    jvec x π x (nb x i) = J (d 0) (d 1) (d 2) i := by
  have hc : ∀ m, cnt x (nb x i) x (π m) = if d m = i then 1 else 0 := by
    intro m
    obtain ⟨l, hl⟩ := hd m
    have hxm := hx m
    rw [hl] at hxm ⊢
    rw [cnt_head hxm (nb_ne x i)]
    simp only [(nb_injective x).eq_iff]
  simp only [jvec, J, hc]

omit hw he in
lemma eq_add_of_add_eq {a b c : ZMod 2 × ZMod 2} (h : a + b = c) : b = a + c := by
  rw [← h, ← add_assoc, prod_add_self, zero_add]

/-- The types of the cells around the start `x`. -/
lemma typ_start {d : Fin 3 → Fin 4} (hx : ∀ m, x ∉ π m)
    (hd : ∀ m, ∃ l, π m = nb x (d m) :: l) (i : Fin 4) :
    typ x π (cellAt x i) = T (d 0) (d 1) (d 2) (typ x π (cellAt x 0)) i := by
  have h : ∀ i : Fin 4, typ x π (cellAt x i) = typ x π (cellAt x (i - 1)) + J (d 0) (d 1) (d 2) i :=
    fun i => eq_add_of_add_eq ((vertex_jump hw he x i).trans (jvec_start hx hd i))
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  simp only [show (1 : Fin 4) - 1 = 0 from rfl, show (2 : Fin 4) - 1 = 1 from rfl,
    show (3 : Fin 4) - 1 = 2 from rfl] at h1 h2 h3
  have e1 : typ x π (cellAt x 1) = T (d 0) (d 1) (d 2) (typ x π (cellAt x 0)) 1 := h1
  have e2 : typ x π (cellAt x 2) = T (d 0) (d 1) (d 2) (typ x π (cellAt x 0)) 2 := by
    rw [h2, h1]; rfl
  have e3 : typ x π (cellAt x 3) = T (d 0) (d 1) (d 2) (typ x π (cellAt x 0)) 3 := by
    rw [h3, h2, h1]; rfl
  fin_cases i
  exacts [rfl, e1, e2, e3]

/-- A connected set of vertices used by no walk: all cells around it have one type. -/
lemma typ_free_set (S : Set (Pt 2)) (hfree : ∀ s ∈ S, s ≠ x ∧ ∀ m, s ∉ π m) {a b : Pt 2}
    (hab : Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ ZAdj a b) a b) (ha : a ∈ S)
    (i j : Fin 4) : typ x π (cellAt a i) = typ x π (cellAt b j) := by
  induction hab generalizing j with
  | refl => exact around_free hw he (hfree _ ha).1 (hfree _ ha).2 i j
  | @tail b' c' _ hbc ih =>
    obtain ⟨i₀, hc⟩ := zadj_nb hbc.2.2
    rw [ih i₀, cell_shared b' i₀, ← hc]
    exact around_free hw he (hfree _ hbc.2.1).1 (hfree _ hbc.2.1).2 _ j

end Local

/-! ### Operations on walks -/

lemma wend_append : ∀ (a : Pt 2) (l₁ l₂ : List (Pt 2)), wend a (l₁ ++ l₂) = wend (wend a l₁) l₂
  | _, [], _ => rfl
  | _, b :: l₁, l₂ => wend_append b l₁ l₂

lemma isWalk_append : ∀ (a : Pt 2) (l₁ l₂ : List (Pt 2)), IsWalk a l₁ → IsWalk (wend a l₁) l₂ →
    IsWalk a (l₁ ++ l₂)
  | _, [], _, _, h₂ => h₂
  | _, b :: l₁, l₂, h₁, h₂ => ⟨h₁.1, isWalk_append b l₁ l₂ h₁.2 h₂⟩

lemma isWalk_suffix : ∀ (a : Pt 2) (p q : List (Pt 2)) (c : Pt 2), IsWalk a (p ++ c :: q) →
    IsWalk c q
  | _, [], _, _, h => h.2
  | _, b :: p, q, c, h => isWalk_suffix b p q c h.2

lemma wend_suffix : ∀ (a : Pt 2) (p q : List (Pt 2)) (c : Pt 2), wend a (p ++ c :: q) = wend c q
  | _, [], _, _ => rfl
  | _, b :: p, q, c => wend_suffix b p q c

lemma isWalk_snoc (a : Pt 2) (l : List (Pt 2)) (c : Pt 2) (h : IsWalk a l)
    (hc : ZAdj (wend a l) c) : IsWalk a (l ++ [c]) :=
  isWalk_append a l [c] h ⟨hc, trivial⟩

lemma wend_snoc (a : Pt 2) (l : List (Pt 2)) (c : Pt 2) : wend a (l ++ [c]) = c := by
  rw [wend_append]; rfl

/-- Reversal of a walk `a → l → b`. -/
lemma walk_rev : ∀ (a : Pt 2) (l : List (Pt 2)) (b : Pt 2), IsWalk a (l ++ [b]) →
    IsWalk b (a :: l).reverse ∧ wend b (a :: l).reverse = a
  | a, [], b, h => ⟨⟨zadj_symm h.1, trivial⟩, rfl⟩
  | a, c :: l, b, h => by
    obtain ⟨h1, h2⟩ := walk_rev c l b h.2
    rw [List.reverse_cons]
    refine ⟨isWalk_snoc _ _ _ h1 ?_, wend_snoc _ _ _⟩
    rw [h2]; exact zadj_symm h.1

lemma walk_of_rtg (B : Set (Pt 2)) {a b : Pt 2}
    (h : Relation.ReflTransGen (fun a b => a ∈ B ∧ b ∈ B ∧ ZAdj a b) a b) :
    ∃ l, IsWalk a l ∧ wend a l = b ∧ ∀ v ∈ l, v ∈ B := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[], trivial, rfl, by simp⟩
  | head hac _ ih =>
    obtain ⟨l, hl, he, hB⟩ := ih
    exact ⟨_ :: l, ⟨hac.2.2, hl⟩, he, by simpa using ⟨hac.2.1, hB⟩⟩

lemma walk_split {b a : Pt 2} {l p q : List (Pt 2)} (h : IsWalk b l) (hpq : b :: l = p ++ a :: q) :
    IsWalk a q ∧ wend a q = wend b l := by
  cases p with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at hpq
    obtain ⟨rfl, rfl⟩ := hpq
    exact ⟨h, rfl⟩
  | cons c p =>
    simp only [List.cons_append, List.cons.injEq] at hpq
    obtain ⟨rfl, rfl⟩ := hpq
    exact ⟨isWalk_suffix _ _ _ _ h, (wend_suffix _ _ _ _).symm⟩

/-- Loop erasure: a walk can be shortened to one without repeated vertices. -/
lemma walk_nodup : ∀ (a : Pt 2) (l : List (Pt 2)), IsWalk a l →
    ∃ l', IsWalk a l' ∧ wend a l' = wend a l ∧ (a :: l').Nodup ∧ ∀ v ∈ l', v ∈ l
  | a, [], _ => ⟨[], trivial, rfl, List.nodup_singleton a, by simp⟩
  | a, b :: l, h => by
    obtain ⟨l₁, hw₁, he₁, hn₁, hs₁⟩ := walk_nodup b l h.2
    have hsub : ∀ v ∈ b :: l₁, v ∈ b :: l := fun v hv => by
      rcases List.mem_cons.1 hv with rfl | hv
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (hs₁ v hv)
    by_cases ha : a ∈ b :: l₁
    · obtain ⟨p, q, hpq⟩ := List.append_of_mem ha
      obtain ⟨hq, heq⟩ := walk_split hw₁ hpq
      refine ⟨q, hq, by rw [heq, he₁]; rfl, ?_, fun v hv => hsub v ?_⟩
      · exact (hpq ▸ hn₁).of_append_right
      · rw [hpq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hv)
    · exact ⟨b :: l₁, ⟨h.1, hw₁⟩, he₁, List.nodup_cons.2 ⟨ha, hn₁⟩, hsub⟩

/-- The first vertex of a walk in a set `M`, and the reversed walk from it back to the start. -/
lemma first_hit (M : Pt 2 → Prop) : ∀ (a : Pt 2) (l : List (Pt 2)), IsWalk a l → M (wend a l) →
    ∃ x, M x ∧ ∃ R, IsWalk x R ∧ wend x R = a ∧ ∀ v ∈ R, ¬ M v ∧ v ∈ a :: l
  | a, [], _, hM => ⟨a, hM, [], trivial, rfl, by simp⟩
  | a, b :: l, h, hM => by
    by_cases ha : M a
    · exact ⟨a, ha, [], trivial, rfl, by simp⟩
    · obtain ⟨x, hx, R, hR, heR, hRv⟩ := first_hit M b l h.2 hM
      refine ⟨x, hx, R ++ [a], isWalk_snoc _ _ _ hR (by rw [heR]; exact zadj_symm h.1),
        wend_snoc _ _ _, fun v hv => ?_⟩
      rcases List.mem_append.1 hv with hv | hv
      · exact ⟨(hRv v hv).1, List.mem_cons_of_mem _ (hRv v hv).2⟩
      · obtain rfl : v = a := by simpa using hv
        exact ⟨ha, List.mem_cons_self ..⟩

lemma isWalk_join (a : Pt 2) (l₁ : List (Pt 2)) (b : Pt 2) (l₂ : List (Pt 2)) (h₁ : IsWalk a l₁)
    (hb : ZAdj (wend a l₁) b) (h₂ : IsWalk b l₂) : IsWalk a (l₁ ++ b :: l₂) :=
  isWalk_append a l₁ (b :: l₂) h₁ ⟨hb, h₂⟩

lemma wend_join (a : Pt 2) (l₁ : List (Pt 2)) (b : Pt 2) (l₂ : List (Pt 2)) :
    wend a (l₁ ++ b :: l₂) = wend b l₂ := by
  rw [wend_append]; rfl

lemma wend_mem : ∀ (a : Pt 2) (l : List (Pt 2)), wend a l ∈ a :: l
  | _, [] => List.mem_cons_self ..
  | _, b :: l => List.mem_cons_of_mem _ (wend_mem b l)

/-- Tripod: in a connected set `B`, three vertices are joined to one vertex `x` by walks inside `B`
that do not return to `x` and are pairwise disjoint after `x`. -/
lemma tripod (B : Set (Pt 2))
    (hB : ∀ a ∈ B, ∀ b ∈ B, Relation.ReflTransGen (fun a b => a ∈ B ∧ b ∈ B ∧ ZAdj a b) a b)
    (p : Fin 3 → Pt 2) (hp : ∀ k, p k ∈ B) :
    ∃ x ∈ B, ∃ γ : Fin 3 → List (Pt 2), (∀ k, IsWalk x (γ k) ∧ wend x (γ k) = p k) ∧
      (∀ k, ∀ v ∈ γ k, v ∈ B ∧ v ≠ x) ∧ (∀ k m, k ≠ m → ∀ v ∈ γ k, v ∉ γ m) := by
  obtain ⟨P₀, hP₀w, hP₀e, hP₀B⟩ := walk_of_rtg B (hB (p 0) (hp 0) (p 1) (hp 1))
  obtain ⟨P, hPw, hPe, hPn, hPs⟩ := walk_nodup (p 0) P₀ hP₀w
  rw [hP₀e] at hPe
  obtain ⟨Q, hQw, hQe, hQB⟩ := walk_of_rtg B (hB (p 2) (hp 2) (p 0) (hp 0))
  obtain ⟨x, hxM, R, hRw, hRe, hRv⟩ := first_hit (· ∈ p 0 :: P) (p 2) Q hQw
    (by rw [hQe]; exact List.mem_cons_self ..)
  obtain ⟨A, C, hAC⟩ := List.append_of_mem hxM
  have hMB : ∀ v ∈ p 0 :: P, v ∈ B := fun v hv => by
    rcases List.mem_cons.1 hv with rfl | hv
    · exact hp 0
    · exact hP₀B v (hPs v hv)
  have hn : (A ++ x :: C).Nodup := hAC ▸ hPn
  have hnA := (List.nodup_append.1 hn).2.2
  have hxC : x ∉ C := (List.nodup_cons.1 (List.nodup_append.1 hn).2.1).1
  have hAM : ∀ v ∈ A, v ∈ p 0 :: P := fun v hv => by rw [hAC]; exact List.mem_append_left _ hv
  have hCM : ∀ v ∈ C, v ∈ p 0 :: P := fun v hv => by
    rw [hAC]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hv)
  have hγ0 : IsWalk x A.reverse ∧ wend x A.reverse = p 0 := by
    cases A with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hAC
      exact ⟨trivial, hAC.1.symm⟩
    | cons a A' =>
      simp only [List.cons_append, List.cons.injEq] at hAC
      obtain ⟨rfl, rfl⟩ := hAC
      have hpre : IsWalk (p 0) (A' ++ [x]) :=
        isWalk_append_left (p 0) (A' ++ [x]) C (by simpa using hPw)
      exact walk_rev (p 0) A' x hpre
  refine ⟨x, hMB x hxM, ![A.reverse, C, R], ?_, ?_, ?_⟩
  · intro k
    fin_cases k
    · exact hγ0
    · obtain ⟨h1, h2⟩ := walk_split hPw hAC
      exact ⟨h1, h2.trans hPe⟩
    · exact ⟨hRw, hRe⟩
  · intro k v hv
    fin_cases k
    · have hv : v ∈ A := List.mem_reverse.1 hv
      exact ⟨hMB v (hAM v hv), fun h => hnA v hv x (List.mem_cons_self ..) h⟩
    · exact ⟨hMB v (hCM v hv), fun h => hxC (h ▸ hv)⟩
    · obtain ⟨h1, h2⟩ := hRv v hv
      refine ⟨?_, fun h => h1 (h ▸ hxM)⟩
      rcases List.mem_cons.1 h2 with rfl | h2
      · exact hp 2
      · exact hQB v h2
  · have d01 : ∀ v ∈ A.reverse, v ∉ C := fun v hv hv' =>
      hnA v (List.mem_reverse.1 hv) v (List.mem_cons_of_mem _ hv') rfl
    have d02 : ∀ v ∈ A.reverse, v ∉ R := fun v hv hv' =>
      (hRv v hv').1 (hAM v (List.mem_reverse.1 hv))
    have d12 : ∀ v ∈ C, v ∉ R := fun v hv hv' => (hRv v hv').1 (hCM v hv)
    intro k m hkm v hv
    fin_cases k <;> fin_cases m <;> simp at hkm hv ⊢
    · exact d01 v (List.mem_reverse.2 hv)
    · exact d02 v (List.mem_reverse.2 hv)
    · exact fun h => d01 v (List.mem_reverse.2 h) hv
    · exact d12 v hv
    · exact fun h => d02 v (List.mem_reverse.2 h) hv
    · exact fun h => d12 v h hv

/-- The core of the `K_{3,3}` argument in `ℤ²`: three walks `x → σ k ++ τ k` to a common end, whose
parts `σ k` are private (not `x`, not on the other walks, not on any `τ m`), and a connected set
`S` off the walks next to each `σ k`, cannot exist. -/
theorem core (x e : Pt 2) (σ τ : Fin 3 → List (Pt 2))
    (hw : ∀ k, IsWalk x (σ k ++ τ k)) (he : ∀ k, wend x (σ k ++ τ k) = e) (hσ : ∀ k, σ k ≠ [])
    (hpriv : ∀ k, ∀ v ∈ σ k, v ≠ x ∧ (∀ m, v ∉ τ m) ∧ ∀ m, m ≠ k → v ∉ σ m)
    (hxτ : ∀ m, x ∉ τ m) (S : Set (Pt 2))
    (hS : ∀ a ∈ S, ∀ b ∈ S, Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ ZAdj a b) a b)
    (hSfree : ∀ s ∈ S, s ≠ x ∧ ∀ m, s ∉ σ m ∧ s ∉ τ m)
    (hadj : ∀ k, ∃ r ∈ σ k, ∃ s ∈ S, ZAdj s r) : False := by
  let π : Fin 3 → List (Pt 2) := fun k => σ k ++ τ k
  have hw' : ∀ k, IsWalk x (π k) := hw
  have he' : ∀ k, wend x (π k) = e := he
  have hpv : ∀ k, ∀ v ∈ σ k, v ≠ x ∧ ∀ m, m ≠ k → v ∉ π m := by
    intro k v hv
    refine ⟨(hpriv k v hv).1, fun m hm h => ?_⟩
    rcases List.mem_append.1 h with h | h
    · exact (hpriv k v hv).2.2 m hm h
    · exact (hpriv k v hv).2.1 m h
  have hfree : ∀ s ∈ S, s ≠ x ∧ ∀ m, s ∉ π m := fun s hs =>
    ⟨(hSfree s hs).1, fun m h => (List.mem_append.1 h).elim ((hSfree s hs).2 m).1
      ((hSfree s hs).2 m).2⟩
  have hxπ : ∀ m, x ∉ π m := fun m h =>
    (List.mem_append.1 h).elim (fun h => (hpriv m x h).1 rfl) (hxτ m)
  choose hd tl hdtl using fun k => List.exists_cons_of_ne_nil (hσ k)
  have hadjx : ∀ k, ZAdj x (hd k) := fun k => by
    have := hw k; rw [hdtl k] at this; exact this.1
  choose dir hdir using fun k => zadj_nb (hadjx k)
  have hdmem : ∀ k, hd k ∈ σ k := fun k => by rw [hdtl k]; exact List.mem_cons_self ..
  have hdinj : ∀ k m, k ≠ m → dir k ≠ dir m := by
    intro k m hkm h
    have : hd k = hd m := by rw [hdir k, hdir m, h]
    exact (hpriv k _ (hdmem k)).2.2 m (Ne.symm hkm) (this ▸ hdmem m)
  have hπd : ∀ m, ∃ l, π m = nb x (dir m) :: l := fun m =>
    ⟨tl m ++ τ m, by simp only [π, hdtl m, hdir m, List.cons_append]⟩
  obtain ⟨-, -, s0, hs0, -⟩ := hadj 0
  have hrel : ∀ k, rel (vk k) (typ x π (cellAt s0 0))
      (T (dir 0) (dir 1) (dir 2) (typ x π (cellAt x 0)) (dir k)) := by
    intro k
    obtain ⟨r, hr, s, hs, hsr⟩ := hadj k
    obtain ⟨i₀, hri⟩ := zadj_nb hsr
    rw [← typ_start hw' he' hxπ hπd (dir k)]
    have h1 : typ x π (cellAt s0 0) = typ x π (cellAt r (i₀ + 1)) := by
      rw [typ_free_set hw' he' S hfree (hS s0 hs0 s hs) hs0 0 i₀, cell_shared, ← hri]
    have h2 : typ x π (cellAt x (dir k)) = typ x π (cellAt (hd k) (dir k + 1)) := by
      rw [cell_shared, ← hdir k]
    rw [h1, h2]
    have hwk : IsWalk (hd k) (tl k) := by
      have := hw k; rw [hdtl k] at this; exact isWalk_append_left _ _ _ this.2
    have hcw := coset_walk hw' he' k (hd k) (tl k) hwk
      (fun v hv => hpv k v (by rw [hdtl k]; exact hv)) r (by rw [← hdtl k]; exact hr)
    exact rel_symm (hcw (dir k + 1) (i₀ + 1))
  exact wedge _ _ _ (hdinj 0 1 (by decide)) (hdinj 0 2 (by decide)) (hdinj 1 2 (by decide)) _ _
    ⟨hrel 0, hrel 1, hrel 2⟩

/-- `ℤ²` has no `K_{3,3}` minor: there are no six pairwise disjoint connected sets
`W₀, W₁, W₂, A₀, A₁, A₂` with an edge between each `W l` and each `A k`. -/
theorem noK33_Z2 (W A : Fin 3 → Set (Pt 2))
    (hWc : ∀ l, ∀ a ∈ W l, ∀ b ∈ W l,
      Relation.ReflTransGen (fun a b => a ∈ W l ∧ b ∈ W l ∧ ZAdj a b) a b)
    (hAc : ∀ k, ∀ a ∈ A k, ∀ b ∈ A k,
      Relation.ReflTransGen (fun a b => a ∈ A k ∧ b ∈ A k ∧ ZAdj a b) a b)
    (hWW : ∀ l l', l ≠ l' → Disjoint (W l) (W l'))
    (hAA : ∀ k k', k ≠ k' → Disjoint (A k) (A k'))
    (hWA : ∀ l k, Disjoint (W l) (A k))
    (hadj : ∀ l k, ∃ w ∈ W l, ∃ a ∈ A k, ZAdj w a) : False := by
  choose w hw a ha hwa using hadj
  obtain ⟨x, hx, γ, hγw, hγB, hγd⟩ := tripod (W 0) (hWc 0) (fun k => w 0 k) (fun k => hw 0 k)
  choose α hαw hαe hαB using fun k => walk_of_rtg (A k) (hAc k _ (ha 0 k) _ (ha 2 k))
  choose β hβw hβe hβB using fun k => walk_of_rtg (A k) (hAc k _ (ha 2 k) _ (ha 1 k))
  choose ρ hρw hρe hρB using fun k => walk_of_rtg (W 1) (hWc 1 _ (hw 1 k) _ (hw 1 0))
  let σ : Fin 3 → List (Pt 2) := fun k => γ k ++ a 0 k :: (α k ++ β k)
  let τ : Fin 3 → List (Pt 2) := fun k => w 1 k :: ρ k
  have hσmem : ∀ k, ∀ v ∈ σ k, v ∈ γ k ∨ v ∈ A k := by
    intro k v hv
    rcases List.mem_append.1 hv with h | h
    · exact Or.inl h
    · right
      rcases List.mem_cons.1 h with rfl | h
      · exact ha 0 k
      · rcases List.mem_append.1 h with h | h
        · exact hαB k v h
        · exact hβB k v h
  have hτmem : ∀ k, ∀ v ∈ τ k, v ∈ W 1 := by
    intro k v hv
    rcases List.mem_cons.1 hv with rfl | h
    · exact hw 1 k
    · exact hρB k v h
  have hσW : ∀ k, ∀ v ∈ σ k, v ∈ W 0 ∨ v ∈ A k := fun k v hv =>
    (hσmem k v hv).imp (fun h => (hγB k v h).1) id
  have dWA : ∀ l k v, v ∈ W l → v ∉ A k := fun l k _ h h' => Set.disjoint_left.1 (hWA l k) h h'
  have dW : ∀ l l' v, l ≠ l' → v ∈ W l → v ∉ W l' := fun l l' _ hll h h' =>
    Set.disjoint_left.1 (hWW l l' hll) h h'
  have dA : ∀ k k' v, k ≠ k' → v ∈ A k → v ∉ A k' := fun k k' _ hkk h h' =>
    Set.disjoint_left.1 (hAA k k' hkk) h h'
  refine core x (w 1 0) σ τ ?_ ?_ ?_ ?_ ?_ (W 2) (hWc 2) ?_ ?_
  · intro k
    have h1 : IsWalk (a 0 k) (α k ++ β k) :=
      isWalk_append _ _ _ (hαw k) (by rw [hαe k]; exact hβw k)
    have h2 : wend (a 0 k) (α k ++ β k) = a 1 k := by rw [wend_append, hαe k, hβe k]
    have h3 : IsWalk (a 0 k) ((α k ++ β k) ++ w 1 k :: ρ k) :=
      isWalk_join _ _ _ _ h1 (by rw [h2]; exact zadj_symm (hwa 1 k)) (hρw k)
    show IsWalk x ((γ k ++ a 0 k :: (α k ++ β k)) ++ w 1 k :: ρ k)
    rw [List.append_assoc, List.cons_append]
    exact isWalk_join _ _ _ _ (hγw k).1 (by rw [(hγw k).2]; exact hwa 0 k) h3
  · intro k
    show wend x ((γ k ++ a 0 k :: (α k ++ β k)) ++ w 1 k :: ρ k) = w 1 0
    rw [wend_join, hρe k]
  · intro k; simp [σ]
  · intro k v hv
    refine ⟨?_, fun m hm => ?_, fun m hmk hm => ?_⟩
    · rcases hσmem k v hv with h | h
      · exact (hγB k v h).2
      · rintro rfl; exact dWA 0 k _ hx h
    · rcases hσW k v hv with h | h
      · exact dW 0 1 v (by decide) h (hτmem m v hm)
      · exact dWA 1 k v (hτmem m v hm) h
    · rcases hσmem k v hv with h | h
      · rcases hσmem m v hm with h' | h'
        · exact hγd k m (Ne.symm hmk) v h h'
        · exact dWA 0 m v (hγB k v h).1 h'
      · rcases hσW m v hm with h' | h'
        · exact dWA 0 k v h' h
        · exact dA k m v (Ne.symm hmk) h h'
  · intro m hm; exact dW 0 1 x (by decide) hx (hτmem m x hm)
  · intro s hs
    refine ⟨fun h => dW 2 0 s (by decide) hs (h ▸ hx), fun m => ⟨fun h => ?_,
      fun h => dW 2 1 s (by decide) hs (hτmem m s h)⟩⟩
    rcases hσW m s h with h' | h'
    · exact dW 2 0 s (by decide) hs h'
    · exact dWA 2 m s hs h'
  · intro k
    refine ⟨a 2 k, ?_, w 2 k, hw 2 k, hwa 2 k⟩
    have hm := wend_mem (a 0 k) (α k)
    rw [hαe k] at hm
    show a 2 k ∈ γ k ++ a 0 k :: (α k ++ β k)
    apply List.mem_append_right
    rcases List.mem_cons.1 hm with h | h
    · rw [h]; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ h)

/-! ### The enlarged graph as a minor of `ℤ²` (scale 3) -/

/-- The image of a vertex of the enlarged graph in `ℤ²`: the plus `{3x + t e_i : |t| ≤ 1}` for
`some x`, and the block `3z + {1, 2}²` for the added vertex `none`. -/
def psi (z : Pt 2) : Option (Pt 2) → Set (Pt 2)
  | some x => {p | (p 0 = 3 * x 0 ∧ 3 * x 1 - 1 ≤ p 1 ∧ p 1 ≤ 3 * x 1 + 1) ∨
      (p 1 = 3 * x 1 ∧ 3 * x 0 - 1 ≤ p 0 ∧ p 0 ≤ 3 * x 0 + 1)}
  | none => {p | 3 * z 0 + 1 ≤ p 0 ∧ p 0 ≤ 3 * z 0 + 2 ∧ 3 * z 1 + 1 ≤ p 1 ∧ p 1 ≤ 3 * z 1 + 2}

lemma psi_disjoint (z : Pt 2) {u v : Option (Pt 2)} (huv : u ≠ v) : Disjoint (psi z u) (psi z v) := by
  rw [Set.disjoint_left]
  intro p hp hq
  match u, v with
  | some a, some b =>
    simp only [psi, Set.mem_setOf_eq] at hp hq
    exact huv (congrArg some (pt_ext_iff'.2 ⟨by omega, by omega⟩))
  | some a, none =>
    simp only [psi, Set.mem_setOf_eq] at hp hq
    omega
  | none, some b =>
    simp only [psi, Set.mem_setOf_eq] at hp hq
    omega
  | none, none => exact huv rfl

@[simp] lemma pt_0 (a b : ℤ) : pt a b 0 = a := rfl
@[simp] lemma pt_1 (a b : ℤ) : pt a b 1 = b := rfl

lemma rtg_in_symm {S : Set (Pt 2)} {a b : Pt 2}
    (h : Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ ZAdj a b) a b) :
    Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ ZAdj a b) b a := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head ⟨hbc.2.1, hbc.1, zadj_symm hbc.2.2⟩ ih

lemma rtg_step_or_eq {S : Set (Pt 2)} {a b : Pt 2} (ha : a ∈ S) (hb : b ∈ S)
    (h : a = b ∨ ZAdj a b) : Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ ZAdj a b) a b := by
  rcases h with rfl | h
  · exact .refl
  · exact .single ⟨ha, hb, h⟩

lemma psi_conn (z : Pt 2) (u : Option (Pt 2)) : ∀ a ∈ psi z u, ∀ b ∈ psi z u,
    Relation.ReflTransGen (fun a b => a ∈ psi z u ∧ b ∈ psi z u ∧ ZAdj a b) a b := by
  obtain ⟨c, hcen⟩ : ∃ c, ∀ a ∈ psi z u,
      Relation.ReflTransGen (fun a b => a ∈ psi z u ∧ b ∈ psi z u ∧ ZAdj a b) a c := by
    cases u with
    | some x =>
      have hc : pt (3 * x 0) (3 * x 1) ∈ psi z (some x) := by
        simp only [psi, Set.mem_setOf_eq, Matrix.cons_val_zero, Matrix.cons_val_one, true_and]; omega
      refine ⟨pt (3 * x 0) (3 * x 1), fun a ha => rtg_step_or_eq ha hc ?_⟩
      simp only [psi, Set.mem_setOf_eq] at ha
      by_cases h : a 0 = 3 * x 0 ∧ a 1 = 3 * x 1
      · left; exact pt_ext_iff'.2 (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; omega)
      · right; apply zadj_of_coords; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; omega
    | none =>
      have hc : pt (3 * z 0 + 1) (3 * z 1 + 1) ∈ psi z none := by
        simp only [psi, Set.mem_setOf_eq, Matrix.cons_val_zero, Matrix.cons_val_one]; omega
      refine ⟨pt (3 * z 0 + 1) (3 * z 1 + 1), fun a ha => ?_⟩
      have hm : pt (3 * z 0 + 1) (a 1) ∈ psi z none := by
        simp only [psi, Set.mem_setOf_eq, Matrix.cons_val_zero, Matrix.cons_val_one] at ha ⊢; omega
      simp only [psi, Set.mem_setOf_eq] at ha
      refine (rtg_step_or_eq (by simp only [psi, Set.mem_setOf_eq]; omega) hm ?_).trans
        (rtg_step_or_eq hm hc ?_)
      · by_cases h : a 0 = 3 * z 0 + 1
        · left; exact pt_ext_iff'.2 (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one, and_true]; omega)
        · right; apply zadj_of_coords; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, true_and]; omega
      · by_cases h : a 1 = 3 * z 1 + 1
        · left; exact pt_ext_iff'.2 (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one, true_and]; omega)
        · right; apply zadj_of_coords; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, true_and]; omega
  intro a ha b hb
  exact (hcen a ha).trans (rtg_in_symm (hcen b hb))

/-- Adjacent vertices of the enlarged graph have adjacent images. -/
lemma psi_adj (z : Pt 2) (y : Fin 3 → Pt 2) (hy : ∀ k, ∃ l, y k = faceVertex z l)
    {u v : Option (Pt 2)} (h : FaceGraphAdj y u v) : ∃ p ∈ psi z u, ∃ q ∈ psi z v, ZAdj p q := by
  have corner : ∀ b : Pt 2, (∃ k, b = y k) → ∃ p ∈ psi z none, ∃ q ∈ psi z (some b), ZAdj p q := by
    rintro b ⟨k, rfl⟩
    obtain ⟨l, hl⟩ := hy k
    rw [hl]
    fin_cases l
    · refine ⟨pt (3 * z 0 + 1) (3 * z 1 + 1), ?_, pt (3 * z 0 + 1) (3 * z 1), ?_, ?_⟩
      · simp [psi]
      · simp [psi, faceVertex, unitVec]; omega
      · apply zadj_of_coords; simp
    · refine ⟨pt (3 * z 0 + 2) (3 * z 1 + 1), ?_, pt (3 * z 0 + 3) (3 * z 1 + 1), ?_, ?_⟩
      · simp [psi]
      · simp [psi, faceVertex, unitVec]; omega
      · apply zadj_of_coords; simp; omega
    · refine ⟨pt (3 * z 0 + 2) (3 * z 1 + 2), ?_, pt (3 * z 0 + 2) (3 * z 1 + 3), ?_, ?_⟩
      · simp [psi]
      · simp [psi, faceVertex, unitVec]; omega
      · apply zadj_of_coords; simp; omega
    · refine ⟨pt (3 * z 0 + 1) (3 * z 1 + 2), ?_, pt (3 * z 0) (3 * z 1 + 2), ?_, ?_⟩
      · simp [psi]
      · simp [psi, faceVertex, unitVec]; omega
      · apply zadj_of_coords; simp
  cases u with
  | none =>
    cases v with
    | none => exact h.elim
    | some b => exact corner b h
  | some a =>
    cases v with
    | none =>
      obtain ⟨p, hp, q, hq, hpq⟩ := corner a h
      exact ⟨q, hq, p, hp, zadj_symm hpq⟩
    | some b =>
      have hc := zadj_coords h
      refine ⟨pt (3 * a 0 + (b 0 - a 0)) (3 * a 1 + (b 1 - a 1)), ?_,
        pt (3 * b 0 - (b 0 - a 0)) (3 * b 1 - (b 1 - a 1)), ?_, ?_⟩
      · simp [psi]; omega
      · simp [psi]; omega
      · apply zadj_of_coords; simp; omega

lemma rtg_mono_set {S T : Set (Pt 2)} (hST : S ⊆ T) {a b : Pt 2}
    (h : Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ ZAdj a b) a b) :
    Relation.ReflTransGen (fun a b => a ∈ T ∧ b ∈ T ∧ ZAdj a b) a b := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact ih.tail ⟨hST hbc.1, hST hbc.2.1, hbc.2.2⟩

/-- The union of the images of a connected set of the enlarged graph is connected in `ℤ²`. -/
lemma psi_union_conn (z : Pt 2) (y : Fin 3 → Pt 2) (hy : ∀ k, ∃ l, y k = faceVertex z l)
    (B : Set (Option (Pt 2)))
    (hB : ∀ a ∈ B, ∀ b ∈ B,
      Relation.ReflTransGen (fun a b => a ∈ B ∧ b ∈ B ∧ FaceGraphAdj y a b) a b) :
    ∀ p ∈ {p | ∃ a ∈ B, p ∈ psi z a}, ∀ q ∈ {p | ∃ a ∈ B, p ∈ psi z a},
      Relation.ReflTransGen (fun a b => a ∈ {p | ∃ a ∈ B, p ∈ psi z a} ∧
        b ∈ {p | ∃ a ∈ B, p ∈ psi z a} ∧ ZAdj a b) p q := by
  have mono : ∀ a ∈ B, ∀ p ∈ psi z a, ∀ q ∈ psi z a,
      Relation.ReflTransGen (fun a b => a ∈ {p | ∃ a ∈ B, p ∈ psi z a} ∧
        b ∈ {p | ∃ a ∈ B, p ∈ psi z a} ∧ ZAdj a b) p q := fun a ha p hp q hq =>
    rtg_mono_set (T := {p | ∃ a ∈ B, p ∈ psi z a}) (fun _ hp => ⟨a, ha, hp⟩)
      (psi_conn z a p hp q hq)
  rintro p ⟨a, ha, hp⟩ q ⟨b, hb, hq⟩
  have key : ∀ b, Relation.ReflTransGen (fun a b => a ∈ B ∧ b ∈ B ∧ FaceGraphAdj y a b) a b →
      ∀ q ∈ psi z b, Relation.ReflTransGen (fun a b => a ∈ {p | ∃ a ∈ B, p ∈ psi z a} ∧
        b ∈ {p | ∃ a ∈ B, p ∈ psi z a} ∧ ZAdj a b) p q := by
    intro b hab
    induction hab with
    | refl => exact fun q hq => mono a ha p hp q hq
    | @tail b' c' _ hbc ih =>
      intro q hq
      obtain ⟨p', hp', q', hq', hpq'⟩ := psi_adj z y hy hbc.2.2
      exact ((ih p' hp').tail ⟨⟨b', hbc.1, hp'⟩, ⟨c', hbc.2.1, hq'⟩, hpq'⟩).trans
        (mono c' hbc.2.1 q' hq' q hq)
  exact key b (hB a ha b hb) q hq

end FaceGraph

/-- Proof of Lemma 6.3: the enlarged graph is planar, so it has no `K_{3,3}` minor; in the form used,
there are no three distinct vertices `w₀, w₁, w₂` and three pairwise disjoint connected vertex sets
`A₀, A₁, A₂`, not containing the `w_l`, such that each `A_k` contains a neighbour of each `w_l`
(contracting in each `A_k` a finite tree joining these neighbours would give a `K_{3,3}` minor). -/
theorem face_graph_no_K33 (z : Pt 2) (y : Fin 3 → Pt 2) (hy : ∀ k, ∃ l, y k = faceVertex z l)
    (hyinj : Function.Injective y) (w : Fin 3 → Option (Pt 2)) (hw : Function.Injective w)
    (A : Fin 3 → Set (Option (Pt 2))) (hdisj : ∀ k l, k ≠ l → Disjoint (A k) (A l))
    (hwA : ∀ k l, w l ∉ A k)
    (hconn : ∀ k, ∀ a ∈ A k, ∀ b ∈ A k,
      Relation.ReflTransGen (fun a b => a ∈ A k ∧ b ∈ A k ∧ FaceGraphAdj y a b) a b)
    (hnb : ∀ k l, ∃ a ∈ A k, FaceGraphAdj y a (w l)) : False := by
  have _ := hyinj  -- the three vertices need not be distinct here
  refine FaceGraph.noK33_Z2 (fun l => FaceGraph.psi z (w l))
    (fun k => {p | ∃ a ∈ A k, p ∈ FaceGraph.psi z a}) (fun l => FaceGraph.psi_conn z (w l))
    (fun k => FaceGraph.psi_union_conn z y hy (A k) (hconn k)) ?_ ?_ ?_ ?_
  · intro l l' hll
    exact FaceGraph.psi_disjoint z (hw.ne hll)
  · intro k k' hkk
    rw [Set.disjoint_left]
    rintro p ⟨a, ha, hpa⟩ ⟨a', ha', hpa'⟩
    by_cases h : a = a'
    · subst h; exact Set.disjoint_left.1 (hdisj k k' hkk) ha ha'
    · exact Set.disjoint_left.1 (FaceGraph.psi_disjoint z h) hpa hpa'
  · intro l k
    rw [Set.disjoint_left]
    rintro p hp ⟨a, ha, hpa⟩
    have hne : w l ≠ a := fun h => hwA k l (h ▸ ha)
    exact Set.disjoint_left.1 (FaceGraph.psi_disjoint z hne) hp hpa
  · intro l k
    obtain ⟨a, ha, hadj⟩ := hnb k l
    obtain ⟨p, hp, q, hq, hpq⟩ := FaceGraph.psi_adj z y hy hadj
    exact ⟨q, hq, p, ⟨a, ha, hp⟩, FaceGraph.zadj_symm hpq⟩

end StationaryHarmonic.Homogenization
