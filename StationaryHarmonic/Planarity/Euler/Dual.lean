import StationaryHarmonic.Planarity.Jordan

/-!
# Faces of a finite subgraph of `ℤ²` and the Euler inequality (for `planar_bipartite_bound`)

Helpers for `Planarity/Euler.lean` (Lemma 5.1, Step 2: "by Euler's formula"). For a finite set `K` of
lattice edges and a finite box `B` of unit squares (indexed by their lower-left corners), the dual
graph `dualGraph B K` joins two squares of `B` sharing a lattice edge not in `K`; its components
meeting `B` are the faces, counted by `numFaces B K`. The vertex graph `vtxGraph K` has the edges
`K`; `numComps V K` counts its components meeting `V`. Adding an edge `{a, b}` to `K` does not
decrease the number of faces, and increases it when `a` and `b` are already joined in `K`: the closed
trail "path from `a` to `b` in `K`, then back along the new edge" separates the two squares beside the
new edge (`jordan_faces`). Hence `F(K) + |V| ≥ 1 + |K| + C(K)` (`euler_ineq`).
-/

noncomputable section

open Finset

namespace StationaryHarmonic.Planarity.EulerAux

open StationaryHarmonic.Homogenization StationaryHarmonic.Lattice StationaryHarmonic.Homogenization.FaceGraph

open scoped Classical

/-! ### The faces beside a lattice edge -/

lemma zadj_cases {x y : Pt 2} (h : ZAdj x y) :
    y = x + e₁ ∨ y = x + e₂ ∨ y = x - e₁ ∨ y = x - e₂ := by
  obtain ⟨j, h | h⟩ := h <;> fin_cases j
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

lemma ne_e2_e1 (x : Pt 2) : x + e₂ ≠ x + e₁ := fun h => by have := congrFun h 0; simp [unitVec] at this; try omega
lemma ne_me1_e1 (x : Pt 2) : x - e₁ ≠ x + e₁ := fun h => by have := congrFun h 0; simp [unitVec] at this; try omega
lemma ne_me1_e2 (x : Pt 2) : x - e₁ ≠ x + e₂ := fun h => by have := congrFun h 1; simp [unitVec] at this; try omega
lemma ne_me2_e1 (x : Pt 2) : x - e₂ ≠ x + e₁ := fun h => by have := congrFun h 0; simp [unitVec] at this; try omega
lemma ne_me2_e2 (x : Pt 2) : x - e₂ ≠ x + e₂ := fun h => by have := congrFun h 1; simp [unitVec] at this; try omega
lemma ne_me2_me1 (x : Pt 2) : x - e₂ ≠ x - e₁ := fun h => by have := congrFun h 0; simp [unitVec] at this; try omega

lemma leftFace_e1 (x : Pt 2) : leftFace x (x + e₁) = x := by simp [leftFace]
lemma rightFace_e1 (x : Pt 2) : rightFace x (x + e₁) = x - e₂ := by simp [rightFace]
lemma leftFace_e2 (x : Pt 2) : leftFace x (x + e₂) = x - e₁ := by
  rw [leftFace, if_neg (ne_e2_e1 x), if_pos rfl]
lemma rightFace_e2 (x : Pt 2) : rightFace x (x + e₂) = x := by
  rw [rightFace, if_neg (ne_e2_e1 x), if_pos rfl]
lemma leftFace_me1 (x : Pt 2) : leftFace x (x - e₁) = x - e₁ - e₂ := by
  rw [leftFace, if_neg (ne_me1_e1 x), if_neg (ne_me1_e2 x), if_pos rfl]
lemma rightFace_me1 (x : Pt 2) : rightFace x (x - e₁) = x - e₁ := by
  rw [rightFace, if_neg (ne_me1_e1 x), if_neg (ne_me1_e2 x), if_pos rfl]
lemma leftFace_me2 (x : Pt 2) : leftFace x (x - e₂) = x - e₂ := by
  rw [leftFace, if_neg (ne_me2_e1 x), if_neg (ne_me2_e2 x), if_neg (ne_me2_me1 x)]
lemma rightFace_me2 (x : Pt 2) : rightFace x (x - e₂) = x - e₁ - e₂ := by
  rw [rightFace, if_neg (ne_me2_e1 x), if_neg (ne_me2_e2 x), if_neg (ne_me2_me1 x)]

/-- Reversing an edge swaps its left and right faces. -/
lemma face_swap {x y : Pt 2} (h : ZAdj x y) :
    leftFace y x = rightFace x y ∧ rightFace y x = leftFace x y := by
  rcases zadj_cases h with rfl | rfl | rfl | rfl
  · have h1 := leftFace_me1 (x + e₁); have h2 := rightFace_me1 (x + e₁)
    rw [add_sub_cancel_right] at h1 h2
    rw [h1, h2, leftFace_e1, rightFace_e1]; exact ⟨by abel, by abel⟩
  · have h1 := leftFace_me2 (x + e₂); have h2 := rightFace_me2 (x + e₂)
    rw [add_sub_cancel_right] at h1 h2
    rw [h1, h2, leftFace_e2, rightFace_e2]; exact ⟨by abel, by abel⟩
  · have h1 := leftFace_e1 (x - e₁); have h2 := rightFace_e1 (x - e₁)
    rw [sub_add_cancel] at h1 h2
    rw [h1, h2, leftFace_me1, rightFace_me1]; exact ⟨rfl, rfl⟩
  · have h1 := leftFace_e2 (x - e₂); have h2 := rightFace_e2 (x - e₂)
    rw [sub_add_cancel] at h1 h2
    rw [h1, h2, leftFace_me2, rightFace_me2]; exact ⟨by abel, rfl⟩

/-- The faces beside an edge from `x` are among the four squares at the corner `x`. -/
lemma faces_near (x y : Pt 2) :
    (leftFace x y = x ∨ leftFace x y = x - e₁ ∨ leftFace x y = x - e₂ ∨
        leftFace x y = x - e₁ - e₂) ∧
      (rightFace x y = x ∨ rightFace x y = x - e₁ ∨ rightFace x y = x - e₂ ∨
        rightFace x y = x - e₁ - e₂) := by
  unfold leftFace rightFace; split_ifs <;> simp

/-! ### The dual graph and the vertex graph -/

/-- Two squares of `B` beside a lattice edge not in `K` (left, right). -/
def dualRel (B : Finset (Pt 2)) (K : Finset (Sym2 (Pt 2))) (z w : Pt 2) : Prop :=
  z ∈ B ∧ w ∈ B ∧ ∃ x y, ZAdj x y ∧ s(x, y) ∉ K ∧ leftFace x y = z ∧ rightFace x y = w

/-- The dual graph: squares of `B` sharing a lattice edge not in `K`. -/
def dualGraph (B : Finset (Pt 2)) (K : Finset (Sym2 (Pt 2))) : SimpleGraph (Pt 2) :=
  SimpleGraph.fromRel (dualRel B K)

/-- The number of faces: components of the dual graph meeting `B`. -/
def numFaces (B : Finset (Pt 2)) (K : Finset (Sym2 (Pt 2))) : ℕ :=
  (B.image (dualGraph B K).connectedComponentMk).card

/-- The graph with edge set `K`. -/
def vtxGraph (K : Finset (Sym2 (Pt 2))) : SimpleGraph (Pt 2) :=
  SimpleGraph.fromEdgeSet (K : Set (Sym2 (Pt 2)))

/-- The number of components of `vtxGraph K` meeting `V`. -/
def numComps (V : Finset (Pt 2)) (K : Finset (Sym2 (Pt 2))) : ℕ :=
  (V.image (vtxGraph K).connectedComponentMk).card

/-- A property preserved by adjacency is preserved by reachability. -/
lemma reach_iff_of_adj {α : Type*} {G : SimpleGraph α} {P : α → Prop}
    (h : ∀ z w, G.Adj z w → (P z ↔ P w)) {z w : α} (hr : G.Reachable z w) : P z ↔ P w := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => rfl
  | cons hadj _ ih => exact (h _ _ hadj).trans ih

lemma dualGraph_anti {B : Finset (Pt 2)} {K K' : Finset (Sym2 (Pt 2))} (h : K ⊆ K') :
    dualGraph B K' ≤ dualGraph B K := by
  intro z w hzw
  simp only [dualGraph, SimpleGraph.fromRel_adj] at hzw ⊢
  refine ⟨hzw.1, hzw.2.imp ?_ ?_⟩ <;>
    exact fun ⟨hz, hw, x, y, hxy, hK, hl, hr⟩ => ⟨hz, hw, x, y, hxy, fun hk => hK (h hk), hl, hr⟩

lemma image_mk_le {G G' : SimpleGraph (Pt 2)} (h : G ≤ G') (S : Finset (Pt 2)) :
    S.image G'.connectedComponentMk =
      (S.image G.connectedComponentMk).image
        (SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE h)) := by
  rw [Finset.image_image]
  congr 1

lemma card_image_mk_le {G G' : SimpleGraph (Pt 2)} (h : G ≤ G') (S : Finset (Pt 2)) :
    (S.image G'.connectedComponentMk).card ≤ (S.image G.connectedComponentMk).card := by
  rw [image_mk_le h S]; exact card_image_le

lemma card_image_mk_lt {G G' : SimpleGraph (Pt 2)} (h : G ≤ G') (S : Finset (Pt 2)) {a b : Pt 2}
    (ha : a ∈ S) (hb : b ∈ S) (hne : ¬ G.Reachable a b) (hadj : G'.Adj a b) :
    (S.image G'.connectedComponentMk).card < (S.image G.connectedComponentMk).card := by
  rw [image_mk_le h S]
  refine lt_of_le_of_ne card_image_le fun hc => hne ?_
  rw [card_image_iff] at hc
  have := hc (mem_image_of_mem _ ha) (mem_image_of_mem _ hb)
    (by simpa using SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj)
  exact SimpleGraph.ConnectedComponent.exact this

lemma numFaces_mono {B : Finset (Pt 2)} {K K' : Finset (Sym2 (Pt 2))} (h : K ⊆ K') :
    numFaces B K ≤ numFaces B K' :=
  card_image_mk_le (dualGraph_anti h) B

lemma vtxGraph_mono {K K' : Finset (Sym2 (Pt 2))} (h : K ⊆ K') : vtxGraph K ≤ vtxGraph K' :=
  SimpleGraph.fromEdgeSet_mono (by exact_mod_cast h)

lemma numComps_anti {V : Finset (Pt 2)} {K K' : Finset (Sym2 (Pt 2))} (h : K ⊆ K') :
    numComps V K' ≤ numComps V K :=
  card_image_mk_le (vtxGraph_mono h) V

/-- Adding an edge between two sites already joined in `K` splits a face (by `jordan_faces`). -/
lemma numFaces_lt {B : Finset (Pt 2)} {K : Finset (Sym2 (Pt 2))}
    (hK : ∀ e ∈ K, e ∈ gridGraph.edgeSet) {a b : Pt 2} (hab : ZAdj a b) (hε : s(a, b) ∉ K)
    (hL : leftFace a b ∈ B) (hR : rightFace a b ∈ B) (hr : (vtxGraph K).Reachable a b) :
    numFaces B K < numFaces B (insert s(a, b) K) := by
  obtain ⟨p⟩ := hr
  have hle : vtxGraph K ≤ gridGraph := by
    intro x y hxy
    rw [vtxGraph, SimpleGraph.fromEdgeSet_adj] at hxy
    exact (SimpleGraph.mem_edgeSet _).1 (hK _ hxy.1)
  set q := (p.mapLe hle).bypass
  have hq : ∀ e ∈ q.edges, e ∈ K := by
    intro e he
    have h1 := SimpleGraph.Walk.edges_bypass_subset_edges _ he
    rw [SimpleGraph.Walk.edges_mapLe_eq_edges] at h1
    have h2 := p.edges_subset_edgeSet h1
    rw [vtxGraph, SimpleGraph.edgeSet_fromEdgeSet] at h2
    exact h2.1
  have hba : gridGraph.Adj b a := gridGraph.adj_symm hab
  have hγ : (SimpleGraph.Walk.cons hba q).IsTrail := by
    rw [SimpleGraph.Walk.isTrail_cons]
    refine ⟨(p.mapLe hle).bypass_isPath.isTrail, fun hmem => hε ?_⟩
    rw [Sym2.eq_swap]; exact hq _ hmem
  obtain ⟨I, hI⟩ := jordan_faces _ hγ
  have key : ∀ z w, dualRel B (insert s(a, b) K) z w → (z ∈ I ↔ w ∈ I) := by
    rintro z w ⟨-, -, x, y, hxy, hK', rfl, rfl⟩
    refine (hI x y hxy).2 fun hmem => hK' ?_
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at hmem
    rcases hmem with h | h
    · rw [h, Sym2.eq_swap]; exact mem_insert_self _ _
    · exact mem_insert_of_mem (hq _ h)
  have hsep : ∀ z w, (dualGraph B (insert s(a, b) K)).Adj z w → (z ∈ I ↔ w ∈ I) := by
    intro z w hzw
    rw [dualGraph, SimpleGraph.fromRel_adj] at hzw
    rcases hzw.2 with h | h
    · exact key z w h
    · exact (key w z h).symm
  have hnr : ¬ (dualGraph B (insert s(a, b) K)).Reachable (leftFace a b) (rightFace a b) := by
    intro hr'
    refine (hI a b hab).1 (reach_iff_of_adj hsep hr') ?_
    rw [SimpleGraph.Walk.edges_cons, Sym2.eq_swap]; exact List.mem_cons_self
  refine card_image_mk_lt (dualGraph_anti (subset_insert _ _)) B hL hR hnr ?_
  rw [dualGraph, SimpleGraph.fromRel_adj]
  exact ⟨fun h => hnr (h ▸ SimpleGraph.Reachable.refl _), Or.inl ⟨hL, hR, a, b, hab, hε, rfl, rfl⟩⟩

/-- Adding an edge between two components merges them. -/
lemma numComps_lt {V : Finset (Pt 2)} {K : Finset (Sym2 (Pt 2))} {a b : Pt 2} (ha : a ∈ V)
    (hb : b ∈ V) (hab : a ≠ b) (hr : ¬ (vtxGraph K).Reachable a b) :
    numComps V (insert s(a, b) K) < numComps V K := by
  refine card_image_mk_lt (vtxGraph_mono (subset_insert _ _)) V ha hb hr ?_
  rw [vtxGraph, SimpleGraph.fromEdgeSet_adj]
  exact ⟨by simp, hab⟩

/-- **The Euler inequality** `F(K) + |V| ≥ 1 + |K| + C(K)`. -/
lemma euler_ineq {B V : Finset (Pt 2)} (hB : B.Nonempty) (K : Finset (Sym2 (Pt 2)))
    (hK : ∀ e ∈ K, e ∈ gridGraph.edgeSet) (hKV : ∀ e ∈ K, ∀ p ∈ e, p ∈ V)
    (hVB : ∀ x ∈ V, ∀ y, leftFace x y ∈ B ∧ rightFace x y ∈ B) :
    1 + K.card + numComps V K ≤ numFaces B K + V.card := by
  induction K using Finset.induction_on with
  | empty =>
    have h1 : numComps V ∅ ≤ V.card := card_image_le
    have h2 : 1 ≤ numFaces B ∅ := card_pos.2 (hB.image _)
    simp only [card_empty]; omega
  | insert e K he ih =>
    have ih := ih (fun e' h => hK e' (mem_insert_of_mem h))
      (fun e' h => hKV e' (mem_insert_of_mem h))
    have heK := hK e (mem_insert_self _ _)
    have heV := hKV e (mem_insert_self _ _)
    induction e using Sym2.ind with
    | h a b =>
    have hab : ZAdj a b := (SimpleGraph.mem_edgeSet _).1 heK
    have ha := heV a (Sym2.mem_mk_left a b)
    have hb := heV b (Sym2.mem_mk_right a b)
    rw [card_insert_of_notMem he]
    have hF := numFaces_mono (B := B) (subset_insert s(a, b) K)
    have hC := numComps_anti (V := V) (subset_insert s(a, b) K)
    by_cases hr : (vtxGraph K).Reachable a b
    · have := numFaces_lt (fun e' h => hK e' (mem_insert_of_mem h)) hab he (hVB a ha b).1
        (hVB a ha b).2 hr
      omega
    · have := numComps_lt ha hb (gridGraph.ne_of_adj hab) hr
      omega

end StationaryHarmonic.Planarity.EulerAux
