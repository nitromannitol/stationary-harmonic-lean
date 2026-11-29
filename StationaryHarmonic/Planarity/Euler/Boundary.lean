import StationaryHarmonic.Planarity.Euler.Dual

/-!
# Boundaries of faces (for `planar_bipartite_bound`)

Helpers for `Planarity/Euler.lean` (Lemma 5.1, Step 2). For a set `X` of squares, `Sep X e` says that the
lattice edge `e` has exactly one of its two side squares in `X`. For a face `X` (a component of the
dual graph), the edges of `K` separating `X` form an even subgraph at every vertex whose four squares
lie in the box (`vertex_even`); they are nonempty when there are two faces (`bd_nonempty`, since the
box is connected, `box_reach`). Parity of cuts (`cut_parity`), an even subgraph of a forest is empty
(`forest_even`), a nonempty even subgraph of a bipartite graph has at least four edges (`bip_four`),
and an edge separates at most two faces (`sep_count_le_two`).
-/

noncomputable section

open Finset

namespace StationaryHarmonic.Planarity.EulerAux

open StationaryHarmonic.Homogenization StationaryHarmonic.Lattice StationaryHarmonic.Homogenization.FaceGraph

open scoped Classical

/-- The lattice edge `e` has exactly one of its two side squares in `X`. -/
def Sep (X : Set (Pt 2)) (e : Sym2 (Pt 2)) : Prop :=
  ∃ x y, ZAdj x y ∧ e = s(x, y) ∧ ¬ (leftFace x y ∈ X ↔ rightFace x y ∈ X)

lemma sep_iff {X : Set (Pt 2)} {x y : Pt 2} (h : ZAdj x y) :
    Sep X s(x, y) ↔ ¬ (leftFace x y ∈ X ↔ rightFace x y ∈ X) := by
  refine ⟨?_, fun hn => ⟨x, y, h, rfl, hn⟩⟩
  rintro ⟨x', y', h', he, hn⟩
  rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hn
  · rw [(face_swap h').1, (face_swap h').2]; exact fun h'' => hn h''.symm

/-- The degree of `p` in the edge set `S`. -/
def deg (S : Finset (Sym2 (Pt 2))) (p : Pt 2) : ℕ := (S.filter (p ∈ ·)).card

/-- The face (set of squares) of the component `c` of the dual graph. -/
def faceSet (B : Finset (Pt 2)) (K : Finset (Sym2 (Pt 2)))
    (c : (dualGraph B K).ConnectedComponent) : Set (Pt 2) :=
  {z | (dualGraph B K).connectedComponentMk z = c}

/-- The boundary of a face has even degree at every vertex whose four squares lie in the box. -/
lemma vertex_even {B : Finset (Pt 2)} {K : Finset (Sym2 (Pt 2))}
    (hK : ∀ e ∈ K, e ∈ gridGraph.edgeSet) {p : Pt 2}
    (hp : ∀ y, leftFace p y ∈ B ∧ rightFace p y ∈ B) (c : (dualGraph B K).ConnectedComponent) :
    Even (deg (K.filter (Sep (faceSet B K c))) p) := by
  set X := faceSet B K c
  set S := K.filter (Sep X)
  have hmem : ∀ q, ZAdj p q → (s(p, q) ∈ S ↔ ¬ (leftFace p q ∈ X ↔ rightFace p q ∈ X)) := by
    intro q hq
    rw [mem_filter, sep_iff hq]
    refine ⟨fun h => h.2, fun hn => ⟨?_, hn⟩⟩
    by_contra hK'
    apply hn
    have hne : leftFace p q ≠ rightFace p q := fun h => hn (by rw [h])
    have hadj : (dualGraph B K).Adj (leftFace p q) (rightFace p q) := by
      rw [dualGraph, SimpleGraph.fromRel_adj]
      exact ⟨hne, Or.inl ⟨(hp q).1, (hp q).2, p, q, hq, hK', rfl, rfl⟩⟩
    simp only [X, faceSet, Set.mem_setOf_eq,
      SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj]
  let nbr : Fin 4 → Pt 2 := ![p + e₁, p + e₂, p - e₁, p - e₂]
  have hnbr : ∀ k, ZAdj p (nbr k) := by
    intro k; fin_cases k
    exacts [⟨0, Or.inl rfl⟩, ⟨1, Or.inl rfl⟩, ⟨0, Or.inr rfl⟩, ⟨1, Or.inr rfl⟩]
  have hinj : Function.Injective fun k => s(p, nbr k) := by
    intro k l hkl
    have h := Sym2.congr_right.1 hkl
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    fin_cases k <;> fin_cases l <;> simp [nbr, unitVec] at h0 h1 ⊢ <;> omega
  have hS : S.filter (p ∈ ·) = (univ.filter fun k => s(p, nbr k) ∈ S).image
      fun k => s(p, nbr k) := by
    ext e
    simp only [mem_filter, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨heS, hpe⟩
      obtain ⟨q, rfl⟩ := Sym2.mem_iff_exists.1 hpe
      have hq : ZAdj p q := (SimpleGraph.mem_edgeSet _).1 (hK _ (mem_filter.1 heS).1)
      rcases zadj_cases hq with rfl | rfl | rfl | rfl
      exacts [⟨0, heS, rfl⟩, ⟨1, heS, rfl⟩, ⟨2, heS, rfl⟩, ⟨3, heS, rfl⟩]
    · rintro ⟨k, hk, rfl⟩; exact ⟨hk, Sym2.mem_mk_left _ _⟩
  rw [deg, hS, card_image_of_injective _ hinj, card_filter, Fin.sum_univ_four]
  simp only [hmem _ (hnbr 0), hmem _ (hnbr 1), hmem _ (hnbr 2), hmem _ (hnbr 3)]
  have n0 : nbr 0 = p + e₁ := rfl
  have n1 : nbr 1 = p + e₂ := rfl
  have n2 : nbr 2 = p - e₁ := rfl
  have n3 : nbr 3 = p - e₂ := rfl
  simp only [n0, n1, n2, n3, leftFace_e1, rightFace_e1, leftFace_e2,
    rightFace_e2, leftFace_me1, rightFace_me1, leftFace_me2, rightFace_me2]
  by_cases h0 : p ∈ X <;> by_cases h1 : p - e₁ ∈ X <;> by_cases h2 : p - e₁ - e₂ ∈ X <;>
    by_cases h3 : p - e₂ ∈ X <;> simp [h0, h1, h2, h3, Nat.even_iff]

/-- The box of squares `[-N, N]²`. -/
def box (N : ℕ) : Finset (Pt 2) := Fintype.piFinset fun _ => Icc (-(N : ℤ)) N

/-- The box is connected in the dual graph without edges. -/
lemma box_reach (N : ℕ) {z w : Pt 2} (hz : z ∈ box N) (hw : w ∈ box N) :
    (dualGraph (box N) ∅).Reachable z w := by
  have hmem : ∀ z : Pt 2, z ∈ box N ↔ ∀ i, -(N : ℤ) ≤ z i ∧ z i ≤ N := by
    intro z; simp [box, Fintype.mem_piFinset]
  have adj : ∀ x y, ZAdj x y → leftFace x y ∈ box N → rightFace x y ∈ box N →
      (dualGraph (box N) ∅).Reachable (leftFace x y) (rightFace x y) := by
    intro x y hxy hl hr
    by_cases h : leftFace x y = rightFace x y
    · rw [h]
    · refine SimpleGraph.Adj.reachable ?_
      rw [dualGraph, SimpleGraph.fromRel_adj]
      exact ⟨h, Or.inl ⟨hl, hr, x, y, hxy, by simp, rfl, rfl⟩⟩
  suffices h : ∀ n : ℕ, ∀ z ∈ box N, z 0 + N + (z 1 + N) = n →
      (dualGraph (box N) ∅).Reachable (fun _ => -(N : ℤ)) z by
    have hz' := (hmem z).1 hz
    have hw' := (hmem w).1 hw
    have := hz' 0; have := hz' 1; have := hw' 0; have := hw' 1
    exact (h (z 0 + N + (z 1 + N)).toNat z hz (by omega)).symm.trans
      (h (w 0 + N + (w 1 + N)).toNat w hw (by omega))
  intro n
  induction n with
  | zero =>
    intro z hz hn
    have hz' := (hmem z).1 hz
    have := hz' 0; have := hz' 1
    push_cast at hn
    have : z = fun _ => -(N : ℤ) := by
      funext i; fin_cases i <;> simp <;> omega
    rw [this]
  | succ n ih =>
    intro z hz hn
    have hz' := (hmem z).1 hz
    have := hz' 0; have := hz' 1
    push_cast at hn
    by_cases h0 : -(N : ℤ) < z 0
    · have hz1 : z - e₁ ∈ box N := by
        rw [hmem]; intro i; fin_cases i <;> simp [unitVec] <;> omega
      refine (ih _ hz1 (by simp [unitVec]; omega)).trans ?_
      have := adj z (z + e₂) ⟨1, Or.inl rfl⟩
      rw [leftFace_e2, rightFace_e2] at this
      exact this hz1 hz
    · have h1 : -(N : ℤ) < z 1 := by have := hz' 0; omega
      have hz1 : z - e₂ ∈ box N := by
        rw [hmem]; intro i; fin_cases i <;> simp [unitVec] <;> omega
      refine (ih _ hz1 (by simp [unitVec]; omega)).trans ?_
      have := adj z (z + e₁) ⟨0, Or.inl rfl⟩
      rw [leftFace_e1, rightFace_e1] at this
      exact (this hz hz1).symm

/-- If there are two faces, the boundary of each face in `K` is nonempty. -/
lemma bd_nonempty (N : ℕ) (K : Finset (Sym2 (Pt 2))) {z₀ z₁ : Pt 2} (hz₀ : z₀ ∈ box N)
    (hz₁ : z₁ ∈ box N)
    (hne : (dualGraph (box N) K).connectedComponentMk z₀ ≠
      (dualGraph (box N) K).connectedComponentMk z₁) :
    ∃ e ∈ K, Sep (faceSet (box N) K ((dualGraph (box N) K).connectedComponentMk z₀)) e := by
  by_contra hcon
  push Not at hcon
  set X := faceSet (box N) K ((dualGraph (box N) K).connectedComponentMk z₀)
  have key : ∀ z w, dualRel (box N) ∅ z w → (z ∈ X ↔ w ∈ X) := by
    rintro z w ⟨hz, hw, x, y, hxy, -, rfl, rfl⟩
    by_cases he : s(x, y) ∈ K
    · by_contra hn; exact hcon _ he ((sep_iff hxy).2 hn)
    · by_cases hzw : leftFace x y = rightFace x y
      · rw [hzw]
      · have hadj : (dualGraph (box N) K).Adj (leftFace x y) (rightFace x y) := by
          rw [dualGraph, SimpleGraph.fromRel_adj]
          exact ⟨hzw, Or.inl ⟨hz, hw, x, y, hxy, he, rfl, rfl⟩⟩
        simp only [X, faceSet, Set.mem_setOf_eq,
          SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj]
  have hpres : ∀ z w, (dualGraph (box N) ∅).Adj z w → (z ∈ X ↔ w ∈ X) := by
    intro z w h
    rw [dualGraph, SimpleGraph.fromRel_adj] at h
    rcases h.2 with h | h
    · exact key z w h
    · exact (key w z h).symm
  have h1 : z₁ ∈ X := (reach_iff_of_adj hpres (box_reach N hz₀ hz₁)).1 (show z₀ ∈ X from rfl)
  exact hne (show _ = _ from h1).symm

/-- Parity of a cut: the degrees in `U` sum to the number of edges with one end in `U`, mod 2. -/
lemma cut_parity (U : Finset (Pt 2)) (S : Finset (Sym2 (Pt 2))) :
    (∑ p ∈ U, deg S p) % 2 = (S.filter fun e => (U.filter (· ∈ e)).card = 1).card % 2 := by
  have h1 : ∑ p ∈ U, deg S p = ∑ e ∈ S, (U.filter (· ∈ e)).card := by
    simp only [deg, card_filter]
    exact sum_comm
  rw [h1, sum_nat_mod, card_filter, sum_nat_mod]
  congr 1
  refine sum_congr rfl fun e _ => ?_
  have h2 : (U.filter (· ∈ e)).card ≤ 2 := by
    induction e using Sym2.ind with
    | h x y =>
      refine (card_le_card (t := {x, y}) fun q hq => ?_).trans card_le_two
      rw [mem_filter, Sym2.mem_iff] at hq
      rcases hq.2 with rfl | rfl <;> simp
  generalize (U.filter (· ∈ e)).card = n at h2 ⊢
  interval_cases n <;> simp

/-- An even subgraph of a tree (given by parents of decreasing rank) is empty. -/
lemma forest_even (A : Finset (Pt 2)) (r : Pt 2) (rk : Pt 2 → ℕ) (par : Pt 2 → Pt 2)
    (hpar : ∀ x ∈ A, x ≠ r → par x ∈ A ∧ ZAdj x (par x) ∧ rk (par x) < rk x)
    (S : Finset (Sym2 (Pt 2))) (hS : S ⊆ (A.erase r).image fun x => s(x, par x))
    (hev : ∀ p ∈ A, Even (deg S p)) : S = ∅ := by
  by_contra hne
  obtain ⟨e₀, he₀⟩ := nonempty_iff_ne_empty.2 hne
  set M := (A.erase r).filter fun x => s(x, par x) ∈ S
  have hM : M.Nonempty := by
    obtain ⟨x, hx, rfl⟩ := mem_image.1 (hS he₀)
    exact ⟨x, mem_filter.2 ⟨hx, he₀⟩⟩
  obtain ⟨x, hxM, hmax⟩ := exists_max_image M rk hM
  have hxA : x ∈ A := mem_of_mem_erase (mem_filter.1 hxM).1
  have hdeg : S.filter (x ∈ ·) = {s(x, par x)} := by
    ext e
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨heS, hxe⟩
      obtain ⟨y, hy, rfl⟩ := mem_image.1 (hS heS)
      rcases Sym2.mem_iff.1 hxe with rfl | h
      · rfl
      · exfalso
        have h3 := (hpar y (mem_of_mem_erase hy) (ne_of_mem_erase hy)).2.2
        have h4 := hmax y (mem_filter.2 ⟨hy, heS⟩)
        rw [← h] at h3
        omega
    · rintro rfl; exact ⟨(mem_filter.1 hxM).2, Sym2.mem_mk_left _ _⟩
  have := hev x hxA
  rw [deg, hdeg, card_singleton] at this
  exact Nat.not_even_one this

/-- A nonempty even subgraph of a simple bipartite graph has at least four edges. -/
lemma bip_four {ι : Type*} (W : Set ι) (P : Finset (ι × ι)) (hP : ∀ p ∈ P, p.1 ∈ W ∧ p.2 ∉ W)
    (hne : P.Nonempty) (hev : ∀ i, Even (P.filter fun p => p.1 = i ∨ p.2 = i).card) :
    4 ≤ P.card := by
  have two : ∀ i, ∀ q ∈ P, (q.1 = i ∨ q.2 = i) →
      ∃ q' ∈ P, (q'.1 = i ∨ q'.2 = i) ∧ q' ≠ q := by
    intro i q hq hqi
    have hmem : q ∈ P.filter fun p => p.1 = i ∨ p.2 = i := mem_filter.2 ⟨hq, hqi⟩
    have hc : 1 < (P.filter fun p => p.1 = i ∨ p.2 = i).card := by
      have h1 := card_pos.2 ⟨q, hmem⟩
      obtain ⟨k, hk⟩ := hev i
      omega
    obtain ⟨q', hq', hne⟩ := exists_mem_ne hc q
    exact ⟨q', (mem_filter.1 hq').1, (mem_filter.1 hq').2, hne⟩
  obtain ⟨⟨i, j⟩, hij⟩ := hne
  obtain ⟨hi, hj⟩ := hP _ hij
  obtain ⟨⟨i1, j1⟩, h1, h1i, h1ne⟩ := two i _ hij (Or.inl rfl)
  obtain rfl : i1 = i := h1i.resolve_right fun h => (hP _ h1).2 (h ▸ hi)
  have hj1 : j1 ≠ j := fun h => h1ne (by rw [h])
  obtain ⟨⟨i2, j2⟩, h2, h2j, h2ne⟩ := two j _ hij (Or.inr rfl)
  obtain rfl : j2 = j := h2j.resolve_left fun h => hj (h ▸ (hP _ h2).1)
  have hi2 : i2 ≠ i1 := fun h => h2ne (by rw [h])
  obtain ⟨⟨i3, j3⟩, h3, h3j, h3ne⟩ := two j1 _ h1 (Or.inr rfl)
  obtain rfl : j3 = j1 := h3j.resolve_left fun h => (hP _ h1).2 (h ▸ (hP _ h3).1)
  have hi3 : i3 ≠ i1 := fun h => h3ne (by rw [h])
  calc 4 = ({(i1, j2), (i1, j3), (i2, j2), (i3, j3)} : Finset (ι × ι)).card := by
        rw [card_insert_of_notMem, card_insert_of_notMem, card_pair]
        · simp [hj1.symm]
        · simp [hi2.symm, hi3.symm]
        · simp [hj1.symm, hi2.symm]
    _ ≤ P.card := card_le_card fun x hx => by
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption

/-- A lattice edge separates at most two faces. -/
lemma sep_count_le_two (B : Finset (Pt 2)) (K : Finset (Sym2 (Pt 2))) {a b : Pt 2}
    (hab : ZAdj a b) :
    ((B.image (dualGraph B K).connectedComponentMk).filter
      fun c => Sep (faceSet B K c) s(a, b)).card ≤ 2 := by
  refine (card_le_card (t := {(dualGraph B K).connectedComponentMk (leftFace a b),
    (dualGraph B K).connectedComponentMk (rightFace a b)}) fun c hc => ?_).trans card_le_two
  rw [mem_filter, sep_iff hab] at hc
  simp only [mem_insert, mem_singleton]
  by_contra h
  push Not at h
  exact hc.2 (iff_of_false (fun h' => h.1 h'.symm) (fun h' => h.2 h'.symm))

end StationaryHarmonic.Planarity.EulerAux
