import StationaryHarmonic.Planarity.LevelSets

/-!
# Section 5.1: Lemma 5.2 (the dual function and the rectangles of Brooks–Smith–Stone–Tutte)

Paper, in the numbering of `Planarity/Defs.lean`: Section 5.1: the faces of `ℤ²`, the faces `L` and `R` to
the left and right of an edge, Lemma 5.2, (5.1), and the proof of Lemma 5.2.

Faces are indexed by their lower-left corner (`z ↦ z + [0, 1]²`); `leftFace x y` and `rightFace x y`
are `L` and `R` for the edge from `x` to `y`; `edgeCond c x y` is `a(x, y)`; `DualEq c h g` is (5.1);
`rect h g x y` is `T_{x,y}`; `UpCross h t x y` says that the edge from `x` to `y` crosses `t` with
`h(x) < t < h(y)`, so that its dual is oriented from `R` to `L`.

| Lean | Paper |
| --- | --- |
| `lemma_5_2_dual` | "the right side of (5.1) sums to zero over the four edges from a site to its neighbours, so (5.1) defines `g` up to an additive constant": a `g` with (5.1) exists |
| `dual_balanced` | "going around a face, the sign of `h - t` changes an even number of times, so as many oriented dual edges enter each face as leave it" |
| `rect_vertical` | the cycle through two crossing edges `e`, `f`, the Jordan curve theorem (`jordan_faces`) and the directed dual path: "the projections of `T_e` and `T_f` to the vertical axis have disjoint interiors" |
| `lemma_5_2_det` | the last paragraph: `h(ℤ²)` is countable, so the interiors are disjoint |
| `lemma_5_2` | **Lemma 5.2** (almost surely, from Lemma 5.1) |

Proofs (helpers in `RectanglesAux`). `g` is built from its increments across vertical and horizontal
dual edges (`incr1`, `incr2`), which close up around each vertex by harmonicity (`incr_closed`).
In `rect_vertical`, `exists_cycle` is the cycle, `jordan_faces` gives the inside `I`, and summing
`in(z) - out(z) = 0` over `z ∈ I` (`enter_leave`) shows that one of `e`, `f` enters `I` and the other
leaves it. The directed dual path is used in its finite form (`follow`): a face of `I` with an
entering edge and maximal `g` has a leaving edge (`dual_balanced`), which leaves `I`, so it is the
other edge.
-/

noncomputable section

open Finset MeasureTheory

namespace StationaryHarmonic.Planarity

open StationaryHarmonic.Homogenization StationaryHarmonic.Lattice

/-! ### Helpers (`RectanglesAux`) -/

namespace RectanglesAux

open JordanAux

/-! #### The dual function `g` -/

lemma exists_potential (a : ℤ → ℝ) : ∃ F : ℤ → ℝ, F 0 = 0 ∧ ∀ n, F (n + 1) - F n = a n := by
  refine ⟨fun n => (∑ k ∈ Finset.range n.toNat, a k) -
    ∑ k ∈ Finset.range (-n).toNat, a (-(k : ℤ) - 1), by simp, fun n => ?_⟩
  rcases le_or_gt 0 n with hn | hn
  · have h1 : (n + 1).toNat = n.toNat + 1 := by omega
    have h2 : (-(n + 1)).toNat = 0 := by omega
    have h3 : (-n).toNat = 0 := by omega
    simp only [h1, h2, h3, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      Int.toNat_of_nonneg hn]
    ring
  · have h1 : (n + 1).toNat = 0 := by omega
    have h2 : n.toNat = 0 := by omega
    have h3 : (-n).toNat = (-(n + 1)).toNat + 1 := by omega
    have h4 : -(((-(n + 1)).toNat : ℕ) : ℤ) - 1 = n := by omega
    simp only [h1, h2, h3, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, h4]
    ring

lemma eq_zero_of_succ (D : ℤ → ℝ) (h0 : D 0 = 0) (hs : ∀ n, D (n + 1) = D n) : ∀ n, D n = 0 := by
  intro n
  refine Int.induction_on n h0 (fun i ih => ?_) (fun i ih => ?_)
  · rw [hs, ih]
  · rw [← hs, sub_add_cancel, ih]

/-- The change of `g` across the vertical edge between the faces `z` and `z + e₁`. -/
def incr1 (c : Pt 2 → Fin 2 → ℝ) (h : Pt 2 → ℝ) (z : Pt 2) : ℝ :=
  -(c (z + e₁) 1 * (h (z + e₁ + e₂) - h (z + e₁)))

/-- The change of `g` across the horizontal edge between the faces `z` and `z + e₂`. -/
def incr2 (c : Pt 2 → Fin 2 → ℝ) (h : Pt 2 → ℝ) (z : Pt 2) : ℝ :=
  c (z + e₂) 0 * (h (z + e₂ + e₁) - h (z + e₂))

/-- "The right side of (5.1) sums to zero over the four edges from a site to its neighbours": the
increments around the vertex `z + e₁ + e₂` close up. -/
lemma incr_closed (c : Pt 2 → Fin 2 → ℝ) (h : Pt 2 → ℝ) (hh : CHarmonic c h) (z : Pt 2) :
    incr1 c h z + incr2 c h (z + e₁) = incr2 c h z + incr1 c h (z + e₂) := by
  have hv := hh (z + e₁ + e₂)
  simp only [condLap, Fin.sum_univ_two] at hv
  have e1 : z + e₁ + e₂ - unitVec 0 = z + e₂ := by abel
  have e2 : z + e₁ + e₂ - unitVec 1 = z + e₁ := by abel
  have e3 : z + e₂ + e₁ = z + e₁ + e₂ := by abel
  rw [e1, e2] at hv
  simp only [incr1, incr2, e3]
  linarith

lemma pt_add_e1 (n m : ℤ) : FaceGraph.pt n m + e₁ = FaceGraph.pt (n + 1) m :=
  FaceGraph.pt_ext_iff'.2 ⟨by simp [unitVec], by simp [unitVec]⟩

lemma pt_add_e2 (n m : ℤ) : FaceGraph.pt n m + e₂ = FaceGraph.pt n (m + 1) :=
  FaceGraph.pt_ext_iff'.2 ⟨by simp [unitVec], by simp [unitVec]⟩

lemma exists_g (c : Pt 2 → Fin 2 → ℝ) (h : Pt 2 → ℝ) (hh : CHarmonic c h) :
    ∃ g : Pt 2 → ℝ, ∀ z, g (z + e₁) - g z = incr1 c h z ∧ g (z + e₂) - g z = incr2 c h z := by
  obtain ⟨P, -, hP⟩ := exists_potential fun n => incr1 c h (FaceGraph.pt n 0)
  choose Q hQ0 hQ using fun n : ℤ => exists_potential fun m => incr2 c h (FaceGraph.pt n m)
  refine ⟨fun z => P (z 0) + Q (z 0) (z 1), fun z => ⟨?_, ?_⟩⟩
  · simp only [FaceGraph.add_e1_0, FaceGraph.add_e1_1]
    have key : ∀ m, Q (z 0 + 1) m - Q (z 0) m - incr1 c h (FaceGraph.pt (z 0) m) +
        incr1 c h (FaceGraph.pt (z 0) 0) = 0 := by
      apply eq_zero_of_succ
      · simp [hQ0]
      · intro m
        have h1 := hQ (z 0 + 1) m
        have h2 := hQ (z 0) m
        have hc := incr_closed c h hh (FaceGraph.pt (z 0) m)
        rw [pt_add_e1, pt_add_e2] at hc
        linarith
    have h1 := key (z 1)
    have h2 := hP (z 0)
    rw [FaceGraph.pt_eta] at h1
    linarith
  · simp only [FaceGraph.add_e2_0, FaceGraph.add_e2_1]
    have h1 := hQ (z 0) (z 1)
    rw [FaceGraph.pt_eta] at h1
    linarith

lemma edgeCond_add_e1 (c : Pt 2 → Fin 2 → ℝ) (x : Pt 2) : edgeCond c x (x + e₁) = c x 0 := by
  simp [edgeCond]
lemma edgeCond_add_e2 (c : Pt 2 → Fin 2 → ℝ) (x : Pt 2) : edgeCond c x (x + e₂) = c x 1 := by
  simp [edgeCond, e_ne.1]
lemma edgeCond_sub_e1 (c : Pt 2 → Fin 2 → ℝ) (x : Pt 2) :
    edgeCond c x (x - e₁) = c (x - e₁) 0 := by
  simp [edgeCond, e_ne.2.1, e_ne.2.2.1]
lemma edgeCond_sub_e2 (c : Pt 2 → Fin 2 → ℝ) (x : Pt 2) :
    edgeCond c x (x - e₂) = c (x - e₂) 1 := by
  simp [edgeCond, e_ne.2.2.2.1, e_ne.2.2.2.2.1, e_ne.2.2.2.2.2]

end RectanglesAux

open RectanglesAux JordanAux in
/-- **Lemma 5.2, first statement.** If `h` is `a`-harmonic, there is a function `g` on the faces of
`ℤ²` with (5.1): `g(L) - g(R) = a(x, y)(h(y) - h(x))` for every edge from `x` to `y`. -/
theorem lemma_5_2_dual (c : Pt 2 → Fin 2 → ℝ) (h : Pt 2 → ℝ) (hh : CHarmonic c h) :
    ∃ g : Pt 2 → ℝ, DualEq c h g := by
  obtain ⟨g, hg⟩ := exists_g c h hh
  refine ⟨g, fun x y hxy => ?_⟩
  rcases zadj_cases hxy with rfl | rfl | rfl | rfl
  · have := (hg (x - e₂)).2
    simp only [incr2, sub_add_cancel] at this
    rw [leftFace_add_e1, rightFace_add_e1, edgeCond_add_e1, this]
  · have := (hg (x - e₁)).1
    simp only [incr1, sub_add_cancel] at this
    rw [leftFace_add_e2, rightFace_add_e2, edgeCond_add_e2]
    linarith
  · have := (hg (x - e₁ - e₂)).2
    simp only [incr2, sub_add_cancel] at this
    rw [leftFace_sub_e1, rightFace_sub_e1, edgeCond_sub_e1]
    linarith
  · have := (hg (x - e₁ - e₂)).1
    simp only [incr1] at this
    rw [show x - e₁ - e₂ + e₁ = x - e₂ by abel, sub_add_cancel] at this
    rw [leftFace_sub_e2, rightFace_sub_e2, edgeCond_sub_e2]
    linarith

namespace RectanglesAux

open JordanAux

/-! #### Balanced faces -/

lemma corner_injective (z : Pt 2) : Function.Injective (corner z) := by
  intro i j h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  fin_cases i <;> fin_cases j <;> simp [corner, unitVec] at h0 h1 ⊢

/-- Going around a face, the sign changes up and down are equinumerous. -/
lemma card_up_down (b : Fin 4 → Prop) [DecidablePred b] :
    (univ.filter fun i : Fin 4 => b i ∧ ¬ b (i + 1)).card =
      (univ.filter fun i : Fin 4 => b (i + 1) ∧ ¬ b i).card := by
  simp only [Finset.card_filter, Fin.sum_univ_four]
  by_cases h0 : b 0 <;> by_cases h1 : b 1 <;> by_cases h2 : b 2 <;> by_cases h3 : b 3 <;>
    simp [h0, h1, h2, h3]

lemma left_set (h : Pt 2 → ℝ) (t : ℝ) (z : Pt 2) :
    {p : Pt 2 × Pt 2 | UpCross h t p.1 p.2 ∧ leftFace p.1 p.2 = z} =
      (fun i => (corner z i, corner z (i + 1))) ''
        {i | h (corner z i) < t ∧ t < h (corner z (i + 1))} := by
  ext ⟨x, y⟩
  simp only [Set.mem_setOf_eq, Set.mem_image, Prod.mk.injEq, UpCross]
  constructor
  · rintro ⟨⟨hxy, h1, h2⟩, hL⟩
    obtain ⟨i, rfl, rfl⟩ := left_eq_iff.1 ⟨hxy, hL⟩
    exact ⟨i, ⟨h1, h2⟩, rfl, rfl⟩
  · rintro ⟨i, ⟨h1, h2⟩, rfl, rfl⟩
    obtain ⟨hxy, hL⟩ := left_eq_iff.2 ⟨i, rfl, rfl⟩
    exact ⟨⟨hxy, h1, h2⟩, hL⟩

lemma right_set (h : Pt 2 → ℝ) (t : ℝ) (z : Pt 2) :
    {p : Pt 2 × Pt 2 | UpCross h t p.1 p.2 ∧ rightFace p.1 p.2 = z} =
      (fun i => (corner z (i + 1), corner z i)) ''
        {i | h (corner z (i + 1)) < t ∧ t < h (corner z i)} := by
  ext ⟨x, y⟩
  simp only [Set.mem_setOf_eq, Set.mem_image, Prod.mk.injEq, UpCross]
  constructor
  · rintro ⟨⟨hxy, h1, h2⟩, hR⟩
    obtain ⟨i, rfl, rfl⟩ := right_eq_iff.1 ⟨hxy, hR⟩
    exact ⟨i, ⟨h1, h2⟩, rfl, rfl⟩
  · rintro ⟨i, ⟨h1, h2⟩, rfl, rfl⟩
    obtain ⟨hxy, hR⟩ := right_eq_iff.2 ⟨i, rfl, rfl⟩
    exact ⟨⟨hxy, h1, h2⟩, hR⟩

lemma lt_iff_not_lt (h : Pt 2 → ℝ) {t : ℝ} (ht : t ∉ Set.range h) (v : Pt 2) :
    t < h v ↔ ¬ h v < t :=
  ⟨fun h1 h2 => lt_asymm h1 h2,
    fun h1 => lt_of_le_of_ne (not_lt.1 h1) fun he => ht ⟨v, he.symm⟩⟩

end RectanglesAux

open RectanglesAux JordanAux in
/-- Proof of Lemma 5.2: for `t ∉ h(ℤ²)`, as many oriented dual edges enter each face `z` as leave it
(the edges from `x` to `y` with `h(x) < t < h(y)` and `L = z`, respectively `R = z`). -/
theorem dual_balanced (h : Pt 2 → ℝ) (t : ℝ) (ht : t ∉ Set.range h) (z : Pt 2) :
    {p : Pt 2 × Pt 2 | UpCross h t p.1 p.2 ∧ leftFace p.1 p.2 = z}.ncard =
      {p : Pt 2 × Pt 2 | UpCross h t p.1 p.2 ∧ rightFace p.1 p.2 = z}.ncard := by
  classical
  rw [left_set, right_set,
    Set.ncard_image_of_injective _ fun i j hij => corner_injective z (Prod.ext_iff.1 hij).1,
    Set.ncard_image_of_injective _ fun i j hij => corner_injective z (Prod.ext_iff.1 hij).2]
  simp only [lt_iff_not_lt h ht, Set.ncard_eq_toFinset_card', Set.toFinset_setOf]
  exact card_up_down fun i => h (corner z i) < t

namespace RectanglesAux

open JordanAux

/-! #### The cycle, the inside, the directed dual path -/

lemma edgeCond_pos (c : Pt 2 → Fin 2 → ℝ) (hc : ∀ x j, 0 < c x j) (x y : Pt 2) :
    0 < edgeCond c x y := by
  unfold edgeCond; split_ifs <;> exact hc _ _

/-- `g` increases strictly along oriented dual edges: `g(R) < g(L)` for an up-crossing edge. -/
lemma up_lt (c : Pt 2 → Fin 2 → ℝ) (hc : ∀ x j, 0 < c x j) (h g : Pt 2 → ℝ) (hg : DualEq c h g)
    {t : ℝ} {a b : Pt 2} (hab : UpCross h t a b) : g (rightFace a b) < g (leftFace a b) := by
  have h0 := hg a b hab.1
  have h1 := mul_pos (edgeCond_pos c hc a b) (show 0 < h b - h a by linarith [hab.2.1, hab.2.2])
  linarith

/-- A face with an entering oriented dual edge has a leaving one (`dual_balanced`). -/
lemma exists_out (h : Pt 2 → ℝ) (t : ℝ) (ht : t ∉ Set.range h) {z a b : Pt 2}
    (hab : UpCross h t a b) (hz : leftFace a b = z) :
    ∃ a' b', UpCross h t a' b' ∧ rightFace a' b' = z := by
  have hfin : {p : Pt 2 × Pt 2 | UpCross h t p.1 p.2 ∧ leftFace p.1 p.2 = z}.Finite := by
    rw [left_set]; exact (Set.toFinite _).image _
  have hpos := (Set.ncard_pos hfin).2 ⟨(a, b), hab, hz⟩
  rw [dual_balanced h t ht z] at hpos
  obtain ⟨⟨a', b'⟩, h1, h2⟩ := Set.nonempty_of_ncard_ne_zero hpos.ne'
  exact ⟨a', b', h1, h2⟩

/-- A simple path inside a connected set. -/
lemma exists_path_in (A : Set (Pt 2)) (hA : ZConnected A) {a b : Pt 2} (ha : a ∈ A) (hb : b ∈ A) :
    ∃ p : gridGraph.Walk a b, p.IsPath ∧ ∀ v ∈ p.support, v ∈ A := by
  classical
  have hw : ∀ b, Relation.ReflTransGen (fun a b => a ∈ A ∧ b ∈ A ∧ ZAdj a b) a b →
      ∃ p : gridGraph.Walk a b, ∀ v ∈ p.support, v ∈ A := by
    intro b hab
    induction hab with
    | refl => exact ⟨SimpleGraph.Walk.nil, by simpa using ha⟩
    | tail _ hcd ih =>
      obtain ⟨p, hp⟩ := ih
      refine ⟨p.concat hcd.2.2, fun v hv => ?_⟩
      rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hv
      rcases hv with hv | rfl
      · exact hp v hv
      · exact hcd.2.1
  obtain ⟨p, hp⟩ := hw b (hA a ha b hb)
  exact ⟨p.toPath.1, p.toPath.2,
    fun v hv => hp v (SimpleGraph.Walk.support_toPath_subset_support p hv)⟩

/-- The cycle made of `e`, `f` and simple paths in `{h > t}` and `{h < t}`: a closed trail through
`e` and `f` whose only up-crossing edges are `e` and `f`. -/
lemma exists_cycle (h : Pt 2 → ℝ) (t : ℝ) (hup : ZConnected {x | t < h x})
    (hlo : ZConnected {x | h x < t}) {x y x' y' : Pt 2} (he : UpCross h t x y)
    (hf : UpCross h t x' y') (hne : (x, y) ≠ (x', y')) :
    ∃ γ : gridGraph.Walk x x, γ.IsTrail ∧ s(x, y) ∈ γ.edges ∧ s(x', y') ∈ γ.edges ∧
      ∀ a b, UpCross h t a b → s(a, b) ∈ γ.edges → (a, b) = (x, y) ∨ (a, b) = (x', y') := by
  classical
  obtain ⟨P, hP, hPU⟩ := exists_path_in _ hup he.2.2 hf.2.2
  obtain ⟨Q, hQ, hQD⟩ := exists_path_in _ hlo hf.2.1 he.2.1
  have hPe : ∀ a b, s(a, b) ∈ P.edges → t < h a ∧ t < h b := fun a b hab =>
    ⟨hPU a (P.fst_mem_support_of_mem_edges hab), hPU b (P.snd_mem_support_of_mem_edges hab)⟩
  have hQe : ∀ a b, s(a, b) ∈ Q.edges → h a < t ∧ h b < t := fun a b hab =>
    ⟨hQD a (Q.fst_mem_support_of_mem_edges hab), hQD b (Q.snd_mem_support_of_mem_edges hab)⟩
  have hy'x' : gridGraph.Adj y' x' := gridGraph.adj_symm hf.1
  have hed : (SimpleGraph.Walk.cons he.1 (P.append (SimpleGraph.Walk.cons hy'x' Q))).edges =
      s(x, y) :: (P.edges ++ s(y', x') :: Q.edges) := by
    rw [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_cons]
  refine ⟨SimpleGraph.Walk.cons he.1 (P.append (SimpleGraph.Walk.cons hy'x' Q)), ⟨?_⟩, ?_, ?_, ?_⟩
  · rw [hed, List.nodup_cons, List.nodup_append, List.nodup_cons]
    refine ⟨?_, hP.isTrail.edges_nodup, ⟨?_, hQ.isTrail.edges_nodup⟩, ?_⟩
    · rw [List.mem_append, List.mem_cons]
      rintro (hm | hm | hm)
      · linarith [(hPe x y hm).1, he.2.1]
      · rcases Sym2.eq_iff.1 hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · linarith [he.2.1, hf.2.2]
        · exact hne rfl
      · linarith [(hQe x y hm).2, he.2.2]
    · intro hm; linarith [(hQe y' x' hm).1, hf.2.2]
    · intro e he1 e' he2 heq
      subst heq
      revert he1 he2
      refine Sym2.ind (fun a b => ?_) e
      intro he1 he2
      rw [List.mem_cons] at he2
      rcases he2 with he2 | he2
      · rw [he2] at he1; linarith [(hPe y' x' he1).2, hf.2.1]
      · linarith [(hPe a b he1).1, (hQe a b he2).1]
  · rw [hed]; exact List.mem_cons_self
  · rw [hed]
    exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons.2 (Or.inl Sym2.eq_swap)))
  · intro a b hab hm
    rw [hed, List.mem_cons, List.mem_append, List.mem_cons] at hm
    rcases hm with hm | hm | hm | hm
    · rcases Sym2.eq_iff.1 hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl rfl
      · linarith [hab.2.1, he.2.2]
    · linarith [(hPe a b hm).1, hab.2.1]
    · rcases Sym2.eq_iff.1 hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · linarith [hab.2.1, hf.2.2]
      · exact Or.inr rfl
    · linarith [(hQe a b hm).2, hab.2.2]

/-- The corners of the faces of `I`. -/
def cornerSet (I : Finset (Pt 2)) : Finset (Pt 2) := I.biUnion fun z => univ.image (corner z)

open Classical in
/-- The up-crossing edges between corners of faces of `I`. -/
def upT (h : Pt 2 → ℝ) (t : ℝ) (I : Finset (Pt 2)) : Finset (Pt 2 × Pt 2) :=
  (cornerSet I ×ˢ cornerSet I).filter fun p => UpCross h t p.1 p.2

lemma corners_mem {I : Finset (Pt 2)} {a b : Pt 2} (hab : ZAdj a b)
    (hF : leftFace a b ∈ I ∨ rightFace a b ∈ I) : a ∈ cornerSet I ∧ b ∈ cornerSet I := by
  simp only [cornerSet, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
  rcases hF with hF | hF
  · obtain ⟨i, ha, hb⟩ := left_eq_iff.1 ⟨hab, rfl⟩
    exact ⟨⟨_, hF, i, ha.symm⟩, ⟨_, hF, i + 1, hb.symm⟩⟩
  · obtain ⟨i, ha, hb⟩ := right_eq_iff.1 ⟨hab, rfl⟩
    exact ⟨⟨_, hF, i + 1, ha.symm⟩, ⟨_, hF, i, hb.symm⟩⟩

/-- The number of oriented dual edges entering (`F = leftFace`) or leaving (`F = rightFace`) a face
`z` of `I`, as a sum over `upT`. -/
lemma ncard_eq_sum (h : Pt 2 → ℝ) (t : ℝ) (I : Finset (Pt 2)) (F : Pt 2 → Pt 2 → Pt 2)
    (hF : ∀ a b, ZAdj a b → F a b ∈ I → leftFace a b ∈ I ∨ rightFace a b ∈ I) {z : Pt 2}
    (hz : z ∈ I) :
    ({p : Pt 2 × Pt 2 | UpCross h t p.1 p.2 ∧ F p.1 p.2 = z}.ncard : ℤ) =
      ∑ p ∈ upT h t I, if F p.1 p.2 = z then 1 else 0 := by
  classical
  rw [Finset.sum_boole]
  congr 1
  rw [← Set.ncard_coe_finset]
  congr 1
  ext ⟨a, b⟩
  simp only [Set.mem_setOf_eq, Finset.coe_filter, upT, Finset.mem_filter, Finset.mem_product]
  constructor
  · rintro ⟨hab, hFz⟩
    exact ⟨⟨corners_mem hab.1 (hF a b hab.1 (hFz ▸ hz)), hab⟩, hFz⟩
  · rintro ⟨⟨-, hab⟩, hFz⟩
    exact ⟨hab, hFz⟩

lemma w_eq {I : Finset (Pt 2)} {L R : Pt 2} (h : ¬(L ∈ I ↔ R ∈ I)) :
    ((if L ∈ I then 1 else 0) - (if R ∈ I then 1 else 0) : ℤ) = if L ∈ I then 1 else -1 := by
  split_ifs <;> tauto

/-- Summing over the faces inside the cycle (`dual_balanced`): one of the duals of `e` and `f`
enters the inside and the other leaves it. -/
lemma enter_leave (h : Pt 2 → ℝ) (t : ℝ) (ht : t ∉ Set.range h) (I : Finset (Pt 2))
    {x y x' y' : Pt 2} (he : UpCross h t x y) (hf : UpCross h t x' y') (hne : (x, y) ≠ (x', y'))
    (hI : ∀ a b, UpCross h t a b → ¬(leftFace a b ∈ I ↔ rightFace a b ∈ I) →
      (a, b) = (x, y) ∨ (a, b) = (x', y'))
    (heI : ¬(leftFace x y ∈ I ↔ rightFace x y ∈ I))
    (hfI : ¬(leftFace x' y' ∈ I ↔ rightFace x' y' ∈ I)) :
    (leftFace x y ∈ I ∧ rightFace x' y' ∈ I) ∨ (leftFace x' y' ∈ I ∧ rightFace x y ∈ I) := by
  classical
  set w : Pt 2 × Pt 2 → ℤ := fun p =>
    (if leftFace p.1 p.2 ∈ I then 1 else 0) - (if rightFace p.1 p.2 ∈ I then 1 else 0)
  have hsum : ∀ F : Pt 2 → Pt 2 → Pt 2,
      (∀ a b, ZAdj a b → F a b ∈ I → leftFace a b ∈ I ∨ rightFace a b ∈ I) →
      ∑ p ∈ upT h t I, (if F p.1 p.2 ∈ I then (1 : ℤ) else 0) =
        ∑ z ∈ I, ({p : Pt 2 × Pt 2 | UpCross h t p.1 p.2 ∧ F p.1 p.2 = z}.ncard : ℤ) := by
    intro F hF
    rw [Finset.sum_congr rfl fun z hz => ncard_eq_sum h t I F hF hz, Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => (Finset.sum_ite_eq I (F p.1 p.2) fun _ => 1).symm
  have key : ∑ p ∈ upT h t I, w p = 0 := by
    simp only [w]
    rw [Finset.sum_sub_distrib, hsum leftFace fun a b _ hm => Or.inl hm,
      hsum rightFace fun a b _ hm => Or.inr hm,
      Finset.sum_congr rfl fun z _ => by rw [dual_balanced h t ht z], sub_self]
  have hmem : ∀ {a b : Pt 2}, UpCross h t a b → ¬(leftFace a b ∈ I ↔ rightFace a b ∈ I) →
      (a, b) ∈ upT h t I := fun {a b} hab hn => by
    have : leftFace a b ∈ I ∨ rightFace a b ∈ I := by tauto
    simp only [upT, Finset.mem_filter, Finset.mem_product]
    exact ⟨corners_mem hab.1 this, hab⟩
  rw [← Finset.sum_subset (s₁ := {(x, y), (x', y')}) ?_ ?_, Finset.sum_pair hne] at key
  · simp only [w, w_eq heI, w_eq hfI] at key
    have hRe : rightFace x y ∈ I ↔ leftFace x y ∉ I := by tauto
    have hRf : rightFace x' y' ∈ I ↔ leftFace x' y' ∉ I := by tauto
    split_ifs at key with h1 h2 h2
    · norm_num at key
    · exact Or.inl ⟨h1, hRf.2 h2⟩
    · exact Or.inr ⟨h2, hRe.2 h1⟩
    · norm_num at key
  · intro p hp
    rw [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact hmem he heI
    · exact hmem hf hfI
  · intro p hp hnot
    simp only [upT, Finset.mem_filter] at hp
    by_contra hw
    have hn : ¬(leftFace p.1 p.2 ∈ I ↔ rightFace p.1 p.2 ∈ I) := fun hiff => hw (by
      simp only [w]; rw [if_congr hiff rfl rfl, sub_self])
    rcases hI p.1 p.2 hp.2 hn with hp' | hp' <;> simp [← hp'] at hnot

/-- Following oriented dual edges from the one that enters the inside (in the finite form: a face of
the inside with an entering edge and maximal `g`), we leave through the other. -/
lemma follow (c : Pt 2 → Fin 2 → ℝ) (hc : ∀ x j, 0 < c x j) (h g : Pt 2 → ℝ) (hg : DualEq c h g)
    (t : ℝ) (ht : t ∉ Set.range h) (I : Finset (Pt 2)) {x y x' y' : Pt 2}
    (hI : ∀ a b, UpCross h t a b → ¬(leftFace a b ∈ I ↔ rightFace a b ∈ I) →
      (a, b) = (x, y) ∨ (a, b) = (x', y'))
    (he : UpCross h t x y) (hL : leftFace x y ∈ I) (hR : rightFace x y ∉ I) :
    g (leftFace x y) ≤ g (rightFace x' y') := by
  classical
  set K := I.filter fun w => g (leftFace x y) ≤ g w ∧ ∃ a b, UpCross h t a b ∧ leftFace a b = w
  have hK : leftFace x y ∈ K := Finset.mem_filter.2 ⟨hL, le_rfl, x, y, he, rfl⟩
  obtain ⟨w, hwK, hmax⟩ := K.exists_max_image g ⟨_, hK⟩
  obtain ⟨hwI, hgw, a, b, hab, hLw⟩ := Finset.mem_filter.1 hwK
  obtain ⟨a', b', hab', hR'⟩ := exists_out h t ht hab hLw
  have hlt := up_lt c hc h g hg hab'
  rw [hR'] at hlt
  have hL' : leftFace a' b' ∉ I := fun hm =>
    absurd (hmax _ (Finset.mem_filter.2 ⟨hm, hgw.trans hlt.le, a', b', hab', rfl⟩)) (not_le.2 hlt)
  rcases hI a' b' hab' (by rw [hR']; tauto) with heq | heq
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    exact absurd (by rw [hR']; exact hwI) hR
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    rw [hR']; exact hgw

end RectanglesAux

open RectanglesAux JordanAux in
/-- Proof of Lemma 5.2: for `t ∉ h(ℤ²)` with `{h > t}` and `{h < t}` connected, and distinct edges
`e` (from `x` to `y`) and `f` (from `x'` to `y'`) crossing `t` upwards, the projections of `T_e` and
`T_f` to the vertical axis have disjoint interiors: one of `g(L_e) ≤ g(R_f)` and `g(L_f) ≤ g(R_e)`
holds. (The cycle made of `e`, `f` and simple paths in `{h > t}` and `{h < t}`; the faces inside it
(`jordan_faces`); one of the duals of `e` and `f` enters the inside and the other leaves it; the
directed dual path along which `g` increases strictly.) -/
theorem rect_vertical (c : Pt 2 → Fin 2 → ℝ) (hc : ∀ x j, 0 < c x j) (h g : Pt 2 → ℝ)
    (hg : DualEq c h g) (t : ℝ) (ht : t ∉ Set.range h) (hup : ZConnected {x | t < h x})
    (hlo : ZConnected {x | h x < t}) {x y x' y' : Pt 2} (he : UpCross h t x y)
    (hf : UpCross h t x' y') (hne : (x, y) ≠ (x', y')) :
    g (leftFace x y) ≤ g (rightFace x' y') ∨ g (leftFace x' y') ≤ g (rightFace x y) := by
  obtain ⟨γ, hγ, hex, hfx, hcross⟩ := exists_cycle h t hup hlo he hf hne
  obtain ⟨I, hI⟩ := jordan_faces γ hγ
  have hI' : ∀ a b, UpCross h t a b → ¬(leftFace a b ∈ I ↔ rightFace a b ∈ I) →
      (a, b) = (x, y) ∨ (a, b) = (x', y') := fun a b hab hn =>
    hcross a b hab (by by_contra hm; exact hn ((hI a b hab.1).2 hm))
  have heI : ¬(leftFace x y ∈ I ↔ rightFace x y ∈ I) := fun hiff => (hI x y he.1).1 hiff hex
  have hfI : ¬(leftFace x' y' ∈ I ↔ rightFace x' y' ∈ I) := fun hiff => (hI x' y' hf.1).1 hiff hfx
  rcases enter_leave h t ht I he hf hne hI' heI hfI with ⟨h1, -⟩ | ⟨h1, -⟩
  · exact Or.inl (follow c hc h g hg t ht I hI' he h1 fun h2 => heI ⟨fun _ => h2, fun _ => h1⟩)
  · refine Or.inr (follow c hc h g hg t ht I (fun a b hab hn => (hI' a b hab hn).symm) hf h1
      fun h2 => hfI ⟨fun _ => h2, fun _ => h1⟩)

namespace RectanglesAux

open JordanAux

/-! #### Countability -/

lemma rect_swap (h g : Pt 2 → ℝ) {x y : Pt 2} (hxy : ZAdj x y) : rect h g y x = rect h g x y := by
  simp only [rect, rightFace_swap hxy, leftFace_swap hxy, Set.uIcc_comm (h y),
    Set.uIcc_comm (g (leftFace x y))]

lemma interior_rect (h g : Pt 2 → ℝ) (x y : Pt 2) :
    interior (rect h g x y) =
      Set.Ioo (min (h x) (h y)) (max (h x) (h y)) ×ˢ
        Set.Ioo (min (g (rightFace x y)) (g (leftFace x y)))
          (max (g (rightFace x y)) (g (leftFace x y))) := by
  rw [rect, interior_prod_eq, Set.uIcc, Set.uIcc, interior_Icc, interior_Icc]

/-- A nonempty open interval contains a point outside the countable set `h(ℤ²)`. -/
lemma exists_not_mem_range (h : Pt 2 → ℝ) {a b : ℝ} (hab : a < b) :
    ∃ t ∈ Set.Ioo a b, t ∉ Set.range h := by
  obtain ⟨t, ht1, ht2⟩ := ((Set.countable_range h).dense_compl ℝ).inter_open_nonempty
    (Set.Ioo a b) isOpen_Ioo (Set.nonempty_Ioo.2 hab)
  exact ⟨t, ht1, ht2⟩

/-- Orienting an edge crossing `t` upwards does not change its rectangle. -/
lemma orient (h g : Pt 2 → ℝ) {t : ℝ} {a b : Pt 2} (hab : ZAdj a b)
    (h1 : min (h a) (h b) < t) (h2 : t < max (h a) (h b)) :
    ∃ a' b', UpCross h t a' b' ∧ s(a', b') = s(a, b) ∧ rect h g a' b' = rect h g a b := by
  rcases le_total (h a) (h b) with hle | hle
  · rw [min_eq_left hle] at h1; rw [max_eq_right hle] at h2
    exact ⟨a, b, ⟨hab, h1, h2⟩, rfl, rfl⟩
  · rw [min_eq_right hle] at h1; rw [max_eq_left hle] at h2
    exact ⟨b, a, ⟨gridGraph.adj_symm hab, h1, h2⟩, Sym2.eq_swap, rect_swap h g hab⟩

end RectanglesAux

open RectanglesAux JordanAux in
/-- Lemma 5.2, deterministic form: if the level sets `{h > t}` and `{h < t}` are connected for every
`t ∉ h(ℤ²)`, then the rectangles `T_e` have disjoint interiors ("if the interiors of `T_e` and `T_f`
intersected, this would fail for every `t` in an open interval, but `h(ℤ²)` is countable"). -/
theorem lemma_5_2_det (c : Pt 2 → Fin 2 → ℝ) (hc : ∀ x j, 0 < c x j) (h g : Pt 2 → ℝ)
    (hg : DualEq c h g)
    (hconn : ∀ t : ℝ, t ∉ Set.range h → ZConnected {x | t < h x} ∧ ZConnected {x | h x < t}) :
    RectDisjoint h g := by
  intro x y x' y' hxy hxy' hne
  rw [Set.disjoint_left]
  rintro ⟨p1, p2⟩ hp hp'
  have hp1 : p1 ∈ Set.Ioo (min (h x) (h y)) (max (h x) (h y)) := by
    rw [interior_rect] at hp; exact hp.1
  have hp1' : p1 ∈ Set.Ioo (min (h x') (h y')) (max (h x') (h y')) := by
    rw [interior_rect] at hp'; exact hp'.1
  obtain ⟨t, ht1, ht⟩ := exists_not_mem_range h
    (lt_min (max_lt (hp1.1.trans hp1.2) (hp1'.1.trans hp1.2))
      (max_lt (hp1.1.trans hp1'.2) (hp1'.1.trans hp1'.2)))
  obtain ⟨hup, hlo⟩ := hconn t ht
  obtain ⟨a, b, hab, hs, hr⟩ := orient h g hxy (max_lt_iff.1 ht1.1).1 (lt_min_iff.1 ht1.2).1
  obtain ⟨a', b', hab', hs', hr'⟩ := orient h g hxy' (max_lt_iff.1 ht1.1).2 (lt_min_iff.1 ht1.2).2
  have hne' : (a, b) ≠ (a', b') := fun heq => hne (by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    rw [← hs, ← hs'])
  have vert : ∀ {a b : Pt 2}, UpCross h t a b → (p1, p2) ∈ interior (rect h g a b) →
      g (rightFace a b) < p2 ∧ p2 < g (leftFace a b) := by
    intro a b hab hp
    rw [interior_rect, Set.mem_prod] at hp
    have := up_lt c hc h g hg hab
    rw [min_eq_left this.le, max_eq_right this.le] at hp
    exact hp.2
  rw [← hr] at hp
  rw [← hr'] at hp'
  have v1 := vert hab hp
  have v2 := vert hab' hp'
  rcases rect_vertical c hc h g hg t ht hup hlo hab hab' hne' with h3 | h3 <;>
    linarith [v1.1, v1.2, v2.1, v2.2]

/-- **Lemma 5.2.** Let `h` and `a` be as in Theorem 1.5, with `h` almost surely nonconstant. Almost
surely, for every `g` with (5.1), the rectangles `T_e` have disjoint interiors. -/
theorem lemma_5_2 {Λ : ℝ} (hΛ : 1 ≤ Λ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (c : Ω → Pt 2 → Fin 2 → ℝ) (h : Ω → Pt 2 → ℝ)
    (hmeas : ∀ x, Measurable fun ω => h ω x)
    (hstat : ∀ y : Pt 2, P.map (fun ω x => h ω (x + y)) = P.map h)
    (hch : ∀ᵐ ω ∂P, CondBounds Λ (c ω) ∧ CHarmonic (c ω) (h ω))
    (hnc : ∀ᵐ ω ∂P, ∃ x, h ω x ≠ h ω 0) :
    ∀ᵐ ω ∂P, ∀ g : Pt 2 → ℝ, DualEq (c ω) (h ω) g → RectDisjoint (h ω) g := by
  filter_upwards [lemma_5_1 hΛ P c h hmeas hstat hch hnc, hch] with ω hconn hω g hg
  have hpos : ∀ x j, 0 < c ω x j := fun x j =>
    lt_of_lt_of_le (inv_pos.2 (lt_of_lt_of_le one_pos hΛ)) (hω.1 x j).1
  exact lemma_5_2_det (c ω) hpos (h ω) g hg fun t _ => hconn t

end StationaryHarmonic.Planarity
