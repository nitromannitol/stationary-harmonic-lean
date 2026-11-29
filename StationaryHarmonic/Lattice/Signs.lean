import StationaryHarmonic.Lattice.Defs
import StationaryHarmonic.Homogenization.Planar

/-!
# Section 5.1: Lemma 5.1 (alternating sites and faces)

Paper: Section 5.1: `Γ_n`, (5.1), (5.2), Lemma 5.1 and its
proof (the quantity `-Σ_k s_k s_{k+1} = -(s₁ + s₃)(s₂ + s₄) ≥ 0` for each cyclic list of signs,
grouped by corners; Figure 1). The numbers in this file (Lemma 5.1, (5.1), (5.2)) are those of the text this proof was first written from, not of the paper.

(5.1) and (5.2) are Homogenization's `AltSite` and `AltFace`; `Γ_n`, its interior sites and faces are
`interiorSites n` and `faces n`. For a cyclic list of signs `s₁, …, s₄` (`Real.sign`, values in
`{-1, 0, 1}`), `score4 s = -Σ_k s_k s_{k+1}`; `scoreSite u x` and `scoreFace u z` are this quantity
for the lists of (5.1) and (5.2). (The paper gives it no name; the Lean names are only labels.)

| Lean | Paper |
| --- | --- |
| `score4_eq` | `-Σ_k s_k s_{k+1} = -(s₁ + s₃)(s₂ + s₄)` |
| `scoreSite_nonneg` | `-Σ_k s_k s_{k+1} ≥ 0` at an interior site (harmonic with positive conductances) |
| `scoreFace_nonneg` | `-Σ_k s_k s_{k+1} ≥ 0` around a face (the four increments sum to zero) |
| `scoreSite_of_alt`, `scoreFace_of_alt` | "The left side equals `4` when (5.1) or (5.2) holds" |
| `score_sum_le` | "We add the left sides over the interior sites and the faces of `Γ_n`, and group the terms `s_k s_{k+1}` by corners": the terms at the corners at interior sites cancel, and each of the `8n - 4` other corners contributes at most `1` |
| `lemma_5_1_count` | **Lemma 5.1**, first statement (same statement as `Homogenization.lemma_6_1_count`) |
| `lemma_5_1_stationary` | **Lemma 5.1**, second statement (same statement as `Homogenization.lemma_6_1_stationary`) |
-/

noncomputable section

open Finset MeasureTheory

namespace StationaryHarmonic.Lattice

/-- `-Σ_{k=1}^4 s_k s_{k+1} = -(s₁ + s₃)(s₂ + s₄)`. -/
theorem score4_eq (s : Fin 4 → ℝ) : score4 s = -((s 0 + s 2) * (s 1 + s 3)) := by
  unfold score4; ring

namespace SignsAux

/-- The signs of four reals with a vanishing sum with positive weights are all zero or take both
values `±1`. -/
private lemma sign_zero_or_both (a w : Fin 4 → ℝ) (hw : ∀ k, 0 < w k) (h : ∑ k, w k * a k = 0) :
    (∀ k, Real.sign (a k) = 0) ∨
      ((∃ k, Real.sign (a k) = 1) ∧ ∃ k, Real.sign (a k) = -1) := by
  by_cases hzero : ∀ k, a k = 0
  · exact Or.inl fun k => by rw [hzero k, Real.sign_zero]
  obtain ⟨j, hj⟩ := not_forall.1 hzero
  have hpos : ∃ k, 0 < a k := by
    by_contra hc
    push Not at hc
    have hlt : ∑ k, w k * a k < ∑ _k : Fin 4, (0 : ℝ) :=
      sum_lt_sum (fun k _ => mul_nonpos_of_nonneg_of_nonpos (hw k).le (hc k))
        ⟨j, mem_univ j, mul_neg_of_pos_of_neg (hw j) (lt_of_le_of_ne (hc j) hj)⟩
    rw [h, sum_const_zero] at hlt
    exact lt_irrefl _ hlt
  have hneg : ∃ k, a k < 0 := by
    by_contra hc
    push Not at hc
    have hlt : ∑ _k : Fin 4, (0 : ℝ) < ∑ k, w k * a k :=
      sum_lt_sum (fun k _ => mul_nonneg (hw k).le (hc k))
        ⟨j, mem_univ j, mul_pos (hw j) (lt_of_le_of_ne (hc j) (Ne.symm hj))⟩
    rw [h, sum_const_zero] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨k, hk⟩ := hpos
  obtain ⟨l, hl⟩ := hneg
  exact Or.inr ⟨⟨k, Real.sign_of_pos hk⟩, ⟨l, Real.sign_of_neg hl⟩⟩

private lemma neg_one_le_sign (r : ℝ) : -1 ≤ Real.sign r := by
  rcases Real.sign_apply_eq r with h | h | h <;> rw [h] <;> norm_num

private lemma sign_le_one (r : ℝ) : Real.sign r ≤ 1 := by
  rcases Real.sign_apply_eq r with h | h | h <;> rw [h] <;> norm_num

/-- `-Σ_k s_k s_{k+1} ≥ 0` for the signs of four reals with a vanishing sum with positive weights:
if `s₁ + s₃` and `s₂ + s₄` were both positive, no `s_k` would be `-1`, and similarly if both were
negative. -/
private lemma score4_sign_nonneg (a w : Fin 4 → ℝ) (hw : ∀ k, 0 < w k)
    (h : ∑ k, w k * a k = 0) : 0 ≤ score4 fun k => Real.sign (a k) := by
  rw [score4_eq, neg_nonneg]
  by_contra hc
  push Not at hc
  have l0 := neg_one_le_sign (a 0)
  have l1 := neg_one_le_sign (a 1)
  have l2 := neg_one_le_sign (a 2)
  have l3 := neg_one_le_sign (a 3)
  have u0 := sign_le_one (a 0)
  have u1 := sign_le_one (a 1)
  have u2 := sign_le_one (a 2)
  have u3 := sign_le_one (a 3)
  rcases sign_zero_or_both a w hw h with hz | ⟨⟨k, hk⟩, ⟨l, hl⟩⟩
  · simp [hz] at hc
  rcases mul_pos_iff.1 hc with ⟨h02, h13⟩ | ⟨h02, h13⟩
  · -- both sums are positive, so no sign is `-1`
    fin_cases l <;> simp at hl <;> linarith
  · -- both sums are negative, so no sign is `1`
    fin_cases k <;> simp at hk <;> linarith

/-- `-Σ_k s_k s_{k+1} = 4` for the signs of four reals that are nonzero and alternate in sign. -/
private lemma score4_sign_of_alt (a : Fin 4 → ℝ) (h01 : a 0 * a 1 < 0) (h12 : a 1 * a 2 < 0)
    (h23 : a 2 * a 3 < 0) : score4 (fun k => Real.sign (a k)) = 4 := by
  simp only [score4]
  rcases mul_neg_iff.1 h01 with ⟨p0, n1⟩ | ⟨n0, p1⟩
  · have p2 : 0 < a 2 := pos_of_mul_neg_right h12 n1.le
    have n3 : a 3 < 0 := neg_of_mul_neg_right h23 p2.le
    rw [Real.sign_of_pos p0, Real.sign_of_neg n1, Real.sign_of_pos p2, Real.sign_of_neg n3]
    norm_num
  · have n2 : a 2 < 0 := neg_of_mul_neg_right h12 p1.le
    have p3 : 0 < a 3 := pos_of_mul_neg_right h23 n2.le
    rw [Real.sign_of_neg n0, Real.sign_of_pos p1, Real.sign_of_neg n2, Real.sign_of_pos p3]
    norm_num

/-- The list of (5.1): the differences `u(y) - u(x)` at `y = x + e₁, x + e₂, x - e₁, x - e₂`. -/
private def siteDiff (u : Pt 2 → ℝ) (x : Pt 2) : Fin 4 → ℝ :=
  ![u (x + e₁) - u x, u (x + e₂) - u x, u (x - e₁) - u x, u (x - e₂) - u x]

/-- The list of (5.2): the increments of `u` along the boundary of the face `z + [0, 1]²`,
counterclockwise from `z`. -/
private def faceIncr (u : Pt 2 → ℝ) (z : Pt 2) : Fin 4 → ℝ :=
  ![u (z + e₁) - u z, u (z + e₁ + e₂) - u (z + e₁), u (z + e₂) - u (z + e₁ + e₂),
    u z - u (z + e₂)]

private lemma scoreSite_eq (u : Pt 2 → ℝ) (x : Pt 2) :
    scoreSite u x = score4 fun k => Real.sign (siteDiff u x k) := by
  unfold scoreSite
  congr 1
  funext k
  fin_cases k <;> rfl

private lemma scoreFace_eq (u : Pt 2 → ℝ) (z : Pt 2) :
    scoreFace u z = score4 fun k => Real.sign (faceIncr u z k) := by
  unfold scoreFace
  congr 1
  funext k
  fin_cases k <;> rfl

end SignsAux

open SignsAux

/-- `-Σ_k s_k s_{k+1} ≥ 0` for the list of (5.1) at a site where `u` is harmonic for positive
conductances. -/
theorem scoreSite_nonneg (c : Pt 2 → Fin 2 → ℝ) (hc : ∀ x j, 0 < c x j) (u : Pt 2 → ℝ)
    (x : Pt 2) (hx : condLap c u x = 0) : 0 ≤ scoreSite u x := by
  rw [scoreSite_eq]
  refine score4_sign_nonneg _ ![c x 0, c x 1, c (x - e₁) 0, c (x - e₂) 1] (fun k => ?_) ?_
  · fin_cases k <;> exact hc _ _
  · rw [← hx]
    simp only [condLap, Fin.sum_univ_two, Fin.sum_univ_four, siteDiff, Matrix.cons_val]
    ring

/-- `-Σ_k s_k s_{k+1} ≥ 0` for the list of (5.2) around a face. -/
theorem scoreFace_nonneg (u : Pt 2 → ℝ) (z : Pt 2) : 0 ≤ scoreFace u z := by
  rw [scoreFace_eq]
  refine score4_sign_nonneg _ (fun _ => 1) (fun _ => one_pos) ?_
  simp only [Fin.sum_univ_four, faceIncr, Matrix.cons_val]
  ring

/-- `-Σ_k s_k s_{k+1} = 4` for the list of (5.1) when (5.1) holds. -/
theorem scoreSite_of_alt (u : Pt 2 → ℝ) (x : Pt 2) (h : AltSite u x) : scoreSite u x = 4 := by
  rw [scoreSite_eq]
  exact score4_sign_of_alt _ h.1 h.2.1 h.2.2

/-- `-Σ_k s_k s_{k+1} = 4` for the list of (5.2) when (5.2) holds. -/
theorem scoreFace_of_alt (u : Pt 2 → ℝ) (z : Pt 2) (h : AltFace u z) : scoreFace u z = 4 := by
  rw [scoreFace_eq]
  exact score4_sign_of_alt _ h.1 h.2.1 h.2.2

namespace SignsAux

/-- The term `-s_k s_{k+1}` of the list around the face `z + [0, 1]²` at the corner `(z, l)`: minus
the product of the signs of the increments into and out of the vertex `l` of the face. -/
private def corner (u : Pt 2 → ℝ) (p : Pt 2 × Fin 4) : ℝ :=
  -(Real.sign (faceIncr u p.1 (p.2 - 1)) * Real.sign (faceIncr u p.1 p.2))

private lemma corner_le_one (u : Pt 2 → ℝ) (p : Pt 2 × Fin 4) : corner u p ≤ 1 := by
  unfold corner
  rcases Real.sign_apply_eq (faceIncr u p.1 (p.2 - 1)) with h | h | h <;>
    rcases Real.sign_apply_eq (faceIncr u p.1 p.2) with h' | h' | h' <;>
    rw [h, h'] <;> norm_num

/-- The terms of the list around a face, grouped by the corners of the face. -/
private lemma scoreFace_eq_sum (u : Pt 2 → ℝ) (z : Pt 2) :
    scoreFace u z = ∑ l, corner u (z, l) := by
  have h0 : (0 : Fin 4) - 1 = 3 := by decide
  have h1 : (1 : Fin 4) - 1 = 0 := by decide
  have h2 : (2 : Fin 4) - 1 = 1 := by decide
  have h3 : (3 : Fin 4) - 1 = 2 := by decide
  rw [scoreFace_eq]
  simp only [score4, corner, Fin.sum_univ_four, h0, h1, h2, h3]
  ring

/-- The terms of the list at a site `x`, grouped by the four corners with vertex `x` (the corner
`(x - soff l, l)`): each is the negative of the term of the list around the face at that corner,
since one of the two increments is reversed. -/
private lemma scoreSite_eq_sum (u : Pt 2 → ℝ) (x : Pt 2) :
    scoreSite u x = ∑ l, -corner u (x - Homogenization.PlanarCount.soff l, l) := by
  have h0 : (0 : Fin 4) - 1 = 3 := by decide
  have h1 : (1 : Fin 4) - 1 = 0 := by decide
  have h2 : (2 : Fin 4) - 1 = 1 := by decide
  have h3 : (3 : Fin 4) - 1 = 2 := by decide
  -- the four faces at `x`
  have z0 : x - Homogenization.PlanarCount.soff 0 = x := by simp [Homogenization.PlanarCount.soff]
  have z1 : x - Homogenization.PlanarCount.soff 1 = x - e₁ := by simp [Homogenization.PlanarCount.soff]
  have z2 : x - Homogenization.PlanarCount.soff 2 = x - e₁ - e₂ := by simp [Homogenization.PlanarCount.soff, sub_sub]
  have z3 : x - Homogenization.PlanarCount.soff 3 = x - e₂ := by simp [Homogenization.PlanarCount.soff]
  -- their vertices
  have a1 : x - e₁ + e₁ = x := by abel
  have a2 : x - e₁ - e₂ + e₁ = x - e₂ := by abel
  have a3 : x - e₂ + e₂ = x := by abel
  have a4 : x - e₁ - e₂ + e₂ = x - e₁ := by abel
  have a5 : x - e₂ + e₁ + e₂ = x + e₁ := by abel
  have a6 : x - e₂ + e₁ = x + e₁ - e₂ := by abel
  -- the increments with reversed orientation
  have rev : ∀ y : Pt 2, Real.sign (u x - u y) = -Real.sign (u y - u x) := fun y => by
    rw [← neg_sub, Real.sign_neg]
  rw [scoreSite_eq]
  simp only [score4, corner, Fin.sum_univ_four, h0, h1, h2, h3, z0, z1, z2, z3, faceIncr,
    siteDiff, Matrix.cons_val, a1, a2, a3, a4, a5, rev]
  ring

private lemma card_interiorSites (n : ℕ) : (interiorSites n).card = (n - 1) ^ 2 := by
  simp only [interiorSites, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  congr 1
  omega

private lemma card_faces (n : ℕ) : (faces n).card = n ^ 2 := by
  simp only [faces, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  congr 1
  omega

/-- A face with a vertex at an interior site of `Γ_n` is a face of `Γ_n`. -/
private lemma sub_soff_mem_faces {n : ℕ} {x : Pt 2} (hx : x ∈ interiorSites n) (l : Fin 4) :
    x - Homogenization.PlanarCount.soff l ∈ faces n := by
  simp only [interiorSites, faces, Fintype.mem_piFinset, Finset.mem_Icc, Pi.sub_apply] at hx ⊢
  intro i
  have h1 := Homogenization.PlanarCount.soff_bounds l i
  have h2 := hx i
  omega

end SignsAux

/-- The sum of `-Σ_k s_k s_{k+1}` over the interior sites and the faces of `Γ_n` is at most the
number `4n² - 4(n - 1)² = 8n - 4` of corners at the sites of the boundary of `Γ_n`. -/
theorem score_sum_le (n : ℕ) (hn : 1 ≤ n) (u : Pt 2 → ℝ) :
    ∑ x ∈ interiorSites n, scoreSite u x + ∑ z ∈ faces n, scoreFace u z ≤ 8 * (n : ℝ) - 4 := by
  classical
  -- all corners `C`, and the corners `J` whose vertex is an interior site
  set C : Finset (Pt 2 × Fin 4) := faces n ×ˢ univ with hC
  set φ : Pt 2 × Fin 4 → Pt 2 × Fin 4 := fun q => (q.1 - Homogenization.PlanarCount.soff q.2, q.2) with hφ
  set J : Finset (Pt 2 × Fin 4) := (interiorSites n ×ˢ univ).image φ with hJ
  have hinj : Function.Injective φ := by
    rintro ⟨x, l⟩ ⟨y, m⟩ h
    simp only [hφ, Prod.mk.injEq] at h ⊢
    obtain ⟨h1, rfl⟩ := h
    exact ⟨sub_left_inj.1 h1, rfl⟩
  have hJC : J ⊆ C := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hp
    exact mem_product.2 ⟨sub_soff_mem_faces (mem_product.1 hq).1 q.2, mem_univ _⟩
  -- group by corners
  have hF : ∑ z ∈ faces n, scoreFace u z = ∑ p ∈ C, corner u p := by
    rw [hC, sum_product]
    exact sum_congr rfl fun z _ => scoreFace_eq_sum u z
  have hI : ∑ x ∈ interiorSites n, scoreSite u x = -∑ p ∈ J, corner u p := by
    rw [hJ, sum_image hinj.injOn, sum_product, ← sum_neg_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [scoreSite_eq_sum, sum_neg_distrib]
  -- the terms at the corners in `J` cancel; each other corner contributes at most `1`
  have hsplit := sum_sdiff (f := corner u) hJC
  have hbd : ∑ p ∈ C \ J, corner u p ≤ ((C \ J).card : ℝ) := by
    have := sum_le_card_nsmul (C \ J) (corner u) 1 fun p _ => corner_le_one u p
    rwa [nsmul_one] at this
  have hcard : ((C \ J).card : ℝ) = 8 * (n : ℝ) - 4 := by
    have hCc : C.card = n ^ 2 * 4 := by
      rw [hC, card_product, card_faces, card_univ, Fintype.card_fin]
    have hJc : J.card = (n - 1) ^ 2 * 4 := by
      rw [hJ, card_image_of_injective _ hinj, card_product, card_interiorSites, card_univ,
        Fintype.card_fin]
    rw [card_sdiff_of_subset hJC, Nat.cast_sub (card_le_card hJC), hCc, hJc]
    push_cast [Nat.cast_sub hn]
    ring
  linarith

open Classical in
/-- **Lemma 5.1**, first statement. -/
theorem lemma_5_1_count (n : ℕ) (hn : 1 ≤ n) (c : Pt 2 → Fin 2 → ℝ) (hc : ∀ x j, 0 < c x j)
    (u : Pt 2 → ℝ) (hu : ∀ x ∈ interiorSites n, condLap c u x = 0) :
    ((interiorSites n).filter (AltSite u)).card + ((faces n).filter (AltFace u)).card ≤ 2 * n - 1 := by
  -- each site with (5.1) and each face with (5.2) contributes `4`, every other one at least `0`
  have hsite : (4 : ℝ) * ((interiorSites n).filter (AltSite u)).card ≤
      ∑ x ∈ interiorSites n, scoreSite u x :=
    calc (4 : ℝ) * ((interiorSites n).filter (AltSite u)).card
        = ∑ x ∈ (interiorSites n).filter (AltSite u), scoreSite u x := by
          rw [sum_congr rfl fun x hx => scoreSite_of_alt u x (mem_filter.1 hx).2, sum_const,
            nsmul_eq_mul, mul_comm]
      _ ≤ ∑ x ∈ interiorSites n, scoreSite u x :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            fun x hx _ => scoreSite_nonneg c hc u x (hu x hx)
  have hface : (4 : ℝ) * ((faces n).filter (AltFace u)).card ≤ ∑ z ∈ faces n, scoreFace u z :=
    calc (4 : ℝ) * ((faces n).filter (AltFace u)).card
        = ∑ z ∈ (faces n).filter (AltFace u), scoreFace u z := by
          rw [sum_congr rfl fun z hz => scoreFace_of_alt u z (mem_filter.1 hz).2, sum_const,
            nsmul_eq_mul, mul_comm]
      _ ≤ ∑ z ∈ faces n, scoreFace u z :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun z _ _ => scoreFace_nonneg u z
  have hsum := score_sum_le n hn u
  -- `4 (#sites + #faces) ≤ 8n - 4`
  have h : (((interiorSites n).filter (AltSite u)).card +
      ((faces n).filter (AltFace u)).card : ℝ) ≤ ((2 * n - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * n)]
    push_cast
    linarith
  exact_mod_cast h

namespace SignsAux

private lemma measurableSet_altSite : MeasurableSet {v : Pt 2 → ℝ | AltSite v 0} := by
  have hev : ∀ y : Pt 2, Measurable fun v : Pt 2 → ℝ => v y := fun y => measurable_pi_apply y
  simp only [AltSite, Set.setOf_and]
  refine (measurableSet_lt ?_ measurable_const).inter
    ((measurableSet_lt ?_ measurable_const).inter (measurableSet_lt ?_ measurable_const)) <;>
  exact ((hev _).sub (hev _)).mul ((hev _).sub (hev _))

private lemma measurableSet_altFace : MeasurableSet {v : Pt 2 → ℝ | AltFace v 0} := by
  have hev : ∀ y : Pt 2, Measurable fun v : Pt 2 → ℝ => v y := fun y => measurable_pi_apply y
  simp only [AltFace, Set.setOf_and]
  refine (measurableSet_lt ?_ measurable_const).inter
    ((measurableSet_lt ?_ measurable_const).inter (measurableSet_lt ?_ measurable_const)) <;>
  exact ((hev _).sub (hev _)).mul ((hev _).sub (hev _))

/-- (5.1) depends only on the increments. -/
private lemma altSite_incr (v : Pt 2 → ℝ) (x : Pt 2) :
    AltSite (fun y => v (y + x) - v x) 0 ↔ AltSite v x := by
  simp only [AltSite, zero_add, zero_sub, sub_sub_sub_cancel_right]
  rw [add_comm e₁ x, add_comm e₂ x, ← sub_eq_neg_add, ← sub_eq_neg_add]

/-- (5.2) depends only on the increments. -/
private lemma altFace_incr (v : Pt 2 → ℝ) (z : Pt 2) :
    AltFace (fun y => v (y + z) - v z) 0 ↔ AltFace v z := by
  simp only [AltFace, zero_add, sub_sub_sub_cancel_right]
  rw [add_comm e₁ z, add_comm e₂ z, add_comm (e₁ + e₂) z, ← add_assoc]

end SignsAux

/-- **Lemma 5.1**, second statement. -/
theorem lemma_5_1_stationary {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (u : Ω → Pt 2 → ℝ) (hmeas : ∀ x, Measurable fun ω => u ω x)
    (hinc : ∀ z : Pt 2,
      P.map (fun ω x => u ω (x + z) - u ω z) = P.map (fun ω x => u ω x - u ω 0))
    (hharm : ∀ᵐ ω ∂P, ∃ c : Pt 2 → Fin 2 → ℝ, (∀ x j, 0 < c x j) ∧ CHarmonic c (u ω)) :
    ∀ᵐ ω ∂P, (∀ x, ¬ AltSite (u ω) x) ∧ ∀ z, ¬ AltFace (u ω) z := by
  classical
  have hincm : ∀ z : Pt 2, Measurable fun ω (x : Pt 2) => u ω (x + z) - u ω z := fun z =>
    measurable_pi_lambda _ fun x => (hmeas _).sub (hmeas _)
  have hinc0m : Measurable fun ω (x : Pt 2) => u ω x - u ω 0 :=
    measurable_pi_lambda _ fun x => (hmeas _).sub (hmeas _)
  -- (5.1) at `x` and (5.2) at `z` are events of the increments seen from `x` and from `z`
  have hAx : ∀ x, {ω | AltSite (u ω) x} =
      (fun ω (y : Pt 2) => u ω (y + x) - u ω x) ⁻¹' {v | AltSite v 0} := fun x =>
    Set.ext fun ω => (altSite_incr (u ω) x).symm
  have hFz : ∀ z, {ω | AltFace (u ω) z} =
      (fun ω (y : Pt 2) => u ω (y + z) - u ω z) ⁻¹' {v | AltFace v 0} := fun z =>
    Set.ext fun ω => (altFace_incr (u ω) z).symm
  have hAm : ∀ x, MeasurableSet {ω | AltSite (u ω) x} := fun x => by
    rw [hAx]; exact hincm x measurableSet_altSite
  have hFm : ∀ z, MeasurableSet {ω | AltFace (u ω) z} := fun z => by
    rw [hFz]; exact hincm z measurableSet_altFace
  -- by stationarity, every site satisfies (5.1) with the same probability, and every face (5.2)
  have hPA : ∀ x, P {ω | AltSite (u ω) x} = P {ω | AltSite (u ω) 0} := by
    intro x
    have h0 : {ω | AltSite (u ω) 0} =
        (fun ω (y : Pt 2) => u ω y - u ω 0) ⁻¹' {v | AltSite v 0} := by
      simpa only [add_zero] using hAx 0
    rw [hAx x, h0, ← Measure.map_apply (hincm x) measurableSet_altSite, hinc x,
      Measure.map_apply hinc0m measurableSet_altSite]
  have hPF : ∀ z, P {ω | AltFace (u ω) z} = P {ω | AltFace (u ω) 0} := by
    intro z
    have h0 : {ω | AltFace (u ω) 0} =
        (fun ω (y : Pt 2) => u ω y - u ω 0) ⁻¹' {v | AltFace v 0} := by
      simpa only [add_zero] using hFz 0
    rw [hFz z, h0, ← Measure.map_apply (hincm z) measurableSet_altFace, hinc z,
      Measure.map_apply hinc0m measurableSet_altFace]
  set p := P.real {ω | AltSite (u ω) 0} with hp
  set q := P.real {ω | AltFace (u ω) 0} with hq
  -- taking expectations in the first statement
  have hbound : ∀ n : ℕ, 1 ≤ n → ((n : ℝ) - 1) ^ 2 * p + (n : ℝ) ^ 2 * q ≤ 2 * n - 1 := by
    intro n hn
    have hae : ∀ᵐ ω ∂P, (∑ x ∈ interiorSites n, {ω | AltSite (u ω) x}.indicator (1 : Ω → ℝ) ω +
        ∑ z ∈ faces n, {ω | AltFace (u ω) z}.indicator (1 : Ω → ℝ) ω) ≤ 2 * n - 1 := by
      filter_upwards [hharm] with ω ⟨c, hc, hh⟩
      have := lemma_5_1_count n hn c hc (u ω) (fun x _ => hh x)
      simp only [Set.indicator_apply, Set.mem_setOf_eq, Pi.one_apply, sum_boole]
      have h2 : ((2 * n - 1 : ℕ) : ℝ) = 2 * n - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * n)]; push_cast; ring
      rw [← h2]; exact_mod_cast this
    have hiA : ∀ x, Integrable ({ω | AltSite (u ω) x}.indicator (1 : Ω → ℝ)) P :=
      fun x => (integrable_const (1 : ℝ)).indicator (hAm x)
    have hiF : ∀ z, Integrable ({ω | AltFace (u ω) z}.indicator (1 : Ω → ℝ)) P :=
      fun z => (integrable_const (1 : ℝ)).indicator (hFm z)
    have hSA : Integrable
        (fun ω => ∑ x ∈ interiorSites n, {ω | AltSite (u ω) x}.indicator (1 : Ω → ℝ) ω) P :=
      integrable_finsetSum _ fun x _ => hiA x
    have hSF : Integrable
        (fun ω => ∑ z ∈ faces n, {ω | AltFace (u ω) z}.indicator (1 : Ω → ℝ) ω) P :=
      integrable_finsetSum _ fun z _ => hiF z
    have hint := integral_mono_ae (hSA.add hSF) (integrable_const _) hae
    simp only [Pi.add_apply] at hint
    rw [integral_add hSA hSF, integral_finsetSum _ fun x _ => hiA x,
      integral_finsetSum _ fun z _ => hiF z] at hint
    have eA : ∀ x, P.real {ω | AltSite (u ω) x} = p := fun x => by
      simp only [hp, measureReal_def, hPA x]
    have eF : ∀ z, P.real {ω | AltFace (u ω) z} = q := fun z => by
      simp only [hq, measureReal_def, hPF z]
    simp only [integral_indicator_one (hAm _), integral_indicator_one (hFm _), integral_const,
      probReal_univ, one_smul, eA, eF, sum_const, nsmul_eq_mul, card_interiorSites,
      card_faces] at hint
    push_cast [Nat.cast_sub hn] at hint
    exact hint
  -- dividing by `n²` and letting `n → ∞`, both probabilities vanish
  have hp0 : 0 ≤ p := measureReal_nonneg
  have hq0 : 0 ≤ q := measureReal_nonneg
  have hpz : p = 0 := by
    refine Homogenization.PlanarCount.nat_sq_bound hp0 fun m hm => ?_
    have := hbound (m + 1) (by omega)
    push_cast at this
    nlinarith
  have hqz : q = 0 := by
    refine Homogenization.PlanarCount.nat_sq_bound hq0 fun m hm => ?_
    have := hbound m hm
    nlinarith
  have hA0 : P {ω | AltSite (u ω) 0} = 0 := (measureReal_eq_zero_iff).1 hpz
  have hF0 : P {ω | AltFace (u ω) 0} = 0 := (measureReal_eq_zero_iff).1 hqz
  -- there are countably many sites and faces
  refine (ae_all_iff.2 fun x => ?_).and (ae_all_iff.2 fun z => ?_)
  · rw [ae_iff]; simp only [not_not]; rw [hPA x]; exact hA0
  · rw [ae_iff]; simp only [not_not]; rw [hPF z]; exact hF0

end StationaryHarmonic.Lattice
