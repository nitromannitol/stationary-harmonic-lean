import StationaryHarmonic.Lattice.Nonplanar.Basic

/-!
# Formalization, second extension: the square and triangular lattices are planar

If every step of `Cay(ℤ², S)` is one of
`±p, ±q, ±(q − p)` with `det(p, q) = ±1` (a subgraph of the triangular lattice in the basis
`p, q`), the straight-line drawing `x ↦ x ∈ ℝ²` is a plane embedding (it is the drawing
`x = αp + βq ↦ (α, β)` of the triangular lattice composed with a linear map): two segments
`[P, P + e]`, `[P', P' + e']` with `e, e' ∈ {±p, ±q, ±(q − p)}` meet only at common endpoints,
by Cramer's rule, as any two non-parallel steps have determinant `±1`.

| Lean | Statement |
| --- | --- |
| `planar_of_tri` | the square and triangular lattices have straight-line drawings |
-/

noncomputable section

open Finset

namespace StationaryHarmonic.Lattice.NonplanarAux

namespace EmbedAux

/-- The steps of the triangular lattice in the basis `p, q`. -/
def InE (p q e : Pt 2) : Prop := e = p ∨ e = -p ∨ e = q ∨ e = -q ∨ e = q - p ∨ e = p - q

lemma det2_neg_left (a b : Pt 2) : det2 (-a) b = - det2 a b := by
  simp only [det2, Pi.neg_apply]; ring

lemma det2_neg_right (a b : Pt 2) : det2 a (-b) = - det2 a b := by
  simp only [det2, Pi.neg_apply]; ring

lemma det2_sub_left (a b c : Pt 2) : det2 (a - b) c = det2 a c - det2 b c := by
  simp only [det2, Pi.sub_apply]; ring

/-- Two steps are parallel or have determinant `±1`. -/
lemma InE.det {p q e e' : Pt 2} (hpq : det2 p q = 1 ∨ det2 p q = -1) (he : InE p q e)
    (he' : InE p q e') : (e' = e ∨ e' = -e) ∨ (det2 e e' = 1 ∨ det2 e e' = -1) := by
  have hqp : det2 q p = - det2 p q := det2_comm p q
  have hpp := det2_self p
  have hqq := det2_self q
  rcases he with h | h | h | h | h | h <;>
    rcases he' with h' | h' | h' | h' | h' | h' <;> rw [h, h'] <;>
    first
    | (left; left; rfl)
    | (left; right; simp; done)
    | (left; right; abel; done)
    | (right; (try simp only [det2_neg_left, det2_neg_right, det2_sub_left, det2_sub_right, hqp,
        hpp, hqq]); rcases hpq with h | h <;> rw [h] <;> norm_num)

/-- Every step has a partner of determinant `±1`. -/
lemma InE.partner {p q e : Pt 2} (hpq : det2 p q = 1 ∨ det2 p q = -1) (he : InE p q e) :
    ∃ e' : Pt 2, det2 e e' = 1 ∨ det2 e e' = -1 := by
  have hqp : det2 q p = - det2 p q := det2_comm p q
  have hpp := det2_self p
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨q, hpq⟩
  · exact ⟨q, by rw [det2_neg_left]; rcases hpq with h | h <;> rw [h] <;> norm_num⟩
  · exact ⟨p, by rw [hqp]; rcases hpq with h | h <;> rw [h] <;> norm_num⟩
  · exact ⟨p, by rw [det2_neg_left, hqp]; rcases hpq with h | h <;> rw [h] <;> norm_num⟩
  · exact ⟨p, by rw [det2_sub_left, hqp, hpp]; rcases hpq with h | h <;> rw [h] <;> norm_num⟩
  · exact ⟨p, by rw [det2_sub_left, hqp, hpp]; rcases hpq with h | h <;> rw [h] <;> norm_num⟩

/-- A lattice point as a point of the plane. -/
def toR (x : Pt 2) : Plane := fun i => (x i : ℝ)

lemma toR_add (x y : Pt 2) : toR (x + y) = toR x + toR y := by
  funext i; simp [toR]

lemma toR_sub (x y : Pt 2) : toR (x - y) = toR x - toR y := by
  funext i; simp [toR]

lemma toR_injective : Function.Injective toR := by
  intro x y h
  funext i
  have := congrFun h i
  simp only [toR] at this
  exact_mod_cast this

lemma int_unit {r : ℝ} {k : ℤ} (hk : r = k) (h0 : 0 ≤ r) (h1 : r ≤ 1) : r = 0 ∨ r = 1 := by
  subst hk
  have a : (0 : ℤ) ≤ k := by exact_mod_cast h0
  have b : k ≤ 1 := by exact_mod_cast h1
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;> simp

/-- Cramer's rule: `λ det(e, e') = det(Δ, e')` for `λe − μe' = Δ`. -/
lemma cramer {l m : ℝ} {e e' D : Pt 2} (h0 : l * e 0 - m * e' 0 = D 0)
    (h1 : l * e 1 - m * e' 1 = D 1) :
    l * (det2 e e' : ℝ) = (det2 D e' : ℝ) ∧ m * (det2 e e' : ℝ) = (det2 D e : ℝ) := by
  simp only [det2, Int.cast_sub, Int.cast_mul]
  constructor <;> rw [← h0, ← h1] <;> ring

lemma of_mul_unit {t : ℝ} {D j : ℤ} (hD : D = 1 ∨ D = -1) (h : t * (D : ℝ) = (j : ℝ)) :
    ∃ k : ℤ, t = k := by
  rcases hD with rfl | rfl
  · exact ⟨j, by simpa using h⟩
  · exact ⟨-j, by push_cast at h ⊢; linarith⟩

lemma pt_eq_of {P P' : Pt 2} (h0 : (P' 0 : ℝ) = P 0) (h1 : (P' 1 : ℝ) = P 1) : P' = P :=
  pt2_ext (by exact_mod_cast h0) (by exact_mod_cast h1)

/-- **Two steps of the triangular lattice meet only at common endpoints**: if
`P + λe = P' + μe'` with `λ, μ ∈ [0, 1]`, then `λ, μ ∈ {0, 1}`, or the two segments are the same
edge. -/
lemma seg_meet {p q e e' P P' : Pt 2} (hpq : det2 p q = 1 ∨ det2 p q = -1) (he : InE p q e)
    (he' : InE p q e') {l m : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (h : toR P + l • toR e = toR P' + m • toR e') :
    ((l = 0 ∨ l = 1) ∧ (m = 0 ∨ m = 1)) ∨ (P' = P ∧ e' = e) ∨ (P' = P + e ∧ e' = -e) := by
  have c0 := congrFun h 0
  have c1 := congrFun h 1
  simp only [toR, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at c0 c1
  have h0 : l * e 0 - m * e' 0 = ((P' - P) 0 : ℤ) := by
    simp only [Pi.sub_apply, Int.cast_sub]; linarith
  have h1 : l * e 1 - m * e' 1 = ((P' - P) 1 : ℤ) := by
    simp only [Pi.sub_apply, Int.cast_sub]; linarith
  rcases InE.det hpq he he' with (hee | hee) | hD
  · -- parallel, same direction: `λ − μ ∈ ℤ`
    rw [hee] at h0 h1 ⊢
    obtain ⟨e₂, hD⟩ := InE.partner hpq he
    have a0 : (l - m) * e 0 - 0 * e₂ 0 = ((P' - P) 0 : ℤ) := by linarith
    have a1 : (l - m) * e 1 - 0 * e₂ 1 = ((P' - P) 1 : ℤ) := by linarith
    obtain ⟨k, hk⟩ := of_mul_unit hD (cramer a0 a1).1
    have b1 : (-1 : ℤ) ≤ k := by exact_mod_cast (show (-1 : ℝ) ≤ k by linarith)
    have b2 : k ≤ 1 := by exact_mod_cast (show (k : ℝ) ≤ 1 by linarith)
    rcases (show k = -1 ∨ k = 0 ∨ k = 1 by omega) with rfl | rfl | rfl
    · left; push_cast at hk; constructor <;> [left; right] <;> linarith
    · right; left
      push_cast at hk
      have hlm : l = m := by linarith
      rw [hlm] at h0 h1
      simp only [Pi.sub_apply, Int.cast_sub] at h0 h1
      exact ⟨pt_eq_of (by linarith) (by linarith), rfl⟩
    · left; push_cast at hk; constructor <;> [right; left] <;> linarith
  · -- parallel, opposite directions: `λ + μ ∈ ℤ`
    rw [hee] at h0 h1 ⊢
    obtain ⟨e₂, hD⟩ := InE.partner hpq he
    simp only [Pi.neg_apply, Int.cast_neg] at h0 h1
    have a0 : (l + m) * e 0 - 0 * e₂ 0 = ((P' - P) 0 : ℤ) := by linarith
    have a1 : (l + m) * e 1 - 0 * e₂ 1 = ((P' - P) 1 : ℤ) := by linarith
    obtain ⟨k, hk⟩ := of_mul_unit hD (cramer a0 a1).1
    have b1 : (0 : ℤ) ≤ k := by exact_mod_cast (show (0 : ℝ) ≤ k by linarith)
    have b2 : k ≤ 2 := by exact_mod_cast (show (k : ℝ) ≤ 2 by linarith)
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
    · left; push_cast at hk; constructor <;> left <;> linarith
    · right; right
      push_cast at hk
      simp only [Pi.sub_apply, Int.cast_sub] at h0 h1
      refine ⟨pt_eq_of ?_ ?_, rfl⟩
      · simp only [Pi.add_apply, Int.cast_add]; linear_combination -h0 + ((e 0 : ℤ) : ℝ) * hk
      · simp only [Pi.add_apply, Int.cast_add]; linear_combination -h1 + ((e 1 : ℤ) : ℝ) * hk
    · left; push_cast at hk; constructor <;> right <;> linarith
  · -- not parallel: Cramer
    obtain ⟨cl, cm⟩ := cramer h0 h1
    obtain ⟨k, hk⟩ := of_mul_unit hD cl
    obtain ⟨k', hk'⟩ := of_mul_unit hD cm
    left
    exact ⟨int_unit hk hl0 hl1, int_unit hk' hm0 hm1⟩

lemma mem_seg {x y : Pt 2} {z : Plane} (hz : z ∈ Set.range (Path.segment (toR x) (toR y))) :
    ∃ l : ℝ, 0 ≤ l ∧ l ≤ 1 ∧ z = toR x + l • toR (y - x) := by
  rw [Path.range_segment, segment_eq_image'] at hz
  obtain ⟨l, ⟨h0, h1⟩, rfl⟩ := hz
  exact ⟨l, h0, h1, by rw [toR_sub]⟩

lemma seg_end {x y : Pt 2} {l : ℝ} (hl : l = 0 ∨ l = 1) :
    toR x + l • toR (y - x) = toR x ∨ toR x + l • toR (y - x) = toR y := by
  rcases hl with rfl | rfl
  · left; simp
  · right; rw [one_smul, ← toR_add, add_sub_cancel]

end EmbedAux

open EmbedAux in
/-- **Subgraphs of the triangular lattice are planar.** -/
theorem planar_of_tri (S : Finset (Pt 2)) (p q : Pt 2) (hpq : det2 p q = 1 ∨ det2 p q = -1)
    (hT : ∀ v ∈ cayleySteps S, v = p ∨ v = -p ∨ v = q ∨ v = -q ∨ v = q - p ∨ v = p - q) :
    Planar (cayleyGraph S) := by
  have hE : ∀ {x y}, (cayleyGraph S).Adj x y → InE p q (y - x) := fun h =>
    hT _ (cayleyGraph_adj.1 h)
  refine ⟨{
    pos := toR
    pos_injective := toR_injective
    edge := @fun x y _ => Path.segment (toR x) (toR y)
    edge_injective := ?_
    edge_symm := ?_
    vertex_on_edge := ?_
    edge_inter := ?_ }⟩
  · intro x y h
    exact Path.segment_injective_of_ne (fun e => h.ne (toR_injective e))
  · intro x y _
    simp only [Path.range_segment, segment_symm]
  · intro x y h z hz
    obtain ⟨l, h0, h1, hl⟩ := mem_seg hz
    have hm := seg_meet (P := x) (P' := z) hpq (hE h) (hE h) h0 h1 le_rfl zero_le_one
      (by rw [zero_smul, add_zero, hl])
    rcases hm with ⟨hl', -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
    · rcases seg_end (y := y) hl' with e | e
      · left; exact toR_injective (hl.trans e)
      · right; exact toR_injective (hl.trans e)
    · left; rfl
    · right; abel
  · intro x y u v h k hne w ⟨hw1, hw2⟩
    obtain ⟨l, h0, h1, hl⟩ := mem_seg hw1
    obtain ⟨m, h2, h3, hm⟩ := mem_seg hw2
    rcases seg_meet (P := x) (P' := u) hpq (hE h) (hE k) h0 h1 h2 h3 (hl.symm.trans hm) with
      ⟨hl', hm'⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
    · refine ⟨?_, ?_⟩
      · rcases seg_end (y := y) hl' with e | e
        · exact Or.inl (hl.trans e)
        · exact Or.inr (hl.trans e)
      · rcases seg_end (y := v) hm' with e | e
        · exact Or.inl (hm.trans e)
        · exact Or.inr (hm.trans e)
    · exfalso; apply hne; left
      refine ⟨hu.symm, ?_⟩
      have := congrArg (· + u) hv
      simp only [sub_add_cancel] at this
      rw [this, hu]; abel
    · exfalso; apply hne; right
      have hu' : u = y := by rw [hu]; abel
      refine ⟨?_, hu'.symm⟩
      have := congrArg (· + u) hv
      simp only [sub_add_cancel] at this
      rw [this, hu']; abel

end StationaryHarmonic.Lattice.NonplanarAux
