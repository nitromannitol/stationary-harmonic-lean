import StationaryHarmonic.Lattice.Defs

/-!
# Formalization, second extension: basic vocabulary

Helpers for `theorem_1_5_fails_nonplanar` (`Lattice/Nonplanar.lean`): the pairing `n · x`, the
determinant of two vectors of `ℤ²`, primitive vectors, and the step set `T = cayleySteps S`
(symmetric, without `0`, generating `ℤ²` when `S` does).
-/

noncomputable section

open Finset

namespace StationaryHarmonic.Lattice.NonplanarAux

/-- The pairing `n · x = n₀x₀ + n₁x₁` of a covector `n` with `x ∈ ℤ²`. -/
def dot (n x : Pt 2) : ℤ := n 0 * x 0 + n 1 * x 1

/-- The determinant `det(a, b) = a₀b₁ − a₁b₀`. -/
def det2 (a b : Pt 2) : ℤ := a 0 * b 1 - a 1 * b 0

/-- `v` is primitive: its coordinates are coprime. -/
def Prim (v : Pt 2) : Prop := Int.gcd (v 0) (v 1) = 1

@[simp] lemma dot_add (n x y : Pt 2) : dot n (x + y) = dot n x + dot n y := by
  simp only [dot, Pi.add_apply]; ring

@[simp] lemma dot_sub (n x y : Pt 2) : dot n (x - y) = dot n x - dot n y := by
  simp only [dot, Pi.sub_apply]; ring

@[simp] lemma dot_neg (n x : Pt 2) : dot n (-x) = - dot n x := by
  simp only [dot, Pi.neg_apply]; ring

@[simp] lemma dot_smul (n x : Pt 2) (a : ℤ) : dot n (a • x) = a * dot n x := by
  simp only [dot, Pi.smul_apply, smul_eq_mul]; ring

@[simp] lemma dot_zero (n : Pt 2) : dot n 0 = 0 := by simp [dot]

lemma dot_add_left (n n' x : Pt 2) : dot (n + n') x = dot n x + dot n' x := by
  simp only [dot, Pi.add_apply]; ring

lemma dot_smul_left (n x : Pt 2) (a : ℤ) : dot (a • n) x = a * dot n x := by
  simp only [dot, Pi.smul_apply, smul_eq_mul]; ring

lemma dot_neg_left (n x : Pt 2) : dot (-n) x = - dot n x := by
  simp only [dot, Pi.neg_apply]; ring

lemma det2_self (a : Pt 2) : det2 a a = 0 := by simp only [det2]; ring

lemma det2_comm (a b : Pt 2) : det2 b a = - det2 a b := by simp only [det2]; ring

@[simp] lemma det2_add_right (a b c : Pt 2) : det2 a (b + c) = det2 a b + det2 a c := by
  simp only [det2, Pi.add_apply]; ring

@[simp] lemma det2_sub_right (a b c : Pt 2) : det2 a (b - c) = det2 a b - det2 a c := by
  simp only [det2, Pi.sub_apply]; ring

@[simp] lemma det2_smul_right (a b : Pt 2) (t : ℤ) : det2 a (t • b) = t * det2 a b := by
  simp only [det2, Pi.smul_apply, smul_eq_mul]; ring

lemma pt2_ext {x y : Pt 2} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  funext i; fin_cases i <;> assumption

/-! ### The step set `T = cayleySteps S` -/

lemma mem_cayleySteps {S : Finset (Pt 2)} {v : Pt 2} :
    v ∈ cayleySteps S ↔ v ≠ 0 ∧ (v ∈ S ∨ -v ∈ S) := by
  unfold cayleySteps
  simp only [mem_erase, mem_union, mem_image]
  constructor
  · rintro ⟨h0, h | ⟨w, hw, rfl⟩⟩
    · exact ⟨h0, Or.inl h⟩
    · exact ⟨h0, Or.inr (by simpa using hw)⟩
  · rintro ⟨h0, h | h⟩
    · exact ⟨h0, Or.inl h⟩
    · exact ⟨h0, Or.inr ⟨-v, h, by simp⟩⟩

lemma neg_mem_cayleySteps {S : Finset (Pt 2)} {v : Pt 2} (hv : v ∈ cayleySteps S) :
    -v ∈ cayleySteps S := by
  rw [mem_cayleySteps] at hv ⊢
  exact ⟨neg_ne_zero.2 hv.1, by simpa [or_comm] using hv.2⟩

lemma zero_not_mem_cayleySteps (S : Finset (Pt 2)) : (0 : Pt 2) ∉ cayleySteps S := by
  rw [mem_cayleySteps]; simp

lemma cayleyGraph_adj {S : Finset (Pt 2)} {x y : Pt 2} :
    (cayleyGraph S).Adj x y ↔ y - x ∈ cayleySteps S := by
  unfold cayleyGraph
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · simpa using neg_mem_cayleySteps h
  · intro h
    refine ⟨fun hxy => zero_not_mem_cayleySteps S (by simpa [hxy] using h), Or.inl h⟩

lemma closure_cayleySteps {S : Finset (Pt 2)}
    (hgen : AddSubgroup.closure (S : Set (Pt 2)) = ⊤) :
    AddSubgroup.closure (cayleySteps S : Set (Pt 2)) = ⊤ := by
  rw [eq_top_iff, ← hgen, AddSubgroup.closure_le]
  intro v hv
  by_cases h0 : v = 0
  · rw [h0]; exact zero_mem _
  · exact AddSubgroup.subset_closure (mem_cayleySteps.2 ⟨h0, Or.inl hv⟩)

end StationaryHarmonic.Lattice.NonplanarAux
