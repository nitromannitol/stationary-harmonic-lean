import StationaryHarmonic.LSA.Defs
import StationaryHarmonic.PolyDeg

/-!
# Sign changes of a polynomial along a line

The numbers in this file (Section 4, Step 4) are those of the text this proof was first written from, not of the paper.

Proof, last step of "Stationarity and crossings" (Section 4, Step 4). The restriction of a
polynomial function `J : ℤ^d → ℝ` of degree at most `D` to a line in direction `e_j` agrees at the
integers with a real polynomial of degree at most `D`. A strict sign change between `t` and `t + 1`
gives a root in the open interval `(t, t + 1)` (intermediate value theorem); these intervals are
disjoint, and a nonzero real polynomial of degree at most `D` has at most `D` roots.
-/

noncomputable section

open Finset

namespace StationaryHarmonic.LSA

variable {d : ℕ}

namespace Roots

open Polynomial

/-- Moving one step along the line: `update x j (t + 1) = update x j t + e_j`. -/
theorem update_add_one (x : Pt d) (j : Fin d) (t : ℤ) :
    Function.update x j (t + 1) = Function.update x j t + unitVec j := by
  funext i
  by_cases h : i = j
  · subst h; simp [unitVec]
  · simp [unitVec, h]

/-- The `(D + 1)`-th forward difference (step `1`) of the restriction of `J` to a line in a
coordinate direction vanishes. -/
theorem iter_line {D : ℕ} {J : Pt d → ℝ} (hJ : IsPolyDeg D J) (x : Pt d) (j : Fin d) :
    (_root_.fwdDiff (1 : ℤ))^[D + 1] (fun t : ℤ => J (Function.update x j t)) = 0 := by
  induction D generalizing J with
  | zero =>
    funext t
    rw [zero_add, Function.iterate_one, Pi.zero_apply]
    show J (Function.update x j (t + 1)) - J (Function.update x j t) = 0
    rw [hJ (Function.update x j (t + 1)) (Function.update x j t), sub_self]
  | succ D ih =>
    rw [Function.iterate_succ_apply]
    have e : _root_.fwdDiff (1 : ℤ) (fun t : ℤ => J (Function.update x j t)) =
        fun t => (fun y => J (y + unitVec j) - J y) (Function.update x j t) := by
      funext t
      simp only [_root_.fwdDiff, update_add_one]
    rw [e]
    exact ih (hJ (unitVec j))

/-- Iterated differences commute with subtraction. -/
theorem iter_sub (n : ℕ) (f g : ℤ → ℝ) :
    (_root_.fwdDiff (1 : ℤ))^[n] (f - g) =
      (_root_.fwdDiff (1 : ℤ))^[n] f - (_root_.fwdDiff (1 : ℤ))^[n] g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply]
    have e : _root_.fwdDiff (1 : ℤ) (f - g) =
        _root_.fwdDiff (1 : ℤ) f - _root_.fwdDiff (1 : ℤ) g := by
      funext t; simp only [_root_.fwdDiff, Pi.sub_apply]; ring
    rw [e, ih]

/-- Iterated differences commute with restriction from `ℝ` to `ℤ`. -/
theorem iter_cast (n : ℕ) (f : ℝ → ℝ) :
    (_root_.fwdDiff (1 : ℤ))^[n] (fun t : ℤ => f t) =
      fun t : ℤ => ((_root_.fwdDiff (1 : ℝ))^[n] f) t := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have e : _root_.fwdDiff (1 : ℤ) (fun t : ℤ => f t) =
        fun t : ℤ => (_root_.fwdDiff (1 : ℝ) f) t := by
      funext t; simp [_root_.fwdDiff]
    rw [e, ih]

/-- A function on `ℤ` whose `n`-th difference vanishes and which vanishes at `n` consecutive
integers is zero. -/
theorem eq_zero_of_iter {n : ℕ} {r : ℤ → ℝ} (hr : (_root_.fwdDiff (1 : ℤ))^[n] r = 0) (a : ℤ)
    (hz : ∀ i : ℕ, i < n → r (a + i) = 0) : r = 0 := by
  induction n generalizing r with
  | zero => simpa using hr
  | succ n ih =>
    rw [Function.iterate_succ_apply] at hr
    have h1 : _root_.fwdDiff (1 : ℤ) r = 0 := ih hr fun i hi => by
      simp only [_root_.fwdDiff]
      have h2 := hz (i + 1) (by omega)
      have h3 := hz i (by omega)
      push_cast at h2
      rw [← add_assoc] at h2
      rw [h2, h3, sub_self]
    have hstep : ∀ t, r (t + 1) = r t := fun t => by
      have := congrFun h1 t
      simp only [_root_.fwdDiff, Pi.zero_apply] at this
      linarith
    have ha : r a = 0 := by simpa using hz 0 (by omega)
    have hconst : ∀ t, r t = r 0 := by
      intro t
      induction t using Int.induction_on with
      | zero => rfl
      | succ i h => rw [hstep, h]
      | pred i h =>
        have := hstep (-(i : ℤ) - 1)
        rw [sub_add_cancel] at this
        rw [← this, h]
    funext t
    rw [Pi.zero_apply, hconst t, ← hconst a, ha]

/-- The restriction of `J` to a line in direction `e_j` agrees at the integers with a real
polynomial of degree at most `D`. -/
theorem exists_poly {D : ℕ} {J : Pt d → ℝ} (hJ : IsPolyDeg D J) (x : Pt d) (j : Fin d) :
    ∃ Q : ℝ[X], Q.natDegree ≤ D ∧ ∀ t : ℤ, Q.eval (t : ℝ) = J (Function.update x j t) := by
  classical
  set g : ℤ → ℝ := fun t => J (Function.update x j t) with hg
  set s : Finset ℕ := Finset.range (D + 1) with hs
  set v : ℕ → ℝ := fun i => (i : ℝ) with hv
  have hinj : Set.InjOn v s := fun a _ b _ h => Nat.cast_injective h
  set Q : ℝ[X] := Lagrange.interpolate s v (fun i => g i) with hQ
  refine ⟨Q, ?_, ?_⟩
  · by_cases h0 : Q = 0
    · rw [h0, natDegree_zero]; exact Nat.zero_le _
    · have hdeg := Lagrange.degree_interpolate_lt (r := fun i : ℕ => g i) hinj
      rw [← hQ, hs, Finset.card_range] at hdeg
      have := (natDegree_lt_iff_degree_lt h0).2 hdeg
      omega
  · have hr := eq_zero_of_iter (n := D + 1) (r := g - fun t : ℤ => Q.eval (t : ℝ)) ?_ 0 ?_
    · intro t
      have := congrFun hr t
      simp only [Pi.sub_apply, Pi.zero_apply] at this
      linarith
    · rw [iter_sub, iter_line hJ x j, iter_cast (D + 1) (fun y => Q.eval y)]
      have h2 : (_root_.fwdDiff (1 : ℝ))^[D + 1] (fun y => Q.eval y) = 0 := by
        apply Polynomial.fwdDiff_iter_eq_zero_of_degree_lt
        by_cases h0 : Q = 0
        · rw [h0, natDegree_zero]; omega
        · have hdeg := Lagrange.degree_interpolate_lt (r := fun i : ℕ => g i) hinj
          rw [← hQ, hs, Finset.card_range] at hdeg
          exact (natDegree_lt_iff_degree_lt h0).2 hdeg
      rw [h2]
      funext t
      simp
    · intro i hi
      have hi' : i ∈ s := Finset.mem_range.2 hi
      have := Lagrange.eval_interpolate_at_node (r := fun i : ℕ => g i) hinj hi'
      rw [← hQ] at this
      simp only [Pi.sub_apply, zero_add, Int.cast_natCast]
      rw [show v i = (i : ℝ) from rfl] at this
      rw [this, sub_self]

end Roots

/-- A polynomial function of degree at most `D` has at most `D` strict sign changes between
consecutive integers on any line in a coordinate direction. -/
theorem card_sign_changes_le {D : ℕ} {J : Pt d → ℝ} (hJ : IsPolyDeg D J) (x : Pt d) (j : Fin d)
    (T : Finset ℤ)
    (hT : ∀ t ∈ T, J (Function.update x j t) * J (Function.update x j (t + 1)) < 0) :
    T.card ≤ D := by
  classical
  obtain ⟨Q, hQdeg, hQ⟩ := Roots.exists_poly hJ x j
  rcases T.eq_empty_or_nonempty with rfl | ⟨t0, ht0⟩
  · simp
  have hQ1 : ∀ t : ℤ, J (Function.update x j (t + 1)) = Q.eval ((t : ℝ) + 1) := by
    intro t; rw [← hQ (t + 1)]; push_cast; rfl
  have hQne : Q ≠ 0 := by
    intro h0
    have := hT t0 ht0
    rw [← hQ, hQ1, h0] at this
    simp at this
  have hroot : ∀ t ∈ T, ∃ ρ : ℝ, ρ ∈ Set.Ioo (t : ℝ) (t + 1) ∧ Q.eval ρ = 0 := by
    intro t ht
    have h := hT t ht
    rw [← hQ, hQ1] at h
    have hc : ContinuousOn (fun y => Q.eval y) (Set.Icc (t : ℝ) (t + 1)) :=
      Q.continuous.continuousOn
    have hle : (t : ℝ) ≤ t + 1 := by linarith
    rcases lt_or_gt_of_ne (show Q.eval (t : ℝ) ≠ 0 by intro h0; rw [h0, zero_mul] at h; linarith)
      with hneg | hpos
    · have hpos' : 0 < Q.eval ((t : ℝ) + 1) := by
        by_contra hc'
        nlinarith [not_lt.1 hc']
      obtain ⟨ρ, hρ, hρ0⟩ := intermediate_value_Ioo hle hc ⟨hneg, hpos'⟩
      exact ⟨ρ, hρ, hρ0⟩
    · have hneg' : Q.eval ((t : ℝ) + 1) < 0 := by
        by_contra hc'
        nlinarith [not_lt.1 hc']
      obtain ⟨ρ, hρ, hρ0⟩ := intermediate_value_Ioo' hle hc ⟨hneg', hpos⟩
      exact ⟨ρ, hρ, hρ0⟩
  choose! ρ hρI hρ0 using hroot
  calc T.card ≤ Q.roots.toFinset.card := by
        apply Finset.card_le_card_of_injOn ρ
        · intro t ht
          simp only [Finset.mem_coe, Multiset.mem_toFinset]
          exact (Polynomial.mem_roots hQne).2 (hρ0 t ht)
        · intro a ha b hb hab
          have h1 := hρI a ha
          have h2 := hρI b hb
          rw [hab] at h1
          have h3 : (a : ℝ) < b + 1 := by linarith [h1.1, h2.2]
          have h4 : (b : ℝ) < a + 1 := by linarith [h1.2, h2.1]
          have h3' : a < b + 1 := by exact_mod_cast h3
          have h4' : b < a + 1 := by exact_mod_cast h4
          omega
    _ ≤ Multiset.card Q.roots := Multiset.toFinset_card_le _
    _ ≤ Q.natDegree := Polynomial.card_roots' Q
    _ ≤ D := hQdeg

end StationaryHarmonic.LSA
