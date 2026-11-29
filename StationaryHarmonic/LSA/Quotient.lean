import StationaryHarmonic.LSA.Defs

/-!
# The orbits: a finite irreducible Markov chain

The numbers in this file (Section 4, Step 5) are those of the text this proof was first written from, not of the paper.

Section 4, Step 5. Once every orbit field `h_i` is constant, `Δh(0, i) = 0` says that
`i ↦ h_i(0)` is harmonic for the transition matrix `Π_{ik} = c((0, i))⁻¹ Σ_b c((0, i), (b, k))`
(`Network.orbitTransition`) on the orbits, which is irreducible because `G` is connected
(`orbitTransition_irreducible`). A function on a finite set that is harmonic for an irreducible
transition matrix is constant (Levin–Peres, *Markov Chains and Mixing Times*, 2nd ed., Lemma 1.16;
`harmonic_const_of_irreducible`): at a maximum of the function, harmonicity forces every
neighbour of positive probability to share the maximum, and irreducibility propagates it.
-/

noncomputable section

open Finset

namespace StationaryHarmonic.LSA

/-- Levin–Peres, Lemma 1.16: on a finite set, a function harmonic for an irreducible transition
matrix (`P^t(i, k) > 0` for some `t`, i.e. `k` is reachable from `i` along positive entries) is
constant. -/
theorem harmonic_const_of_irreducible {s : Type*} [Fintype s] (M : Matrix s s ℝ)
    (hnonneg : ∀ i k, 0 ≤ M i k) (hsum : ∀ i, ∑ k, M i k = 1)
    (hirr : ∀ i k, Relation.ReflTransGen (fun i k => 0 < M i k) i k) (f : s → ℝ)
    (hf : ∀ i, ∑ k, M i k * f k = f i) : ∀ i k, f i = f k := by
  intro i k
  haveI : Nonempty s := ⟨i⟩
  -- a maximizer `i₀` of `f`
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max f
  -- at a maximum, every neighbour of positive probability is a maximum
  have hstep : ∀ x y, f x = f i₀ → 0 < M x y → f y = f i₀ := by
    intro x y hx hxy
    have hzero : ∑ z, M x z * (f i₀ - f z) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul, hf, hx,
        sub_self]
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun z _ =>
      mul_nonneg (hnonneg x z) (sub_nonneg.2 (hi₀ z))).1 hzero y (Finset.mem_univ y)
    rcases mul_eq_zero.1 hterm with h | h
    · exact absurd h hxy.ne'
    · linarith
  -- reachability propagates the maximum
  have hall : ∀ y, f y = f i₀ := fun y => by
    induction hirr i₀ y with
    | refl => rfl
    | tail _ hbc ih => exact hstep _ _ ih hbc
  rw [hall i, hall k]

/-- Section 4, Step 5: if every orbit has positive weight `c((0, i))`, the orbit transition matrix
of a connected network is a transition matrix, and it is irreducible: an edge `(x, i) ~ (x + b, k)`
gives `Π_{ik} > 0`, so paths in `G` project to paths of the chain. -/
theorem orbitTransition_irreducible {d : ℕ} {ι : Type} [Fintype ι] (G : Network d ι)
    (hG : G.Connected) (hw : ∀ i, 0 < G.weight i) :
    (∀ i k, 0 ≤ G.orbitTransition i k) ∧ (∀ i, ∑ k, G.orbitTransition i k = 1) ∧
      ∀ i k, Relation.ReflTransGen (fun i k => 0 < G.orbitTransition i k) i k := by
  refine ⟨fun i k => ?_, fun i => ?_, fun i k => ?_⟩
  · exact mul_nonneg (inv_nonneg.2 (hw i).le) (Finset.sum_nonneg fun b _ => G.nonneg i k b)
  · simp only [Network.orbitTransition, ← Finset.mul_sum]
    exact inv_mul_cancel₀ (hw i).ne'
  · -- project a path from `(0, i)` to `(0, k)` in `G` to the orbits
    refine (hG (0, i) (0, k)).lift Prod.snd fun u v huv => ?_
    have hb : v.1 - u.1 ∈ cube d G.R := G.finiteRange _ _ _ huv.ne'
    have hpos : 0 < ∑ b ∈ cube d G.R, G.c u.2 v.2 b :=
      lt_of_lt_of_le huv (Finset.single_le_sum (fun b _ => G.nonneg u.2 v.2 b) hb)
    exact mul_pos (inv_pos.2 (hw u.2)) hpos

end StationaryHarmonic.LSA
