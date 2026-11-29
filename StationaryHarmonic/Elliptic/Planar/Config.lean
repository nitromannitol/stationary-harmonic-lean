import StationaryHarmonic.Elliptic.Defs
import StationaryHarmonic.Planarity.LevelSets

/-!
# Lemma 5.1: a configuration at a real level gives one at a rational level in a square

Helper for `Elliptic.lemma_5_1` (`Elliptic/Planar.lean`): "a configuration at a real level `t` is also one at
every rational level slightly above `t`". If `NoThreeConnections h` fails, there are a rational
`q > 0`, a side `ℓ` and a square `z + {1, …, ℓ}²` with `SqConfig h q ℓ z`: take a square containing
`B`, the `U i` and the contacts of each `U i` with `{h > t}` and `{h < -t}`, and a rational level
`q > t` below `h` at the contacts with `{h > t}` and above `h` at those with `{h < -t}`.
-/

noncomputable section

open Finset

namespace StationaryHarmonic.Elliptic.PlanarAux

open StationaryHarmonic.Homogenization StationaryHarmonic.Lattice StationaryHarmonic.Planarity
  StationaryHarmonic.Planarity.LevelSetsAux

/-- A failure of Lemma 5.1 gives a family in a square at a rational level. -/
theorem sqConfig_of_not (h : Pt 2 → ℝ) (hno : ¬ NoTwoSidedTriple h) :
    ∃ q : ℚ, 0 < (q : ℝ) ∧ ∃ (ℓ : ℕ) (z : Pt 2), SqConfig h q ℓ z := by
  classical
  unfold NoTwoSidedTriple at hno
  push Not at hno
  obtain ⟨t, ht, K, hKf, hKc, hKt, U, hUd, hU, hUs⟩ := hno
  -- the contacts of each `U i` with `K`, `{h > t}` and `{h < -t}`
  have hc : ∀ i, ∃ u y p yp q ym : Pt 2, u ∈ U i ∧ y ∈ K ∧ ZAdj u y ∧ p ∈ U i ∧ t < h yp ∧
      ZAdj p yp ∧ q ∈ U i ∧ h ym < -t ∧ ZAdj q ym := by
    intro i
    obtain ⟨u, hu, y, hy, huy⟩ := (hU i).2.2.2
    obtain ⟨⟨p, hp, yp, hyp, hpyp⟩, ⟨q, hq, ym, hym, hqym⟩⟩ := hUs i
    exact ⟨u, y, p, yp, q, ym, hu, hy, huy, hp, hyp, hpyp, hq, hym, hqym⟩
  choose u y p yp q ym hu hy huy hp hyp hpyp hq hym hqym using hc
  -- a rational level slightly above `t`
  set m := (univ : Finset (Fin 3)).inf' univ_nonempty fun i => min (h (yp i)) (-h (ym i))
  have htm : t < m := by
    rw [Finset.lt_inf'_iff]
    intro i _
    exact lt_min (hyp i) (by linarith [hym i])
  obtain ⟨r, htr, hrm⟩ := exists_rat_btwn htm
  have hrm' : ∀ i, (r : ℝ) < h (yp i) ∧ h (ym i) < -(r : ℝ) := by
    intro i
    have := lt_of_lt_of_le hrm (Finset.inf'_le _ (mem_univ i))
    exact ⟨lt_of_lt_of_le this (min_le_left _ _), by linarith [min_le_right (h (yp i)) (-h (ym i))]⟩
  -- a square containing everything
  set V : Fin 3 → Finset (Pt 2) := fun i => (hU i).2.1.toFinset
  set S := hKf.toFinset ∪ univ.biUnion V ∪ univ.image yp ∪ univ.image ym
  obtain ⟨z, ℓ, -, hS, -⟩ := exists_sqBox S fun _ => 0
  have hKS : hKf.toFinset ⊆ sqBox z ℓ := fun x hx => hS (by simp [S, hx])
  have hVS : ∀ i, V i ⊆ sqBox z ℓ := fun i x hx => hS (by
    simp only [S, mem_union, mem_biUnion, mem_univ, true_and]
    exact Or.inl (Or.inl (Or.inr ⟨i, hx⟩)))
  have hypS : ∀ i, yp i ∈ sqBox z ℓ := fun i => hS (by simp [S])
  have hymS : ∀ i, ym i ∈ sqBox z ℓ := fun i => hS (by simp [S])
  refine ⟨r, ht.trans htr, ℓ, z, hKf.toFinset, V, hKS, by rwa [Set.Finite.coe_toFinset], ?_,
    ?_, fun i => ⟨hVS i, by simpa [V] using (hU i).2.2.1, ?_,
      ⟨u i, by simpa [V] using hu i, y i, hKf.mem_toFinset.2 (hy i), huy i⟩,
      ⟨p i, by simpa [V] using hp i, yp i, hypS i, (hrm' i).1, hpyp i⟩,
      ⟨q i, by simpa [V] using hq i, ym i, hymS i, (hrm' i).2, hqym i⟩⟩⟩
  · intro x hx
    exact (hKt (hKf.mem_toFinset.1 hx)).trans htr.le
  · intro i j hij
    exact Finset.disjoint_coe.1 (by simpa [V] using hUd hij)
  · intro x hx
    have hx' : x ∈ U i := by simpa [V] using hx
    obtain ⟨hxt, hxK⟩ := (hU i).1 hx'
    exact ⟨(show |h x| ≤ t from hxt).trans htr.le, fun h' => hxK (hKf.mem_toFinset.1 h')⟩

end StationaryHarmonic.Elliptic.PlanarAux
