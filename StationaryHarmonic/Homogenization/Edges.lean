import StationaryHarmonic.Homogenization.Growth
import StationaryHarmonic.Homogenization.Periodic

/-!
# Theorems 1.2 and 1.3 for all the edges of the cube

Paper: Theorems 1.2 and 1.3 (Sections 1.1 and 1.2), in the form
in which the hypothesis concerns all the nearest-neighbour edges of `Q_{ρN}`: at least a fraction
`p` of the edges `{x, y} ⊂ Q_{ρN}` with `|x - y| = 1`, in every coordinate direction, satisfy
(1.1). The constants `ρ, b, κ, N₀` and the conclusion are those of `theorem_1_2` and `theorem_1_3`,
which assume the same for the edges in one direction `e_j`.

The deduction is a weighted pigeonhole. The edges of `Q` are the disjoint union over `j` of the
edges in direction `e_j`. If the good edges number at least `p` times all the edges, then
`Σ_j (good_j - p · total_j) ≥ 0`, so some term is nonnegative: for some `j`, at least a fraction
`p` of the edges in direction `e_j` are good, and the per-direction theorem applies.

| Lean | Paper |
| --- | --- |
| `allEdgesIn` | the edges `{x, x + e_j} ⊂ Q`, in every direction `j`, as the pairs `(x, j)` |
| `exists_dir_of_allEdgesIn` | the weighted pigeonhole over the directions `e_j` |
| `theorem_1_2_edges` | **Theorem 1.2** |
| `theorem_1_3_edges` | **Theorem 1.3** |
-/

noncomputable section

open Finset

namespace StationaryHarmonic.Homogenization

open LSA

variable {d : ℕ}

/-- The nearest-neighbour edges `{x, x + e_j} ⊂ Q`, in every direction `e_j`, each represented by
the pair `(x, j)` of its lower endpoint and its direction. -/
def allEdgesIn (Q : Finset (Pt d)) : Finset (Pt d × Fin d) :=
  (Q ×ˢ Finset.univ).filter fun e => e.1 + unitVec e.2 ∈ Q

namespace EdgesAux

/-- A sum over all the edges of `Q` is the sum over the directions `j` of the sums over the edges
in direction `e_j`. -/
lemma sum_allEdgesIn (Q : Finset (Pt d)) (g : Pt d × Fin d → ℝ) :
    ∑ e ∈ allEdgesIn Q, g e = ∑ j, ∑ x ∈ edgesIn Q j, g (x, j) := by
  rw [allEdgesIn, Finset.sum_filter, Finset.sum_product_right]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [edgesIn, Finset.sum_filter]

end EdgesAux

/-- The weighted pigeonhole: if at least a fraction `p` of the edges of `Q` satisfy `P`, then for
some direction `j`, at least a fraction `p` of the edges of `Q` in direction `e_j` satisfy it. -/
theorem exists_dir_of_allEdgesIn (hd : 1 ≤ d) {Q : Finset (Pt d)} {P : Pt d × Fin d → Prop}
    {p : ℝ} (h : AtLeastFraction (allEdgesIn Q) P p) :
    ∃ j : Fin d, AtLeastFraction (edgesIn Q j) (fun x => P (x, j)) p := by
  classical
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hc : ∀ {α : Type} (s : Finset α), (s.card : ℝ) = ∑ _ ∈ s, (1 : ℝ) := by
    intro α s; simp
  unfold AtLeastFraction at h ⊢
  rw [hc, natCast_card_filter, EdgesAux.sum_allEdgesIn, EdgesAux.sum_allEdgesIn,
    Finset.mul_sum] at h
  obtain ⟨j, -, hj⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty h
  refine ⟨j, ?_⟩
  rw [hc, natCast_card_filter]
  exact hj

/-- **Theorem 1.2.** There are `ρ, b > 0` such that for every `p ∈ (0, 1]` there are `κ > 0` and
`N₀` with the following property. If `N ≥ N₀`, `u` is harmonic on `ℤ^d`, and at least a fraction
`p` of the edges of `Q_{ρN}` (in all directions) satisfy (1.1), then `|u| > e^{bpN}` on at least a
fraction `κ` of `Q_{3N}`. -/
theorem theorem_1_2_edges (hd : 1 ≤ d) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ b : ℝ, 0 < b ∧ ∀ p : ℝ, 0 < p → p ≤ 1 →
      ∃ κ : ℝ, 0 < κ ∧ ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
        ∀ u : Pt d → ℝ, (∀ x, discreteLaplacian u x = 0) →
          AtLeastFraction (allEdgesIn (cube d ⌊ρ * N⌋₊)) (fun e => SignPair u e.2 e.1) p →
          AtLeastFraction (cube d ⌊3 * N⌋₊) (fun x => Real.exp (b * p * N) < |u x|) κ := by
  obtain ⟨ρ, hρ, b, hb, H⟩ := theorem_1_2 hd
  refine ⟨ρ, hρ, b, hb, fun p hp hp1 => ?_⟩
  obtain ⟨κ, hκ, N₀, HN⟩ := H p hp hp1
  refine ⟨κ, hκ, N₀, fun N hN u hu hfrac => ?_⟩
  obtain ⟨j, hj⟩ := exists_dir_of_allEdgesIn hd hfrac
  exact HN N hN u hu j hj

/-- **Theorem 1.3.** The same for a harmonic function `u` on a connected periodic network, for the
function `x ↦ u(τ_x o) = u(o.1 + x, o.2)` on `ℤ^d`. -/
theorem theorem_1_3_edges (hd : 1 ≤ d) {ι : Type} [Fintype ι] (G : Network d ι)
    (hG : G.Connected) (o : Pt d × ι) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ b : ℝ, 0 < b ∧ ∀ p : ℝ, 0 < p → p ≤ 1 →
      ∃ κ : ℝ, 0 < κ ∧ ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
        ∀ u : Pt d × ι → ℝ, (∀ v, G.normLap u v = 0) →
          AtLeastFraction (allEdgesIn (cube d ⌊ρ * N⌋₊))
            (fun e => SignPair (fun x => u (o.1 + x, o.2)) e.2 e.1) p →
          AtLeastFraction (cube d ⌊3 * N⌋₊) (fun x => Real.exp (b * p * N) < |u (o.1 + x, o.2)|)
            κ := by
  obtain ⟨ρ, hρ, b, hb, H⟩ := theorem_1_3 hd G hG o
  refine ⟨ρ, hρ, b, hb, fun p hp hp1 => ?_⟩
  obtain ⟨κ, hκ, N₀, HN⟩ := H p hp hp1
  refine ⟨κ, hκ, N₀, fun N hN u hu hfrac => ?_⟩
  obtain ⟨j, hj⟩ := exists_dir_of_allEdgesIn hd hfrac
  exact HN N hN u hu j hj

end StationaryHarmonic.Homogenization
