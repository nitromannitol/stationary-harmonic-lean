import StationaryHarmonic.Lattice.PlanarMultigraph

/-!
# Conductance support on a multigraph

Total conductances on a locally finite multigraph have finite vertex support. Positive
edge weights give nonnegative totals, which are positive between distinct vertices exactly
when the vertices are adjacent in the underlying simple graph.
-/

noncomputable section

open Finset

namespace StationaryHarmonic.Lattice.Multigraph

open PlanarMultigraphAux

variable {V E : Type*} (M : Multigraph V E)

/-- A nonzero total conductance has at least one edge with the specified endpoints. -/
theorem exists_edge_of_totalCond_ne_zero (hlf : M.LocallyFinite) (c : E → ℝ) (v w : V)
    (h : M.totalCond c v w ≠ 0) :
    ∃ e, s(M.src e, M.tgt e) = s(v, w) := by
  classical
  by_contra hn
  apply h
  rw [totalCond_eq_sum hlf]
  apply Finset.sum_eq_zero
  intro e he
  exact False.elim (hn ⟨e, (finite_between hlf v w).mem_toFinset.mp he⟩)

/-- The nonzero total conductances from a fixed vertex have finite support. -/
theorem finite_totalCond_support (hlf : M.LocallyFinite) (c : E → ℝ) (v : V) :
    {w | M.totalCond c v w ≠ 0}.Finite := by
  classical
  refine ((finite_neighborSet hlf v).insert v).subset ?_
  intro w hw
  by_cases hvw : v = w
  · subst w
    simp only [Set.mem_insert_iff, true_or]
  · have he := M.exists_edge_of_totalCond_ne_zero hlf c v w hw
    have ha : M.graph.Adj v w := graph_adj.mpr ⟨hvw, he⟩
    exact Set.mem_insert_of_mem v ha

/-- Nonnegative edge weights give nonnegative total conductances. -/
theorem totalCond_nonneg (hlf : M.LocallyFinite) {c : E → ℝ}
    (hc : ∀ e, 0 ≤ c e) (v w : V) : 0 ≤ M.totalCond c v w := by
  classical
  rw [totalCond_eq_sum hlf]
  exact Finset.sum_nonneg fun e _ => hc e

/-- For positive edge weights, positive total conductance between distinct vertices is
equivalent to adjacency in the underlying simple graph. -/
theorem totalCond_pos_iff_adj (hlf : M.LocallyFinite) {c : E → ℝ}
    (hc : ∀ e, 0 < c e) {v w : V} (hvw : v ≠ w) :
    0 < M.totalCond c v w ↔ M.graph.Adj v w := by
  classical
  constructor
  · intro h
    exact graph_adj.mpr ⟨hvw, M.exists_edge_of_totalCond_ne_zero hlf c v w (ne_of_gt h)⟩
  · intro h
    obtain ⟨_, e, he⟩ := graph_adj.mp h
    rw [totalCond_eq_sum hlf]
    exact Finset.sum_pos (fun e _ => hc e) ⟨e, (finite_between hlf v w).mem_toFinset.mpr he⟩

end StationaryHarmonic.Lattice.Multigraph
