import StationaryHarmonic.Planarity.Theorem15Geom.Length

/-!
# Theorem 1.5, Step 2: the sides of the rectangles along an edge

Paper, in the numbering of `Planarity/Defs.lean`: proof of Theorem 1.5, Step 2: "For an edge from `x` to
`y = x + e_i` in `Q_n`, the segments from `z_x` to `(h(y), g(F_x))` and from there to `z_y` are sides
of `T_{x,y}` and of `T_{y, y + e_{3-i}}`, since `F_x` is a face of the first edge and `F_x` and `F_y`
are the faces of the second." Edges are pairs `(x, j)` (the edge from `x` to `x + e_j`), and
`z_x = (h x, g x)`.

| Lean | Paper |
| --- | --- |
| `sideLen` | `ℓ_e`, the largest length of the intersection of a side of `T_e` with `B_{2R}` |
| `edge_bound` | the two segments replacing an edge are sides of `T_{x,y}` and `T_{y,y+e_{3-i}}` |
| `sideLen_le` | the sides of `T_e` have length at most `λ|h(y) - h(x)|` (by (5.1)) |
-/

noncomputable section

namespace StationaryHarmonic.Planarity.Theorem15GeomAux

open StationaryHarmonic.Homogenization

/-- The other coordinate direction. -/
def oth (i : Fin 2) : Fin 2 := if i = 0 then 1 else 0

/-- The point `z_x = (h(x), g(F_x))`, `F_x` the face with corner `x`. -/
def zpt (h g : Pt 2 → ℝ) (x : Pt 2) : ℝ × ℝ := (h x, g x)

/-- `ℓ_e` for the edge `e` from `x` to `x + e_j`: the largest length of the intersection of a side of
`T_e = uIcc (h x) (h y) ×ˢ uIcc (g R) (g L)` with `B_{2R}` (two horizontal and two vertical sides). -/
def sideLen (h g : Pt 2 → ℝ) (s R : ℝ) (x : Pt 2) (j : Fin 2) : ℝ :=
  max (max (segLen 0 (2 * R) |g (rightFace x (x + unitVec j)) - s| (h x) (h (x + unitVec j)))
      (segLen 0 (2 * R) |g (leftFace x (x + unitVec j)) - s| (h x) (h (x + unitVec j))))
    (max (segLen s (2 * R) |h x| (g (rightFace x (x + unitVec j))) (g (leftFace x (x + unitVec j))))
      (segLen s (2 * R) |h (x + unitVec j)| (g (rightFace x (x + unitVec j)))
        (g (leftFace x (x + unitVec j)))))

theorem oth_zero : oth 0 = 1 := rfl

theorem oth_one : oth 1 = 0 := rfl

theorem unitVec_apply_mem (j i : Fin 2) : unitVec j i = 0 ∨ unitVec j i = 1 := by
  by_cases hij : i = j
  · subst hij; simp [unitVec]
  · simp [unitVec, hij]

theorem add_e₂_ne_add_e₁ (x : Pt 2) : x + e₂ ≠ x + e₁ := by
  intro hx
  have := congrFun (add_left_cancel hx) 0
  simp [unitVec] at this

theorem leftFace_add_e₁ (x : Pt 2) : leftFace x (x + e₁) = x := by
  simp [leftFace]

theorem rightFace_add_e₁ (x : Pt 2) : rightFace x (x + e₁) = x - e₂ := by
  simp [rightFace]

theorem leftFace_add_e₂ (x : Pt 2) : leftFace x (x + e₂) = x - e₁ := by
  rw [leftFace, if_neg (add_e₂_ne_add_e₁ x), if_pos rfl]

theorem rightFace_add_e₂ (x : Pt 2) : rightFace x (x + e₂) = x := by
  rw [rightFace, if_neg (add_e₂_ne_add_e₁ x), if_pos rfl]

theorem edgeCond_add_unitVec (c : Pt 2 → Fin 2 → ℝ) (x : Pt 2) (j : Fin 2) :
    edgeCond c x (x + unitVec j) = c x j := by
  obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  · simp [edgeCond]
  · rw [edgeCond, if_neg (add_e₂_ne_add_e₁ x), if_pos rfl]

theorem sideLen_nonneg (h g : Pt 2 → ℝ) (s R : ℝ) (x : Pt 2) (j : Fin 2) :
    0 ≤ sideLen h g s R x j :=
  le_max_of_le_left (le_max_of_le_left segLen_nonneg)

/-- By (5.1), the sides of `T_e` have lengths `|h(y) - h(x)|` and `a(e)|h(y) - h(x)|`. -/
theorem abs_g_sub_eq {Λ : ℝ} (hΛ : 1 ≤ Λ) {c : Pt 2 → Fin 2 → ℝ} {h g : Pt 2 → ℝ}
    (hc : CondBounds Λ c) (hd : DualEq c h g) (x : Pt 2) (j : Fin 2) :
    |g (leftFace x (x + unitVec j)) - g (rightFace x (x + unitVec j))| =
      c x j * |h (x + unitVec j) - h x| := by
  rw [hd x (x + unitVec j) ⟨j, Or.inl rfl⟩, edgeCond_add_unitVec, abs_mul,
    abs_of_pos (lt_of_lt_of_le (inv_pos.2 (by linarith)) (hc x j).1)]

theorem sideLen_le {Λ : ℝ} (hΛ : 1 ≤ Λ) {c : Pt 2 → Fin 2 → ℝ} {h g : Pt 2 → ℝ}
    (hc : CondBounds Λ c) (hd : DualEq c h g) {s R : ℝ} (x : Pt 2) (j : Fin 2) :
    sideLen h g s R x j ≤ Λ * |h (x + unitVec j) - h x| := by
  have hA : ∀ k, segLen 0 (2 * R) k (h x) (h (x + unitVec j)) ≤ Λ * |h (x + unitVec j) - h x| :=
    fun _ => segLen_le.trans (le_mul_of_one_le_left (abs_nonneg _) hΛ)
  have hB : ∀ k, segLen s (2 * R) k (g (rightFace x (x + unitVec j)))
      (g (leftFace x (x + unitVec j))) ≤ Λ * |h (x + unitVec j) - h x| := fun _ => by
    refine segLen_le.trans ?_
    rw [abs_g_sub_eq hΛ hc hd]
    exact mul_le_mul_of_nonneg_right (hc x j).2 (abs_nonneg _)
  exact max_le (max_le (hA _) (hA _)) (max_le (hB _) (hB _))

theorem sideLen_le_four_mul (h g : Pt 2 → ℝ) (s : ℝ) {R : ℝ} (hR : 0 ≤ R) (x : Pt 2) (j : Fin 2) :
    sideLen h g s R x j ≤ 4 * R := by
  have h2 : ∀ {o k a b : ℝ}, segLen o (2 * R) k a b ≤ 4 * R := fun {_ _ _ _} =>
    (segLen_le_two_mul (by linarith)).trans (by linarith)
  exact max_le (max_le h2 h2) (max_le h2 h2)

/-- **Sides.** Along the edge from `u` to `v = u + e_i`, the capped distance changes by at most
`ℓ_{u,v} + ℓ_{v, v + e_{3-i}}`: the segment from `z_u` to `(h(v), g(u))` is a side of `T_{u,v}`,
the segment from there to `z_v` a side of `T_{v, v + e_{3-i}}`. -/
theorem edge_bound (h g : Pt 2 → ℝ) (s : ℝ) {R : ℝ} (hR : 0 ≤ R) (u : Pt 2) (i : Fin 2) :
    |capDist s (2 * R) (zpt h g (u + unitVec i)) - capDist s (2 * R) (zpt h g u)| ≤
      sideLen h g s R u i + sideLen h g s R (u + unitVec i) (oth i) := by
  have h2R : (0 : ℝ) ≤ 2 * R := by linarith
  set v := u + unitVec i with hv
  have key : |capDist s (2 * R) (zpt h g v) - capDist s (2 * R) (zpt h g u)| ≤
      segLen 0 (2 * R) |g u - s| (h u) (h v) + segLen s (2 * R) |h v| (g u) (g v) := by
    have e1 := capDist_horiz (s := s) (a := h u) (b := h v) h2R (g u)
    have e2 := capDist_vert (s := s) (a := g u) (b := g v) h2R (h v)
    calc _ ≤ |capDist s (2 * R) (h v, g v) - capDist s (2 * R) (h v, g u)| +
          |capDist s (2 * R) (h v, g u) - capDist s (2 * R) (h u, g u)| := abs_sub_le _ _ _
      _ ≤ _ := by rw [add_comm]; exact add_le_add e1 e2
  refine key.trans (add_le_add ?_ ?_)
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · unfold sideLen; rw [← hv, leftFace_add_e₁]
      exact le_max_of_le_left (le_max_right _ _)
    · unfold sideLen; rw [← hv, rightFace_add_e₂]
      exact le_max_of_le_left (le_max_left _ _)
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · unfold sideLen; rw [oth_zero, rightFace_add_e₂, leftFace_add_e₂, hv, add_sub_cancel_right,
        segLen_comm]
      exact le_max_of_le_right (le_max_left _ _)
    · unfold sideLen; rw [oth_one, rightFace_add_e₁, leftFace_add_e₁, hv, add_sub_cancel_right]
      exact le_max_of_le_right (le_max_left _ _)

end StationaryHarmonic.Planarity.Theorem15GeomAux
