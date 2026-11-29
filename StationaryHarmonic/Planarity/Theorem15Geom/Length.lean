import StationaryHarmonic.Planarity.Defs

/-!
# Theorem 1.5, Step 2: lengths of axis-parallel segments inside `B_{2R}`

Paper, in the numbering of `Planarity/Defs.lean`: proof of Theorem 1.5, Step 2: "a curve from `B_R` to the
outside of `B_{2R}` … has length at least `R` inside `B_{2R}`". The curve consists of axis-parallel
segments; along each, the sup-norm distance to the centre `(0, s)`, capped at `2R` (`capDist`),
changes by at most the length of the segment inside `B_{2R}` (`segLen`). Summing over the segments
(in `Paths.lean`) gives the claim, since `capDist ≤ R` on `B_R` and `capDist = 2R` outside `B_{2R}`.

| Lean | Paper |
| --- | --- |
| `clampTo`, `segLen` | the length of the intersection of a segment with `B_{2R}` |
| `capDist` | the sup-norm distance to `(0, s)`, capped at `2R` |
| `capDist_horiz`, `capDist_vert` | it changes by at most the length inside `B_{2R}` along a segment |
| `capDist_le_of_mem`, `capDist_eq_of_not_mem` | its values on `B_R` and outside `B_{2R}` |
-/

noncomputable section

namespace StationaryHarmonic.Planarity.Theorem15GeomAux

/-- The clamp of `x` to `[o - r, o + r]`. -/
def clampTo (o r x : ℝ) : ℝ := max (o - r) (min (o + r) x)

/-- The length of the intersection of the segment from `a` to `b`, on a line at transverse distance
`k` from the centre of a square of half-side `r` whose centre has coordinate `o` along the line. -/
def segLen (o r k a b : ℝ) : ℝ := if k ≤ r then |clampTo o r b - clampTo o r a| else 0

/-- The sup-norm distance from `p` to `(0, s)`, capped at `r`. -/
def capDist (s r : ℝ) (p : ℝ × ℝ) : ℝ := min r (max |p.1| |p.2 - s|)

variable {o r k a b : ℝ}

theorem clampTo_mem (hr : 0 ≤ r) (x : ℝ) : o - r ≤ clampTo o r x ∧ clampTo o r x ≤ o + r :=
  ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem clampTo_mono (hab : a ≤ b) : clampTo o r a ≤ clampTo o r b :=
  max_le_max le_rfl (min_le_min le_rfl hab)

theorem abs_clampTo_sub_le : |clampTo o r b - clampTo o r a| ≤ |b - a| := by
  unfold clampTo
  rcases le_total a b with hab | hab
  · rw [abs_of_nonneg (sub_nonneg.2 hab), abs_le]
    constructor <;> simp only [max_def, min_def] <;> split_ifs <;> linarith
  · rw [abs_of_nonpos (sub_nonpos.2 hab), abs_le]
    constructor <;> simp only [max_def, min_def] <;> split_ifs <;> linarith

theorem clampTo_bounds (hab : a ≤ b) (hlt : clampTo o r a < clampTo o r b) :
    a ≤ clampTo o r a ∧ clampTo o r b ≤ b := by
  unfold clampTo at *
  constructor <;> simp only [max_def, min_def] at * <;> split_ifs at * <;> linarith

theorem segLen_nonneg : 0 ≤ segLen o r k a b := by
  unfold segLen; split_ifs
  · exact abs_nonneg _
  · exact le_rfl

theorem segLen_comm : segLen o r k a b = segLen o r k b a := by
  unfold segLen; rw [abs_sub_comm]

theorem segLen_le : segLen o r k a b ≤ |b - a| := by
  unfold segLen; split_ifs
  · exact abs_clampTo_sub_le
  · exact abs_nonneg _

theorem segLen_le_two_mul (hr : 0 ≤ r) : segLen o r k a b ≤ 2 * r := by
  unfold segLen; split_ifs
  · obtain ⟨h1, h2⟩ := clampTo_mem (o := o) hr a
    obtain ⟨h3, h4⟩ := clampTo_mem (o := o) hr b
    exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  · linarith

/-- Along a segment at transverse distance `k`, the capped distance changes by at most the length
inside the square. -/
theorem abs_capped_sub_le (hr : 0 ≤ r) :
    |min r (max |b - o| k) - min r (max |a - o| k)| ≤ segLen o r k a b := by
  unfold segLen
  split_ifs with hkr
  · have hcl : ∀ x, min r (max |x - o| k) = min r (max |clampTo o r x - o| k) := by
      intro x
      unfold clampTo
      rcases le_or_gt x (o - r) with h1 | h1
      · rw [min_eq_right (by linarith : x ≤ o + r), max_eq_left h1,
          show o - r - o = -r by ring, abs_neg, abs_of_nonneg hr, max_eq_left hkr, min_self,
          min_eq_left (le_trans (by rw [abs_of_nonpos (by linarith)]; linarith) (le_max_left _ _))]
      rcases le_or_gt (o + r) x with h2 | h2
      · rw [min_eq_left h2, max_eq_right (by linarith : o - r ≤ o + r),
          show o + r - o = r by ring, abs_of_nonneg hr, max_eq_left hkr, min_self,
          min_eq_left (le_trans (by rw [abs_of_nonneg (by linarith)]; linarith) (le_max_left _ _))]
      · rw [min_eq_right h2.le, max_eq_right h1.le]
    rw [hcl a, hcl b]
    refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
    rw [sub_sub_sub_cancel_right]
  · replace hkr := (not_le.1 hkr)
    rw [min_eq_left (le_trans hkr.le (le_max_right _ _)),
      min_eq_left (le_trans hkr.le (le_max_right _ _)), sub_self, abs_zero]

variable {s : ℝ}

theorem capDist_horiz (hr : 0 ≤ r) (t : ℝ) :
    |capDist s r (b, t) - capDist s r (a, t)| ≤ segLen 0 r |t - s| a b := by
  have := abs_capped_sub_le (o := 0) (k := |t - s|) (a := a) (b := b) hr
  simpa only [capDist, sub_zero] using this

theorem capDist_vert (hr : 0 ≤ r) (t : ℝ) :
    |capDist s r (t, b) - capDist s r (t, a)| ≤ segLen s r |t| a b := by
  have := abs_capped_sub_le (o := s) (k := |t|) (a := a) (b := b) hr
  simpa only [capDist, max_comm |t|] using this

theorem capDist_le_of_mem {R : ℝ} {p : ℝ × ℝ} (hp : p ∈ boxB s R) :
    capDist s (2 * R) p ≤ R := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
  exact (min_le_right _ _).trans
    (max_le (abs_le.2 ⟨h1, h2⟩) (abs_le.2 ⟨by linarith, by linarith⟩))

theorem capDist_eq_of_not_mem {R : ℝ} {p : ℝ × ℝ} (hp : p ∉ boxB s (2 * R)) :
    capDist s (2 * R) p = 2 * R := by
  refine min_eq_left ?_
  by_contra hlt
  replace hlt := not_le.1 hlt
  obtain ⟨h1, h2⟩ := max_lt_iff.1 hlt
  obtain ⟨h1a, h1b⟩ := abs_lt.1 h1
  obtain ⟨h2a, h2b⟩ := abs_lt.1 h2
  exact hp ⟨⟨h1a.le, h1b.le⟩, by linarith, by linarith⟩

end StationaryHarmonic.Planarity.Theorem15GeomAux
