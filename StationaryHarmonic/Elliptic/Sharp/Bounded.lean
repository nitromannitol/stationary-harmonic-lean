import StationaryHarmonic.Elliptic.Sharp.Prob

/-!
# Theorem 1.5(b), Step 4: an example with `a ≥ 1` and `h` bounded

Paper: Section 5.2 (`s.examples`), Step 4 of the proof of Theorem 1.5(b). From the first example (`Elliptic/Sharp/Basic.lean`), the current
`J(x, y) = a(x, y)(h(y) - h(x))` satisfies `|J| ≥ 1` on every edge; with `φ(r) = r/(1 + 2|r|)`,
`h̃ = φ ∘ h` and `ã(x, y) = J(x, y)/(h̃(y) - h̃(x))` satisfy `ã > |J| ≥ 1` and
`Σ_y ã(x, y)(h̃(y) - h̃(x)) = Σ_y J(x, y) = 0`.

| Lean | Paper |
| --- | --- |
| `phi` | `φ(r) = r/(1 + 2|r|)` |
| `curr pat x y` | the current `J(x, y)` |
| `hgt2 pat` | `h̃ = φ ∘ h` |
| `edgeA2 pat x y` | `ã(x, y)` |
| `cond2 pat x j` | `ã(x, x + e_j)` (set to `1` if it is below `1`, which happens only if some `𝒟(x)` is infinite) |
| `hF2`, `cF2` | `h̃` and `ã` translated by the random shift |
-/

noncomputable section

open MeasureTheory

namespace StationaryHarmonic.Elliptic.Sharp

open StationaryHarmonic.Homogenization

/-! ## Definitions -/

/-- `φ(r) = r/(1 + 2|r|)`. -/
def phi (r : ℝ) : ℝ := r / (1 + 2 * |r|)

/-- The current `J(x, y) = a(x, y)(h(y) - h(x))` of the first example. -/
def curr (pat : Pt 2 → Bool) (x y : Pt 2) : ℝ := edgeA pat x y * (hgt pat y - hgt pat x)

/-- `h̃ = φ ∘ h`. -/
def hgt2 (pat : Pt 2 → Bool) (x : Pt 2) : ℝ := phi (hgt pat x)

/-- `ã(x, y) = J(x, y)/(h̃(y) - h̃(x))`. -/
def edgeA2 (pat : Pt 2 → Bool) (x y : Pt 2) : ℝ := curr pat x y / (hgt2 pat y - hgt2 pat x)

/-- The conductance `ã(x, x + e_j)` of the edge `{x, x + e_j}`, replaced by `1` if it is below `1`
(which happens only if some site has infinitely many descendants). -/
def cond2 (pat : Pt 2 → Bool) (x : Pt 2) (j : Fin 2) : ℝ :=
  if 1 ≤ edgeA2 pat x (x + unitVec j) then edgeA2 pat x (x + unitVec j) else 1

/-- `h̃`, translated by the random shift. -/
def hF2 (ω : Ωs) (x : Pt 2) : ℝ := liftF hgt2 ω x

/-- `ã`, translated by the random shift. -/
def cF2 (ω : Ωs) (x : Pt 2) (j : Fin 2) : ℝ := liftC cond2 ω x j

/-! ## The function `φ` -/

lemma one_add_two_abs_pos (r : ℝ) : 0 < 1 + 2 * |r| := by positivity

lemma phi_strictMono : StrictMono phi := by
  intro r s hrs
  unfold phi
  rw [div_lt_div_iff₀ (one_add_two_abs_pos r) (one_add_two_abs_pos s)]
  rcases le_or_gt 0 r with hr | hr <;> rcases le_or_gt 0 s with hs | hs
  · rw [abs_of_nonneg hr, abs_of_nonneg hs]; nlinarith
  · linarith
  · rw [abs_of_neg hr, abs_of_nonneg hs]; nlinarith
  · rw [abs_of_neg hr, abs_of_neg hs]; nlinarith

lemma abs_phi_lt (r : ℝ) : |phi r| < 1 / 2 := by
  unfold phi
  rw [abs_div, abs_of_pos (one_add_two_abs_pos r), div_lt_iff₀ (one_add_two_abs_pos r)]
  linarith

/-! ## The current and the new conductances -/

lemma add_mem_nbrs (x : Pt 2) (j : Fin 2) : x + unitVec j ∈ nbrs x := by
  fin_cases j
  · exact mem_nbrs.2 ⟨.E, rfl⟩
  · exact mem_nbrs.2 ⟨.N, rfl⟩

lemma sub_mem_nbrs (x : Pt 2) (j : Fin 2) : x - unitVec j ∈ nbrs x := by
  fin_cases j
  · exact mem_nbrs.2 ⟨.W, by simp [Dir.vec, sub_eq_add_neg]⟩
  · exact mem_nbrs.2 ⟨.S, by simp [Dir.vec, sub_eq_add_neg]⟩

/-- `|J|` is `2𝒟(x) + 1` on the edge from `x` to its parent, and `1` on the edges between sites
neither of which is the parent of the other. -/
lemma abs_curr (pat : Pt 2 → Bool) (hfin : ∀ y, (desc pat y).Finite) {x y : Pt 2}
    (hy : y ∈ nbrs x) :
    |curr pat x y| = if par pat x = y then 2 * (N pat x : ℝ) + 1
      else if par pat y = x then 2 * (N pat y : ℝ) + 1 else 1 := by
  have h := term_eq pat hfin hy
  have hs : |(sgn pat x : ℝ)| = 1 := by
    rcases sgn_cases pat x with e | e <;> rw [e] <;> norm_num
  have key : |curr pat x y| = |(sgn pat x : ℝ) * curr pat x y| := by rw [abs_mul, hs, one_mul]
  rw [key, curr, h]
  split_ifs
  · exact abs_of_nonneg (by positivity)
  · rw [abs_neg]; exact abs_of_nonneg (by positivity)
  · norm_num

lemma one_le_abs_curr (pat : Pt 2 → Bool) (hfin : ∀ y, (desc pat y).Finite) {x y : Pt 2}
    (hy : y ∈ nbrs x) : 1 ≤ |curr pat x y| := by
  rw [abs_curr pat hfin hy]
  split_ifs <;> linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ N pat x),
    (Nat.cast_nonneg _ : (0 : ℝ) ≤ N pat y)]

lemma edgeA2_symm (pat : Pt 2 → Bool) (x y : Pt 2) : edgeA2 pat x y = edgeA2 pat y x := by
  unfold edgeA2 curr
  rw [edgeA_symm, ← neg_sub (hgt pat x), ← neg_sub (hgt2 pat x), mul_neg, neg_div_neg_eq]

lemma hgt_sub_ne (pat : Pt 2 → Bool) (hfin : ∀ y, (desc pat y).Finite) {x y : Pt 2}
    (hy : y ∈ nbrs x) : hgt pat y - hgt pat x ≠ 0 := by
  intro h0
  have := one_le_abs_curr pat hfin hy
  rw [curr, h0, mul_zero, abs_zero] at this
  linarith

/-- `h̃(y) - h̃(x)` has the sign of `h(y) - h(x)`, and `|h̃(y) - h̃(x)| < 1`. -/
lemma hgt2_sub (pat : Pt 2 → Bool) (x y : Pt 2) :
    (0 < hgt pat y - hgt pat x → 0 < hgt2 pat y - hgt2 pat x ∧ hgt2 pat y - hgt2 pat x < 1) ∧
      (hgt pat y - hgt pat x < 0 → hgt2 pat y - hgt2 pat x < 0 ∧ -1 < hgt2 pat y - hgt2 pat x) := by
  have h1 := abs_lt.1 (abs_phi_lt (hgt pat x))
  have h2 := abs_lt.1 (abs_phi_lt (hgt pat y))
  unfold hgt2
  refine ⟨fun hpos => ⟨sub_pos.2 (phi_strictMono (by linarith)), by linarith⟩,
    fun hneg => ⟨sub_neg.2 (phi_strictMono (by linarith)), by linarith⟩⟩

/-- `ã > |J| ≥ 1`. -/
lemma edgeA2_gt (pat : Pt 2 → Bool) (hfin : ∀ y, (desc pat y).Finite) {x y : Pt 2}
    (hy : y ∈ nbrs x) : |curr pat x y| < edgeA2 pat x y := by
  have ha := (edgeA_mem pat hfin x y).1
  obtain ⟨hP, hN⟩ := hgt2_sub pat x y
  unfold edgeA2
  rcases lt_or_gt_of_ne (hgt_sub_ne pat hfin hy) with hneg | hpos
  · obtain ⟨d1, d2⟩ := hN hneg
    have hJ : curr pat x y < 0 := mul_neg_of_pos_of_neg ha hneg
    rw [abs_of_neg hJ, lt_div_iff_of_neg d1]
    nlinarith [mul_pos (neg_pos.2 hJ) (show 0 < 1 + (hgt2 pat y - hgt2 pat x) by linarith)]
  · obtain ⟨d1, d2⟩ := hP hpos
    have hJ : 0 < curr pat x y := mul_pos ha hpos
    rw [abs_of_pos hJ, lt_div_iff₀ d1]
    nlinarith [mul_pos hJ (show 0 < 1 - (hgt2 pat y - hgt2 pat x) by linarith)]

/-- `ã(x, y)(h̃(y) - h̃(x)) = J(x, y)`. -/
lemma edgeA2_mul (pat : Pt 2 → Bool) (hfin : ∀ y, (desc pat y).Finite) {x y : Pt 2}
    (hy : y ∈ nbrs x) : edgeA2 pat x y * (hgt2 pat y - hgt2 pat x) = curr pat x y := by
  obtain ⟨hP, hN⟩ := hgt2_sub pat x y
  have hne : hgt2 pat y - hgt2 pat x ≠ 0 := by
    rcases lt_or_gt_of_ne (hgt_sub_ne pat hfin hy) with hneg | hpos
    · exact (hN hneg).1.ne
    · exact (hP hpos).1.ne'
  exact div_mul_cancel₀ _ hne

lemma cond2_eq (pat : Pt 2 → Bool) (hfin : ∀ y, (desc pat y).Finite) (x : Pt 2) (j : Fin 2) :
    cond2 pat x j = edgeA2 pat x (x + unitVec j) := by
  unfold cond2
  rw [if_pos ((one_le_abs_curr pat hfin (add_mem_nbrs x j)).trans
    (edgeA2_gt pat hfin (add_mem_nbrs x j)).le)]

/-- `Σ_y ã(x, y)(h̃(y) - h̃(x)) = Σ_y J(x, y) = 0`. -/
lemma harmonic2 (pat : Pt 2 → Bool) (hfin : ∀ y, (desc pat y).Finite) :
    CHarmonic (cond2 pat) (hgt2 pat) := by
  intro x
  rw [← harmonic pat hfin x]
  unfold condLap
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : x - unitVec j + unitVec j = x := sub_add_cancel _ _
  rw [cond2_eq pat hfin, cond2_eq pat hfin, e, edgeA2_symm pat (x - unitVec j),
    edgeA2_mul pat hfin (add_mem_nbrs x j), edgeA2_mul pat hfin (sub_mem_nbrs x j),
    cond_eq pat hfin, cond_eq pat hfin, e, edgeA_symm pat (x - unitVec j)]
  rfl

/-! ## Translations and measurability -/

lemma hgt2_sh (pat : Pt 2 → Bool) (t x : Pt 2) :
    hgt2 pat (x + (2 : ℤ) • t) = hgt2 (shPat t pat) x := by
  rw [hgt2, hgt2, hgt_sh]

lemma cond2_sh (pat : Pt 2 → Bool) (t x : Pt 2) (j : Fin 2) :
    cond2 pat (x + (2 : ℤ) • t) j = cond2 (shPat t pat) x j := by
  have e : x + (2 : ℤ) • t + unitVec j = (x + unitVec j) + (2 : ℤ) • t := by abel
  simp only [cond2, edgeA2, curr, e, edgeA_sh, hgt_sh, hgt2_sh]

lemma measurable_phi : Measurable phi := by
  unfold phi
  exact measurable_id.div (measurable_const.add (measurable_const.mul measurable_id.abs))

lemma measurable_hgt2 (x : Pt 2) : Measurable fun pat : Pt 2 → Bool => hgt2 pat x :=
  measurable_phi.comp (measurable_hgt x)

lemma measurable_cond2 (x : Pt 2) (j : Fin 2) :
    Measurable fun pat : Pt 2 → Bool => cond2 pat x j := by
  have hm : Measurable fun pat : Pt 2 → Bool => edgeA2 pat x (x + unitVec j) := by
    unfold edgeA2 curr
    exact ((measurable_edgeA _ _).mul ((measurable_hgt _).sub (measurable_hgt _))).div
      ((measurable_hgt2 _).sub (measurable_hgt2 _))
  unfold cond2
  exact Measurable.ite (measurableSet_le measurable_const hm) hm measurable_const

lemma measurable_hF2 (x : Pt 2) : Measurable fun ω => hF2 ω x :=
  measurable_liftF measurable_hgt2 x

lemma measurable_cF2 (x : Pt 2) (j : Fin 2) : Measurable fun ω => cF2 ω x j :=
  measurable_liftC measurable_cond2 x j

/-! ## The second example -/

/-- The pair `(ã, h̃)` is jointly stationary. -/
lemma stationary2 (z : Pt 2) :
    P.map (fun ω => (shiftC z (cF2 ω), shiftF z (hF2 ω))) = P.map (fun ω => (cF2 ω, hF2 ω)) :=
  stationary_lift cond2 hgt2 cond2_sh hgt2_sh measurable_cond2 measurable_hgt2 z

lemma one_le_cF2 (ω : Ωs) (x : Pt 2) (j : Fin 2) : 1 ≤ cF2 ω x j := by
  unfold cF2 liftC cond2
  split_ifs with h
  · exact h
  · exact le_rfl

lemma abs_hF2_lt (ω : Ωs) (x : Pt 2) : |hF2 ω x| < 1 / 2 := abs_phi_lt _

lemma harmonic_F2 (ω : Ωs) (hfin : ∀ x, (desc (patOf ω.1) x).Finite) :
    CHarmonic (cF2 ω) (hF2 ω) := fun x => by
  rw [show cF2 ω = liftC cond2 ω from rfl, show hF2 ω = liftF hgt2 ω from rfl, condLap_lift]
  exact harmonic2 _ hfin _

/-- `h̃ = φ ∘ h` is not constant, since `h` is not and `φ` is injective. -/
lemma nonconst2 (ω : Ωs) (hfin : ∀ x, (desc (patOf ω.1) x).Finite) :
    ∃ x, hF2 ω x ≠ hF2 ω 0 := by
  obtain ⟨x, hx⟩ := nonconst ω hfin
  exact ⟨x, fun e => hx (phi_strictMono.injective e)⟩

end StationaryHarmonic.Elliptic.Sharp
