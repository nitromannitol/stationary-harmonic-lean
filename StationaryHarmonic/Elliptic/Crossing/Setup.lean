import StationaryHarmonic.Elliptic.Walk
import StationaryHarmonic.Homogenization.SquareLattice

/-!
# The crossing estimate, step 0: the escape probability and the two sites on each perimeter

Helper file of `Elliptic/Crossing.lean`. For `Q = Q_{Rr}(x)`, the escape probability
`u = 1 - hitBefore c γ Q` is in `[0, 1]`, vanishes on `γ ∩ Q`, is `a`-harmonic on `Q ∖ γ` and
`a`-subharmonic on `Q` (from `Elliptic/Walk.lean`). On each perimeter `∂Q_j(x)` between the radii, the
connected set `γ` has a site (`exists_perim_of_connected`: the sup-distance changes by at most `1`
along a path), and the maximum principle (`Elliptic.min_principle`) gives a site where `u ≥ u(y)`
(`exists_perim_ge`).
-/

noncomputable section

open Finset

namespace StationaryHarmonic.Elliptic.CrossingAux

open StationaryHarmonic.Homogenization StationaryHarmonic.Homogenization.SqLat.Rec StationaryHarmonic.Elliptic

lemma supNorm_eq_nrm (z : Pt 2) : supNorm z = nrm z := rfl

lemma cond_pos {Λ : ℝ} (hΛ : 1 ≤ Λ) {c : Pt 2 → Fin 2 → ℝ} (hc : CondBounds Λ c) :
    ∀ x j, 0 < c x j :=
  fun x j => lt_of_lt_of_le (inv_pos.2 (by linarith)) (hc x j).1

lemma walkMean_const_sub (c : Pt 2 → Fin 2 → ℝ) (hc : ∀ x j, 0 < c x j) (a : ℝ)
    (f : Pt 2 → ℝ) (y : Pt 2) : walkMean c (fun z => a - f z) y = a - walkMean c f y := by
  have hpos := condSum_pos c hc y
  unfold walkMean
  field_simp
  simp only [condSum, Fin.sum_univ_two]
  ring

lemma walkMean_nonneg (c : Pt 2 → Fin 2 → ℝ) (hc : ∀ x j, 0 < c x j) (f : Pt 2 → ℝ)
    (hf : ∀ z, 0 ≤ f z) (y : Pt 2) : 0 ≤ walkMean c f y :=
  div_nonneg (Finset.sum_nonneg fun _ _ =>
    add_nonneg (mul_nonneg (hc _ _).le (hf _)) (mul_nonneg (hc _ _).le (hf _)))
    (condSum_pos c hc y).le

section Escape

variable (c : Pt 2 → Fin 2 → ℝ) (hc : ∀ x j, 0 < c x j) (γ Q : Set (Pt 2))

include hc in
lemma escape_mem (z : Pt 2) : 0 ≤ 1 - hitBefore c γ Q z ∧ 1 - hitBefore c γ Q z ≤ 1 := by
  have := stopProb_mem_Icc c hc (Q \ γ) (γ ∩ Q) z
  unfold hitBefore
  constructor <;> linarith [this.1, this.2]

lemma escape_zero {z : Pt 2} (hzγ : z ∈ γ) (hzQ : z ∈ Q) : 1 - hitBefore c γ Q z = 0 := by
  unfold hitBefore
  rw [stopProb_of_notMem c _ _ (fun h => h.2 hzγ), if_pos ⟨hzγ, hzQ⟩]
  ring

include hc in
lemma escape_harm {z : Pt 2} (hzQ : z ∈ Q) (hzγ : z ∉ γ) :
    walkMean c (fun w => 1 - hitBefore c γ Q w) z = 1 - hitBefore c γ Q z := by
  rw [walkMean_const_sub c hc]
  exact congrArg (fun t => 1 - t)
    (stopProb_harmonic c hc (Q \ γ) (γ ∩ Q) (show z ∈ Q \ γ from ⟨hzQ, hzγ⟩))

include hc in
lemma escape_sub {z : Pt 2} (hzQ : z ∈ Q) :
    1 - hitBefore c γ Q z ≤ walkMean c (fun w => 1 - hitBefore c γ Q w) z := by
  by_cases hzγ : z ∈ γ
  · rw [escape_zero c γ Q hzγ hzQ]
    exact walkMean_nonneg c hc _ (fun w => (escape_mem c hc γ Q w).1) z
  · rw [escape_harm c hc γ Q hzQ hzγ]

end Escape

/-- The Laplacian commutes with translations. -/
lemma condLap_shift (c : Pt 2 → Fin 2 → ℝ) (u : Pt 2 → ℝ) (x z : Pt 2) :
    condLap (fun w i => c (w + x) i) (fun w => u (w + x)) z = condLap c u (z + x) := by
  simp only [condLap, add_right_comm z (unitVec _) x, sub_add_eq_add_sub z (unitVec _) x]

lemma supNorm_adj {a b : Pt 2} (h : ZAdj a b) (x : Pt 2) :
    supNorm (b - x) ≤ supNorm (a - x) + 1 := by
  obtain ⟨i, hi | hi⟩ := h <;> subst hi <;> rw [supNorm_eq_nrm, supNorm_eq_nrm]
  · rw [show a + unitVec i - x = a - x + unitVec i by abel]
    exact (nrm_add_unit _ i).1
  · rw [show a - unitVec i - x = a - x - unitVec i by abel]
    exact nrm_sub_unit _ i

/-- A connected set from `Q_j(x)` to outside `Q_j(x)` has a site on the perimeter `∂Q_j(x)`. -/
lemma exists_perim_of_connected {γ : Set (Pt 2)} (hγ : ZConnected γ) {a b : Pt 2} (ha : a ∈ γ)
    (hb : b ∈ γ) (x : Pt 2) {j : ℕ} (haj : supNorm (a - x) ≤ j) (hbj : j ≤ supNorm (b - x)) :
    ∃ p ∈ γ, supNorm (p - x) = j := by
  have hpath := hγ a ha b hb
  clear hb
  revert hbj
  induction hpath with
  | refl => exact fun hbj => ⟨a, ha, le_antisymm haj hbj⟩
  | @tail b' c' _ hbc ih =>
    intro hcj
    by_cases h : j ≤ supNorm (b' - x)
    · exact ih h
    · have := supNorm_adj hbc.2.2 x
      exact ⟨c', hbc.2.1, by omega⟩

/-- The maximum principle on `Q_j(x)`: a function subharmonic on `Q_{j-1}(x)` takes at some site of
`∂Q_j(x)` a value at least its value at any site of `Q_j(x)`. -/
lemma exists_perim_ge (c : Pt 2 → Fin 2 → ℝ) (hc : ∀ x j, 0 < c x j) (u : Pt 2 → ℝ) (x : Pt 2)
    {j : ℕ} (hsub : ∀ z, supNorm (z - x) < j → u z ≤ walkMean c u z) {y : Pt 2}
    (hy : supNorm (y - x) ≤ j) : ∃ q, supNorm (q - x) = j ∧ u y ≤ u q := by
  classical
  set P : Finset (Pt 2) := ((cube 2 j).image (· + x)).filter (fun z => supNorm (z - x) = j)
    with hP
  have hmemP : ∀ z, z ∈ P ↔ supNorm (z - x) = j := by
    intro z
    simp only [hP, Finset.mem_filter, Finset.mem_image]
    refine ⟨fun h => h.2, fun h => ⟨⟨z - x, ?_, sub_add_cancel z x⟩, h⟩⟩
    rw [mem_cube_iff, ← supNorm_eq_nrm, h]
  have hPne : P.Nonempty := ⟨x + fun _ => (j : ℤ), by rw [hmemP]; simp [supNorm]⟩
  obtain ⟨q, hqP, hqmax⟩ := P.exists_max_image u hPne
  refine ⟨q, (hmemP q).1 hqP, ?_⟩
  by_cases hyj : supNorm (y - x) = j
  · exact hqmax y ((hmemP y).2 hyj)
  have hD : {z : Pt 2 | supNorm (z - x) < j}.Finite := by
    refine ((cube 2 j).image (· + x)).finite_toSet.subset fun z hz => ?_
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
    refine ⟨z - x, ?_, sub_add_cancel z x⟩
    rw [mem_cube_iff, ← supNorm_eq_nrm]
    exact le_of_lt hz
  have key := min_principle c hc _ hD (fun z => u q - u z) ?_ ?_ y
    (show supNorm (y - x) < j by omega)
  · linarith
  · intro z hz
    rw [walkMean_const_sub c hc]
    linarith [hsub z hz]
  · rintro z hz ⟨w, hw, hwz⟩
    have := supNorm_adj hwz x
    simp only [Set.mem_setOf_eq, not_lt] at hz hw
    have hzj : supNorm (z - x) = j := by omega
    linarith [hqmax z ((hmemP z).2 hzj)]

end StationaryHarmonic.Elliptic.CrossingAux
