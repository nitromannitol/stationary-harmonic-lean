import StationaryHarmonic.Homogenization.Planar
import StationaryHarmonic.Homogenization.Correctors
import StationaryHarmonic.Homogenization.FaceGraph

/-!
# Section 6.1: Lemmas 6.2–6.4 and Theorem 1.5(a)

Paper: Section 6.1: Lemmas 6.2, 6.3, 6.4, the proof of
Theorem 1.5(a), and Theorem 1.5(a) itself (stated in Section 1.3). The numbers in this file (Section 6.1, Lemmas 6.2 to 6.4) are those of the text this proof was first written from, not of the paper.

The proofs of Lemmas 6.2 and 6.3 fix a realization; `lemma_6_2_det` and `lemma_6_3_det` are those
deterministic statements, and `lemma_6_2`, `lemma_6_3` the almost sure forms. They use two facts,
proved as lemmas:

* `recurrence_liouville`: the random walk with conductances `c ≤ Λ` on `ℤ²` is recurrent (Levin–Peres,
  Theorem 9.12 (Rayleigh's monotonicity law), Proposition 21.6 and Example 21.8), in the form used:
  with optional stopping, a bounded subharmonic function is constant (proved below);
* `face_graph_three_connected` and `face_graph_no_K33` (proved in `FaceGraph.lean`): the graph `ℤ²`
  with one vertex added inside a face and joined to three of its vertices is 3-connected and, being
  planar, has no `K_{3,3}` minor, in the form used (three vertices, three disjoint connected sets
  each containing a neighbour of each).

In Lemmas 6.2–6.4 the harmonic coordinates `Φ` are hypotheses with the properties proved in
`Correctors.lean` (`eq_6_3`): `Φ(0) = 0`, `c`-harmonic coordinates, increments stationary jointly
with `(c, h)`, and (6.3) (`Sublinear`).

| Lean | Paper |
| --- | --- |
| `recurrence_liouville` | recurrence of the walk with conductances (Levin–Peres 9.12, 21.6, 21.8) and optional stopping |
| `lemma_6_2_det`, `lemma_6_2` | Lemma 6.2 |
| `lemma_6_3_det`, `lemma_6_3` | Lemma 6.3 |
| `lemma_6_4` | Lemma 6.4 |
| `theorem_1_5_a_corrector` | **Theorem 1.5(a)** |

Proof of `recurrence_liouville` (any correct proof of the cited fact is allowed): the analytic form of
recurrence, with no random walk. For `|f| ≤ B`, the test function `η² (f + B)` and summation by parts
give `Σ_e c_e (η(x)² + η(y)²) (f(y) - f(x))² ≤ 32 B² Λ E(η)` (a Caccioppoli inequality), and the
logarithmic cutoff `η = ψ(|x|_∞)` (harmonic numbers, shells of size `8r`) has energy `E(η) = O(1/H)`
with `H → ∞`. In Lemma 6.4, the countable set of `q` (the paper's `ℚ³`) is a countable dense subset
of `ℝ³`; the increments of `q · V` are a measurable function (line sums, `SqLat.Aff.recon`) of the
jointly stationary data `(c, h, incrField Φ)`.

Helpers are in the sub-namespaces `SqLat.Rec` (recurrence), `SqLat.Half` (Lemma 6.2), `SqLat.NC`
(Lemma 6.3), `SqLat.Aff` (Lemma 6.4) and `SqLat.Thm` (Theorem 1.5(a)).
-/

noncomputable section

open Finset MeasureTheory Filter

namespace StationaryHarmonic.Homogenization

namespace SqLat.Rec

/-- The sup norm `|x|_∞` of a site of `ℤ²`, as a natural number. -/
def nrm (x : Pt 2) : ℕ := max (x 0).natAbs (x 1).natAbs

lemma mem_cube_iff (x : Pt 2) (n : ℕ) : x ∈ cube 2 n ↔ nrm x ≤ n := by
  simp only [cube, Fintype.mem_piFinset, Finset.mem_Icc, Fin.forall_fin_two, nrm, max_le_iff]
  omega

lemma nrm_add_unit (x : Pt 2) (j : Fin 2) :
    nrm (x + unitVec j) ≤ nrm x + 1 ∧ nrm x ≤ nrm (x + unitVec j) + 1 := by
  fin_cases j <;> simp [nrm, unitVec] <;> omega

lemma nrm_sub_unit (x : Pt 2) (j : Fin 2) : nrm (x - unitVec j) ≤ nrm x + 1 := by
  fin_cases j <;> simp [nrm, unitVec] <;> omega

lemma card_cube2 (n : ℕ) : (cube 2 n).card = (2 * n + 1) ^ 2 := by
  simp only [cube, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  congr 1
  omega


lemma sum_shift (F : Pt 2 → ℝ) (S T : Finset (Pt 2)) (e : Pt 2) (hF : ∀ y ∉ S, F y = 0)
    (hST : ∀ y ∈ S, y - e ∈ T) : ∑ x ∈ T, F (x + e) = ∑ y ∈ S, F y := by
  refine Finset.sum_bij_ne_zero (fun a _ _ => a + e) ?_ ?_ ?_ ?_
  · intro a _ h2
    by_contra h
    exact h2 (hF _ h)
  · intro a₁ _ _ a₂ _ _ h
    exact add_right_cancel h
  · intro b hb hFb
    exact ⟨b - e, hST b hb, by simpa using hFb, by simp⟩
  · intro a _ _
    rfl

lemma sum_supp (F : Pt 2 → ℝ) (S T : Finset (Pt 2)) (hST : S ⊆ T) (hF : ∀ y ∉ S, F y = 0) :
    ∑ x ∈ T, F x = ∑ y ∈ S, F y :=
  (Finset.sum_subset hST (fun x _ hx => hF x hx)).symm

lemma cube_mono {m n : ℕ} (h : m ≤ n) : cube 2 m ⊆ cube 2 n := by
  intro x hx
  rw [mem_cube_iff] at hx ⊢
  omega

/-- Summation by parts on `ℤ²` for a test function supported in `Q_R`. -/
lemma sbp (c : Pt 2 → Fin 2 → ℝ) (φ g : Pt 2 → ℝ) (R : ℕ) (hφ : ∀ x ∉ cube 2 R, φ x = 0) :
    ∑ x ∈ cube 2 (R + 1), ∑ j, c x j * (φ (x + unitVec j) - φ x) * (g (x + unitVec j) - g x) =
      - ∑ x ∈ cube 2 R, φ x * condLap c g x := by
  set A : Fin 2 → Pt 2 → ℝ := fun j y =>
    c (y - unitVec j) j * (g y - g (y - unitVec j)) * φ y with hA
  set B : Fin 2 → Pt 2 → ℝ := fun j y => c y j * (g (y + unitVec j) - g y) * φ y with hB
  have hterm : ∀ x j, c x j * (φ (x + unitVec j) - φ x) * (g (x + unitVec j) - g x) =
      A j (x + unitVec j) - B j x := by
    intro x j
    simp only [hA, hB, add_sub_cancel_right]
    ring
  have hAs : ∀ j, ∑ x ∈ cube 2 (R + 1), A j (x + unitVec j) = ∑ y ∈ cube 2 R, A j y := by
    intro j
    refine sum_shift _ _ _ _ (fun y hy => by simp [hA, hφ y hy]) ?_
    intro y hy
    rw [mem_cube_iff] at hy ⊢
    have := nrm_sub_unit y j
    omega
  have hBs : ∀ j, ∑ x ∈ cube 2 (R + 1), B j x = ∑ y ∈ cube 2 R, B j y := by
    intro j
    exact sum_supp _ _ _ (cube_mono (Nat.le_succ R)) (fun y hy => by simp [hB, hφ y hy])
  calc ∑ x ∈ cube 2 (R + 1), ∑ j, c x j * (φ (x + unitVec j) - φ x) * (g (x + unitVec j) - g x)
      = ∑ j, (∑ x ∈ cube 2 (R + 1), A j (x + unitVec j) - ∑ x ∈ cube 2 (R + 1), B j x) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun x _ => hterm x j
    _ = ∑ j, (∑ y ∈ cube 2 R, A j y - ∑ y ∈ cube 2 R, B j y) := by
        simp only [hAs, hBs]
    _ = ∑ y ∈ cube 2 R, ∑ j, (A j y - B j y) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => (Finset.sum_sub_distrib _ _).symm
    _ = - ∑ x ∈ cube 2 R, φ x * condLap c g x := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun y _ => ?_
        simp only [hA, hB, condLap, Fin.sum_univ_two]
        ring

/-- The pointwise Caccioppoli inequality on one edge. -/
lemma pointwise (a b p q B : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 2 * B) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 2 * B) :
    (a ^ 2 + b ^ 2) / 4 * (q - p) ^ 2 - 8 * B ^ 2 * (b - a) ^ 2 ≤
      (b ^ 2 * q - a ^ 2 * p) * (q - p) := by
  set s := (p + q) / 2 with hs
  have key : (b ^ 2 * q - a ^ 2 * p) * (q - p) =
      (a ^ 2 + b ^ 2) / 2 * (q - p) ^ 2 + s * (b - a) * (b + a) * (q - p) := by
    rw [hs]; ring
  have h1 : 0 ≤ ((a + b) * (q - p) + 4 * s * (b - a)) ^ 2 := sq_nonneg _
  have h2 : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a - b)]
  have hs0 : 0 ≤ s := by rw [hs]; linarith
  have hs1 : s ≤ 2 * B := by rw [hs]; linarith
  have h3 : s ^ 2 ≤ 4 * B ^ 2 := by nlinarith
  have h4 := mul_le_mul_of_nonneg_right h2 (sq_nonneg (q - p))
  have h5 := mul_le_mul_of_nonneg_right h3 (sq_nonneg (b - a))
  rw [key]
  nlinarith

/-- The energy (Caccioppoli) bound for a nonnegative bounded subharmonic `h` and a cutoff `η`
supported in `Q_R`. -/
lemma energy_bound {Λ : ℝ} (hΛ : 0 < Λ) (c : Pt 2 → Fin 2 → ℝ) (hc : CondBounds Λ c) (h : Pt 2 → ℝ) (B : ℝ)
    (hh0 : ∀ x, 0 ≤ h x) (hh1 : ∀ x, h x ≤ 2 * B) (hsub : ∀ x, 0 ≤ condLap c h x)
    (η : Pt 2 → ℝ) (R : ℕ) (hη : ∀ x ∉ cube 2 R, η x = 0) :
    ∑ x ∈ cube 2 (R + 1), ∑ j, c x j * ((η x ^ 2 + η (x + unitVec j) ^ 2) / 4 *
        (h (x + unitVec j) - h x) ^ 2) ≤
      8 * B ^ 2 * Λ * ∑ x ∈ cube 2 (R + 1), ∑ j, (η (x + unitVec j) - η x) ^ 2 := by
  set φ : Pt 2 → ℝ := fun x => η x ^ 2 * h x with hφ
  have hφs : ∀ x ∉ cube 2 R, φ x = 0 := fun x hx => by simp [hφ, hη x hx]
  have hsbp := sbp c φ h R hφs
  have hnn : 0 ≤ ∑ x ∈ cube 2 R, φ x * condLap c h x :=
    Finset.sum_nonneg fun x _ => mul_nonneg (mul_nonneg (sq_nonneg _) (hh0 x)) (hsub x)
  have hle : ∑ x ∈ cube 2 (R + 1), ∑ j, c x j * (φ (x + unitVec j) - φ x) *
      (h (x + unitVec j) - h x) ≤ 0 := by linarith
  have hpt : ∀ x j, c x j * ((η x ^ 2 + η (x + unitVec j) ^ 2) / 4 *
        (h (x + unitVec j) - h x) ^ 2) - 8 * B ^ 2 * (c x j * (η (x + unitVec j) - η x) ^ 2) ≤
      c x j * (φ (x + unitVec j) - φ x) * (h (x + unitVec j) - h x) := by
    intro x j
    have hcpos : 0 < c x j := lt_of_lt_of_le (inv_pos.2 hΛ) (hc x j).1
    have := pointwise (η x) (η (x + unitVec j)) (h x) (h (x + unitVec j)) B (hh0 x) (hh1 x)
      (hh0 _) (hh1 _)
    have := mul_le_mul_of_nonneg_left this hcpos.le
    simp only [hφ]
    nlinarith
  have hsum := Finset.sum_le_sum fun x (_ : x ∈ cube 2 (R + 1)) =>
    Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin 2))) => hpt x j
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  have hcL : ∑ x ∈ cube 2 (R + 1), ∑ j, c x j * (η (x + unitVec j) - η x) ^ 2 ≤
      Λ * ∑ x ∈ cube 2 (R + 1), ∑ j, (η (x + unitVec j) - η x) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hc x j).2 (sq_nonneg _)
  have hB : 0 ≤ 8 * B ^ 2 := by positivity
  have := mul_le_mul_of_nonneg_left hcL hB
  nlinarith

/-! ### The cutoff with small energy -/

/-- The weight `1/(k+1)` for `k ≥ R₀`. -/
def wt (R₀ k : ℕ) : ℝ := if R₀ ≤ k then 1 / ((k : ℝ) + 1) else 0

/-- `H = Σ_{R₀ ≤ k < R₁} 1/(k+1)`. -/
def harm (R₀ R₁ : ℕ) : ℝ := ∑ k ∈ Finset.Ico R₀ R₁, 1 / ((k : ℝ) + 1)

/-- The radial profile: `1` up to `R₀`, `0` from `R₁` on. -/
def psi (R₀ R₁ r : ℕ) : ℝ := (∑ k ∈ Finset.Ico r R₁, wt R₀ k) / harm R₀ R₁

/-- Its decrements. -/
def dec (R₀ R₁ r : ℕ) : ℝ := psi R₀ R₁ r - psi R₀ R₁ (r + 1)

lemma wt_nonneg (R₀ k : ℕ) : 0 ≤ wt R₀ k := by
  unfold wt; split_ifs <;> positivity

lemma wt_le (R₀ k : ℕ) : ((k : ℝ) + 1) * wt R₀ k ≤ 1 := by
  unfold wt
  split_ifs
  · rw [mul_one_div_cancel (by positivity)]
  · simp

lemma psi_nonneg (R₀ R₁ r : ℕ) (hH : 0 < harm R₀ R₁) : 0 ≤ psi R₀ R₁ r :=
  div_nonneg (Finset.sum_nonneg fun k _ => wt_nonneg R₀ k) hH.le

lemma psi_eq_one (R₀ R₁ r : ℕ) (hH : 0 < harm R₀ R₁) (hr : r ≤ R₀) (h01 : R₀ ≤ R₁) :
    psi R₀ R₁ r = 1 := by
  unfold psi
  rw [← Finset.sum_Ico_consecutive _ hr h01]
  have h1 : ∑ k ∈ Finset.Ico r R₀, wt R₀ k = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Finset.mem_Ico] at hk
    simp [wt, show ¬ R₀ ≤ k by omega]
  have h2 : ∑ k ∈ Finset.Ico R₀ R₁, wt R₀ k = harm R₀ R₁ := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_Ico] at hk
    simp [wt, hk.1]
  rw [h1, h2, zero_add, div_self hH.ne']

lemma psi_eq_zero (R₀ R₁ r : ℕ) (hr : R₁ ≤ r) : psi R₀ R₁ r = 0 := by
  unfold psi
  rw [Finset.Ico_eq_empty (by omega)]
  simp

lemma dec_eq (R₀ R₁ r : ℕ) :
    dec R₀ R₁ r = (if r < R₁ then wt R₀ r else 0) / harm R₀ R₁ := by
  unfold dec psi
  split_ifs with h
  · rw [Finset.sum_eq_sum_Ico_succ_bot h, add_div, add_sub_cancel_right]
  · rw [Finset.Ico_eq_empty (by omega), Finset.Ico_eq_empty (by omega)]
    simp

lemma dec_nonneg (R₀ R₁ r : ℕ) (hH : 0 < harm R₀ R₁) : 0 ≤ dec R₀ R₁ r := by
  rw [dec_eq]
  refine div_nonneg ?_ hH.le
  split_ifs
  · exact wt_nonneg _ _
  · exact le_refl _

lemma dec_le (R₀ R₁ r : ℕ) (hH : 0 < harm R₀ R₁) :
    ((r : ℝ) + 1) * dec R₀ R₁ r ≤ 1 / harm R₀ R₁ := by
  rw [dec_eq, mul_div_assoc', div_le_div_iff_of_pos_right hH]
  split_ifs
  · exact wt_le _ _
  · simp

lemma dec_zero (R₀ R₁ : ℕ) (h : 1 ≤ R₀) : dec R₀ R₁ 0 = 0 := by
  rw [dec_eq]
  simp [wt, show ¬ R₀ ≤ 0 by omega]

lemma sum_dec_le (R₀ R₁ n : ℕ) (hH : 0 < harm R₀ R₁) (h01 : R₀ ≤ R₁) :
    ∑ r ∈ Finset.range n, dec R₀ R₁ r ≤ 1 := by
  unfold dec
  rw [Finset.sum_range_sub', psi_eq_one R₀ R₁ 0 hH (Nat.zero_le _) h01]
  linarith [psi_nonneg R₀ R₁ n hH]

lemma dec_sq_le (R₀ R₁ r : ℕ) (hH : 0 < harm R₀ R₁) :
    ((r : ℝ) + 1) * dec R₀ R₁ r ^ 2 ≤ dec R₀ R₁ r / harm R₀ R₁ := by
  have h1 := dec_le R₀ R₁ r hH
  have h2 := dec_nonneg R₀ R₁ r hH
  calc ((r : ℝ) + 1) * dec R₀ R₁ r ^ 2 = (((r : ℝ) + 1) * dec R₀ R₁ r) * dec R₀ R₁ r := by ring
    _ ≤ 1 / harm R₀ R₁ * dec R₀ R₁ r := mul_le_mul_of_nonneg_right h1 h2
    _ = dec R₀ R₁ r / harm R₀ R₁ := by ring

/-- The difference of the profile at the norms of two neighbours. -/
lemma psi_diff_sq (R₀ R₁ : ℕ) (m n : ℕ) (h1 : n ≤ m + 1) (h2 : m ≤ n + 1) :
    (psi R₀ R₁ n - psi R₀ R₁ m) ^ 2 ≤ dec R₀ R₁ m ^ 2 + dec R₀ R₁ (m - 1) ^ 2 := by
  rcases (show n = m + 1 ∨ n = m ∨ n + 1 = m by omega) with h | h | h
  · subst h
    have : psi R₀ R₁ (m + 1) - psi R₀ R₁ m = - dec R₀ R₁ m := by unfold dec; ring
    rw [this, neg_sq]
    nlinarith [sq_nonneg (dec R₀ R₁ (m - 1))]
  · subst h
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    positivity
  · subst h
    have : psi R₀ R₁ n - psi R₀ R₁ (n + 1) = dec R₀ R₁ (n + 1 - 1) := by
      simp only [Nat.add_sub_cancel]; rfl
    rw [this]
    nlinarith [sq_nonneg (dec R₀ R₁ (n + 1))]

lemma card_shell (M r : ℕ) : ((cube 2 M).filter (fun x => nrm x = r)).card ≤ 8 * r + 1 := by
  rcases Nat.eq_zero_or_pos r with hr | hr
  · subst hr
    calc ((cube 2 M).filter (fun x => nrm x = 0)).card ≤ (cube 2 0).card := by
          refine Finset.card_le_card fun x hx => ?_
          rw [Finset.mem_filter] at hx
          rw [mem_cube_iff]; omega
      _ = 8 * 0 + 1 := by rw [card_cube2]; norm_num
  · obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    calc ((cube 2 M).filter (fun x => nrm x = s + 1)).card ≤ (cube 2 (s + 1) \ cube 2 s).card := by
          refine Finset.card_le_card fun x hx => ?_
          rw [Finset.mem_filter] at hx
          rw [Finset.mem_sdiff, mem_cube_iff, mem_cube_iff]; omega
      _ = (2 * (s + 1) + 1) ^ 2 - (2 * s + 1) ^ 2 := by
          rw [Finset.card_sdiff_of_subset (cube_mono (Nat.le_succ s)), card_cube2, card_cube2]
      _ ≤ 8 * (s + 1) + 1 := by
          have : (2 * (s + 1) + 1) ^ 2 = (2 * s + 1) ^ 2 + 8 * (s + 1) := by ring
          rw [this, Nat.add_sub_cancel_left]; omega

lemma shell_sum (M : ℕ) (G : ℕ → ℝ) (hG : ∀ r, 0 ≤ G r) :
    ∑ x ∈ cube 2 M, G (nrm x) ≤ ∑ r ∈ Finset.range (M + 1), ((8 : ℝ) * r + 1) * G r := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := nrm) (t := Finset.range (M + 1))
    (fun x hx => by rw [Finset.mem_range]; rw [mem_cube_iff] at hx; omega)]
  refine Finset.sum_le_sum fun r _ => ?_
  rw [Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.1 hx).2]), Finset.sum_const,
    nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hG r)
  have := card_shell M r
  exact_mod_cast this

lemma cutoff_energy (R₀ R₁ M : ℕ) (hH : 0 < harm R₀ R₁) (h01 : R₀ ≤ R₁) (hR₀ : 1 ≤ R₀) :
    ∑ x ∈ cube 2 M, ∑ j, (psi R₀ R₁ (nrm (x + unitVec j)) - psi R₀ R₁ (nrm x)) ^ 2 ≤
      34 / harm R₀ R₁ := by
  set H := harm R₀ R₁
  set G : ℕ → ℝ := fun r => dec R₀ R₁ r ^ 2 + dec R₀ R₁ (r - 1) ^ 2 with hGdef
  have hG : ∀ r, 0 ≤ G r := fun r => by positivity
  have step1 : ∑ x ∈ cube 2 M, ∑ j, (psi R₀ R₁ (nrm (x + unitVec j)) - psi R₀ R₁ (nrm x)) ^ 2 ≤
      ∑ x ∈ cube 2 M, 2 * G (nrm x) := by
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Fin.sum_univ_two, two_mul]
    have h0 := nrm_add_unit x 0
    have h1 := nrm_add_unit x 1
    exact add_le_add (psi_diff_sq R₀ R₁ _ _ h0.1 h0.2) (psi_diff_sq R₀ R₁ _ _ h1.1 h1.2)
  have step2 := shell_sum M G hG
  have hA : ∑ r ∈ Finset.range (M + 1), ((8 : ℝ) * r + 1) * dec R₀ R₁ r ^ 2 ≤ 8 / H := by
    calc ∑ r ∈ Finset.range (M + 1), ((8 : ℝ) * r + 1) * dec R₀ R₁ r ^ 2
        ≤ ∑ r ∈ Finset.range (M + 1), 8 * (dec R₀ R₁ r / H) := by
          refine Finset.sum_le_sum fun r _ => ?_
          have := dec_sq_le R₀ R₁ r hH
          have : 0 ≤ dec R₀ R₁ r ^ 2 := sq_nonneg _
          nlinarith
      _ = 8 / H * ∑ r ∈ Finset.range (M + 1), dec R₀ R₁ r := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
      _ ≤ 8 / H * 1 := mul_le_mul_of_nonneg_left (sum_dec_le R₀ R₁ _ hH h01) (by positivity)
      _ = 8 / H := mul_one _
  have hB : ∑ r ∈ Finset.range (M + 1), ((8 : ℝ) * r + 1) * dec R₀ R₁ (r - 1) ^ 2 ≤ 9 / H := by
    rw [Finset.sum_range_succ']
    simp only [Nat.add_sub_cancel, Nat.zero_sub, dec_zero R₀ R₁ hR₀]
    calc ∑ r ∈ Finset.range M, ((8 : ℝ) * ↑(r + 1) + 1) * dec R₀ R₁ r ^ 2 +
          ((8 : ℝ) * ↑(0 : ℕ) + 1) * 0 ^ 2
        ≤ ∑ r ∈ Finset.range M, 9 * (dec R₀ R₁ r / H) := by
          simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
          refine Finset.sum_le_sum fun r _ => ?_
          have := dec_sq_le R₀ R₁ r hH
          have : 0 ≤ dec R₀ R₁ r ^ 2 := sq_nonneg _
          push_cast
          nlinarith
      _ = 9 / H * ∑ r ∈ Finset.range M, dec R₀ R₁ r := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
      _ ≤ 9 / H * 1 := mul_le_mul_of_nonneg_left (sum_dec_le R₀ R₁ _ hH h01) (by positivity)
      _ = 9 / H := mul_one _
  have hsplit : ∑ r ∈ Finset.range (M + 1), ((8 : ℝ) * r + 1) * G r =
      ∑ r ∈ Finset.range (M + 1), ((8 : ℝ) * r + 1) * dec R₀ R₁ r ^ 2 +
        ∑ r ∈ Finset.range (M + 1), ((8 : ℝ) * r + 1) * dec R₀ R₁ (r - 1) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [hGdef]; ring
  rw [← Finset.mul_sum] at step1
  have : 34 / H = 2 * (8 / H + 9 / H) := by ring
  rw [this]
  linarith

/-- Recurrence of `ℤ²` in the analytic form: cutoffs equal to `1` on `Q_{R₀}` with arbitrarily small
Dirichlet energy (the logarithmic cutoff, via the divergence of the harmonic series). -/
lemma exists_cutoff (R₀ : ℕ) (hR₀ : 1 ≤ R₀) (ε : ℝ) (hε : 0 < ε) :
    ∃ R : ℕ, ∃ η : Pt 2 → ℝ, (∀ x, nrm x ≤ R₀ → η x = 1) ∧ (∀ x ∉ cube 2 R, η x = 0) ∧
      ∀ M, ∑ x ∈ cube 2 M, ∑ j, (η (x + unitVec j) - η x) ^ 2 ≤ ε := by
  have ht := Filter.tendsto_atTop.1 Real.tendsto_sum_range_one_div_nat_succ_atTop
    (34 / ε + 1 + ∑ i ∈ Finset.range R₀, (1 / ((i : ℝ) + 1)))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 ht
  set n := max N R₀
  have hn := hN n (le_max_left _ _)
  have h01 : R₀ ≤ n := le_max_right _ _
  have hharm : harm R₀ n = ∑ i ∈ Finset.range n, (1 / ((i : ℝ) + 1)) -
      ∑ i ∈ Finset.range R₀, (1 / ((i : ℝ) + 1)) := Finset.sum_Ico_eq_sub _ h01
  have hHge : 34 / ε + 1 ≤ harm R₀ n := by rw [hharm]; linarith
  have hpos : 0 < 34 / ε := by positivity
  have hH : 0 < harm R₀ n := by linarith
  refine ⟨n, fun x => psi R₀ n (nrm x), fun x hx => psi_eq_one R₀ n _ hH hx h01,
    fun x hx => psi_eq_zero R₀ n _ ?_, fun M => ?_⟩
  · rw [mem_cube_iff] at hx; omega
  · refine (cutoff_energy R₀ n M hH h01 hR₀).trans ?_
    rw [div_le_iff₀ hH]
    have : 34 / ε * ε = 34 := div_mul_cancel₀ _ hε.ne'
    nlinarith

lemma line_const (f : Pt 2 → ℝ) (hedge : ∀ x j, f (x + unitVec j) = f x) (x : Pt 2) (j : Fin 2)
    (k : ℤ) : f (x + k • unitVec j) = f x := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih => rw [add_smul, one_smul, ← add_assoc, hedge, ih]
  | pred k ih =>
    calc f (x + (-(k : ℤ) - 1) • unitVec j) = f (x + (-(k : ℤ) - 1) • unitVec j + unitVec j) :=
          (hedge _ j).symm
      _ = f (x + (-(k : ℤ)) • unitVec j) := by
          congr 1
          rw [sub_smul, one_smul]
          abel
      _ = f x := ih

end SqLat.Rec

open SqLat.Rec in
/-- Proof of Lemma 6.2: the random walk with conductances `c ≤ Λ` on `ℤ²` is recurrent, by
Rayleigh's monotonicity law and the recurrence of simple random walk on `ℤ²` (Levin–Peres,
Theorem 9.12, Proposition 21.6 and Example 21.8); with optional stopping, every bounded function
that is subharmonic for `c` (`Σ_{y∼x} c(x,y)(f(y) - f(x)) ≥ 0` everywhere) is constant. -/
theorem recurrence_liouville {Λ : ℝ} (hΛ : 1 ≤ Λ) (c : Pt 2 → Fin 2 → ℝ) (hc : CondBounds Λ c)
    (f : Pt 2 → ℝ) (hfb : ∃ B : ℝ, ∀ x, |f x| ≤ B) (hsub : ∀ x, 0 ≤ condLap c f x) :
    ∀ x, f x = f 0 := by
  obtain ⟨B, hB⟩ := hfb
  have hΛ0 : 0 < Λ := by linarith
  set h : Pt 2 → ℝ := fun x => f x + B with hdef
  have hh0 : ∀ x, 0 ≤ h x := fun x => by
    have := (abs_le.1 (hB x)).1; simp only [hdef]; linarith
  have hh1 : ∀ x, h x ≤ 2 * B := fun x => by
    have := (abs_le.1 (hB x)).2; simp only [hdef]; linarith
  have hlap : ∀ x, condLap c h x = condLap c f x := by
    intro x; simp only [condLap, hdef, add_sub_add_right_eq_sub]
  have hsubh : ∀ x, 0 ≤ condLap c h x := fun x => (hlap x).symm ▸ hsub x
  have hedge : ∀ x j, f (x + unitVec j) = f x := by
    intro x₀ j₀
    set Δ := h (x₀ + unitVec j₀) - h x₀ with hΔ
    set K := 8 * B ^ 2 * Λ with hK
    have hK0 : 0 ≤ K := by positivity
    have key : ∀ ε > 0, Λ⁻¹ / 2 * Δ ^ 2 ≤ K * ε := by
      intro ε hε
      obtain ⟨R, η, h1, h0, hE⟩ := exists_cutoff (max 1 (max (nrm x₀) (nrm (x₀ + unitVec j₀))))
        (le_max_left _ _) ε hε
      have hen := energy_bound hΛ0 c hc h B hh0 hh1 hsubh η R h0
      have hη0 : η x₀ = 1 := h1 x₀ (le_trans (le_max_left _ _) (le_max_right _ _))
      have hη1 : η (x₀ + unitVec j₀) = 1 :=
        h1 _ (le_trans (le_max_right _ _) (le_max_right _ _))
      have hx₀ : x₀ ∈ cube 2 (R + 1) := by
        refine cube_mono (Nat.le_succ R) ?_
        by_contra hn
        rw [h0 x₀ hn] at hη0
        exact zero_ne_one hη0
      have hcpos : ∀ x j, 0 < c x j := fun x j => lt_of_lt_of_le (inv_pos.2 hΛ0) (hc x j).1
      have hnn : ∀ x j, 0 ≤ c x j * ((η x ^ 2 + η (x + unitVec j) ^ 2) / 4 *
          (h (x + unitVec j) - h x) ^ 2) := fun x j => by
        have := hcpos x j; positivity
      have hsingle : c x₀ j₀ * ((η x₀ ^ 2 + η (x₀ + unitVec j₀) ^ 2) / 4 * Δ ^ 2) ≤
          ∑ x ∈ cube 2 (R + 1), ∑ j, c x j * ((η x ^ 2 + η (x + unitVec j) ^ 2) / 4 *
            (h (x + unitVec j) - h x) ^ 2) := by
        refine le_trans ?_ (Finset.single_le_sum (fun x _ => Finset.sum_nonneg
          (fun j _ => hnn x j)) hx₀)
        exact Finset.single_le_sum (f := fun j => c x₀ j * ((η x₀ ^ 2 + η (x₀ + unitVec j) ^ 2) /
          4 * (h (x₀ + unitVec j) - h x₀) ^ 2)) (fun j _ => hnn x₀ j) (Finset.mem_univ j₀)
      rw [hη0, hη1] at hsingle
      have hcl := (hc x₀ j₀).1
      have hE' := mul_le_mul_of_nonneg_left (hE (R + 1)) hK0
      have hΔ2 : 0 ≤ Δ ^ 2 := sq_nonneg _
      have : Λ⁻¹ / 2 * Δ ^ 2 ≤ c x₀ j₀ * ((1 ^ 2 + 1 ^ 2) / 4 * Δ ^ 2) := by
        have : (1 : ℝ) ^ 2 + 1 ^ 2 = 2 := by norm_num
        rw [this]
        nlinarith
      linarith
    have hΔ0 : Δ = 0 := by
      by_contra hne
      have hX : 0 < Λ⁻¹ / 2 * Δ ^ 2 := by
        have := inv_pos.2 hΛ0
        have : 0 < Δ ^ 2 := by positivity
        positivity
      set X := Λ⁻¹ / 2 * Δ ^ 2
      have hε : 0 < X / (K + 1) := by positivity
      have := key _ hε
      have : K * (X / (K + 1)) < X := by
        rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
        nlinarith
      linarith
    have : Δ = f (x₀ + unitVec j₀) - f x₀ := by simp only [hΔ, hdef]; ring
    linarith
  intro x
  have hx : x = (0 + x 0 • unitVec 0) + x 1 • unitVec 1 := by
    ext i; fin_cases i <;> simp [unitVec]
  calc f x = f ((0 + x 0 • unitVec 0) + x 1 • unitVec 1) := by rw [← hx]
    _ = f 0 := by rw [line_const f hedge, line_const f hedge]

namespace SqLat.Half

/-! ### The sup norm and linear functionals on `ℤ²` -/

/-- The sup norm `|x|_∞ = max(|x₁|, |x₂|)` of a site of `ℤ²`, as a real number. -/
def supN (x : Pt 2) : ℝ := max |(x 0 : ℝ)| |(x 1 : ℝ)|

theorem supN_nonneg (x : Pt 2) : 0 ≤ supN x := le_max_of_le_left (abs_nonneg _)

theorem abs_le_supN (x : Pt 2) (k : Fin 2) : |(x k : ℝ)| ≤ supN x := by
  fin_cases k
  · exact le_max_left _ _
  · exact le_max_right _ _

theorem mem_cube_iff (x : Pt 2) (n : ℕ) : x ∈ cube 2 n ↔ supN x ≤ n := by
  simp only [cube, Fintype.mem_piFinset, Finset.mem_Icc, Fin.forall_fin_two, supN, max_le_iff,
    abs_le]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨⟨by exact_mod_cast h1, by exact_mod_cast h2⟩, by exact_mod_cast h3,
      by exact_mod_cast h4⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨⟨by exact_mod_cast h1, by exact_mod_cast h2⟩, by exact_mod_cast h3,
      by exact_mod_cast h4⟩

theorem supN_add_le (x y : Pt 2) : supN (x + y) ≤ supN x + supN y := by
  unfold supN
  simp only [Pi.add_apply, Int.cast_add]
  apply max_le
  · calc |(x 0 : ℝ) + y 0| ≤ |(x 0 : ℝ)| + |(y 0 : ℝ)| := abs_add_le _ _
      _ ≤ _ := add_le_add (le_max_left _ _) (le_max_left _ _)
  · calc |(x 1 : ℝ) + y 1| ≤ |(x 1 : ℝ)| + |(y 1 : ℝ)| := abs_add_le _ _
      _ ≤ _ := add_le_add (le_max_right _ _) (le_max_right _ _)

theorem supN_sub_le (x y : Pt 2) : supN (x - y) ≤ supN x + supN y := by
  unfold supN
  simp only [Pi.sub_apply, Int.cast_sub]
  apply max_le
  · calc |(x 0 : ℝ) - y 0| ≤ |(x 0 : ℝ)| + |(y 0 : ℝ)| := abs_sub _ _
      _ ≤ _ := add_le_add (le_max_left _ _) (le_max_left _ _)
  · calc |(x 1 : ℝ) - y 1| ≤ |(x 1 : ℝ)| + |(y 1 : ℝ)| := abs_sub _ _
      _ ≤ _ := add_le_add (le_max_right _ _) (le_max_right _ _)

theorem supN_smul_le (n : ℤ) (x : Pt 2) : supN (n • x) ≤ |(n : ℝ)| * supN x := by
  unfold supN
  simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, abs_mul]
  apply max_le
  · exact mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg _)
  · exact mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg _)

theorem supN_unitVec_le (i : Fin 2) : supN (unitVec i) ≤ 1 := by
  unfold supN; fin_cases i <;> simp [unitVec]

theorem supN_dir_le (s : ℤ) (hs : s = 1 ∨ s = -1) (i : Fin 2) : supN (s • unitVec i) ≤ 1 := by
  rcases hs with rfl | rfl
  · rw [one_smul]; exact supN_unitVec_le i
  · unfold supN; fin_cases i <;> simp [unitVec]

theorem supN_natsmul_le (j : ℕ) (e : Pt 2) (he : supN e ≤ 1) : supN ((j : ℤ) • e) ≤ j := by
  calc supN ((j : ℤ) • e) ≤ |((j : ℤ) : ℝ)| * supN e := supN_smul_le _ _
    _ ≤ |((j : ℤ) : ℝ)| * 1 := mul_le_mul_of_nonneg_left he (abs_nonneg _)
    _ = j := by simp

theorem natAbs_eq_supN (y : Pt 2) :
    ((max (y 0).natAbs (y 1).natAbs : ℕ) : ℝ) = supN y := by
  simp only [supN, Nat.cast_max]
  rw [Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs]

/-- `b · x` for a site `x ∈ ℤ²`. -/
def bdot (b : Fin 2 → ℝ) (x : Pt 2) : ℝ := b 0 * x 0 + b 1 * x 1

/-- `b · Φ(x)`. -/
def bPhi (b : Fin 2 → ℝ) (Φ : Pt 2 → Fin 2 → ℝ) (x : Pt 2) : ℝ := b 0 * Φ x 0 + b 1 * Φ x 1

theorem bdot_add (b : Fin 2 → ℝ) (x y : Pt 2) : bdot b (x + y) = bdot b x + bdot b y := by
  unfold bdot; simp only [Pi.add_apply, Int.cast_add]; ring

theorem bdot_sub (b : Fin 2 → ℝ) (x y : Pt 2) : bdot b (x - y) = bdot b x - bdot b y := by
  unfold bdot; simp only [Pi.sub_apply, Int.cast_sub]; ring

theorem bdot_smul (b : Fin 2 → ℝ) (n : ℤ) (x : Pt 2) : bdot b (n • x) = n * bdot b x := by
  unfold bdot; simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul]; ring

theorem bdot_unitVec (b : Fin 2 → ℝ) (i : Fin 2) : bdot b (unitVec i) = b i := by
  fin_cases i <;> simp [bdot, unitVec]

/-! ### (6.3) in the form of an affine bound -/

/-- **Reusable helper (a).** From (6.3): for every `ε > 0` there is `C ≥ 0` with
`|Φ(x)_k - x_k| ≤ ε |x|_∞ + C` for every site `x` and coordinate `k`. -/
theorem sublinear_bound {Φ : Pt 2 → Fin 2 → ℝ} (hsub : Sublinear Φ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x k, |Φ x k - x k| ≤ ε * supN x + C := by
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.1 (hsub ε hε)
  refine ⟨ε * n₀, by positivity, fun x k => ?_⟩
  set m : ℕ := max (x 0).natAbs (x 1).natAbs
  have hm : (m : ℝ) = supN x := natAbs_eq_supN x
  have hx : x ∈ cube 2 (max n₀ m) := by
    rw [mem_cube_iff, ← hm]; exact_mod_cast le_max_right _ _
  have h1 := hn₀ (max n₀ m) (le_max_left _ _) x hx
  have h2 : |Φ x k - x k| ≤ euclNorm (fun k => Φ x k - (x k : ℝ)) := by
    unfold euclNorm
    apply Real.abs_le_sqrt
    rw [Fin.sum_univ_two]
    fin_cases k
    · simp only [Fin.zero_eta, Fin.isValue]; nlinarith [sq_nonneg (Φ x 1 - x 1)]
    · simp only [Fin.mk_one, Fin.isValue]; nlinarith [sq_nonneg (Φ x 0 - x 0)]
  have h3 : ((max n₀ m : ℕ) : ℝ) ≤ n₀ + supN x := by
    rw [← hm]; push_cast
    exact max_le (by linarith [Nat.cast_nonneg (α := ℝ) m])
      (by linarith [Nat.cast_nonneg (α := ℝ) n₀])
  calc |Φ x k - x k| ≤ ε * ((max n₀ m : ℕ) : ℝ) := h2.trans h1
    _ ≤ ε * (n₀ + supN x) := mul_le_mul_of_nonneg_left h3 hε.le
    _ = ε * supN x + ε * n₀ := by ring

/-- (6.3) for a linear functional `β` with `|β_k| ≤ 1`: `|β · Φ(x) - β · x| ≤ ε |x|_∞ + C`. -/
theorem sublinear_lin_bound {Φ : Pt 2 → Fin 2 → ℝ} (hsub : Sublinear Φ) (β : Fin 2 → ℝ)
    (hβ : ∀ k, |β k| ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |bPhi β Φ x - bdot β x| ≤ ε * supN x + C := by
  obtain ⟨C, hC, h⟩ := sublinear_bound hsub (half_pos hε)
  refine ⟨2 * C, by positivity, fun x => ?_⟩
  have e : bPhi β Φ x - bdot β x = β 0 * (Φ x 0 - x 0) + β 1 * (Φ x 1 - x 1) := by
    unfold bPhi bdot; ring
  rw [e]
  calc _ ≤ |β 0 * (Φ x 0 - x 0)| + |β 1 * (Φ x 1 - x 1)| := abs_add_le _ _
    _ = |β 0| * |Φ x 0 - x 0| + |β 1| * |Φ x 1 - x 1| := by rw [abs_mul, abs_mul]
    _ ≤ 1 * (ε / 2 * supN x + C) + 1 * (ε / 2 * supN x + C) :=
        add_le_add (mul_le_mul (hβ 0) (h x 0) (abs_nonneg _) zero_le_one)
          (mul_le_mul (hβ 1) (h x 1) (abs_nonneg _) zero_le_one)
    _ = ε * supN x + 2 * C := by ring

/-! ### The weighted Laplacian on `ℤ²` -/

theorem condLap_mono (c : Pt 2 → Fin 2 → ℝ) (hc : ∀ x j, 0 < c x j) (f g : Pt 2 → ℝ) (x : Pt 2)
    (h0 : f x = g x)
    (h : ∀ j, f (x + unitVec j) ≤ g (x + unitVec j) ∧ f (x - unitVec j) ≤ g (x - unitVec j)) :
    condLap c f x ≤ condLap c g x := by
  unfold condLap; simp only [Fin.sum_univ_two]; rw [h0]
  have a1 := mul_le_mul_of_nonneg_left (sub_le_sub_right (h 0).1 (g x)) (hc x 0).le
  have a2 := mul_le_mul_of_nonneg_left (sub_le_sub_right (h 0).2 (g x)) (hc (x - unitVec 0) 0).le
  have a3 := mul_le_mul_of_nonneg_left (sub_le_sub_right (h 1).1 (g x)) (hc x 1).le
  have a4 := mul_le_mul_of_nonneg_left (sub_le_sub_right (h 1).2 (g x)) (hc (x - unitVec 1) 1).le
  linarith

theorem condLap_congr_mul (c : Pt 2 → Fin 2 → ℝ) (f g : Pt 2 → ℝ) (σ : ℝ) (x : Pt 2)
    (h0 : f x = σ * g x)
    (h : ∀ j, f (x + unitVec j) = σ * g (x + unitVec j) ∧
      f (x - unitVec j) = σ * g (x - unitVec j)) :
    condLap c f x = σ * condLap c g x := by
  unfold condLap; simp only [Fin.sum_univ_two]
  rw [h0, (h 0).1, (h 0).2, (h 1).1, (h 1).2]; ring

theorem condLap_sub_const (c : Pt 2 → Fin 2 → ℝ) (f : Pt 2 → ℝ) (t : ℝ) (x : Pt 2) :
    condLap c (fun z => f z - t) x = condLap c f x := by
  unfold condLap; simp only [Fin.sum_univ_two]; ring

theorem condLap_sub_mul (c : Pt 2 → Fin 2 → ℝ) (f g : Pt 2 → ℝ) (t a : ℝ) (x : Pt 2) :
    condLap c (fun z => f z - t - a * g z) x = condLap c f x - a * condLap c g x := by
  unfold condLap; simp only [Fin.sum_univ_two]; ring

theorem condLap_zero (c : Pt 2 → Fin 2 → ℝ) (x : Pt 2) : condLap c (fun _ => 0) x = 0 := by
  unfold condLap; simp

theorem condLap_bPhi (c : Pt 2 → Fin 2 → ℝ) (Φ : Pt 2 → Fin 2 → ℝ)
    (hΦ : ∀ k, CHarmonic c (fun x => Φ x k)) (β : Fin 2 → ℝ) (x : Pt 2) :
    condLap c (bPhi β Φ) x = 0 := by
  have h0 := hΦ 0 x
  have h1 := hΦ 1 x
  unfold condLap at *
  simp only [Fin.sum_univ_two, bPhi] at *
  linear_combination β 0 * h0 + β 1 * h1

/-! ### Paths and the maximum principle -/

theorem zadj_symm {x y : Pt 2} (h : ZAdj x y) : ZAdj y x := by
  obtain ⟨j, hj | hj⟩ := h
  · exact ⟨j, Or.inr (by rw [hj]; abel)⟩
  · exact ⟨j, Or.inl (by rw [hj]; abel)⟩

/-- Nearest-neighbour steps inside `A`. -/
abbrev RA (A : Set (Pt 2)) (a b : Pt 2) : Prop := a ∈ A ∧ b ∈ A ∧ ZAdj a b

/-- Paths inside `A` can be reversed. -/
theorem RA_rev (A : Set (Pt 2)) {a b : Pt 2} (h : Relation.ReflTransGen (RA A) a b) :
    Relation.ReflTransGen (RA A) b a := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head ⟨hbc.2.1, hbc.1, zadj_symm hbc.2.2⟩ ih

theorem zadj_dir (q : Pt 2) (s : ℤ) (hs : s = 1 ∨ s = -1) (i : Fin 2) :
    ZAdj q (q + s • unitVec i) := by
  rcases hs with rfl | rfl
  · exact ⟨i, Or.inl (by rw [one_smul])⟩
  · exact ⟨i, Or.inr (by rw [neg_smul, one_smul, sub_eq_add_neg])⟩

/-- A straight path `p, p + w, …, p + k w` inside `A`. -/
theorem line_path (A : Set (Pt 2)) (p w : Pt 2) (hw : ∀ q, ZAdj q (q + w)) :
    ∀ k : ℕ, (∀ j : ℕ, j ≤ k → p + (j : ℤ) • w ∈ A) →
      Relation.ReflTransGen (RA A) p (p + (k : ℤ) • w)
  | 0, _ => by simpa using Relation.ReflTransGen.refl
  | k + 1, h => by
    refine Relation.ReflTransGen.tail (line_path A p w hw k fun j hj => h j (by omega))
      ⟨h k (by omega), h (k + 1) le_rfl, ?_⟩
    have : p + ((k + 1 : ℕ) : ℤ) • w = (p + (k : ℤ) • w) + w := by
      push_cast; rw [add_smul, one_smul, add_assoc]
    rw [this]; exact hw _

/-- **Reusable helper (b): the maximum principle.** If `w` is `c`-subharmonic (`c > 0`) at every
site of a finite set `F ⊂ ℤ²` and `w ≤ M` at every neighbour of `F` outside `F`, then `w ≤ M` on
`F`. (A maximizer of `w` on `F` with largest first coordinate would have its right neighbour in
`F` with the same value.) -/
theorem max_principle (c : Pt 2 → Fin 2 → ℝ) (hc : ∀ x j, 0 < c x j) (w : Pt 2 → ℝ)
    (F : Finset (Pt 2)) (M : ℝ) (hsub : ∀ x ∈ F, 0 ≤ condLap c w x)
    (hbd : ∀ x ∈ F, ∀ y, ZAdj x y → y ∉ F → w y ≤ M) : ∀ x ∈ F, w x ≤ M := by
  by_contra hcon
  push Not at hcon
  obtain ⟨x₁, hx₁, hMx₁⟩ := hcon
  have hF : F.Nonempty := ⟨x₁, hx₁⟩
  set m := F.sup' hF w with hm
  have hle : ∀ y ∈ F, w y ≤ m := fun y hy => Finset.le_sup' w hy
  have hMm : M < m := lt_of_lt_of_le hMx₁ (hle x₁ hx₁)
  obtain ⟨x₂, hx₂, hx₂m⟩ := Finset.exists_mem_eq_sup' hF w
  classical
  set S := F.filter (fun y => w y = m)
  have hS : S.Nonempty := ⟨x₂, Finset.mem_filter.2 ⟨hx₂, hx₂m.symm⟩⟩
  obtain ⟨x, hxS, hxmax⟩ := Finset.exists_max_image S (fun y => y 0) hS
  rw [Finset.mem_filter] at hxS
  obtain ⟨hxF, hxm⟩ := hxS
  have hnb : ∀ y, ZAdj x y → w y ≤ m := fun y hy => by
    by_cases hyF : y ∈ F
    · exact hle y hyF
    · exact (hbd x hxF y hy hyF).trans hMm.le
  have h0 := hsub x hxF
  unfold condLap at h0
  rw [Fin.sum_univ_two] at h0
  have a1 := hnb (x + unitVec 0) ⟨0, Or.inl rfl⟩
  have a2 := hnb (x - unitVec 0) ⟨0, Or.inr rfl⟩
  have a3 := hnb (x + unitVec 1) ⟨1, Or.inl rfl⟩
  have a4 := hnb (x - unitVec 1) ⟨1, Or.inr rfl⟩
  have t2 : c (x - unitVec 0) 0 * (w (x - unitVec 0) - w x) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (hc _ _).le (by linarith)
  have t3 : c x 1 * (w (x + unitVec 1) - w x) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (hc _ _).le (by linarith)
  have t4 : c (x - unitVec 1) 1 * (w (x - unitVec 1) - w x) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (hc _ _).le (by linarith)
  have t1 : 0 ≤ c x 0 * (w (x + unitVec 0) - w x) := by linarith
  have hx1 : w (x + unitVec 0) = m := by
    have : 0 ≤ w (x + unitVec 0) - w x := by
      by_contra hneg; push Not at hneg
      have := mul_neg_of_pos_of_neg (hc x 0) hneg
      linarith
    linarith
  by_cases hF' : x + unitVec 0 ∈ F
  · have := hxmax (x + unitVec 0) (Finset.mem_filter.2 ⟨hF', hx1⟩)
    simp [unitVec] at this
  · have := hbd x hxF _ ⟨0, Or.inl rfl⟩ hF'
    linarith

theorem fin2_split (i i' l : Fin 2) (h : i ≠ i') : l = i ∨ l = i' := by
  revert i i' l; decide

/-- The endpoint of the two legs: `y + k e + |y_{i'}| f = (s y_i + k) e` for `e = s e_i`,
`f = s' e_{i'}` with `s² = 1` and `|y_{i'}| s' = -y_{i'}`. -/
theorem endpoint_eq (y : Pt 2) (i i' : Fin 2) (hii : i ≠ i') (s s' : ℤ) (hss : s * s = 1)
    (k : ℤ) (hab : ((y i').natAbs : ℤ) * s' = -(y i')) :
    y + k • (s • unitVec i) + (((y i').natAbs : ℕ) : ℤ) • (s' • unitVec i') =
      (s * y i + k) • (s • unitVec i) := by
  funext l
  rcases fin2_split i i' l hii with rfl | rfl
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, unitVec, Pi.single_eq_same,
      Pi.single_eq_of_ne hii]
    linear_combination (-(y l)) * hss
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, unitVec, Pi.single_eq_same,
      Pi.single_eq_of_ne hii.symm]
    linear_combination hab

/-! ### Paths to the ray `{m e : m ≥ m₀}` -/

/-- Proof of Lemma 6.2, the paths: let `e = s e_i` with `b · e = s b_i ≥ 1/2` maximal. If `A`
contains every `z` with `b · z > ε |z|_∞ + K_ε` (for every `ε > 0`), then the far points of the ray
`{m e}` lie in `A`, and for every `δ > 0` every far `y` with `b · y ≥ δ |y|_∞` is joined inside `A`
to `m₀ e`: steps in direction `e` for `3|y|_∞` steps, then in the other coordinate direction to the
ray, then along the ray. -/
theorem cone_connected (A : Set (Pt 2)) (b : Fin 2 → ℝ) (i i' : Fin 2) (hii : i ≠ i') (s : ℤ)
    (hs : s = 1 ∨ s = -1) (hβ : 1 / 2 ≤ (s : ℝ) * b i) (hβ' : |b i'| ≤ (s : ℝ) * b i)
    (hA : ∀ ε > 0, ∃ K : ℝ, ∀ z, ε * supN z + K < bdot b z → z ∈ A) :
    ∃ m₀ : ℕ, (∀ j : ℕ, m₀ ≤ j → ((j : ℤ) • (s • unitVec i)) ∈ A) ∧
      ∀ δ > 0, ∃ R : ℝ, ∀ y, R ≤ supN y → δ * supN y ≤ bdot b y →
        Relation.ReflTransGen (RA A) y ((m₀ : ℤ) • (s • unitVec i)) := by
  set e : Pt 2 := s • unitVec i with he
  set β : ℝ := (s : ℝ) * b i with hβdef
  have hβ0 : 0 ≤ β := by linarith
  have hbe : bdot b e = β := by rw [he, bdot_smul, bdot_unitVec]
  have hNe : supN e ≤ 1 := supN_dir_le s hs i
  have hadj : ∀ q, ZAdj q (q + e) := fun q => zadj_dir q s hs i
  -- the ray
  obtain ⟨K₁, hK₁⟩ := hA (1 / 4) (by norm_num)
  set m₀ : ℕ := ⌈4 * K₁⌉₊ + 1 with hm₀
  have hray : ∀ j : ℕ, m₀ ≤ j → ((j : ℤ) • e) ∈ A := by
    intro j hj
    apply hK₁
    rw [bdot_smul, hbe]
    have h1 : supN ((j : ℤ) • e) ≤ j := supN_natsmul_le j e hNe
    have h2 : 4 * K₁ < j := by
      have h3 := Nat.le_ceil (4 * K₁)
      have h4 : ((m₀ : ℕ) : ℝ) ≤ j := by exact_mod_cast hj
      simp only [hm₀] at h4; push_cast at h4; linarith
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have h5 := mul_le_mul_of_nonneg_left hβ hj0
    push_cast
    linarith
  have hray_conn : ∀ j : ℕ, m₀ ≤ j →
      Relation.ReflTransGen (RA A) ((j : ℤ) • e) ((m₀ : ℤ) • e) := by
    intro j hj
    apply RA_rev
    have h := line_path A ((m₀ : ℤ) • e) e hadj (j - m₀) (fun l hl => by
      have h1 : (m₀ : ℤ) • e + ((l : ℕ) : ℤ) • e = ((m₀ + l : ℕ) : ℤ) • e := by
        push_cast; rw [add_smul]
      rw [h1]; exact hray _ (by omega))
    have e2 : (m₀ : ℤ) • e + ((j - m₀ : ℕ) : ℤ) • e = (j : ℤ) • e := by
      rw [← add_smul]; congr 1; push_cast [Nat.cast_sub hj]; ring
    rwa [e2] at h
  refine ⟨m₀, hray, fun δ hδ => ?_⟩
  set δ' := min δ 1 with hδ'
  have hδ'0 : 0 < δ' := lt_min hδ one_pos
  have hδ'1 : δ' ≤ 1 := min_le_right _ _
  have hδ'δ : δ' ≤ δ := min_le_left _ _
  obtain ⟨K, hK⟩ := hA (δ' / 10) (by positivity)
  refine ⟨max (2 * |K| / δ' + 1) m₀, fun y hR hy => ?_⟩
  have hN1 : 2 * |K| / δ' + 1 ≤ supN y := le_trans (le_max_left _ _) hR
  have hNm : (m₀ : ℝ) ≤ supN y := le_trans (le_max_right _ _) hR
  have hN0 : 0 ≤ supN y := supN_nonneg y
  have hKN : 2 * |K| < δ' * supN y := by
    have h1 : 2 * |K| / δ' < supN y := by linarith
    have h2 := (div_lt_iff₀ hδ'0).1 h1
    linarith [mul_comm (supN y) δ']
  have hKle : K ≤ |K| := le_abs_self K
  have hK0 : 0 ≤ |K| := abs_nonneg K
  have hKN' : 2 * |K| < supN y := by nlinarith
  have hy' : δ' * supN y ≤ bdot b y := le_trans (mul_le_mul_of_nonneg_right hδ'δ hN0) hy
  set n : ℕ := max (y 0).natAbs (y 1).natAbs with hn
  have hnN : (n : ℝ) = supN y := natAbs_eq_supN y
  -- leg 1: in direction `e`
  have leg1 := line_path A y e hadj (3 * n) (fun j hj => by
    apply hK
    rw [bdot_add, bdot_smul, hbe]
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have h1 : supN (y + (j : ℤ) • e) ≤ supN y + j :=
      (supN_add_le _ _).trans (add_le_add le_rfl (supN_natsmul_le j e hNe))
    have p1 : δ' / 10 * supN (y + (j : ℤ) • e) ≤ δ' / 10 * (supN y + j) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have p2 : δ' * j ≤ j := mul_le_of_le_one_left hj0 hδ'1
    have p3 := mul_le_mul_of_nonneg_left hβ hj0
    push_cast
    linarith)
  -- leg 2: in direction `f = s' e_{i'}`, towards the ray
  set s' : ℤ := if 0 ≤ y i' then -1 else 1 with hs'
  have hs'1 : s' = 1 ∨ s' = -1 := by rw [hs']; split_ifs <;> simp
  set f : Pt 2 := s' • unitVec i' with hf
  have hNf : supN f ≤ 1 := supN_dir_le s' hs'1 i'
  have hbf : -β ≤ bdot b f := by
    rw [hf, bdot_smul, bdot_unitVec]
    rcases hs'1 with h | h <;> rw [h] <;> push_cast
    · linarith [neg_abs_le (b i')]
    · linarith [le_abs_self (b i')]
  have hk2 : ((y i').natAbs : ℝ) ≤ n := by
    rw [hnN, Nat.cast_natAbs, Int.cast_abs]; exact abs_le_supN y i'
  set p : Pt 2 := y + ((3 * n : ℕ) : ℤ) • e with hp
  have leg2 := line_path A p f (fun q => zadj_dir q s' hs'1 i') (y i').natAbs (fun j hj => by
    apply hK
    rw [hp, bdot_add, bdot_add, bdot_smul, hbe, bdot_smul]
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hjn : (j : ℝ) ≤ n := le_trans (by exact_mod_cast hj) hk2
    have h1 : supN (y + ((3 * n : ℕ) : ℤ) • e + (j : ℤ) • f) ≤ supN y + 3 * n + j := by
      calc _ ≤ supN (y + ((3 * n : ℕ) : ℤ) • e) + supN ((j : ℤ) • f) := supN_add_le _ _
        _ ≤ (supN y + supN (((3 * n : ℕ) : ℤ) • e)) + j :=
            add_le_add (supN_add_le _ _) (supN_natsmul_le j f hNf)
        _ ≤ (supN y + ((3 * n : ℕ) : ℝ)) + j :=
            add_le_add (add_le_add le_rfl (supN_natsmul_le _ e hNe)) le_rfl
        _ = supN y + 3 * n + j := by push_cast; ring
    have p1 : δ' / 10 * supN (y + ((3 * n : ℕ) : ℤ) • e + (j : ℤ) • f) ≤
        δ' / 10 * (supN y + 3 * n + j) := mul_le_mul_of_nonneg_left h1 (by positivity)
    have p2 : δ' / 10 * (supN y + 3 * n + j) ≤ supN y / 2 := by
      rw [hnN] at hjn
      have : δ' / 10 * (supN y + 3 * n + j) ≤ δ' / 10 * (5 * supN y) :=
        mul_le_mul_of_nonneg_left (by rw [hnN]; linarith) (by positivity)
      nlinarith
    have p3 : -((j : ℝ) * β) ≤ j * bdot b f := by nlinarith
    have p4 : (j : ℝ) * β ≤ n * β := mul_le_mul_of_nonneg_right hjn hβ0
    have p5 : (n : ℝ) * (1 / 2) ≤ n * β := mul_le_mul_of_nonneg_left hβ (Nat.cast_nonneg n)
    have h3n : (((3 * n : ℕ) : ℤ) : ℝ) = 3 * supN y := by push_cast; rw [hnN]
    have hjj : ((j : ℤ) : ℝ) = j := by push_cast; rfl
    rw [h3n, hjj]
    rw [hnN] at p4 p5
    linarith)
  -- the endpoint of leg 2 is on the ray
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hab : ((y i').natAbs : ℤ) * s' = -(y i') := by
    rw [hs']; split_ifs with h
    · rw [Int.natAbs_of_nonneg h]; ring
    · push Not at h; rw [Int.ofNat_natAbs_of_nonpos h.le]; ring
  have hend : p + (((y i').natAbs : ℕ) : ℤ) • f = (s * y i + ((3 * n : ℕ) : ℤ)) • e :=
    endpoint_eq y i i' hii s s' hss _ hab
  have hyi : -(n : ℤ) ≤ s * y i := by
    have h1 : |(y i : ℝ)| ≤ n := by rw [hnN]; exact abs_le_supN y i
    have h2 : |y i| ≤ (n : ℤ) := by exact_mod_cast h1
    rcases hs with rfl | rfl
    · simp only [one_mul]; exact (abs_le.1 h2).1
    · simp only [neg_mul, one_mul, neg_le_neg_iff]; exact (abs_le.1 h2).2
  have hm₀n : m₀ ≤ n := by exact_mod_cast (show (m₀ : ℝ) ≤ n by rw [hnN]; exact hNm)
  have hmnat : (((s * y i + ((3 * n : ℕ) : ℤ)).toNat : ℕ) : ℤ) = s * y i + ((3 * n : ℕ) : ℤ) :=
    Int.toNat_of_nonneg (by omega)
  have ray := hray_conn (s * y i + ((3 * n : ℕ) : ℤ)).toNat (by omega)
  rw [hmnat, ← hend] at ray
  exact leg1.trans (leg2.trans ray)

/-! ### Another component would carry a bounded subharmonic function -/

/-- A site and its nearest neighbours: `|β · z - β · y| ≤ 1` and `|z|_∞ ≤ |y|_∞ + 1`. -/
theorem near_facts {y z : Pt 2} (h : z = y ∨ ZAdj y z) (β : Fin 2 → ℝ) (hβ : ∀ k, |β k| ≤ 1) :
    |bdot β z - bdot β y| ≤ 1 ∧ supN z ≤ supN y + 1 := by
  rcases h with rfl | ⟨j, rfl | rfl⟩
  · simp only [sub_self, abs_zero, zero_le_one, true_and]; linarith
  · rw [bdot_add, bdot_unitVec]
    exact ⟨by simpa using hβ j, (supN_add_le _ _).trans (add_le_add le_rfl (supN_unitVec_le j))⟩
  · rw [bdot_sub, bdot_unitVec]
    exact ⟨by simpa using hβ j, (supN_sub_le _ _).trans (add_le_add le_rfl (supN_unitVec_le j))⟩

theorem abs_le_one_of_unit (b : Fin 2 → ℝ) (hb : b 0 ^ 2 + b 1 ^ 2 = 1) : ∀ k, |b k| ≤ 1 := by
  rw [Fin.forall_fin_two]
  exact ⟨abs_le.2 ⟨by nlinarith [sq_nonneg (b 1)], by nlinarith [sq_nonneg (b 1)]⟩,
    abs_le.2 ⟨by nlinarith [sq_nonneg (b 0)], by nlinarith [sq_nonneg (b 0)]⟩⟩

/-- Proof of Lemma 6.2, the main step: if every far site `y` with `b · y ≥ δ |y|_∞` is joined to
`p₀` inside `A = {b · Φ > t}` (for every `δ > 0`), then every site of `A` is. Otherwise let `D` be
the component of `x₁ ∈ A`; then `b · x = o(|x|)` on `D`, `u - ε |v|` (`u = b · Φ - t`,
`v = b^⊥ · Φ`) is harmonic at the far sites of `D`, negative far out on `D` and `≤ 0` outside `D`
next to `D`, so the maximum principle bounds `u` on `D`; the function equal to `u` on `D` and to
`0` elsewhere is bounded, nonnegative and subharmonic, hence constant by recurrence, and it vanishes
at `p₀ ∉ D`, a contradiction. -/
theorem component_reaches {Λ : ℝ} (hΛ : 1 ≤ Λ) (c : Pt 2 → Fin 2 → ℝ) (hc : CondBounds Λ c)
    (Φ : Pt 2 → Fin 2 → ℝ) (hΦ : ∀ k, CHarmonic c (fun x => Φ x k)) (hsub : Sublinear Φ)
    (b : Fin 2 → ℝ) (hb : b 0 ^ 2 + b 1 ^ 2 = 1) (t : ℝ) (p₀ : Pt 2)
    (hG : ∀ δ > 0, ∃ R : ℝ, ∀ y, R ≤ supN y → δ * supN y ≤ bdot b y →
        Relation.ReflTransGen (RA {x | t < bPhi b Φ x}) y p₀) :
    ∀ x ∈ {x | t < bPhi b Φ x}, Relation.ReflTransGen (RA {x | t < bPhi b Φ x}) x p₀ := by
  set A : Set (Pt 2) := {x | t < bPhi b Φ x} with hAdef
  intro x₁ hx₁
  by_contra hcon
  have hcpos : ∀ x j, 0 < c x j := fun x j =>
    lt_of_lt_of_le (inv_pos.2 (by linarith)) (hc x j).1
  have hbk := abs_le_one_of_unit b hb
  set D : Set (Pt 2) := {y | Relation.ReflTransGen (RA A) x₁ y} with hD
  have hDA : ∀ y ∈ D, t < bPhi b Φ y := fun y hy => by
    have hy' : Relation.ReflTransGen (RA A) x₁ y := hy
    induction hy' with
    | refl => exact hx₁
    | tail _ h _ => exact h.2.1
  have hDclosed : ∀ y ∈ D, ∀ z, ZAdj y z → t < bPhi b Φ z → z ∈ D := fun y hy z hz hzA =>
    Relation.ReflTransGen.tail (show Relation.ReflTransGen (RA A) x₁ y from hy)
      ⟨hDA y hy, hzA, hz⟩
  have hDout : ∀ y ∈ D, ∀ z, ZAdj y z → z ∉ D → bPhi b Φ z ≤ t := fun y hy z hz hzD => by
    by_contra h; push Not at h; exact hzD (hDclosed y hy z hz h)
  have hDp : ∀ y ∈ D, ¬ Relation.ReflTransGen (RA A) y p₀ := fun y hy h =>
    hcon ((show Relation.ReflTransGen (RA A) x₁ y from hy).trans h)
  -- `b · x = o(|x|)` on `D`
  have hD4 : ∀ δ > 0, ∃ R : ℝ, ∀ y ∈ D, R ≤ supN y → |bdot b y| < δ * supN y := by
    intro δ hδ
    obtain ⟨R₁, hR₁⟩ := hG δ hδ
    obtain ⟨C, hC0, hC⟩ := sublinear_lin_bound hsub b hbk (half_pos hδ)
    refine ⟨max R₁ (2 * (C + |t|) / δ + 1), fun y hy hR => ?_⟩
    have hy1 : R₁ ≤ supN y := le_trans (le_max_left _ _) hR
    have hy2 : 2 * (C + |t|) / δ + 1 ≤ supN y := le_trans (le_max_right _ _) hR
    have up : bdot b y < δ * supN y := by
      by_contra h; push Not at h; exact hDp y hy (hR₁ y hy1 h)
    have h3 : 2 * (C + |t|) < δ * supN y := by
      have h4 : 2 * (C + |t|) / δ < supN y := by linarith
      have h5 := (div_lt_iff₀ hδ).1 h4
      linarith [mul_comm (supN y) δ]
    have hyA := hDA y hy
    have h6 := (abs_le.1 (hC y)).2
    have h7 := neg_abs_le t
    have low : -(δ * supN y) < bdot b y := by linarith
    exact abs_lt.2 ⟨low, up⟩
  -- the barrier `v = b^⊥ · Φ`
  set bp : Fin 2 → ℝ := ![-b 1, b 0] with hbp
  have hbpk : ∀ k, |bp k| ≤ 1 := by
    intro k; fin_cases k
    · simpa [bp] using hbk 1
    · simpa [bp] using hbk 0
  have hsq : ∀ y : Pt 2, supN y ^ 2 ≤ bdot b y ^ 2 + bdot bp y ^ 2 := by
    intro y
    have e : bdot b y ^ 2 + bdot bp y ^ 2 = (y 0 : ℝ) ^ 2 + (y 1 : ℝ) ^ 2 := by
      simp only [bdot, bp, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination ((y 0 : ℝ) ^ 2 + (y 1 : ℝ) ^ 2) * hb
    rw [e]; unfold supN
    rcases le_total |(y 0 : ℝ)| |(y 1 : ℝ)| with h | h
    · rw [max_eq_right h, sq_abs]; nlinarith [sq_nonneg (y 0 : ℝ)]
    · rw [max_eq_left h, sq_abs]; nlinarith [sq_nonneg (y 1 : ℝ)]
  obtain ⟨C₂, hC₂0, hC₂⟩ := sublinear_lin_bound hsub bp hbpk (by norm_num : (0 : ℝ) < 1 / 8)
  obtain ⟨Rh, hRh⟩ := hD4 (1 / 2) (by norm_num)
  set Rs : ℝ := max (max Rh 1) (8 * (C₂ + 2)) with hRs
  -- far out on `D`, `v` has a fixed sign on the site and its neighbours
  have hsign : ∀ y ∈ D, Rs ≤ supN y → supN y / 2 ≤ |bdot bp y| ∧ ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ z, (z = y ∨ ZAdj y z) → 0 < σ * bPhi bp Φ z := by
    intro y hy hR
    have hN1 : 1 ≤ supN y := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hR
    have hNh : Rh ≤ supN y := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hR
    have hNC : 8 * (C₂ + 2) ≤ supN y := le_trans (le_max_right _ _) hR
    have h1 := abs_lt.1 (hRh y hy hNh)
    have h2 := hsq y
    have h4 : (supN y / 2) ^ 2 < (bdot bp y) ^ 2 := by nlinarith
    have h3 : supN y / 2 < |bdot bp y| := by
      have := sq_lt_sq.1 h4
      rwa [abs_of_nonneg (by linarith : (0 : ℝ) ≤ supN y / 2)] at this
    have hnear : ∀ z, (z = y ∨ ZAdj y z) → |bPhi bp Φ z - bdot bp y| < supN y / 2 := by
      intro z hz
      obtain ⟨hz1, hz2⟩ := near_facts hz bp hbpk
      have hz3 := hC₂ z
      calc |bPhi bp Φ z - bdot bp y|
          ≤ |bPhi bp Φ z - bdot bp z| + |bdot bp z - bdot bp y| := abs_sub_le _ _ _
        _ < supN y / 2 := by linarith
    rcases lt_or_ge 0 (bdot bp y) with hpos | hneg
    · refine ⟨h3.le, 1, Or.inl rfl, fun z hz => ?_⟩
      have h5 := abs_lt.1 (hnear z hz)
      rw [abs_of_pos hpos] at h3
      linarith
    · refine ⟨h3.le, -1, Or.inr rfl, fun z hz => ?_⟩
      have h5 := abs_lt.1 (hnear z hz)
      rw [abs_of_nonpos hneg] at h3
      linarith
  -- `u - ε |v| < 0` far out on `D`
  have hneg : ∀ ε' > 0, ε' ≤ 1 → ∃ R : ℝ, ∀ y ∈ D, R ≤ supN y →
      bPhi b Φ y - t - ε' * |bPhi bp Φ y| < 0 := by
    intro ε' hε' hε'1
    obtain ⟨R₁, hR₁⟩ := hD4 (ε' / 8) (by positivity)
    obtain ⟨C₁, hC₁0, hC₁⟩ := sublinear_lin_bound hsub b hbk (show 0 < ε' / 8 by positivity)
    refine ⟨max (max R₁ Rs) (8 * (C₁ + |t| + C₂) / ε' + 1), fun y hy hR => ?_⟩
    have hy1 : R₁ ≤ supN y := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hR
    have hy2 : Rs ≤ supN y := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hR
    have hy3 : 8 * (C₁ + |t| + C₂) / ε' + 1 ≤ supN y := le_trans (le_max_right _ _) hR
    have h1 := abs_lt.1 (hR₁ y hy hy1)
    have h2 := (abs_le.1 (hC₁ y)).2
    have h3 := (hsign y hy hy2).1
    have h4 := hC₂ y
    have h5 : 3 * supN y / 8 - C₂ ≤ |bPhi bp Φ y| := by
      have := abs_sub_abs_le_abs_sub (bdot bp y) (bPhi bp Φ y)
      rw [abs_sub_comm] at this
      linarith
    have h6 : ε' * (3 * supN y / 8 - C₂) ≤ ε' * |bPhi bp Φ y| :=
      mul_le_mul_of_nonneg_left h5 hε'.le
    have h7 : ε' * C₂ ≤ C₂ := mul_le_of_le_one_left hC₂0 hε'1
    have h8 : 8 * (C₁ + |t| + C₂) < ε' * supN y := by
      have h9 : 8 * (C₁ + |t| + C₂) / ε' < supN y := by linarith
      have := (div_lt_iff₀ hε').1 h9
      linarith [mul_comm (supN y) ε']
    have := neg_abs_le t
    linarith
  -- the maximum principle bounds `u` on `D`
  obtain ⟨n₀, hn₀⟩ : ∃ n₀ : ℕ, Rs ≤ n₀ := exists_nat_ge Rs
  set M₀ : ℝ := ∑ y ∈ cube 2 n₀, |bPhi b Φ y - t| with hM₀def
  have hM₀ : 0 ≤ M₀ := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hB₀ : ∀ y ∈ cube 2 n₀, bPhi b Φ y - t ≤ M₀ := fun y hy =>
    (le_abs_self _).trans
      (Finset.single_le_sum (f := fun y => |bPhi b Φ y - t|) (fun _ _ => abs_nonneg _) hy)
  have hfar : ∀ y, y ∉ cube 2 n₀ → Rs ≤ supN y := fun y hy => by
    rw [mem_cube_iff] at hy; push Not at hy; linarith
  have hharm_far : ∀ ε' : ℝ, ∀ z ∈ D, z ∉ cube 2 n₀ →
      condLap c (fun z => bPhi b Φ z - t - ε' * |bPhi bp Φ z|) z = 0 := by
    intro ε' z hzD hzB
    obtain ⟨-, σ, hσ, hpos⟩ := hsign z hzD (hfar z hzB)
    have habs : ∀ w, (w = z ∨ ZAdj z w) → |bPhi bp Φ w| = σ * bPhi bp Φ w := by
      intro w hw
      have := hpos w hw
      rcases hσ with rfl | rfl
      · rw [one_mul] at this ⊢; exact abs_of_pos this
      · rw [abs_of_neg (by linarith)]; ring
    rw [condLap_sub_mul c (bPhi b Φ) (fun z => |bPhi bp Φ z|) t ε' z, condLap_bPhi c Φ hΦ b z,
      condLap_congr_mul c (fun z => |bPhi bp Φ z|) (bPhi bp Φ) σ z (habs z (Or.inl rfl))
        (fun j => ⟨habs _ (Or.inr ⟨j, Or.inl rfl⟩), habs _ (Or.inr ⟨j, Or.inr rfl⟩)⟩),
      condLap_bPhi c Φ hΦ bp z]
    ring
  have hbound : ∀ y ∈ D, bPhi b Φ y - t ≤ M₀ := by
    intro y hy
    by_cases hyB : y ∈ cube 2 n₀
    · exact hB₀ y hyB
    have key : ∀ ε' > 0, ε' ≤ 1 → bPhi b Φ y - t - ε' * |bPhi bp Φ y| ≤ M₀ := by
      intro ε' hε' hε'1
      obtain ⟨R, hR⟩ := hneg ε' hε' hε'1
      obtain ⟨n, hn⟩ : ∃ n : ℕ, max R (supN y) ≤ n := exists_nat_ge _
      classical
      let F := (cube 2 n).filter (fun z => z ∈ D ∧ z ∉ cube 2 n₀)
      have hyF : y ∈ F := Finset.mem_filter.2
        ⟨(mem_cube_iff y n).2 (le_trans (le_max_right _ _) hn), hy, hyB⟩
      refine max_principle c hcpos (fun z => bPhi b Φ z - t - ε' * |bPhi bp Φ z|) F M₀ ?_ ?_ y
        hyF
      · intro z hz
        obtain ⟨-, hzD, hzB⟩ := Finset.mem_filter.1 hz
        rw [hharm_far ε' z hzD hzB]
      · intro z hz z' hzz' hz'F
        obtain ⟨-, hzD, -⟩ := Finset.mem_filter.1 hz
        have hab := abs_nonneg (bPhi bp Φ z')
        have hε'ab := mul_nonneg hε'.le hab
        show bPhi b Φ z' - t - ε' * |bPhi bp Φ z'| ≤ M₀
        by_cases hz'D : z' ∈ D
        · by_cases hz'B : z' ∈ cube 2 n₀
          · have := hB₀ z' hz'B; linarith
          · have hz'n : z' ∉ cube 2 n := fun h => hz'F (Finset.mem_filter.2 ⟨h, hz'D, hz'B⟩)
            rw [mem_cube_iff] at hz'n; push Not at hz'n
            have := hR z' hz'D (by linarith [le_max_left R (supN y)])
            linarith
        · have := hDout z hzD z' hzz' hz'D
          linarith
    by_contra hgt; push Not at hgt
    set V := |bPhi bp Φ y| with hV
    have hV0 : 0 ≤ V := abs_nonneg _
    set d := bPhi b Φ y - t - M₀ with hd
    have hd0 : 0 < d := by linarith
    set ε' := min 1 (d / (2 * (V + 1))) with hε'
    have hε'0 : 0 < ε' := lt_min one_pos (by positivity)
    have hε'1 : ε' ≤ 1 := min_le_left _ _
    have h1 : ε' * (V + 1) ≤ d / 2 := by
      have h2 := min_le_right 1 (d / (2 * (V + 1)))
      have hV1 : V + 1 ≠ 0 := by linarith
      calc ε' * (V + 1) ≤ d / (2 * (V + 1)) * (V + 1) :=
            mul_le_mul_of_nonneg_right h2 (by linarith)
        _ = d / 2 := by field_simp
    have h2 := key ε' hε'0 hε'1
    linarith
  -- the function equal to `u` on `D` and to `0` elsewhere
  classical
  set g : Pt 2 → ℝ := fun z => if z ∈ D then bPhi b Φ z - t else 0 with hg
  have hg0 : ∀ z, 0 ≤ g z := fun z => by
    simp only [hg]; split_ifs with h
    · linarith [hDA z h]
    · exact le_rfl
  have hgb : ∃ B : ℝ, ∀ x, |g x| ≤ B := ⟨M₀, fun z => by
    rw [abs_of_nonneg (hg0 z)]; simp only [hg]; split_ifs with h
    · exact hbound z h
    · exact hM₀⟩
  have hnbr : ∀ x ∈ D, ∀ y, ZAdj x y → bPhi b Φ y - t ≤ g y := by
    intro x hx y hy
    by_cases hyD : y ∈ D
    · simp [hg, hyD]
    · have := hDout x hx y hy hyD
      simp only [hg, hyD, if_false]; linarith
  have hgsub : ∀ x, 0 ≤ condLap c g x := by
    intro x
    by_cases hx : x ∈ D
    · have h1 := condLap_mono c hcpos (fun z => bPhi b Φ z - t) g x (by simp [hg, hx])
        (fun j => ⟨hnbr x hx _ ⟨j, Or.inl rfl⟩, hnbr x hx _ ⟨j, Or.inr rfl⟩⟩)
      rw [condLap_sub_const, condLap_bPhi c Φ hΦ b x] at h1
      exact h1
    · have h1 := condLap_mono c hcpos (fun _ => 0) g x (by simp [hg, hx])
        (fun j => ⟨hg0 _, hg0 _⟩)
      rw [condLap_zero] at h1
      exact h1
  have hconst := recurrence_liouville hΛ c hc g hgb hgsub
  have hp₀ : p₀ ∉ D := fun h => hcon h
  have hx₁D : x₁ ∈ D := Relation.ReflTransGen.refl
  have e1 : g p₀ = 0 := by simp [hg, hp₀]
  have e2 : g x₁ = bPhi b Φ x₁ - t := by simp [hg, hx₁D]
  have e3 := hconst p₀
  have e4 := hconst x₁
  have e5 : t < bPhi b Φ x₁ := hx₁
  linarith

end SqLat.Half

open SqLat.Half in
/-- **Lemma 6.2**, for a fixed realization: if `Λ⁻¹ ≤ c ≤ Λ`, the coordinates of `Φ` are
`c`-harmonic and (6.3) holds, then for every unit vector `b ∈ ℝ²` and every `t ∈ ℝ`, the set of
`x ∈ ℤ²` with `b · Φ(x) > t` is connected. -/
theorem lemma_6_2_det {Λ : ℝ} (hΛ : 1 ≤ Λ) (c : Pt 2 → Fin 2 → ℝ) (hc : CondBounds Λ c)
    (Φ : Pt 2 → Fin 2 → ℝ) (hΦ : ∀ k, CHarmonic c (fun x => Φ x k)) (hsub : Sublinear Φ) :
    ∀ b : Fin 2 → ℝ, b 0 ^ 2 + b 1 ^ 2 = 1 → ∀ t : ℝ,
      ZConnected {x : Pt 2 | t < b 0 * Φ x 0 + b 1 * Φ x 1} := by
  intro b hb t
  have hbk := abs_le_one_of_unit b hb
  have hA : ∀ ε > 0, ∃ K : ℝ, ∀ z, ε * supN z + K < bdot b z → z ∈ {x | t < bPhi b Φ x} := by
    intro ε hε
    obtain ⟨C, -, hC⟩ := sublinear_lin_bound hsub b hbk hε
    refine ⟨C + t, fun z hz => ?_⟩
    have := (abs_le.1 (hC z)).1
    show t < bPhi b Φ z
    linarith
  have aux : ∀ i i' : Fin 2, b i ^ 2 + b i' ^ 2 = 1 → |b i'| ≤ |b i| →
      ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ 1 / 2 ≤ (s : ℝ) * b i ∧ |b i'| ≤ (s : ℝ) * b i := by
    intro i i' h1 h2
    obtain ⟨s, hs1, hs2⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ (s : ℝ) * b i = |b i| := by
      rcases le_or_gt 0 (b i) with h | h
      · exact ⟨1, Or.inl rfl, by simp [abs_of_nonneg h]⟩
      · exact ⟨-1, Or.inr rfl, by simp [abs_of_neg h]⟩
    refine ⟨s, hs1, ?_, by rw [hs2]; exact h2⟩
    rw [hs2]
    have h3 : |b i'| ^ 2 ≤ |b i| ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
    have h4 : 1 / 2 ≤ |b i| ^ 2 := by rw [sq_abs, sq_abs] at *; linarith
    nlinarith [abs_nonneg (b i)]
  obtain ⟨i, i', s, hii, hs, hβ, hβ'⟩ : ∃ i i' : Fin 2, ∃ s : ℤ, i ≠ i' ∧ (s = 1 ∨ s = -1) ∧
      1 / 2 ≤ (s : ℝ) * b i ∧ |b i'| ≤ (s : ℝ) * b i := by
    rcases le_total |b 1| |b 0| with h | h
    · obtain ⟨s, hs⟩ := aux 0 1 hb h; exact ⟨0, 1, s, by decide, hs⟩
    · obtain ⟨s, hs⟩ := aux 1 0 (by linarith) h; exact ⟨1, 0, s, by decide, hs⟩
  obtain ⟨m₀, -, hG⟩ := cone_connected _ b i i' hii s hs hβ hβ' hA
  have hreach := component_reaches hΛ c hc Φ hΦ hsub b hb t _ hG
  intro x hx y hy
  exact (hreach x hx).trans (RA_rev _ (hreach y hy))

/-- **Lemma 6.2.** Almost surely, for every unit vector `b ∈ ℝ²` and every `t ∈ ℝ`, the set of
`x ∈ ℤ²` with `b · Φ(x) > t` is connected. -/
theorem lemma_6_2 {Λ : ℝ} (hΛ : 1 ≤ Λ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (c : Ω → Pt 2 → Fin 2 → ℝ) (Φ : Ω → Pt 2 → Fin 2 → ℝ)
    (hbd : ∀ᵐ ω ∂P, CondBounds Λ (c ω)) (hΦ : ∀ᵐ ω ∂P, ∀ k, CHarmonic (c ω) (fun x => Φ ω x k))
    (hsub : ∀ᵐ ω ∂P, Sublinear (Φ ω)) :
    ∀ᵐ ω ∂P, ∀ b : Fin 2 → ℝ, b 0 ^ 2 + b 1 ^ 2 = 1 → ∀ t : ℝ,
      ZConnected {x : Pt 2 | t < b 0 * Φ ω x 0 + b 1 * Φ ω x 1} := by
  filter_upwards [hbd, hΦ, hsub] with ω h1 h2 h3
  exact lemma_6_2_det hΛ (c ω) h1 (Φ ω) h2 h3

namespace SqLat.NC

open Relation

lemma rtg_symm {α : Type*} {r : α → α → Prop} (hr : ∀ a b, r a b → r b a) {a b : α}
    (h : ReflTransGen r a b) : ReflTransGen r b a := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hbc ih => exact ReflTransGen.head (hr _ _ hbc) ih

/-- A path from a point with `P` to a point without `P` has a step leaving `P`. -/
lemma rtg_exit {α : Type*} {r : α → α → Prop} {P : α → Prop} {a b : α}
    (h : ReflTransGen r a b) (ha : P a) (hb : ¬ P b) : ∃ p q, P p ∧ ¬ P q ∧ r p q := by
  induction h with
  | refl => exact absurd ha hb
  | @tail b c _ hbc ih =>
    by_cases hPb : P b
    · exact ⟨b, c, hPb, hb, hbc⟩
    · exact ih hPb

lemma zadj_symm {x y : Pt 2} (h : ZAdj x y) : ZAdj y x := by
  obtain ⟨j, h | h⟩ := h
  · exact ⟨j, Or.inr (by rw [h]; abel)⟩
  · exact ⟨j, Or.inl (by rw [h]; abel)⟩

lemma faceAdj_symm (y : Fin 3 → Pt 2) (a b : Option (Pt 2)) (h : FaceGraphAdj y a b) :
    FaceGraphAdj y b a := by
  cases a <;> cases b <;> simp only [FaceGraphAdj] at h ⊢
  · exact h
  · exact h
  · exact zadj_symm h

/-- `condLap` of `α f + β g - t` (a linear combination of solutions minus a constant). -/
lemma condLap_lin (c : Pt 2 → Fin 2 → ℝ) (f g : Pt 2 → ℝ) (α β t : ℝ) (x : Pt 2) :
    condLap c (fun y => α * f y + β * g y - t) x = α * condLap c f x + β * condLap c g x := by
  simp only [condLap, Fin.sum_univ_two]; ring

/-- Four values with positive weights summing to zero, one of them nonzero, take both signs. -/
lemma both_signs {c0 c1 c2 c3 v0 v1 v2 v3 : ℝ} (h0 : 0 < c0) (h1 : 0 < c1) (h2 : 0 < c2)
    (h3 : 0 < c3) (h : c0 * v0 + c1 * v1 + c2 * v2 + c3 * v3 = 0)
    (hne : v0 ≠ 0 ∨ v1 ≠ 0 ∨ v2 ≠ 0 ∨ v3 ≠ 0) :
    (0 < v0 ∨ 0 < v1 ∨ 0 < v2 ∨ 0 < v3) ∧ (v0 < 0 ∨ v1 < 0 ∨ v2 < 0 ∨ v3 < 0) := by
  have key : ∀ {w0 w1 w2 w3 : ℝ}, c0 * w0 + c1 * w1 + c2 * w2 + c3 * w3 = 0 →
      w0 ≤ 0 → w1 ≤ 0 → w2 ≤ 0 → w3 ≤ 0 → w0 = 0 ∧ w1 = 0 ∧ w2 = 0 ∧ w3 = 0 := by
    intro w0 w1 w2 w3 h a0 a1 a2 a3
    have b0 := mul_nonpos_of_nonneg_of_nonpos h0.le a0
    have b1 := mul_nonpos_of_nonneg_of_nonpos h1.le a1
    have b2 := mul_nonpos_of_nonneg_of_nonpos h2.le a2
    have b3 := mul_nonpos_of_nonneg_of_nonpos h3.le a3
    refine ⟨?_, ?_, ?_, ?_⟩
    · rcases mul_eq_zero.1 (show c0 * w0 = 0 by linarith) with e | e <;> [linarith; exact e]
    · rcases mul_eq_zero.1 (show c1 * w1 = 0 by linarith) with e | e <;> [linarith; exact e]
    · rcases mul_eq_zero.1 (show c2 * w2 = 0 by linarith) with e | e <;> [linarith; exact e]
    · rcases mul_eq_zero.1 (show c3 * w3 = 0 by linarith) with e | e <;> [linarith; exact e]
  constructor
  · by_contra H
    push Not at H
    obtain ⟨e0, e1, e2, e3⟩ := key h H.1 H.2.1 H.2.2.1 H.2.2.2
    rcases hne with e | e | e | e <;> contradiction
  · by_contra H
    push Not at H
    have h' : c0 * -v0 + c1 * -v1 + c2 * -v2 + c3 * -v3 = 0 := by linarith
    obtain ⟨e0, e1, e2, e3⟩ := key h' (by linarith [H.1]) (by linarith [H.2.1])
      (by linarith [H.2.2.1]) (by linarith [H.2.2.2])
    rcases hne with e | e | e | e <;> [exact e (by linarith); exact e (by linarith);
      exact e (by linarith); exact e (by linarith)]

/-- A line through three collinear points of `ℝ²`, with a unit normal. -/
lemma exists_line (p q r : Fin 2 → ℝ) (h : Collinear3 p q r) :
    ∃ b : Fin 2 → ℝ, b 0 ^ 2 + b 1 ^ 2 = 1 ∧ b 0 * q 0 + b 1 * q 1 = b 0 * p 0 + b 1 * p 1 ∧
      b 0 * r 0 + b 1 * r 1 = b 0 * p 0 + b 1 * p 1 := by
  unfold Collinear3 at h
  by_cases hq : q 0 - p 0 = 0 ∧ q 1 - p 1 = 0
  · by_cases hr : r 0 - p 0 = 0 ∧ r 1 - p 1 = 0
    · refine ⟨![1, 0], by simp, ?_, ?_⟩ <;> simp <;> linarith [hq.1, hr.1]
    · set w0 := r 0 - p 0
      set w1 := r 1 - p 1
      have hs : 0 < w0 ^ 2 + w1 ^ 2 := by
        by_contra hs; push Not at hs
        exact hr ⟨by nlinarith [sq_nonneg w0, sq_nonneg w1], by nlinarith [sq_nonneg w0, sq_nonneg w1]⟩
      set s := Real.sqrt (w0 ^ 2 + w1 ^ 2)
      have hs' : 0 < s := Real.sqrt_pos.2 hs
      have hss : s ^ 2 = w0 ^ 2 + w1 ^ 2 := Real.sq_sqrt hs.le
      refine ⟨![-w1 / s, w0 / s], ?_, ?_, ?_⟩
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        field_simp; linarith
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        field_simp; linear_combination (-w1) * hq.1 + w0 * hq.2
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        field_simp; ring
  · set w0 := q 0 - p 0
    set w1 := q 1 - p 1
    have hs : 0 < w0 ^ 2 + w1 ^ 2 := by
      by_contra hs; push Not at hs
      exact hq ⟨by nlinarith [sq_nonneg w0, sq_nonneg w1], by nlinarith [sq_nonneg w0, sq_nonneg w1]⟩
    set s := Real.sqrt (w0 ^ 2 + w1 ^ 2)
    have hs' : 0 < s := Real.sqrt_pos.2 hs
    have hss : s ^ 2 = w0 ^ 2 + w1 ^ 2 := Real.sq_sqrt hs.le
    refine ⟨![-w1 / s, w0 / s], ?_, ?_, ?_⟩
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp; linarith
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp; ring
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp; linear_combination h

/-- A coordinate is at most the Euclidean norm. -/
lemma abs_le_euclNorm (v : Fin 2 → ℝ) (k : Fin 2) : |v k| ≤ euclNorm v := by
  unfold euclNorm
  apply Real.abs_le_sqrt
  rw [Fin.sum_univ_two]
  fin_cases k <;> simp <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]

/-- By (6.3), `b · Φ` is not constant for a unit vector `b`. -/
lemma exists_ne_of_sublinear (Φ : Pt 2 → Fin 2 → ℝ) (hsub : Sublinear Φ) (b : Fin 2 → ℝ)
    (hb : b 0 ^ 2 + b 1 ^ 2 = 1) (t : ℝ) : ∃ x, b 0 * Φ x 0 + b 1 * Φ x 1 ≠ t := by
  by_contra H
  push Not at H
  obtain ⟨n, hn⟩ := ((hsub (1 / 16) (by norm_num)).and (eventually_ge_atTop 1)).exists
  obtain ⟨hn, hn1⟩ := hn
  have hn1' : (1:ℝ) ≤ n := by exact_mod_cast hn1
  have CS : ∀ r : Fin 2 → ℝ, |b 0 * r 0 + b 1 * r 1| ≤ euclNorm r := by
    intro r; unfold euclNorm; apply Real.abs_le_sqrt; rw [Fin.sum_univ_two]
    nlinarith [sq_nonneg (b 0 * r 1 - b 1 * r 0)]
  have coord : ∀ i : Fin 2, -(1 / 16) ≤ b i ∧ b i ≤ 1 / 16 := by
    intro i
    set x : Pt 2 := (n : ℤ) • unitVec i with hxdef
    have hx : x ∈ cube 2 n := by
      simp only [x, cube, Fintype.mem_piFinset, Finset.mem_Icc]
      intro k; by_cases hk : k = i <;> simp [unitVec, hk]
    have hx' : -x ∈ cube 2 n := by
      simp only [x, cube, Fintype.mem_piFinset, Finset.mem_Icc]
      intro k; by_cases hk : k = i <;> simp [unitVec, hk]
    have d1 : |b 0 * (Φ x 0 - x 0) + b 1 * (Φ x 1 - x 1)| ≤ 1 / 16 * n :=
      (CS fun k => Φ x k - x k).trans (hn x hx)
    have d2 : |b 0 * (Φ (-x) 0 - (-x) 0) + b 1 * (Φ (-x) 1 - (-x) 1)| ≤ 1 / 16 * n :=
      (CS fun k => Φ (-x) k - (-x) k).trans (hn (-x) hx')
    have bx : b 0 * ((x 0 : ℤ) : ℝ) + b 1 * ((x 1 : ℤ) : ℝ) = n * b i := by
      fin_cases i <;> simp [x, unitVec] <;> ring
    have e1 := H x
    have e2 := H (-x)
    have f1 : b 0 * (Φ x 0 - x 0) + b 1 * (Φ x 1 - x 1) = t - n * b i := by
      rw [← e1, ← bx]; ring
    have f2 : b 0 * (Φ (-x) 0 - (-x) 0) + b 1 * (Φ (-x) 1 - (-x) 1) = t + n * b i := by
      rw [← e2, ← neg_neg ((n : ℝ) * b i), ← bx]; push_cast [Pi.neg_apply]; ring
    rw [f1] at d1
    rw [f2] at d2
    obtain ⟨a1, a2⟩ := abs_le.1 d1
    obtain ⟨a3, a4⟩ := abs_le.1 d2
    constructor <;> nlinarith
  obtain ⟨c1, c2⟩ := coord 0
  obtain ⟨c3, c4⟩ := coord 1
  nlinarith

lemma fv_eq (z : Pt 2) (l : Fin 4) : faceVertex z l = z + faceVertex 0 l := by
  fin_cases l
  · simp [faceVertex]
  · simp [faceVertex]
  · simp [faceVertex]; abel
  · simp [faceVertex]

lemma fv_inj (z : Pt 2) : Function.Injective (faceVertex z) := by
  intro l l' h
  rw [fv_eq z l, fv_eq z l'] at h
  have h' := add_left_cancel h
  clear h
  revert h'
  revert l'
  revert l
  decide

end SqLat.NC

open Relation SqLat.NC in
/-- **Lemma 6.3**, for a fixed realization: under the hypotheses of `lemma_6_2_det` and its
conclusion, no three vertices of a face have collinear images under `Φ`. -/
theorem lemma_6_3_det {Λ : ℝ} (hΛ : 1 ≤ Λ) (c : Pt 2 → Fin 2 → ℝ) (hc : CondBounds Λ c)
    (Φ : Pt 2 → Fin 2 → ℝ) (hΦ : ∀ k, CHarmonic c (fun x => Φ x k)) (hsub : Sublinear Φ)
    (hconn : ∀ b : Fin 2 → ℝ, b 0 ^ 2 + b 1 ^ 2 = 1 → ∀ t : ℝ,
      ZConnected {x : Pt 2 | t < b 0 * Φ x 0 + b 1 * Φ x 1}) :
    ∀ z : Pt 2, ∀ l₁ l₂ l₃ : Fin 4, l₁ ≠ l₂ → l₁ ≠ l₃ → l₂ ≠ l₃ →
      ¬ Collinear3 (Φ (faceVertex z l₁)) (Φ (faceVertex z l₂)) (Φ (faceVertex z l₃)) := by
  classical
  intro z l₁ l₂ l₃ h12 h13 h23 hcol
  have hcpos : ∀ x j, 0 < c x j := fun x j =>
    lt_of_lt_of_le (inv_pos.2 (by linarith)) (hc x j).1
  obtain ⟨b, hb, hq, hr⟩ := exists_line _ _ _ hcol
  set t := b 0 * Φ (faceVertex z l₁) 0 + b 1 * Φ (faceVertex z l₁) 1 with ht
  set U0 : Pt 2 → ℝ := fun x => b 0 * Φ x 0 + b 1 * Φ x 1 - t with hU0
  have hU0harm : ∀ x, condLap c U0 x = 0 := fun x => by
    rw [hU0, condLap_lin, hΦ 0 x, hΦ 1 x]; ring
  -- the three vertices on the line, and the enlarged graph
  set L : Fin 3 → Fin 4 := ![l₁, l₂, l₃] with hL
  have hLinj : Function.Injective L := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [L]
  set y : Fin 3 → Pt 2 := fun k => faceVertex z (L k) with hydef
  have hyv : ∀ k, ∃ l, y k = faceVertex z l := fun k => ⟨L k, rfl⟩
  have hyinj : Function.Injective y := (fv_inj z).comp hLinj
  have hyU : ∀ k, U0 (y k) = 0 := by
    intro k
    fin_cases k
    · simp [y, L, U0, ht]
    · simp [y, L, U0, ht, hq]
    · simp [y, L, U0, ht, hr]
  set u : Option (Pt 2) → ℝ := fun w => w.elim 0 U0 with hu
  set Adj := FaceGraphAdj y with hAdj
  set Z : Set (Option (Pt 2)) := {w | u w = 0 ∧ ∀ w', Adj w w' → u w' = 0} with hZ
  set R : Option (Pt 2) → Option (Pt 2) → Prop := fun a b => a ∈ Z ∧ b ∈ Z ∧ Adj a b with hR
  set U : Set (Option (Pt 2)) := {w | ReflTransGen R none w} with hU
  set W : Set (Option (Pt 2)) := {w | w ∉ U ∧ ∃ p ∈ U, Adj p w} with hW
  have hnoneZ : none ∈ Z := by
    refine ⟨rfl, fun w' hw' => ?_⟩
    cases w' with
    | none => exact absurd hw' (by simp [hAdj, FaceGraphAdj])
    | some a =>
      obtain ⟨k, rfl⟩ := hw'
      exact hyU k
  have hUZ : ∀ w ∈ U, w ∈ Z := by
    intro w hw
    induction hw with
    | refl => exact hnoneZ
    | tail _ hbc _ => exact hbc.2.1
  have hnoneU : none ∈ U := ReflTransGen.refl
  have hU_u : ∀ w ∈ U, u w = 0 := fun w hw => (hUZ w hw).1
  have hWu : ∀ w ∈ W, u w = 0 := by
    rintro w ⟨_, p, hp, hpw⟩
    exact (hUZ p hp).2 w hpw
  have hWnb : ∀ w ∈ W, ∃ w', Adj w w' ∧ u w' ≠ 0 := by
    rintro w ⟨hwU, p, hp, hpw⟩
    by_contra H
    push Not at H
    exact hwU (ReflTransGen.tail hp ⟨hUZ p hp, ⟨hWu w ⟨hwU, p, hp, hpw⟩, H⟩, hpw⟩)
  -- a site of `W` has neighbours of both signs, by the harmonic equation
  have hWsign : ∀ x, some x ∈ W → (∃ a, 0 < U0 a ∧ ZAdj a x) ∧ (∃ a, U0 a < 0 ∧ ZAdj a x) := by
    intro x hxW
    have hux : U0 x = 0 := hWu _ hxW
    obtain ⟨w', hw', hw'ne⟩ := hWnb _ hxW
    cases w' with
    | none => exact absurd rfl hw'ne
    | some a =>
      have hh := hU0harm x
      simp only [condLap, Fin.sum_univ_two, hux, sub_zero] at hh
      have hne : U0 (x + e₁) ≠ 0 ∨ U0 (x - e₁) ≠ 0 ∨ U0 (x + e₂) ≠ 0 ∨ U0 (x - e₂) ≠ 0 := by
        by_contra H
        push Not at H
        apply hw'ne
        show U0 a = 0
        obtain ⟨j, hj | hj⟩ := hw' <;> fin_cases j <;> rw [hj]
        exacts [H.1, H.2.2.1, H.2.1, H.2.2.2]
      obtain ⟨hp, hn⟩ := both_signs (hcpos x 0) (hcpos (x - e₁) 0) (hcpos x 1) (hcpos (x - e₂) 1)
        (by linarith [hh]) hne
      have adj1 : ZAdj (x + e₁) x := ⟨0, Or.inr (by abel)⟩
      have adj2 : ZAdj (x - e₁) x := ⟨0, Or.inl (by abel)⟩
      have adj3 : ZAdj (x + e₂) x := ⟨1, Or.inr (by abel)⟩
      have adj4 : ZAdj (x - e₂) x := ⟨1, Or.inl (by abel)⟩
      constructor
      · rcases hp with h | h | h | h
        exacts [⟨_, h, adj1⟩, ⟨_, h, adj2⟩, ⟨_, h, adj3⟩, ⟨_, h, adj4⟩]
      · rcases hn with h | h | h | h
        exacts [⟨_, h, adj1⟩, ⟨_, h, adj2⟩, ⟨_, h, adj3⟩, ⟨_, h, adj4⟩]
  -- `W` has at least three vertices: removing at most two does not disconnect the graph
  obtain ⟨x₀, hx₀⟩ := exists_ne_of_sublinear Φ hsub b hb t
  have hx₀' : u (some x₀) ≠ 0 := fun h => hx₀ (by
    have : U0 x₀ = 0 := h
    simp only [hU0] at this
    linarith)
  have hnew : ∀ X : Finset (Option (Pt 2)), X.card ≤ 2 → ∃ w ∈ W, w ∉ X := by
    intro X hX
    set X' := X.filter (· ∈ W) with hX'def
    have hX' : X'.card ≤ 2 := (card_filter_le _ _).trans hX
    have h1 : none ∉ X' := fun h => (mem_filter.1 h).2.1 hnoneU
    have h2 : some x₀ ∉ X' := fun h => hx₀' (hWu _ (mem_filter.1 h).2)
    have hpath := face_graph_three_connected z y hyv hyinj X' hX' none (some x₀) h1 h2
    obtain ⟨p, q, hp, hq, hpq⟩ :=
      rtg_exit (P := fun w => w ∈ U) hpath hnoneU (fun h => hx₀' (hU_u _ h))
    exact ⟨q, ⟨hq, p, hp, hpq.2.2⟩, fun hqX => hpq.2.1 (mem_filter.2 ⟨hqX, hq, p, hp, hpq.2.2⟩)⟩
  obtain ⟨w₀, hw₀, -⟩ := hnew ∅ (by simp)
  obtain ⟨w₁, hw₁, hw₁0⟩ := hnew {w₀} (by simp)
  obtain ⟨w₂, hw₂, hw₂01⟩ := hnew {w₀, w₁} card_le_two
  have d10 : w₁ ≠ w₀ := by simpa using hw₁0
  have d20 : w₂ ≠ w₀ := fun h => hw₂01 (by simp [h])
  have d21 : w₂ ≠ w₁ := fun h => hw₂01 (by simp [h])
  set w : Fin 3 → Option (Pt 2) := ![w₀, w₁, w₂] with hwdef
  have hwinj : Function.Injective w := by
    intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first
      | rfl
      | (exfalso; first
          | exact d10 hij | exact d10 hij.symm | exact d20 hij | exact d20 hij.symm
          | exact d21 hij | exact d21 hij.symm)
  have hwW : ∀ l, w l ∈ W := by
    intro l; fin_cases l
    exacts [hw₀, hw₁, hw₂]
  -- the three disjoint connected sets
  set Pos : Set (Option (Pt 2)) := {v | 0 < u v} with hPos
  set Neg : Set (Option (Pt 2)) := {v | u v < 0} with hNeg
  set A : Fin 3 → Set (Option (Pt 2)) := ![U, Pos, Neg] with hAdef
  have hA0 : A 0 = U := rfl
  have hA1 : A 1 = Pos := rfl
  have hA2 : A 2 = Neg := rfl
  have hdisj : ∀ k l, k ≠ l → Disjoint (A k) (A l) := by
    have dUP : Disjoint U Pos := Set.disjoint_left.2 fun v h1 h2 => by
      have := hU_u v h1; simp only [hPos, Set.mem_setOf_eq] at h2; linarith
    have dUN : Disjoint U Neg := Set.disjoint_left.2 fun v h1 h2 => by
      have := hU_u v h1; simp only [hNeg, Set.mem_setOf_eq] at h2; linarith
    have dPN : Disjoint Pos Neg := Set.disjoint_left.2 fun v h1 h2 => by
      simp only [hPos, hNeg, Set.mem_setOf_eq] at h1 h2; linarith
    intro k l hkl
    fin_cases k <;> fin_cases l
    all_goals first
      | exact absurd rfl hkl
      | exact dUP | exact dUN | exact dPN | exact dUP.symm | exact dUN.symm | exact dPN.symm
  have hwA : ∀ k l, w l ∉ A k := by
    intro k l
    have h0 := hWu _ (hwW l)
    fin_cases k
    · exact (hwW l).1
    · show ¬ (0 < u (w l)); rw [h0]; exact lt_irrefl 0
    · show ¬ (u (w l) < 0); rw [h0]; exact lt_irrefl 0
  have hUpath : ∀ v, ReflTransGen R none v →
      ReflTransGen (fun a b => a ∈ U ∧ b ∈ U ∧ Adj a b) none v := by
    intro v hv
    induction hv with
    | refl => exact ReflTransGen.refl
    | @tail p q hp hpq ih => exact ReflTransGen.tail ih ⟨hp, ReflTransGen.tail hp hpq, hpq.2.2⟩
  have hsetconn : ∀ (S : Set (Option (Pt 2))) (T : Set (Pt 2)), ZConnected T →
      (∀ v, v ∈ S ↔ ∃ x ∈ T, v = some x) →
      ∀ a ∈ S, ∀ b ∈ S, ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ Adj a b) a b := by
    intro S T hT hST a ha b hb
    obtain ⟨x, hx, rfl⟩ := (hST a).1 ha
    obtain ⟨x', hx', rfl⟩ := (hST b).1 hb
    exact ReflTransGen.lift some (fun p q h => ⟨(hST _).2 ⟨p, h.1, rfl⟩, (hST _).2 ⟨q, h.2.1, rfl⟩,
      h.2.2⟩) x x' (hT x hx x' hx')
  have hconnA : ∀ k, ∀ a ∈ A k, ∀ b ∈ A k,
      ReflTransGen (fun a b => a ∈ A k ∧ b ∈ A k ∧ Adj a b) a b := by
    intro k
    fin_cases k
    · intro a ha b hb
      exact (rtg_symm (fun p q h => ⟨h.2.1, h.1, faceAdj_symm y p q h.2.2⟩)
        (hUpath a ha)).trans (hUpath b hb)
    · refine hsetconn Pos _ (hconn b hb t) fun v => ?_
      cases v with
      | none => simp [hPos, u]
      | some x =>
        show 0 < U0 x ↔ ∃ x' ∈ {x : Pt 2 | t < b 0 * Φ x 0 + b 1 * Φ x 1}, some x = some x'
        constructor
        · intro h
          refine ⟨x, ?_, rfl⟩
          simp only [hU0] at h
          show t < b 0 * Φ x 0 + b 1 * Φ x 1
          linarith
        · rintro ⟨x', hx', hxx'⟩
          obtain rfl := Option.some.inj hxx'
          simp only [Set.mem_setOf_eq] at hx'
          simp only [hU0]
          linarith
    · refine hsetconn Neg _ (hconn (-b) (by simp [hb]) (-t)) fun v => ?_
      cases v with
      | none => simp [hNeg, u]
      | some x =>
        show U0 x < 0 ↔ ∃ x' ∈ {x : Pt 2 | -t < (-b) 0 * Φ x 0 + (-b) 1 * Φ x 1}, some x = some x'
        constructor
        · intro h
          refine ⟨x, ?_, rfl⟩
          simp only [hU0] at h
          show -t < (-b) 0 * Φ x 0 + (-b) 1 * Φ x 1
          simp only [Pi.neg_apply]
          linarith
        · rintro ⟨x', hx', hxx'⟩
          obtain rfl := Option.some.inj hxx'
          simp only [Set.mem_setOf_eq, Pi.neg_apply] at hx'
          simp only [hU0]
          linarith
  have hnb : ∀ k l, ∃ a ∈ A k, Adj a (w l) := by
    intro k l
    have hl := hwW l
    obtain ⟨x, hx⟩ : ∃ x, w l = some x := by
      cases h : w l with
      | none => exact absurd hnoneU (h ▸ hl).1
      | some x => exact ⟨x, rfl⟩
    rw [hx] at hl ⊢
    obtain ⟨⟨a, ha, haz⟩, ⟨a', ha', haz'⟩⟩ := hWsign x hl
    fin_cases k
    · obtain ⟨p, hp, hpw⟩ := hl.2
      exact ⟨p, hp, hpw⟩
    · exact ⟨some a, ha, haz⟩
    · exact ⟨some a', ha', haz'⟩
  exact face_graph_no_K33 z y hyv hyinj w hwinj A hdisj hwA hconnA hnb

/-- **Lemma 6.3.** Almost surely, no three vertices of a face have collinear images under `Φ`. -/
theorem lemma_6_3 {Λ : ℝ} (hΛ : 1 ≤ Λ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (c : Ω → Pt 2 → Fin 2 → ℝ) (Φ : Ω → Pt 2 → Fin 2 → ℝ)
    (hbd : ∀ᵐ ω ∂P, CondBounds Λ (c ω)) (hΦ : ∀ᵐ ω ∂P, ∀ k, CHarmonic (c ω) (fun x => Φ ω x k))
    (hsub : ∀ᵐ ω ∂P, Sublinear (Φ ω)) :
    ∀ᵐ ω ∂P, ∀ z : Pt 2, ∀ l₁ l₂ l₃ : Fin 4, l₁ ≠ l₂ → l₁ ≠ l₃ → l₂ ≠ l₃ →
      ¬ Collinear3 (Φ ω (faceVertex z l₁)) (Φ ω (faceVertex z l₂)) (Φ ω (faceVertex z l₃)) := by
  filter_upwards [hbd, hΦ, hsub] with ω h1 h2 h3
  exact lemma_6_3_det hΛ (c ω) h1 (Φ ω) h2 h3 (lemma_6_2_det hΛ (c ω) h1 (Φ ω) h2 h3)

namespace SqLat.Aff

/-- The slope `a` fits `h` along `p → r`: `h(r) - h(p) = a · (Φ(r) - Φ(p))`. -/
def Works (Φ : Pt 2 → Fin 2 → ℝ) (h : Pt 2 → ℝ) (a : Fin 2 → ℝ) (p r : Pt 2) : Prop :=
  h r - h p = a 0 * (Φ r 0 - Φ p 0) + a 1 * (Φ r 1 - Φ p 1)

variable {Φ : Pt 2 → Fin 2 → ℝ} {h : Pt 2 → ℝ}

lemma Works.symm {a : Fin 2 → ℝ} {p r : Pt 2} (h1 : Works Φ h a p r) : Works Φ h a r p := by
  unfold Works at *; linarith

lemma Works.trans {a : Fin 2 → ℝ} {p r s : Pt 2} (h1 : Works Φ h a p r) (h2 : Works Φ h a r s) :
    Works Φ h a p s := by
  unfold Works at *; linarith

/-- Cramer's rule in the plane. -/
lemma cramer {X0 X1 Y0 Y1 : ℝ} (hD : X0 * Y1 - X1 * Y0 ≠ 0) (α β : ℝ) :
    ∃ r : Fin 2 → ℝ, r 0 * X0 + r 1 * X1 = α ∧ r 0 * Y0 + r 1 * Y1 = β := by
  refine ⟨![(α * Y1 - β * X1) / (X0 * Y1 - X1 * Y0), (β * X0 - α * Y0) / (X0 * Y1 - X1 * Y0)],
    ?_, ?_⟩
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hD]; ring
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hD]; ring

lemma cramer_unique {X0 X1 Y0 Y1 : ℝ} (hD : X0 * Y1 - X1 * Y0 ≠ 0) {r r' : Fin 2 → ℝ}
    (h1 : r 0 * X0 + r 1 * X1 = r' 0 * X0 + r' 1 * X1)
    (h2 : r 0 * Y0 + r 1 * Y1 = r' 0 * Y0 + r' 1 * Y1) : r = r' := by
  have e0 : (r 0 - r' 0) * (X0 * Y1 - X1 * Y0) = 0 := by linear_combination Y1 * h1 - X1 * h2
  have e1 : (r 1 - r' 1) * (X0 * Y1 - X1 * Y0) = 0 := by linear_combination X0 * h2 - Y0 * h1
  funext i
  fin_cases i
  · have := (mul_eq_zero.1 e0).resolve_right hD
    show r 0 = r' 0
    linarith
  · have := (mul_eq_zero.1 e1).resolve_right hD
    show r 1 = r' 1
    linarith

/-- A slope through three points with non-collinear images. -/
lemma exists_works {p r₁ r₂ : Pt 2} (hN : ¬ Collinear3 (Φ p) (Φ r₁) (Φ r₂)) :
    ∃ a, Works Φ h a p r₁ ∧ Works Φ h a p r₂ := by
  obtain ⟨a, h1, h2⟩ := cramer hN (h r₁ - h p) (h r₂ - h p)
  exact ⟨a, by unfold Works; linarith, by unfold Works; linarith⟩

lemma works_unique {p r₁ r₂ : Pt 2} (hN : ¬ Collinear3 (Φ p) (Φ r₁) (Φ r₂)) {a a' : Fin 2 → ℝ}
    (h1 : Works Φ h a p r₁) (h2 : Works Φ h a p r₂) (h1' : Works Φ h a' p r₁)
    (h2' : Works Φ h a' p r₂) : a = a' := by
  unfold Works at *
  exact cramer_unique hN (by linarith) (by linarith)

/-- The linear combination `q · (Φ, h)`. -/
def qV (Φ : Pt 2 → Fin 2 → ℝ) (h : Pt 2 → ℝ) (q : Fin 3 → ℝ) : Pt 2 → ℝ :=
  fun y => q 0 * Φ y 0 + q 1 * Φ y 1 + q 2 * h y

lemma qV_sub (q : Fin 3 → ℝ) (y x : Pt 2) :
    qV Φ h q y - qV Φ h q x = q 0 * (Φ y 0 - Φ x 0) + q 1 * (Φ y 1 - Φ x 1) + q 2 * (h y - h x) := by
  unfold qV; ring

/-- Proof of Lemma 6.4, faces: if the slope `a` fits two edges of a face from its corner `z`, it fits
the opposite vertex too; otherwise the four points `V(z)` are affinely independent and an affine
function with values `1, -1, 1, -1` gives (6.2) for some `q · V`. -/
lemma face_works (hN : ∀ z : Pt 2, ∀ l₁ l₂ l₃ : Fin 4, l₁ ≠ l₂ → l₁ ≠ l₃ → l₂ ≠ l₃ →
      ¬ Collinear3 (Φ (faceVertex z l₁)) (Φ (faceVertex z l₂)) (Φ (faceVertex z l₃)))
    (hS : ∀ q : Fin 3 → ℝ, ∀ z, ¬ AltFace (qV Φ h q) z) (z : Pt 2) (a : Fin 2 → ℝ)
    (h1 : Works Φ h a z (z + e₁)) (h3 : Works Φ h a z (z + e₂)) : Works Φ h a z (z + e₁ + e₂) := by
  by_contra hne
  set δ := h (z + e₁ + e₂) - h z -
    (a 0 * (Φ (z + e₁ + e₂) 0 - Φ z 0) + a 1 * (Φ (z + e₁ + e₂) 1 - Φ z 1)) with hδdef
  have hδ : δ ≠ 0 := fun h0 => hne (by unfold Works; linarith)
  have hD : (Φ (z + e₁) 0 - Φ z 0) * (Φ (z + e₂) 1 - Φ z 1) -
      (Φ (z + e₁) 1 - Φ z 1) * (Φ (z + e₂) 0 - Φ z 0) ≠ 0 :=
    hN z 0 1 3 (by decide) (by decide) (by decide)
  obtain ⟨r, hr1, hr3⟩ := cramer hD (-2) (-2)
  set s := -(r 0 * (Φ (z + e₁ + e₂) 0 - Φ z 0) + r 1 * (Φ (z + e₁ + e₂) 1 - Φ z 1)) / δ with hs
  have hsδ : s * δ = -(r 0 * (Φ (z + e₁ + e₂) 0 - Φ z 0) + r 1 * (Φ (z + e₁ + e₂) 1 - Φ z 1)) := by
    rw [hs]; field_simp
  set q : Fin 3 → ℝ := ![r 0 - s * a 0, r 1 - s * a 1, s] with hq
  have q0 : q 0 = r 0 - s * a 0 := rfl
  have q1 : q 1 = r 1 - s * a 1 := rfl
  have q2 : q 2 = s := rfl
  apply hS q z
  unfold Works at h1 h3
  have v1 : qV Φ h q (z + e₁) - qV Φ h q z = -2 := by
    rw [qV_sub, q0, q1, q2]; linear_combination hr1 + s * h1
  have v3 : qV Φ h q (z + e₂) - qV Φ h q z = -2 := by
    rw [qV_sub, q0, q1, q2]; linear_combination hr3 + s * h3
  have v2 : qV Φ h q (z + e₁ + e₂) - qV Φ h q z = 0 := by
    rw [qV_sub, q0, q1, q2]; linear_combination hsδ - s * hδdef
  refine ⟨?_, ?_, ?_⟩
  · have : qV Φ h q (z + e₁ + e₂) - qV Φ h q (z + e₁) = 2 := by linarith
    rw [v1, this]; norm_num
  · have e1 : qV Φ h q (z + e₁ + e₂) - qV Φ h q (z + e₁) = 2 := by linarith
    have e2 : qV Φ h q (z + e₂) - qV Φ h q (z + e₁ + e₂) = -2 := by linarith
    rw [e1, e2]; norm_num
  · have e2 : qV Φ h q (z + e₂) - qV Φ h q (z + e₁ + e₂) = -2 := by linarith
    have e3 : qV Φ h q z - qV Φ h q (z + e₂) = 2 := by linarith
    rw [e2, e3]; norm_num

/-- Proof of Lemma 6.4, sites: if the slope `a` fits the edges from `x` to `x + e₁` and `x + e₂`, it
fits the other two edges at `x`; otherwise the four vectors `V(y) - V(x)` span `ℝ³` and some `q · V`
satisfies (6.1). -/
lemma site_works (c : Pt 2 → Fin 2 → ℝ) (hc : ∀ x j, 0 < c x j)
    (hΦ : ∀ k, CHarmonic c (fun x => Φ x k)) (hh : CHarmonic c h)
    (hN : ∀ z : Pt 2, ∀ l₁ l₂ l₃ : Fin 4, l₁ ≠ l₂ → l₁ ≠ l₃ → l₂ ≠ l₃ →
      ¬ Collinear3 (Φ (faceVertex z l₁)) (Φ (faceVertex z l₂)) (Φ (faceVertex z l₃)))
    (hS : ∀ q : Fin 3 → ℝ, ∀ x, ¬ AltSite (qV Φ h q) x) (x : Pt 2) (a : Fin 2 → ℝ)
    (h1 : Works Φ h a x (x + e₁)) (h3 : Works Φ h a x (x + e₂)) :
    Works Φ h a x (x - e₁) ∧ Works Φ h a x (x - e₂) := by
  have c0 := hc x 0
  have c1 := hc x 1
  have c2 := hc (x - e₁) 0
  have c3 := hc (x - e₂) 1
  unfold Works at h1 h3
  set δ2 := h (x - e₁) - h x - (a 0 * (Φ (x - e₁) 0 - Φ x 0) + a 1 * (Φ (x - e₁) 1 - Φ x 1))
    with hδ2def
  have hδ2 : δ2 = 0 := by
    by_contra hδ
    have hD : (Φ (x + e₁) 0 - Φ x 0) * (Φ (x + e₂) 1 - Φ x 1) -
        (Φ (x + e₁) 1 - Φ x 1) * (Φ (x + e₂) 0 - Φ x 0) ≠ 0 :=
      hN x 0 1 3 (by decide) (by decide) (by decide)
    obtain ⟨r, hr1, hr3⟩ := cramer hD (1 / c x 0) (-(1 / c x 1))
    set s := (1 / c (x - e₁) 0 - (r 0 * (Φ (x - e₁) 0 - Φ x 0) + r 1 * (Φ (x - e₁) 1 - Φ x 1))) / δ2
      with hs
    have hsδ : s * δ2 =
        1 / c (x - e₁) 0 - (r 0 * (Φ (x - e₁) 0 - Φ x 0) + r 1 * (Φ (x - e₁) 1 - Φ x 1)) := by
      rw [hs]; field_simp
    set q : Fin 3 → ℝ := ![r 0 - s * a 0, r 1 - s * a 1, s] with hq
    have q0 : q 0 = r 0 - s * a 0 := rfl
    have q1 : q 1 = r 1 - s * a 1 := rfl
    have q2 : q 2 = s := rfl
    apply hS q x
    have w0 : qV Φ h q (x + e₁) - qV Φ h q x = 1 / c x 0 := by
      rw [qV_sub, q0, q1, q2]; linear_combination hr1 + s * h1
    have w1 : qV Φ h q (x + e₂) - qV Φ h q x = -(1 / c x 1) := by
      rw [qV_sub, q0, q1, q2]; linear_combination hr3 + s * h3
    have w2 : qV Φ h q (x - e₁) - qV Φ h q x = 1 / c (x - e₁) 0 := by
      rw [qV_sub, q0, q1, q2]; linear_combination hsδ - s * hδ2def
    have hqh : condLap c (qV Φ h q) x = 0 := by
      have e := hΦ 0 x
      have e' := hΦ 1 x
      have e'' := hh x
      simp only [condLap, Fin.sum_univ_two, qV] at e e' e'' ⊢
      linear_combination q 0 * e + q 1 * e' + q 2 * e''
    simp only [condLap, Fin.sum_univ_two] at hqh
    have hq' : c x 0 * (1 / c x 0) + c (x - e₁) 0 * (1 / c (x - e₁) 0) +
        (c x 1 * (-(1 / c x 1)) + c (x - e₂) 1 * (qV Φ h q (x - e₂) - qV Φ h q x)) = 0 := by
      rw [← w0, ← w1, ← w2]; exact hqh
    rw [mul_one_div_cancel c0.ne', mul_one_div_cancel c2.ne', mul_neg, mul_one_div_cancel c1.ne']
      at hq'
    have w3 : qV Φ h q (x - e₂) - qV Φ h q x < 0 := by
      by_contra H; push Not at H; nlinarith [mul_nonneg c3.le H]
    refine ⟨?_, ?_, ?_⟩
    · rw [w0, w1]
      exact mul_neg_of_pos_of_neg (by positivity) (neg_neg_of_pos (by positivity))
    · rw [w1, w2]
      exact mul_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (by positivity)
    · rw [w2]
      exact mul_neg_of_pos_of_neg (by positivity) w3
  refine ⟨by unfold Works; linarith, ?_⟩
  have e := hh x
  have e0 := hΦ 0 x
  have e1 := hΦ 1 x
  simp only [condLap, Fin.sum_univ_two] at e e0 e1
  have h2 : h (x - e₁) - h x = a 0 * (Φ (x - e₁) 0 - Φ x 0) + a 1 * (Φ (x - e₁) 1 - Φ x 1) := by
    linarith
  have key : c (x - e₂) 1 * (h (x - e₂) - h x -
      (a 0 * (Φ (x - e₂) 0 - Φ x 0) + a 1 * (Φ (x - e₂) 1 - Φ x 1))) = 0 := by
    linear_combination e - a 0 * e0 - a 1 * e1 - c x 0 * h1 - c x 1 * h3 - c (x - e₁) 0 * h2
  have := (mul_eq_zero.1 key).resolve_left c3.ne'
  unfold Works; linarith

/-- A function on `ℤ²` that is invariant along every edge is constant. -/
lemma const_of_edges (f : Pt 2 → ℝ) (hedge : ∀ x j, f (x + unitVec j) = f x) (x : Pt 2) :
    f x = f 0 := by
  have hx : x = (0 + x 0 • unitVec 0) + x 1 • unitVec 1 := by
    ext k; fin_cases k <;> simp [unitVec]
  calc f x = f ((0 + x 0 • unitVec 0) + x 1 • unitVec 1) := by rw [← hx]
    _ = f 0 := by rw [SqLat.Rec.line_const f hedge, SqLat.Rec.line_const f hedge]

/-- The deterministic content of Lemma 6.4. -/
lemma affine_det (c : Pt 2 → Fin 2 → ℝ) (hc : ∀ x j, 0 < c x j) (hΦ0 : Φ 0 = 0)
    (hΦ : ∀ k, CHarmonic c (fun x => Φ x k)) (hh : CHarmonic c h)
    (hN : ∀ z : Pt 2, ∀ l₁ l₂ l₃ : Fin 4, l₁ ≠ l₂ → l₁ ≠ l₃ → l₂ ≠ l₃ →
      ¬ Collinear3 (Φ (faceVertex z l₁)) (Φ (faceVertex z l₂)) (Φ (faceVertex z l₃)))
    (hS : ∀ q : Fin 3 → ℝ, (∀ x, ¬ AltSite (qV Φ h q) x) ∧ ∀ z, ¬ AltFace (qV Φ h q) z) :
    ∃ a : Fin 2 → ℝ, ∀ x, h x = a 0 * Φ x 0 + a 1 * Φ x 1 + h 0 := by
  -- the slope at each site, from the face with corner `x`
  have hex : ∀ x : Pt 2, ∃ a, Works Φ h a x (x + e₁) ∧ Works Φ h a x (x + e₂) := fun x =>
    exists_works (hN x 0 1 3 (by decide) (by decide) (by decide))
  choose A hA1 hA2 using hex
  have hA3 : ∀ x, Works Φ h (A x) x (x + e₁ + e₂) := fun x =>
    face_works hN (fun q => (hS q).2) x (A x) (hA1 x) (hA2 x)
  have hA4 : ∀ x, Works Φ h (A x) x (x - e₁) ∧ Works Φ h (A x) x (x - e₂) := fun x =>
    site_works c hc hΦ hh hN (fun q => (hS q).1) x (A x) (hA1 x) (hA2 x)
  -- the slopes agree at neighbouring sites
  have hsub1 : ∀ x, A (x - e₁) = A x := by
    intro x
    have hN' := hN (x - e₁) 0 1 2 (by decide) (by decide) (by decide)
    have e1 : x - e₁ + e₁ = x := sub_add_cancel x e₁
    have e2 : x - e₁ + e₁ + e₂ = x + e₂ := by rw [e1]
    have hN'' : ¬ Collinear3 (Φ (x - e₁)) (Φ x) (Φ (x + e₂)) := by
      simpa [PlanarCount.fv0, PlanarCount.fv1, PlanarCount.fv2, e1] using hN'
    have a1 := hA1 (x - e₁)
    have a3 := hA3 (x - e₁)
    rw [e1] at a1
    rw [e2] at a3
    exact works_unique hN'' a1 a3 (hA4 x).1.symm ((hA4 x).1.symm.trans (hA2 x))
  have hsub2 : ∀ x, A (x - e₂) = A x := by
    intro x
    have hN' := hN (x - e₂) 0 2 3 (by decide) (by decide) (by decide)
    have e1 : x - e₂ + e₂ = x := sub_add_cancel x e₂
    have e2 : x - e₂ + e₁ + e₂ = x + e₁ := by abel
    have hN'' : ¬ Collinear3 (Φ (x - e₂)) (Φ (x + e₁)) (Φ x) := by
      simpa [PlanarCount.fv0, PlanarCount.fv2, PlanarCount.fv3, e1, e2] using hN'
    have a3 := hA3 (x - e₂)
    have a2 := hA2 (x - e₂)
    rw [e2] at a3
    rw [e1] at a2
    exact works_unique hN'' a3 a2 ((hA4 x).2.symm.trans (hA1 x)) (hA4 x).2.symm
  have hconstA : ∀ x, A x = A 0 := by
    have hedge : ∀ (i : Fin 2) x j, (fun y => A y i) (x + unitVec j) = (fun y => A y i) x := by
      intro i x j
      fin_cases j
      · have := hsub1 (x + e₁); rw [add_sub_cancel_right] at this; exact congrFun this.symm i
      · have := hsub2 (x + e₂); rw [add_sub_cancel_right] at this; exact congrFun this.symm i
    intro x
    funext i
    exact const_of_edges (fun y => A y i) (hedge i) x
  set a := A 0
  refine ⟨a, ?_⟩
  set g : Pt 2 → ℝ := fun y => h y - (a 0 * Φ y 0 + a 1 * Φ y 1) with hg
  have hgedge : ∀ x j, g (x + unitVec j) = g x := by
    intro x j
    fin_cases j
    · show g (x + e₁) = g x
      have := hA1 x; rw [hconstA x] at this; unfold Works at this
      simp only [hg]; linarith
    · show g (x + e₂) = g x
      have := hA2 x; rw [hconstA x] at this; unfold Works at this
      simp only [hg]; linarith
  intro x
  have hgx := const_of_edges g hgedge x
  simp only [hg, hΦ0, Pi.zero_apply, mul_zero, add_zero, sub_zero] at hgx
  linarith

/-- Sums along `ℤ`: `Σ_{0 ≤ i < m} a(i)` for `m ≥ 0` and `-Σ_{m ≤ i < 0} a(i)` for `m < 0`. -/
def lineSum (a : ℤ → ℝ) (m : ℤ) : ℝ :=
  ∑ i ∈ range m.toNat, a i - ∑ i ∈ range (-m).toNat, a (-((i : ℤ) + 1))

lemma lineSum_eq (a F : ℤ → ℝ) (ha : ∀ j, a j = F (j + 1) - F j) (m : ℤ) :
    lineSum a m = F m - F 0 := by
  unfold lineSum
  have h1 : ∀ n : ℕ, ∑ i ∈ range n, a i = F n - F 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih, ha]; push_cast; ring
  have h2 : ∀ n : ℕ, ∑ i ∈ range n, a (-((i : ℤ) + 1)) = F 0 - F (-(n : ℤ)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih, ha]
      have : -((n : ℤ) + 1) + 1 = -(n : ℤ) := by ring
      rw [this]; push_cast; ring
  rw [h1, h2]
  rcases le_or_gt 0 m with hm | hm
  · rw [Int.toNat_of_nonneg hm, show (-m).toNat = 0 by omega]; simp
  · rw [show m.toNat = 0 by omega, show (((-m).toNat : ℕ) : ℤ) = -m by omega]; simp

/-- The map `Φ - Φ(0)` reconstructed from the increments `g = incrField Φ`, by line sums along
`e₁` and then `e₂`. -/
def recon (g : Pt 2 → Fin 2 → Fin 2 → ℝ) (x : Pt 2) (k : Fin 2) : ℝ :=
  lineSum (fun j => g (j • e₁) 0 k) (x 0) + lineSum (fun j => g (x 0 • e₁ + j • e₂) 1 k) (x 1)

lemma recon_shift (Φ : Pt 2 → Fin 2 → ℝ) (z x : Pt 2) (k : Fin 2) :
    recon (shiftI z (incrField Φ)) x k = Φ (x + z) k - Φ z k := by
  unfold recon
  rw [lineSum_eq _ (fun j => Φ (j • e₁ + z) k) (fun j => by
      simp only [shiftI, incrField, add_smul, one_smul]; congr 2; abel),
    lineSum_eq _ (fun j => Φ (x 0 • e₁ + j • e₂ + z) k) (fun j => by
      simp only [shiftI, incrField, add_smul, one_smul]; congr 2; abel)]
  have hx : x 0 • e₁ + x 1 • e₂ = x := by
    ext i; fin_cases i <;> simp [unitVec]
  simp only [zero_smul, zero_add, add_zero, hx]
  ring

lemma recon_incr (Φ : Pt 2 → Fin 2 → ℝ) (x : Pt 2) (k : Fin 2) :
    recon (incrField Φ) x k = Φ x k - Φ 0 k := by
  have : shiftI 0 (incrField Φ) = incrField Φ := by
    funext y i k; simp [shiftI]
  rw [← this, recon_shift, add_zero]

lemma measurable_recon (x : Pt 2) (k : Fin 2) :
    Measurable fun g : Pt 2 → Fin 2 → Fin 2 → ℝ => recon g x k := by
  have hev : ∀ (y : Pt 2) (i : Fin 2), Measurable fun g : Pt 2 → Fin 2 → Fin 2 → ℝ => g y i k :=
    fun y i => (measurable_pi_apply k).comp ((measurable_pi_apply i).comp (measurable_pi_apply y))
  unfold recon lineSum
  refine ((Finset.measurable_sum _ fun i _ => hev _ _).sub
    (Finset.measurable_sum _ fun i _ => hev _ _)).add
    ((Finset.measurable_sum _ fun i _ => hev _ _).sub (Finset.measurable_sum _ fun i _ => hev _ _))

lemma condLap_qV (c : Pt 2 → Fin 2 → ℝ) (q : Fin 3 → ℝ) (x : Pt 2)
    (hΦ : ∀ k, CHarmonic c (fun x => Φ x k)) (hh : CHarmonic c h) : condLap c (qV Φ h q) x = 0 := by
  have e := hΦ 0 x
  have e' := hΦ 1 x
  have e'' := hh x
  simp only [condLap, Fin.sum_univ_two, qV] at e e' e'' ⊢
  linear_combination q 0 * e + q 1 * e' + q 2 * e''

end SqLat.Aff

open SqLat.Aff in
/-- **Lemma 6.4.** Let `(c, h)` be jointly stationary with `Λ⁻¹ ≤ c ≤ Λ` and `h` almost surely
`c`-harmonic, and let `Φ` be harmonic coordinates as in `eq_6_3`. Almost surely there is `a ∈ ℝ²` such
that `h(x) = a · Φ(x) + h(0)` for every `x ∈ ℤ²`. -/
theorem lemma_6_4 {Λ : ℝ} (hΛ : 1 ≤ Λ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (c : Ω → Pt 2 → Fin 2 → ℝ) (hcm : ∀ x j, Measurable fun ω => c ω x j)
    (h : Ω → Pt 2 → ℝ) (hmeas : ∀ x, Measurable fun ω => h ω x)
    (hbd : ∀ᵐ ω ∂P, CondBounds Λ (c ω)) (hharm : ∀ᵐ ω ∂P, CHarmonic (c ω) (h ω))
    (Φ : Ω → Pt 2 → Fin 2 → ℝ) (hΦm : ∀ x k, Measurable fun ω => Φ ω x k) (hΦ0 : ∀ ω, Φ ω 0 = 0)
    (hΦ : ∀ᵐ ω ∂P, ∀ k, CHarmonic (c ω) (fun x => Φ ω x k))
    (hjoint : ∀ z : Pt 2,
      P.map (fun ω => (shiftC z (c ω), shiftF z (h ω), shiftI z (incrField (Φ ω)))) =
        P.map (fun ω => (c ω, h ω, incrField (Φ ω))))
    (hsub : ∀ᵐ ω ∂P, Sublinear (Φ ω)) :
    ∀ᵐ ω ∂P, ∃ a : Fin 2 → ℝ, ∀ x, h ω x = a 0 * Φ ω x 0 + a 1 * Φ ω x 1 + h ω 0 := by
  -- the data and the increments of `q · V` as a measurable function of it
  have hdata : ∀ z : Pt 2, Measurable fun ω =>
      (shiftC z (c ω), shiftF z (h ω), shiftI z (incrField (Φ ω))) := fun z =>
    (measurable_pi_lambda _ fun x => measurable_pi_lambda _ fun j => hcm _ _).prodMk
      ((measurable_pi_lambda _ fun x => hmeas _).prodMk
        (measurable_pi_lambda _ fun x => measurable_pi_lambda _ fun i =>
          measurable_pi_lambda _ fun k => (hΦm _ _).sub (hΦm _ _)))
  have hdata0 : Measurable fun ω => (c ω, h ω, incrField (Φ ω)) :=
    (measurable_pi_lambda _ fun x => measurable_pi_lambda _ fun j => hcm _ _).prodMk
      ((measurable_pi_lambda _ fun x => hmeas _).prodMk
        (measurable_pi_lambda _ fun x => measurable_pi_lambda _ fun i =>
          measurable_pi_lambda _ fun k => (hΦm _ _).sub (hΦm _ _)))
  have hstat : ∀ q : Fin 3 → ℝ, ∀ᵐ ω ∂P, (∀ x, ¬ AltSite (qV (Φ ω) (h ω) q) x) ∧
      ∀ z, ¬ AltFace (qV (Φ ω) (h ω) q) z := by
    intro q
    let G : (Pt 2 → Fin 2 → ℝ) × (Pt 2 → ℝ) × (Pt 2 → Fin 2 → Fin 2 → ℝ) → Pt 2 → ℝ :=
      fun p x => q 0 * recon p.2.2 x 0 + q 1 * recon p.2.2 x 1 + q 2 * (p.2.1 x - p.2.1 0)
    have hG : Measurable G := by
      refine measurable_pi_lambda _ fun x => ?_
      refine (((measurable_const.mul ((measurable_recon x 0).comp (measurable_snd.comp
        measurable_snd)))).add (measurable_const.mul ((measurable_recon x 1).comp
        (measurable_snd.comp measurable_snd)))).add (measurable_const.mul ?_)
      exact ((measurable_pi_apply x).comp (measurable_fst.comp measurable_snd)).sub
        ((measurable_pi_apply 0).comp (measurable_fst.comp measurable_snd))
    have hGz : ∀ z : Pt 2, (G ∘ fun ω => (shiftC z (c ω), shiftF z (h ω),
        shiftI z (incrField (Φ ω)))) = fun ω x => qV (Φ ω) (h ω) q (x + z) - qV (Φ ω) (h ω) q z := by
      intro z
      funext ω x
      simp only [G, Function.comp, recon_shift, shiftF, zero_add, qV]
      ring
    have hG0 : (G ∘ fun ω => (c ω, h ω, incrField (Φ ω))) =
        fun ω x => qV (Φ ω) (h ω) q x - qV (Φ ω) (h ω) q 0 := by
      funext ω x
      simp only [G, Function.comp, recon_incr, hΦ0, qV, Pi.zero_apply]
      ring
    refine lemma_6_1_stationary P (fun ω => qV (Φ ω) (h ω) q) (fun x => ?_) (fun z => ?_) ?_
    · simp only [qV]
      exact ((measurable_const.mul (hΦm x 0)).add (measurable_const.mul (hΦm x 1))).add
        (measurable_const.mul (hmeas x))
    · rw [← hGz z, ← hG0, ← Measure.map_map hG (hdata z), ← Measure.map_map hG hdata0, hjoint z]
    · filter_upwards [hbd, hharm, hΦ] with ω hb hh hΦω
      exact ⟨c ω, fun x j => lt_of_lt_of_le (inv_pos.2 (by linarith)) (hb x j).1,
        fun x => condLap_qV (c ω) q x hΦω hh⟩
  -- a countable dense set of `q`
  obtain ⟨S, hSc, hSd⟩ := TopologicalSpace.exists_countable_dense (Fin 3 → ℝ)
  have hS : ∀ᵐ ω ∂P, ∀ q ∈ S, (∀ x, ¬ AltSite (qV (Φ ω) (h ω) q) x) ∧
      ∀ z, ¬ AltFace (qV (Φ ω) (h ω) q) z := (ae_ball_iff hSc).2 fun q _ => hstat q
  filter_upwards [hS, lemma_6_3 hΛ P c Φ hbd hΦ hsub, hbd, hharm, hΦ] with ω hSω hNω hb hh hΦω
  have hcpos : ∀ x j, 0 < c ω x j := fun x j =>
    lt_of_lt_of_le (inv_pos.2 (by linarith)) (hb x j).1
  refine affine_det (c ω) hcpos (hΦ0 ω) hΦω hh hNω fun q => ⟨fun x hx => ?_, fun z hz => ?_⟩
  · -- (6.1) is an open condition in `q`
    have hO : IsOpen {q' : Fin 3 → ℝ | AltSite (qV (Φ ω) (h ω) q') x} := by
      simp only [AltSite, qV, Set.setOf_and]
      refine (isOpen_lt ?_ continuous_const).inter
        ((isOpen_lt ?_ continuous_const).inter (isOpen_lt ?_ continuous_const)) <;> fun_prop
    obtain ⟨q', hq'O, hq'S⟩ := hSd.inter_open_nonempty _ hO ⟨q, hx⟩
    exact (hSω q' hq'S).1 x hq'O
  · have hO : IsOpen {q' : Fin 3 → ℝ | AltFace (qV (Φ ω) (h ω) q') z} := by
      simp only [AltFace, qV, Set.setOf_and]
      refine (isOpen_lt ?_ continuous_const).inter
        ((isOpen_lt ?_ continuous_const).inter (isOpen_lt ?_ continuous_const)) <;> fun_prop
    obtain ⟨q', hq'O, hq'S⟩ := hSd.inter_open_nonempty _ hO ⟨q, hz⟩
    exact (hSω q' hq'S).2 z hq'O

namespace SqLat.Thm

/-- A coordinate is at most the Euclidean norm. -/
lemma coord_le_euclNorm (v : Fin 2 → ℝ) (k : Fin 2) : |v k| ≤ euclNorm v := by
  unfold euclNorm
  apply Real.abs_le_sqrt
  rw [Fin.sum_univ_two]
  fin_cases k <;> simp <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]

/-- By (6.3), `a · Φ(m e_i)` grows like `m a_i`: if `a_i ≠ 0`, then for some `k` and all large `m`,
`|a · Φ(m e_i)| > m / (k + 1)`. -/
lemma slope_lower (Φ : Pt 2 → Fin 2 → ℝ) (hsub : Sublinear Φ) (a : Fin 2 → ℝ) (i : Fin 2)
    (hai : a i ≠ 0) : ∃ k : ℕ, ∃ M : ℕ, ∀ m ≥ M,
      1 / ((k : ℝ) + 1) * m < |a 0 * Φ ((m : ℤ) • unitVec i) 0 + a 1 * Φ ((m : ℤ) • unitVec i) 1| := by
  have hpos : 0 < |a i| := abs_pos.2 hai
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hpos)
  set A := |a 0| + |a 1| + 1 with hA
  have hApos : 0 < A := by positivity
  set ε' := |a i| / (4 * A) with hε'def
  have hε' : 0 < ε' := by positivity
  have hAε : A * ε' = |a i| / 4 := by rw [hε'def]; field_simp
  obtain ⟨M, hM⟩ := eventually_atTop.1 ((hsub ε' hε').and (eventually_ge_atTop 1))
  refine ⟨k, M, fun m hm => ?_⟩
  obtain ⟨hm1, hm2⟩ := hM m hm
  have hm2' : (1 : ℝ) ≤ m := by exact_mod_cast hm2
  set x : Pt 2 := (m : ℤ) • unitVec i with hxdef
  have hx : x ∈ cube 2 m := by
    simp only [x, cube, Fintype.mem_piFinset, Finset.mem_Icc]
    intro l; by_cases hl : l = i <;> simp [unitVec, hl]
  have e := hm1 x hx
  have b0 : |Φ x 0 - (x 0 : ℝ)| ≤ ε' * m := (coord_le_euclNorm (fun k => Φ x k - (x k : ℝ)) 0).trans e
  have b1 : |Φ x 1 - (x 1 : ℝ)| ≤ ε' * m := (coord_le_euclNorm (fun k => Φ x k - (x k : ℝ)) 1).trans e
  have hax : a 0 * ((x 0 : ℤ) : ℝ) + a 1 * ((x 1 : ℤ) : ℝ) = m * a i := by
    fin_cases i <;> simp [x, unitVec] <;> ring
  have r : a 0 * Φ x 0 + a 1 * Φ x 1 =
      m * a i + (a 0 * (Φ x 0 - x 0) + a 1 * (Φ x 1 - x 1)) := by rw [← hax]; ring
  have herr : |a 0 * (Φ x 0 - x 0) + a 1 * (Φ x 1 - x 1)| ≤ |a i| / 4 * m := by
    calc |a 0 * (Φ x 0 - x 0) + a 1 * (Φ x 1 - x 1)|
        ≤ |a 0 * (Φ x 0 - x 0)| + |a 1 * (Φ x 1 - x 1)| := abs_add_le _ _
      _ = |a 0| * |Φ x 0 - x 0| + |a 1| * |Φ x 1 - x 1| := by rw [abs_mul, abs_mul]
      _ ≤ |a 0| * (ε' * m) + |a 1| * (ε' * m) :=
          add_le_add (mul_le_mul_of_nonneg_left b0 (abs_nonneg _))
            (mul_le_mul_of_nonneg_left b1 (abs_nonneg _))
      _ ≤ A * (ε' * m) := by
          rw [← add_mul]
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = |a i| / 4 * m := by rw [← mul_assoc, hAε]
  have hmai : |(m : ℝ) * a i| = m * |a i| := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]
  have hlow : m * |a i| - |a i| / 4 * m ≤ |a 0 * Φ x 0 + a 1 * Φ x 1| := by
    rw [r]
    have := abs_sub_abs_le_abs_sub ((m : ℝ) * a i + (a 0 * (Φ x 0 - x 0) + a 1 * (Φ x 1 - x 1)))
      (a 0 * (Φ x 0 - x 0) + a 1 * (Φ x 1 - x 1))
    rw [add_sub_cancel_right, hmai] at this
    have h2 := abs_sub_abs_le_abs_sub ((m : ℝ) * a i)
      (-(a 0 * (Φ x 0 - x 0) + a 1 * (Φ x 1 - x 1)))
    rw [sub_neg_eq_add, hmai, abs_neg] at h2
    linarith
  have hk' : 1 / ((k : ℝ) + 1) * m < |a i| / 2 * m := mul_lt_mul_of_pos_right hk (by linarith)
  have : |a i| / 2 * m < m * |a i| - |a i| / 4 * m := by nlinarith
  linarith

end SqLat.Thm

open SqLat.Thm in
/-- **Theorem 1.5(a).** Let `λ ≥ 1` and let `h` be a stationary random function on `ℤ²` that is almost
surely `c`-harmonic for some random conductances `c` with `λ⁻¹ ≤ c ≤ λ`. Then almost surely
`h(x) = h(0)` for every `x ∈ ℤ²`. (The conductances need not be stationary.) -/
theorem theorem_1_5_a_corrector {Λ : ℝ} (hΛ : 1 ≤ Λ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (c : Ω → Pt 2 → Fin 2 → ℝ) (hcm : ∀ x j, Measurable fun ω => c ω x j)
    (h : Ω → Pt 2 → ℝ) (hmeas : ∀ x, Measurable fun ω => h ω x)
    (hstat : ∀ y : Pt 2, P.map (fun ω x => h ω (x + y)) = P.map h)
    (hch : ∀ᵐ ω ∂P, CondBounds Λ (c ω) ∧ CHarmonic (c ω) (h ω)) :
    ∀ᵐ ω ∂P, ∀ x, h ω x = h ω 0 := by
  classical
  obtain ⟨Q, hQp, hQinv, hQgood, hQsnd⟩ :=
    joint_stationary_reduction hΛ P c hcm h hmeas hstat hch
  haveI := hQp
  have hcm' : ∀ x j, Measurable fun q : (Pt 2 → Fin 2 → ℝ) × (Pt 2 → ℝ) => q.1 x j := fun x j =>
    (measurable_pi_apply j).comp ((measurable_pi_apply x).comp measurable_fst)
  have hmeas' : ∀ x, Measurable fun q : (Pt 2 → Fin 2 → ℝ) × (Pt 2 → ℝ) => q.2 x := fun x =>
    (measurable_pi_apply x).comp measurable_snd
  have hjoint' : ∀ z : Pt 2, Q.map (fun q => (shiftC z q.1, shiftF z q.2)) =
      Q.map (fun q => (q.1, q.2)) := by
    intro z
    rw [hQinv z]
    exact (Measure.map_id').symm
  have hbd' : ∀ᵐ q ∂Q, CondBounds Λ q.1 := hQgood.mono fun q hq => hq.1
  have hharm' : ∀ᵐ q ∂Q, CHarmonic q.1 q.2 := hQgood.mono fun q hq => hq.2
  -- the harmonic coordinates, by (6.3)
  obtain ⟨Φ, hΦm, hΦ0, hΦh, hΦj, hΦs⟩ :=
    eq_6_3 hΛ Q (fun q => q.1) hcm' (fun q => q.2) hmeas' hjoint' hbd'
  -- Lemma 6.4
  have h64 := lemma_6_4 hΛ Q (fun q => q.1) hcm' (fun q => q.2) hmeas' hbd' hharm' Φ hΦm hΦ0 hΦh
    hΦj hΦs
  -- stationarity: the law of `h(x)` is that of `h(0)`
  have hlaw : ∀ (x : Pt 2) (r : ℝ), Q {q | r < |q.2 x|} = Q {q | r < |q.2 0|} := by
    intro x r
    have hT : Measurable fun q : (Pt 2 → Fin 2 → ℝ) × (Pt 2 → ℝ) =>
        (shiftC x q.1, shiftF x q.2) := by
      refine Measurable.prodMk ?_ ?_
      · exact measurable_pi_lambda _ fun y => measurable_pi_lambda _ fun j =>
          (measurable_pi_apply j).comp ((measurable_pi_apply (y + x)).comp measurable_fst)
      · exact measurable_pi_lambda _ fun y => (measurable_pi_apply (y + x)).comp measurable_snd
    have hS : MeasurableSet {q : (Pt 2 → Fin 2 → ℝ) × (Pt 2 → ℝ) | r < |q.2 0|} :=
      measurableSet_lt measurable_const (continuous_abs.measurable.comp (hmeas' 0))
    calc Q {q | r < |q.2 x|}
        = Q ((fun q : (Pt 2 → Fin 2 → ℝ) × (Pt 2 → ℝ) => (shiftC x q.1, shiftF x q.2)) ⁻¹'
            {q | r < |q.2 0|}) := by
          congr 1; ext q; simp [shiftF]
      _ = (Q.map fun q => (shiftC x q.1, shiftF x q.2)) {q | r < |q.2 0|} :=
          (Measure.map_apply hT hS).symm
      _ = Q {q | r < |q.2 0|} := by rw [hQinv x]
  -- `Q(|h(0)| > n) → 0`
  have hs_meas : ∀ n : ℕ, MeasurableSet {q : (Pt 2 → Fin 2 → ℝ) × (Pt 2 → ℝ) | (n : ℝ) < |q.2 0|} :=
    fun n => measurableSet_lt measurable_const (continuous_abs.measurable.comp (hmeas' 0))
  have hs_anti : Antitone fun n : ℕ => {q : (Pt 2 → Fin 2 → ℝ) × (Pt 2 → ℝ) | (n : ℝ) < |q.2 0|} :=
    fun n n' hnn' q hq => by
      simp only [Set.mem_setOf_eq] at hq ⊢
      exact lt_of_le_of_lt (by exact_mod_cast hnn') hq
  have hs_inter : (⋂ n : ℕ, {q : (Pt 2 → Fin 2 → ℝ) × (Pt 2 → ℝ) | (n : ℝ) < |q.2 0|}) = ∅ := by
    ext q
    simp only [Set.mem_iInter, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_forall,
      not_lt]
    exact exists_nat_ge _
  have hs_tend : Tendsto (fun n : ℕ => Q {q | (n : ℝ) < |q.2 0|}) atTop (nhds 0) := by
    have := tendsto_measure_iInter_atTop (μ := Q) (fun n => (hs_meas n).nullMeasurableSet) hs_anti
      ⟨0, measure_ne_top _ _⟩
    rw [hs_inter, measure_empty] at this
    exact this
  -- the left side `(h(m e_i) - h(0))/m` tends to `0` in probability: the sets where it stays
  -- above `1/(k+1)` for all `m ≥ M` are null
  have hB : ∀ (i : Fin 2) (k M : ℕ), Q {q | ∀ m ≥ M,
      1 / ((k : ℝ) + 1) * m < |q.2 ((m : ℤ) • unitVec i) - q.2 0|} = 0 := by
    intro i k M
    have hle : ∀ n : ℕ, Q {q | ∀ m ≥ M,
        1 / ((k : ℝ) + 1) * m < |q.2 ((m : ℤ) • unitVec i) - q.2 0|} ≤
        Q {q | (n : ℝ) < |q.2 0|} + Q {q | (n : ℝ) < |q.2 0|} := by
      intro n
      set m := max M (2 * n * (k + 1)) with hmdef
      have hsub : {q : (Pt 2 → Fin 2 → ℝ) × (Pt 2 → ℝ) | ∀ m ≥ M,
          1 / ((k : ℝ) + 1) * m < |q.2 ((m : ℤ) • unitVec i) - q.2 0|} ⊆
          {q | (n : ℝ) < |q.2 ((m : ℤ) • unitVec i)|} ∪ {q | (n : ℝ) < |q.2 0|} := by
        intro q hq
        rw [Set.mem_setOf_eq] at hq
        have hqm := hq m (le_max_left _ _)
        by_contra hcon
        simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_lt] at hcon
        obtain ⟨c1, c2⟩ := abs_le.1 hcon.1
        obtain ⟨c3, c4⟩ := abs_le.1 hcon.2
        have hd : |q.2 ((m : ℤ) • unitVec i) - q.2 0| ≤ 2 * n :=
          abs_le.2 ⟨by linarith, by linarith⟩
        have h2n : (2 * n : ℝ) ≤ 1 / ((k : ℝ) + 1) * m := by
          have hm' : ((2 * n * (k + 1) : ℕ) : ℝ) ≤ m := by exact_mod_cast le_max_right _ _
          push_cast at hm'
          rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
          linarith
        linarith
      calc Q {q | ∀ m ≥ M, 1 / ((k : ℝ) + 1) * m < |q.2 ((m : ℤ) • unitVec i) - q.2 0|}
          ≤ Q ({q | (n : ℝ) < |q.2 ((m : ℤ) • unitVec i)|} ∪ {q | (n : ℝ) < |q.2 0|}) :=
            measure_mono hsub
        _ ≤ Q {q | (n : ℝ) < |q.2 ((m : ℤ) • unitVec i)|} + Q {q | (n : ℝ) < |q.2 0|} :=
            measure_union_le _ _
        _ = Q {q | (n : ℝ) < |q.2 0|} + Q {q | (n : ℝ) < |q.2 0|} := by rw [hlaw]
    have ht2 : Tendsto (fun n : ℕ => Q {q | (n : ℝ) < |q.2 0|} + Q {q | (n : ℝ) < |q.2 0|})
        atTop (nhds 0) := by
      simpa using hs_tend.add hs_tend
    exact le_antisymm (ge_of_tendsto' ht2 hle) zero_le
  -- the right side tends to `a_i`, so `a = 0` and `h` is constant, `Q`-almost surely
  have hQconst : ∀ᵐ q ∂Q, ∀ x, q.2 x = q.2 0 := by
    have hN : ∀ᵐ q ∂Q, ∀ (i : Fin 2) (k M : ℕ), q ∉ {q : (Pt 2 → Fin 2 → ℝ) × (Pt 2 → ℝ) |
        ∀ m ≥ M, 1 / ((k : ℝ) + 1) * m < |q.2 ((m : ℤ) • unitVec i) - q.2 0|} := by
      simp only [ae_all_iff]
      intro i k M
      exact measure_eq_zero_iff_ae_notMem.1 (hB i k M)
    filter_upwards [h64, hΦs, hN] with q ⟨a, ha⟩ hsubq hNq
    have ha0 : ∀ i, a i = 0 := by
      intro i
      by_contra hai
      obtain ⟨k, M, hkM⟩ := slope_lower (Φ q) hsubq a i hai
      apply hNq i k M
      intro m hm
      have := hkM m hm
      rw [ha ((m : ℤ) • unitVec i), add_sub_cancel_right]
      exact this
    intro x
    rw [ha x, ha0 0, ha0 1]
    ring
  -- back to `P`, through `Q.map Prod.snd = P.map h`
  have hhm : Measurable h := measurable_pi_lambda _ hmeas
  have hS : MeasurableSet {f : Pt 2 → ℝ | ∀ x, f x = f 0} := by
    simp only [Set.setOf_forall]
    exact MeasurableSet.iInter fun x =>
      measurableSet_eq_fun (measurable_pi_apply x) (measurable_pi_apply 0)
  have h1 : ∀ᵐ f ∂(Q.map Prod.snd), ∀ x, f x = f 0 :=
    (ae_map_iff measurable_snd.aemeasurable hS).2 hQconst
  rw [hQsnd] at h1
  exact (ae_map_iff hhm.aemeasurable hS).1 h1

end StationaryHarmonic.Homogenization
