import StationaryHarmonic.Elliptic.Defs
import StationaryHarmonic.Planarity.LevelSets.Comp

/-!
# Helpers for Step 2 of the proof of Theorem 1.5: the maximum norm, distances, squares

Elementary facts used in `Elliptic/Step2.lean`: the triangle inequality for `supNorm`, the distance
`distTo A z = min_{a ∈ A} |z - a|_∞` to a nonempty set (it changes by at most one between
neighbours), the discrete intermediate value property along a path, and finiteness, connectedness
and size of the squares `boxAt x s`. Nothing here is a statement of the paper.
-/

noncomputable section

open Finset

namespace StationaryHarmonic.Elliptic.Step2Aux

open StationaryHarmonic.Homogenization StationaryHarmonic.Lattice StationaryHarmonic.Planarity

/-! ## The maximum norm -/

theorem supNorm_le_iff {x : Pt 2} {k : ℕ} : supNorm x ≤ k ↔ ∀ i, |x i| ≤ k := by
  simp only [supNorm, max_le_iff, Fin.forall_fin_two, Int.abs_eq_natAbs, Nat.cast_le]

theorem supNorm_sub_comm (x y : Pt 2) : supNorm (x - y) = supNorm (y - x) := by
  simp only [supNorm, Pi.sub_apply]
  rw [← Int.natAbs_neg (x 0 - y 0), ← Int.natAbs_neg (x 1 - y 1), neg_sub, neg_sub]

theorem supNorm_add_le (x y : Pt 2) : supNorm (x + y) ≤ supNorm x + supNorm y := by
  simp only [supNorm, Pi.add_apply]
  refine max_le ((Int.natAbs_add_le _ _).trans (Nat.add_le_add (le_max_left _ _) (le_max_left _ _)))
    ((Int.natAbs_add_le _ _).trans (Nat.add_le_add (le_max_right _ _) (le_max_right _ _)))

theorem supNorm_sub_le (x y z : Pt 2) : supNorm (x - z) ≤ supNorm (x - y) + supNorm (y - z) := by
  have := supNorm_add_le (x - y) (y - z)
  rwa [sub_add_sub_cancel] at this

theorem zadj_supNorm {u v : Pt 2} (h : ZAdj u v) : supNorm (v - u) = 1 := by
  obtain ⟨j, hj | hj⟩ := h <;> subst hj <;> fin_cases j <;>
    simp [supNorm, unitVec]

theorem mem_cube_iff {x : Pt 2} {n : ℕ} : x ∈ cube 2 n ↔ supNorm x ≤ n := by
  simp only [cube, Fintype.mem_piFinset, Finset.mem_Icc, supNorm_le_iff, abs_le]

/-! ## The distance to a set -/

/-- `distTo A z = min_{a ∈ A} |z - a|_∞` (`0` if `A` is empty). -/
def distTo (A : Set (Pt 2)) (z : Pt 2) : ℕ := sInf {k | ∃ a ∈ A, supNorm (z - a) = k}

theorem distTo_le {A : Set (Pt 2)} {z a : Pt 2} (ha : a ∈ A) : distTo A z ≤ supNorm (z - a) :=
  Nat.sInf_le ⟨a, ha, rfl⟩

theorem distTo_spec {A : Set (Pt 2)} (hA : A.Nonempty) (z : Pt 2) :
    ∃ a ∈ A, supNorm (z - a) = distTo A z := by
  obtain ⟨a, ha⟩ := hA
  exact Nat.sInf_mem (s := {k | ∃ a ∈ A, supNorm (z - a) = k}) ⟨_, a, ha, rfl⟩

theorem distTo_adj {A : Set (Pt 2)} (hA : A.Nonempty) {u v : Pt 2} (huv : ZAdj u v) :
    distTo A u ≤ distTo A v + 1 := by
  obtain ⟨a, ha, hva⟩ := distTo_spec hA v
  have h1 := supNorm_sub_le u v a
  rw [supNorm_sub_comm u v, zadj_supNorm huv] at h1
  have := distTo_le (z := u) ha
  omega

/-- The discrete intermediate value property: along a path from a site where `f ≥ d` to a site
where `f ≤ d`, with `f` changing by at most one between neighbours, some site has `f = d`. -/
theorem path_ivt {P : Pt 2 → Prop} (f : Pt 2 → ℕ) (hf : ∀ u v, ZAdj u v → f u ≤ f v + 1)
    {x₀ x₁ : Pt 2} (hx₀ : P x₀)
    (hpath : Relation.ReflTransGen (fun a b => P a ∧ P b ∧ ZAdj a b) x₀ x₁) (d : ℕ)
    (h₀ : d ≤ f x₀) (h₁ : f x₁ ≤ d) :
    ∃ x, P x ∧ Relation.ReflTransGen (fun a b => P a ∧ P b ∧ ZAdj a b) x₀ x ∧ f x = d := by
  revert h₁
  induction hpath with
  | refl => exact fun h₁ => ⟨x₀, hx₀, .refl, le_antisymm h₁ h₀⟩
  | @tail b c hab hbc ih =>
    intro h₁
    by_cases hb : f b ≤ d
    · exact ih hb
    · exact ⟨c, hbc.2.1, hab.tail hbc, by have := hf b c hbc.2.2; omega⟩

/-! ## Squares -/

theorem boxAt_finite (x : Pt 2) (s : ℝ) : (boxAt x s).Finite := by
  refine (((cube 2 ⌈s⌉₊).finite_toSet.image fun k => k + x)).subset ?_
  intro z hz
  refine ⟨z - x, ?_, sub_add_cancel z x⟩
  rw [Finset.mem_coe, mem_cube_iff]
  exact_mod_cast (show (supNorm (z - x) : ℝ) ≤ ⌈s⌉₊ from le_trans hz (Nat.le_ceil s))

/-- A straight segment `p, p ± e_j, …, p + n e_j` inside `B` is a path in `B`. -/
private theorem rtg_seg (B : Set (Pt 2)) (p : Pt 2) (j : Fin 2) (n : ℤ)
    (hB : ∀ k : ℤ, (0 ≤ k ∧ k ≤ n) ∨ (n ≤ k ∧ k ≤ 0) → p + k • unitVec j ∈ B) :
    Relation.ReflTransGen (LevelSetsAux.RA B) p (p + n • unitVec j) := by
  revert hB
  induction n using Int.induction_on with
  | zero => intro _; simpa using Relation.ReflTransGen.refl
  | succ i ih =>
    intro hB
    refine (ih fun k hk => hB k ?_).tail ⟨hB i (Or.inl ⟨by positivity, by omega⟩),
      hB (i + 1) (Or.inl ⟨by positivity, le_rfl⟩), ⟨j, Or.inl ?_⟩⟩
    · omega
    · rw [add_smul, one_smul, add_assoc]
  | pred i ih =>
    intro hB
    refine (ih fun k hk => hB k ?_).tail ⟨hB (-i) (Or.inr ⟨by omega, by omega⟩),
      hB (-i - 1) (Or.inr ⟨le_rfl, by omega⟩), ⟨j, Or.inr ?_⟩⟩
    · omega
    · rw [sub_smul, one_smul, add_sub_assoc]

private theorem abs_le_abs_of_between {k a : ℤ} (hk : (0 ≤ k ∧ k ≤ a) ∨ (a ≤ k ∧ k ≤ 0)) :
    |k| ≤ |a| := by
  rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    exact abs_le.2 ⟨by linarith [neg_abs_le a, abs_nonneg a], by linarith [le_abs_self a, abs_nonneg a]⟩

/-- A square is connected: each of its sites is joined to its centre inside it. -/
theorem mem_compOf_boxAt {x z : Pt 2} {s : ℝ} (hz : z ∈ boxAt x s) :
    z ∈ compOf (boxAt x s) x := by
  have hzx := supNorm_le_iff.1 (le_refl (supNorm (z - x)))
  have hmem : ∀ v : Pt 2, supNorm (v - x) ≤ supNorm (z - x) → v ∈ boxAt x s := fun v hv =>
    show (supNorm (v - x) : ℝ) ≤ s from le_trans (by exact_mod_cast hv) hz
  have hy : x + (z 0 - x 0) • unitVec 0 + (z 1 - x 1) • unitVec 1 = z := by
    funext i; fin_cases i <;> simp [unitVec]
  show Relation.ReflTransGen (LevelSetsAux.RA (boxAt x s)) x z
  rw [← hy]
  refine (rtg_seg _ x 0 _ fun k hk => hmem _ ?_).trans (rtg_seg _ _ 1 _ fun k hk => hmem _ ?_)
  · refine supNorm_le_iff.2 fun i => ?_
    fin_cases i
    · simpa [unitVec] using (abs_le_abs_of_between hk).trans (by simpa using hzx 0)
    · simp [unitVec]
  · refine supNorm_le_iff.2 fun i => ?_
    fin_cases i
    · simpa [unitVec] using hzx 0
    · simpa [unitVec] using (abs_le_abs_of_between hk).trans (by simpa using hzx 1)

theorem card_cube2 (n : ℕ) : ((cube 2 n).card : ℝ) = (2 * n + 1) ^ 2 := by
  have : (cube 2 n).card = (2 * n + 1) ^ 2 := by
    simp only [cube, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    congr 1
    omega
  rw [this]
  push_cast
  ring

end StationaryHarmonic.Elliptic.Step2Aux
