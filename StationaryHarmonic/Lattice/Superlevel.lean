import StationaryHarmonic.Lattice.Defs
import StationaryHarmonic.Homogenization.Correctors
import StationaryHarmonic.Homogenization.SquareLattice

/-!
# Section 5.1: Lemma 5.2 (harmonic coordinates) and Lemma 5.3 (connected superlevel sets)

Paper: Section 5.1: Lemma 5.2 (Armstrong–Kuusi, Proposition 1.14
and Exercise 1.19), (5.3), Lemma 5.3 and its proof (Steps 1–3). The numbers in this file (Lemma 5.2, Lemma 5.3, (5.3)) are those of the text this proof was first written from, not of the paper.

Lemma 5.2 is Homogenization's `eq_6_3` (proved from `Homogenization.corrector` and `Homogenization.sublinear_upgrade`). The proof of
Lemma 5.3 fixes a realization that satisfies (5.3); the Steps are stated for that realization, with
`u = b · Φ - t` (`bPhi b Φ x - t`), after the reduction to `b₁ > 0` (Lean: `0 < b 0`) by a symmetry
of `ℤ²`. "Another component `D` of `{u > 0}`" is `D = compOf {u > 0} x₁` with `u(x₁) > 0`, disjoint
from the component of Step 1, which is used in the form: for each `0 < δ < b₁`, `D` contains no site
`x` with `b · x ≥ δ|x|` and `|x|` large.

| Lean | Paper |
| --- | --- |
| `lemma_5_2` | **Lemma 5.2** (same statement as `Homogenization.eq_6_3`) |
| `superlevel_linear_bound` | "for every `δ > 0` there is `C_δ` with `|u(x) - b·x| ≤ (δ/2)|x| + C_δ`" |
| `superlevel_step_1` | Step 1 |
| `superlevel_step_2` | Step 2: `D` meets the horizontal axis at finitely many sites, and some `x₀ ∈ D` off the axis has `u(x₀) > B` |
| `superlevel_step_3` | Step 3: the contradiction (`u - εv` on `D'`) |
| `lemma_5_3_det` | **Lemma 5.3** for one realization (same statement as `Homogenization.lemma_6_2_det`) |
| `lemma_5_3` | **Lemma 5.3** (same statement as `Homogenization.lemma_6_2`) |

The proof no longer uses recurrence (`Homogenization.recurrence_liouville`): Step 3 is a maximum principle.

Proofs. The tools are the Homogenization helpers of `SquareLattice.lean` (`SqLat.Half`): (5.3) as an affine bound
(`sublinear_bound`, `sublinear_lin_bound`), harmonicity of `b · Φ` (`condLap_bPhi`) and the maximum
principle on a finite set (`max_principle`). Private helpers are in `Lattice.SuperlevelAux` and next to
their use:

| Lean | Paper |
| --- | --- |
| `step1_ray` | Step 1: `u > 0` on the ray `{x + k e₁ : k ≥ 0}` |
| `D_bdot` | Step 2: `b · x = o(|x|)` on `D` (by Step 1, i.e. `hD`, and `u > 0` on `D`) |
| `axis_finite` | Step 2: `D` meets the horizontal axis at finitely many sites |
| `D_no_max` | Step 2: `u` does not attain its maximum over `D` |
| `phi2_lower` | Step 3: `σΦ₂ ≥ (b₁/2)|x| - K` at the sites of `D'` and their neighbours |
| `lemma_5_3_pos` | proof of Lemma 5.3 when `b₁ > 0` (Steps 1–3) |
| `SuperlevelAux.refl0`, `swap01`, `reflC`, `swapC`, `reflΦ`, `swapΦ` | "a symmetry of `ℤ²` … and the corresponding orthogonal map on the values of `Φ`" (reflection `x ↦ (-x₁, x₂)`, swap `x ↦ (x₂, x₁)`) |
| `SuperlevelAux.coord1_lower` | `|x₂| ≥ b₁|x| - 2|b · x|` (so `|x₂|/|x| → b₁` when `b · x = o(|x|)`) |
-/

noncomputable section

open Finset MeasureTheory

namespace StationaryHarmonic.Lattice

/-! ### Helpers: the Euclidean norm, nearest neighbours and paths in `ℤ²` -/

namespace SuperlevelAux

open StationaryHarmonic.Homogenization.SqLat.Half (supN supN_nonneg mem_cube_iff abs_le_one_of_unit RA_rev
  sublinear_lin_bound sublinear_bound max_principle)

theorem normZ_sq (x : Pt 2) : normZ x ^ 2 = (x 0 : ℝ) ^ 2 + (x 1 : ℝ) ^ 2 := by
  unfold normZ euclNorm
  rw [Real.sq_sqrt (by positivity), Fin.sum_univ_two]

theorem normZ_nonneg (x : Pt 2) : 0 ≤ normZ x := Real.sqrt_nonneg _

/-- `|x| ≤ r` from `x₁² + x₂² ≤ r²`. -/
theorem normZ_le_of_sq {x : Pt 2} {r : ℝ} (hr : 0 ≤ r) (h : (x 0 : ℝ) ^ 2 + (x 1 : ℝ) ^ 2 ≤ r ^ 2) :
    normZ x ≤ r := by
  have h1 := normZ_sq x
  have h2 := normZ_nonneg x
  nlinarith

theorem abs_coord_le_normZ (x : Pt 2) (k : Fin 2) : |(x k : ℝ)| ≤ normZ x := by
  unfold normZ euclNorm
  apply Real.abs_le_sqrt
  rw [Fin.sum_univ_two]
  fin_cases k
  · simp only [Fin.zero_eta]; nlinarith [sq_nonneg (x 1 : ℝ)]
  · simp only [Fin.mk_one]; nlinarith [sq_nonneg (x 0 : ℝ)]

theorem supN_le_normZ (x : Pt 2) : supN x ≤ normZ x :=
  max_le (abs_coord_le_normZ x 0) (abs_coord_le_normZ x 1)

theorem normZ_le_abs_add (x : Pt 2) : normZ x ≤ |(x 0 : ℝ)| + |(x 1 : ℝ)| := by
  apply normZ_le_of_sq (by positivity)
  nlinarith [abs_nonneg (x 0 : ℝ), abs_nonneg (x 1 : ℝ), sq_abs (x 0 : ℝ), sq_abs (x 1 : ℝ)]

/-- `|b · x| ≤ |x|` for a unit vector `b`. -/
theorem abs_bdotR_le (b : Fin 2 → ℝ) (hb : b 0 ^ 2 + b 1 ^ 2 = 1) (x : Pt 2) :
    |bdotR b x| ≤ normZ x := by
  rw [← Real.sqrt_sq (normZ_nonneg x), normZ_sq]
  apply Real.abs_le_sqrt
  unfold bdotR
  nlinarith [sq_nonneg (b 0 * x 1 - b 1 * x 0)]

/-- `|x₂| ≥ b₁ |x| - 2 |b · x|` for a unit vector `b` with `0 ≤ b₁ ≤ 1` (paper: `|x₂|/|x| → b₁` when
`b · x = o(|x|)`). -/
theorem coord1_lower (b : Fin 2 → ℝ) (hb : b 0 ^ 2 + b 1 ^ 2 = 1) (hb0 : 0 ≤ b 0) (x : Pt 2) :
    b 0 * normZ x - 2 * |bdotR b x| ≤ |(x 1 : ℝ)| := by
  set p : ℝ := -b 1 * x 0 + b 0 * x 1 with hp
  set q : ℝ := bdotR b x with hq
  have hx1 : (x 1 : ℝ) = b 0 * p + b 1 * q := by
    simp only [hp, hq, bdotR]; linear_combination (-(x 1 : ℝ)) * hb
  have hN : normZ x ^ 2 = p ^ 2 + q ^ 2 := by
    rw [normZ_sq]; simp only [hp, hq, bdotR]; linear_combination (-((x 0 : ℝ) ^ 2 + (x 1 : ℝ) ^ 2)) * hb
  have hNpq : normZ x ≤ |p| + |q| := by
    have h0 := normZ_nonneg x
    nlinarith [sq_abs p, sq_abs q, abs_nonneg p, abs_nonneg q]
  have hb1 : |b 1| ≤ 1 := abs_le_one_of_unit b hb 1
  have hb0' : b 0 ≤ 1 := (abs_le.1 (abs_le_one_of_unit b hb 0)).2
  have h2 : |b 1 * q| ≤ |q| := by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hb1
  have h3 : |b 0 * p| = b 0 * |p| := by rw [abs_mul, abs_of_nonneg hb0]
  have h4 := abs_sub_abs_le_abs_sub (b 0 * p) (-(b 1 * q))
  rw [abs_neg, sub_neg_eq_add, ← hx1, h3] at h4
  have h5 := mul_le_mul_of_nonneg_left hNpq hb0
  have h6 : b 0 * |q| ≤ |q| := mul_le_of_le_one_left (abs_nonneg q) hb0'
  linarith

/-- Nearest neighbours in coordinates. -/
theorem zadj_coords {x y : Pt 2} (h : ZAdj x y) :
    |y 0 - x 0| + |y 1 - x 1| = 1 := by
  obtain ⟨j, rfl | rfl⟩ := h <;> fin_cases j <;> simp [unitVec]

theorem zadj_of_coords {x y : Pt 2} (h : |y 0 - x 0| + |y 1 - x 1| = 1) : ZAdj x y := by
  have h0 : y 0 - x 0 = 0 ∨ y 1 - x 1 = 0 := by
    rcases abs_cases (y 0 - x 0) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      rcases abs_cases (y 1 - x 1) with ⟨h2, _⟩ | ⟨h2, _⟩ <;> omega
  rcases h0 with h0 | h0
  · rw [h0, abs_zero, zero_add] at h
    rcases abs_cases (y 1 - x 1) with ⟨h1, _⟩ | ⟨h1, _⟩
    · refine ⟨1, Or.inl ?_⟩
      funext i; fin_cases i <;> simp [unitVec] <;> omega
    · refine ⟨1, Or.inr ?_⟩
      funext i; fin_cases i <;> simp [unitVec] <;> omega
  · rw [h0, abs_zero, add_zero] at h
    rcases abs_cases (y 0 - x 0) with ⟨h1, _⟩ | ⟨h1, _⟩
    · refine ⟨0, Or.inl ?_⟩
      funext i; fin_cases i <;> simp [unitVec] <;> omega
    · refine ⟨0, Or.inr ?_⟩
      funext i; fin_cases i <;> simp [unitVec] <;> omega

/-- `|y| ≤ |x| + 1` for neighbours. -/
theorem normZ_adj_le {x y : Pt 2} (h : ZAdj x y) : normZ y ≤ normZ x + 1 := by
  have hc := zadj_coords h
  have hN := normZ_sq x
  have hN0 := normZ_nonneg x
  have a0 := abs_coord_le_normZ x 0
  have a1 := abs_coord_le_normZ x 1
  apply normZ_le_of_sq (by linarith)
  have key : ((y 0 : ℝ) - x 0) ^ 2 + ((y 1 : ℝ) - x 1) ^ 2 = 1 ∧
      |(y 0 : ℝ) - x 0| + |(y 1 : ℝ) - x 1| = 1 := by
    have hc' : (|y 0 - x 0| : ℤ) + |y 1 - x 1| = 1 := hc
    have e : (|(y 0 : ℝ) - x 0| + |(y 1 : ℝ) - x 1|) = 1 := by exact_mod_cast hc'
    refine ⟨?_, e⟩
    rcases abs_cases (y 0 - x 0) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      rcases abs_cases (y 1 - x 1) with ⟨h2, _⟩ | ⟨h2, _⟩
    all_goals
      have hz : (y 0 - x 0 = 0 ∧ (y 1 - x 1 = 1 ∨ y 1 - x 1 = -1)) ∨
        (y 1 - x 1 = 0 ∧ (y 0 - x 0 = 1 ∨ y 0 - x 0 = -1)) := by omega
      rcases hz with ⟨h3, h4 | h4⟩ | ⟨h3, h4 | h4⟩ <;>
      · have h3' : ((y 0 : ℝ) - x 0) = ((y 0 - x 0 : ℤ) : ℝ) := by push_cast; ring
        have h4' : ((y 1 : ℝ) - x 1) = ((y 1 - x 1 : ℤ) : ℝ) := by push_cast; ring
        rw [h3', h4', h3, h4]; norm_num
  obtain ⟨k1, k2⟩ := key
  have b0 : (x 0 : ℝ) * ((y 0 : ℝ) - x 0) ≤ normZ x * |(y 0 : ℝ) - x 0| := by
    have := abs_mul (x 0 : ℝ) ((y 0 : ℝ) - x 0)
    nlinarith [le_abs_self ((x 0 : ℝ) * ((y 0 : ℝ) - x 0)), abs_nonneg ((y 0 : ℝ) - x 0)]
  have b1 : (x 1 : ℝ) * ((y 1 : ℝ) - x 1) ≤ normZ x * |(y 1 : ℝ) - x 1| := by
    have := abs_mul (x 1 : ℝ) ((y 1 : ℝ) - x 1)
    nlinarith [le_abs_self ((x 1 : ℝ) * ((y 1 : ℝ) - x 1)), abs_nonneg ((y 1 : ℝ) - x 1)]
  nlinarith

/-! ### Components -/

theorem compOf_self (A : Set (Pt 2)) (x : Pt 2) : x ∈ compOf A x := Relation.ReflTransGen.refl

theorem compOf_mem {A : Set (Pt 2)} {x y : Pt 2} (hx : x ∈ A) (hy : y ∈ compOf A x) : y ∈ A := by
  have hy' : Relation.ReflTransGen (fun a b => a ∈ A ∧ b ∈ A ∧ ZAdj a b) x y := hy
  induction hy' with
  | refl => exact hx
  | tail _ h _ => exact h.2.1

theorem compOf_trans {A : Set (Pt 2)} {x y z : Pt 2} (hy : y ∈ compOf A x) (hz : z ∈ compOf A y) :
    z ∈ compOf A x :=
  Relation.ReflTransGen.trans (r := fun a b => a ∈ A ∧ b ∈ A ∧ ZAdj a b) hy hz

theorem compOf_symm {A : Set (Pt 2)} {x y : Pt 2} (hy : y ∈ compOf A x) : x ∈ compOf A y :=
  RA_rev A hy

theorem compOf_step {A : Set (Pt 2)} {x y z : Pt 2} (hx : x ∈ A) (hy : y ∈ compOf A x)
    (hyz : ZAdj y z) (hz : z ∈ A) : z ∈ compOf A x :=
  Relation.ReflTransGen.tail (r := fun a b => a ∈ A ∧ b ∈ A ∧ ZAdj a b) hy
    ⟨compOf_mem hx hy, hz, hyz⟩

/-- A segment `f m, f (m + 1), …, f m'` of consecutive neighbours inside `A`. -/
theorem seg_path (A : Set (Pt 2)) (f : ℤ → Pt 2) (hf : ∀ n, ZAdj (f n) (f (n + 1))) (m m' : ℤ)
    (hm : m ≤ m') (hA : ∀ n, m ≤ n → n ≤ m' → f n ∈ A) : f m' ∈ compOf A (f m) := by
  induction m', hm using Int.leInduction with
  | base => exact compOf_self A _
  | succ n hmn ih =>
    exact Relation.ReflTransGen.tail (r := fun a b => a ∈ A ∧ b ∈ A ∧ ZAdj a b)
      (ih fun k hk hk' => hA k hk (by omega))
      ⟨hA n hmn (by omega), hA (n + 1) (by omega) le_rfl, hf n⟩

/-- The site `(a, b)` of `ℤ²`. -/
def pt (a b : ℤ) : Pt 2 := ![a, b]

@[simp] theorem pt_zero (a b : ℤ) : pt a b 0 = a := rfl
@[simp] theorem pt_one (a b : ℤ) : pt a b 1 = b := rfl

theorem eq_pt (x : Pt 2) : x = pt (x 0) (x 1) := by
  funext i; fin_cases i <;> rfl

theorem zadj_pt_row (a b : ℤ) : ZAdj (pt a b) (pt (a + 1) b) :=
  zadj_of_coords (by simp)

theorem zadj_pt_col (a b : ℤ) : ZAdj (pt a b) (pt a (b + 1)) :=
  zadj_of_coords (by simp)

/-- A site where a `c`-harmonic function (`c > 0`) is at least its values at the four neighbours has
the same value at the four neighbours. -/
theorem nbr_eq (c : Pt 2 → Fin 2 → ℝ) (hc : ∀ x j, 0 < c x j) (f : Pt 2 → ℝ) (w : Pt 2)
    (h : condLap c f w = 0) (hle : ∀ w', ZAdj w w' → f w' ≤ f w) :
    ∀ w', ZAdj w w' → f w' = f w := by
  have a1 := hle (w + unitVec 0) ⟨0, Or.inl rfl⟩
  have a2 := hle (w - unitVec 0) ⟨0, Or.inr rfl⟩
  have a3 := hle (w + unitVec 1) ⟨1, Or.inl rfl⟩
  have a4 := hle (w - unitVec 1) ⟨1, Or.inr rfl⟩
  unfold condLap at h; rw [Fin.sum_univ_two] at h
  have t1 := mul_nonpos_of_nonneg_of_nonpos (hc w 0).le (sub_nonpos.2 a1)
  have t2 := mul_nonpos_of_nonneg_of_nonpos (hc (w - unitVec 0) 0).le (sub_nonpos.2 a2)
  have t3 := mul_nonpos_of_nonneg_of_nonpos (hc w 1).le (sub_nonpos.2 a3)
  have t4 := mul_nonpos_of_nonneg_of_nonpos (hc (w - unitVec 1) 1).le (sub_nonpos.2 a4)
  have e1 := (mul_eq_zero.1 (show c w 0 * (f (w + unitVec 0) - f w) = 0 by linarith)).resolve_left
    (hc _ _).ne'
  have e2 := (mul_eq_zero.1 (show c (w - unitVec 0) 0 * (f (w - unitVec 0) - f w) = 0 by
    linarith)).resolve_left (hc _ _).ne'
  have e3 := (mul_eq_zero.1 (show c w 1 * (f (w + unitVec 1) - f w) = 0 by linarith)).resolve_left
    (hc _ _).ne'
  have e4 := (mul_eq_zero.1 (show c (w - unitVec 1) 1 * (f (w - unitVec 1) - f w) = 0 by
    linarith)).resolve_left (hc _ _).ne'
  rintro w' ⟨j, hj⟩
  fin_cases j <;> rcases hj with rfl | rfl
  · exact sub_eq_zero.1 e1
  · exact sub_eq_zero.1 e2
  · exact sub_eq_zero.1 e3
  · exact sub_eq_zero.1 e4

/-- A set closed under taking neighbours contains everything reachable from its sites. -/
theorem closed_reach {S A : Set (Pt 2)} (hS : ∀ a ∈ S, ∀ a', ZAdj a a' → a' ∈ S) {a a' : Pt 2}
    (ha : a ∈ S) (h : a' ∈ compOf A a) : a' ∈ S := by
  have h' : Relation.ReflTransGen (fun a b => a ∈ A ∧ b ∈ A ∧ ZAdj a b) a a' := h
  clear h
  induction h' with
  | refl => exact ha
  | tail _ hbc ih => exact hS _ ih _ hbc.2.2

/-- Any two sites of `ℤ²` are joined by a lattice path. -/
theorem lattice_path (x y : Pt 2) : y ∈ compOf Set.univ x := by
  have row : pt (y 0) (x 1) ∈ compOf Set.univ x := by
    rw [eq_pt x]
    rcases le_total (x 0) (y 0) with h | h
    · exact seg_path _ (fun i => pt i (x 1)) (fun n => zadj_pt_row n (x 1)) _ _ h
        fun _ _ _ => trivial
    · exact compOf_symm (seg_path _ (fun i => pt i (x 1)) (fun n => zadj_pt_row n (x 1)) _ _ h
        fun _ _ _ => trivial)
  have col : y ∈ compOf Set.univ (pt (y 0) (x 1)) := by
    rw [eq_pt y]
    simp only [pt_zero]
    rcases le_total (x 1) (y 1) with h | h
    · exact seg_path _ (pt (y 0)) (zadj_pt_col (y 0)) _ _ h fun _ _ _ => trivial
    · exact compOf_symm (seg_path _ (pt (y 0)) (zadj_pt_col (y 0)) _ _ h fun _ _ _ => trivial)
  exact compOf_trans row col

/-! ### Symmetries of `ℤ²`: the reflection `x ↦ (-x₁, x₂)` and the swap `x ↦ (x₂, x₁)` -/

/-- The reflection `x ↦ (-x₁, x₂)`. -/
def refl0 (x : Pt 2) : Pt 2 := pt (-x 0) (x 1)

/-- The swap `x ↦ (x₂, x₁)`. -/
def swap01 (x : Pt 2) : Pt 2 := pt (x 1) (x 0)

@[simp] theorem refl0_zero (x : Pt 2) : refl0 x 0 = -x 0 := rfl
@[simp] theorem refl0_one (x : Pt 2) : refl0 x 1 = x 1 := rfl
@[simp] theorem swap01_zero (x : Pt 2) : swap01 x 0 = x 1 := rfl
@[simp] theorem swap01_one (x : Pt 2) : swap01 x 1 = x 0 := rfl

theorem pt_ext {x y : Pt 2} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  funext i; fin_cases i
  · exact h0
  · exact h1

theorem refl0_refl0 (x : Pt 2) : refl0 (refl0 x) = x := pt_ext (by simp) (by simp)

theorem swap01_swap01 (x : Pt 2) : swap01 (swap01 x) = x := pt_ext (by simp) (by simp)

theorem zadj_refl0 (x y : Pt 2) (h : ZAdj x y) : ZAdj (refl0 x) (refl0 y) := by
  apply zadj_of_coords
  have := zadj_coords h
  simp only [refl0_zero, refl0_one]
  rw [show -y 0 - -x 0 = -(y 0 - x 0) by ring, abs_neg]
  exact this

theorem zadj_swap01 (x y : Pt 2) (h : ZAdj x y) : ZAdj (swap01 x) (swap01 y) := by
  apply zadj_of_coords
  have := zadj_coords h
  simp only [swap01_zero, swap01_one]
  linarith

theorem supN_refl0 (x : Pt 2) : supN (refl0 x) = supN x := by
  simp only [supN, refl0_zero, refl0_one, Int.cast_neg, abs_neg]

theorem supN_swap01 (x : Pt 2) : supN (swap01 x) = supN x := by
  simp only [supN, swap01_zero, swap01_one]; exact max_comm _ _

@[simp] theorem unitVec_zero_zero : (unitVec 0 : Pt 2) 0 = 1 := rfl
@[simp] theorem unitVec_zero_one : (unitVec 0 : Pt 2) 1 = 0 := rfl
@[simp] theorem unitVec_one_zero : (unitVec 1 : Pt 2) 0 = 0 := rfl
@[simp] theorem unitVec_one_one : (unitVec 1 : Pt 2) 1 = 1 := rfl

/-- The conductances transported by the reflection: the edge `{y, y + e₁}` is the image of
`{refl0 y - e₁, refl0 y}`, and `{y, y + e₂}` that of `{refl0 y, refl0 y + e₂}`. -/
def reflC (c : Pt 2 → Fin 2 → ℝ) : Pt 2 → Fin 2 → ℝ :=
  fun y => ![c (refl0 y - unitVec 0) 0, c (refl0 y) 1]

/-- The conductances transported by the swap. -/
def swapC (c : Pt 2 → Fin 2 → ℝ) : Pt 2 → Fin 2 → ℝ :=
  fun y => ![c (swap01 y) 1, c (swap01 y) 0]

/-- The harmonic coordinates transported by the reflection (the orthogonal map `(a, b) ↦ (-a, b)` on
the values). -/
def reflΦ (Φ : Pt 2 → Fin 2 → ℝ) : Pt 2 → Fin 2 → ℝ :=
  fun y => ![-Φ (refl0 y) 0, Φ (refl0 y) 1]

/-- The harmonic coordinates transported by the swap (`(a, b) ↦ (b, a)` on the values). -/
def swapΦ (Φ : Pt 2 → Fin 2 → ℝ) : Pt 2 → Fin 2 → ℝ :=
  fun y => ![Φ (swap01 y) 1, Φ (swap01 y) 0]

theorem condBounds_reflC {Λ : ℝ} {c : Pt 2 → Fin 2 → ℝ} (hc : CondBounds Λ c) :
    CondBounds Λ (reflC c) := by
  intro y j; fin_cases j
  · exact hc _ 0
  · exact hc _ 1

theorem condBounds_swapC {Λ : ℝ} {c : Pt 2 → Fin 2 → ℝ} (hc : CondBounds Λ c) :
    CondBounds Λ (swapC c) := by
  intro y j; fin_cases j
  · exact hc _ 1
  · exact hc _ 0

theorem condLap_reflC (c : Pt 2 → Fin 2 → ℝ) (f : Pt 2 → ℝ) (a : ℝ) (y : Pt 2) :
    condLap (reflC c) (fun z => a * f (refl0 z)) y = a * condLap c f (refl0 y) := by
  have e1 : refl0 (y + unitVec 0) = refl0 y - unitVec 0 := pt_ext (by simp; ring) (by simp)
  have e2 : refl0 (y - unitVec 0) = refl0 y + unitVec 0 := pt_ext (by simp; ring) (by simp)
  have e3 : refl0 (y + unitVec 1) = refl0 y + unitVec 1 := pt_ext (by simp) (by simp)
  have e4 : refl0 (y - unitVec 1) = refl0 y - unitVec 1 := pt_ext (by simp) (by simp)
  have e5 : refl0 (y - unitVec 0) - unitVec 0 = refl0 y := by rw [e2]; abel
  unfold condLap reflC
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [e5, e1, e2, e3, e4]
  ring

theorem condLap_swapC (c : Pt 2 → Fin 2 → ℝ) (f : Pt 2 → ℝ) (y : Pt 2) :
    condLap (swapC c) (fun z => f (swap01 z)) y = condLap c f (swap01 y) := by
  have e1 : swap01 (y + unitVec 0) = swap01 y + unitVec 1 := pt_ext (by simp) (by simp)
  have e2 : swap01 (y - unitVec 0) = swap01 y - unitVec 1 := pt_ext (by simp) (by simp)
  have e3 : swap01 (y + unitVec 1) = swap01 y + unitVec 0 := pt_ext (by simp) (by simp)
  have e4 : swap01 (y - unitVec 1) = swap01 y - unitVec 0 := pt_ext (by simp) (by simp)
  unfold condLap swapC
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [e1, e2, e3, e4]
  ring

theorem harm_reflΦ {c : Pt 2 → Fin 2 → ℝ} {Φ : Pt 2 → Fin 2 → ℝ}
    (hΦ : ∀ k, CHarmonic c (fun x => Φ x k)) : ∀ k, CHarmonic (reflC c) (fun x => reflΦ Φ x k) := by
  intro k y; fin_cases k
  · have := condLap_reflC c (fun x => Φ x 0) (-1) y
    simp only [neg_one_mul] at this
    simp only [reflΦ, Fin.zero_eta, Matrix.cons_val_zero]
    rw [this, hΦ 0, neg_zero]
  · have := condLap_reflC c (fun x => Φ x 1) 1 y
    simp only [one_mul] at this
    simp only [reflΦ, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [this, hΦ 1]

theorem harm_swapΦ {c : Pt 2 → Fin 2 → ℝ} {Φ : Pt 2 → Fin 2 → ℝ}
    (hΦ : ∀ k, CHarmonic c (fun x => Φ x k)) : ∀ k, CHarmonic (swapC c) (fun x => swapΦ Φ x k) := by
  intro k y; fin_cases k
  · simp only [swapΦ, Fin.zero_eta, Matrix.cons_val_zero]
    rw [condLap_swapC c (fun x => Φ x 1) y, hΦ 1]
  · simp only [swapΦ, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [condLap_swapC c (fun x => Φ x 0) y, hΦ 0]

theorem sublinear_reflΦ {Φ : Pt 2 → Fin 2 → ℝ} (hsub : Sublinear Φ) : Sublinear (reflΦ Φ) := by
  intro ε hε
  filter_upwards [hsub ε hε] with n hn x hx
  have hx' : refl0 x ∈ cube 2 n := by
    rw [mem_cube_iff] at hx ⊢; rwa [supN_refl0]
  have h := hn (refl0 x) hx'
  have e : euclNorm (fun k => reflΦ Φ x k - (x k : ℝ)) =
      euclNorm (fun k => Φ (refl0 x) k - (refl0 x k : ℝ)) := by
    unfold euclNorm
    congr 1
    simp only [Fin.sum_univ_two, reflΦ, Matrix.cons_val_zero, Matrix.cons_val_one, refl0_zero,
      refl0_one, Int.cast_neg]
    ring
  rw [e]; exact h

theorem sublinear_swapΦ {Φ : Pt 2 → Fin 2 → ℝ} (hsub : Sublinear Φ) : Sublinear (swapΦ Φ) := by
  intro ε hε
  filter_upwards [hsub ε hε] with n hn x hx
  have hx' : swap01 x ∈ cube 2 n := by
    rw [mem_cube_iff] at hx ⊢; rwa [supN_swap01]
  have h := hn (swap01 x) hx'
  have e : euclNorm (fun k => swapΦ Φ x k - (x k : ℝ)) =
      euclNorm (fun k => Φ (swap01 x) k - (swap01 x k : ℝ)) := by
    unfold euclNorm
    congr 1
    simp only [Fin.sum_univ_two, swapΦ, Matrix.cons_val_zero, Matrix.cons_val_one, swap01_zero,
      swap01_one]
    ring
  rw [e]; exact h

/-- Connectedness is carried by an involution of `ℤ²` preserving nearest neighbours. -/
theorem zconn_of_preimage (g : Pt 2 → Pt 2) (hg : ∀ x, g (g x) = x)
    (hadj : ∀ x y, ZAdj x y → ZAdj (g x) (g y)) (S : Set (Pt 2))
    (h : ZConnected {x | g x ∈ S}) : ZConnected S := by
  intro x hx y hy
  have h1 := h (g x) (show g (g x) ∈ S by rw [hg]; exact hx) (g y)
    (show g (g y) ∈ S by rw [hg]; exact hy)
  have key : ∀ a b, Relation.ReflTransGen
      (fun a b => a ∈ {x | g x ∈ S} ∧ b ∈ {x | g x ∈ S} ∧ ZAdj a b) a b →
      Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ ZAdj a b) (g a) (g b) := by
    intro a b hab
    induction hab with
    | refl => exact .refl
    | tail _ hst ih => exact ih.tail ⟨hst.1, hst.2.1, hadj _ _ hst.2.2⟩
  have h2 := key _ _ h1
  rwa [hg, hg] at h2

end SuperlevelAux

/-- **Lemma 5.2** (Armstrong–Kuusi, Proposition 1.14 and Exercise 1.19). -/
theorem lemma_5_2 {Λ : ℝ} (hΛ : 1 ≤ Λ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (c : Ω → Pt 2 → Fin 2 → ℝ) (hcm : ∀ x j, Measurable fun ω => c ω x j)
    (h : Ω → Pt 2 → ℝ) (hmeas : ∀ x, Measurable fun ω => h ω x)
    (hjoint : ∀ z : Pt 2, P.map (fun ω => (shiftC z (c ω), shiftF z (h ω))) =
      P.map (fun ω => (c ω, h ω)))
    (hbd : ∀ᵐ ω ∂P, CondBounds Λ (c ω)) :
    ∃ Φ : Ω → Pt 2 → Fin 2 → ℝ, (∀ x k, Measurable fun ω => Φ ω x k) ∧ (∀ ω, Φ ω 0 = 0) ∧
      (∀ᵐ ω ∂P, ∀ k, CHarmonic (c ω) (fun x => Φ ω x k)) ∧
      (∀ z : Pt 2, P.map (fun ω => (shiftC z (c ω), shiftF z (h ω), shiftI z (incrField (Φ ω)))) =
        P.map (fun ω => (c ω, h ω, incrField (Φ ω)))) ∧
      ∀ᵐ ω ∂P, Sublinear (Φ ω) :=
  Homogenization.eq_6_3 hΛ P c hcm h hmeas hjoint hbd

/-- By (5.3): for every `δ > 0` there is `C_δ` with `|u(x) - b · x| ≤ (δ/2)|x| + C_δ`. -/
theorem superlevel_linear_bound (Φ : Pt 2 → Fin 2 → ℝ) (hsub : Sublinear Φ) (b : Fin 2 → ℝ)
    (hb : b 0 ^ 2 + b 1 ^ 2 = 1) (t : ℝ) :
    ∀ δ : ℝ, 0 < δ → ∃ Cδ : ℝ, ∀ x : Pt 2,
      |(bPhi b Φ x - t) - bdotR b x| ≤ δ / 2 * normZ x + Cδ := by
  intro δ hδ
  obtain ⟨C, -, hC⟩ := Homogenization.SqLat.Half.sublinear_lin_bound hsub b
    (Homogenization.SqLat.Half.abs_le_one_of_unit b hb) (half_pos hδ)
  refine ⟨C + |t|, fun x => ?_⟩
  have h1 : |bPhi b Φ x - bdotR b x| ≤ δ / 2 * Homogenization.SqLat.Half.supN x + C := hC x
  have h2 := SuperlevelAux.supN_le_normZ x
  have e : (bPhi b Φ x - t) - bdotR b x = (bPhi b Φ x - bdotR b x) + (-t) := by ring
  rw [e]
  calc _ ≤ |bPhi b Φ x - bdotR b x| + |-t| := abs_add_le _ _
    _ ≤ δ / 2 * normZ x + (C + |t|) := by
      rw [abs_neg]
      have := mul_le_mul_of_nonneg_left h2 (half_pos hδ).le
      linarith

open SuperlevelAux in
/-- Step 1 for a site `x` of the cone: `u > 0` on the ray `{x + k e₁ : k ≥ 0}` (`b · y > 2 C` and
`b · y ≥ δ |y|` there). -/
private theorem step1_ray (Φ : Pt 2 → Fin 2 → ℝ) (b : Fin 2 → ℝ) (hb0 : 0 < b 0) (t δ C : ℝ)
    (hδ : 0 < δ) (hδb : δ < b 0)
    (hP : ∀ y : Pt 2, δ * normZ y ≤ bdotR b y → 2 * C < bdotR b y → 0 < bPhi b Φ y - t)
    (x : Pt 2) (h1 : δ * normZ x ≤ bdotR b x) (h2 : 2 * C < bdotR b x) (i : ℤ) (hi : x 0 ≤ i) :
    0 < bPhi b Φ (pt i (x 1)) - t := by
  have hi' : (0 : ℝ) ≤ (i : ℝ) - x 0 := by
    have : ((x 0 : ℤ) : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
    linarith
  have hN0 := normZ_nonneg x
  have hn : normZ (pt i (x 1)) ≤ normZ x + ((i : ℝ) - x 0) := by
    apply normZ_le_of_sq (by linarith)
    simp only [pt_zero, pt_one]
    have h3 := normZ_sq x
    have h4 := abs_coord_le_normZ x 0
    have h5 := le_abs_self (x 0 : ℝ)
    nlinarith
  have e : bdotR b (pt i (x 1)) = bdotR b x + b 0 * ((i : ℝ) - x 0) := by
    simp only [bdotR, pt_zero, pt_one]; ring
  have h6 : 0 ≤ b 0 * ((i : ℝ) - x 0) := mul_nonneg hb0.le hi'
  have h7 : δ * ((i : ℝ) - x 0) ≤ b 0 * ((i : ℝ) - x 0) := mul_le_mul_of_nonneg_right hδb.le hi'
  have h8 := mul_le_mul_of_nonneg_left hn hδ.le
  apply hP
  · rw [e]; linarith
  · rw [e]; linarith

/-- Step 1: for `0 < δ < b₁`, all sites `x` with `b · x ≥ δ|x|` and `|x|` large lie in one
component of `{u > 0}`. -/
theorem superlevel_step_1 (Φ : Pt 2 → Fin 2 → ℝ) (hsub : Sublinear Φ) (b : Fin 2 → ℝ)
    (hb : b 0 ^ 2 + b 1 ^ 2 = 1) (hb0 : 0 < b 0) (t : ℝ) {δ : ℝ} (hδ : 0 < δ) (hδb : δ < b 0) :
    ∃ R : ℝ, (∀ x, δ * normZ x ≤ bdotR b x → R ≤ normZ x → 0 < bPhi b Φ x - t) ∧
      ∀ x y, δ * normZ x ≤ bdotR b x → R ≤ normZ x → δ * normZ y ≤ bdotR b y → R ≤ normZ y →
        y ∈ compOf {w | 0 < bPhi b Φ w - t} x := by
  open SuperlevelAux in
  obtain ⟨C, hC⟩ := superlevel_linear_bound Φ hsub b hb t δ hδ
  set A : Set (Pt 2) := {w | 0 < bPhi b Φ w - t} with hA
  have hP : ∀ y : Pt 2, δ * normZ y ≤ bdotR b y → 2 * C < bdotR b y → 0 < bPhi b Φ y - t := by
    intro y h1 h2
    have := (abs_le.1 (hC y)).1
    linarith
  have hb1 : |b 1| ≤ 1 := Homogenization.SqLat.Half.abs_le_one_of_unit b hb 1
  have hb0' : b 0 ≤ 1 := (abs_le.1 (Homogenization.SqLat.Half.abs_le_one_of_unit b hb 0)).2
  have hfar : ∀ x, δ * normZ x ≤ bdotR b x → 2 * |C| / δ + 1 ≤ normZ x → 2 * C < bdotR b x := by
    intro x h1 h2
    have h3 := mul_le_mul_of_nonneg_left h2 hδ.le
    rw [mul_add, mul_div_cancel₀ _ hδ.ne'] at h3
    linarith [le_abs_self C]
  refine ⟨2 * |C| / δ + 1, fun x h1 h2 => hP x h1 (hfar x h1 h2), fun x y hx1 hx2 hy1 hy2 => ?_⟩
  have hxC := hfar x hx1 hx2
  have hyC := hfar y hy1 hy2
  -- the far column `k`
  set M : ℝ := |(x 1 : ℝ)| + |(y 1 : ℝ)| with hM
  have hM0 : 0 ≤ M := by positivity
  have hbd : 0 < b 0 - δ := by linarith
  set k : ℤ := max (max (x 0) (y 0)) ⌈(2 * M + 2 * |C| + 1) / (b 0 - δ)⌉ with hk
  have hk1 : x 0 ≤ k := le_trans (le_max_left _ _) (le_max_left _ _)
  have hk2 : y 0 ≤ k := le_trans (le_max_right _ _) (le_max_left _ _)
  have hk3 : (2 * M + 2 * |C| + 1) / (b 0 - δ) ≤ (k : ℝ) :=
    (Int.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
  have hk4 : 2 * M + 2 * |C| + 1 ≤ (b 0 - δ) * k := by
    rw [div_le_iff₀ hbd] at hk3; linarith
  have hk0 : (0 : ℝ) ≤ k := le_trans (by positivity) hk3
  have hcol : ∀ j : ℤ, |(j : ℝ)| ≤ M → 0 < bPhi b Φ (pt k j) - t := by
    intro j hj
    have hn : normZ (pt k j) ≤ k + M := by
      have := normZ_le_abs_add (pt k j)
      simp only [pt_zero, pt_one, abs_of_nonneg hk0] at this
      linarith
    have hbj : -M ≤ b 1 * j := by
      have : |b 1 * j| ≤ M := by
        rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hb1).trans hj
      linarith [neg_abs_le (b 1 * j)]
    have e : bdotR b (pt k j) = b 0 * k + b 1 * j := by simp only [bdotR, pt_zero, pt_one]
    have h3 := mul_le_mul_of_nonneg_left hn hδ.le
    have h4 : δ * M ≤ M := mul_le_of_le_one_left hM0 (by linarith)
    have h5 : 0 ≤ δ * k := mul_nonneg hδ.le hk0
    have h6 := abs_nonneg C
    apply hP
    · rw [e]; linarith
    · rw [e]; linarith [le_abs_self C]
  -- the three legs
  have legx : pt k (x 1) ∈ compOf A x := by
    have := seg_path A (fun i => pt i (x 1)) (fun n => zadj_pt_row n (x 1)) (x 0) k hk1
      (fun n hn _ => step1_ray Φ b hb0 t δ C hδ hδb hP x hx1 hxC n hn)
    rwa [← eq_pt x] at this
  have legy : pt k (y 1) ∈ compOf A y := by
    have := seg_path A (fun i => pt i (y 1)) (fun n => zadj_pt_row n (y 1)) (y 0) k hk2
      (fun n hn _ => step1_ray Φ b hb0 t δ C hδ hδb hP y hy1 hyC n hn)
    rwa [← eq_pt y] at this
  have hbetween : ∀ j : ℤ, min (x 1) (y 1) ≤ j → j ≤ max (x 1) (y 1) → |(j : ℝ)| ≤ M := by
    intro j hj1 hj2
    have h3 : |j| ≤ |x 1| + |y 1| := by
      rw [abs_le]
      constructor
      · rcases min_cases (x 1) (y 1) with ⟨h, _⟩ | ⟨h, _⟩ <;>
          linarith [neg_abs_le (x 1), neg_abs_le (y 1), abs_nonneg (x 1), abs_nonneg (y 1)]
      · rcases max_cases (x 1) (y 1) with ⟨h, _⟩ | ⟨h, _⟩ <;>
          linarith [le_abs_self (x 1), le_abs_self (y 1), abs_nonneg (x 1), abs_nonneg (y 1)]
    have h4 : ((|j| : ℤ) : ℝ) ≤ ((|x 1| + |y 1| : ℤ) : ℝ) := by exact_mod_cast h3
    push_cast at h4
    exact h4
  have legc : pt k (y 1) ∈ compOf A (pt k (x 1)) := by
    rcases le_total (x 1) (y 1) with h | h
    · exact seg_path A (pt k) (zadj_pt_col k) (x 1) (y 1) h fun n hn hn' =>
        hcol n (hbetween n (le_trans (min_le_left _ _) hn) (le_trans hn' (le_max_right _ _)))
    · exact compOf_symm (seg_path A (pt k) (zadj_pt_col k) (y 1) (x 1) h fun n hn hn' =>
        hcol n (hbetween n (le_trans (min_le_right _ _) hn) (le_trans hn' (le_max_left _ _))))
  exact compOf_trans legx (compOf_trans legc (compOf_symm legy))

open SuperlevelAux in
/-- Proof of Step 2: by Step 1 (`hD`) and since `u > 0` on `D`, `b · x = o(|x|)` on `D`. -/
private theorem D_bdot (Φ : Pt 2 → Fin 2 → ℝ) (hsub : Sublinear Φ) (b : Fin 2 → ℝ)
    (hb : b 0 ^ 2 + b 1 ^ 2 = 1) (hb0 : 0 < b 0) (t : ℝ) (x₁ : Pt 2)
    (hx₁ : 0 < bPhi b Φ x₁ - t)
    (hD : ∀ δ : ℝ, 0 < δ → δ < b 0 → ∃ R : ℝ, ∀ x ∈ compOf {w | 0 < bPhi b Φ w - t} x₁,
      ¬ (δ * normZ x ≤ bdotR b x ∧ R ≤ normZ x)) :
    ∀ δ : ℝ, 0 < δ → ∃ K : ℝ, ∀ x ∈ compOf {w | 0 < bPhi b Φ w - t} x₁,
      |bdotR b x| ≤ δ * normZ x + K := by
  intro δ hδ
  set δ' := min δ (b 0 / 2) with hδ'
  have hδ'0 : 0 < δ' := lt_min hδ (half_pos hb0)
  have hδ'b : δ' < b 0 := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hb0)
  obtain ⟨R, hR⟩ := hD δ' hδ'0 hδ'b
  obtain ⟨C, hC⟩ := superlevel_linear_bound Φ hsub b hb t δ hδ
  refine ⟨|R| + |C|, fun x hx => ?_⟩
  have hu : 0 < bPhi b Φ x - t := compOf_mem (A := {w | 0 < bPhi b Φ w - t}) hx₁ hx
  have hN := normZ_nonneg x
  have hbx := abs_bdotR_le b hb x
  have hRa := le_abs_self R
  have hCa := abs_nonneg C
  have hRa' := abs_nonneg R
  have up : bdotR b x ≤ δ * normZ x + (|R| + |C|) := by
    by_cases hxR : R ≤ normZ x
    · have h1 : bdotR b x < δ' * normZ x := by
        by_contra h; push Not at h; exact hR x hx ⟨h, hxR⟩
      have h2 : δ' * normZ x ≤ δ * normZ x := mul_le_mul_of_nonneg_right (min_le_left _ _) hN
      linarith
    · push Not at hxR
      have := le_abs_self (bdotR b x)
      have h3 : 0 ≤ δ * normZ x := mul_nonneg hδ.le hN
      linarith
  have low : -(δ * normZ x + (|R| + |C|)) ≤ bdotR b x := by
    have h1 := (abs_le.1 (hC x)).2
    have h3 : 0 ≤ δ * normZ x := mul_nonneg hδ.le hN
    linarith [le_abs_self C]
  exact abs_le.2 ⟨low, up⟩

open SuperlevelAux in
/-- Proof of Step 2: `D` meets the horizontal axis at finitely many sites. -/
private theorem axis_finite (Φ : Pt 2 → Fin 2 → ℝ) (hsub : Sublinear Φ) (b : Fin 2 → ℝ)
    (hb : b 0 ^ 2 + b 1 ^ 2 = 1) (hb0 : 0 < b 0) (t : ℝ) (x₁ : Pt 2)
    (hx₁ : 0 < bPhi b Φ x₁ - t)
    (hD : ∀ δ : ℝ, 0 < δ → δ < b 0 → ∃ R : ℝ, ∀ x ∈ compOf {w | 0 < bPhi b Φ w - t} x₁,
      ¬ (δ * normZ x ≤ bdotR b x ∧ R ≤ normZ x)) :
    (compOf {w | 0 < bPhi b Φ w - t} x₁ ∩ {x | x 1 = 0}).Finite := by
  obtain ⟨K, hK⟩ := D_bdot Φ hsub b hb hb0 t x₁ hx₁ hD (b 0 / 2) (half_pos hb0)
  refine (cube 2 ⌈2 * K / b 0⌉₊).finite_toSet.subset fun x hx => ?_
  obtain ⟨hxD, hx0⟩ := hx
  have hx0' : x 1 = 0 := hx0
  have hn1 : normZ x ≤ |(x 0 : ℝ)| := by
    have := normZ_le_abs_add x
    rw [hx0', Int.cast_zero, abs_zero, add_zero] at this
    exact this
  have hn2 := abs_coord_le_normZ x 0
  have e : bdotR b x = b 0 * x 0 := by simp [bdotR, hx0']
  have h1 := hK x hxD
  rw [e, abs_mul, abs_of_pos hb0] at h1
  have h2 : b 0 / 2 * |(x 0 : ℝ)| ≤ K := by nlinarith
  have h3 : |(x 0 : ℝ)| ≤ 2 * K / b 0 := by
    rw [le_div_iff₀ hb0]; nlinarith
  rw [Finset.mem_coe, Homogenization.SqLat.Half.mem_cube_iff]
  have h4 : Homogenization.SqLat.Half.supN x = |(x 0 : ℝ)| := by
    simp only [Homogenization.SqLat.Half.supN, hx0', Int.cast_zero, abs_zero]
    exact max_eq_left (abs_nonneg _)
  rw [h4]
  exact h3.trans (Nat.le_ceil _)

open SuperlevelAux in
/-- Proof of Step 2: `u` does not attain its maximum over `D` (a maximum would propagate to every
neighbour, and along a path to a far site of the axis, which is not in `D`). -/
private theorem D_no_max {Λ : ℝ} (hΛ : 1 ≤ Λ) (c : Pt 2 → Fin 2 → ℝ) (hc : CondBounds Λ c)
    (Φ : Pt 2 → Fin 2 → ℝ) (hΦ : ∀ k, CHarmonic c (fun x => Φ x k))
    (b : Fin 2 → ℝ) (hb0 : 0 < b 0) (t : ℝ) (x₁ : Pt 2)
    (hx₁ : 0 < bPhi b Φ x₁ - t)
    (hD : ∀ δ : ℝ, 0 < δ → δ < b 0 → ∃ R : ℝ, ∀ x ∈ compOf {w | 0 < bPhi b Φ w - t} x₁,
      ¬ (δ * normZ x ≤ bdotR b x ∧ R ≤ normZ x))
    (z : Pt 2) (hz : z ∈ compOf {w | 0 < bPhi b Φ w - t} x₁) :
    ∃ y ∈ compOf {w | 0 < bPhi b Φ w - t} x₁, bPhi b Φ z - t < bPhi b Φ y - t := by
  set A : Set (Pt 2) := {w | 0 < bPhi b Φ w - t} with hA
  set D := compOf A x₁ with hDdef
  have hcpos : ∀ x j, 0 < c x j := fun x j =>
    lt_of_lt_of_le (inv_pos.2 (by linarith)) (hc x j).1
  by_contra hcon
  push Not at hcon
  set S : Set (Pt 2) := {w | w ∈ D ∧ bPhi b Φ w = bPhi b Φ z} with hS
  have hSc : ∀ a ∈ S, ∀ a', ZAdj a a' → a' ∈ S := by
    rintro a ⟨haD, hau⟩ a' haa'
    have huA : 0 < bPhi b Φ a - t := compOf_mem hx₁ haD
    have hle : ∀ w', ZAdj a w' → bPhi b Φ w' ≤ bPhi b Φ a := by
      intro w' hw'
      by_cases hw'A : 0 < bPhi b Φ w' - t
      · have := hcon w' (compOf_step hx₁ haD hw' hw'A); linarith
      · push Not at hw'A; linarith
    have heq := nbr_eq c hcpos (bPhi b Φ) a (Homogenization.SqLat.Half.condLap_bPhi c Φ hΦ b a) hle a' haa'
    exact ⟨compOf_step hx₁ haD haa' (by show 0 < bPhi b Φ a' - t; linarith), heq.trans hau⟩
  -- a far site of the axis is not in `D`
  obtain ⟨R, hR⟩ := hD (b 0 / 2) (half_pos hb0) (half_lt_self hb0)
  set n : ℤ := ⌈|R|⌉ with hn
  have hn0 : (0 : ℝ) ≤ n := le_trans (abs_nonneg R) (Int.le_ceil _)
  have hp : normZ (pt n 0) = n := by
    apply le_antisymm
    · have := normZ_le_abs_add (pt n 0)
      simpa [abs_of_nonneg hn0] using this
    · have := abs_coord_le_normZ (pt n 0) 0
      simpa [abs_of_nonneg hn0] using this
  have hpD : pt n 0 ∉ D := fun h => hR _ h ⟨by
      rw [hp]; simp only [bdotR, pt_zero, pt_one, Int.cast_zero, mul_zero, add_zero]
      nlinarith, by rw [hp]; exact (le_abs_self R).trans (Int.le_ceil _)⟩
  exact hpD (closed_reach hSc ⟨hz, rfl⟩ (lattice_path z (pt n 0))).1

/-- Step 2: another component `D` of `{u > 0}` meets the horizontal axis at finitely many sites,
and has a site `x₀` off the axis with `u(x₀) > B = max({0} ∪ {u(x) : x ∈ D, x₂ = 0})`. -/
theorem superlevel_step_2 {Λ : ℝ} (hΛ : 1 ≤ Λ) (c : Pt 2 → Fin 2 → ℝ) (hc : CondBounds Λ c)
    (Φ : Pt 2 → Fin 2 → ℝ) (hΦ : ∀ k, CHarmonic c (fun x => Φ x k)) (hsub : Sublinear Φ)
    (b : Fin 2 → ℝ) (hb : b 0 ^ 2 + b 1 ^ 2 = 1) (hb0 : 0 < b 0) (t : ℝ) (x₁ : Pt 2)
    (hx₁ : 0 < bPhi b Φ x₁ - t)
    (hD : ∀ δ : ℝ, 0 < δ → δ < b 0 → ∃ R : ℝ, ∀ x ∈ compOf {w | 0 < bPhi b Φ w - t} x₁,
      ¬ (δ * normZ x ≤ bdotR b x ∧ R ≤ normZ x)) :
    (compOf {w | 0 < bPhi b Φ w - t} x₁ ∩ {x | x 1 = 0}).Finite ∧
      ∃ x₀ ∈ compOf {w | 0 < bPhi b Φ w - t} x₁, x₀ 1 ≠ 0 ∧ 0 < bPhi b Φ x₀ - t ∧
        ∀ x ∈ compOf {w | 0 < bPhi b Φ w - t} x₁, x 1 = 0 → bPhi b Φ x - t < bPhi b Φ x₀ - t := by
  set D := compOf {w | 0 < bPhi b Φ w - t} x₁ with hDdef
  have hfin : (D ∩ {x | x 1 = 0}).Finite := axis_finite Φ hsub b hb hb0 t x₁ hx₁ hD
  refine ⟨hfin, ?_⟩
  rcases hfin.toFinset.eq_empty_or_nonempty with hemp | hne
  · -- `D` misses the axis: `x₀ = x₁`
    have hx₁ax : x₁ 1 ≠ 0 := fun h => by
      have : x₁ ∈ hfin.toFinset := (Set.Finite.mem_toFinset hfin).2
        ⟨SuperlevelAux.compOf_self _ _, h⟩
      rw [hemp] at this; exact Finset.notMem_empty _ this
    refine ⟨x₁, SuperlevelAux.compOf_self _ _, hx₁ax, hx₁, fun x hx hx0 => ?_⟩
    have : x ∈ hfin.toFinset := (Set.Finite.mem_toFinset hfin).2 ⟨hx, hx0⟩
    rw [hemp] at this; exact absurd this (Finset.notMem_empty _)
  · -- the maximum `B` of `u` over `D ∩ axis` is exceeded at some `x₀ ∈ D`
    obtain ⟨xa, hxa, hxamax⟩ := Finset.exists_max_image hfin.toFinset (fun x => bPhi b Φ x - t) hne
    obtain ⟨hxaD, -⟩ := (Set.Finite.mem_toFinset hfin).1 hxa
    obtain ⟨x₀, hx₀D, hlt⟩ := D_no_max hΛ c hc Φ hΦ b hb0 t x₁ hx₁ hD xa hxaD
    have hbelow : ∀ x ∈ D, x 1 = 0 → bPhi b Φ x - t ≤ bPhi b Φ xa - t := fun x hx hx0 =>
      hxamax x ((Set.Finite.mem_toFinset hfin).2 ⟨hx, hx0⟩)
    refine ⟨x₀, hx₀D, fun h => ?_, SuperlevelAux.compOf_mem hx₁ hx₀D, fun x hx hx0 =>
      lt_of_le_of_lt (hbelow x hx hx0) hlt⟩
    have := hbelow x₀ hx₀D h
    linarith

open SuperlevelAux in
/-- Proof of Step 3: by (5.3) and Step 2, `σΦ₂(y) ≥ (b₁/2)|x| - K` at the sites `x` of
`D' = {x ∈ D : σx₂ > 0}` and their neighbours `y`. -/
private theorem phi2_lower (Φ : Pt 2 → Fin 2 → ℝ) (hsub : Sublinear Φ) (b : Fin 2 → ℝ)
    (hb : b 0 ^ 2 + b 1 ^ 2 = 1) (hb0 : 0 < b 0) (t : ℝ) (x₁ : Pt 2)
    (hx₁ : 0 < bPhi b Φ x₁ - t)
    (hD : ∀ δ : ℝ, 0 < δ → δ < b 0 → ∃ R : ℝ, ∀ x ∈ compOf {w | 0 < bPhi b Φ w - t} x₁,
      ¬ (δ * normZ x ≤ bdotR b x ∧ R ≤ normZ x))
    (s : ℤ) (hs : s = 1 ∨ s = -1) :
    ∃ K : ℝ, ∀ x ∈ compOf {w | 0 < bPhi b Φ w - t} x₁, 0 < s * x 1 → ∀ y, (y = x ∨ ZAdj x y) →
      b 0 / 2 * normZ x - K ≤ (s : ℝ) * Φ y 1 := by
  obtain ⟨K₁, hK₁⟩ := D_bdot Φ hsub b hb hb0 t x₁ hx₁ hD (b 0 / 8) (by positivity)
  obtain ⟨C₂, hC₂0, hC₂⟩ := Homogenization.SqLat.Half.sublinear_bound hsub (show 0 < b 0 / 8 by positivity)
  have hb0' : b 0 ≤ 1 := (abs_le.1 (Homogenization.SqLat.Half.abs_le_one_of_unit b hb 0)).2
  refine ⟨2 * K₁ + 2 + C₂, fun x hx hsx y hy => ?_⟩
  have hN := normZ_nonneg x
  have h1 := coord1_lower b hb hb0.le x
  have h2 := hK₁ x hx
  have h3 : |(x 1 : ℝ)| = (s : ℝ) * x 1 := by
    rcases hs with rfl | rfl
    · have : (0 : ℝ) < x 1 := by exact_mod_cast (show 0 < x 1 by linarith)
      rw [abs_of_pos this]; push_cast; ring
    · have : (x 1 : ℝ) < 0 := by exact_mod_cast (show x 1 < 0 by linarith)
      rw [abs_of_neg this]; push_cast; ring
  have h4 : (s : ℝ) * x 1 - 1 ≤ (s : ℝ) * y 1 := by
    have hy1 : -1 ≤ y 1 - x 1 ∧ y 1 - x 1 ≤ 1 := by
      rcases hy with rfl | hy
      · simp
      · have := zadj_coords hy
        have := abs_nonneg (y 0 - x 0)
        exact abs_le.1 (by linarith)
    have : s * x 1 - 1 ≤ s * y 1 := by rcases hs with rfl | rfl <;> linarith [hy1.1, hy1.2]
    exact_mod_cast this
  have h5 : normZ y ≤ normZ x + 1 := by
    rcases hy with rfl | hy
    · linarith
    · exact normZ_adj_le hy
  have h6 : |Φ y 1 - y 1| ≤ b 0 / 8 * Homogenization.SqLat.Half.supN y + C₂ := hC₂ y 1
  have h7 : b 0 / 8 * Homogenization.SqLat.Half.supN y ≤ b 0 / 8 * (normZ x + 1) :=
    mul_le_mul_of_nonneg_left ((supN_le_normZ y).trans h5) (by positivity)
  have h8 : -|Φ y 1 - y 1| ≤ (s : ℝ) * (Φ y 1 - y 1) := by
    rcases hs with rfl | rfl <;> push_cast
    · linarith [neg_abs_le (Φ y 1 - y 1)]
    · linarith [le_abs_self (Φ y 1 - y 1)]
  have h9 : 0 ≤ b 0 * normZ x := mul_nonneg hb0.le hN
  have e : (s : ℝ) * Φ y 1 = (s : ℝ) * y 1 + (s : ℝ) * (Φ y 1 - y 1) := by ring
  rw [e]
  linarith

/-- Step 3: a site `x₀` as in Step 2 cannot exist (`u - εv`, `v = σΦ₂ + c`, would attain its maximum
over `D' = {x ∈ D : σx₂ > 0}` on a finite nonempty set closed under taking neighbours). -/
theorem superlevel_step_3 {Λ : ℝ} (hΛ : 1 ≤ Λ) (c : Pt 2 → Fin 2 → ℝ) (hc : CondBounds Λ c)
    (Φ : Pt 2 → Fin 2 → ℝ) (hΦ : ∀ k, CHarmonic c (fun x => Φ x k)) (hsub : Sublinear Φ)
    (b : Fin 2 → ℝ) (hb : b 0 ^ 2 + b 1 ^ 2 = 1) (hb0 : 0 < b 0) (t : ℝ) (x₁ : Pt 2)
    (hx₁ : 0 < bPhi b Φ x₁ - t)
    (hD : ∀ δ : ℝ, 0 < δ → δ < b 0 → ∃ R : ℝ, ∀ x ∈ compOf {w | 0 < bPhi b Φ w - t} x₁,
      ¬ (δ * normZ x ≤ bdotR b x ∧ R ≤ normZ x))
    (x₀ : Pt 2) (hx₀ : x₀ ∈ compOf {w | 0 < bPhi b Φ w - t} x₁) (hx₀1 : x₀ 1 ≠ 0)
    (hx₀pos : 0 < bPhi b Φ x₀ - t)
    (hmax : ∀ x ∈ compOf {w | 0 < bPhi b Φ w - t} x₁, x 1 = 0 → bPhi b Φ x - t < bPhi b Φ x₀ - t) :
    False := by
  open SuperlevelAux in
  set A : Set (Pt 2) := {w | 0 < bPhi b Φ w - t} with hA
  set D := compOf A x₁ with hDdef
  have hcpos : ∀ x j, 0 < c x j := fun x j =>
    lt_of_lt_of_le (inv_pos.2 (by linarith)) (hc x j).1
  -- `B = max({0} ∪ {u(x) : x ∈ D, x₂ = 0}) < u(x₀)`
  obtain ⟨B, hB0, hBx₀, hBax⟩ : ∃ B : ℝ, 0 ≤ B ∧ B < bPhi b Φ x₀ - t ∧
      ∀ x ∈ D, x 1 = 0 → bPhi b Φ x - t ≤ B := by
    have hfin := axis_finite Φ hsub b hb hb0 t x₁ hx₁ hD
    rcases hfin.toFinset.eq_empty_or_nonempty with hemp | hne
    · refine ⟨0, le_rfl, hx₀pos, fun x hx hx0 => ?_⟩
      have : x ∈ hfin.toFinset := (Set.Finite.mem_toFinset hfin).2 ⟨hx, hx0⟩
      rw [hemp] at this; exact absurd this (Finset.notMem_empty _)
    · obtain ⟨xa, hxa, hxamax⟩ :=
        Finset.exists_max_image hfin.toFinset (fun x => bPhi b Φ x - t) hne
      obtain ⟨hxaD, hxa0⟩ := (Set.Finite.mem_toFinset hfin).1 hxa
      exact ⟨bPhi b Φ xa - t, (compOf_mem hx₁ hxaD).le, hmax xa hxaD hxa0,
        fun x hx hx0 => hxamax x ((Set.Finite.mem_toFinset hfin).2 ⟨hx, hx0⟩)⟩
  -- `σ`, the sign of the second coordinate of `x₀`
  obtain ⟨s, hs, hsx₀⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ 0 < s * x₀ 1 := by
    rcases lt_or_gt_of_ne hx₀1 with h | h
    · exact ⟨-1, Or.inr rfl, by linarith⟩
    · exact ⟨1, Or.inl rfl, by linarith⟩
  obtain ⟨K₂, hK₂⟩ := phi2_lower Φ hsub b hb hb0 t x₁ hx₁ hD s hs
  have hsabs : ∀ r : ℝ, -|r| ≤ (s : ℝ) * r := by
    intro r; rcases hs with rfl | rfl <;> push_cast
    · linarith [neg_abs_le r]
    · linarith [le_abs_self r]
  -- `v = σΦ₂ + c ≥ 0` at the sites of `D'` and their neighbours
  set R₂ : ℝ := 2 * |K₂| / b 0 with hR₂
  set c₀ : ℝ := ∑ y ∈ cube 2 ⌈R₂ + 1⌉₊, |Φ y 1| with hc₀
  have hc₀0 : 0 ≤ c₀ := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hv : ∀ x ∈ D, 0 < s * x 1 → ∀ y, (y = x ∨ ZAdj x y) → 0 ≤ (s : ℝ) * Φ y 1 + c₀ := by
    intro x hx hsx y hy
    by_cases hxR : R₂ ≤ normZ x
    · have h1 := hK₂ x hx hsx y hy
      have e : b 0 / 2 * R₂ = |K₂| := by rw [hR₂]; field_simp
      have h2 := mul_le_mul_of_nonneg_left hxR (half_pos hb0).le
      linarith [le_abs_self K₂]
    · push Not at hxR
      have hy' : normZ y < R₂ + 1 := by
        rcases hy with rfl | hy
        · linarith
        · linarith [normZ_adj_le hy]
      have hyc : y ∈ cube 2 ⌈R₂ + 1⌉₊ := by
        rw [Homogenization.SqLat.Half.mem_cube_iff]
        exact (supN_le_normZ y).trans (hy'.le.trans (Nat.le_ceil _))
      have := Finset.single_le_sum (f := fun y => |Φ y 1|) (fun _ _ => abs_nonneg _) hyc
      linarith [hsabs (Φ y 1)]
  set v : Pt 2 → ℝ := fun y => (s : ℝ) * Φ y 1 + c₀ with hvdef
  -- `ε` small, so that `u - εv > B` at `x₀`
  set gap : ℝ := bPhi b Φ x₀ - t - B with hgapdef
  have hgap : 0 < gap := by linarith
  set ε : ℝ := min 1 (gap / (2 * (|v x₀| + 1))) with hεdef
  have hε0 : 0 < ε := lt_min one_pos (by positivity)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεv : ε * v x₀ < gap := by
    have h1 : ε * (|v x₀| + 1) ≤ gap / 2 := by
      calc ε * (|v x₀| + 1) ≤ gap / (2 * (|v x₀| + 1)) * (|v x₀| + 1) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        _ = gap / 2 := by field_simp
    have h2 : ε * v x₀ ≤ ε * |v x₀| := mul_le_mul_of_nonneg_left (le_abs_self _) hε0.le
    linarith
  set w : Pt 2 → ℝ := fun z => bPhi b Φ z - t - ε * v z with hwdef
  have hwx₀ : B < w x₀ := by
    show B < bPhi b Φ x₀ - t - ε * v x₀
    linarith
  have hharm : ∀ x, condLap c w x = 0 := by
    intro x
    have h0 := hΦ 0 x
    have h1 := hΦ 1 x
    simp only [hwdef, hvdef]
    unfold condLap at h0 h1 ⊢
    simp only [bPhi, Fin.sum_univ_two] at h0 h1 ⊢
    linear_combination b 0 * h0 + b 1 * h1 - ε * (s : ℝ) * h1
  -- `u - εv → -∞` at infinity in `D'`, since `u = o(|x|)` there
  obtain ⟨R', hR'⟩ : ∃ R' : ℝ, ∀ y ∈ D, 0 < s * y 1 → R' ≤ normZ y → w y ≤ B := by
    have hδ₁ : 0 < ε * b 0 / 6 := by positivity
    obtain ⟨K, hK⟩ := D_bdot Φ hsub b hb hb0 t x₁ hx₁ hD (ε * b 0 / 6) hδ₁
    obtain ⟨C₁, hC₁⟩ := superlevel_linear_bound Φ hsub b hb t (ε * b 0 / 6) hδ₁
    refine ⟨4 * (|K| + |C₁| + |K₂|) / (ε * b 0), fun y hy hsy hRy => ?_⟩
    have hN := normZ_nonneg y
    have h1 := (abs_le.1 (hC₁ y)).2
    have h2 := (abs_le.1 (hK y hy)).2
    have h3 := hK₂ y hy hsy y (Or.inl rfl)
    have h4 : ε * (b 0 / 2 * normZ y - K₂) ≤ ε * v y :=
      mul_le_mul_of_nonneg_left (by simp only [hvdef]; linarith) hε0.le
    have h5 : |K| + |C₁| + |K₂| ≤ ε * b 0 / 4 * normZ y := by
      have h6 := mul_le_mul_of_nonneg_left hRy (show 0 ≤ ε * b 0 / 4 by positivity)
      have e : ε * b 0 / 4 * (4 * (|K| + |C₁| + |K₂|) / (ε * b 0)) = |K| + |C₁| + |K₂| := by
        field_simp
      linarith
    have h6 : ε * K₂ ≤ |K₂| :=
      (mul_le_mul_of_nonneg_left (le_abs_self K₂) hε0.le).trans
        (mul_le_of_le_one_left (abs_nonneg _) hε1)
    show bPhi b Φ y - t - ε * v y ≤ B
    linarith [le_abs_self K, le_abs_self C₁]
  -- the maximum principle on `F = {x ∈ D' : |x| < R'}`
  classical
  set F : Finset (Pt 2) := (cube 2 ⌈R'⌉₊).filter (fun y => y ∈ D ∧ 0 < s * y 1 ∧ normZ y < R')
    with hF
  have hmemF : ∀ y, y ∈ D → 0 < s * y 1 → normZ y < R' → y ∈ F := fun y h1 h2 h3 =>
    Finset.mem_filter.2 ⟨(Homogenization.SqLat.Half.mem_cube_iff y _).2
      ((supN_le_normZ y).trans (h3.le.trans (Nat.le_ceil _))), h1, h2, h3⟩
  have hx₀F : x₀ ∈ F := by
    refine hmemF x₀ hx₀ hsx₀ ?_
    by_contra h; push Not at h
    have := hR' x₀ hx₀ hsx₀ h; linarith
  refine absurd (Homogenization.SqLat.Half.max_principle c hcpos w F B (fun x _ => (hharm x).ge) ?_ x₀ hx₀F)
    (not_le.2 hwx₀)
  intro x hxF y hxy hyF
  obtain ⟨-, hxD, hsx, -⟩ := Finset.mem_filter.1 hxF
  have hvy : 0 ≤ ε * v y := mul_nonneg hε0.le (hv x hxD hsx y (Or.inr hxy))
  by_cases hyD : y ∈ D
  · by_cases hsy : 0 < s * y 1
    · -- `y ∈ D'` far out
      have hRy : R' ≤ normZ y := by
        by_contra h; push Not at h; exact hyF (hmemF y hyD hsy h)
      exact hR' y hyD hsy hRy
    · -- `y ∈ D` on the axis
      have hy0 : y 1 = 0 := by
        have hc' := zadj_coords hxy
        have h1 := abs_nonneg (y 0 - x 0)
        have h2 := abs_le.1 (show |y 1 - x 1| ≤ 1 by linarith)
        push Not at hsy
        rcases hs with rfl | rfl <;> omega
      have := hBax y hyD hy0
      show bPhi b Φ y - t - ε * v y ≤ B
      linarith
  · -- `y ∉ D`, so `u(y) ≤ 0`
    have hyA : ¬ (0 < bPhi b Φ y - t) := fun h => hyD (compOf_step hx₁ hxD hxy h)
    push Not at hyA
    show bPhi b Φ y - t - ε * v y ≤ B
    linarith

open SuperlevelAux in
/-- Lemma 5.3 when `b₁ > 0`: by Step 1, the far sites of the cones `b · x ≥ δ|x|` lie in one
component of `{u > 0}`; another component `D` would satisfy `hD`, and Steps 2 and 3 exclude it. -/
private theorem lemma_5_3_pos {Λ : ℝ} (hΛ : 1 ≤ Λ) (c : Pt 2 → Fin 2 → ℝ) (hc : CondBounds Λ c)
    (Φ : Pt 2 → Fin 2 → ℝ) (hΦ : ∀ k, CHarmonic c (fun x => Φ x k)) (hsub : Sublinear Φ)
    (b : Fin 2 → ℝ) (hb : b 0 ^ 2 + b 1 ^ 2 = 1) (hb0 : 0 < b 0) (t : ℝ) :
    ZConnected {x : Pt 2 | t < b 0 * Φ x 0 + b 1 * Φ x 1} := by
  set A : Set (Pt 2) := {w | 0 < bPhi b Φ w - t} with hA
  have hAeq : {x : Pt 2 | t < b 0 * Φ x 0 + b 1 * Φ x 1} = A := by
    ext x; simp only [Set.mem_setOf_eq, hA, bPhi, sub_pos]
  rw [hAeq]
  -- the sites `(n, 0)`, `n ≥ 0`, lie in every cone `b · x ≥ δ |x|` with `δ ≤ b₁`
  have hax : ∀ n : ℤ, 0 ≤ n → normZ (pt n 0) = n := by
    intro n hn
    have hn' : (0 : ℝ) ≤ n := by exact_mod_cast hn
    apply le_antisymm
    · have := normZ_le_abs_add (pt n 0)
      simpa [abs_of_nonneg hn'] using this
    · have := abs_coord_le_normZ (pt n 0) 0
      simpa [abs_of_nonneg hn'] using this
  have hcone : ∀ δ : ℝ, δ ≤ b 0 → ∀ n : ℤ, 0 ≤ n → δ * normZ (pt n 0) ≤ bdotR b (pt n 0) := by
    intro δ hδ n hn
    rw [hax n hn]
    simp only [bdotR, pt_zero, pt_one, Int.cast_zero, mul_zero, add_zero]
    exact mul_le_mul_of_nonneg_right hδ (by exact_mod_cast hn)
  have hfar : ∀ r : ℝ, ∀ n : ℤ, ⌈|r|⌉ ≤ n → 0 ≤ n ∧ r ≤ normZ (pt n 0) := by
    intro r n hn
    have h0 : 0 ≤ ⌈|r|⌉ := Int.ceil_nonneg (abs_nonneg r)
    refine ⟨h0.trans hn, ?_⟩
    rw [hax n (h0.trans hn)]
    exact (le_abs_self r).trans ((Int.le_ceil _).trans (by exact_mod_cast hn))
  -- Step 1 for `δ = b₁/2`: the reference site `p = (⌈|R|⌉, 0)`
  obtain ⟨R, -, hR⟩ := superlevel_step_1 Φ hsub b hb hb0 t (half_pos hb0) (half_lt_self hb0)
  obtain ⟨hp0, hpR⟩ := hfar R ⌈|R|⌉ le_rfl
  have hreach : ∀ x ∈ A, pt ⌈|R|⌉ 0 ∈ compOf A x := by
    intro x hx
    by_contra hcon
    -- the component `D` of `x` is another component: it satisfies `hD`, by Step 1
    have hD : ∀ δ : ℝ, 0 < δ → δ < b 0 → ∃ R' : ℝ, ∀ y ∈ compOf A x,
        ¬ (δ * normZ y ≤ bdotR b y ∧ R' ≤ normZ y) := by
      intro δ hδ hδb
      obtain ⟨R', -, hR'⟩ := superlevel_step_1 Φ hsub b hb hb0 t hδ hδb
      refine ⟨R', fun y hy ⟨h1, h2⟩ => hcon ?_⟩
      obtain ⟨hq0, hqR'⟩ := hfar R' ⌈max |R| |R'|⌉ (Int.ceil_mono (le_max_right _ _))
      obtain ⟨-, hqR⟩ := hfar R ⌈max |R| |R'|⌉ (Int.ceil_mono (le_max_left _ _))
      have hq1 : pt ⌈max |R| |R'|⌉ 0 ∈ compOf A y :=
        hR' y _ h1 h2 (hcone δ hδb.le _ hq0) hqR'
      have hq2 : pt ⌈|R|⌉ 0 ∈ compOf A (pt ⌈max |R| |R'|⌉ 0) :=
        hR _ _ (hcone _ (half_lt_self hb0).le _ hq0) hqR (hcone _ (half_lt_self hb0).le _ hp0) hpR
      exact compOf_trans hy (compOf_trans hq1 hq2)
    obtain ⟨-, x₀, hx₀D, hx₀1, hx₀pos, hmax⟩ :=
      superlevel_step_2 hΛ c hc Φ hΦ hsub b hb hb0 t x hx hD
    exact superlevel_step_3 hΛ c hc Φ hΦ hsub b hb hb0 t x hx hD x₀ hx₀D hx₀1 hx₀pos hmax
  intro x hx y hy
  exact compOf_trans (hreach x hx) (compOf_symm (hreach y hy))

/-- **Lemma 5.3**, for one realization satisfying (5.3). -/
theorem lemma_5_3_det {Λ : ℝ} (hΛ : 1 ≤ Λ) (c : Pt 2 → Fin 2 → ℝ) (hc : CondBounds Λ c)
    (Φ : Pt 2 → Fin 2 → ℝ) (hΦ : ∀ k, CHarmonic c (fun x => Φ x k)) (hsub : Sublinear Φ) :
    ∀ b : Fin 2 → ℝ, b 0 ^ 2 + b 1 ^ 2 = 1 → ∀ t : ℝ,
      ZConnected {x : Pt 2 | t < b 0 * Φ x 0 + b 1 * Φ x 1} := by
  open SuperlevelAux in
  -- the case `b₁ ≠ 0`: the reflection `x ↦ (-x₁, x₂)` reduces `b₁ < 0` to `b₁ > 0`
  have hne : ∀ c : Pt 2 → Fin 2 → ℝ, CondBounds Λ c → ∀ Φ : Pt 2 → Fin 2 → ℝ,
      (∀ k, CHarmonic c (fun x => Φ x k)) → Sublinear Φ → ∀ b : Fin 2 → ℝ,
      b 0 ^ 2 + b 1 ^ 2 = 1 → b 0 ≠ 0 → ∀ t : ℝ,
      ZConnected {x : Pt 2 | t < b 0 * Φ x 0 + b 1 * Φ x 1} := by
    intro c hc Φ hΦ hsub b hb hb0 t
    rcases lt_or_gt_of_ne hb0 with hneg | hpos
    · apply zconn_of_preimage refl0 refl0_refl0 zadj_refl0
      have hb' : (![-b 0, b 1] : Fin 2 → ℝ) 0 ^ 2 + (![-b 0, b 1] : Fin 2 → ℝ) 1 ^ 2 = 1 := by
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, neg_sq]; exact hb
      have hb0' : 0 < (![-b 0, b 1] : Fin 2 → ℝ) 0 := by
        simp only [Matrix.cons_val_zero]; linarith
      have h := lemma_5_3_pos hΛ (reflC c) (condBounds_reflC hc) (reflΦ Φ) (harm_reflΦ hΦ)
        (sublinear_reflΦ hsub) ![-b 0, b 1] hb' hb0' t
      have e : {x : Pt 2 | t < ![-b 0, b 1] 0 * reflΦ Φ x 0 + ![-b 0, b 1] 1 * reflΦ Φ x 1} =
          {x | refl0 x ∈ {x : Pt 2 | t < b 0 * Φ x 0 + b 1 * Φ x 1}} := by
        ext x
        simp only [Set.mem_setOf_eq, reflΦ, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring_nf
      rwa [e] at h
    · exact lemma_5_3_pos hΛ c hc Φ hΦ hsub b hb hpos t
  intro b hb t
  by_cases hb0 : b 0 = 0
  · -- the swap of coordinates reduces `b₁ = 0` to `b₁ ≠ 0`
    apply zconn_of_preimage swap01 swap01_swap01 zadj_swap01
    have hb1 : b 1 ≠ 0 := by intro h; rw [hb0, h] at hb; norm_num at hb
    have hb' : (![b 1, b 0] : Fin 2 → ℝ) 0 ^ 2 + (![b 1, b 0] : Fin 2 → ℝ) 1 ^ 2 = 1 := by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
    have hb1' : (![b 1, b 0] : Fin 2 → ℝ) 0 ≠ 0 := by
      simp only [Matrix.cons_val_zero]; exact hb1
    have h := hne (swapC c) (condBounds_swapC hc) (swapΦ Φ) (harm_swapΦ hΦ) (sublinear_swapΦ hsub)
      ![b 1, b 0] hb' hb1' t
    have e : {x : Pt 2 | t < ![b 1, b 0] 0 * swapΦ Φ x 0 + ![b 1, b 0] 1 * swapΦ Φ x 1} =
        {x | swap01 x ∈ {x : Pt 2 | t < b 0 * Φ x 0 + b 1 * Φ x 1}} := by
      ext x
      simp only [Set.mem_setOf_eq, swapΦ, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring_nf
    rwa [e] at h
  · exact hne c hc Φ hΦ hsub b hb hb0 t

/-- **Lemma 5.3.** Almost surely, for every unit vector `b ∈ ℝ²` and every `t ∈ ℝ`, the set of
`x ∈ ℤ²` with `b · Φ(x) > t` is connected. -/
theorem lemma_5_3 {Λ : ℝ} (hΛ : 1 ≤ Λ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (c : Ω → Pt 2 → Fin 2 → ℝ) (Φ : Ω → Pt 2 → Fin 2 → ℝ)
    (hbd : ∀ᵐ ω ∂P, CondBounds Λ (c ω)) (hΦ : ∀ᵐ ω ∂P, ∀ k, CHarmonic (c ω) (fun x => Φ ω x k))
    (hsub : ∀ᵐ ω ∂P, Sublinear (Φ ω)) :
    ∀ᵐ ω ∂P, ∀ b : Fin 2 → ℝ, b 0 ^ 2 + b 1 ^ 2 = 1 → ∀ t : ℝ,
      ZConnected {x : Pt 2 | t < b 0 * Φ ω x 0 + b 1 * Φ ω x 1} := by
  filter_upwards [hbd, hΦ, hsub] with ω h1 h2 h3
  exact lemma_5_3_det hΛ (c ω) h1 (Φ ω) h2 h3

end StationaryHarmonic.Lattice
