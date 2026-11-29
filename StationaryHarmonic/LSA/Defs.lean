import StationaryHarmonic.Defs

/-!
# Definitions for the proof by large-scale analyticity

Source: *Stationary harmonic functions on lattices are constant*. The numbers in the `LSA` files
(Lemma 3.1, (3.3), Section 4) are those of the text this proof was first written from, not of the
paper.
This is a proof of `StationaryHarmonic.main` by an energy estimate for the determinant operator
`D(T)`, a Caccioppoli inequality, Newton interpolation and a root count for real polynomials.

* `fwdDiff j u`: the forward difference `D_j u (x) = u (x + e_j) - u x`.
* `iterDiff β u`: `D^β u = D_1^{β_1} ⋯ D_d^{β_d} u`.
* `boxNormSq n u`: `‖u‖²` in `L²(Q_n)` with counting measure.
* `EnergyBound S C₀`: `‖D_j u‖₂² ≤ C₀ ⟨u, S u⟩` for finitely supported `u` (estimate (2.1)).
* `CaccioppoliBound S R C₁`: the Caccioppoli inequality (3.2) with constant `C₁`.
* `opNormOne S`: the constant `A = max {1, Σ_b |s_b|}` of Section 3.
* `pairCond a f j x`: condition (4.1) at the pair `{x, x + e_j}`.
* `Network.weight`, `Network.normLap`: `c(v)` and the Laplacian `Δ` of the paper (Section 1.1);
  `Network.orbitTransition`: the transition matrix `Π` on the orbits (Section 4, Step 5).
* `discreteLaplacian`, `zdNetwork`: the discrete Laplacian of `ℤ^d` and `ℤ^d` as a network
  (Theorem 1.1); `periodTwoPath`: the example after Lemma 2.2.
-/

noncomputable section

namespace StationaryHarmonic.LSA

variable {d : ℕ}

/-- The forward difference `D_j u (x) = u (x + e_j) - u x`. -/
def fwdDiff (j : Fin d) (u : Pt d → ℝ) : Pt d → ℝ := fun x => u (x + unitVec j) - u x

/-- `D^β u = D_1^{β_1} ⋯ D_d^{β_d} u` (the differences commute). -/
def iterDiff (β : Fin d → ℕ) (u : Pt d → ℝ) : Pt d → ℝ :=
  (List.finRange d).foldr (fun j g => (fwdDiff j)^[β j] g) u

/-- The squared `L²` norm on the box `Q_n`, with counting measure. -/
def boxNormSq (n : ℕ) (u : Pt d → ℝ) : ℝ := ∑ x ∈ cube d n, u x ^ 2

/-- The energy bound (2.1) of the paper: `‖D_j u‖₂² ≤ C₀ ⟨u, S u⟩` for every finitely supported `u`
and every direction `j`. -/
def EnergyBound (S : Op d) (C₀ : ℝ) : Prop :=
  ∀ u : Pt d → ℝ, (Function.support u).Finite → ∀ j : Fin d,
    ∑ᶠ x, fwdDiff j u x ^ 2 ≤ C₀ * ∑ᶠ x, u x * S.apply u x

/-- The Caccioppoli inequality (3.2) with constant `C₁`: for every `u`, direction `j`, `t` and
`w ≥ w₀ = 4 (R + 2)`, `‖D_j u‖_{L²(Q_t)} ≤ (C₁ / w) (‖u‖_{L²(Q_{t+w})} + w² ‖S u‖_{L²(Q_{t+w})})`. -/
def CaccioppoliBound (S : Op d) (R : ℕ) (C₁ : ℝ) : Prop :=
  ∀ (u : Pt d → ℝ) (j : Fin d) (t w : ℕ), 4 * (R + 2) ≤ w →
    Real.sqrt (boxNormSq t (fwdDiff j u)) ≤
      C₁ / w * (Real.sqrt (boxNormSq (t + w) u) +
        (w : ℝ) ^ 2 * Real.sqrt (boxNormSq (t + w) (S.apply u)))

/-- The constant `A = max {1, Σ_b |s_b|}` of Section 3. -/
def opNormOne (S : Op d) : ℝ := max 1 (∑ b ∈ S.coeff.support, |S.coeff b|)

/-- Condition (4.1) at the pair `{x, x + e_j}`: `min {f(x), f(x + e_j)} ≤ -a` and
`max {f(x), f(x + e_j)} ≥ a`. -/
def pairCond (a : ℝ) (f : Pt d → ℝ) (j : Fin d) (x : Pt d) : Prop :=
  min (f x) (f (x + unitVec j)) ≤ -a ∧ a ≤ max (f x) (f (x + unitVec j))

instance pairCond.decidable (a : ℝ) (f : Pt d → ℝ) (j : Fin d) (x : Pt d) :
    Decidable (pairCond a f j x) := by
  unfold pairCond; infer_instance

end StationaryHarmonic.LSA

namespace StationaryHarmonic.Network

variable {d : ℕ} {ι : Type} [Fintype ι] (G : Network d ι)

/-- `c(v) = Σ_w c(v, w)` for `v = (x, i)`; it depends only on the orbit `i`. -/
def weight (i : ι) : ℝ := ∑ j, ∑ b ∈ cube d G.R, G.c i j b

/-- The Laplacian of the paper, `Δu(v) = c(v)⁻¹ Σ_w c(v, w) (u(w) - u(v))`. -/
def normLap (u : Pt d × ι → ℝ) (v : Pt d × ι) : ℝ := (G.weight v.2)⁻¹ * G.lap u v

/-- The transition matrix on the orbits (Section 4, Step 5):
`Π_{ik} = c((0, i))⁻¹ Σ_b c((0, i), (b, k))`. -/
def orbitTransition : Matrix ι ι ℝ := fun i k => (G.weight i)⁻¹ * ∑ b ∈ cube d G.R, G.c i k b

end StationaryHarmonic.Network

namespace StationaryHarmonic.LSA

variable {d : ℕ}

/-- The discrete Laplacian of `ℤ^d` (Section 1),
`Δu(x) = (2d)⁻¹ Σ_{|y - x| = 1} (u(y) - u(x))`. -/
def discreteLaplacian (u : Pt d → ℝ) (x : Pt d) : ℝ :=
  (2 * (d : ℝ))⁻¹ * ∑ j : Fin d, ((u (x + unitVec j) - u x) + (u (x - unitVec j) - u x))

/-- `ℤ^d` with unit conductances on nearest-neighbour edges, as a network with one orbit. -/
def zdNetwork (d : ℕ) : Network d Unit where
  c := fun _ _ b => if ∃ j : Fin d, b = unitVec j ∨ b = -unitVec j then 1 else 0
  R := 1
  nonneg := fun _ _ b => by split_ifs <;> norm_num
  symm := fun _ _ b => by
    refine if_congr ?_ rfl rfl
    refine exists_congr fun j => ?_
    constructor
    · rintro (h | h) <;> [right; left] <;> simp [h]
    · rintro (h | h)
      · right; rw [← neg_neg b, h]
      · left; rw [← neg_neg b, h, neg_neg]
  finiteRange := fun _ _ b hb => by
    by_cases h : ∃ j : Fin d, b = unitVec j ∨ b = -unitVec j
    · obtain ⟨j, hj | hj⟩ := h <;> subst hj <;>
        · simp only [cube, Fintype.mem_piFinset, Finset.mem_Icc, unitVec, Pi.neg_apply]
          intro k
          by_cases hk : k = j
          · subst hk; simp
          · simp [hk]
    · exact absurd (if_neg h) hb

/-- The example after Lemma 2.2: `ℤ` with unit conductances and the action `τ_x n = n + 2x`, with
orbits `2ℤ` (`i = 0`) and `2ℤ + 1` (`i = 1`); the vertex `(x, i)` is `n = 2x + i`. -/
def periodTwoPath : Network 1 (Fin 2) where
  c := fun i k b =>
    if (i = 0 ∧ k = 1 ∧ (b = 0 ∨ b = -unitVec 0)) ∨ (i = 1 ∧ k = 0 ∧ (b = 0 ∨ b = unitVec 0))
    then 1 else 0
  R := 1
  nonneg := fun _ _ b => by split_ifs <;> norm_num
  symm := fun i k b => by
    refine if_congr ?_ rfl rfl
    have e1 : (-b = 0) ↔ b = 0 := neg_eq_zero
    have e2 : (-b = -unitVec 0) ↔ b = unitVec 0 := neg_inj
    have e3 : (-b = unitVec 0) ↔ b = -unitVec 0 := neg_eq_iff_eq_neg
    rw [e1, e2, e3]
    tauto
  finiteRange := fun i k b hb => by
    by_cases h : (i = 0 ∧ k = 1 ∧ (b = 0 ∨ b = -unitVec 0)) ∨
        (i = 1 ∧ k = 0 ∧ (b = 0 ∨ b = unitVec 0))
    · have hb' : b = 0 ∨ b = unitVec 0 ∨ b = -unitVec 0 := by tauto
      rcases hb' with hb' | hb' | hb' <;> subst hb' <;>
        · simp only [cube, Fintype.mem_piFinset, Finset.mem_Icc, unitVec, Pi.neg_apply]
          intro k; fin_cases k; simp
    · exact absurd (if_neg h) hb

end StationaryHarmonic.LSA
