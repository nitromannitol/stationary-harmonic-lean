import StationaryHarmonic.Lattice.Defs
import StationaryHarmonic.Homogenization.Analyticity

/-!
# Appendix A: large-scale analyticity (Lemma A.1, (A.1))

Paper: Appendix A: Lemma A.1 and its sketch ((A.1), the
interior estimates of BDCKY, Proposition 12, and Delmotte, Proposition 5.3).

Lemma A.1 is Homogenization's `lemma_2_1` and (A.1) is Homogenization's `eq_2_2` (with the
interior estimates `Homogenization.eq_2_1`, `Homogenization.bdcky_prop_12`, `Homogenization.delmotte_5_3`); they are restated here under
the numbers of the paper.

| Lean | Paper |
| --- | --- |
| `eq_A_1` | (A.1) (= `Homogenization.eq_2_2`) |
| `lemma_A_1` | **Lemma A.1** (= `Homogenization.lemma_2_1`) |
-/

noncomputable section

open Finset

namespace StationaryHarmonic.Lattice

open StationaryHarmonic.LSA (discreteLaplacian iterDiff)

variable {d : ℕ}

/-- (A.1): for `|ν| = s` with `1 ≤ s ≤ c₀ R` and `u` harmonic in `Q_{3R}`,
`‖D^ν u‖_{L^∞(Q_R)} ≤ C R^{-d/2} ‖D^ν u‖_{L²(Q_{2R})} ≤ (Cs/R)^s ‖u‖_{L̲²(Q_{3R})}`. -/
theorem eq_A_1 (hd : 1 ≤ d) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ C₁ : ℝ, 0 < C₁ ∧ ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ (R : ℝ) (f : Pt d → ℝ),
      (∀ x ∈ cube d ⌊3 * R⌋₊, discreteLaplacian f x = 0) → ∀ ν : Fin d → ℕ, 1 ≤ ∑ i, ν i →
      ((∑ i, ν i : ℕ) : ℝ) ≤ c₀ * R →
      (∀ x ∈ cube d ⌊R⌋₊, |iterDiff ν f x| ≤
          C₁ * R ^ (-(d : ℝ) / 2) * l2Norm (cube d ⌊2 * R⌋₊) (iterDiff ν f)) ∧
        C₁ * R ^ (-(d : ℝ) / 2) * l2Norm (cube d ⌊2 * R⌋₊) (iterDiff ν f) ≤
          (C₂ * ((∑ i, ν i : ℕ) : ℝ) / R) ^ (∑ i, ν i) * avgL2 (cube d ⌊3 * R⌋₊) f :=
  Homogenization.eq_2_2 hd

/-- **Lemma A.1.** For every `α ∈ (0, 1)` there are `c > 0` and `N₀` such that for `N ≥ N₀`,
integers `1 ≤ m ≤ cN` and `u` harmonic in `Q_{3N}`, there is a real polynomial `P` of total degree at
most `m` with `‖u - P‖_{L^∞(Q_{cN})} ≤ α^m ‖u‖_{L̲²(Q_{3N})}`. -/
theorem lemma_A_1 (hd : 1 ≤ d) :
    ∀ α : ℝ, 0 < α → α < 1 → ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
      ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ c * N → ∀ u : Pt d → ℝ,
        (∀ x ∈ cube d ⌊3 * N⌋₊, discreteLaplacian u x = 0) →
        ∃ P : MvPolynomial (Fin d) ℝ, P.totalDegree ≤ m ∧
          ∀ x ∈ cube d ⌊c * N⌋₊, |u x - evalZ P x| ≤ α ^ m * avgL2 (cube d ⌊3 * N⌋₊) u :=
  Homogenization.lemma_2_1 hd

end StationaryHarmonic.Lattice
