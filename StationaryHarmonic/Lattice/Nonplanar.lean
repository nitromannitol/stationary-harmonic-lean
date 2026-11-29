import StationaryHarmonic.Lattice.Theorem16
import StationaryHarmonic.Lattice.Nonplanar.Random

/-!
# Formalization, second extension: Theorem 1.5(a) fails on nonplanar Cayley graphs of `ℤ²`

Paper: Section 1.6 (`s.formalization`), second extension: "Conversely,
Theorem 1.5(a) fails, for some `λ`, on every nonplanar Cayley graph of `ℤ²` with a finite generating
set." The paper gives no proof. Up to a change of basis the only planar Cayley graphs of `ℤ²` are the
square and triangular lattices; on every other one there is a nonzero harmonic function supported
in a strip, and copies of strip solutions in two independent directions are glued along random
families of strips, with the conductances corrected as in Lemma 5.3 and Theorem 1.6.

`Cay(ℤ², S)` is `cayleyGraph S` (`x ∼ y` iff `x ≠ y` and `y - x = ±s`, `s ∈ S`), planarity is
`Planar` (a plane embedding, topological: `Lattice/Defs.lean`, adapted from `UCPlanar.PlaneEmbedding`), conductances `c x y` are symmetric with values in `[λ⁻¹, λ]` on the
edges (`GraphCondBounds`), and harmonicity is `CayleyHarmonic S`
(`Σ_{s} c(x, x + s)(h(x + s) - h(x)) = 0` over the steps `s = ±s' ≠ 0`, `s' ∈ S`). Failure of
Theorem 1.5 is witnessed by a jointly stationary pair `(c, h)` (in particular `h` is stationary) with
`h` almost surely harmonic and not constant.

| Lean | Paper |
| --- | --- |
| `theorem_1_5_fails_nonplanar` | **Section 1.6, second extension** |
-/

noncomputable section

open Finset MeasureTheory

namespace StationaryHarmonic.Lattice

/-- **Theorem 1.5(a) fails on nonplanar Cayley graphs of `ℤ²`.** For every finite generating set `S` of
`ℤ²` such that `Cay(ℤ², S)` is not planar, there are `λ > 1`, random symmetric conductances `c` on
the edges of `Cay(ℤ², S)` with values in `[λ⁻¹, λ]`, and a random function `h` on `ℤ²`, such that
`(c, h)` is jointly stationary and `h` is almost surely `c`-harmonic and not constant. -/
theorem theorem_1_5_fails_nonplanar (S : Finset (Pt 2))
    (hgen : AddSubgroup.closure (S : Set (Pt 2)) = ⊤) (hnp : ¬ Planar (cayleyGraph S)) :
    ∃ Λ : ℝ, 1 < Λ ∧ ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (c : Ω → Pt 2 → Pt 2 → ℝ) (h : Ω → Pt 2 → ℝ),
      (∀ x y, Measurable fun ω => c ω x y) ∧ (∀ x, Measurable fun ω => h ω x) ∧
      (∀ z : Pt 2, P.map (fun ω => ((fun x y => c ω (x + z) (y + z)), shiftF z (h ω))) =
        P.map (fun ω => (c ω, h ω))) ∧
      (∀ ω, GraphCondBounds (cayleyGraph S) Λ (c ω)) ∧
      (∀ᵐ ω ∂P, CayleyHarmonic S (c ω) (h ω)) ∧ ∀ᵐ ω ∂P, ∃ x, h ω x ≠ h ω 0 := by
  obtain ⟨n₀, n₁, hp₀, hp₁, hdet, hg₀, hg₁⟩ := NonplanarAux.classify S hgen hnp
  obtain ⟨sd₀⟩ := NonplanarAux.stripData_exists S hgen n₀ n₁ hp₀ hdet hg₀
  obtain ⟨sd₁⟩ := NonplanarAux.stripData_exists S hgen n₁ n₀ hp₁
    (by rw [NonplanarAux.det2_comm]; exact neg_ne_zero.2 hdet) hg₁
  exact NonplanarAux.construction S n₀ n₁ sd₀ sd₁

end StationaryHarmonic.Lattice
