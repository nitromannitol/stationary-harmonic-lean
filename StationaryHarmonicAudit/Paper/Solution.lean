import StationaryHarmonic.Homogenization
import StationaryHarmonic.Lattice
import StationaryHarmonic.Planarity
import StationaryHarmonic.Elliptic
import StationaryHarmonic.Lattice.PlanarReduction
import StationaryHarmonic.Lattice.PlanarMultigraph

/-!
# Solution

The statements of `Challenge.lean`, proved by applying the library theorems: Theorems 1.1–1.3 and
Corollary 1.4 from `StationaryHarmonic.Lattice` (Sections 1–4 of the paper), Theorems 1.5(a), 1.5(b)
and 1.6 from `StationaryHarmonic.Elliptic` (Section 5), and the extensions from
`StationaryHarmonic.Lattice.theorem_1_5_planar_embedded`,
`StationaryHarmonic.Lattice.theorem_1_5_planar_multigraph`,
`StationaryHarmonic.Lattice.theorem_1_5_planar_multigraph_total`,
`StationaryHarmonic.Lattice.theorem_1_5_fails_nonplanar`,
`StationaryHarmonic.Homogenization.symbol_criterion`, `theorem_1_1_laplacian_powers`,
`theorem_1_2_laplacian_powers` (with `exists_dir_of_allEdgesIn`), `theorem_1_5_deterministic` and
`theorem_1_5_independent`.
-/

open MeasureTheory

namespace StationaryHarmonicAudit.Paper

open StationaryHarmonic StationaryHarmonic.LSA StationaryHarmonic.Homogenization StationaryHarmonic.Lattice

/-- Theorem 1.1. -/
theorem theorem_1_1 {d : ℕ} (hd : 1 ≤ d) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (h : Ω → Pt d → ℝ) (hmeas : ∀ x, Measurable fun ω => h ω x)
    (hstat : ∀ y : Pt d, P.map (fun ω x => h ω (x + y)) = P.map h)
    (hharm : ∀ᵐ ω ∂P, ∀ x, discreteLaplacian (h ω) x = 0) :
    ∀ᵐ ω ∂P, ∀ x, h ω x = h ω 0 :=
  StationaryHarmonic.Lattice.theorem_1_1 hd P h hmeas hstat hharm

/-- Theorem 1.2. -/
theorem theorem_1_2 {d : ℕ} (hd : 1 ≤ d) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ b : ℝ, 0 < b ∧ ∀ p : ℝ, 0 < p → p ≤ 1 →
      ∃ κ : ℝ, 0 < κ ∧ ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
        ∀ u : Pt d → ℝ, (∀ x, discreteLaplacian u x = 0) →
          AtLeastFraction (allEdgesIn (cube d ⌊ρ * N⌋₊)) (fun e => SignPair u e.2 e.1) p →
          AtLeastFraction (cube d ⌊3 * N⌋₊) (fun x => Real.exp (b * p * N) < |u x|) κ :=
  StationaryHarmonic.Lattice.theorem_1_2 hd

/-- Theorem 1.3. -/
theorem theorem_1_3 {d : ℕ} (hd : 1 ≤ d) {ι : Type} [Fintype ι] (G : Network d ι)
    (hG : G.Connected) (o : Pt d × ι) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ b : ℝ, 0 < b ∧ ∀ p : ℝ, 0 < p → p ≤ 1 →
      ∃ κ : ℝ, 0 < κ ∧ ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
        ∀ u : Pt d × ι → ℝ, (∀ v, G.normLap u v = 0) →
          AtLeastFraction (allEdgesIn (cube d ⌊ρ * N⌋₊))
            (fun e => SignPair (fun x => u (o.1 + x, o.2)) e.2 e.1) p →
          AtLeastFraction (cube d ⌊3 * N⌋₊) (fun x => Real.exp (b * p * N) < |u (o.1 + x, o.2)|)
            κ :=
  StationaryHarmonic.Lattice.theorem_1_3 hd G hG o

/-- Corollary 1.4. -/
theorem corollary_1_4 {d : ℕ} (hd : 1 ≤ d) {ι : Type} [Fintype ι] [Nonempty ι] (G : Network d ι)
    (hG : G.Connected)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → Pt d × ι → ℝ) (hmeas : ∀ v, Measurable fun ω => h ω v)
    (hstat : ∀ a : Pt d, P.map (fun ω v => h ω (v.1 + a, v.2)) = P.map h)
    (hharm : ∀ᵐ ω ∂P, ∀ v, G.normLap (h ω) v = 0) :
    ∀ᵐ ω ∂P, ∀ v w, h ω v = h ω w :=
  StationaryHarmonic.Lattice.corollary_1_4 hd G hG P h hmeas hstat hharm

/-- Theorem 1.5(a). -/
theorem theorem_1_5_a {Λ : ℝ} (hΛ : 1 ≤ Λ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (c : Ω → Pt 2 → Fin 2 → ℝ) (hcm : ∀ x j, Measurable fun ω => c ω x j)
    (h : Ω → Pt 2 → ℝ) (hmeas : ∀ x, Measurable fun ω => h ω x)
    (hstat : ∀ y : Pt 2, P.map (fun ω x => h ω (x + y)) = P.map h)
    (hch : ∀ᵐ ω ∂P, CondBounds Λ (c ω) ∧ CHarmonic (c ω) (h ω)) :
    ∀ᵐ ω ∂P, ∀ x, h ω x = h ω 0 :=
  StationaryHarmonic.Elliptic.theorem_1_5_a hΛ P c hcm h hmeas hstat hch

/-- Theorem 1.6. -/
theorem theorem_1_6 {d : ℕ} (hd : 3 ≤ d) {Λ : ℝ} (hΛ : 1 < Λ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (c : Ω → Pt d → Fin d → ℝ) (h : Ω → Pt d → ℝ),
      (∀ x j, Measurable fun ω => c ω x j) ∧ (∀ x, Measurable fun ω => h ω x) ∧
      (∀ z : Pt d, P.map (fun ω => (shiftC z (c ω), shiftF z (h ω))) =
        P.map (fun ω => (c ω, h ω))) ∧
      (∀ ω x j, Λ⁻¹ < c ω x j ∧ c ω x j < Λ) ∧ (∀ᵐ ω ∂P, CHarmonic (c ω) (h ω)) ∧
      ∀ᵐ ω ∂P, ∃ x, h ω x ≠ h ω 0 :=
  StationaryHarmonic.Elliptic.theorem_1_6 hd hΛ

/-- Theorem 1.5(b), first example: the lower bound
on the conductances cannot be removed. There are random conductances `0 < c ≤ 1` and a random
function `h` on `ℤ²`, jointly stationary, with `h` almost surely `c`-harmonic and not constant. -/
theorem theorem_1_5_b_le_one :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (c : Ω → Pt 2 → Fin 2 → ℝ) (h : Ω → Pt 2 → ℝ),
      (∀ x j, Measurable fun ω => c ω x j) ∧ (∀ x, Measurable fun ω => h ω x) ∧
      (∀ z : Pt 2, P.map (fun ω => (shiftC z (c ω), shiftF z (h ω))) =
        P.map (fun ω => (c ω, h ω))) ∧
      (∀ ω x j, 0 < c ω x j ∧ c ω x j ≤ 1) ∧ (∀ᵐ ω ∂P, CHarmonic (c ω) (h ω)) ∧
      ∀ᵐ ω ∂P, ∃ x, h ω x ≠ h ω 0 :=
  StationaryHarmonic.Elliptic.theorem_1_5_b_le_one

/-- Theorem 1.5(b), second example: the upper
bound on the conductances cannot be removed. There are random conductances `c ≥ 1` and a random
function `h` on `ℤ²` with values in `(-1/2, 1/2)`, jointly stationary, with `h` almost surely
`c`-harmonic and not constant. -/
theorem theorem_1_5_b_one_le :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (c : Ω → Pt 2 → Fin 2 → ℝ) (h : Ω → Pt 2 → ℝ),
      (∀ x j, Measurable fun ω => c ω x j) ∧ (∀ x, Measurable fun ω => h ω x) ∧
      (∀ z : Pt 2, P.map (fun ω => (shiftC z (c ω), shiftF z (h ω))) =
        P.map (fun ω => (c ω, h ω))) ∧
      (∀ ω x j, 1 ≤ c ω x j) ∧ (∀ ω x, |h ω x| < 1 / 2) ∧
      (∀ᵐ ω ∂P, CHarmonic (c ω) (h ω)) ∧ ∀ᵐ ω ∂P, ∃ x, h ω x ≠ h ω 0 :=
  StationaryHarmonic.Elliptic.theorem_1_5_b_one_le

theorem theorem_1_5_planar {V : Type} (G : SimpleGraph V) [hlf : G.LocallyFinite]
    (hconn : G.Connected) (τ : Pt 2 → V → V) (hτ : IsPeriodicAction G τ)
    (hpl : Nonempty (PeriodicPlaneEmbedding G τ))
    {Λ : ℝ} (hΛ : 1 ≤ Λ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (c : Ω → V → V → ℝ) (hcm : ∀ v w, Measurable fun ω => c ω v w)
    (h : Ω → V → ℝ) (hmeas : ∀ v, Measurable fun ω => h ω v)
    (hstat : ∀ z : Pt 2, P.map (fun ω v => h ω (τ z v)) = P.map h)
    (hch : ∀ᵐ ω ∂P, GraphCondBounds G Λ (c ω) ∧ GraphHarmonic G (c ω) (h ω)) :
    ∀ᵐ ω ∂P, ∀ v w, h ω v = h ω w :=
  StationaryHarmonic.Lattice.theorem_1_5_planar_embedded G hconn τ hτ hpl hΛ P c hcm h hmeas hstat hch

/-- Extension: Theorem 1.5 holds on every connected, locally finite planar multigraph (loops and
multiple edges allowed, a conductance in `[Λ⁻¹, Λ]` on each edge) that is invariant under a lattice
of translations isomorphic to `ℤ²`, with finitely many vertex orbits. -/
theorem theorem_1_5_planar_multigraph {V : Type} {E : Type*} (M : Multigraph V E)
    (hlf : M.LocallyFinite) (hconn : M.graph.Connected) (τ : Pt 2 → V → V) (σ : Pt 2 → E → E)
    (hfin : ∃ F : Finset V, ∀ v, ∃ z, ∃ f ∈ F, v = τ z f)
    (hpl : Nonempty (M.PeriodicPlaneEmbedding τ σ))
    {Λ : ℝ} (hΛ : 1 ≤ Λ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (c : Ω → E → ℝ) (hcm : ∀ e, Measurable fun ω => c ω e)
    (h : Ω → V → ℝ) (hmeas : ∀ v, Measurable fun ω => h ω v)
    (hstat : ∀ z : Pt 2, P.map (fun ω v => h ω (τ z v)) = P.map h)
    (hch : ∀ᵐ ω ∂P, (∀ e, Λ⁻¹ ≤ c ω e ∧ c ω e ≤ Λ) ∧ M.Harmonic (c ω) (h ω)) :
    ∀ᵐ ω ∂P, ∀ v w, h ω v = h ω w :=
  StationaryHarmonic.Lattice.theorem_1_5_planar_multigraph M hlf hconn τ σ hfin hpl hΛ P c hcm h
    hmeas hstat hch

/-- Extension: Theorem 1.5 holds on every connected, locally finite planar multigraph (loops and
multiple edges allowed) that is invariant under a lattice of translations isomorphic to `ℤ²`, with
finitely many vertex orbits, when the total conductance `a(v, w)` of the edges between any two
distinct vertices joined by an edge lies in `[Λ⁻¹, Λ]`; no condition on a single edge. -/
theorem theorem_1_5_planar_multigraph_total {V : Type} {E : Type*} (M : Multigraph V E)
    (hlf : M.LocallyFinite) (hconn : M.graph.Connected) (τ : Pt 2 → V → V) (σ : Pt 2 → E → E)
    (hfin : ∃ F : Finset V, ∀ v, ∃ z, ∃ f ∈ F, v = τ z f)
    (hpl : Nonempty (M.PeriodicPlaneEmbedding τ σ))
    {Λ : ℝ} (hΛ : 1 ≤ Λ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (c : Ω → E → ℝ) (hcm : ∀ e, Measurable fun ω => c ω e)
    (h : Ω → V → ℝ) (hmeas : ∀ v, Measurable fun ω => h ω v)
    (hstat : ∀ z : Pt 2, P.map (fun ω v => h ω (τ z v)) = P.map h)
    (hch : ∀ᵐ ω ∂P, (∀ v w, v ≠ w → (∃ e, s(M.src e, M.tgt e) = s(v, w)) →
        Λ⁻¹ ≤ M.totalCond (c ω) v w ∧ M.totalCond (c ω) v w ≤ Λ) ∧ M.Harmonic (c ω) (h ω)) :
    ∀ᵐ ω ∂P, ∀ v w, h ω v = h ω w :=
  StationaryHarmonic.Lattice.theorem_1_5_planar_multigraph_total M hlf hconn τ σ hfin hpl hΛ P c hcm
    h hmeas hstat hch

/-- Extension: Theorem 1.5 fails on every nonplanar Cayley graph of `ℤ²` with a finite generating
set, for some `λ`. -/
theorem theorem_1_5_fails_nonplanar (S : Finset (Pt 2))
    (hgen : AddSubgroup.closure (S : Set (Pt 2)) = ⊤) (hnp : ¬ Planar (cayleyGraph S)) :
    ∃ Λ : ℝ, 1 < Λ ∧ ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (c : Ω → Pt 2 → Pt 2 → ℝ) (h : Ω → Pt 2 → ℝ),
      (∀ x y, Measurable fun ω => c ω x y) ∧ (∀ x, Measurable fun ω => h ω x) ∧
      (∀ z : Pt 2, P.map (fun ω => ((fun x y => c ω (x + z) (y + z)), shiftF z (h ω))) =
        P.map (fun ω => (c ω, h ω))) ∧
      (∀ ω, GraphCondBounds (cayleyGraph S) Λ (c ω)) ∧
      (∀ᵐ ω ∂P, CayleyHarmonic S (c ω) (h ω)) ∧ ∀ᵐ ω ∂P, ∃ x, h ω x ≠ h ω 0 :=
  StationaryHarmonic.Lattice.theorem_1_5_fails_nonplanar S hgen hnp

/-- Extension: every stationary solution of `Sh = 0` is constant iff the symbol of `S` has no zero
on the unit torus other than `(1, …, 1)`. -/
theorem symbol_criterion {d : ℕ} (hd : 1 ≤ d) (S : Op d) :
    (∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (h : Ω → Pt d → ℝ), (∀ x, Measurable fun ω => h ω x) →
        (∀ y : Pt d, P.map (fun ω x => h ω (x + y)) = P.map h) →
        (∀ᵐ ω ∂P, ∀ x, S.apply (h ω) x = 0) → ∀ᵐ ω ∂P, ∀ x, h ω x = h ω 0) ↔
      ∀ θ : Fin d → ℝ, S.csymbol θ = 0 → ∀ j, Complex.exp ((θ j : ℂ) * Complex.I) = 1 :=
  StationaryHarmonic.Homogenization.symbol_criterion hd S

/-- Extension: Theorem 1.1 for powers of the Laplacian. -/
theorem theorem_1_1_laplacian_powers {d : ℕ} (hd : 1 ≤ d) (s : ℕ) (hs : 1 ≤ s) {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Pt d → ℝ)
    (hmeas : ∀ x, Measurable fun ω => h ω x)
    (hstat : ∀ y : Pt d, P.map (fun ω x => h ω (x + y)) = P.map h)
    (hharm : ∀ᵐ ω ∂P, ∀ x, (discreteLaplacian)^[s] (h ω) x = 0) :
    ∀ᵐ ω ∂P, ∀ x, h ω x = h ω 0 :=
  StationaryHarmonic.Homogenization.theorem_1_1_laplacian_powers hd s hs P h hmeas hstat hharm

/-- Extension: Theorem 1.2 for powers of the Laplacian (`ρ`, `b` and `κ` do not depend on `s`). -/
theorem theorem_1_2_laplacian_powers {d : ℕ} (hd : 1 ≤ d) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ b : ℝ, 0 < b ∧ ∀ p : ℝ, 0 < p → p ≤ 1 →
      ∃ κ : ℝ, 0 < κ ∧ ∀ s : ℕ, 1 ≤ s → ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
        ∀ u : Pt d → ℝ, (∀ x, (discreteLaplacian)^[s] u x = 0) →
          AtLeastFraction (allEdgesIn (cube d ⌊ρ * N⌋₊)) (fun e => SignPair u e.2 e.1) p →
          AtLeastFraction (cube d ⌊3 * N⌋₊) (fun x => Real.exp (b * p * N) < |u x|) κ := by
  obtain ⟨ρ, hρ, b, hb, H⟩ := StationaryHarmonic.Homogenization.theorem_1_2_laplacian_powers hd
  refine ⟨ρ, hρ, b, hb, fun p hp hp1 => ?_⟩
  obtain ⟨κ, hκ, H'⟩ := H p hp hp1
  refine ⟨κ, hκ, fun s hs => ?_⟩
  obtain ⟨N₀, HN⟩ := H' s hs
  refine ⟨N₀, fun N hN u hu hfrac => ?_⟩
  obtain ⟨j, hj⟩ := StationaryHarmonic.Homogenization.exists_dir_of_allEdgesIn hd hfrac
  exact HN N hN u hu j hj

/-- Extension: Theorem 1.5 in every dimension for positive deterministic conductances, not
necessarily periodic. -/
theorem theorem_1_5_deterministic {d : ℕ} (hd : 1 ≤ d) (c : Pt d → Fin d → ℝ)
    (hc : ∀ x j, 0 < c x j) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (h : Ω → Pt d → ℝ) (hmeas : ∀ x, Measurable fun ω => h ω x)
    (hstat : ∀ y : Pt d, P.map (fun ω x => h ω (x + y)) = P.map h)
    (hharm : ∀ᵐ ω ∂P, CHarmonic c (h ω)) :
    ∀ᵐ ω ∂P, ∀ x, h ω x = h ω 0 :=
  StationaryHarmonic.Homogenization.theorem_1_5_deterministic hd c hc P h hmeas hstat hharm

/-- Extension: Theorem 1.5 in every dimension for positive random conductances independent of
`h`. -/
theorem theorem_1_5_independent {d : ℕ} (hd : 1 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (c : Ω → Pt d → Fin d → ℝ)
    (hcm : ∀ x j, Measurable fun ω => c ω x j) (hc : ∀ ω x j, 0 < c ω x j) (h : Ω → Pt d → ℝ)
    (hmeas : ∀ x, Measurable fun ω => h ω x) (hindep : ProbabilityTheory.IndepFun c h P)
    (hstat : ∀ y : Pt d, P.map (fun ω x => h ω (x + y)) = P.map h)
    (hharm : ∀ᵐ ω ∂P, CHarmonic (c ω) (h ω)) :
    ∀ᵐ ω ∂P, ∀ x, h ω x = h ω 0 :=
  StationaryHarmonic.Homogenization.theorem_1_5_independent hd P c hcm hc h hmeas hindep hstat hharm

end StationaryHarmonicAudit.Paper
