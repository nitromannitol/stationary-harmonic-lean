import StationaryHarmonic.Elliptic.Defs
import StationaryHarmonic.Planarity.LevelSets
import StationaryHarmonic.Elliptic.Planar.MaxPrin
import StationaryHarmonic.Elliptic.Planar.Count
import StationaryHarmonic.Elliptic.Planar.Prob
import StationaryHarmonic.Elliptic.Planar.Config

/-!
# Section 5.1: Lemma 5.1

Paper: Section 5.1, Lemma 5.1 (`\label{l.planar}`): "Almost
surely, the following holds for every `t > 0`. Let `B ⊆ {|h| ≤ t}` be finite and connected, and let
`U₁, U₂, U₃ ⊆ {|h| ≤ t} ∖ B` be disjoint, finite and connected, each adjacent to `B`. Then some `U_i`
is not adjacent to both `{h > t}` and `{h < -t}`."

Its proof has two steps. Step 1 (deterministic): "for every `t > 0` and `n ≥ 1`, the square `Q_n`
contains at most `16n` disjoint such families, where the sites of `{h > t}` and `{h < -t}` adjacent
to each `U_i` also lie in `Q_n`. … Euler's formula for planar graphs gives `9m ≤ 2(4m + 8n)`, that
is, `m ≤ 16n`." Step 2 (stationarity): "if the lemma fails, then there are `t > 0` and `ℓ ≥ 1` such
that `Q_ℓ` contains such a family with some probability `p > 0`. For `n ≥ ℓ`, the square `Q_n`
contains at least `(n/3ℓ)²` disjoint translates of `Q_ℓ`. By stationarity, the expected number of
disjoint such families in `Q_n` is therefore at least `p(n/3ℓ)²`, which exceeds `16n` for large
`n`."

Here `h : Ω → ℤ² → ℝ` is a random function on `(Ω, P)`, stationary (`hstat`) and almost surely
`c`-harmonic for conductances `c` with `λ⁻¹ ≤ c ≤ λ` (`hch`), as in Theorem 1.5(a). The cited Euler
bound is `Planarity.planar_bipartite_bound` (Diestel, Theorem 4.2.9, for the graph obtained by contracting
disjoint connected sets of sites of `ℤ²`). A family in a square is `FamilyIn`; `familySet` is the
union of its sets. The maximum principle is `comps_infinite` (`Elliptic/Planar/MaxPrin.lean`).

| Lean | Paper |
| --- | --- |
| `lemma_5_1_step_1` | Step 1: at most `16n` disjoint families in `Q_n` |
| `lemma_5_1_step_2` | Step 2: `Q_ℓ` contains a family with probability `0` |
| `lemma_5_1` | **Lemma 5.1** |
-/

noncomputable section

open Finset MeasureTheory

namespace StationaryHarmonic.Elliptic

open StationaryHarmonic.Homogenization StationaryHarmonic.Lattice StationaryHarmonic.Planarity
  StationaryHarmonic.Planarity.LevelSetsAux StationaryHarmonic.Elliptic.PlanarAux

/-- **Step 1 of the proof of Lemma 5.1.** For positive conductances, a `c`-harmonic `h`, `t > 0`
and `n ≥ 1`, the square `Q_n` contains at most `16n` disjoint families `B, U₁, U₂, U₃` as in
Lemma 5.1, where the sites of `{h > t}` and `{h < -t}` adjacent to each `U_i` also lie in `Q_n`. -/
theorem lemma_5_1_step_1 (c : Pt 2 → Fin 2 → ℝ) (hc : ∀ x j, 0 < c x j) (h : Pt 2 → ℝ)
    (hh : CHarmonic c h) (t : ℝ) (ht : 0 < t) (n : ℕ) (hn : 1 ≤ n) {ι : Type*} [Fintype ι]
    (B : ι → Finset (Pt 2)) (U : ι → Fin 3 → Finset (Pt 2))
    (hF : ∀ a, FamilyIn h t (cube 2 n) (B a) (U a))
    (hdisj : Pairwise fun a b => Disjoint (familySet (B a) (U a)) (familySet (B b) (U b))) :
    Fintype.card ι ≤ 16 * n :=
  card_families_le h t ht (comps_infinite c hc h hh t) n hn B U hF hdisj

/-- **Step 2 of the proof of Lemma 5.1.** For every `t > 0` and `ℓ ≥ 1`, the square `Q_ℓ`
contains a family as in Lemma 5.1 with probability `0`. -/
theorem lemma_5_1_step_2 {Λ : ℝ} (hΛ : 1 ≤ Λ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (c : Ω → Pt 2 → Fin 2 → ℝ) (h : Ω → Pt 2 → ℝ)
    (hmeas : ∀ x, Measurable fun ω => h ω x)
    (hstat : ∀ y : Pt 2, P.map (fun ω x => h ω (x + y)) = P.map h)
    (hch : ∀ᵐ ω ∂P, CondBounds Λ (c ω) ∧ CHarmonic (c ω) (h ω)) (t : ℝ) (ht : 0 < t) (ℓ : ℕ)
    (hℓ : 1 ≤ ℓ) :
    P {ω | ∃ (B : Finset (Pt 2)) (U : Fin 3 → Finset (Pt 2)), FamilyIn (h ω) t (cube 2 ℓ) B U} =
      0 := by
  have hb : ∀ᵐ ω ∂P, FamilyBound (h ω) t := by
    filter_upwards [hch] with ω hω
    intro n hn ι _ B U hF hdisj
    exact lemma_5_1_step_1 (c ω) (fun x j => lt_of_lt_of_le (inv_pos.2 (by linarith))
      (hω.1 x j).1) (h ω) hω.2 t ht n hn B U hF hdisj
  rw [← prob_cube_shift P h hmeas hstat t ℓ 0]
  exact prob_sqConfig_eq_zero P h hmeas hstat t hb (2 * ℓ + 1) (by omega)

/-- **Lemma 5.1.** Almost surely, the following holds for every `t > 0`. Let `B ⊆ {|h| ≤ t}` be
finite and connected, and let `U₁, U₂, U₃ ⊆ {|h| ≤ t} ∖ B` be disjoint, finite and connected, each
adjacent to `B`. Then some `U_i` is not adjacent to both `{h > t}` and `{h < -t}`. -/
theorem lemma_5_1 {Λ : ℝ} (hΛ : 1 ≤ Λ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (c : Ω → Pt 2 → Fin 2 → ℝ) (h : Ω → Pt 2 → ℝ)
    (hmeas : ∀ x, Measurable fun ω => h ω x)
    (hstat : ∀ y : Pt 2, P.map (fun ω x => h ω (x + y)) = P.map h)
    (hch : ∀ᵐ ω ∂P, CondBounds Λ (c ω) ∧ CHarmonic (c ω) (h ω)) :
    ∀ᵐ ω ∂P, NoTwoSidedTriple (h ω) := by
  -- for rational `t > 0`, every `ℓ` and every translation, the event has probability `0`
  have hzero : ∀ (r : ℚ) (ℓ : ℕ) (z : Pt 2), 0 < (r : ℝ) → 1 ≤ ℓ →
      P {ω | SqConfig (h ω) r (2 * ℓ + 1) z} = 0 := by
    intro r ℓ z hr hℓ
    rw [prob_cube_shift P h hmeas hstat r ℓ z]
    exact lemma_5_1_step_2 hΛ P c h hmeas hstat hch r hr ℓ hℓ
  -- a family in a square `z + {1, …, ℓ}²` is one in the larger square `z + {1, …, 2ℓ + 1}²`
  have hbig : ∀ (r : ℚ) (ℓ : ℕ) (z : Pt 2) (f : Pt 2 → ℝ), SqConfig f r ℓ z →
      SqConfig f r (2 * (ℓ + 1) + 1) z := by
    intro r ℓ z f hS
    obtain ⟨B, U, hF⟩ := hS
    refine ⟨B, U, familyIn_mono (fun x hx => ?_) hF⟩
    simp only [sqBox, Fintype.mem_piFinset, Finset.mem_Icc] at hx ⊢
    intro i
    have := hx i
    push_cast
    omega
  -- the union over `t`, `ℓ` and translations
  have hae : ∀ᵐ ω ∂P, ∀ (r : ℚ) (ℓ : ℕ) (z : Pt 2), 0 < (r : ℝ) →
      ¬ SqConfig (h ω) r (2 * (ℓ + 1) + 1) z := by
    refine ae_all_iff.2 fun r => ae_all_iff.2 fun ℓ => ae_all_iff.2 fun z => ?_
    by_cases hr : 0 < (r : ℝ)
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hzero r (ℓ + 1) z hr (by omega))] with ω hω _
      exact hω
    · exact Filter.Eventually.of_forall fun _ h' => absurd h' hr
  -- a failure of the lemma at a real level gives a family at a rational level slightly above it
  filter_upwards [hae] with ω hω
  by_contra hno
  obtain ⟨r, hr, ℓ, z, hS⟩ := sqConfig_of_not (h ω) hno
  exact hω r ℓ z hr (hbig r ℓ z _ hS)

end StationaryHarmonic.Elliptic
