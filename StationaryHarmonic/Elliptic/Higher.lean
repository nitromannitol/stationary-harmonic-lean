import StationaryHarmonic.Elliptic.Defs
import StationaryHarmonic.Planarity.Higher

/-!
# Section 5.3: Lemma 5.3 and Theorem 1.6 (dimensions three and higher)

Paper: Section 5.3 (`s.higher`): Lemma 5.3 (the correction lemma, `l.correction`) with (5.1)
(`e.growth`) and Steps 1–2; the proof of Theorem 1.6 (`t.counter`) with the plane functions (5.2)
(`e.planefns`), the construction (a)–(c) with (5.3) (`e.hdef`), and Steps 1–3 with (5.4)
(`e.separation`). Figures 4 and 5 are not formalized.

This section is formalized in `Planarity/Higher.lean` (from `Lattice/Correction.lean`,
`Lattice/Levels.lean` and `Lattice/Theorem16.lean`), where the displays (5.1)–(5.4) are numbered
(5.2)–(5.5). This file restates the Planarity statements under the numbers of the paper (`eq_5_2`,
`eq_5_3`, `eq_5_4` are `Planarity.eq_5_3`, `Planarity.eq_5_4`,
`Planarity.eq_5_5`), each proved by the Planarity statement. Dictionary: the paper's `β` is the Lean `K`;
`3 + 2√2` is `mu`; Lean indices `0, 1, 2` stand for the paper's `1, 2, 3`, and `x_{i+1} + x_{i+2}` is
`uLin i x`; the residues `(U_k)_{k ≥ 0}` are a point of `OmegaU` with law `PU`; "marked in round `k`"
is `Marked U k`; the last round in which `x` is marked is `level U x`; `▱x` is `piece U x`; `ℓ_j` is
`ellMin U x j`; `h` is `hLev K U`; `𝒩(x)` is `starY x`; `p(x)` is `parent dir h x`; `J` is
`corrJ dir h` and the conductances are `corrCond dir h`.

| Lean | Paper |
| --- | --- |
| `lemma_5_3_step_1` | Lemma 5.3, Step 1 |
| `lemma_5_3_step_2` | Lemma 5.3, Step 2 |
| `lemma_5_3` | **Lemma 5.3**; (5.1) is its hypothesis |
| `eq_5_2` | (5.2): the plane functions are harmonic |
| `theorem_1_6_item_a` | (a): marks in round `0`, finitely many rounds almost surely (Borel–Cantelli) |
| `eq_5_3` | (c), (5.3): the formula for `h` |
| `theorem_1_6_stationary` | `h` is stationary |
| `theorem_1_6_step_1` | Step 1, with (5.4) |
| `eq_5_4` | (5.4) |
| `theorem_1_6_step_2` | Step 2 |
| `theorem_1_6_step_3` | Step 3: (5.1) holds with `ε = 12/β` |
| `theorem_1_6_three` | Step 3, conclusion (`d = 3`, Lemma 5.3) |
| `theorem_1_6` | **Theorem 1.6** |
-/

noncomputable section

open Finset MeasureTheory

namespace StationaryHarmonic.Elliptic

open StationaryHarmonic.Homogenization StationaryHarmonic.Lattice

open StationaryHarmonic.LSA (discreteLaplacian)

/-- **Lemma 5.3, Step 1.** Under (5.1), the current `J = corrJ dir h` satisfies, for every `x`,
`J(x) = -6Δh(x) + Σ_{p(y)=x} J(y)` (the children `y` of `x` are among its six neighbours) and
`|J(x)| ≤ ε|h(p(x))|/(10√2 - 14)`. -/
theorem lemma_5_3_step_1 {ε : ℝ} (hε : 0 < ε) (dir : Fin 6 → Pt 3) (hdir : ValidDirs dir)
    (h : Pt 3 → ℝ) (h1 : ∀ x, 1 ≤ |h x|)
    (h52 : ∀ x, mu * |h x| ≤ |h (parent dir h x)| ∧
      6 * |discreteLaplacian h x| ≤ ε * |h (parent dir h x)|) (x : Pt 3) :
    corrJ dir h x = -(6 * discreteLaplacian h x) +
        (∑ i : Fin 6, if parent dir h (x + dir i) = x then corrJ dir h (x + dir i) else 0) ∧
      |corrJ dir h x| ≤ ε * |h (parent dir h x)| / (10 * Real.sqrt 2 - 14) :=
  Planarity.lemma_5_3_step_1 hε dir hdir h h1 h52 x

/-- **Lemma 5.3, Step 2.** The conductances `a(x, p(x)) = 1 + J(x)/(h(p(x)) - h(x))` on the edges
from sites to their parents, and `1` on every other edge, satisfy `|a - 1| ≤ 9ε`, and `h` is
`a`-harmonic. -/
theorem lemma_5_3_step_2 {ε : ℝ} (hε : 0 < ε) (dir : Fin 6 → Pt 3) (hdir : ValidDirs dir)
    (h : Pt 3 → ℝ) (h1 : ∀ x, 1 ≤ |h x|)
    (h52 : ∀ x, mu * |h x| ≤ |h (parent dir h x)| ∧
      6 * |discreteLaplacian h x| ≤ ε * |h (parent dir h x)|) :
    (∀ x j, |corrCond dir h x j - 1| ≤ 9 * ε) ∧ CHarmonic (corrCond dir h) h :=
  Planarity.lemma_5_3_step_2 hε dir hdir h h1 h52

/-- **Lemma 5.3.** Let `0 < ε < 1/9`, and let `h : ℤ³ → ℝ` satisfy `|h| ≥ 1`. For every `x`, let
`p(x)` be a neighbour of `x` at which `|h|` is largest, with ties broken by a fixed order `dir` of the
six directions, and suppose (5.1): `|h(p(x))| ≥ (3 + 2√2)|h(x)|` and `6|Δh(x)| ≤ ε|h(p(x))|` for every
`x`. Then `h` is `a`-harmonic for some conductances `a` with `|a - 1| ≤ 9ε`. These are given by an
explicit (measurable) formula `Φ` in `h`, and replacing `h` by `h(· + z)` replaces `a(x, y)` by
`a(x + z, y + z)`. -/
theorem lemma_5_3 {ε : ℝ} (hε : 0 < ε) (hε9 : ε < 1 / 9) (dir : Fin 6 → Pt 3)
    (hdir : ValidDirs dir) :
    ∃ Φ : (Pt 3 → ℝ) → (Pt 3 → Fin 3 → ℝ), Measurable Φ ∧
      ∀ h : Pt 3 → ℝ, (∀ x, 1 ≤ |h x|) →
        (∀ x, mu * |h x| ≤ |h (parent dir h x)| ∧
          6 * |discreteLaplacian h x| ≤ ε * |h (parent dir h x)|) →
        (∀ x j, |Φ h x j - 1| ≤ 9 * ε) ∧ CHarmonic (Φ h) h ∧
          ∀ z : Pt 3, Φ (shiftF z h) = shiftC z (Φ h) :=
  Planarity.lemma_5_3 hε hε9 dir hdir

/-- (5.2): for `i ∈ {1, 2, 3}` and `s ∈ ℤ`, the function
`x ↦ (-1)^{x_{i+1}} (3 + 2√2)^{x_i} 1{x_{i+1} + x_{i+2} = s}` is harmonic. -/
theorem eq_5_2 (i : Fin 3) (s : ℤ) (x : Pt 3) :
    discreteLaplacian (fun y : Pt 3 => if uLin i y = s then
      (-1 : ℝ) ^ (y (i + 1)) * (3 + 2 * Real.sqrt 2) ^ (y i) else 0) x = 0 :=
  Planarity.eq_5_3 i s x

/-- (a): in round `0` every site is marked, and almost surely every site is marked in only finitely
many rounds (a site is marked in round `k` with probability `2^{-k}`; Borel–Cantelli). -/
theorem theorem_1_6_item_a :
    (∀ (U : OmegaU) (x : Pt 3), Marked U 0 x) ∧
      (∀ (k : ℕ) (x : Pt 3), PU {U | Marked U k x} ≤ (2⁻¹ : ENNReal) ^ k) ∧
      ∀ᵐ U ∂PU, HasTop U :=
  Planarity.theorem_1_6_item_a

/-- (c), (5.3): with `k` the last round in which `x` is marked and `i = i_k`,
`h(x) = (-1)^{x_{i+1} - ℓ_{i+1}} β^k (3 + 2√2)^{3(2^k - 1) + x_i - ℓ_i}`. -/
theorem eq_5_3 (K : ℝ) (U : OmegaU) (hU : HasTop U) (x : Pt 3) :
    hLev K U x =
      (-1 : ℝ) ^ (x (levIdx (level U x) + 1) - ellMin U x (levIdx (level U x) + 1)) *
        K ^ level U x * mu ^ ((3 * (2 ^ level U x - 1) : ℕ) +
          (x (levIdx (level U x)) - ellMin U x (levIdx (level U x)))) :=
  Planarity.eq_5_4 K U hU x

/-- "Translating the lattice shifts the random residue classes without changing their law, so `h` is
stationary" (and `h` is a measurable function of `(U_k)`). -/
theorem theorem_1_6_stationary (K : ℝ) :
    (∀ x : Pt 3, Measurable fun U : OmegaU => hLev K U x) ∧
      ∀ z : Pt 3, PU.map (fun U x => hLev K U (x + z)) = PU.map (hLev K) :=
  Planarity.theorem_1_6_stationary K

/-- **Theorem 1.6, Step 1.** If `x` was last marked in round `k`, then `▱x` is well defined (it
contains `x`) and `0 ≤ x_i - ℓ_i < 3 · 2^k`; `|h| ≥ 1`; and if `y` was last marked in a later round
than `x`, then (5.4) `|h(x)| < β⁻¹ |h(y)|`. -/
theorem theorem_1_6_step_1 {K : ℝ} (hK : 1 ≤ K) (U : OmegaU) (hU : HasTop U) :
    (∀ x, x ∈ piece U x ∧ 0 ≤ x (levIdx (level U x)) - ellMin U x (levIdx (level U x)) ∧
      x (levIdx (level U x)) - ellMin U x (levIdx (level U x)) < 3 * 2 ^ level U x) ∧
      (∀ x, 1 ≤ |hLev K U x|) ∧
      ∀ x y, level U x < level U y → |hLev K U x| < K⁻¹ * |hLev K U y| :=
  Planarity.theorem_1_6_step_1 hK U hU

/-- (5.4): if `y` was last marked in a later round than `x`, then `|h(x)| < β⁻¹ |h(y)|`. -/
theorem eq_5_4 {K : ℝ} (hK : 1 ≤ K) (U : OmegaU) (hU : HasTop U) {x y : Pt 3}
    (hxy : level U x < level U y) : |hLev K U x| < K⁻¹ * |hLev K U y| :=
  Planarity.eq_5_5 hK U hU hxy

/-- **Theorem 1.6, Step 2.** Fix a site `x`; let `k` be the last round in which a site of `𝒩(x)` is
marked. There is `u : ℤ³ → ℝ` with `Δu = 0`, `u = h` on `𝒩^{(k)}(x)` and `u = 0` on
`𝒩(x) ∖ 𝒩^{(k)}(x)`. -/
theorem theorem_1_6_step_2 (K : ℝ) (U : OmegaU) (hU : HasTop U) (x : Pt 3) :
    ∃ u : Pt 3 → ℝ, (∀ y, discreteLaplacian u y = 0) ∧
      ∀ y ∈ starY x, u y = if level U y = (starY x).sup (level U) then hLev K U y else 0 :=
  Planarity.theorem_1_6_step_2 K U hU x

/-- **Theorem 1.6, Step 3.** (5.1) holds with `ε = 12/β`: `|h(p(x))| ≥ (3 + 2√2)|h(x)|` and
`6|Δh(x)| ≤ 12β⁻¹|h(p(x))|`. -/
theorem theorem_1_6_step_3 {K : ℝ} (hK : mu < K) (U : OmegaU) (hU : HasTop U)
    (dir : Fin 6 → Pt 3) (hdir : ValidDirs dir) (x : Pt 3) :
    mu * |hLev K U x| ≤ |hLev K U (parent dir (hLev K U) x)| ∧
      6 * |discreteLaplacian (hLev K U) x| ≤ 12 / K * |hLev K U (parent dir (hLev K U) x)| :=
  Planarity.theorem_1_6_step_3 hK U hU dir hdir x

/-- **Theorem 1.6, Step 3, conclusion** (`d = 3`): for `β > 108/(1 - λ⁻¹)`, Lemma 5.3 gives
conductances in `(λ⁻¹, λ)`, jointly stationary with `h`, for which `h` is harmonic; `h` is almost
surely not constant. -/
theorem theorem_1_6_three {Λ : ℝ} (hΛ : 1 < Λ) {K : ℝ} (hK : 108 / (1 - Λ⁻¹) < K) :
    ∃ c : OmegaU → Pt 3 → Fin 3 → ℝ, (∀ x j, Measurable fun U => c U x j) ∧
      (∀ z : Pt 3, PU.map (fun U => (shiftC z (c U), shiftF z (hLev K U))) =
        PU.map (fun U => (c U, hLev K U))) ∧
      (∀ U x j, Λ⁻¹ < c U x j ∧ c U x j < Λ) ∧ (∀ᵐ U ∂PU, CHarmonic (c U) (hLev K U)) ∧
      ∀ᵐ U ∂PU, ∃ x, hLev K U x ≠ hLev K U 0 :=
  Planarity.theorem_1_6_three hΛ hK

/-- **Theorem 1.6.** Let `d ≥ 3` and `λ > 1`. There are random conductances `a` and a random function
`h` on `ℤ^d` such that `(a, h)` is jointly stationary, `λ⁻¹ < a < λ`, and `h` is almost surely
`a`-harmonic and not constant. -/
theorem theorem_1_6 {d : ℕ} (hd : 3 ≤ d) {Λ : ℝ} (hΛ : 1 < Λ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (c : Ω → Pt d → Fin d → ℝ) (h : Ω → Pt d → ℝ),
      (∀ x j, Measurable fun ω => c ω x j) ∧ (∀ x, Measurable fun ω => h ω x) ∧
      (∀ z : Pt d, P.map (fun ω => (shiftC z (c ω), shiftF z (h ω))) =
        P.map (fun ω => (c ω, h ω))) ∧
      (∀ ω x j, Λ⁻¹ < c ω x j ∧ c ω x j < Λ) ∧ (∀ᵐ ω ∂P, CHarmonic (c ω) (h ω)) ∧
      ∀ᵐ ω ∂P, ∃ x, h ω x ≠ h ω 0 :=
  Planarity.theorem_1_6 hd hΛ

end StationaryHarmonic.Elliptic
