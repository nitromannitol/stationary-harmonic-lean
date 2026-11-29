import StationaryHarmonic.LSA.Defs

/-!
# Definitions for the `Homogenization` formalization

Source: *Stationary harmonic functions on lattices are constant*. The numbers in this file and in the
other files of `Homogenization/` (Lemma 3.1, (3.3), Remark 6.7) are those of the text this proof was
first written from, not of the paper.

Used from other files of the library, unchanged: `Pt d` (`ℤ^d`), `cube d n` (`Q_n` for natural `n`; the paper's
`Q_t` for real `t ≥ 0` is `cube d ⌊t⌋₊`), `unitVec j` (`e_j`), `Op d` (finite real linear
combinations `S = Σ_b s_b T^b`, acting by `Op.apply`), `Op.IsSymm` (`s_b = s_{-b}`), `Op.csymbol` and
`Op.symbol` (the symbol `σ_S` on the torus, as a function of `θ` with `z_j = e^{iθ_j}`), `Network`
(periodic networks, Section 1.2) with `Network.normLap` (the paper's `Δ`), `Network.Connected`,
`Network.L` (the matrix `H` of Section 5) and `Network.D` (`S = det H`), `LSA.discreteLaplacian` (the
Laplacian `Δ` of `ℤ^d`, Section 1), `LSA.fwdDiff` (`D_j`) and `LSA.iterDiff` (`D^ν`).

| Definition | Paper |
| --- | --- |
| `evalZ` | a real polynomial evaluated at a site of `ℤ^d` |
| `l2Norm`, `avgL2`, `linfNorm` | `‖·‖_{L²(Q)}`, `‖·‖_{L̲²(Q)}` (Section 2, first paragraph), `‖·‖_{L^∞(Q)}` |
| `SignPair` | condition (1.1) |
| `edgesIn` | the edges `{x, x + e_j} ⊂ Q` (Theorem 1.2), by their lower endpoint |
| `AtLeastFraction` | "at least a fraction `κ` of the elements of `Q` satisfy ..." |
| `condLap`, `CHarmonic` | `c`-harmonic functions (Section 1.3); conductances `c x j` on `{x, x + e_j}` |
| `shiftF`, `shiftC` | translates of functions and of conductances |
| `nbhd` | a finite set together with its nearest neighbours (proof of (2.1)) |
| `boxAt`, `ballL1`, `CondBounds` | boxes `x₀ + Q_n`, graph balls `B_n`, conductances in `[Λ⁻¹, Λ]` |
| `binomMv`, `taylorPoly` | the discrete Taylor polynomial in the proof of Lemma 2.1 |
| `InteriorEstimates` | the two interior estimates in the form of (2.1) |
| `lapOp` | `L = -2dΔ = Σ_j (2I - T^{e_j} - T^{-e_j})` (Section 3) |
| `PolyApprox` | the conclusion of Lemma 3.1 (for an operator `S`) |
| `chebOp`, `chebExt` | `𝒯_n(I + sS)` and the extension `W(·, n) = 𝒯_{|n|}(I + S/2) v` (Lemma 3.1, Section 5) |
| `liftOp`, `extLap` | `S` acting on `ℤ^{d+1}` in the first `d` coordinates, and `L₁` (Section 5) |
| `SymbolBound` | `σ_S(z) ≥ c max_j |1 - z_j|²` (Lemma 5.1, and a further extension: other operators) |
| `symbolSup` | `‖σ_S‖_∞` (proof of Theorem 1.3) |
| `PeriodicChain` | periodic Markov chains (a further extension: Markov chains) |
| `AltSite`, `AltFace`, `interiorSites`, `faces` | (6.1), (6.2) and `Γ_n` (Section 6.1) |
| `ZAdj`, `ZConnected`, `Collinear3`, `faceVertex` | connectivity, collinearity and faces (Lemmas 6.2, 6.3) |
| `FaceGraphAdj` | the enlarged planar graph in the proof of Lemma 6.3 |
| `euclNorm`, `incrField`, `shiftI`, `corrAvg`, `corrRms`, `Sublinear` | the harmonic coordinates `Φ`, `a_n`, and (6.3) |
| `periodCell` | a period cell (Remark 6.5) |
| `ValidDirs`, `stdDirs`, `parent` | the parent `p(x)` of Lemma 6.6 |
| `mu`, `uLin`, `nu2`, `rIdx`, `rTop`, `topIdx`, `nTop`, `residue`, `signOf`, `hCons` | the construction in the proof of Theorem 1.6 |
| `haar2`, `Omega3`, `P3` | the 2-adic shifts `ζ_i` (Haar measure) and the signs `σ_i` |
| `IsPeriodicC` | periodic conductances (Remarks 6.5 and 6.7) |
| `par68`, `desc68`, `u68`, `wFuel`, `w68`, `delta68`, `hLift`, `cLift`, `Omega4`, `P4` | the construction of Remark 6.8 |
-/

noncomputable section

open Finset MeasureTheory

namespace StationaryHarmonic.Homogenization

open LSA

variable {d : ℕ}

/-! ## Norms, polynomials and fractions -/

/-- A real polynomial `P` in `d` variables evaluated at a site `x ∈ ℤ^d`. -/
def evalZ (P : MvPolynomial (Fin d) ℝ) (x : Pt d) : ℝ := MvPolynomial.eval (fun i => (x i : ℝ)) P

/-- `‖f‖_{L²(Q)}`, with counting measure (Section 2, first paragraph). -/
def l2Norm (Q : Finset (Pt d)) (f : Pt d → ℝ) : ℝ := Real.sqrt (∑ x ∈ Q, f x ^ 2)

/-- The normalized norm `‖f‖_{L̲²(Q)} = |Q|^{-1/2} ‖f‖_{L²(Q)}` (Section 2, first paragraph). -/
def avgL2 (Q : Finset (Pt d)) (f : Pt d → ℝ) : ℝ := Real.sqrt ((Q.card : ℝ)⁻¹ * ∑ x ∈ Q, f x ^ 2)

/-- `‖f‖_{L^∞(Q)} = max_{x ∈ Q} |f(x)|` (zero for empty `Q`). -/
def linfNorm (Q : Finset (Pt d)) (f : Pt d → ℝ) : ℝ := ((Q.sup fun x => ‖f x‖₊ : NNReal) : ℝ)

/-- Condition (1.1) on the edge `{x, x + e_j}`: `u(x) u(x + e_j) < 0` and
`|u(x)|, |u(x + e_j)| ≥ 1`. -/
def SignPair (u : Pt d → ℝ) (j : Fin d) (x : Pt d) : Prop :=
  u x * u (x + unitVec j) < 0 ∧ 1 ≤ |u x| ∧ 1 ≤ |u (x + unitVec j)|

/-- The edges `{x, x + e_j} ⊂ Q` in direction `e_j`, each represented by its lower endpoint `x`. -/
def edgesIn (Q : Finset (Pt d)) (j : Fin d) : Finset (Pt d) := Q.filter fun x => x + unitVec j ∈ Q

open Classical in
/-- At least a fraction `κ` of the elements of the finite set `Q` satisfy `P`:
`κ |Q| ≤ |{x ∈ Q : P x}|`. -/
def AtLeastFraction {α : Type*} (Q : Finset α) (P : α → Prop) (κ : ℝ) : Prop :=
  κ * (Q.card : ℝ) ≤ ((Q.filter P).card : ℝ)

/-! ## Conductances on `ℤ^d` -/

/-- The weighted Laplacian `Σ_{y ∼ x} c(x, y) (u(y) - u(x))` for conductances on the
nearest-neighbour edges of `ℤ^d`; `c x j` is the conductance of the edge `{x, x + e_j}`
(Section 1.3). -/
def condLap (c : Pt d → Fin d → ℝ) (u : Pt d → ℝ) (x : Pt d) : ℝ :=
  ∑ j, (c x j * (u (x + unitVec j) - u x) + c (x - unitVec j) j * (u (x - unitVec j) - u x))

/-- `u` is `c`-harmonic: `Σ_{y ∼ x} c(x, y) (u(y) - u(x)) = 0` for every `x` (Section 1.3). -/
def CHarmonic (c : Pt d → Fin d → ℝ) (u : Pt d → ℝ) : Prop := ∀ x, condLap c u x = 0

/-- The translate `x ↦ f(x + z)`. -/
def shiftF (z : Pt d) (f : Pt d → ℝ) : Pt d → ℝ := fun x => f (x + z)

/-- The translate `(x, j) ↦ c(x + z, j)` of conductances (the conductance of `{x + z, x + z + e_j}`
moved to `{x, x + e_j}`). -/
def shiftC (z : Pt d) (c : Pt d → Fin d → ℝ) : Pt d → Fin d → ℝ := fun x j => c (x + z) j

/-- A finite set `U ⊂ ℤ^d` together with the nearest neighbours of its points. -/
def nbhd (U : Finset (Pt d)) : Finset (Pt d) :=
  U ∪ Finset.univ.biUnion fun j : Fin d => U.image (· + unitVec j) ∪ U.image (· - unitVec j)

/-- The box `x₀ + Q_n` (a ball of the `ℓ^∞` metric). -/
def boxAt (x₀ : Pt d) (n : ℕ) : Finset (Pt d) := (cube d n).image (x₀ + ·)

/-- The graph-metric ball `B_n = {x : |x|₁ ≤ n}` of `ℤ^d` centred at `0`. -/
def ballL1 (d n : ℕ) : Finset (Pt d) := (cube d n).filter fun x => ∑ i, |x i| ≤ n

/-- Conductances with `Λ⁻¹ ≤ c ≤ Λ` on every edge. -/
def CondBounds (Λ : ℝ) (c : Pt d → Fin d → ℝ) : Prop := ∀ x j, Λ⁻¹ ≤ c x j ∧ c x j ≤ Λ

/-! ## Section 2 -/

/-- The binomial polynomial `binom(x_j, k) = x_j (x_j - 1) ⋯ (x_j - k + 1) / k!` in the variable
`x_j`. -/
def binomMv (j : Fin d) (k : ℕ) : MvPolynomial (Fin d) ℝ :=
  ((k.factorial : ℝ)⁻¹) • ∏ l ∈ Finset.range k, (MvPolynomial.X j - MvPolynomial.C (l : ℝ))

/-- The discrete Taylor polynomial of the proof of Lemma 2.1,
`P(x) = Σ_{|ν| ≤ m} D^ν f(0) Π_j binom(x_j, ν_j)`. -/
def taylorPoly (f : Pt d → ℝ) (m : ℕ) : MvPolynomial (Fin d) ℝ :=
  ∑ ν ∈ (Fintype.piFinset fun _ : Fin d => Finset.range (m + 1)).filter (fun ν => ∑ i, ν i ≤ m),
    MvPolynomial.C (LSA.iterDiff ν f 0) * ∏ j, binomMv j (ν j)

/-- The two interior estimates in the form of (2.1), for solutions of `S f = 0`, with constant `C`
and minimal gap `w₀`: for real `t ≥ 0` and `w ≥ w₀`, if `S f = 0` in `Q_{t+w}`, then
`‖D_j f‖_{L²(Q_t)} ≤ (C/w) ‖f‖_{L²(Q_{t+w})}` for every `j` and
`‖f‖_{L^∞(Q_t)} ≤ C w^{-D/2} ‖f‖_{L²(Q_{t+w})}`. -/
def InteriorEstimates {D : ℕ} (S : Op D) (C w₀ : ℝ) : Prop :=
  ∀ t w : ℝ, 0 ≤ t → w₀ ≤ w → ∀ f : Pt D → ℝ, (∀ x ∈ cube D ⌊t + w⌋₊, S.apply f x = 0) →
    (∀ j : Fin D, l2Norm (cube D ⌊t⌋₊) (LSA.fwdDiff j f) ≤ C / w * l2Norm (cube D ⌊t + w⌋₊) f) ∧
    ∀ x ∈ cube D ⌊t⌋₊, |f x| ≤ C * w ^ (-(D : ℝ) / 2) * l2Norm (cube D ⌊t + w⌋₊) f

/-! ## Section 3 -/

/-- `L = -2dΔ = Σ_j (2I - T^{e_j} - T^{-e_j})` (Section 3). -/
def lapOp (d : ℕ) : Op d :=
  ∑ j : Fin d, (AddMonoidAlgebra.single 0 2 - AddMonoidAlgebra.single (unitVec j) 1 -
    AddMonoidAlgebra.single (-unitVec j) 1)

/-- The conclusion of Lemma 3.1 for the operator `S` (Lemma 3.1 is the case `S = L`; Section 5
proves it for `S = det H`): for `N ≥ N₀`, integers `1 ≤ m ≤ ρN` and `1 ≤ r ≤ m + 1`, and `v` with
`S^r v = 0` in `Q_{3N}`, there is a real polynomial `P` of total degree at most `m` with
`‖v - P‖_{L^∞(Q_{ρN})} ≤ α^m ‖v‖_{L^∞(Q_{3N})}`. -/
def PolyApprox (S : Op d) (α ρ N₀ : ℝ) : Prop :=
  ∀ N : ℝ, N₀ ≤ N → ∀ m r : ℕ, 1 ≤ m → (m : ℝ) ≤ ρ * N → 1 ≤ r → r ≤ m + 1 →
    ∀ v : Pt d → ℝ, (∀ x ∈ cube d ⌊3 * N⌋₊, (S ^ r).apply v x = 0) →
      ∃ P : MvPolynomial (Fin d) ℝ, P.totalDegree ≤ m ∧
        ∀ x ∈ cube d ⌊ρ * N⌋₊, |v x - evalZ P x| ≤ α ^ m * linfNorm (cube d ⌊3 * N⌋₊) v

/-- `𝒯_n(I + sS)`, the Chebyshev polynomial `𝒯_n` (`𝒯_n(cos θ) = cos(nθ)`) evaluated at `I + sS`. -/
def chebOp (S : Op d) (s : ℝ) (n : ℤ) : Op d :=
  Polynomial.aeval (1 + s • S) (Polynomial.Chebyshev.T ℝ n)

/-- The extension of `v : ℤ^d → ℝ` to `ℤ^{d+1}`, `W(·, n) = 𝒯_{|n|}(I + S/2) v`; the last
coordinate is `n` (proof of Lemma 3.1 with `S = L`; proof of Theorem 1.3 with `S = det H`). -/
def chebExt (S : Op d) (v : Pt d → ℝ) : Pt (d + 1) → ℝ :=
  fun y => (chebOp S (1 / 2) |y (Fin.last d)|).apply v (Fin.init y)

/-! ## Sections 4 and 5 -/

/-- `σ_S(z) ≥ c max_j |1 - z_j|²` on the torus, `z_j = e^{iθ_j}`, written with the real symbol
`Σ_b s_b cos(b·θ)`, which is `σ_S` for symmetric `S` (Lemma 5.1, and a further extension: other operators). -/
def SymbolBound (S : Op d) (c : ℝ) : Prop :=
  ∀ θ : Fin d → ℝ, ∀ j : Fin d, c * ‖1 - Complex.exp ((θ j : ℂ) * Complex.I)‖ ^ 2 ≤ S.symbol θ

/-- `‖σ_S‖_∞ = sup_θ |σ_S(e^{iθ})|` (proof of Theorem 1.3). -/
def symbolSup (S : Op d) : ℝ := ⨆ θ : Fin d → ℝ, ‖S.csymbol θ‖

/-- The site `(x, n) ∈ ℤ^{d+1}` (the extra coordinate is the last one). -/
def extPt (x : Pt d) (n : ℤ) : Pt (d + 1) := Fin.snoc (α := fun _ => ℤ) x n

/-- `S` acting on functions on `ℤ^{d+1}` in the first `d` coordinates. -/
def liftOp (S : Op d) : Op (d + 1) := AddMonoidAlgebra.mapDomain (fun b : Pt d => extPt b 0) S

/-- `L₁ f(n) = 2 f(n) - f(n+1) - f(n-1)` in the extra (last) coordinate of `ℤ^{d+1}` (Section 5). -/
def extLap (d : ℕ) : Op (d + 1) :=
  AddMonoidAlgebra.single 0 2 - AddMonoidAlgebra.single (unitVec (Fin.last d)) 1 -
    AddMonoidAlgebra.single (-unitVec (Fin.last d)) 1

/-- A `ℤ^d`-periodic Markov chain on `ℤ^d × ι` with finite range (a further extension: Markov chains): `P i k b` is the
probability of a step from `(x, i)` to `(x + b, k)`, the same for every `x`. -/
structure PeriodicChain (d : ℕ) (ι : Type) [Fintype ι] where
  /-- The transition probability from `(0, i)` to `(b, k)`. -/
  P : ι → ι → Pt d → ℝ
  /-- A range. -/
  R : ℕ
  nonneg : ∀ i k b, 0 ≤ P i k b
  finiteRange : ∀ i k b, P i k b ≠ 0 → b ∈ cube d R
  sum_one : ∀ i, ∑ k, ∑ b ∈ cube d R, P i k b = 1

namespace PeriodicChain

variable {ι : Type} [Fintype ι] (X : PeriodicChain d ι)

/-- The chain is irreducible: every state is reachable from every state. -/
def Irreducible : Prop :=
  ∀ u v : Pt d × ι, Relation.ReflTransGen (fun u v : Pt d × ι => 0 < X.P u.2 v.2 (v.1 - u.1)) u v

/-- `h` is harmonic for the chain at `v`: `Σ_w P(v, w) h(w) = h(v)`. -/
def HarmonicAt (h : Pt d × ι → ℝ) (v : Pt d × ι) : Prop :=
  ∑ k, ∑ b ∈ cube d X.R, X.P v.2 k b * h (v.1 + b, k) = h v

/-- The matrix of translation operators representing `I - P` in the coordinates `(x, i)`. -/
def opMatrix [DecidableEq ι] : Matrix ι ι (Op d) := fun i k =>
  (if i = k then (1 : Op d) else 0) - ∑ b ∈ cube d X.R, AddMonoidAlgebra.single b (X.P i k b)

/-- Its determinant. -/
def detOp [DecidableEq ι] : Op d := X.opMatrix.det

end PeriodicChain

/-! ## Section 6.1: the square lattice -/

/-- Nearest neighbours in `ℤ^d`. -/
def ZAdj (x y : Pt d) : Prop := ∃ j, y = x + unitVec j ∨ y = x - unitVec j

/-- A set of sites is connected in the nearest-neighbour graph of `ℤ^d`. -/
def ZConnected (A : Set (Pt d)) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, Relation.ReflTransGen (fun a b => a ∈ A ∧ b ∈ A ∧ ZAdj a b) x y

/-- `e₁` and `e₂` of `ℤ²`. -/
abbrev e₁ : Pt 2 := unitVec 0
/-- `e₂` of `ℤ²`. -/
abbrev e₂ : Pt 2 := unitVec 1

/-- Condition (6.1) at the site `x`: the differences `u(y) - u(x)` at `y = x + e₁, x + e₂, x - e₁,
x - e₂` are nonzero and alternate in sign. -/
def AltSite (u : Pt 2 → ℝ) (x : Pt 2) : Prop :=
  (u (x + e₁) - u x) * (u (x + e₂) - u x) < 0 ∧ (u (x + e₂) - u x) * (u (x - e₁) - u x) < 0 ∧
    (u (x - e₁) - u x) * (u (x - e₂) - u x) < 0

/-- Condition (6.2) at the face `z + [0, 1]²`: the increments of `u` along its boundary, traversed
counterclockwise (`z → z + e₁ → z + e₁ + e₂ → z + e₂ → z`), are nonzero and alternate in sign. -/
def AltFace (u : Pt 2 → ℝ) (z : Pt 2) : Prop :=
  (u (z + e₁) - u z) * (u (z + e₁ + e₂) - u (z + e₁)) < 0 ∧
    (u (z + e₁ + e₂) - u (z + e₁)) * (u (z + e₂) - u (z + e₁ + e₂)) < 0 ∧
    (u (z + e₂) - u (z + e₁ + e₂)) * (u z - u (z + e₂)) < 0

/-- The interior sites `{1, …, n-1}²` of `Γ_n = {0, …, n}²`. -/
def interiorSites (n : ℕ) : Finset (Pt 2) :=
  Fintype.piFinset fun _ => Finset.Icc (1 : ℤ) ((n : ℤ) - 1)

/-- The faces of `Γ_n`: the unit squares `z + [0, 1]²` with `z ∈ {0, …, n-1}²`, by their corner `z`. -/
def faces (n : ℕ) : Finset (Pt 2) := Fintype.piFinset fun _ => Finset.Icc (0 : ℤ) ((n : ℤ) - 1)

/-- The four vertices `z, z + e₁, z + e₁ + e₂, z + e₂` of the face `z + [0, 1]²`, counterclockwise. -/
def faceVertex (z : Pt 2) : Fin 4 → Pt 2 := ![z, z + e₁, z + e₁ + e₂, z + e₂]

/-- Three points of `ℝ²` are collinear. -/
def Collinear3 (p q r : Fin 2 → ℝ) : Prop :=
  (q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0) = 0

/-- The enlarged graph of the proof of Lemma 6.3: `ℤ²` (the vertices `some x`) with one more vertex
`z₀ = none` inside a face, joined to three of its vertices `y₀, y₁, y₂`. -/
def FaceGraphAdj (y : Fin 3 → Pt 2) : Option (Pt 2) → Option (Pt 2) → Prop
  | some a, some b => ZAdj a b
  | none, some b => ∃ k, b = y k
  | some a, none => ∃ k, a = y k
  | none, none => False

/-- The Euclidean norm on `ℝ²`. -/
def euclNorm (v : Fin 2 → ℝ) : ℝ := Real.sqrt (∑ k, v k ^ 2)

/-- The increments `(x, i) ↦ Φ(x + e_i) - Φ(x)` of a map `Φ : ℤ^d → ℝ^{d'}`. -/
def incrField {d' : ℕ} (Φ : Pt d → Fin d' → ℝ) : Pt d → Fin d → Fin d' → ℝ :=
  fun x i k => Φ (x + unitVec i) k - Φ x k

/-- The translate `(x, i, k) ↦ g(x + z, i, k)` of a field of increments. -/
def shiftI {d' : ℕ} (z : Pt d) (g : Pt d → Fin d → Fin d' → ℝ) : Pt d → Fin d → Fin d' → ℝ :=
  fun x i k => g (x + z) i k

/-- The average `a_n` of the corrector `Φ(x) - x` over `Q_{2n}` (Section 6.1). -/
def corrAvg (Φ : Pt 2 → Fin 2 → ℝ) (n : ℕ) : Fin 2 → ℝ :=
  fun k => ((cube 2 (2 * n)).card : ℝ)⁻¹ * ∑ x ∈ cube 2 (2 * n), (Φ x k - (x k : ℝ))

/-- The root-mean-square of `Φ(x) - x - a_n` over `Q_{2n}` (Section 6.1). -/
def corrRms (Φ : Pt 2 → Fin 2 → ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (((cube 2 (2 * n)).card : ℝ)⁻¹ *
    ∑ x ∈ cube 2 (2 * n), ∑ k, (Φ x k - (x k : ℝ) - corrAvg Φ n k) ^ 2)

/-- (6.3): `lim_{n → ∞} n⁻¹ max_{x ∈ Q_n} |Φ(x) - x| = 0`, with the Euclidean norm. -/
def Sublinear (Φ : Pt 2 → Fin 2 → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop, ∀ x ∈ cube 2 n,
    euclNorm (fun k => Φ x k - (x k : ℝ)) ≤ ε * n

/-- The period cell `ℓ z + {0, …, ℓ - 1}^d`. -/
def periodCell (ℓ : ℕ) (z : Pt d) : Finset (Pt d) :=
  (Fintype.piFinset fun _ : Fin d => Finset.range ℓ).image fun y => (ℓ : ℤ) • z + fun i => (y i : ℤ)

/-! ## Section 6.2: dimension three -/

/-- An order of the six directions `±e_i` of `ℤ³`. -/
def ValidDirs (dir : Fin 6 → Pt 3) : Prop :=
  Function.Injective dir ∧ ∀ k, ∃ i, dir k = unitVec i ∨ dir k = -unitVec i

/-- The order `e₁, e₂, e₃, -e₁, -e₂, -e₃`. -/
def stdDirs : Fin 6 → Pt 3 :=
  ![unitVec 0, unitVec 1, unitVec 2, -unitVec 0, -unitVec 1, -unitVec 2]

theorem exists_maxDir (dir : Fin 6 → Pt 3) (h : Pt 3 → ℝ) (x : Pt 3) :
    ∃ i : Fin 6, ∀ i', |h (x + dir i')| ≤ |h (x + dir i)| := by
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => |h (x + dir i)|)
    Finset.univ_nonempty
  exact ⟨i, fun i' => hi i' (Finset.mem_univ _)⟩

open Classical in
/-- The parent `p(x)` of Lemma 6.6: a neighbour of `x` at which `|h|` is largest, ties broken by the
order `dir` of the six directions (the first maximizing direction is taken). -/
def parent (dir : Fin 6 → Pt 3) (h : Pt 3 → ℝ) (x : Pt 3) : Pt 3 :=
  x + dir (Fin.find _ (exists_maxDir dir h x))

/-- `μ = 3 + 2√2`, so that `μ + μ⁻¹ = 6`. -/
def mu : ℝ := 3 + 2 * Real.sqrt 2

/-- `u_i(x) = x_{i+1} + x_{i+2}`, indices modulo `3`. Lean indices `0, 1, 2` stand for the paper's
`1, 2, 3`. -/
def uLin (i : Fin 3) (x : Pt 3) : ℤ := x (i + 1) + x (i + 2)

/-- The `2`-adic valuation `ν_2` on `ℤ_[2]` (Mathlib's convention `ν_2(0) = 0`; the paper's numbers
are almost surely finite, and the lemmas below assume `ζ_i ∉ ℤ`). -/
def nu2 (z : ℤ_[2]) : ℕ := z.valuation

/-- `r_i(s) = 3 ν_2(s - ζ_i) + i` for the paper's index `i ∈ {1, 2, 3}`, i.e. Lean index `i - 1`. -/
def rIdx (ζ : Fin 3 → ℤ_[2]) (i : Fin 3) (s : ℤ) : ℕ := 3 * nu2 ((s : ℤ_[2]) - ζ i) + (i.val + 1)

/-- `r(x) = max_i r_i(u_i(x))`. -/
def rTop (ζ : Fin 3 → ℤ_[2]) (x : Pt 3) : ℕ := Finset.univ.sup fun i => rIdx ζ i (uLin i x)

/-- The index attaining `r(x) = 3n + i` (Lean index, determined by `r(x)` modulo `3`). -/
def topIdx (ζ : Fin 3 → ℤ_[2]) (x : Pt 3) : Fin 3 := ⟨(rTop ζ x + 2) % 3, Nat.mod_lt _ (by norm_num)⟩

/-- The `n` in `r(x) = 3n + i`. -/
def nTop (ζ : Fin 3 → ℤ_[2]) (x : Pt 3) : ℕ := (rTop ζ x - 1) / 3

/-- The least nonnegative residue `[z]_{2^k}` of a `2`-adic integer modulo `2^k`. -/
def residue (k : ℕ) (z : ℤ_[2]) : ℕ := (PadicInt.toZModPow k z).val

/-- The sign `σ = ±1` encoded by a bit. -/
def signOf (b : Bool) : ℝ := if b then 1 else -1

/-- The function of the proof of Theorem 1.6:
`h(x) = σ_i (-1)^{x_{i+1}} μ^{A 2^{r(x)/3} + ([u_j(x) - ζ_j]_{2^{n+1}} + [u_k(x) - ζ_k]_{2^{n+1}})/2}`,
where `r(x) = 3n + i` and `j, k` are the two other indices. -/
def hCons (A : ℝ) (ζ : Fin 3 → ℤ_[2]) (σ : Fin 3 → Bool) (x : Pt 3) : ℝ :=
  signOf (σ (topIdx ζ x)) * (-1 : ℝ) ^ (x (topIdx ζ x + 1)) *
    mu ^ (A * (2 : ℝ) ^ ((rTop ζ x : ℝ) / 3) +
      (((residue (nTop ζ x + 1) ((uLin (topIdx ζ x + 1) x : ℤ_[2]) - ζ (topIdx ζ x + 1)) : ℕ) : ℝ) +
        ((residue (nTop ζ x + 1) ((uLin (topIdx ζ x + 2) x : ℤ_[2]) - ζ (topIdx ζ x + 2)) : ℕ) :
          ℝ)) / 2)

/-- The Borel σ-algebra on `ℤ_[2]` (Mathlib has no measurable structure on `ℤ_[p]`). -/
instance measurableSpacePadicInt2 : MeasurableSpace ℤ_[2] := borel ℤ_[2]

instance borelSpacePadicInt2 : BorelSpace ℤ_[2] := ⟨rfl⟩

/-- The Haar probability measure on `ℤ_[2]` (proof of Theorem 1.6). -/
def haar2 : Measure ℤ_[2] :=
  Measure.addHaarMeasure (⊤ : TopologicalSpace.PositiveCompacts ℤ_[2])

/-- The sample space of the construction: `(ζ₁, ζ₂, ζ₃)` and `(σ₁, σ₂, σ₃)`. -/
abbrev Omega3 := (Fin 3 → ℤ_[2]) × (Fin 3 → Bool)

/-- Independent Haar `ζ_i` and, independently, independent uniform signs `σ_i`. -/
def P3 : Measure Omega3 :=
  (Measure.pi fun _ : Fin 3 => haar2).prod
    (Measure.pi fun _ : Fin 3 => (PMF.uniformOfFintype Bool).toMeasure)

/-- Conductances on `ℤ^d` that are periodic with period `ℓ` in every coordinate direction. -/
def IsPeriodicC (ℓ : ℕ) (c : Pt d → Fin d → ℝ) : Prop :=
  ∀ x j i, c (x + (ℓ : ℤ) • unitVec i) j = c x j

/-! ## Remark 6.8 -/

/-- The parent `p(v) ∈ {v + e₁, v + e₂}` of `v ∈ ℤ²` chosen by the bit `ω v`. -/
def par68 (ω : Pt 2 → Bool) (v : Pt 2) : Pt 2 := if ω v then v + e₁ else v + e₂

/-- The descendants `𝒟(v)` of `v`, including `v`. -/
def desc68 (ω : Pt 2 → Bool) (v : Pt 2) : Set (Pt 2) := {w | ∃ k : ℕ, (par68 ω)^[k] w = v}

/-- `u(v) = κ^{|𝒟(v)|}`. -/
def u68 (κ : ℝ) (ω : Pt 2 → Bool) (v : Pt 2) : ℝ := κ ^ (desc68 ω v).ncard

open Classical in
/-- The recursion of Remark 6.8 with fuel `k`:
`δ(v, p(v)) = (8u(v) - Σ_{p(w) = v} δ(w, v) u(w)) / u(p(v))`; the children of `v` are among
`v - e₁, v - e₂`. -/
def wFuel (κ : ℝ) (ω : Pt 2 → Bool) : ℕ → Pt 2 → ℝ
  | 0, _ => 0
  | k + 1, v =>
    (8 * u68 κ ω v - ∑ w ∈ ({v - e₁, v - e₂} : Finset (Pt 2)),
        (if par68 ω w = v then wFuel κ ω k w * u68 κ ω w else 0)) / u68 κ ω (par68 ω v)

/-- The weight `δ(v, p(v))`, computed "recursively from the leaves" (fuel `|𝒟(v)|`). -/
def w68 (κ : ℝ) (ω : Pt 2 → Bool) (v : Pt 2) : ℝ := wFuel κ ω (desc68 ω v).ncard v

/-- The weight `δ` of the edge `{v, v + e_k}` of `ℤ²`: `δ(v, p(v))` if `p(v) = v + e_k`, and `0`
otherwise (an edge `{v, v + e_k}` is never `{w, p(w)}` with `w = v + e_k`). -/
def delta68 (κ : ℝ) (ω : Pt 2 → Bool) (v : Pt 2) (k : Fin 2) : ℝ :=
  if par68 ω v = v + unitVec k then w68 κ ω v else 0

/-- The map `x ↦ (x₁ + x₂, x₃ + x₄)` from `ℤ⁴` to `ℤ²` (Lean indices `0, 1, 2, 3`). -/
def proj4 (x : Pt 4) : Pt 2 := ![x 0 + x 1, x 2 + x 3]

/-- `h(x) = (-1)^{ξ + x₁ + x₃} u(x₁ + x₂, x₃ + x₄)`. -/
def hLift (κ : ℝ) (ω : Pt 2 → Bool) (ξ : Bool) (x : Pt 4) : ℝ :=
  signOf ξ * (-1 : ℝ) ^ (x 0 + x 2) * u68 κ ω (proj4 x)

/-- The conductances of Remark 6.8 on `ℤ⁴`: `1 - δ/2` on edges in directions `e₁, e₃`, `1 + δ/2` in
directions `e₂, e₄`, where `δ` is the weight of the image edge under `proj4`. -/
def cLift (κ : ℝ) (ω : Pt 2 → Bool) (x : Pt 4) (j : Fin 4) : ℝ :=
  if j = 0 then 1 - delta68 κ ω (proj4 x) 0 / 2
  else if j = 1 then 1 + delta68 κ ω (proj4 x) 0 / 2
  else if j = 2 then 1 - delta68 κ ω (proj4 x) 1 / 2
  else 1 + delta68 κ ω (proj4 x) 1 / 2

/-- The sample space of Remark 6.8: the parent choices and the bit `ξ`. -/
abbrev Omega4 := (Pt 2 → Bool) × Bool

/-- Independent uniform parent choices and an independent uniform bit `ξ`. -/
def P4 : Measure Omega4 :=
  (Measure.infinitePi fun _ : Pt 2 => (PMF.uniformOfFintype Bool).toMeasure).prod
    (PMF.uniformOfFintype Bool).toMeasure

end StationaryHarmonic.Homogenization
