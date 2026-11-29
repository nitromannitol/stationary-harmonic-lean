import StationaryHarmonic.Planarity.Defs

/-!
# Definitions for Section 5.1 of the current paper

Source: *Stationary harmonic functions on lattices are constant*, Section 5.1 (`s.planar`): Lemma 5.1 (`l.planar`),
Lemma 5.2 (`l.hitting`) and the proof of Theorem 1.5(a) (`t.random`). Everything in `Homogenization/Defs.lean`,
`Lattice/Defs.lean` and `Planarity/Defs.lean` is reused.

Conductances are `c x j` on the edge `{x, x + e_j}` (as in `Homogenization.condLap`); `a(x, y)` is
`Planarity.edgeCond c x y`. Distances are in the maximum norm. The random walk with conductances `a` is
described through its first-step analysis: `stopWithin c D T k y` is the probability that the walk
started at `y`, stopped when it first leaves `D`, is stopped in `T` within `k` steps, and `stopProb`
is the increasing limit of these probabilities, the probability that it is stopped in `T`.

| Definition | Paper |
| --- | --- |
| `supNorm`, `boxAt`, `outerBoundary` | `\|x\|_∞`; `Q_s(x) = x + Q_s` for real `s ≥ 0`; `∂A` |
| `Adjacent` | "adjacent to": some site of one set is a neighbour of some site of the other |
| `superSet`, `subSet`, `bigSet` | `A₊ = {h > t}`, `A₋ = {h < -t}`, `A = A₊ ∪ A₋ = {\|h\| > t}` |
| `NoTwoSidedTriple` | the conclusion of Lemma 5.1 |
| `CompsInfinite` | "every component of `{h > t}` and of `{h < -t}` is infinite" (proof of Lemma 5.1) |
| `FamilyIn`, `familySet` | a family `B, U₁, U₂, U₃` in a square, with its contacts; the union of its sets (Step 1) |
| `SqConfig` | "the square contains such a family" (Step 2) |
| `condSum`, `walkMean` | `a(x) = Σ_y a(x, y)`; `Σ_z p(y, z) f(z)` with `p(y, z) = a(y, z)/a(y)` |
| `stopWithin`, `stopProb`, `hitBefore` | the probability that the stopped walk is stopped in `T` (the crossing estimate) |
| `SubharmonicOn` | "`w` is `a`-subharmonic on `D`" (before Lemma 5.2) |
| `tMax` | `t_n = max_{Q_{2n}} \|h\|` (proof of Theorem 1.5(a)) |
| `annulus`, `midThird` | the annulus of sites `z` with `n + jn/3 < \|z - w\|_∞ < n + (j+1)n/3` about `w`, and its middle third |
| `connSet`, `Connection` | the annulus minus `Q_n ∪ A`; an arc in its middle third from `Q_n` to `A` (Step 1) |
| `OneSidedConnection` | the conclusion of Step 1 |
-/

noncomputable section

open Finset MeasureTheory

namespace StationaryHarmonic.Elliptic

export StationaryHarmonic.Homogenization (CHarmonic CondBounds condLap ZAdj ZConnected e₁ e₂)
export StationaryHarmonic.Lattice (compOf)
export StationaryHarmonic.Planarity (sqBox edgeCond)

open StationaryHarmonic.Homogenization StationaryHarmonic.Lattice StationaryHarmonic.Planarity

/-! ## Distances, squares and adjacency -/

/-- The maximum norm `|x|_∞` of a site of `ℤ²`. -/
def supNorm (x : Pt 2) : ℕ := max (x 0).natAbs (x 1).natAbs

/-- The square `Q_s(x) = x + Q_s` for real `s`: the sites `z` with `|z - x|_∞ ≤ s`. -/
def boxAt (x : Pt 2) (s : ℝ) : Set (Pt 2) := {z | (supNorm (z - x) : ℝ) ≤ s}

/-- Two sets are adjacent if a site of one is a neighbour of a site of the other (Section 5.1). -/
def Adjacent (U W : Set (Pt 2)) : Prop := ∃ u ∈ U, ∃ w ∈ W, ZAdj u w

/-- The boundary `∂A` of a set `A`: the sites outside `A` that have a neighbour in `A`
(Section 1.5). -/
def outerBoundary (A : Set (Pt 2)) : Set (Pt 2) := {x | x ∉ A ∧ ∃ y ∈ A, ZAdj x y}

/-- `A₊ = {h > t}`. -/
def superSet (h : Pt 2 → ℝ) (t : ℝ) : Set (Pt 2) := {x | t < h x}

/-- `A₋ = {h < -t}`. -/
def subSet (h : Pt 2 → ℝ) (t : ℝ) : Set (Pt 2) := {x | h x < -t}

/-- `A = A₊ ∪ A₋ = {|h| > t}`. -/
def bigSet (h : Pt 2 → ℝ) (t : ℝ) : Set (Pt 2) := {x | t < |h x|}

/-! ## Lemma 5.1 -/

/-- The conclusion of Lemma 5.1 for a realization `h`: for every `t > 0`, every finite connected
`B ⊆ {|h| ≤ t}` and all disjoint, finite and connected `U₁, U₂, U₃ ⊆ {|h| ≤ t} ∖ B`, each adjacent to
`B`, some `U_i` is not adjacent to both `{h > t}` and `{h < -t}`. -/
def NoTwoSidedTriple (h : Pt 2 → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → ∀ B : Set (Pt 2), B.Finite → ZConnected B → B ⊆ {x | |h x| ≤ t} →
    ∀ U : Fin 3 → Set (Pt 2), Pairwise (fun i j => Disjoint (U i) (U j)) →
      (∀ i, U i ⊆ {x | |h x| ≤ t} \ B ∧ (U i).Finite ∧ ZConnected (U i) ∧ Adjacent (U i) B) →
        ∃ i, ¬ (Adjacent (U i) {x | t < h x} ∧ Adjacent (U i) {x | h x < -t})

/-- Every component of `{h > t}` and of `{h < -t}` is infinite (proof of Lemma 5.1: "by the maximum
principle, every component of these two sets is infinite"). -/
def CompsInfinite (h : Pt 2 → ℝ) (t : ℝ) : Prop :=
  ∀ x, (t < h x → (compOf {y | t < h y} x).Infinite) ∧
    (h x < -t → (compOf {y | h y < -t} x).Infinite)

/-- A family `B, U₁, U₂, U₃` as in Lemma 5.1 in a finite set `Q` (Step 1 of its proof): `B ⊆ Q`
finite and connected with `|h| ≤ t` on `B`, and disjoint connected `U_i ⊆ Q` with `|h| ≤ t` on `U_i`
and `U_i ∩ B = ∅`, each adjacent to `B` and to a site of `{h > t}` and a site of `{h < -t}` that
also lie in `Q`. -/
def FamilyIn (h : Pt 2 → ℝ) (t : ℝ) (Q B : Finset (Pt 2)) (U : Fin 3 → Finset (Pt 2)) : Prop :=
  B ⊆ Q ∧ ZConnected (B : Set (Pt 2)) ∧ (∀ x ∈ B, |h x| ≤ t) ∧
    Pairwise (fun i j => Disjoint (U i) (U j)) ∧
    ∀ i, U i ⊆ Q ∧ ZConnected (U i : Set (Pt 2)) ∧ (∀ x ∈ U i, |h x| ≤ t ∧ x ∉ B) ∧
      (∃ u ∈ U i, ∃ y ∈ B, ZAdj u y) ∧
      (∃ u ∈ U i, ∃ y ∈ Q, t < h y ∧ ZAdj u y) ∧
      (∃ u ∈ U i, ∃ y ∈ Q, h y < -t ∧ ZAdj u y)

/-- The union `B ∪ U₁ ∪ U₂ ∪ U₃` of the sets of a family; families are disjoint when these unions
are (Step 1 of the proof of Lemma 5.1). -/
def familySet (B : Finset (Pt 2)) (U : Fin 3 → Finset (Pt 2)) : Finset (Pt 2) :=
  B ∪ (U 0 ∪ U 1 ∪ U 2)

/-- The square `z + {1, …, ℓ}²` contains a family (proof of Lemma 5.1). -/
def SqConfig (h : Pt 2 → ℝ) (t : ℝ) (ℓ : ℕ) (z : Pt 2) : Prop :=
  ∃ (B : Finset (Pt 2)) (U : Fin 3 → Finset (Pt 2)), FamilyIn h t (sqBox z ℓ) B U

/-! ## The random walk with conductances `a` (Lemma 5.2) -/

/-- The total conductance `a(x) = Σ_y a(x, y)` of the four edges at `x`. -/
def condSum (c : Pt 2 → Fin 2 → ℝ) (x : Pt 2) : ℝ := ∑ j, (c x j + c (x - unitVec j) j)

/-- One step of the random walk with conductances `a` from `y`: `Σ_z p(y, z) f(z)`, where
`p(y, y ± e_j) = a(y, y ± e_j) / a(y)`. -/
def walkMean (c : Pt 2 → Fin 2 → ℝ) (f : Pt 2 → ℝ) (y : Pt 2) : ℝ :=
  (∑ j, (c y j * f (y + unitVec j) + c (y - unitVec j) j * f (y - unitVec j))) / condSum c y

open Classical in
/-- The probability that the random walk with conductances `a` started at `y`, stopped when it first
leaves `D`, is stopped in `T` within `k` steps (first-step analysis: a walk started outside `D` is
stopped at once). -/
def stopWithin (c : Pt 2 → Fin 2 → ℝ) (D T : Set (Pt 2)) : ℕ → Pt 2 → ℝ
  | 0 => fun y => if y ∉ D ∧ y ∈ T then 1 else 0
  | k + 1 => fun y => if y ∈ D then walkMean c (stopWithin c D T k) y else if y ∈ T then 1 else 0

/-- The probability that the random walk with conductances `a` started at `y`, stopped when it first
leaves `D`, is stopped in `T`: the increasing limit of `stopWithin c D T k y` as `k → ∞`. -/
def stopProb (c : Pt 2 → Fin 2 → ℝ) (D T : Set (Pt 2)) (y : Pt 2) : ℝ :=
  ⨆ k, stopWithin c D T k y

/-- The probability that the random walk with conductances `a` started at `y` hits `S` before
leaving `Q`: the walk is stopped when it first hits `S` or leaves `Q`, and it is stopped in
`S ∩ Q`. -/
def hitBefore (c : Pt 2 → Fin 2 → ℝ) (S Q : Set (Pt 2)) (y : Pt 2) : ℝ :=
  stopProb c (Q \ S) (S ∩ Q) y

/-! ## Lemma 5.2 -/

/-- `w` is `a`-subharmonic on `D`: `Σ_{|y - z| = 1} a(z, y) (w(y) - w(z)) ≥ 0` for every `z ∈ D`
(Section 5.1, before Lemma 5.2). -/
def SubharmonicOn (c : Pt 2 → Fin 2 → ℝ) (w : Pt 2 → ℝ) (D : Set (Pt 2)) : Prop :=
  ∀ z ∈ D, 0 ≤ condLap c w z

/-! ## The proof of Theorem 1.5(a) -/

/-- `t_n = max_{Q_{2n}} |h|`. -/
def tMax (h : Pt 2 → ℝ) (n : ℕ) : ℝ := sSup ((fun x => |h x|) '' (cube 2 (2 * n) : Set (Pt 2)))

/-- The annulus of sites `z` with `n + jn/3 < |z - w|_∞ < n + (j+1)n/3` (Step 1). -/
def annulus (w : Pt 2) (n : ℕ) (j : Fin 3) : Set (Pt 2) :=
  {z | (n : ℝ) + (j.val : ℝ) * n / 3 < supNorm (z - w) ∧
    (supNorm (z - w) : ℝ) < n + ((j.val : ℝ) + 1) * n / 3}

/-- The middle third of `D_j`: the sites `z` with
`n + jn/3 + n/9 ≤ |z - w|_∞ ≤ n + jn/3 + 2n/9` (Steps 1–2). -/
def midThird (w : Pt 2) (n : ℕ) (j : Fin 3) : Set (Pt 2) :=
  {z | (n : ℝ) + (j.val : ℝ) * n / 3 + n / 9 ≤ supNorm (z - w) ∧
    (supNorm (z - w) : ℝ) ≤ n + (j.val : ℝ) * n / 3 + 2 * n / 9}

/-- `D_j ∖ (K ∪ A)` with `K = Q_n` and `A = {|h| > t_n}` (Step 1). -/
def connSet (h : Pt 2 → ℝ) (n : ℕ) (w : Pt 2) (j : Fin 3) : Set (Pt 2) :=
  annulus w n j \ ((cube 2 n : Set (Pt 2)) ∪ bigSet h (tMax h n))

/-- Step 1: an arc from `K = Q_n` to `A = {|h| > t_n}` in the middle third of `D_j`: a path
`x₀, …, x₁` of sites of `D_j ∖ (K ∪ A)` in the middle third, with `x₀` adjacent to `K` and `x₁`
adjacent to `A`. Its sites lie in the component `U_j = compOf (connSet h n w j) x₀` of
`D_j ∖ (K ∪ A)`. -/
def Connection (h : Pt 2 → ℝ) (n : ℕ) (w : Pt 2) (j : Fin 3) (x₀ x₁ : Pt 2) : Prop :=
  x₀ ∈ connSet h n w j ∩ midThird w n j ∧ (∃ k ∈ cube 2 n, ZAdj x₀ k) ∧
    (∃ a ∈ bigSet h (tMax h n), ZAdj x₁ a) ∧
    Relation.ReflTransGen (fun a b => a ∈ connSet h n w j ∩ midThird w n j ∧
      b ∈ connSet h n w j ∩ midThird w n j ∧ ZAdj a b) x₀ x₁

/-- The conclusion of Step 1: a site `w ∈ ∂Q_{2n}` in `A`, and, in one of the three annuli about
`w`, an arc from `Q_n` to `A` whose sites lie in a component `U` of the annulus minus `Q_n ∪ A`
that is adjacent to only one of `A₊` and `A₋`. -/
def OneSidedConnection (h : Pt 2 → ℝ) (n : ℕ) : Prop :=
  ∃ w ∈ outerBoundary (cube 2 (2 * n) : Set (Pt 2)), w ∈ bigSet h (tMax h n) ∧
    ∃ (j : Fin 3) (x₀ x₁ : Pt 2), Connection h n w j x₀ x₁ ∧
    Xor (Adjacent (compOf (connSet h n w j) x₀) (superSet h (tMax h n)))
      (Adjacent (compOf (connSet h n w j) x₀) (subSet h (tMax h n)))

end StationaryHarmonic.Elliptic
