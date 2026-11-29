import StationaryHarmonic.Lattice.Defs

/-!
# Definitions for Section 5 (Theorem 1.5(a) and Theorem 1.6)

The Planarity files give a proof of Theorem 1.5(a) of *Stationary harmonic functions on lattices
are constant* (Section 5.1), and formalize Section 5.3 (Theorem 1.6). The numbers in these files
(Lemma 5.1, Lemma 5.2, (5.1), …) are those of the text this proof was first written from, not of
the paper. Section 5.3 reuses `Lattice/Levels.lean`, `Lattice/Correction.lean` and
`Lattice/Theorem16.lean` (same construction and proofs). Everything in `Homogenization/Defs.lean`
and `Lattice/Defs.lean` is reused; this file adds what Section 5.1 needs.

Faces of `ℤ²` are the unit squares `z + [0, 1]²`, indexed by their lower-left corner `z ∈ ℤ²`
(as in `Homogenization.faces` and `Homogenization.faceVertex`). Conductances are `c x j` on the edge `{x, x + e_j}`.

| Definition | Paper |
| --- | --- |
| `gridGraph` | the nearest-neighbour graph of `ℤ²` (paths, cycles) |
| `extComp` | the component of a site in `{h > M}` or in `{h < -M}` (Lemma 5.1, Step 2) |
| `UnbddOnComps` | the conclusion of Step 1 of the proof of Lemma 5.1 |
| `ThreeComps` | a finite connected subset of `{|h| ≤ M}` with neighbours in three distinct components of `{h > M}` and `{h < -M}` (Lemma 5.1, Step 2) |
| `sqBox`, `SqEvent`, `countW` | the square `z + {1, …, ℓ}²`; "it contains such a subset together with three of its neighbours in distinct components"; the number `w` (Lemma 5.1, Step 2) |
| `contractEdges` | the edges of the bipartite graph obtained by contracting disjoint connected sets (Lemma 5.1, Step 2) |
| `leftFace`, `rightFace`, `edgeCond` | the faces `L`, `R` to the left and right of the edge from `x` to `y`, and `a(x, y)` (Lemma 5.2) |
| `DualEq` | (5.1): `g(L) - g(R) = a(x, y)(h(y) - h(x))` for every edge from `x` to `y` |
| `rect`, `RectDisjoint` | the rectangle `T_{x,y}` with opposite corners `(h(x), g(R))` and `(h(y), g(L))`; the rectangles have disjoint interiors (Lemma 5.2) |
| `UpCross` | the edge from `x` to `y` crosses `t` with `h(x) < t < h(y)` (proof of Lemma 5.2) |
| `IsMarked`, `boxB`, `markedIn`, `bigIncr` | marked sites, `B_r = (0, s) + [-r, r]²`, the marked `x ∈ Q_n` with `z_x = (h(x), g(F_x))` in a set, and `b_n` (proof of Theorem 1.5) |
-/

noncomputable section

open Finset MeasureTheory

namespace StationaryHarmonic.Planarity

export StationaryHarmonic.Homogenization (CHarmonic CondBounds condLap ZAdj ZConnected e₁ e₂ shiftF shiftC
  evalZ faces faceVertex mu uLin parent ValidDirs stdDirs)
export StationaryHarmonic.Lattice (compOf OmegaU PU Marked HasTop level sameCell piece ellMin amp hLev
  levIdx shiftU starY corrJ corrJFuel corrCond)

open StationaryHarmonic.Homogenization StationaryHarmonic.Lattice

/-! ## Section 5.1: the square lattice -/

/-- The nearest-neighbour graph of `ℤ²`: `x ∼ y` iff `y = x ± e_j`. -/
def gridGraph : SimpleGraph (Pt 2) where
  Adj := ZAdj
  symm := ⟨fun x y hxy => by
    obtain ⟨j, h⟩ := hxy
    exact ⟨j, h.elim (fun h => Or.inr (by rw [h]; abel)) (fun h => Or.inl (by rw [h]; abel))⟩⟩
  loopless := ⟨fun x hx => by
    obtain ⟨j, h | h⟩ := hx
    · have := congrFun h j; simp [unitVec] at this
    · have := congrFun h j; simp [unitVec] at this; omega⟩

/-- The component of the site `y` in `{h > M}` if `h(y) > M`, and in `{h < -M}` otherwise
(Lemma 5.1, Step 2: "the components of the sets `{h > M}` and `{h < -M}`"). -/
def extComp (h : Pt 2 → ℝ) (M : ℝ) (y : Pt 2) : Set (Pt 2) :=
  if M < h y then compOf {x | M < h x} y else compOf {x | h x < -M} y

/-- The conclusion of Step 1 of the proof of Lemma 5.1: for every `t ∈ ℝ`, `h` is unbounded above
on every component of `{h > t}`, and unbounded below on every component of `{h < t}`. -/
def UnbddOnComps (h : Pt 2 → ℝ) : Prop :=
  (∀ (t : ℝ) (x : Pt 2), t < h x → ¬ BddAbove (h '' compOf {y | t < h y} x)) ∧
    ∀ (t : ℝ) (x : Pt 2), h x < t → ¬ BddBelow (h '' compOf {y | h y < t} x)

/-- `S` is a finite connected subset of `{|h| ≤ M}`, and `y₀, y₁, y₂` are neighbours of `S` in
three distinct components of the sets `{h > M}` and `{h < -M}` (Lemma 5.1, Step 2). -/
def ThreeComps (h : Pt 2 → ℝ) (M : ℝ) (S : Finset (Pt 2)) (y : Fin 3 → Pt 2) : Prop :=
  ZConnected (S : Set (Pt 2)) ∧ (∀ x ∈ S, |h x| ≤ M) ∧
    (∀ i, M < |h (y i)| ∧ ∃ x ∈ S, ZAdj x (y i)) ∧
    Pairwise fun i j => extComp h M (y i) ≠ extComp h M (y j)

/-- The square `z + {1, …, ℓ}²`. -/
def sqBox (z : Pt 2) (ℓ : ℕ) : Finset (Pt 2) :=
  Fintype.piFinset fun i => Finset.Icc (z i + 1) (z i + ℓ)

/-- The square `z + {1, …, ℓ}²` contains a subset `S` as in `ThreeComps` together with three of its
neighbours in distinct components (Lemma 5.1, Step 2). -/
def SqEvent (h : Pt 2 → ℝ) (M : ℝ) (ℓ : ℕ) (z : Pt 2) : Prop :=
  ∃ (S : Finset (Pt 2)) (y : Fin 3 → Pt 2),
    S ⊆ sqBox z ℓ ∧ (∀ i, y i ∈ sqBox z ℓ) ∧ ThreeComps h M S y

open Classical in
/-- The number `w` of the `k²` squares `ℓa + {1, …, ℓ}²`, `a ∈ {0, …, k-1}²`, of side `ℓ` dividing
`{1, …, kℓ}²` that contain such a subset together with three of its neighbours in distinct
components (Lemma 5.1, Step 2). -/
def countW (h : Pt 2 → ℝ) (M : ℝ) (k ℓ : ℕ) : ℕ :=
  ((Fintype.piFinset fun _ : Fin 2 => Finset.range k).filter fun a =>
    SqEvent h M ℓ fun i => (ℓ : ℤ) * (a i : ℤ)).card

open Classical in
/-- The edges of the bipartite graph obtained by contracting each set `A i` to a vertex and joining
`i ∈ W` to `j ∉ W` when `A i` and `A j` are adjacent (Lemma 5.1, Step 2). Each edge is the pair
`(i, j)` with `i ∈ W`. -/
def contractEdges {ι : Type*} [Fintype ι] (A : ι → Finset (Pt 2)) (W : Set ι) : Finset (ι × ι) :=
  univ.filter fun p => p.1 ∈ W ∧ p.2 ∉ W ∧ ∃ a ∈ A p.1, ∃ b ∈ A p.2, ZAdj a b

/-- The face `L` to the left of the edge from `x` to a neighbour `y` (Lemma 5.2). -/
def leftFace (x y : Pt 2) : Pt 2 :=
  if y = x + e₁ then x else if y = x + e₂ then x - e₁ else if y = x - e₁ then x - e₁ - e₂
  else x - e₂

/-- The face `R` to the right of the edge from `x` to a neighbour `y` (Lemma 5.2). -/
def rightFace (x y : Pt 2) : Pt 2 :=
  if y = x + e₁ then x - e₂ else if y = x + e₂ then x else if y = x - e₁ then x - e₁
  else x - e₁ - e₂

/-- The conductance `a(x, y)` of the edge between neighbours `x` and `y`. -/
def edgeCond (c : Pt 2 → Fin 2 → ℝ) (x y : Pt 2) : ℝ :=
  if y = x + e₁ then c x 0 else if y = x + e₂ then c x 1 else if y = x - e₁ then c y 0
  else c y 1

/-- (5.1): `g(L) - g(R) = a(x, y)(h(y) - h(x))` for every edge from `x` to `y`, where `L` and `R` are
the faces to its left and right. -/
def DualEq (c : Pt 2 → Fin 2 → ℝ) (h g : Pt 2 → ℝ) : Prop :=
  ∀ x y, ZAdj x y → g (leftFace x y) - g (rightFace x y) = edgeCond c x y * (h y - h x)

/-- The rectangle `T_{x,y} ⊆ ℝ²` with opposite corners `(h(x), g(R))` and `(h(y), g(L))`
(Lemma 5.2). -/
def rect (h g : Pt 2 → ℝ) (x y : Pt 2) : Set (ℝ × ℝ) :=
  Set.uIcc (h x) (h y) ×ˢ Set.uIcc (g (rightFace x y)) (g (leftFace x y))

/-- The rectangles `T_e` of distinct edges `e` have disjoint interiors (Lemma 5.2). -/
def RectDisjoint (h g : Pt 2 → ℝ) : Prop :=
  ∀ x y x' y', ZAdj x y → ZAdj x' y' → s(x, y) ≠ s(x', y') →
    Disjoint (interior (rect h g x y)) (interior (rect h g x' y'))

/-- The edge from `x` to `y` crosses `t` with `h(x) < t < h(y)`; its dual is then oriented from the
face `R` on its right to the face `L` on its left (proof of Lemma 5.2). -/
def UpCross (h : Pt 2 → ℝ) (t : ℝ) (x y : Pt 2) : Prop := ZAdj x y ∧ h x < t ∧ t < h y

/-- `x` is marked: `-1 < h(x) < 0` and `h(x + e₁) > 1` (proof of Theorem 1.5). -/
def IsMarked (h : Pt 2 → ℝ) (x : Pt 2) : Prop := -1 < h x ∧ h x < 0 ∧ 1 < h (x + e₁)

/-- The square `B_r = (0, s) + [-r, r]²` (proof of Theorem 1.5, Step 1). -/
def boxB (s r : ℝ) : Set (ℝ × ℝ) := Set.Icc (-r) r ×ˢ Set.Icc (s - r) (s + r)

open Classical in
/-- The marked sites `x ∈ Q_n` with `z_x = (h(x), g(F_x)) ∈ B`, where `F_x = x + [0, 1]²` is the face
with corner `x` (proof of Theorem 1.5). -/
def markedIn (h g : Pt 2 → ℝ) (n : ℕ) (B : Set (ℝ × ℝ)) : Finset (Pt 2) :=
  (cube 2 n).filter fun x => IsMarked h x ∧ (h x, g x) ∈ B

open Classical in
/-- `b_n`: the number of edges `{x, y}` in `Q_{n+1}` with `|h(y) - h(x)| > √n`, each edge counted as
`(x, j)` with `y = x + e_j` (proof of Theorem 1.5, Step 2). -/
def bigIncr (h : Pt 2 → ℝ) (n : ℕ) : ℕ :=
  ((cube 2 (n + 1) ×ˢ (univ : Finset (Fin 2))).filter fun p =>
    p.1 + unitVec p.2 ∈ cube 2 (n + 1) ∧ Real.sqrt n < |h (p.1 + unitVec p.2) - h p.1|).card

end StationaryHarmonic.Planarity
