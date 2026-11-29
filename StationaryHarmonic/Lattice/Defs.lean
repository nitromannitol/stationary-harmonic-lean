import StationaryHarmonic.Homogenization.Defs
import StationaryHarmonic.Determinant

/-!
# Definitions for the `Lattice` formalization of Sections 2 to 5

Source: *Stationary harmonic functions on lattices are constant*. Numbers such as "Lemma 4.2" or
"(3.1)" refer to the paper. The numbers Lemma 5.1 to Lemma 5.5 and (5.1), (5.2) in this file are
those of the text from which the proof of Theorem 1.5(a) in `Signs.lean`, `Superlevel.lean`,
`Polygon.lean` and `Affine.lean` was first written, not of the paper. Everything in
`Homogenization/Defs.lean` is reused (the vocabulary used by Lattice statements is exported into the
namespace `StationaryHarmonic.Lattice` below); this file adds only what the statements and proofs
of the `Lattice` files need.

| Definition | Paper |
| --- | --- |
| `lapN` | the Laplacian `Δ` of `ℤ^d` as an operator, `Δ = -(2d)⁻¹ L` with `L = lapOp d` |
| `extK` | the constant `K = 3^{d/2} · 4(d+1)` of (2.2) |
| `phiCheb` | `φ(s) = ‖𝒯_{|n|}(I + sΔ) v‖²_{L̲²(Q_N^d)}` (proof of Lemma 2.2, Step 2) |
| `mGrowth`, `bigSet` | `m = ⌊pρN/2⌋` and `E = {x ∈ Q_{3N} : |u(x)| > e^{bpN}}` (proof of Theorem 1.2) |
| `FinSupp`, `ip` | finitely supported functions and `⟨f, g⟩_{ℓ²(ℤ^d)} = Σ_x f(x) g(x)` (Section 4) |
| `transl` | the translation `T_y f = f(· + y)` as an operator (Section 4) |
| `qEdges`, `qRev`, `crsfChoices`, `crsfSucc`, `crsfCycles`, `crsfDisp`, `crsfWeight` | the directed edges of `G/ℤ^d`, their reversal, the choices of one edge out of every vertex (oriented cycle-rooted spanning forests), their cycles, the displacements `y_C` and the weights `a(F)` (proof of Lemma 4.1, (4.1)) |
| `IsQCycle`, `qDisp` | an oriented cycle of `G/ℤ^d` and its displacement (proof of Lemma 4.1) |
| `IsCoercive` | `⟨Sg, g⟩ ≥ θ Σ_j ‖g(· + e_j) - g‖²` for finitely supported `g` (Lemma 4.1) |
| `extraL`, `extraM` | `L = aS + dΔ` and `M = I - L/q` (proof of Lemma 4.2) |
| `chebM`, `appendPt`, `extQ` | `𝒯_n(M)`, the site `(x, z) ∈ ℤ^{d+q}`, and `ṽ(x, z) = (𝒯_{|z₁+⋯+z_q|}(M) v)(x)` (Lemma 4.2) |
| `score4`, `scoreSite`, `scoreFace` | `-Σ_k s_k s_{k+1}` for the sign lists of (5.1) and (5.2) (Lemma 5.1; the Lean names are not the paper's) |
| `compOf` | the component of a site in a set of sites of `ℤ²` (Lemma 5.3) |
| `bdotR`, `bPhi`, `normZ` | `b · x`, `b · Φ(x)` and `|x|` for `x ∈ ℤ²` (Lemmas 5.3, 5.4) |
| `spanFns`, `combo` | the functions `1, Φ₁, Φ₂, h` spanning `𝒱`, and the element `Σ_i a_i f_i` (Lemma 5.5) |
| `restrictMap`, `starPts` | restriction of `span{f₁, …, f₄}` to finitely many sites; a site with its four neighbours (Lemma 5.5) |
| `corrJ`, `corrCond` | the current `J` and the conductances of the proof of the correction lemma (Lemma 5.3 of the paper) |
| `levIdx`, `OmegaU`, `PU`, `Marked`, `HasTop`, `level`, `sameCell`, `piece`, `ellMin`, `amp`, `hLev`, `shiftU`, `starY` | the construction of the proof of Theorem 1.6 |
| `Plane`, `IsPolygonal`, `PlaneEmbedding`, `Planar`, `PolygonalPlaneEmbedding`, `trace`, `IsFace`, `Incident`, `FaceBound` | plane embeddings, planarity, polygonal drawings and their faces, adapted from `UCPlanar/Support/Planar.lean` (nitromannitol/Unique-Continuation-Planar) and `LatticeProb/Topology/Polygonal.lean` |
| `PeriodicGraph`, `PeriodicPlaneGraph` | periodic plane graphs, adapted from `UCPlanar/Support/Periodic.lean` (Section 1.6, first extension) |
| `GraphHarmonic`, `GraphCondBounds` | harmonic functions and symmetric conductances in `[λ⁻¹, λ]` on a graph |
| `cayleySteps`, `cayleyGraph`, `CayleyHarmonic` | Cayley graphs of `ℤ²` (Section 1.6, second extension) |
-/

noncomputable section

open Finset MeasureTheory

namespace StationaryHarmonic.Lattice

export StationaryHarmonic.Homogenization (evalZ l2Norm avgL2 linfNorm SignPair edgesIn AtLeastFraction condLap
  CHarmonic shiftF shiftC CondBounds lapOp PolyApprox chebOp chebExt extPt ZAdj ZConnected e₁ e₂
  AltSite AltFace interiorSites faces faceVertex Collinear3 euclNorm incrField shiftI Sublinear
  ValidDirs stdDirs parent mu uLin)

open StationaryHarmonic.Homogenization LSA

variable {d : ℕ}

/-! ## Section 2 -/

/-- The Laplacian `Δ` of `ℤ^d` (Section 1) as an operator: `Δ = -(2d)⁻¹ L`, where
`L = lapOp d = Σ_j (2I - T^{e_j} - T^{-e_j})`. Its action is `LSA.discreteLaplacian`
(`lapN_apply`, `Lattice/Analyticity.lean`). -/
def lapN (d : ℕ) : Op d := (-(2 * (d : ℝ))⁻¹) • lapOp d

/-- The constant `K = 3^{d/2} · 4(d+1)` of (2.2). -/
def extK (d : ℕ) : ℝ := (3 : ℝ) ^ ((d : ℝ) / 2) * (4 * ((d : ℝ) + 1))

/-- `φ(s) = ‖𝒯_{|n|}(I + sΔ) v‖²_{L̲²(Q_N^d)}` (proof of Lemma 2.2, Step 2). Here
`chebOp (lapN d) s |n| = 𝒯_{|n|}(I + sΔ)`. -/
def phiCheb (v : Pt d → ℝ) (N : ℝ) (n : ℤ) (s : ℝ) : ℝ :=
  avgL2 (cube d ⌊N⌋₊) ((chebOp (lapN d) s |n|).apply v) ^ 2

/-! ## Section 3 -/

/-- `m = ⌊pρN/2⌋` (proof of Theorem 1.2). -/
def mGrowth (p ρ N : ℝ) : ℕ := ⌊p * ρ * N / 2⌋₊

/-- The set `E = {x ∈ Q_{3N} : |u(x)| > e^{bpN}}`, with `b = (ρ log 2)/8` (proof of Theorem 1.2). -/
def bigSet (ρ p N : ℝ) (u : Pt d → ℝ) : Finset (Pt d) :=
  (cube d ⌊3 * N⌋₊).filter fun x => Real.exp (ρ * Real.log 2 / 8 * p * N) < |u x|

/-! ## Section 4 -/

/-- `g` is finitely supported. -/
def FinSupp (g : Pt d → ℝ) : Prop := (Function.support g).Finite

/-- `⟨f, g⟩_{ℓ²(ℤ^d)} = Σ_x f(x) g(x)` (used for finitely supported `f` or `g`). -/
def ip (f g : Pt d → ℝ) : ℝ := ∑ᶠ x, f x * g x

/-- The translation `T_y f = f(· + y)`, as an operator. -/
def transl (y : Pt d) : Op d := AddMonoidAlgebra.single y 1

/-- Coercivity with constant `θ` (Lemma 4.1):
`⟨Sg, g⟩ ≥ θ Σ_j ‖g(· + e_j) - g‖²_{ℓ²(ℤ^d)}` for every finitely supported `g`. -/
def IsCoercive (S : Op d) (θ : ℝ) : Prop :=
  ∀ g : Pt d → ℝ, FinSupp g →
    θ * ∑ j : Fin d, ∑ᶠ x, (g (x + unitVec j) - g x) ^ 2 ≤ ip (S.apply g) g

/-- The directed edges of the quotient graph `G/ℤ^d` (proof of Lemma 4.1): the triples
`e = (i, y, k)` with `a((0,i),(y,k)) > 0`, that is, the edges of `G` from the orbit of `(0,i)` to the
orbit of `(y,k)`, with displacement `y` (the same set as `LSA.EnergyAux.edges`). An edge of `G/ℤ^d`
is a pair `{e, qRev e}`; loops and multiple edges occur. -/
def qEdges {ι : Type} [Fintype ι] (G : Network d ι) : Finset (ι × Pt d × ι) :=
  (univ ×ˢ cube d G.R ×ˢ univ).filter fun e => 0 < G.c e.1 e.2.2 e.2.1

/-- The reversal `(i, y, k) ↦ (k, -y, i)` of a directed edge of `G/ℤ^d`. -/
def qRev {ι : Type} (e : ι × Pt d × ι) : ι × Pt d × ι := (e.2.2, -e.2.1, e.1)

/-- The choices `σ` of one directed edge `σ(i)` of `G/ℤ^d` out of every vertex `i`. Each is an
oriented cycle-rooted spanning forest (the edges `σ(i)`, oriented away from `i`), possibly with
degenerate cycles (an edge followed by its reversal, or a loop of `G`), whose displacement is `0`. -/
def crsfChoices {ι : Type} [Fintype ι] [DecidableEq ι] (G : Network d ι) :
    Finset (ι → ι × Pt d × ι) :=
  Fintype.piFinset fun i => (qEdges G).filter fun e => e.1 = i

/-- The successor `i ↦` the endpoint of `σ(i)`. -/
def crsfSucc {ι : Type} (σ : ι → ι × Pt d × ι) (i : ι) : ι := (σ i).2.2

open Classical in
/-- The cycles of `σ`: the orbits of the periodic points of `crsfSucc σ`, as sets of vertices. -/
def crsfCycles {ι : Type} [Fintype ι] (σ : ι → ι × Pt d × ι) : Finset (Finset ι) :=
  (univ.filter fun i => ∃ n, 0 < n ∧ (crsfSucc σ)^[n] i = i).image fun i =>
    univ.filter fun j => ∃ n, (crsfSucc σ)^[n] i = j

/-- The displacement `y_C = Σ_{i ∈ C} y(σ(i))` of a cycle `C` of `σ` (along a lift to `G`). -/
def crsfDisp {ι : Type} (σ : ι → ι × Pt d × ι) (C : Finset ι) : Pt d := ∑ i ∈ C, (σ i).2.1

/-- The weight `a(F) = Π_i a(σ(i))`, the product of the conductances of the edges. -/
def crsfWeight {ι : Type} [Fintype ι] (G : Network d ι) (σ : ι → ι × Pt d × ι) : ℝ :=
  ∏ i, G.c (σ i).1 (σ i).2.2 (σ i).2.1

/-- An oriented cycle of `G/ℤ^d`: directed edges `e₁, …, e_n` (`n ≥ 1`), each ending where the next
begins (cyclically), with distinct starting vertices; for `n = 2` the second edge is not the reversal
of the first (which would traverse one edge twice). -/
structure IsQCycle {ι : Type} [Fintype ι] (G : Network d ι) (w : List (ι × Pt d × ι)) : Prop where
  ne_nil : w ≠ []
  mem : ∀ e ∈ w, e ∈ qEdges G
  chain : List.IsChain (fun e e' => e.2.2 = e'.1) w
  close : (w.getLast ne_nil).2.2 = (w.head ne_nil).1
  nodup : (w.map Prod.fst).Nodup
  not_back : ∀ e e', w = [e, e'] → e' ≠ qRev e

/-- The displacement of a cycle (or walk) of `G/ℤ^d`: the sum of the displacements of its edges. -/
def qDisp {ι : Type} (w : List (ι × Pt d × ι)) : Pt d := (w.map fun e => e.2.1).sum

/-- `L = aS + dΔ` (proof of Lemma 4.2, with `a = (2θ)⁻¹`). -/
def extraL (S : Op d) (a : ℝ) : Op d := a • S + (d : ℝ) • lapN d

/-- `M = I - L/q` (proof of Lemma 4.2). -/
def extraM (S : Op d) (a : ℝ) (q : ℕ) : Op d := 1 - ((q : ℝ)⁻¹) • extraL S a

/-- `𝒯_n(M)`, the Chebyshev polynomial `𝒯_n` (`𝒯_n(cos θ) = cos(nθ)`) evaluated at an operator `M`
(proof of Lemma 4.2). -/
def chebM (M : Op d) (n : ℤ) : Op d := Polynomial.aeval M (Polynomial.Chebyshev.T ℝ n)

/-- The site `(x, z) ∈ ℤ^{d+q}`, with `x ∈ ℤ^d` the old and `z ∈ ℤ^q` the new coordinates. -/
def appendPt {q : ℕ} (x : Pt d) (z : Pt q) : Pt (d + q) := Fin.append x z

/-- The extension of the proof of Lemma 4.2: `ṽ(x, z) = (𝒯_{|z₁+⋯+z_q|}(M) v)(x)` on `ℤ^{d+q}`, the
last `q` coordinates being `z`. -/
def extQ (q : ℕ) (M : Op d) (v : Pt d → ℝ) : Pt (d + q) → ℝ :=
  fun y => (chebM M |∑ k : Fin q, y (Fin.natAdd d k)|).apply v (fun i => y (Fin.castAdd q i))

/-! ## Section 5.1: the square lattice -/

/-- `-Σ_{k=1}^4 s_k s_{k+1}` (`s_5 = s_1`) for a cyclic list of four signs (proof of Lemma 5.1). -/
def score4 (s : Fin 4 → ℝ) : ℝ := -(s 0 * s 1 + s 1 * s 2 + s 2 * s 3 + s 3 * s 0)

/-- `-Σ_k s_k s_{k+1}` for the list of signs of the differences `u(y) - u(x)` at `y = x + e₁, x + e₂, x - e₁,
x - e₂`, in this order, as in (5.1). -/
def scoreSite (u : Pt 2 → ℝ) (x : Pt 2) : ℝ :=
  score4 ![Real.sign (u (x + e₁) - u x), Real.sign (u (x + e₂) - u x),
    Real.sign (u (x - e₁) - u x), Real.sign (u (x - e₂) - u x)]

/-- `-Σ_k s_k s_{k+1}` for the list of signs of the increments of `u` along the boundary of the face
`z + [0, 1]²`, traversed counterclockwise from `z`, as in (5.2). -/
def scoreFace (u : Pt 2 → ℝ) (z : Pt 2) : ℝ :=
  score4 ![Real.sign (u (z + e₁) - u z), Real.sign (u (z + e₁ + e₂) - u (z + e₁)),
    Real.sign (u (z + e₂) - u (z + e₁ + e₂)), Real.sign (u z - u (z + e₂))]

/-- The component of the site `x` in the set `A ⊆ ℤ²` (nearest-neighbour paths in `A`); it is `{x}`
if `x ∉ A`. -/
def compOf (A : Set (Pt 2)) (x : Pt 2) : Set (Pt 2) :=
  {y | Relation.ReflTransGen (fun a b => a ∈ A ∧ b ∈ A ∧ ZAdj a b) x y}

/-- `b · x` for `b ∈ ℝ²` and `x ∈ ℤ²`. -/
def bdotR (b : Fin 2 → ℝ) (x : Pt 2) : ℝ := b 0 * x 0 + b 1 * x 1

/-- `b · Φ(x)` for `b ∈ ℝ²` and a map `Φ : ℤ² → ℝ²`. -/
def bPhi (b : Fin 2 → ℝ) (Φ : Pt 2 → Fin 2 → ℝ) (x : Pt 2) : ℝ := b 0 * Φ x 0 + b 1 * Φ x 1

/-- The Euclidean norm `|x|` of `x ∈ ℤ²`. -/
def normZ (x : Pt 2) : ℝ := euclNorm fun k => (x k : ℝ)

/-- The element `Σ_i a_i f_i` of the span of `f₁, …, f₄` (Lemma 5.5). -/
def combo (f : Fin 4 → Pt 2 → ℝ) (a : Fin 4 → ℝ) : Pt 2 → ℝ := fun y => ∑ i, a i * f i y

/-- The spanning functions `1, Φ₁, Φ₂, h` of the space `𝒱` of the proof of Lemma 5.5. -/
def spanFns (Φ : Pt 2 → Fin 2 → ℝ) (h : Pt 2 → ℝ) : Fin 4 → Pt 2 → ℝ :=
  ![fun _ => 1, fun x => Φ x 0, fun x => Φ x 1, h]

/-- Restriction of `span{f₁, …, f₄}` to the sites `Y₁, …, Y_k`, as the linear map
`a ↦ ((Σ_i a_i f_i)(Y_j))_j`; its range is the restriction of the span (Lemma 5.5). -/
def restrictMap (f : Fin 4 → Pt 2 → ℝ) {k : ℕ} (Y : Fin k → Pt 2) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin k → ℝ) :=
  Matrix.mulVecLin (Matrix.of fun j i => f i (Y j))

/-- A site `x` together with its four neighbours, in the order `x, x + e₁, x + e₂, x - e₁, x - e₂`. -/
def starPts (x : Pt 2) : Fin 5 → Pt 2 := ![x, x + e₁, x + e₂, x - e₁, x - e₂]

/-! ## Section 5.3: dimensions three and higher -/

/-- The recursion `J(x) = -6Δh(x) + Σ_{p(y) = x} J(y)` of the proof of the correction lemma, with fuel `k`; the
children `y` of `x` (`p(y) = x`) are among its six neighbours `x + dir i`. -/
def corrJFuel (dir : Fin 6 → Pt 3) (h : Pt 3 → ℝ) : ℕ → Pt 3 → ℝ
  | 0, _ => 0
  | k + 1, x => -(6 * discreteLaplacian h x) +
      ∑ i : Fin 6, if parent dir h (x + dir i) = x then corrJFuel dir h k (x + dir i) else 0

/-- The current `J(x)` of the proof of the correction lemma, defined "by induction on `⌊log_μ |h(x)|⌋`": the
fuel `⌊log_μ |h(x)|⌋ + 1` suffices when `|h| ≥ 1` and `|h|` grows by `μ` from a child to its parent. -/
def corrJ (dir : Fin 6 → Pt 3) (h : Pt 3 → ℝ) (x : Pt 3) : ℝ :=
  corrJFuel dir h (⌊Real.logb mu |h x|⌋₊ + 1) x

/-- The conductances of the proof of the correction lemma (`c x j` on the edge `{x, x + e_j}`):
`a(x, p(x)) = 1 + J(x)/(h(p(x)) - h(x))` on the edges `{x, p(x)}`, and `1` on the other edges. -/
def corrCond (dir : Fin 6 → Pt 3) (h : Pt 3 → ℝ) (x : Pt 3) (j : Fin 3) : ℝ :=
  if parent dir h x = x + unitVec j then 1 + corrJ dir h x / (h (x + unitVec j) - h x)
  else if parent dir h (x + unitVec j) = x then
    1 + corrJ dir h (x + unitVec j) / (h x - h (x + unitVec j))
  else 1

/-- The family index `i_k ∈ {1, 2, 3}`, `i_k ≡ k + 1` modulo `3`, as the Lean index `k mod 3` (Lean
indices `0, 1, 2` stand for the paper's `1, 2, 3`, as in `uLin`, which is the paper's `v_i`). -/
def levIdx (k : ℕ) : Fin 3 := ⟨k % 3, Nat.mod_lt _ (by norm_num)⟩

/-- The sample space of the proof of Theorem 1.6: the residues `U_k ∈ {0, …, 2^k - 1}`, `k ≥ 0`. -/
abbrev OmegaU := (k : ℕ) → Fin (2 ^ k)

/-- Independent `U_k`, uniform on `{0, …, 2^k - 1}`. -/
def PU : Measure OmegaU :=
  Measure.infinitePi fun k => (PMF.uniformOfFintype (Fin (2 ^ k))).toMeasure

/-- The site `x` is marked at level `k`: `v_{i_k}(x) ≡ U_k` modulo `2^k`. -/
def Marked (U : OmegaU) (k : ℕ) (x : Pt 3) : Prop :=
  (2 : ℤ) ^ k ∣ uLin (levIdx k) x - ((U k : ℕ) : ℤ)

/-- Every site has a highest level at which it is marked. -/
def HasTop (U : OmegaU) : Prop := ∀ x : Pt 3, BddAbove {k | Marked U k x}

/-- The highest level `m(x)` at which `x` is marked (meaningful when `HasTop U`). -/
def level (U : OmegaU) (x : Pt 3) : ℕ := sSup {k | Marked U k x}

/-- `z` lies on the plane `{v_i = v_i(x)}`, `i = i_k`, and in the same piece as `x` of the cut of
this plane by the planes marked at levels `k + 1` and `k + 2` (families `v_{i+1}` and `v_{i+2}`):
for `j = 1, 2`, `v_{i+j}(z)` is not marked at level `k + j` and lies strictly between the same two
consecutive marked values as `v_{i+j}(x)`. -/
def sameCell (U : OmegaU) (k : ℕ) (x z : Pt 3) : Prop :=
  uLin (levIdx k) z = uLin (levIdx k) x ∧
    ∀ j ∈ ({1, 2} : Finset ℕ),
      (uLin (levIdx (k + j)) z - ((U (k + j) : ℕ) : ℤ)) / (2 : ℤ) ^ (k + j) =
          (uLin (levIdx (k + j)) x - ((U (k + j) : ℕ) : ℤ)) / (2 : ℤ) ^ (k + j) ∧
        ¬ Marked U (k + j) z

/-- The set `T` of sites of the piece that contains `x` (Step 1 of the proof of Theorem 1.6). -/
def piece (U : OmegaU) (x : Pt 3) : Set (Pt 3) := {z | sameCell U (level U x) x z}

/-- `ℓ_j = min_{z ∈ T} z_j`. -/
def ellMin (U : OmegaU) (x : Pt 3) (j : Fin 3) : ℤ := sInf ((fun z : Pt 3 => z j) '' piece U x)

/-- The amplitudes `A_0 = 1`, `A_{k+1} = K μ^{3·2^k} A_k`. -/
def amp (K : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => K * mu ^ (3 * 2 ^ k) * amp K k

open Classical in
/-- The function of the proof of Theorem 1.6: with `k = m(x)` and `i = i_k`,
`h(x) = A_k (-1)^{x_{i+1} - ℓ_{i+1}} μ^{x_i - ℓ_i}`; `h ≡ 1` on the event where some site has no
highest level. -/
def hLev (K : ℝ) (U : OmegaU) (x : Pt 3) : ℝ :=
  if HasTop U then
    amp K (level U x) *
      (-1 : ℝ) ^ (x (levIdx (level U x) + 1) - ellMin U x (levIdx (level U x) + 1)) *
      mu ^ (x (levIdx (level U x)) - ellMin U x (levIdx (level U x)))
  else 1

/-- The residues after translating the sites by `z`: `U_k - v_{i_k}(z)` modulo `2^k`. -/
def shiftU (z : Pt 3) (U : OmegaU) : OmegaU := fun k =>
  ⟨((((U k : ℕ) : ℤ) - uLin (levIdx k) z) % ((2 ^ k : ℕ) : ℤ)).toNat, by
    have h2 : (0 : ℤ) < ((2 ^ k : ℕ) : ℤ) := by positivity
    have h1 := Int.emod_lt_of_pos (((U k : ℕ) : ℤ) - uLin (levIdx k) z) h2
    have h0 := Int.emod_nonneg (((U k : ℕ) : ℤ) - uLin (levIdx k) z) h2.ne'
    omega⟩

/-- The set `Y` of a site and its six neighbours (Step 3 of the proof of Theorem 1.6). -/
def starY (x : Pt 3) : Finset (Pt 3) := insert x (univ.image fun i : Fin 6 => x + stdDirs i)

/-! ## Formalization list: planar graphs and Cayley graphs of `ℤ²`

Adapted from nitromannitol/Unique-Continuation-Planar (`UCPlanar/Support/Planar.lean`,
`UCPlanar/Support/Periodic.lean`: the formalization of Bou-Rabee–Cooperman–Ganguly), with the
polygonal sets of nitromannitol/Lattice-Probability (`LatticeProb/Topology/Polygonal.lean`), so that
their proofs can be adapted. The Lean and Mathlib versions are those of this repository. -/

/-- The coordinate plane `ℝ²` (`UCPlanar.Plane`, `LatticeProb.Plane`). -/
abbrev Plane := Fin 2 → ℝ

/-- A finite union of closed segments (`LatticeProb.IsPolygonal`). -/
def IsPolygonal (A : Set Plane) : Prop :=
  ∃ L : List (Plane × Plane), A = ⋃ p ∈ L, segment ℝ p.1 p.2

/-- A plane embedding of a simple graph (`UCPlanar.PlaneEmbedding` without polygonality): the
vertices are distinct points; each edge is a simple arc between its endpoints, the same set of
points in both directions; an arc contains no other vertex; and the arcs of two distinct edges meet
only at common endpoints. -/
structure PlaneEmbedding {V : Type*} (G : SimpleGraph V) where
  /-- The position of a vertex. -/
  pos : V → Plane
  pos_injective : Function.Injective pos
  /-- The arc of an edge. -/
  edge : ∀ {x y}, G.Adj x y → Path (pos x) (pos y)
  edge_injective : ∀ {x y} (h : G.Adj x y), Function.Injective (edge h)
  edge_symm : ∀ {x y} (h : G.Adj x y), Set.range (edge h) = Set.range (edge h.symm)
  vertex_on_edge : ∀ {x y} (h : G.Adj x y) z, pos z ∈ Set.range (edge h) → z = x ∨ z = y
  edge_inter : ∀ {x y u v} (h : G.Adj x y) (k : G.Adj u v),
    ¬ ((x = u ∧ y = v) ∨ (x = v ∧ y = u)) →
    Set.range (edge h) ∩ Set.range (edge k) ⊆ ({pos x, pos y} : Set Plane) ∩ {pos u, pos v}

/-- `G` is planar: it has a plane embedding. -/
def Planar {V : Type*} (G : SimpleGraph V) : Prop := Nonempty (PlaneEmbedding G)

/-- A plane embedding whose arcs are polygonal (`UCPlanar.PlaneEmbedding`). -/
structure PolygonalPlaneEmbedding {V : Type*} (G : SimpleGraph V) extends PlaneEmbedding G where
  edge_polygonal : ∀ {x y} (h : G.Adj x y), IsPolygonal (Set.range (edge h))

/-- The union of the drawn vertices and edges (`UCPlanar.PlaneEmbedding.trace`). -/
def PlaneEmbedding.trace {V : Type*} {G : SimpleGraph V} (E : PlaneEmbedding G) : Set Plane :=
  Set.range E.pos ∪ {p | ∃ x y, ∃ h : G.Adj x y, p ∈ Set.range (E.edge h)}

/-- Faces are the connected components of the complement of the drawing. -/
def PlaneEmbedding.IsFace {V : Type*} {G : SimpleGraph V} (E : PlaneEmbedding G)
    (F : Set Plane) : Prop :=
  ∃ p ∉ E.trace, F = connectedComponentIn E.traceᶜ p

/-- A vertex is incident to a face when its image lies in the frontier of the face. -/
def PlaneEmbedding.Incident {V : Type*} {G : SimpleGraph V} (E : PlaneEmbedding G) (F : Set Plane)
    (x : V) : Prop :=
  E.pos x ∈ frontier F

/-- A uniform bound on the number of vertices incident to a face. -/
def PlaneEmbedding.FaceBound {V : Type*} {G : SimpleGraph V} (E : PlaneEmbedding G) (L : ℕ) :
    Prop :=
  ∀ F, E.IsFace F → {x | E.Incident F x}.Finite ∧ {x | E.Incident F x}.ncard ≤ L

/-- A connected, locally finite graph with a rank-two translation action with finitely many vertex
orbits, and vertex positions on which the action is the translation by the lattice
`period(ℤ²)` (`UCPlanar.PeriodicGraph`). -/
structure PeriodicGraph (V : Type*) where
  /-- The graph. -/
  graph : SimpleGraph V
  locallyFinite : graph.LocallyFinite
  connected : graph.Connected
  /-- The position of a vertex. -/
  pos : V → Plane
  pos_injective : Function.Injective pos
  /-- The lattice of translations is `period(ℤ²)`. -/
  period : Plane ≃ₗ[ℝ] Plane
  /-- The action of `ℤ²`. -/
  shift : Pt 2 → V → V
  shift_zero : ∀ x, shift 0 x = x
  shift_add : ∀ a b x, shift (a + b) x = shift a (shift b x)
  shift_adj : ∀ a x y, graph.Adj (shift a x) (shift a y) ↔ graph.Adj x y
  pos_shift : ∀ a x, pos (shift a x) = pos x + period (fun i => (a i : ℝ))
  /-- Representatives of the vertex orbits. -/
  representatives : Finset V
  covers : ∀ x, ∃ v ∈ representatives, ∃ a, shift a v = x
  finite_squares : ∀ R : ℝ, {x | ∀ i, |pos x i| ≤ R}.Finite
  finite_balls : ∀ x (n : ℕ), {v | graph.edist v x ≤ n}.Finite

attribute [instance] PeriodicGraph.locallyFinite

/-- A periodic graph with a translation-invariant polygonal plane embedding at the given vertex
positions, locally finite, with a uniform bound on the number of vertices and on the diameter of a
face (`UCPlanar.PeriodicPlaneGraph`). -/
structure PeriodicPlaneGraph (V : Type*) extends PeriodicGraph V where
  /-- The drawing. -/
  embedding : PolygonalPlaneEmbedding graph
  embedding_pos : embedding.pos = pos
  edge_shift : ∀ a x y (h : graph.Adj x y),
    Set.range (embedding.edge ((shift_adj a x y).mpr h)) =
      (fun p => p + period (fun i => (a i : ℝ))) '' Set.range (embedding.edge h)
  proper_edges : ∀ R : ℝ, {x | ∃ y, ∃ h : graph.Adj x y,
    ∃ p ∈ Set.range (embedding.edge h), ∀ i, |p i| ≤ R}.Finite
  bounded_faces : ∃ L, embedding.FaceBound L
  face_diameter : ∃ R : ℝ, ∀ F, embedding.IsFace F → ∀ p ∈ F, ∀ q ∈ F, dist p q ≤ R

/-- `h` is harmonic on the locally finite graph `G` for the conductances `c`:
`Σ_{w ∼ v} c(v, w) (h(w) - h(v)) = 0` for every vertex `v`. -/
def GraphHarmonic {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] (c : V → V → ℝ) (h : V → ℝ) :
    Prop :=
  ∀ v, ∑ w ∈ G.neighborFinset v, c v w * (h w - h v) = 0

/-- Symmetric conductances in `[Λ⁻¹, Λ]` on the edges of `G`. -/
def GraphCondBounds {V : Type*} (G : SimpleGraph V) (Λ : ℝ) (c : V → V → ℝ) : Prop :=
  ∀ v w, G.Adj v w → c v w = c w v ∧ Λ⁻¹ ≤ c v w ∧ c v w ≤ Λ

/-- The nonzero steps `±s`, `s ∈ S`, of the Cayley graph of `ℤ²` with generating set `S`. -/
def cayleySteps (S : Finset (Pt 2)) : Finset (Pt 2) := (S ∪ S.image Neg.neg).erase 0

/-- The Cayley graph `Cay(ℤ², S)` as a simple graph: `x ∼ y` if `x ≠ y` and `y - x = ±s` with
`s ∈ S` (`SimpleGraph.fromRel` symmetrizes and removes loops). -/
def cayleyGraph (S : Finset (Pt 2)) : SimpleGraph (Pt 2) :=
  SimpleGraph.fromRel fun x y => y - x ∈ cayleySteps S

/-- `h` is harmonic on `Cay(ℤ², S)` for the conductances `c` (`c x y` on the edge `{x, y}`). -/
def CayleyHarmonic (S : Finset (Pt 2)) (c : Pt 2 → Pt 2 → ℝ) (h : Pt 2 → ℝ) : Prop :=
  ∀ x, ∑ s ∈ cayleySteps S, c x (x + s) * (h (x + s) - h x) = 0

end StationaryHarmonic.Lattice
