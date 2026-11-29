import Mathlib

/-!
# Definitions

Periodic networks, translation-invariant operators, symbol matrices and determinants, and the
objects of the polynomial-degree and mask argument.

* `Network d ι`: a `ℤ^d`-periodic network with vertex orbits `ι`; `Network.lap` is its weighted
  Laplacian, `Network.Connected` its connectedness.
* `Op d = ℝ[ℤ^d]`: finitely supported translation-invariant operators, acting by `Op.apply`.
* `Network.L`, `Network.D`: the symbol matrix `L(T)` and `D(T) = det L(T)`.
* `IsPolyDeg`, `binomFilter`, `binomPoly`, `maskConst`, `trigPoly`, `Crossing`: the objects of the
  mask and counting argument.
-/

noncomputable section

open Finset

namespace StationaryHarmonic

/-- The lattice `ℤ^d`. -/
abbrev Pt (d : ℕ) := Fin d → ℤ

/-- The box `Q_n = [-n, n]^d ∩ ℤ^d`. -/
def cube (d n : ℕ) : Finset (Pt d) :=
  Fintype.piFinset fun _ => Finset.Icc (-(n : ℤ)) n

/-- The coordinate vector `e_j`. -/
def unitVec {d : ℕ} (j : Fin d) : Pt d := Pi.single j 1

/-! ## Periodic networks -/

/-- A `ℤ^d`-periodic network whose vertex orbits are indexed by `ι`. The vertex `(x, i)` is the
translate by `x` of the orbit representative `i`, and `c i j b` is the total conductance between
`(0, i)` and `(b, j)` (summed over parallel edges, zero for non-neighbours). By invariance the
conductance between `(x, i)` and `(x + b, j)` is also `c i j b`.

Every locally finite graph with a free `ℤ^d` action with finitely many vertex orbits and
invariant positive edge conductances has this form (choose orbit representatives; local
finiteness and finitely many orbits give a finite range `R`). Loops, allowed here, do not affect
harmonicity. -/
structure Network (d : ℕ) (ι : Type) where
  /-- The conductance between `(0, i)` and `(b, j)`. -/
  c : ι → ι → Pt d → ℝ
  /-- A range: every neighbour of `(x, i)` has the form `(x + b, j)` with `b ∈ Q_R`. -/
  R : ℕ
  nonneg : ∀ i j b, 0 ≤ c i j b
  /-- The graph is undirected: the edge from `(0, i)` to `(b, j)` is the edge from `(0, j)` to
  `(-b, i)`, translated. -/
  symm : ∀ i j b, c i j b = c j i (-b)
  finiteRange : ∀ i j b, c i j b ≠ 0 → b ∈ cube d R

namespace Network

variable {d : ℕ} {ι : Type} (G : Network d ι)

/-- Adjacency: positive conductance. -/
def Adj (u v : Pt d × ι) : Prop := 0 < G.c u.2 v.2 (v.1 - u.1)

/-- The network is connected. -/
def Connected : Prop := ∀ u v, Relation.ReflTransGen G.Adj u v

/-- The weighted Laplacian `Δh(v) = Σ_w c(v, w) (h(w) - h(v))`. `Δh(v) = 0` says that `h(v)` is
the conductance-weighted average of the values at the neighbours of `v`. -/
def lap [Fintype ι] (h : Pt d × ι → ℝ) (v : Pt d × ι) : ℝ :=
  ∑ j, ∑ b ∈ cube d G.R, G.c v.2 j b * (h (v.1 + b, j) - h v)

end Network

/-! ## Translation-invariant operators -/

/-- Finitely supported translation-invariant operators on functions `ℤ^d → ℝ`: the group algebra
`ℝ[ℤ^d]`, in which `single b s` stands for `s T^b`, where `T^b f (x) = f (x + b)`. -/
abbrev Op (d : ℕ) := AddMonoidAlgebra ℝ (Pt d)

namespace Op

variable {d : ℕ}

/-- The action `(S f)(x) = Σ_b S_b f(x + b)`. -/
def apply (S : Op d) (f : Pt d → ℝ) (x : Pt d) : ℝ :=
  ∑ b ∈ S.coeff.support, S.coeff b * f (x + b)

/-- `S` is symmetric: `S_b = S_{-b}`. -/
def IsSymm (S : Op d) : Prop := ∀ b, S.coeff b = S.coeff (-b)

/-- The complex symbol `θ ↦ Σ_b S_b e^{i b·θ}`. -/
def csymbol (S : Op d) (θ : Fin d → ℝ) : ℂ :=
  ∑ b ∈ S.coeff.support,
    (S.coeff b : ℂ) * Complex.exp (Complex.I * ((∑ k, (b k : ℝ) * θ k : ℝ) : ℂ))

/-- The real symbol `θ ↦ Σ_b S_b cos(b·θ)`; for symmetric `S` it equals `csymbol`. -/
def symbol (S : Op d) (θ : Fin d → ℝ) : ℝ :=
  ∑ b ∈ S.coeff.support, S.coeff b * Real.cos (∑ k, (b k : ℝ) * θ k)

end Op

/-! ## The determinant reduction -/

namespace Network

variable {d : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (G : Network d ι)

/-- The symbol matrix `L(T)`, `L_ij = d_i δ_ij - Σ_b c_ij(b) T^b` with `d_i = Σ_{j,b} c_ij(b)`,
so that `Σ_j L_ij(T) h_j = -Δh(·, i)` for the orbit fields `h_j(x) = h(x, j)`. -/
def L : Matrix ι ι (Op d) := fun i j =>
  (if i = j then AddMonoidAlgebra.single 0 (∑ j', ∑ b ∈ cube d G.R, G.c i j' b) else 0) -
    ∑ b ∈ cube d G.R, AddMonoidAlgebra.single b (G.c i j b)

/-- `D(T) = det L(T)`. -/
def D : Op d := G.L.det

end Network

/-! ## Mask, filter and count -/

/-- `IsPolyDeg D J`: `J : ℤ^d → ℝ` is a polynomial function of total degree at most `D`,
characterised by finite differences. Degree `0` means constant, and degree at most `D + 1` means
that every difference `x ↦ J (x + b) - J x` has degree at most `D`. -/
def IsPolyDeg {d : ℕ} : ℕ → (Pt d → ℝ) → Prop
  | 0, J => ∀ x y, J x = J y
  | D + 1, J => ∀ b, IsPolyDeg D fun x => J (x + b) - J x

/-- The binomial filter `K(S) = Σ_{ℓ<r} C(m,ℓ) S^ℓ (1 - S)^{m-ℓ}`. -/
def binomFilter {d : ℕ} (S : Op d) (m r : ℕ) : Op d :=
  ∑ ℓ ∈ Finset.range r, (m.choose ℓ : ℝ) • (S ^ ℓ * (1 - S) ^ (m - ℓ))

/-- The scalar polynomial `K(y) = Σ_{ℓ<r} C(m,ℓ) y^ℓ (1 - y)^{m-ℓ}`. -/
def binomPoly (m r : ℕ) (y : ℝ) : ℝ :=
  ∑ ℓ ∈ Finset.range r, (m.choose ℓ : ℝ) * y ^ ℓ * (1 - y) ^ (m - ℓ)

/-- The interpolation constant `A = 2 (8eN/k)^k` of the mask. -/
def maskConst (N k : ℕ) : ℝ := 2 * (8 * Real.exp 1 * N / k) ^ k

/-- A real trigonometric polynomial of degree at most `l` with period `M`:
`t ↦ Re Σ_{|κ| ≤ l} α_κ e^{2πiκt/M}`. -/
def trigPoly (M l : ℕ) (α : ℤ → ℂ) (t : ℝ) : ℝ :=
  (∑ κ ∈ Finset.Icc (-(l : ℤ)) l,
    α κ * Complex.exp (2 * Real.pi * Complex.I * (κ : ℂ) * (t : ℂ) / (M : ℂ))).re

/-- The edge from `x` to `x + e_j` is an `a`-crossing of `f`: one endpoint value is at most `-a`
and the other at least `a`. -/
def Crossing {d : ℕ} (a : ℝ) (f : Pt d → ℝ) (j : Fin d) (x : Pt d) : Prop :=
  (f x ≤ -a ∧ a ≤ f (x + unitVec j)) ∨ (a ≤ f x ∧ f (x + unitVec j) ≤ -a)

instance Crossing.decidable {d : ℕ} (a : ℝ) (f : Pt d → ℝ) (j : Fin d) (x : Pt d) :
    Decidable (Crossing a f j x) := by
  unfold Crossing; infer_instance

end StationaryHarmonic
