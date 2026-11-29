import StationaryHarmonic.Lattice.Defs
import StationaryHarmonic.LSA.Energy
import StationaryHarmonic.Lattice.Coercive.DetCycle
import StationaryHarmonic.Lattice.Coercive.Walks
import StationaryHarmonic.Homogenization.Periodic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Section 4: Lemma 4.1 (`S = det H` is self-adjoint and coercive)

Paper: Section 4 up to the end of the proof of Lemma 4.1: the matrix `H`, `S = det H`, `(adj H) H = SI`,
Lemma 4.1 and its proof by Fourier series, Steps 1–3.

The network `G : Network d ι` has vertices `(x, i) = τ_x o_i`; `H` is `Network.L` and `S = det H` is
`Network.D`. The finite linear combinations of translations are `Op d`. A point `z ∈ 𝕋^d` is written
`z_j = e^{iθ_j}` with `θ : Fin d → ℝ` (as in Homogenization), so that `z^y = ez θ y` and `z_j = ez θ (unitVec j)`;
`H(z)`, obtained from `H` by replacing each translation `f ↦ f(· + y)` by `z^y`, is `Lz G θ`. The
vertex `(0, 1)` of the paper is `(0, i₀)` for a fixed `i₀ : ι`. The integrals over `𝕋^d` against the
uniform probability measure are integrals over `θ ∈ (0, 2π]^d` against `torusMeasure d`.

| Lean | Paper |
| --- | --- |
| `Network.D_apply_eq_zero` (and `Homogenization.lemma_5_1`) | `(adj H) H = SI`, so `S u_i = 0` if `u` is harmonic (reused) |
| `Network.DetAux.csymbol_L`, `Network.DetAux.csymbol_D` | `H(z)`; `det H(z)` is the symbol of `S` (reused) |
| `energy_identity` | Step 1: "expanding the squares shows that `v^*H(z)v = ½ Σ_{i,i',y} a((0,i),(y,i')) |v_i - z^y v_{i'}|²`" |
| `lemma_4_1_step_1` | **Step 1**: `H(z)` is Hermitian and `v^*H(z)v ≥ c (Σ_j |z_j - 1|² |v_1|² + Σ_{i≥2} |v_i - v_1|²)` |
| `lemma_4_1_step_2` | **Step 2**: `det H(z) ≥ c^ℓ Σ_j |z_j - 1|²` |
| `torusMeasure` | the uniform probability measure on `𝕋^d` |
| `fhat` | the Fourier series `ĝ(z) = Σ_x g(x) z^{-x}` |
| `fhat_transl` | Step 3: "turns `g(· + y)` into `z^y ĝ`" |
| `fhat_D` | Step 3: "it turns `Sg` into `det H(z) ĝ`" |
| `parseval_torus` | Step 3: Parseval's identity |
| `lemma_4_1_step_3` | **Step 3**: `⟨Sf, g⟩ = ∫ det H(z) f̂ \overline{ĝ} = ⟨f, Sg⟩` and `⟨Sg, g⟩ ≥ c^ℓ Σ_j ‖g(· + e_j) - g‖²` |
| `lemma_4_1` | **Lemma 4.1**, with `θ = c^ℓ` |

"Self-adjoint on `ℓ²(ℤ^d)`" is stated on finitely supported functions, which are dense in `ℓ²`
(`S` is a finite linear combination of translations, hence bounded).

**Proofs.** `energy_identity` is Homogenization's `PeriodicAux.quad_eq`. Step 1 uses Homogenization's edge bound
(`PeriodicAux.edge_bound`: along an edge, the function `(x, i) ↦ z^x v_i` changes by at most
`(2 v^*H(z)v / c_min)^{1/2}`) and fixed paths (`PeriodicAux.uniform_paths`), then squares and sums.
Step 2 is the paper's change of variables `v = R w` with `R` the identity with column `i₀` replaced by
`s⁻¹ (1, …, 1)`, `s = (Σ_j |z_j - 1|²)^{1/2}`, so that `det R = s⁻¹`; the form `R^* H(z) R` has all
eigenvalues `≥ c`, hence determinant `≥ c^ℓ` (Homogenization's `PeriodicAux.det_lower` with `μ = δ = c`). Step 3
integrates the characters `z^k` (`FourierAux.integral_ez`, via Fubini, `integral_fintype_prod_eq_prod`)
and uses that continuous bounded functions are integrable (`FourierAux.BC`).

**Matrix-tree proof.** The declarations `eq_4_1`, `pairing_crsf`, `D_selfAdjoint`, `cycle_bound`
and `closed_walk_cycles`, with the helpers in `CoerciveAux` and the sub-files
`Lattice/Coercive/Cycles.lean`, `Lattice/Coercive/DetCycle.lean`, `Lattice/Coercive/Walks.lean`, formalize
another proof of Lemma 4.1 (the matrix-tree theorem for line
bundles: Forman, *Determinants of Laplacians on graphs*, Topology 1993; Kenyon, *Spanning forests and
the vector bundle Laplacian*, Ann. Probab. 2011, Theorem 5). They are not used by `lemma_4_1`.
There, `A ↦ A^*` is `Network.DetAux.negE` (`T_y ↦ T_{-y}`), the quotient graph `G/ℤ^d` has the
directed edges `qEdges G`, and (4.1), a display of that proof and not of the paper, is a sum over the choices `σ ∈ crsfChoices G` of one directed
edge out of every vertex, with a factor `1/2` per cycle. Row `i` of `H` is
`Σ_e a_e (δ_i - T_{y_e} δ_{k_e})` (`L_row`); multilinearity of `det` in the rows gives
`S = Σ_σ a(σ) det (I - P_σ)` (`D_expand`), and `det (I - P_σ) = Π_C (I - T_{y_C})` (`D_cycles`);
averaging over reversals of cycles gives (4.1) (`sum_reverse`). The forest of `cycle_bound` is built
by `exists_forest`.
-/

noncomputable section

open Finset Function

namespace StationaryHarmonic.Lattice

open StationaryHarmonic.Network.DetAux (negE)

variable {d : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ### Helpers: the expansion of `det H` (namespace `CoerciveAux`) -/

namespace CoerciveAux

/-- A sum over the edges of `G/ℤ^d` out of `i`, as a sum over all `(b, k)`, when the summand
vanishes on the triples of conductance `0`. -/
theorem sum_out (G : Network d ι) (i : ι) {M : Type*} [AddCommMonoid M]
    (F : ι × Pt d × ι → M) (hF : ∀ e, G.c e.1 e.2.2 e.2.1 = 0 → F e = 0) :
    ∑ e ∈ (qEdges G).filter (fun e => e.1 = i), F e = ∑ b ∈ cube d G.R, ∑ k, F (i, b, k) := by
  rw [qEdges, filter_filter, sum_filter, sum_product, sum_eq_single i]
  · rw [sum_product]
    refine sum_congr rfl fun b _ => sum_congr rfl fun k _ => ?_
    by_cases h : 0 < G.c i k b
    · simp [h]
    · simp only [h, false_and, if_false]
      exact (hF _ (le_antisymm (not_lt.1 h) (G.nonneg _ _ _))).symm
  · intro a _ ha
    refine sum_eq_zero fun p _ => ?_
    simp [ha]
  · intro h; exact absurd (mem_univ i) h

theorem algebraMap_op (r : ℝ) : algebraMap ℝ (Op d) r = AddMonoidAlgebra.single 0 r := rfl

/-- Row `i` of `H`: `H_i = Σ_e a_e (δ_i - T_{y_e} δ_{k_e})` over the edges `e = (i, y_e, k_e)` of
`G/ℤ^d` out of `i`. -/
theorem L_row (G : Network d ι) (i : ι) :
    G.L i = ∑ e ∈ (qEdges G).filter (fun e => e.1 = i),
      algebraMap ℝ (Op d) (G.c e.1 e.2.2 e.2.1) •
        (Pi.single i 1 - Pi.single e.2.2 (transl e.2.1) : ι → Op d) := by
  funext j
  rw [Finset.sum_apply, sum_out G i]
  swap
  · intro e he; simp [he]
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_sub, sum_sub_distrib, Network.L]
  congr 1
  · by_cases h : i = j
    · subst h
      simp only [if_true, Pi.single_eq_same, mul_one]
      simp only [← algebraMap_op, map_sum]
      rw [sum_comm]
    · rw [if_neg h, Pi.single_eq_of_ne (Ne.symm h)]
      simp
  · refine sum_congr rfl fun b _ => ?_
    simp only [Pi.single_apply, mul_ite, mul_zero, sum_ite_eq, mem_univ, if_true]
    rw [algebraMap_op, transl, AddMonoidAlgebra.single_mul_single, zero_add, mul_one]

/-- Expanding `det H` by multilinearity in the rows:
`S = Σ_σ a(σ) det (I - P_σ)`, with `P_σ` the matrix with the single entry `T_{y(σ i)}` in row `i`,
column `crsfSucc σ i`. -/
theorem D_expand (G : Network d ι) :
    G.D = ∑ σ ∈ crsfChoices G, crsfWeight G σ •
      (1 - funMat (crsfSucc σ) (fun i => transl (σ i).2.1)).det := by
  have hL : G.L = fun i => ∑ e ∈ (qEdges G).filter (fun e => e.1 = i),
      algebraMap ℝ (Op d) (G.c e.1 e.2.2 e.2.1) •
        (Pi.single i 1 - Pi.single e.2.2 (transl e.2.1) : ι → Op d) :=
    funext (L_row G)
  have hexp := (Matrix.detRowAlternating : (ι → Op d) [⋀^ι]→ₗ[Op d] Op d).toMultilinearMap.map_sum_finset
    (fun (i : ι) (e : ι × Pt d × ι) => algebraMap ℝ (Op d) (G.c e.1 e.2.2 e.2.1) •
        (Pi.single i 1 - Pi.single e.2.2 (transl e.2.1) : ι → Op d))
    (fun i => (qEdges G).filter (fun e => e.1 = i))
  simp only [AlternatingMap.coe_multilinearMap] at hexp
  rw [Network.D, hL, Matrix.det, hexp]
  refine sum_congr rfl fun σ _ => ?_
  rw [AlternatingMap.map_smul_univ, ← map_prod, algebraMap_smul]
  congr 1
  rw [Matrix.det]
  congr 1
  funext i
  rw [one_sub_funMat_row]
  funext k
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero, crsfSucc]

/-- With `det (I - P_σ) = Π_C (I - T_{y_C})`: `S = Σ_σ a(σ) Π_C (I - T_{y_C})`. -/
theorem D_cycles (G : Network d ι) :
    G.D = ∑ σ ∈ crsfChoices G, crsfWeight G σ • ∏ C ∈ crsfCycles σ, (1 - transl (crsfDisp σ C)) := by
  rw [D_expand]
  refine sum_congr rfl fun σ _ => ?_
  rw [det_one_sub_funMat, ← crsfCycles_eq]
  congr 1
  refine prod_congr rfl fun C _ => ?_
  simp only [transl, crsfDisp]
  rw [AddMonoidAlgebra.prod_single, prod_const_one]


/-- `X_σ = Π_C (I - T_{y_C})`. -/
def crsfX (σ : ι → ι × Pt d × ι) : Op d := ∏ C ∈ crsfCycles σ, (1 - transl (crsfDisp σ C))

theorem negE_transl (y : Pt d) : negE (transl y) = transl (-y) :=
  Network.DetAux.negE_single y 1

theorem transl_neg_mul (y : Pt d) : transl (-y) * transl y = (1 : Op d) := by
  rw [transl, transl, AddMonoidAlgebra.single_mul_single, neg_add_cancel, one_mul,
    AddMonoidAlgebra.one_def]

/-- `(I - T_y)^* (I - T_y) = (I - T_{-y}) + (I - T_y)`. -/
theorem negE_one_sub_mul (y : Pt d) :
    negE (1 - transl y) * (1 - transl y) = (1 - transl (-y)) + (1 - transl y) := by
  rw [map_sub, map_one, negE_transl]
  linear_combination transl_neg_mul y

theorem prod_smul_const {α : Type*} [DecidableEq α] (S : Finset α) (r : ℝ) (Y : α → Op d) :
    ∏ C ∈ S, r • Y C = r ^ S.card • ∏ C ∈ S, Y C := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [prod_insert ha, prod_insert ha, ih, card_insert_of_notMem ha, smul_mul_smul_comm, pow_succ,
      mul_comm r]

/-- Pairing each cycle with its reversal (`revChoice`, an involution preserving the cycles and the
weights and negating the displacements): `Σ_σ a(σ) Π_C (I - T_{y_C}) = Σ_σ a(σ) Π_C ½ (I - T_{y_C})^*
(I - T_{y_C})`. -/
theorem sum_reverse (G : Network d ι) :
    ∑ σ ∈ crsfChoices G, crsfWeight G σ • crsfX σ =
      ∑ σ ∈ crsfChoices G, crsfWeight G σ • ∏ C ∈ crsfCycles σ, (1 / 2 : ℝ) •
        (negE (1 - transl (crsfDisp σ C)) * (1 - transl (crsfDisp σ C))) := by
  set P := (crsfChoices G).sigma fun σ => (crsfCycles σ).powerset
  set c : (ι → ι × Pt d × ι) → ℝ := fun σ => ((2 : ℝ) ^ (crsfCycles σ).card)⁻¹ * crsfWeight G σ
    with hc
  have h1 : ∑ σ ∈ crsfChoices G, crsfWeight G σ • crsfX σ = ∑ p ∈ P, c p.1 • crsfX p.1 := by
    rw [sum_sigma]
    refine sum_congr rfl fun σ _ => ?_
    dsimp only
    rw [sum_const, card_powerset, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    congr 1
    rw [hc]
    push_cast
    field_simp
  have h2 : ∑ p ∈ P, c p.1 • crsfX p.1 = ∑ p ∈ P, c p.1 • crsfX (revChoice p.1 p.2) := by
    refine sum_nbij' (fun p => ⟨revChoice p.1 p.2, p.2⟩) (fun p => ⟨revChoice p.1 p.2, p.2⟩)
      ?_ ?_ ?_ ?_ ?_
    · rintro ⟨σ, A⟩ hp
      obtain ⟨hσ, hA⟩ := mem_sigma.1 hp
      rw [mem_powerset] at hA
      refine mem_sigma.2 ⟨revChoice_mem hσ hA, ?_⟩
      rw [mem_powerset, crsfCycles_revChoice hσ hA]
      exact hA
    · rintro ⟨σ, A⟩ hp
      obtain ⟨hσ, hA⟩ := mem_sigma.1 hp
      rw [mem_powerset] at hA
      refine mem_sigma.2 ⟨revChoice_mem hσ hA, ?_⟩
      rw [mem_powerset, crsfCycles_revChoice hσ hA]
      exact hA
    · rintro ⟨σ, A⟩ hp
      obtain ⟨hσ, hA⟩ := mem_sigma.1 hp
      rw [mem_powerset] at hA
      simp only [revChoice_revChoice hσ hA]
    · rintro ⟨σ, A⟩ hp
      obtain ⟨hσ, hA⟩ := mem_sigma.1 hp
      rw [mem_powerset] at hA
      simp only [revChoice_revChoice hσ hA]
    · rintro ⟨σ, A⟩ hp
      obtain ⟨hσ, hA⟩ := mem_sigma.1 hp
      rw [mem_powerset] at hA
      simp only [revChoice_revChoice hσ hA, hc, crsfCycles_revChoice hσ hA,
        crsfWeight_revChoice hA]
  have h3 : ∀ σ ∈ crsfChoices G, ∑ A ∈ (crsfCycles σ).powerset, crsfX (revChoice σ A) =
      ∏ C ∈ crsfCycles σ, ((1 - transl (-crsfDisp σ C)) + (1 - transl (crsfDisp σ C))) := by
    intro σ hσ
    rw [prod_add]
    refine sum_congr rfl fun A hA => ?_
    rw [mem_powerset] at hA
    rw [crsfX, crsfCycles_revChoice hσ hA]
    rw [prod_congr rfl fun C hC => by rw [crsfDisp_revChoice hC]]
    simp only [apply_ite (fun y => 1 - transl y)]
    rw [prod_ite, filter_mem_eq_inter, inter_eq_right.2 hA, ← sdiff_eq_filter]
  rw [h1, h2, sum_sigma]
  refine sum_congr rfl fun σ hσ => ?_
  dsimp only
  rw [← smul_sum, h3 σ hσ]
  simp_rw [negE_one_sub_mul]
  rw [prod_smul_const, smul_smul, hc]
  congr 1
  rw [one_div, inv_pow, mul_comm]

end CoerciveAux

open CoerciveAux

/-- (4.1), the matrix-tree theorem for line bundles (Forman; Kenyon, Theorem 5) in the instance used:
`S = Σ_F a(F) Π_C (I - T_{y_C})^* (I - T_{y_C})`, written as a sum over the cycle-rooted spanning
forests with oriented cycles, with a factor `1/2` per cycle (see the module docstring). -/
theorem eq_4_1 (G : Network d ι) :
    G.D = ∑ σ ∈ crsfChoices G, crsfWeight G σ •
      ∏ C ∈ crsfCycles σ, (1 / 2 : ℝ) •
        (negE (1 - transl (crsfDisp σ C)) * (1 - transl (crsfDisp σ C))) := by
  rw [D_cycles, ← sum_reverse]
  rfl


/-! ### Helpers: each term of (4.1) is self-adjoint and nonnegative -/

namespace CoerciveAux

/-- (4.1) as `S = Σ_σ a(σ) 2^{-#cycles} X_σ^* X_σ`, with `X_σ = Π_C (I - T_{y_C})` (translations
commute). -/
theorem D_eq_sum_adj (G : Network d ι) :
    G.D = ∑ σ ∈ crsfChoices G, (crsfWeight G σ * (1 / 2 : ℝ) ^ (crsfCycles σ).card) •
      (negE (crsfX σ) * crsfX σ) := by
  rw [eq_4_1]
  refine sum_congr rfl fun σ _ => ?_
  rw [prod_smul_const, prod_mul_distrib, ← map_prod, smul_smul]
  rfl

/-- `⟨S f, g⟩ = Σ_σ a(σ) 2^{-#cycles} ⟨X_σ f, X_σ g⟩` for finitely supported `g`. -/
theorem ip_D (G : Network d ι) (f g : Pt d → ℝ) (hg : FinSupp g) :
    ip (G.D.apply f) g = ∑ σ ∈ crsfChoices G, crsfWeight G σ * (1 / 2 : ℝ) ^ (crsfCycles σ).card *
      ∑ᶠ x, (crsfX σ).apply f x * (crsfX σ).apply g x := by
  set k : (ι → ι × Pt d × ι) → ℝ := fun σ => crsfWeight G σ * (1 / 2 : ℝ) ^ (crsfCycles σ).card
  have h1 : ∀ x, G.D.apply f x * g x =
      ∑ σ ∈ crsfChoices G, k σ * (g x * Op.apply (negE (crsfX σ)) ((crsfX σ).apply f) x) := by
    intro x
    rw [D_eq_sum_adj, Op.apply_sum, Finset.sum_apply, Finset.sum_mul]
    refine sum_congr rfl fun σ _ => ?_
    rw [Op.apply_smul, Pi.smul_apply, Op.apply_mul, smul_eq_mul]
    ring
  rw [ip, finsum_congr h1, finsum_sum_comm]
  · refine sum_congr rfl fun σ _ => ?_
    rw [← mul_finsum,
      LSA.EnergyAux.adjoint _ hg]
    exact congrArg _ (finsum_congr fun x => mul_comm _ _)
  · intro σ _
    exact Function.HasFiniteSupport.mul_right (fun _ => k σ)
      (Function.HasFiniteSupport.mul_left hg _)

end CoerciveAux

/-- Each term of (4.1) is self-adjoint and nonnegative:
`⟨Sg, g⟩ = Σ_σ a(σ) 2^{-#cycles} ‖Π_C (I - T_{y_C}) g‖²` for finitely supported `g`. -/
theorem pairing_crsf (G : Network d ι) (g : Pt d → ℝ) (hg : FinSupp g) :
    ip (G.D.apply g) g = ∑ σ ∈ crsfChoices G, crsfWeight G σ * (1 / 2 : ℝ) ^ (crsfCycles σ).card *
      ∑ᶠ x, ((∏ C ∈ crsfCycles σ, (1 - transl (crsfDisp σ C))).apply g x) ^ 2 := by
  rw [ip_D G g g hg]
  refine sum_congr rfl fun σ _ => ?_
  simp only [crsfX, sq]

/-- `S` is self-adjoint: `⟨Sf, g⟩ = ⟨f, Sg⟩` for finitely supported `f` and `g`. -/
theorem D_selfAdjoint (G : Network d ι) (f g : Pt d → ℝ) (hf : FinSupp f) (hg : FinSupp g) :
    ip (G.D.apply f) g = ip f (G.D.apply g) := by
  rw [ip_D G f g hg]
  have : ip f (G.D.apply g) = ip (G.D.apply g) f := by
    unfold ip; exact finsum_congr fun x => mul_comm _ _
  rw [this, ip_D G g f hf]
  refine sum_congr rfl fun σ _ => ?_
  exact congrArg _ (finsum_congr fun x => mul_comm _ _)


/-! ### Helpers: the bound for one cycle -/

namespace CoerciveAux

omit [Fintype ι] [DecidableEq ι] in
theorem apply_one_sub_transl (y : Pt d) (g : Pt d → ℝ) (x : Pt d) :
    (1 - transl y).apply g x = g x - g (x + y) := by
  rw [Op.apply_sub, Op.apply_one, Pi.sub_apply, transl, Op.apply_single, one_mul]

omit [Fintype ι] [DecidableEq ι] in
/-- Translations are isometries: `‖(I - T_{-y}) g‖ = ‖(I - T_y) g‖`. -/
theorem norm_one_sub_transl_neg (y : Pt d) (g : Pt d → ℝ) :
    ∑ᶠ x, ((1 - transl (-y)).apply g x) ^ 2 = ∑ᶠ x, ((1 - transl y).apply g x) ^ 2 := by
  simp only [apply_one_sub_transl]
  rw [← LSA.EnergyAux.finsum_shift _ y]
  refine finsum_congr fun x => ?_
  rw [add_neg_cancel_right]
  ring

theorem crsfWeight_pos {G : Network d ι} {σ : ι → ι × Pt d × ι} (hσ : σ ∈ crsfChoices G) :
    0 < crsfWeight G σ := by
  classical
  rw [mem_crsfChoices] at hσ
  exact prod_pos fun i _ => (mem_qEdges G).1 (hσ i).1

/-- `⟨S g, g⟩ ≥ 0`, and each term of `pairing_crsf` is nonnegative. -/
theorem term_nonneg (G : Network d ι) {σ : ι → ι × Pt d × ι} (hσ : σ ∈ crsfChoices G)
    (g : Pt d → ℝ) :
    0 ≤ crsfWeight G σ * (1 / 2 : ℝ) ^ (crsfCycles σ).card *
      ∑ᶠ x, ((∏ C ∈ crsfCycles σ, (1 - transl (crsfDisp σ C))).apply g x) ^ 2 :=
  mul_nonneg (mul_nonneg (crsfWeight_pos hσ).le (by positivity))
    (finsum_nonneg fun x => sq_nonneg _)

/-- `⟨S g, g⟩ ≥ 0` (each term of (4.1) is nonnegative). -/
theorem ip_nonneg (G : Network d ι) (g : Pt d → ℝ) (hg : FinSupp g) : 0 ≤ ip (G.D.apply g) g := by
  rw [pairing_crsf G g hg]
  exact sum_nonneg fun _ hσ => term_nonneg G hσ g

end CoerciveAux

/-- Every cycle `C` of `G/ℤ^d` is the only cycle of a cycle-rooted spanning forest `F` (here with
`C` oriented as given), and `‖(I - T_{y_C}) g‖² ≤ a(F)⁻¹ ⟨Sg, g⟩`. -/
theorem cycle_bound (G : Network d ι) (hG : G.Connected) (w : List (ι × Pt d × ι))
    (hw : IsQCycle G w) :
    ∃ σ ∈ crsfChoices G, crsfCycles σ = {(w.map Prod.fst).toFinset} ∧ (∀ e ∈ w, σ e.1 = e) ∧
      ∀ g : Pt d → ℝ, FinSupp g →
        ∑ᶠ x, ((1 - transl (qDisp w)).apply g x) ^ 2 ≤ (crsfWeight G σ)⁻¹ * ip (G.D.apply g) g := by
  classical
  set T := (w.map Prod.fst).toFinset with hT
  have hmemT : ∀ e ∈ w, e.1 ∈ T := fun e he => by
    rw [hT, List.mem_toFinset]; exact List.mem_map_of_mem he
  set n := w.length with hn
  have hpos : 0 < n := List.length_pos_iff.2 hw.ne_nil
  have hchain := List.isChain_iff_getElem.1 hw.chain
  have hclose : (w[n - 1]'(by omega)).2.2 = (w[0]'hpos).1 := by
    have := hw.close
    rwa [List.getLast_eq_getElem, List.head_eq_getElem] at this
  -- every edge of the cycle ends on the cycle
  have hnext : ∀ e ∈ w, e.2.2 ∈ T := by
    intro e he
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 he
    rcases Nat.lt_or_ge (k + 1) n with h | h
    · rw [hchain k h]; exact hmemT _ (List.getElem_mem _)
    · obtain rfl : k = n - 1 := by omega
      rw [hclose]; exact hmemT _ (List.getElem_mem _)
  -- the edge of the cycle out of each of its vertices
  set f : ι → ι × Pt d × ι := fun i => if h : ∃ e ∈ w, e.1 = i then h.choose else (i, 0, i)
    with hfdef
  have hf_w : ∀ e ∈ w, f e.1 = e := by
    intro e he
    have h : ∃ e' ∈ w, e'.1 = e.1 := ⟨e, he, rfl⟩
    simp only [hfdef, dif_pos h]
    exact List.inj_on_of_nodup_map hw.nodup h.choose_spec.1 he h.choose_spec.2
  have hf : ∀ i ∈ T, f i ∈ qEdges G ∧ (f i).1 = i ∧ (f i).2.2 ∈ T := by
    intro i hi
    rw [hT, List.mem_toFinset, List.mem_map] at hi
    obtain ⟨e, he, rfl⟩ := hi
    rw [hf_w e he]
    exact ⟨hw.mem e he, rfl, hnext e he⟩
  have hTne : T.Nonempty := ⟨_, hmemT _ (List.getElem_mem hpos)⟩
  -- a cycle-rooted spanning forest whose only cycle is `w`
  obtain ⟨σ, hσ, hσT, hnper⟩ := exists_forest hG hTne f hf
  have hσw : ∀ e ∈ w, σ e.1 = e := fun e he => by rw [hσT e.1 (hmemT e he), hf_w e he]
  set s := crsfSucc σ
  set v₀ := (w[0]'hpos).1
  have hiter : ∀ m (hm : m < n), s^[m] v₀ = (w[m]'hm).1 := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      rw [iterate_succ_apply', ih (by omega)]
      simp only [s, crsfSucc, hσw _ (List.getElem_mem _)]
      exact hchain m hm
  have hv₀ : v₀ ∈ periodicPts s := by
    refine mem_periodicPts.2 ⟨n, hpos, ?_⟩
    show s^[n] v₀ = v₀
    obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [hm, iterate_succ_apply', hiter m (by omega)]
    simp only [s, crsfSucc, hσw _ (List.getElem_mem _)]
    have : m = n - 1 := by omega
    subst this
    exact hclose
  have hsT : ∀ i ∈ T, s i ∈ T := by
    intro i hi
    rw [hT, List.mem_toFinset, List.mem_map] at hi
    obtain ⟨e, he, rfl⟩ := hi
    simp only [s, crsfSucc, hσw e he]
    exact hnext e he
  have horb : orb s v₀ = T := by
    ext j
    constructor
    · intro hj
      obtain ⟨m, rfl⟩ := mem_orb.1 hj
      induction m with
      | zero => exact hmemT _ (List.getElem_mem _)
      | succ m ih => rw [iterate_succ_apply']; exact hsT _ (ih (iterate_mem_orb s v₀ m))
    · intro hj
      rw [hT, List.mem_toFinset, List.mem_map] at hj
      obtain ⟨e, he, rfl⟩ := hj
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 he
      exact mem_orb.2 ⟨k, hiter k hk⟩
  have hcyc : crsfCycles σ = {T} := by
    rw [crsfCycles_eq]
    ext C
    rw [mem_cycSet, mem_singleton]
    constructor
    · rintro ⟨j, hj, rfl⟩
      have hjT : j ∈ T := by
        by_contra h
        exact hnper j h hj
      rw [← horb] at hjT
      rw [(orb_eq_of_mem hv₀ hjT).2, horb]
    · rintro rfl
      exact ⟨v₀, hv₀, horb⟩
  refine ⟨σ, hσ, hcyc, hσw, fun g hg => ?_⟩
  -- the displacement of the cycle
  have hdisp : crsfDisp σ T = qDisp w := by
    rw [crsfDisp, hT, List.sum_toFinset _ hw.nodup, List.map_map, qDisp]
    congr 1
    refine List.map_congr_left fun e he => ?_
    simp only [Function.comp_apply, hσw e he]
  have hpos_w := crsfWeight_pos hσ
  have hip_nonneg : 0 ≤ ip (G.D.apply g) g := ip_nonneg G g hg
  rw [le_inv_mul_iff₀ hpos_w]
  by_cases hy : qDisp w = 0
  · have : (1 - transl (qDisp w) : Op d) = 0 := by
      rw [hy, transl, ← AddMonoidAlgebra.one_def, sub_self]
    simp only [this, Op.OpAlg.apply_zero_op, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, finsum_zero, mul_zero]
    exact hip_nonneg
  -- the same forest with the cycle reversed
  have hA : ({T} : Finset (Finset ι)) ⊆ crsfCycles σ := by rw [hcyc]
  set σ' := revChoice σ {T}
  have hσ' : σ' ∈ crsfChoices G := revChoice_mem hσ hA
  have hcyc' : crsfCycles σ' = {T} := by rw [crsfCycles_revChoice hσ hA, hcyc]
  have hdisp' : crsfDisp σ' T = -qDisp w := by
    rw [crsfDisp_revChoice (by rw [hcyc]; exact mem_singleton_self T), if_pos (mem_singleton_self T),
      hdisp]
  have hne : σ' ≠ σ := by
    intro h
    apply hy
    have h2 := hdisp'
    rw [h, hdisp] at h2
    have : (2 : ℤ) • qDisp w = 0 := by rw [two_smul]; nth_rewrite 1 [h2]; exact neg_add_cancel _
    exact (smul_eq_zero.1 this).resolve_left two_ne_zero
  rw [pairing_crsf G g hg]
  have hsub : ({σ, σ'} : Finset _) ⊆ crsfChoices G := by
    intro x hx
    rcases mem_insert.1 hx with rfl | hx
    · exact hσ
    · rw [mem_singleton.1 hx]; exact hσ'
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub fun σ'' hσ'' _ => term_nonneg G hσ'' g)
  rw [sum_pair hne.symm, hcyc, hcyc', crsfWeight_revChoice hA, card_singleton, prod_singleton,
    prod_singleton, hdisp, hdisp', norm_one_sub_transl_neg]
  ring_nf
  exact le_rfl


/-! ### Helpers: telescoping -/

namespace CoerciveAux

omit [Fintype ι] [DecidableEq ι] in
theorem hfs_diff_sq {g : Pt d → ℝ} (hg : FinSupp g) (c : Pt d) :
    Function.HasFiniteSupport (fun x => (g (x + c) - g x) ^ 2) :=
  LSA.EnergyAux.sq_hasFiniteSupport ((LSA.EnergyAux.shift_hasFiniteSupport hg c).sub hg)

omit [Fintype ι] [DecidableEq ι] in
/-- Telescoping along displacements `y₁, …, y_m` (translations are isometries):
`‖g(· + Σ_k y_k) - g‖² ≤ 2^m Σ_k ‖(I - T_{y_k}) g‖²`. -/
theorem telescope {g : Pt d → ℝ} (hg : FinSupp g) (ys : List (Pt d)) :
    ∑ᶠ x, (g (x + ys.sum) - g x) ^ 2 ≤
      2 ^ ys.length * (ys.map fun y => ∑ᶠ x, ((1 - transl y).apply g x) ^ 2).sum := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
    have hq : ∑ᶠ x, ((1 - transl y).apply g x) ^ 2 = ∑ᶠ x, (g (x + y) - g x) ^ 2 := by
      refine finsum_congr fun x => ?_
      rw [apply_one_sub_transl]; ring
    have hF1 : Function.HasFiniteSupport fun x => (g (x + y + ys.sum) - g (x + y)) ^ 2 :=
      LSA.EnergyAux.shift_hasFiniteSupport (hfs_diff_sq hg ys.sum) y
    have hF2 := hfs_diff_sq hg y
    have hF1' : Function.HasFiniteSupport fun x => 2 * (g (x + y + ys.sum) - g (x + y)) ^ 2 :=
      hF1.mul_right (fun _ => 2)
    have hF2' : Function.HasFiniteSupport fun x => 2 * (g (x + y) - g x) ^ 2 :=
      hF2.mul_right (fun _ => 2)
    have hshift : ∑ᶠ x, (g (x + y + ys.sum) - g (x + y)) ^ 2 =
        ∑ᶠ x, (g (x + ys.sum) - g x) ^ 2 :=
      LSA.EnergyAux.finsum_shift (fun x => (g (x + ys.sum) - g x) ^ 2) y
    have hq0 : 0 ≤ ∑ᶠ x, (g (x + y) - g x) ^ 2 := finsum_nonneg fun x => sq_nonneg _
    have h2n : (1 : ℝ) ≤ 2 ^ ys.length := one_le_pow₀ (by norm_num)
    calc ∑ᶠ x, (g (x + (y :: ys).sum) - g x) ^ 2
        ≤ ∑ᶠ x, (2 * (g (x + y + ys.sum) - g (x + y)) ^ 2 + 2 * (g (x + y) - g x) ^ 2) := by
          refine finsum_le_finsum' (hfs_diff_sq hg _) (hF1'.add hF2') fun x => ?_
          simp only [List.sum_cons, ← add_assoc]
          nlinarith [sq_nonneg (g (x + y + ys.sum) - g (x + y) - (g (x + y) - g x))]
      _ = 2 * ∑ᶠ x, (g (x + ys.sum) - g x) ^ 2 + 2 * ∑ᶠ x, (g (x + y) - g x) ^ 2 := by
          rw [finsum_add_distrib hF1' hF2',
            ← mul_finsum' _ _ hF1, ← mul_finsum' _ _ hF2, hshift]
      _ ≤ 2 ^ (y :: ys).length *
            ((y :: ys).map fun y => ∑ᶠ x, ((1 - transl y).apply g x) ^ 2).sum := by
          rw [List.length_cons, List.map_cons, List.sum_cons, hq, pow_succ]
          nlinarith [ih]

end CoerciveAux

/-- Since `G` is connected, a path in `G` from `(0, i)` to `(e_j, i)` projects to a closed walk in
`G/ℤ^d`, which splits into cycles whose displacements add up to `e_j`. -/
theorem closed_walk_cycles [Nonempty ι] (G : Network d ι) (hG : G.Connected) (j : Fin d) :
    ∃ cs : List (List (ι × Pt d × ι)), (∀ w ∈ cs, IsQCycle G w) ∧
      (cs.map qDisp).sum = unitVec j := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨W, hW, hd⟩ := exists_walk (hG (0, i₀) (unitVec j, i₀))
  obtain ⟨cs, hcs, hsum⟩ := closed_walk_split W.length i₀ W le_rfl hW
  refine ⟨cs, hcs, ?_⟩
  rw [hsum, hd]
  simp

/-! ### The Fourier proof of Lemma 4.1

Steps 1–3 of the proof of Lemma 4.1; conventions and the table to
the paper are in the module docstring.
-/

section Fourier

open Matrix MeasureTheory ComplexConjugate
open StationaryHarmonic.Network.DetAux (Lz ez)

/-- The energy identity of Step 1: `v^*H(z)v = ½ Σ_{i,i',y} a((0,i),(y,i')) |v_i - z^y v_{i'}|²`
(the conductances vanish for `y ∉ Q_R`). -/
theorem energy_identity (G : Network d ι) (θ : Fin d → ℝ) (v : ι → ℂ) :
    star v ⬝ᵥ (Lz G θ *ᵥ v) =
      ((1 / 2 * ∑ i, ∑ i', ∑ y ∈ cube d G.R, G.c i i' y * ‖v i - ez θ y * v i'‖ ^ 2 : ℝ) : ℂ) := by
  rw [Homogenization.PeriodicAux.quad_eq, Homogenization.PeriodicAux.qf]
  congr 1
  simp only [Fintype.sum_prod_type, Finset.mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun i' _ => ?_
  rw [← Finset.sum_coe_sort (cube d G.R)]
  refine sum_congr rfl fun y _ => ?_
  ring

/-- **Step 1** of the proof of Lemma 4.1: `H(z)` is Hermitian, and there is `c > 0`, independent of
`z`, such that `v^*H(z)v ≥ c (Σ_j |z_j - 1|² |v_1|² + Σ_{i≥2} |v_i - v_1|²)` for every `v ∈ ℂ^ℓ`
(with `1` the orbit `i₀`). -/
theorem lemma_4_1_step_1 (G : Network d ι) (hG : G.Connected) (i₀ : ι) :
    (∀ θ : Fin d → ℝ, (Lz G θ).IsHermitian) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ (θ : Fin d → ℝ) (v : ι → ℂ),
        c * (∑ j, ‖ez θ (unitVec j) - 1‖ ^ 2 * ‖v i₀‖ ^ 2 +
            ∑ i ∈ univ.erase i₀, ‖v i - v i₀‖ ^ 2) ≤
          (star v ⬝ᵥ (Lz G θ *ᵥ v)).re := by
  refine ⟨fun θ => Homogenization.PeriodicAux.Lz_isHermitian G θ, ?_⟩
  -- fixed paths from `(0, i₀)` to each `(0, i)` and each `(e_j, i₀)`
  obtain ⟨N, hN⟩ := Homogenization.PeriodicAux.uniform_paths G hG
  obtain ⟨cmin, hcmin, hc⟩ := Homogenization.PeriodicAux.exists_cmin G
  set A : ℝ := ((N : ℝ) + 1) ^ 2 * 2 / cmin with hA
  have hA0 : 0 < A := by positivity
  set C : ℝ := ((d : ℝ) + Fintype.card ι + 1) * A with hC
  have hC0 : 0 < C := by positivity
  refine ⟨1 / C, by positivity, fun θ v => ?_⟩
  rw [Homogenization.PeriodicAux.quad_re]
  set q := Homogenization.PeriodicAux.qf G θ v with hq
  have hq0 : 0 ≤ q := Homogenization.PeriodicAux.qf_nonneg G θ v
  have hAq : 0 ≤ A * q := by positivity
  -- adding the edge bounds along a path, and squaring
  have hsq : ∀ x : ℂ, ‖x‖ ≤ N * Real.sqrt (2 * q / cmin) → ‖x‖ ^ 2 ≤ A * q := by
    intro x hx
    have h0 : 0 ≤ 2 * q / cmin := by positivity
    calc ‖x‖ ^ 2 ≤ (N * Real.sqrt (2 * q / cmin)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx 2
      _ = (N : ℝ) ^ 2 * (2 * q / cmin) := by rw [mul_pow, Real.sq_sqrt h0]
      _ ≤ ((N : ℝ) + 1) ^ 2 * (2 * q / cmin) := by gcongr; linarith
      _ = A * q := by rw [hA]; ring
  -- the function `(x, i) ↦ z^x v_i`, whose increment along an edge is `|v_i - z^y v_{i'}|`
  obtain ⟨hP1, hP2⟩ := hN (fun u => ez θ u.1 * v u.2) (Real.sqrt (2 * q / cmin))
    (Real.sqrt_nonneg _) (fun x y hxy => Homogenization.PeriodicAux.edge_bound G θ v hcmin hc x y hxy)
  have hj : ∀ j, ‖ez θ (unitVec j) - 1‖ ^ 2 * ‖v i₀‖ ^ 2 ≤ A * q := by
    intro j
    rw [← mul_pow, ← norm_mul]
    exact hsq _ (by simpa [sub_mul, Network.DetAux.ez_zero] using hP1 i₀ j)
  have hi : ∀ i, ‖v i - v i₀‖ ^ 2 ≤ A * q := fun i =>
    hsq _ (by simpa [Network.DetAux.ez_zero] using hP2 i₀ i)
  -- summing over the paths
  have hS1 : ∑ j, ‖ez θ (unitVec j) - 1‖ ^ 2 * ‖v i₀‖ ^ 2 ≤ d * (A * q) := by
    have := Finset.sum_le_card_nsmul (univ : Finset (Fin d)) _ (A * q) (fun j _ => hj j)
    simpa [nsmul_eq_mul] using this
  have hS2 : ∑ i ∈ univ.erase i₀, ‖v i - v i₀‖ ^ 2 ≤ Fintype.card ι * (A * q) := by
    refine (Finset.sum_le_card_nsmul (univ.erase i₀) _ (A * q) (fun i _ => hi i)).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ _) hAq
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hC0, hC]
  nlinarith [hS1, hS2, hAq]

/-- **Step 2** of the proof of Lemma 4.1: if `c > 0` is as in Step 1 at the point `z`, then
`det H(z) ≥ c^ℓ Σ_j |z_j - 1|²`. -/
theorem lemma_4_1_step_2 (G : Network d ι) (i₀ : ι) {c : ℝ} (hc : 0 < c) (θ : Fin d → ℝ)
    (h1 : ∀ v : ι → ℂ, c * (∑ j, ‖ez θ (unitVec j) - 1‖ ^ 2 * ‖v i₀‖ ^ 2 +
        ∑ i ∈ univ.erase i₀, ‖v i - v i₀‖ ^ 2) ≤ (star v ⬝ᵥ (Lz G θ *ᵥ v)).re) :
    c ^ Fintype.card ι * ∑ j, ‖ez θ (unitVec j) - 1‖ ^ 2 ≤ (Lz G θ).det.re := by
  have hM := Homogenization.PeriodicAux.Lz_isHermitian G θ
  set M := Lz G θ with hMdef
  have hn : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨i₀⟩
  set σ := ∑ j, ‖ez θ (unitVec j) - 1‖ ^ 2 with hσ
  have hσ0 : 0 ≤ σ := sum_nonneg fun j _ => sq_nonneg _
  rcases hσ0.eq_or_lt with h0 | hpos
  · -- `z = (1, …, 1)`: `H(z)` is positive semidefinite, so `det H(z) ≥ 0`
    rw [← h0, mul_zero]
    have hpsd : ∀ a : ι → ℂ, 0 * ∑ i, ‖a i‖ ^ 2 ≤ (star a ⬝ᵥ (M *ᵥ a)).re := fun a => by
      rw [zero_mul]; exact le_trans (by positivity) (h1 a)
    simpa using Homogenization.PeriodicAux.det_lower M hM le_rfl le_rfl hpsd (fun a _ => hpsd a) i₀
  · -- the coordinates `w = (s v_{i₀}, v_i - v_{i₀})`, `s = (Σ_j |z_j - 1|²)^{1/2}`, i.e. `v = R w`
    set s : ℝ := Real.sqrt σ with hs
    have hs0 : 0 < s := Real.sqrt_pos.2 hpos
    have hss : s ^ 2 = σ := Real.sq_sqrt hσ0
    set R : Matrix ι ι ℂ := (1 : Matrix ι ι ℂ).updateCol i₀ (fun _ => ((s⁻¹ : ℝ) : ℂ)) with hR
    have hRw : ∀ w : ι → ℂ, R *ᵥ w =
        fun k => ((s⁻¹ : ℝ) : ℂ) * w i₀ + if k = i₀ then 0 else w k := by
      intro w; funext k
      simp only [hR, mulVec, dotProduct, updateCol_apply, one_apply]
      rw [← Finset.add_sum_erase _ _ (mem_univ i₀), if_pos rfl]
      congr 1
      rw [Finset.sum_congr rfl (fun j hj => by rw [if_neg (Finset.ne_of_mem_erase hj)])]
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_erase, mem_univ,
        and_true]
      by_cases hk : k = i₀ <;> simp [hk]
    have hdetR : R.det = ((s⁻¹ : ℝ) : ℂ) := by
      have := Matrix.det_updateCol_sum (1 : Matrix ι ι ℂ) i₀ (fun _ => ((s⁻¹ : ℝ) : ℂ))
      rw [det_one, smul_eq_mul, mul_one] at this
      rw [← this, hR]
      congr 2
      funext k
      simp [one_apply]
    set Q := Rᴴ * M * R with hQ
    have hQh : Q.IsHermitian := isHermitian_conjTranspose_mul_mul R hM
    have hdetQ : Q.det = (((s⁻¹) ^ 2 : ℝ) : ℂ) * M.det := by
      rw [hQ, det_mul, det_mul, det_conjTranspose, hdetR, Complex.star_def, Complex.conj_ofReal]
      push_cast; ring
    have hquadQ : ∀ w, star w ⬝ᵥ (Q *ᵥ w) = star (R *ᵥ w) ⬝ᵥ (M *ᵥ (R *ᵥ w)) := by
      intro w
      rw [hQ, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec]
    -- in these coordinates the lower bound of Step 1 is `c |w|²`
    have hlow : ∀ w : ι → ℂ, c * ∑ i, ‖w i‖ ^ 2 ≤ (star w ⬝ᵥ (Q *ᵥ w)).re := by
      intro w
      rw [hquadQ]
      refine le_trans (le_of_eq ?_) (h1 (R *ᵥ w))
      congr 1
      rw [hRw]
      simp only [if_true, add_zero, ← Finset.sum_mul]
      rw [← Finset.add_sum_erase _ _ (mem_univ i₀)]
      congr 1
      · rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, ← hσ, ← hss,
          ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hs0.ne', one_pow, one_mul]
      · refine Finset.sum_congr rfl fun i hi => ?_
        rw [if_neg (Finset.ne_of_mem_erase hi), add_sub_cancel_left]
    have key := Homogenization.PeriodicAux.det_lower Q hQh hc.le hc.le hlow (fun w _ => hlow w) i₀
    have hcn : c * c ^ (Fintype.card ι - 1) = c ^ Fintype.card ι := by
      rw [← pow_succ', Nat.sub_add_cancel hn]
    rw [hcn, hdetQ, Complex.re_ofReal_mul] at key
    have hdet : M.det.re = σ * ((s⁻¹) ^ 2 * M.det.re) := by
      rw [← hss, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hs0.ne', one_pow, one_mul]
    rw [hdet, mul_comm]
    exact mul_le_mul_of_nonneg_left key hσ0

/-- The uniform probability measure on `𝕋^d`, in the coordinates `z_j = e^{iθ_j}`, `θ_j ∈ (0, 2π]`. -/
def torusMeasure (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi fun _ => (ENNReal.ofReal (2 * Real.pi))⁻¹ • volume.restrict (Set.Ioc 0 (2 * Real.pi))

/-- The Fourier series `ĝ(z) = Σ_x g(x) z^{-x}` of a finitely supported `g : ℤ^d → ℝ`, at
`z = e^{iθ}`. -/
def fhat (g : Pt d → ℝ) (θ : Fin d → ℝ) : ℂ := ∑ᶠ x, (g x : ℂ) * ez θ (-x)

/-! #### Helpers: integrals over `𝕋^d` (namespace `FourierAux`) -/

namespace FourierAux

/-- The uniform probability measure on `(0, 2π]`. -/
abbrev nu : Measure ℝ :=
  (ENNReal.ofReal (2 * Real.pi))⁻¹ • volume.restrict (Set.Ioc 0 (2 * Real.pi))

theorem torusMeasure_eq : torusMeasure d = Measure.pi fun _ => nu := rfl

instance nu_isProbabilityMeasure : IsProbabilityMeasure nu := by
  constructor
  rw [Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    Real.volume_Ioc, sub_zero, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 (by positivity)).ne' ENNReal.ofReal_ne_top

instance torusMeasure_isProbabilityMeasure : IsProbabilityMeasure (torusMeasure d) := by
  rw [torusMeasure_eq]; infer_instance

/-- `∫ e^{int} dν(t) = 1` if `n = 0` and `0` otherwise. -/
theorem integral_exp_nu (n : ℤ) :
    ∫ t, Complex.exp (Complex.I * (((n : ℝ) * t : ℝ) : ℂ)) ∂nu = if n = 0 then 1 else 0 := by
  rw [integral_smul_measure, ← intervalIntegral.integral_of_le (by positivity),
    ENNReal.toReal_inv, ENNReal.toReal_ofReal (by positivity)]
  split_ifs with hn
  · subst hn
    simp only [Int.cast_zero, zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      intervalIntegral.integral_const, sub_zero, Complex.real_smul]
    push_cast
    field_simp [Real.pi_ne_zero]
  · have hc : Complex.I * (n : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hn)
    have h1 : ∀ t : ℝ, Complex.exp (Complex.I * (((n : ℝ) * t : ℝ) : ℂ)) =
        Complex.exp (Complex.I * n * t) := by
      intro t; push_cast; ring_nf
    simp_rw [h1]
    rw [integral_exp_mul_complex hc]
    have h2 : Complex.exp (Complex.I * n * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [← Complex.exp_int_mul_two_pi_mul_I n]; push_cast; ring_nf
    rw [h2]
    simp

/-- `z^k = Π_j z_j^{k_j}`. -/
theorem ez_eq_prod (θ : Fin d → ℝ) (k : Pt d) :
    ez θ k = ∏ j, Complex.exp (Complex.I * (((k j : ℝ) * θ j : ℝ) : ℂ)) := by
  rw [Network.DetAux.ez, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]

/-- Orthonormality of the characters: `∫ z^k = 1` if `k = 0` and `0` otherwise. -/
theorem integral_ez (k : Pt d) : ∫ θ, ez θ k ∂torusMeasure d = if k = 0 then 1 else 0 := by
  simp_rw [ez_eq_prod]
  rw [torusMeasure_eq,
    integral_fintype_prod_eq_prod (fun j t => Complex.exp (Complex.I * (((k j : ℝ) * t : ℝ) : ℂ)))]
  simp_rw [integral_exp_nu]
  by_cases hk : k = 0
  · simp [hk]
  · rw [if_neg hk]
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hk
    exact Finset.prod_eq_zero (mem_univ j) (if_neg hj)

theorem continuous_ez (k : Pt d) : Continuous fun θ : Fin d → ℝ => ez θ k := by
  unfold Network.DetAux.ez; fun_prop

/-- Continuous and bounded functions on `ℝ^d`; they are integrable for `torusMeasure d`. -/
def BC (F : (Fin d → ℝ) → ℂ) : Prop := Continuous F ∧ ∃ C : ℝ, ∀ θ, ‖F θ‖ ≤ C

theorem BC.integrable {F : (Fin d → ℝ) → ℂ} (h : BC F) : Integrable F (torusMeasure d) :=
  let ⟨C, hC⟩ := h.2
  Integrable.of_bound h.1.aestronglyMeasurable C (ae_of_all _ hC)

theorem BC.integrable_re {F : (Fin d → ℝ) → ℂ} (h : BC F) :
    Integrable (fun θ => (F θ).re) (torusMeasure d) :=
  h.integrable.re

theorem BC.mul {F F' : (Fin d → ℝ) → ℂ} (h : BC F) (h' : BC F') : BC fun θ => F θ * F' θ := by
  obtain ⟨C, hC⟩ := h.2
  obtain ⟨C', hC'⟩ := h'.2
  refine ⟨h.1.mul h'.1, C * C', fun θ => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (hC θ) (hC' θ) (norm_nonneg _) ((norm_nonneg _).trans (hC θ))

theorem BC.conj {F : (Fin d → ℝ) → ℂ} (h : BC F) : BC fun θ => conj (F θ) := by
  obtain ⟨C, hC⟩ := h.2
  exact ⟨Complex.continuous_conj.comp h.1, C, fun θ => by rw [Complex.norm_conj]; exact hC θ⟩

theorem bc_const (c : ℂ) : BC fun _ : Fin d → ℝ => c := ⟨continuous_const, ‖c‖, fun _ => le_rfl⟩

theorem bc_ez (k : Pt d) : BC fun θ => ez θ k :=
  ⟨continuous_ez k, 1, fun θ => (Homogenization.PeriodicAux.norm_ez θ k).le⟩

theorem BC.sub {F F' : (Fin d → ℝ) → ℂ} (h : BC F) (h' : BC F') :
    BC fun θ => F θ - F' θ := by
  obtain ⟨C, hC⟩ := h.2
  obtain ⟨C', hC'⟩ := h'.2
  exact ⟨h.1.sub h'.1, C + C', fun θ => (norm_sub_le _ _).trans (add_le_add (hC θ) (hC' θ))⟩

theorem bc_sum {α : Type*} (s : Finset α) {F : α → (Fin d → ℝ) → ℂ} (h : ∀ a ∈ s, BC (F a)) :
    BC fun θ => ∑ a ∈ s, F a θ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using bc_const (d := d) 0
  | insert a s ha ih =>
    have h1 := h a (mem_insert_self a s)
    have h2 := ih fun b hb => h b (mem_insert_of_mem hb)
    obtain ⟨C, hC⟩ := h1.2
    obtain ⟨C', hC'⟩ := h2.2
    refine ⟨?_, C + C', fun θ => ?_⟩
    · simp_rw [sum_insert ha]; exact h1.1.add h2.1
    · show ‖∑ b ∈ insert a s, F b θ‖ ≤ _
      rw [sum_insert ha]; exact (norm_add_le _ _).trans (add_le_add (hC θ) (hC' θ))

end FourierAux

open FourierAux

/-! #### Helpers: the Fourier series of finitely supported functions -/

namespace FourierAux

theorem fhat_eq_sum (g : Pt d → ℝ) {s : Finset (Pt d)} (hs : Function.support g ⊆ s)
    (θ : Fin d → ℝ) : fhat g θ = ∑ x ∈ s, (g x : ℂ) * ez θ (-x) :=
  finsum_eq_sum_of_support_subset _ fun x hx =>
    hs (show g x ≠ 0 from fun h0 => hx (by simp [h0]))

theorem finSupp_transl {g : Pt d → ℝ} (hg : FinSupp g) (y : Pt d) :
    FinSupp fun x => g (x + y) :=
  hg.preimage fun _ _ _ _ h => add_right_cancel h

theorem summand_finite {g : Pt d → ℝ} (hg : FinSupp g) (θ : Fin d → ℝ) :
    (Function.support fun x => (g x : ℂ) * ez θ (-x)).Finite :=
  hg.subset fun x hx h0 => hx (by simp [h0])

theorem bc_fhat {g : Pt d → ℝ} (hg : FinSupp g) : BC (fhat g) := by
  have : fhat g = fun θ => ∑ x ∈ hg.toFinset, (g x : ℂ) * ez θ (-x) :=
    funext fun θ => fhat_eq_sum g (by simp) θ
  rw [this]
  exact bc_sum _ fun x _ => (bc_const _).mul (bc_ez _)

theorem bc_det (G : Network d ι) : BC fun θ => (Lz G θ).det := by
  have : (fun θ => (Lz G θ).det) =
      fun θ => ∑ b ∈ G.D.coeff.support, (G.D.coeff b : ℂ) * ez θ b := by
    funext θ; rw [← Network.DetAux.csymbol_D]; rfl
  rw [this]
  exact bc_sum _ fun b _ => (bc_const _).mul (bc_ez _)

/-- `det H(z)` is real, since `H(z)` is Hermitian. -/
theorem conj_det (G : Network d ι) (θ : Fin d → ℝ) : conj (Lz G θ).det = (Lz G θ).det := by
  rw [← Complex.star_def, ← det_conjTranspose, (Homogenization.PeriodicAux.Lz_isHermitian G θ).eq]

end FourierAux

omit [Fintype ι] [DecidableEq ι] in
/-- Step 3: the Fourier series turns `g(· + y)` into `z^y ĝ`. -/
theorem fhat_transl (g : Pt d → ℝ) (hg : FinSupp g) (y : Pt d) (θ : Fin d → ℝ) :
    fhat (fun x => g (x + y)) θ = ez θ y * fhat g θ := by
  have _hg : FinSupp g := hg -- the reindexing does not use the finite support
  have e1 : ∀ x, (g (x + y) : ℂ) * ez θ (-x) =
      (fun x' => ez θ y * ((g x' : ℂ) * ez θ (-x'))) (Equiv.addRight y x) := by
    intro x
    simp only [Equiv.coe_addRight]
    rw [show -x = -(x + y) + y by abel, Homogenization.PeriodicAux.ez_add]
    ring
  unfold fhat
  rw [finsum_congr e1, finsum_comp_equiv (Equiv.addRight y)
    (f := fun x' => ez θ y * ((g x' : ℂ) * ez θ (-x'))), mul_finsum]

/-- Step 3: "since composing translations adds their shifts, it turns `Sg` into `det H(z) ĝ`". -/
theorem fhat_D (G : Network d ι) (g : Pt d → ℝ) (hg : FinSupp g) (θ : Fin d → ℝ) :
    fhat (G.D.apply g) θ = (Lz G θ).det * fhat g θ := by
  -- `Sg = Σ_b s_b g(· + b)`, and `Σ_b s_b z^b = det H(z)`
  have e1 : ∀ x, ((G.D.apply g x : ℝ) : ℂ) * ez θ (-x) =
      ∑ b ∈ G.D.coeff.support, (G.D.coeff b : ℂ) * ((g (x + b) : ℂ) * ez θ (-x)) := by
    intro x
    rw [Op.apply, Complex.ofReal_sum, Finset.sum_mul]
    refine sum_congr rfl fun b _ => ?_
    push_cast; ring
  unfold fhat
  rw [finsum_congr e1, finsum_sum_comm]
  · rw [← Network.DetAux.csymbol_D, Op.csymbol, Finset.sum_mul]
    refine sum_congr rfl fun b _ => ?_
    rw [← mul_finsum]
    have := fhat_transl g hg b θ
    unfold fhat at this
    rw [this, ← mul_assoc]
    rfl
  · intro b _
    exact (summand_finite (finSupp_transl hg b) θ).subset fun x hx h0 => hx (by simp [h0])

omit [Fintype ι] [DecidableEq ι] in
/-- Parseval's identity (Step 3), for finitely supported `f` and `g`:
`⟨f, g⟩ = ∫ f̂ \overline{ĝ}`, with the integral over `𝕋^d` against the uniform probability measure. -/
theorem parseval_torus (f g : Pt d → ℝ) (hf : FinSupp f) (hg : FinSupp g) :
    (ip f g : ℂ) = ∫ θ, fhat f θ * conj (fhat g θ) ∂torusMeasure d := by
  classical
  set s := hf.toFinset ∪ hg.toFinset with hs
  have hfs : Function.support f ⊆ s := fun x hx => by simp [hs, hx]
  have hgs : Function.support g ⊆ s := fun x hx => by simp [hs, hx]
  -- `f̂ \overline{ĝ} = Σ_{x,y} f(x) g(y) z^{y - x}`
  have e1 : ∀ θ, fhat f θ * conj (fhat g θ) =
      ∑ x ∈ s, ∑ y ∈ s, (f x : ℂ) * g y * ez θ (-x + y) := by
    intro θ
    rw [fhat_eq_sum f hfs, fhat_eq_sum g hgs, map_sum, Finset.sum_mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [map_mul, Complex.conj_ofReal, Homogenization.PeriodicAux.ez_neg θ y, ← Complex.star_def, star_star,
      Homogenization.PeriodicAux.ez_add]
    ring
  simp_rw [e1]
  rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ =>
    ((bc_const _).mul (bc_ez _)).integrable]
  have h2 : ∀ x ∈ s, ∫ θ, ∑ y ∈ s, (f x : ℂ) * g y * ez θ (-x + y) ∂torusMeasure d =
      (f x : ℂ) * g x := by
    intro x hx
    rw [integral_finsetSum _ fun y _ => ((bc_const _).mul (bc_ez _)).integrable]
    simp_rw [integral_const_mul, integral_ez, neg_add_eq_zero, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq, if_pos hx]
  have hsub : Function.support (fun x => f x * g x) ⊆ s :=
    fun x hx => hfs fun h0 => hx (by simp [h0])
  rw [sum_congr rfl h2, ip, finsum_eq_sum_of_support_subset _ hsub, Complex.ofReal_sum]
  exact sum_congr rfl fun x _ => Complex.ofReal_mul _ _

namespace FourierAux

theorem fhat_sub {f g : Pt d → ℝ} (hf : FinSupp f) (hg : FinSupp g) (θ : Fin d → ℝ) :
    fhat (fun x => f x - g x) θ = fhat f θ - fhat g θ := by
  unfold fhat
  rw [← finsum_sub_distrib (summand_finite hf θ) (summand_finite hg θ)]
  refine finsum_congr fun x => ?_
  push_cast; ring

theorem re_mul_conj (w : ℂ) : (w * conj w).re = ‖w‖ ^ 2 := by
  rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- `Re (det H(z) ĝ \overline{ĝ}) = det H(z) |ĝ|²`, since `det H(z)` is real. -/
theorem re_det_mul (G : Network d ι) (θ : Fin d → ℝ) (w : ℂ) :
    ((Lz G θ).det * w * conj w).re = (Lz G θ).det.re * ‖w‖ ^ 2 := by
  rw [mul_assoc, Complex.mul_re, Complex.conj_eq_iff_im.1 (conj_det G θ), zero_mul, sub_zero,
    re_mul_conj]

/-- Parseval's identity as an integral of real parts. -/
theorem ip_eq_integral_re {f g : Pt d → ℝ} (hf : FinSupp f) (hg : FinSupp g) :
    ip f g = ∫ θ, (fhat f θ * conj (fhat g θ)).re ∂torusMeasure d := by
  have h := integral_re ((bc_fhat hf).mul (bc_fhat hg).conj).integrable (μ := torusMeasure d)
  simp only [RCLike.re_to_complex] at h
  rw [h, ← parseval_torus f g hf hg, Complex.ofReal_re]

end FourierAux

/-- **Step 3** of the proof of Lemma 4.1: if `det H(z) ≥ κ Σ_j |z_j - 1|²` for every `z` (Step 2,
with `κ = c^ℓ`), then `⟨Sf, g⟩ = ∫ det H(z) f̂ \overline{ĝ} = ⟨f, Sg⟩` for finitely supported `f`
and `g`, and `⟨Sg, g⟩ = ∫ det H(z) |ĝ|² ≥ κ ∫ Σ_j |z_j - 1|² |ĝ|² = κ Σ_j ‖g(· + e_j) - g‖²`. -/
theorem lemma_4_1_step_3 (G : Network d ι) {κ : ℝ}
    (hκ : ∀ θ : Fin d → ℝ, κ * ∑ j, ‖ez θ (unitVec j) - 1‖ ^ 2 ≤ (Lz G θ).det.re) :
    (∀ f g : Pt d → ℝ, FinSupp f → FinSupp g → ip (G.D.apply f) g = ip f (G.D.apply g)) ∧
      IsCoercive G.D κ := by
  have hfin : ∀ {f : Pt d → ℝ}, FinSupp f → FinSupp (G.D.apply f) :=
    fun hf => Homogenization.PeriodicAux.apply_support_finite G.D hf
  refine ⟨fun f g hf hg => ?_, fun g hg => ?_⟩
  · -- `⟨Sf, g⟩ = ∫ det H(z) f̂ \overline{ĝ} = ⟨f, Sg⟩`, since `det H(z)` is real
    have h1 := parseval_torus _ _ (hfin hf) hg
    have h2 := parseval_torus _ _ hf (hfin hg)
    simp_rw [fhat_D G f hf] at h1
    simp_rw [fhat_D G g hg, map_mul, conj_det] at h2
    have h3 : (ip (G.D.apply f) g : ℂ) = ip f (G.D.apply g) := by
      rw [h1, h2]
      congr 1; funext θ; ring
    exact_mod_cast h3
  · -- `⟨Sg, g⟩ = ∫ det H(z) |ĝ|²`
    have h0 : ip (G.D.apply g) g =
        ∫ θ, ((Lz G θ).det * fhat g θ * conj (fhat g θ)).re ∂torusMeasure d := by
      rw [ip_eq_integral_re (hfin hg) hg]
      simp_rw [fhat_D G g hg]
    -- `‖g(· + e_j) - g‖² = ∫ |z_j - 1|² |ĝ|²`
    have hj : ∀ j, ∑ᶠ x, (g (x + unitVec j) - g x) ^ 2 = ∫ θ,
        ((ez θ (unitVec j) - 1) * fhat g θ * conj ((ez θ (unitVec j) - 1) * fhat g θ)).re
          ∂torusMeasure d := by
      intro j
      have hgj : FinSupp fun x => g (x + unitVec j) - g x :=
        ((finSupp_transl hg _).union hg).subset (Function.support_sub _ _)
      have e : ∀ θ, fhat (fun x => g (x + unitVec j) - g x) θ =
          (ez θ (unitVec j) - 1) * fhat g θ := by
        intro θ
        rw [fhat_sub (finSupp_transl hg _) hg, fhat_transl g hg]
        ring
      have h := ip_eq_integral_re hgj hgj
      simp_rw [e] at h
      rw [← h, ip]
      simp only [sq]
    have hw : ∀ j, BC fun θ => (ez θ (unitVec j) - 1) * fhat g θ := fun j =>
      ((bc_ez _).sub (bc_const 1)).mul (bc_fhat hg)
    have hint : ∀ j, Integrable (fun θ => ((ez θ (unitVec j) - 1) * fhat g θ *
        conj ((ez θ (unitVec j) - 1) * fhat g θ)).re) (torusMeasure d) := fun j =>
      ((hw j).mul (hw j).conj).integrable_re
    rw [h0, sum_congr rfl fun j _ => hj j, ← integral_finsetSum _ fun j _ => hint j,
      ← integral_const_mul]
    refine integral_mono ((integrable_finsetSum _ fun j _ => hint j).const_mul κ)
      (((bc_det G).mul (bc_fhat hg)).mul (bc_fhat hg).conj).integrable_re fun θ => ?_
    -- pointwise, by Step 2
    simp only [re_mul_conj, re_det_mul, norm_mul, mul_pow, ← Finset.sum_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hκ θ) (sq_nonneg _)

end Fourier

/-- **Lemma 4.1.** The operator `S = det H` is self-adjoint on `ℓ²(ℤ^d)` and coercive: for some
`θ > 0`, `⟨Sg, g⟩ ≥ θ Σ_j ‖g(· + e_j) - g‖²` for every finitely supported `g`. -/
theorem lemma_4_1 [Nonempty ι] (G : Network d ι) (hG : G.Connected) :
    (∀ f g : Pt d → ℝ, FinSupp f → FinSupp g → ip (G.D.apply f) g = ip f (G.D.apply g)) ∧
      ∃ θ : ℝ, 0 < θ ∧ IsCoercive G.D θ := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  -- Step 1
  obtain ⟨-, c, hc, h1⟩ := lemma_4_1_step_1 G hG i₀
  -- Steps 2 and 3, with `θ = c^ℓ`
  obtain ⟨hsa, hcoer⟩ := lemma_4_1_step_3 G fun θ => lemma_4_1_step_2 G i₀ hc θ (h1 θ)
  exact ⟨hsa, c ^ Fintype.card ι, pow_pos hc _, hcoer⟩

end StationaryHarmonic.Lattice
