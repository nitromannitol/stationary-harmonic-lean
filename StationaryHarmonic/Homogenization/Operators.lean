import StationaryHarmonic.Homogenization.Periodic

/-!
# Section 1.6, third extension: powers of the Laplacian and other operators

Paper: Section 1.6, third extension (powers of the Laplacian), and a further extension: other
operators `S^s`. The numbers in this file (Section 3, Lemma 3.1) are those of the text this proof was first written from, not of the paper.

| Lean | Paper |
| --- | --- |
| `pow_apply_mul_eq_zero` | "if `S^s g = 0` and `φ` has total degree at most `k`, then `S^{s+k}(φg) = 0`" |
| `theorem_1_2_laplacian_powers` | "Theorem 1.2 also holds for solutions of `Δ^s u = 0` for every fixed positive integer `s`" |
| `theorem_1_1_laplacian_powers` | "The proof in Section 1.1 then gives Theorem 1.1 for stationary solutions of `Δ^s h = 0`" |
| `symbol_bound_mul` | "Otherwise the symbol of `S` is strictly positive ... the symbol of `LS` then satisfies the same lower bound ... and `(LS)1 = 0`" |
| `theorem_1_2_operator` | the growth estimate for `S^s u = 0` under the symbol condition |

In `theorem_1_2_laplacian_powers` and `theorem_1_2_operator` the constants are those the proof gives: `ρ` and `b`
depend only on `d` (and on `S`), `κ` only on `d` and `p` (and `S`), and only `N₀` depends on `s` (the
proof takes `r = s + dk ≤ m + 1`, which needs `N` large depending on `s`). The quantifier order is
`ρ, b; p; κ; s; N₀`.
-/

noncomputable section

open Finset MeasureTheory

namespace StationaryHarmonic.Homogenization

open LSA

variable {d : ℕ}

namespace OperatorsAux

open Network.DetAux

/-! ### `Δ^s` and `L^s` -/

/-- `Δ` is homogeneous: `Δ^[s](c f) = c Δ^[s] f`. -/
theorem lap_iter_smul (c : ℝ) (f : Pt d → ℝ) (s : ℕ) :
    (discreteLaplacian)^[s] (fun y => c * f y) = fun x => c * (discreteLaplacian)^[s] f x := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    funext x
    simp only [discreteLaplacian, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring

/-- `L^s u = (-2d)^s Δ^s u`, from `L = -2dΔ` (Section 3, first line). -/
theorem lap_pow_apply (s : ℕ) (u : Pt d → ℝ) :
    ((lapOp d) ^ s).apply u = fun x => (-(2 * (d : ℝ))) ^ s * (discreteLaplacian)^[s] u x := by
  induction s with
  | zero => funext x; simp [Op.apply_one]
  | succ s ih =>
    rw [pow_succ', Op.apply_mul, ih]
    funext x
    rw [lapOp_apply, Function.iterate_succ_apply',
      show (fun x => (-(2 * (d : ℝ))) ^ s * (discreteLaplacian)^[s] u x) =
        (fun x => (-(2 * (d : ℝ))) ^ s * (fun y => (discreteLaplacian)^[s] u y) x) from rfl]
    have h := congrFun (lap_iter_smul ((-(2 * (d : ℝ))) ^ s) ((discreteLaplacian)^[s] u) 1) x
    simp only [Function.iterate_one] at h
    rw [h, pow_succ]
    ring

/-- `Δ^s` annihilates `(u - t)/a` when it annihilates `u` (`s ≥ 1`). -/
theorem lap_iter_affine (s : ℕ) (hs : 1 ≤ s) (u : Pt d → ℝ) (t a : ℝ) (x : Pt d) :
    (discreteLaplacian)^[s] (fun y => (u y - t) / a) x = (discreteLaplacian)^[s] u x / a := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hs
  rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
  have e : discreteLaplacian (fun y => (u y - t) / a) =
      fun y => a⁻¹ * discreteLaplacian u y := by
    funext y
    simp only [discreteLaplacian, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [e, lap_iter_smul]
  ring

/-! ### Monotonicity of the polynomial approximation in `ρ` -/

theorem cube_mono {n n' : ℕ} (h : n ≤ n') : cube d n ⊆ cube d n' := by
  intro x hx
  simp only [cube, Fintype.mem_piFinset, Finset.mem_Icc] at hx ⊢
  intro i
  have := hx i
  constructor <;> omega

/-- The conclusion of Lemma 3.1 persists for smaller `ρ`. -/
theorem polyApprox_mono {S : Op d} {α ρ ρ' N₀ : ℝ} (hA : PolyApprox S α ρ N₀) (hρ' : 0 < ρ')
    (hle : ρ' ≤ ρ) : PolyApprox S α ρ' N₀ := by
  intro N hN m r hm hmρ hr hrm v hv
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hNpos : 0 < N := by
    by_contra h
    push Not at h
    have : ρ' * N ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hρ'.le h
    linarith
  have hρN : ρ' * N ≤ ρ * N := mul_le_mul_of_nonneg_right hle hNpos.le
  obtain ⟨P, hP, hPb⟩ := hA N hN m r hm (hmρ.trans hρN) hr hrm v hv
  exact ⟨P, hP, fun x hx => hPb x (cube_mono (Nat.floor_mono hρN) hx)⟩

/-! ### Stationarity of pair laws -/

/-- Stationarity gives the pair laws used in the proof of Theorem 1.1: the law of
`(h(x), h(x + e_j))` does not depend on `x`. -/
theorem pair_law {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    (h : Ω → Pt d → ℝ) (hmeas : ∀ x, Measurable fun ω => h ω x)
    (hstat : ∀ y : Pt d, P.map (fun ω x => h ω (x + y)) = P.map h) (j : Fin d) (x : Pt d) :
    P.map (fun ω => (h ω x, h ω (x + unitVec j))) =
      P.map (fun ω => (h ω 0, h ω (unitVec j))) := by
  have hπ : Measurable (fun F : Pt d → ℝ => (F 0, F (unitVec j))) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_apply _)
  have hh : Measurable h := measurable_pi_lambda _ hmeas
  have hsh : Measurable (fun ω y => h ω (y + x)) :=
    measurable_pi_lambda _ (fun y => hmeas (y + x))
  have e1 : (fun ω => (h ω x, h ω (x + unitVec j))) =
      (fun F : Pt d → ℝ => (F 0, F (unitVec j))) ∘ (fun ω y => h ω (y + x)) := by
    funext ω; simp [add_comm]
  have e2 : (fun ω => (h ω 0, h ω (unitVec j))) =
      (fun F : Pt d → ℝ => (F 0, F (unitVec j))) ∘ h := rfl
  rw [e1, e2, ← MeasureTheory.Measure.map_map hπ hsh, hstat x,
    MeasureTheory.Measure.map_map hπ hh]


/-! ### Symmetry and symbols -/

theorem isSymm_iff_negE (S : Op d) : S.IsSymm ↔ negE S = S := by
  constructor
  · intro hS
    apply AddMonoidAlgebra.ext
    ext b
    rw [negE_coeff, ← hS b]
  · intro h b
    have := congrArg (fun T : Op d => T.coeff b) h
    simp only [negE_coeff] at this
    exact this.symm

theorem isSymm_mul {S T : Op d} (hS : S.IsSymm) (hT : T.IsSymm) : (S * T).IsSymm := by
  rw [isSymm_iff_negE] at hS hT ⊢
  rw [map_mul, hS, hT]

theorem isSymm_lapOp : (lapOp d).IsSymm := by
  rw [isSymm_iff_negE]
  simp only [lapOp, map_sum, map_sub, negE_single, neg_zero, neg_neg]
  refine Finset.sum_congr rfl fun j _ => ?_
  abel

theorem norm_one_sub_exp_sq (t : ℝ) :
    ‖1 - Complex.exp ((t : ℂ) * Complex.I)‖ ^ 2 = 2 - 2 * Real.cos t := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  nlinarith [Real.sin_sq_add_cos_sq t]

theorem ez_unitVec (θ : Fin d → ℝ) (j : Fin d) :
    ez θ (unitVec j) = Complex.exp ((θ j : ℂ) * Complex.I) := by
  simp [ez, unitVec, Pi.single_apply, mul_comm]

theorem ez_neg_unitVec (θ : Fin d → ℝ) (j : Fin d) :
    ez θ (-unitVec j) = Complex.exp (((-θ j : ℝ) : ℂ) * Complex.I) := by
  simp [ez, unitVec, Pi.single_apply, mul_comm]

/-- The symbol of `L` is `Σ_j |1 - e^{iθ_j}|²`. -/
theorem symbol_lapOp (θ : Fin d → ℝ) :
    (lapOp d).symbol θ = ∑ j, ‖1 - Complex.exp ((θ j : ℂ) * Complex.I)‖ ^ 2 := by
  have h := Op.csymbol_eq_symbol (isSymm_lapOp (d := d)) θ
  have h2 := congrArg Complex.re h
  rw [Complex.ofReal_re] at h2
  rw [← h2, ← csymbolHom_apply]
  simp only [lapOp, map_sum, map_sub, csymbolHom_apply, csymbol_single, ez_zero, ez_unitVec,
    ez_neg_unitVec]
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [norm_one_sub_exp_sq]
  simp only [Complex.sub_re, Complex.exp_ofReal_mul_I_re, mul_one, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Real.cos_neg]
  ring

theorem symbol_mul_of_symm {S T : Op d} (hS : S.IsSymm) (hT : T.IsSymm) (θ : Fin d → ℝ) :
    (S * T).symbol θ = S.symbol θ * T.symbol θ := by
  have h := Op.csymbol_eq_symbol (isSymm_mul hS hT) θ
  rw [Op.csymbol_mul, Op.csymbol_eq_symbol hS, Op.csymbol_eq_symbol hT] at h
  exact_mod_cast h.symm

theorem continuous_symbol (S : Op d) : Continuous S.symbol := by
  unfold Op.symbol
  fun_prop

/-- Every `θ` has a representative in `[-π, π]^d` with the same `e^{iθ_j}` and the same symbols. -/
theorem exists_box_rep (θ : Fin d → ℝ) : ∃ θ' : Fin d → ℝ,
    (∀ i, θ' i ∈ Set.Icc (-Real.pi) Real.pi) ∧
    (∀ i, Complex.exp ((θ' i : ℂ) * Complex.I) = Complex.exp ((θ i : ℂ) * Complex.I)) ∧
    ∀ S : Op d, S.symbol θ' = S.symbol θ := by
  set θ' : Fin d → ℝ := fun i => toIcoMod Real.two_pi_pos (-Real.pi) (θ i) with hθ'
  set n : Fin d → ℤ := fun i => toIcoDiv Real.two_pi_pos (-Real.pi) (θ i) with hn
  have e : ∀ i, θ i = θ' i + n i * (2 * Real.pi) := by
    intro i
    have := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos (-Real.pi) (θ i)
    rw [zsmul_eq_mul] at this
    exact this.symm
  refine ⟨θ', fun i => ?_, fun i => ?_, fun S => ?_⟩
  · have := toIcoMod_mem_Ico Real.two_pi_pos (-Real.pi) (θ i)
    exact ⟨this.1, by linarith [this.2]⟩
  · calc Complex.exp ((θ' i : ℂ) * Complex.I)
        = Complex.exp ((θ' i : ℂ) * Complex.I) *
            Complex.exp ((n i : ℂ) * (2 * Real.pi * Complex.I)) := by
          rw [Complex.exp_int_mul_two_pi_mul_I, mul_one]
      _ = Complex.exp ((θ i : ℂ) * Complex.I) := by
          rw [← Complex.exp_add, e i]; congr 1; push_cast; ring
  · unfold Op.symbol
    refine Finset.sum_congr rfl fun b _ => ?_
    congr 1
    have : (∑ k, (b k : ℝ) * θ k) =
        (∑ k, (b k : ℝ) * θ' k) + ((∑ k, b k * n k : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [e k]; ring
    rw [this, Real.cos_add_int_mul_two_pi]

/-- A further extension, other operators: if the symbol bound holds on `[-π, π]^d` and `S1 ≠ 0`, the symbol of `S` is
strictly positive on the whole torus, hence bounded below by a positive constant. -/
theorem symbol_pos_of_ne (hd : 1 ≤ d) (S : Op d) {c : ℝ} (hc : 0 < c)
    (hσ : ∀ θ : Fin d → ℝ, (∀ i, θ i ∈ Set.Icc (-Real.pi) Real.pi) → ∀ j : Fin d,
      c * ‖1 - Complex.exp ((θ j : ℂ) * Complex.I)‖ ^ 2 ≤ S.symbol θ)
    (hS1 : S.apply (fun _ => (1 : ℝ)) ≠ 0) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ θ, c₀ ≤ S.symbol θ := by
  set K : Set (Fin d → ℝ) := Set.pi Set.univ fun _ => Set.Icc (-Real.pi) Real.pi with hKdef
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  have hKne : K.Nonempty :=
    ⟨0, fun i _ => ⟨by simp [Real.pi_pos.le], by simp [Real.pi_pos.le]⟩⟩
  obtain ⟨θ₀, hθ₀K, hmin⟩ := hK.exists_isMinOn hKne (continuous_symbol S).continuousOn
  have j₀ : Fin d := ⟨0, hd⟩
  have hpos : ∀ θ ∈ K, 0 < S.symbol θ := by
    intro θ hθ
    have hθ' : ∀ i, θ i ∈ Set.Icc (-Real.pi) Real.pi := fun i => hθ i (Set.mem_univ i)
    by_cases hall : ∀ j, Complex.exp ((θ j : ℂ) * Complex.I) = 1
    · have hn : ∀ k, ∃ n : ℤ, θ k = n * (2 * Real.pi) := by
        intro k
        obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 (hall k)
        refine ⟨n, ?_⟩
        have := congrArg Complex.im hn
        simpa using this
      choose n hn using hn
      have heq : S.symbol θ = S.symbol 0 := by
        unfold Op.symbol
        refine Finset.sum_congr rfl fun b _ => ?_
        congr 1
        have : (∑ k, (b k : ℝ) * θ k) = ((∑ k, b k * n k : ℤ) : ℝ) * (2 * Real.pi) := by
          push_cast
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hn k]; ring
        rw [this, Real.cos_int_mul_two_pi]
        simp
      have hne : S.symbol 0 ≠ 0 := fun h0 =>
        hS1 (funext fun x => by rw [Op.apply_const, h0, zero_mul]; rfl)
      have hge : 0 ≤ S.symbol θ := by
        have := hσ θ hθ' j₀
        rw [hall j₀, sub_self, norm_zero] at this
        simpa using this
      rw [heq] at hge ⊢
      exact lt_of_le_of_ne hge (Ne.symm hne)
    · push Not at hall
      obtain ⟨j, hj⟩ := hall
      have h1 : 0 < ‖1 - Complex.exp ((θ j : ℂ) * Complex.I)‖ :=
        norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hj))
      exact lt_of_lt_of_le (by positivity) (hσ θ hθ' j)
  refine ⟨S.symbol θ₀, hpos θ₀ hθ₀K, fun θ => ?_⟩
  obtain ⟨θ', hθ'K, -, hsym⟩ := exists_box_rep θ
  rw [← hsym S]
  exact hmin (fun i _ => hθ'K i)

end OperatorsAux

open OperatorsAux

/-- Section 1.6, third extension: if `S^s g = 0` and `φ` has total degree at most `k`, then `S^{s+k}(φ g) = 0`. -/
theorem pow_apply_mul_eq_zero (S : Op d) (s k : ℕ) {g : Pt d → ℝ}
    (hg : ∀ x, (S ^ s).apply g x = 0) (φ : MvPolynomial (Fin d) ℝ) (hφ : φ.totalDegree ≤ k) :
    ∀ x, (S ^ (s + k)).apply (fun y => evalZ φ y * g y) x = 0 :=
  eq_3_1_pow S s k hg φ hφ

/-- Section 1.6, third extension: Theorem 1.2 also holds for solutions of `Δ^s u = 0`, for every fixed positive
integer `s`. -/
theorem theorem_1_2_laplacian_powers (hd : 1 ≤ d) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ b : ℝ, 0 < b ∧ ∀ p : ℝ, 0 < p → p ≤ 1 →
      ∃ κ : ℝ, 0 < κ ∧ ∀ s : ℕ, 1 ≤ s → ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
        ∀ u : Pt d → ℝ, (∀ x, (discreteLaplacian)^[s] u x = 0) → ∀ j : Fin d,
          AtLeastFraction (edgesIn (cube d ⌊ρ * N⌋₊) j) (SignPair u j) p →
          AtLeastFraction (cube d ⌊3 * N⌋₊) (fun x => Real.exp (b * p * N) < |u x|) κ := by
  obtain ⟨ρ₁, hρ₁, N₁, hA⟩ := lemma_3_1 hd (1 / 2) (by norm_num) (by norm_num)
  have hA₁ : PolyApprox (lapOp d) (1 / 2) ρ₁ N₁ := hA
  set ρ := min ρ₁ (1 / 4) with hρdef
  have hρ : 0 < ρ := lt_min hρ₁ (by norm_num)
  have hA' : PolyApprox (lapOp d) (1 / 2) ρ N₁ := polyApprox_mono hA₁ hρ (min_le_left _ _)
  refine ⟨ρ, hρ, ρ * Real.log 2 / 8, by positivity, fun p hp hp1 => ?_⟩
  obtain ⟨κ, hκ, H⟩ := growth_of_approx hd (lapOp d) hρ (min_le_right _ _) hA' p hp hp1
  refine ⟨κ, hκ, fun s hs => ?_⟩
  obtain ⟨N₀, HN⟩ := H s hs
  refine ⟨N₀, fun N hN u hu j hfrac => HN N hN u (fun x => ?_) j hfrac⟩
  rw [lap_pow_apply]
  simp only [hu x, mul_zero]

/-- Section 1.6, third extension: the proof in Section 1.1 gives Theorem 1.1 for stationary solutions of
`Δ^s h = 0`. -/
theorem theorem_1_1_laplacian_powers (hd : 1 ≤ d) (s : ℕ) (hs : 1 ≤ s) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Pt d → ℝ)
    (hmeas : ∀ x, Measurable fun ω => h ω x)
    (hstat : ∀ y : Pt d, P.map (fun ω x => h ω (x + y)) = P.map h)
    (hharm : ∀ᵐ ω ∂P, ∀ x, (discreteLaplacian)^[s] (h ω) x = 0) :
    ∀ᵐ ω ∂P, ∀ x, h ω x = h ω 0 := by
  obtain ⟨ρ, hρ, b, hb, H⟩ := theorem_1_2_laplacian_powers (d := d) hd
  refine deduction {u | ∀ x, (discreteLaplacian)^[s] u x = 0} ?_ hρ ?_ P h hmeas
    (pair_law P h hmeas hstat) hharm
  · intro u hu t a _ x
    rw [lap_iter_affine s hs u t a x, hu x, zero_div]
  · intro p hp hp1
    obtain ⟨κ, hκ, H'⟩ := H p hp hp1
    obtain ⟨N₀, HN⟩ := H' s hs
    refine ⟨κ, hκ, fun N => Real.exp (b * p * N), ?_, N₀, fun N hN u hu j hfrac =>
      HN N hN u hu j hfrac⟩
    exact Real.tendsto_exp_atTop.comp (Filter.tendsto_id.const_mul_atTop (by positivity))

/-- A further extension, other operators: if `S` has real symmetric coefficients,
`Σ_b s_b e^{ib·θ} ≥ c max_j |1 - e^{iθ_j}|²` for `θ ∈ [-π, π]^d` and `S1 ≠ 0`, then `LS` has
symmetric coefficients, `(LS)1 = 0`, and its symbol satisfies the same lower bound with a possibly
smaller `c`. -/
theorem symbol_bound_mul (hd : 1 ≤ d) (S : Op d) (hS : S.IsSymm) {c : ℝ} (hc : 0 < c)
    (hσ : ∀ θ : Fin d → ℝ, (∀ i, θ i ∈ Set.Icc (-Real.pi) Real.pi) → ∀ j : Fin d,
      c * ‖1 - Complex.exp ((θ j : ℂ) * Complex.I)‖ ^ 2 ≤ S.symbol θ)
    (hS1 : S.apply (fun _ => (1 : ℝ)) ≠ 0) :
    (lapOp d * S).IsSymm ∧ (lapOp d * S).apply (fun _ => (1 : ℝ)) = 0 ∧
      ∃ c' : ℝ, 0 < c' ∧ SymbolBound (lapOp d * S) c' := by
  have hL := isSymm_lapOp (d := d)
  refine ⟨isSymm_mul hL hS, ?_, ?_⟩
  · rw [Op.apply_mul]
    funext x
    have e : S.apply (fun _ => (1 : ℝ)) = fun _ => S.symbol 0 * 1 :=
      funext fun y => Op.apply_const S 1 y
    rw [e, Op.apply_const, symbol_lapOp]
    simp
  · obtain ⟨c₀, hc₀, hc₀le⟩ := symbol_pos_of_ne hd S hc hσ hS1
    refine ⟨c₀, hc₀, fun θ j => ?_⟩
    rw [symbol_mul_of_symm hL hS, symbol_lapOp]
    have h1 : ‖1 - Complex.exp ((θ j : ℂ) * Complex.I)‖ ^ 2 ≤
        ∑ j', ‖1 - Complex.exp ((θ j' : ℂ) * Complex.I)‖ ^ 2 :=
      Finset.single_le_sum (f := fun j' => ‖1 - Complex.exp ((θ j' : ℂ) * Complex.I)‖ ^ 2)
        (fun i _ => sq_nonneg _) (Finset.mem_univ j)
    have h2 := hc₀le θ
    have h3 := sq_nonneg ‖1 - Complex.exp ((θ j : ℂ) * Complex.I)‖
    nlinarith

/-- A further extension, other operators: the growth estimate of Theorem 1.2 for solutions of `S^s u = 0`,
if `S` has real symmetric coefficients and `Σ_b s_b e^{ib·θ} ≥ c max_j |1 - e^{iθ_j}|²` for some
`c > 0` and every `θ ∈ [-π, π]^d`. -/
theorem theorem_1_2_operator (hd : 1 ≤ d) (S : Op d) (hS : S.IsSymm) {c : ℝ} (hc : 0 < c)
    (hσ : ∀ θ : Fin d → ℝ, (∀ i, θ i ∈ Set.Icc (-Real.pi) Real.pi) → ∀ j : Fin d,
      c * ‖1 - Complex.exp ((θ j : ℂ) * Complex.I)‖ ^ 2 ≤ S.symbol θ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ b : ℝ, 0 < b ∧ ∀ p : ℝ, 0 < p → p ≤ 1 →
      ∃ κ : ℝ, 0 < κ ∧ ∀ s : ℕ, 1 ≤ s → ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
        ∀ u : Pt d → ℝ, (∀ x, (S ^ s).apply u x = 0) → ∀ j : Fin d,
          AtLeastFraction (edgesIn (cube d ⌊ρ * N⌋₊) j) (SignPair u j) p →
          AtLeastFraction (cube d ⌊3 * N⌋₊) (fun x => Real.exp (b * p * N) < |u x|) κ := by
  have hb : SymbolBound S c := by
    intro θ j
    obtain ⟨θ', hθ'K, hexp, hsym⟩ := exists_box_rep θ
    rw [← hsym S, ← hexp j]
    exact hσ θ' hθ'K j
  -- the approximation, for `S` if `S1 = 0`, otherwise for `LS` (`(LS)^s u = L^s S^s u`)
  obtain ⟨T, hT, ρ₁, hρ₁, N₁, hA₁⟩ : ∃ T : Op d,
      (∀ (s : ℕ) (u : Pt d → ℝ), (S ^ s).apply u = 0 → (T ^ s).apply u = 0) ∧
      ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ∃ N₁ : ℝ, PolyApprox T (1 / 2) ρ₁ N₁ := by
    by_cases h1 : S.apply (fun _ => (1 : ℝ)) = 0
    · exact ⟨S, fun s u hu => hu, lemma_3_1_S hd S hS h1 hc hb (1 / 2) (by norm_num)
        (by norm_num)⟩
    · obtain ⟨hLS, hLS1, c', hc', hbLS⟩ := symbol_bound_mul hd S hS hc hσ h1
      refine ⟨lapOp d * S, fun s u hu => ?_, lemma_3_1_S hd _ hLS hLS1 hc' hbLS (1 / 2)
        (by norm_num) (by norm_num)⟩
      rw [mul_pow, Op.apply_mul, hu, Op.OpAlg.apply_zero_fun]
  set ρ := min ρ₁ (1 / 4) with hρdef
  have hρ : 0 < ρ := lt_min hρ₁ (by norm_num)
  have hA' : PolyApprox T (1 / 2) ρ N₁ := polyApprox_mono hA₁ hρ (min_le_left _ _)
  refine ⟨ρ, hρ, ρ * Real.log 2 / 8, by positivity, fun p hp hp1 => ?_⟩
  obtain ⟨κ, hκ, H⟩ := growth_of_approx hd T hρ (min_le_right _ _) hA' p hp hp1
  refine ⟨κ, hκ, fun s hs => ?_⟩
  obtain ⟨N₀, HN⟩ := H s hs
  refine ⟨N₀, fun N hN u hu j hfrac => HN N hN u (fun x => ?_) j hfrac⟩
  rw [hT s u (funext hu)]
  rfl

end StationaryHarmonic.Homogenization
