import StationaryHarmonic.Homogenization.Periodic
import StationaryHarmonic.Homogenization.Operators

/-!
# Section 1.6: the symbol criterion, Markov chains and deterministic conductances

Paper: Section 1.6, third extension (the symbol criterion), a further extension (Markov chains), and
Section 1.6, fourth extension (deterministic or independent conductances). The numbers in this file (Lemma 3.1, (4.1)) are those of the text this proof was first written from, not of the paper.

The symbol `σ_S(z) = Σ_b s_b z^b` on `𝕋^d` is `Op.csymbol S θ` with `z_j = e^{iθ_j}`; "`σ_S` has no
zero on `𝕋^d` other than `(1, …, 1)`" is `∀ θ, S.csymbol θ = 0 → ∀ j, e^{iθ_j} = 1`. In the symbol criterion, "every
stationary solution of `Sh = 0` is constant" quantifies over all probability spaces `Ω : Type`.

| Lean | Paper |
| --- | --- |
| `symbol_criterion` | Third extension: every stationary solution of `Sh = 0` is constant iff `σ_S` vanishes on `𝕋^d` only at `(1, …, 1)` |
| `symbol_criterion_example` | Third extension: `Re(e^{iΘ} z^x)`, `Θ` uniform on `[0, 2π)`, is a nonconstant stationary solution |
| `symbol_criterion_compactness` | Third extension: `‖D_j f‖₂ ≤ ε‖f‖₂ + B‖Sf‖₂` for finitely supported `f` |
| `symbol_criterion_growth` | Third extension: the growth estimate with `e^{√N}` in place of `e^{bpN}` |
| `markov_chain_det` | Markov chains: the determinant annihilates each `h_i`; its symbol vanishes exactly at `(1, …, 1)` |
| `corollary_1_4_markov` | Markov chains: Corollary 1.4 for irreducible periodic Markov chains of finite range |
| `deterministic_shift_eq` | Fourth extension: `Σ_{y∼0} c(0, y)(h(x + y) - h(x)) = 0` for every `x`, by stationarity |
| `theorem_1_5_deterministic` | Fourth extension: deterministic conductances |
| `theorem_1_5_independent` | Fourth extension: random conductances independent of `h` |

The helpers are in `StationaryAux`, above the statements that use them.

* Third extension, compactness (`compactness_proof`): `|1 - e^{iφ_j}|² ≤ ε² + B²|σ_S(φ)|²` on the torus by
  compactness of `[-π, π]^d` (`symbol_bound_compact`), then Parseval on a finite torus
  `ℤ^d/(4N+1)ℤ^d` containing the supports.
* Third extension, growth (`growth_main`): "localizing this with a cutoff" is `local_bound` (a Lipschitz
  cutoff in `|x|_∞`); "iterating it" is `iter_bound`, `‖D_j^ℓ g‖ ≤ (4ε)^ℓ λ^{r-1} ‖g‖` on boxes
  growing by `W` per difference for `S^r g = 0`; "Newton interpolation on each line" is
  `newton_line` (`LSA.newton` in dimension one); the root count of the proof of Theorem 1.2 is
  `core_fixed` (with `vanishing_poly`, `few_small_F`, `lemma_4_1`, `eq_4_1` and `root_count`).
  Since `ρ` in the statement is fixed before `p` while the box growth depends on `p` through
  `ε = p/(64e)`, the estimate is first proved with `ρ = ρ(p)` (`core`) and then transferred to the
  boxes `x₀ + Q_{ρ(p)N}` inside `Q_N` by double counting (`select_subbox`) and translation.
* Third extension, the converse (`stat_const`): replace `S` by `LS`, then `deduction` with `e^{√N}`.
-/

noncomputable section

open Finset MeasureTheory

namespace StationaryHarmonic.Homogenization

open LSA

variable {d : ℕ}

namespace StationaryAux

open Network.DetAux OperatorsAux

/-! ### Section 1.6, third extension: the plane-wave example -/

theorem example_main (S : Op d) (θ : Fin d → ℝ) (hθ : S.csymbol θ = 0)
    (hne : ∃ j, Complex.exp ((θ j : ℂ) * Complex.I) ≠ 1) :
    let P : Measure ℝ := ProbabilityTheory.cond volume (Set.Ico 0 (2 * Real.pi))
    let h : ℝ → Pt d → ℝ := fun Θ x =>
      (Complex.exp ((Θ : ℂ) * Complex.I) *
        Complex.exp (((∑ k, (x k : ℝ) * θ k : ℝ) : ℂ) * Complex.I)).re
    IsProbabilityMeasure P ∧ (∀ x, Measurable fun Θ => h Θ x) ∧
      (∀ y : Pt d, P.map (fun Θ x => h Θ (x + y)) = P.map h) ∧
      (∀ Θ x, S.apply (h Θ) x = 0) ∧ ¬ (∀ᵐ Θ ∂P, ∀ x, h Θ x = h Θ 0) := by
  intro P h
  have hT : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have hvol : volume (Set.Ico (0 : ℝ) (2 * Real.pi)) = ENNReal.ofReal (2 * Real.pi) := by
    rw [Real.volume_Ico, sub_zero]
  have hP : IsProbabilityMeasure P := by
    refine ProbabilityTheory.cond_isProbabilityMeasure_of_finite ?_ ?_
    · rw [hvol]; exact ENNReal.ofReal_ne_zero_iff.2 Real.two_pi_pos
    · rw [hvol]; exact ENNReal.ofReal_ne_top
  -- `e_x = e^{ix·θ}`
  set e : Pt d → ℂ := fun x => Complex.exp (((∑ k, (x k : ℝ) * θ k : ℝ) : ℂ) * Complex.I) with he
  have hcont : ∀ x, Continuous fun Θ : ℝ => h Θ x := fun x => by
    show Continuous fun Θ : ℝ => (Complex.exp ((Θ : ℂ) * Complex.I) * e x).re
    fun_prop
  refine ⟨hP, fun x => (hcont x).measurable, ?_, ?_, ?_⟩
  · -- stationarity: the shift by `y` is the rotation `Θ ↦ Θ + y·θ`, and the uniform law on the
    -- circle is rotation invariant
    intro y
    set q : ℝ → AddCircle (2 * Real.pi) := fun Θ => (Θ : AddCircle (2 * Real.pi)) with hq
    set H : AddCircle (2 * Real.pi) → Pt d → ℝ := fun z x =>
      ((AddCircle.toCircle z : ℂ) * e x).re with hH
    have hHm : Measurable H := by
      refine measurable_pi_lambda _ fun x => Continuous.measurable ?_
      show Continuous fun z : AddCircle (2 * Real.pi) => ((AddCircle.toCircle z : ℂ) * e x).re
      fun_prop
    have hqm : Measurable q := (AddCircle.continuous_mk' _).measurable
    have hHq : h = H ∘ q := by
      funext Θ x
      simp only [Function.comp, hH, hq, AddCircle.toCircle_apply_mk, Circle.coe_exp, h]
      rw [div_self Real.two_pi_pos.ne', one_mul]
    set c : ℝ := ∑ k, (y k : ℝ) * θ k with hc
    have hshift : (fun Θ x => h Θ (x + y)) = H ∘ (· + (c : AddCircle (2 * Real.pi))) ∘ q := by
      funext Θ x
      simp only [Function.comp, hH, hq, ← AddCircle.coe_add, AddCircle.toCircle_apply_mk,
        Circle.coe_exp, h, he]
      rw [div_self Real.two_pi_pos.ne', one_mul]
      congr 1
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      simp only [Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib, hc]
      push_cast
      ring
    -- the law of `Θ mod 2π` is a multiple of the Haar measure
    have hPq : P.map q = (volume (Set.Ico (0 : ℝ) (2 * Real.pi)))⁻¹ •
        (volume : Measure (AddCircle (2 * Real.pi))) := by
      show (ProbabilityTheory.cond volume (Set.Ico 0 (2 * Real.pi))).map q = _
      rw [ProbabilityTheory.cond, Measure.map_smul]
      congr 1
      rw [Measure.restrict_congr_set Ico_ae_eq_Ioc]
      have := (AddCircle.measurePreserving_mk (2 * Real.pi) 0).map_eq
      rw [zero_add] at this
      exact this
    have hinv : (P.map q).map (· + (c : AddCircle (2 * Real.pi))) = P.map q := by
      rw [hPq, Measure.map_smul, Measure.IsAddRightInvariant.map_add_right_eq_self]
    rw [hshift, hHq, ← Measure.map_map hHm ((continuous_add_const _).measurable.comp hqm),
      ← Measure.map_map ((continuous_add_const _).measurable) hqm, hinv,
      Measure.map_map hHm hqm]
  · -- `S h = Re(e^{iΘ} e^{ix·θ} σ_S(θ)) = 0`
    intro Θ x
    have hsum : ∀ b : Pt d, (∑ k, ((x + b) k : ℝ) * θ k) =
        (∑ k, (x k : ℝ) * θ k) + ∑ k, (b k : ℝ) * θ k := by
      intro b
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Pi.add_apply, Int.cast_add]; ring
    have : S.apply (h Θ) x = (Complex.exp ((Θ : ℂ) * Complex.I) * e x * S.csymbol θ).re := by
      simp only [Op.apply, Op.csymbol, Finset.mul_sum, Complex.re_sum, h, he]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hsum b, ← Complex.re_ofReal_mul]
      congr 1
      rw [Complex.ofReal_add, add_mul, Complex.exp_add]
      ring_nf
    rw [this, hθ, mul_zero, Complex.zero_re]
  · -- not constant: `Re(e^{iΘ}(e^{iθ_j} - 1)) = 0` only on a countable set of `Θ`
    intro hconst
    obtain ⟨j, hj⟩ := hne
    set w : ℂ := Complex.exp ((θ j : ℂ) * Complex.I) - 1 with hw
    have hw0 : w ≠ 0 := sub_ne_zero.2 hj
    set Z : Set ℝ := {Θ | (Complex.exp ((Θ : ℂ) * Complex.I) * w).re = 0} with hZ
    have hZc : Z.Countable := by
      refine (Set.countable_range fun k : ℤ => (2 * k + 1) * Real.pi / 2 - Complex.arg w).mono ?_
      intro Θ hΘ
      simp only [hZ, Set.mem_setOf_eq] at hΘ
      have e1 : Complex.exp ((Θ : ℂ) * Complex.I) * w =
          (‖w‖ : ℂ) * Complex.exp (((Θ + Complex.arg w : ℝ) : ℂ) * Complex.I) := by
        conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I w]
        rw [Complex.ofReal_add, add_mul, Complex.exp_add]
        ring
      rw [e1, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re] at hΘ
      have hcos : Real.cos (Θ + Complex.arg w) = 0 := by
        rcases mul_eq_zero.1 hΘ with h0 | h0
        · exact absurd (norm_eq_zero.1 h0) hw0
        · exact h0
      obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.1 hcos
      exact ⟨k, by simp only; linarith⟩
    have hPZ : P Z = 0 :=
      ProbabilityTheory.cond_absolutelyContinuous (hZc.measure_zero volume)
    have hae : ∀ᵐ Θ ∂P, Θ ∈ Z := by
      filter_upwards [hconst] with Θ hΘ
      have h1 := hΘ (unitVec j)
      simp only [h, Pi.zero_apply, Int.cast_zero, zero_mul, Finset.sum_const_zero,
        Complex.ofReal_zero, Complex.exp_zero, mul_one] at h1
      have h2 : (∑ k, ((unitVec j : Pt d) k : ℝ) * θ k) = θ j := by
        simp [unitVec, Pi.single_apply]
      rw [h2] at h1
      simp only [hZ, Set.mem_setOf_eq, hw, mul_sub, mul_one, Complex.sub_re, h1, sub_self]
    have hae2 : ∀ᵐ Θ ∂P, Θ ∉ Z := measure_eq_zero_iff_ae_notMem.1 hPZ
    have hfalse : ∀ᵐ Θ ∂P, False := by
      filter_upwards [hae, hae2] with Θ h1 h2 using h2 h1
    rw [Filter.eventually_false_iff_eq_bot, ae_eq_bot] at hfalse
    exact IsProbabilityMeasure.ne_zero P hfalse

/-! ### Characters of a finite torus -/

/-- The character `y ↦ e^{2πi ν·y/M}` with `M = 4N + 1`. -/
def chE (N : ℕ) (ν y : Pt d) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (∑ k, (ν k : ℂ) * (y k : ℂ)) / (4 * N + 1))

theorem M_ne_zero (N : ℕ) : (4 * (N : ℂ) + 1) ≠ 0 := by
  exact_mod_cast (by omega : 4 * N + 1 ≠ 0)

theorem chE_add (N : ℕ) (ν x y : Pt d) : chE N ν (x + y) = chE N ν x * chE N ν y := by
  unfold chE
  rw [← Complex.exp_add]
  congr 1
  simp only [Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib]
  ring

theorem chE_zero (N : ℕ) (ν : Pt d) : chE N ν 0 = 1 := by
  simp [chE]

theorem chE_conj (N : ℕ) (ν y : Pt d) : (starRingEnd ℂ) (chE N ν y) = chE N ν (-y) := by
  unfold chE
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, map_sum, Complex.conj_I, map_add, map_one, map_ofNat,
    Complex.conj_ofReal, map_intCast, map_natCast, Pi.neg_apply, Int.cast_neg]
  simp only [mul_neg, Finset.sum_neg_distrib]
  ring

/-- One coordinate: the geometric sum of an `M`-th root of unity over `[-2N, 2N]`. -/
theorem sum_line (N : ℕ) (t : ℤ) (ht : |t| < 4 * N + 1) :
    ∑ n ∈ Finset.Icc (-((2 * N : ℕ) : ℤ)) ((2 * N : ℕ) : ℤ),
      Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * (t : ℂ)) / (4 * N + 1)) =
      if t = 0 then (4 * N + 1 : ℂ) else 0 := by
  have hM := M_ne_zero N
  split_ifs with h
  · subst h
    simp only [Int.cast_zero, mul_zero, zero_div, Complex.exp_zero, Finset.sum_const,
      Int.card_Icc, nsmul_eq_mul, mul_one]
    have : (((2 * N : ℕ) : ℤ) + 1 - -((2 * N : ℕ) : ℤ)).toNat = 4 * N + 1 := by omega
    rw [this]
    push_cast
    ring
  · rw [Int.Icc_eq_finset_map, Finset.sum_map]
    have hcard : (((2 * N : ℕ) : ℤ) + 1 - -((2 * N : ℕ) : ℤ)).toNat = 4 * N + 1 := by omega
    rw [hcard]
    set z := Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) / (4 * N + 1)) with hz
    set w := Complex.exp (2 * Real.pi * Complex.I * ((-((2 * N : ℕ) : ℤ) : ℤ) : ℂ) * (t : ℂ)
      / (4 * N + 1)) with hw
    have hterm : ∀ j : ℕ, Complex.exp (2 * Real.pi * Complex.I *
        ((((Nat.castEmbedding.trans (addLeftEmbedding (-((2 * N : ℕ) : ℤ)))) j : ℤ) : ℂ) *
          (t : ℂ)) / (4 * N + 1)) = w * z ^ j := by
      intro j
      rw [hw, hz, ← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      simp only [Function.Embedding.trans_apply, Nat.castEmbedding_apply, addLeftEmbedding_apply]
      push_cast
      ring
    simp only [hterm]
    rw [← Finset.mul_sum]
    have hz1 : z ≠ 1 := by
      intro h1
      rw [hz, Complex.exp_eq_one_iff] at h1
      obtain ⟨n, hn⟩ := h1
      have h2 : (t : ℂ) = ((n * (4 * N + 1) : ℤ) : ℂ) := by
        have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
          simp [Real.pi_ne_zero, Complex.I_ne_zero]
        push_cast
        calc (t : ℂ) = (2 * Real.pi * Complex.I * (t : ℂ) / (4 * N + 1)) * (4 * N + 1) /
              (2 * Real.pi * Complex.I) := by field_simp
          _ = n * (2 * Real.pi * Complex.I) * (4 * N + 1) / (2 * Real.pi * Complex.I) := by
              rw [hn]
          _ = n * (4 * N + 1) := by field_simp
      have h3 : t = n * (4 * N + 1) := by exact_mod_cast h2
      exact h (Int.eq_zero_of_abs_lt_dvd ⟨n, by rw [h3]; ring⟩ ht)
    have hzM : z ^ (4 * N + 1) = 1 := by
      rw [hz, ← Complex.exp_nat_mul]
      have : ((4 * N + 1 : ℕ) : ℂ) * (2 * Real.pi * Complex.I * (t : ℂ) / (4 * N + 1)) =
          (t : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        field_simp
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    rw [geom_sum_eq hz1, hzM]
    simp

theorem chE_prod (N : ℕ) (ν t : Pt d) :
    chE N ν t = ∏ k, Complex.exp (2 * Real.pi * Complex.I * ((ν k : ℂ) * (t k : ℂ)) /
      (4 * N + 1)) := by
  unfold chE
  rw [← Complex.exp_sum, Finset.mul_sum, Finset.sum_div]

/-- Orthogonality of the characters on `Q_{2N}`. -/
theorem sum_chE (N : ℕ) (t : Pt d) (ht : ∀ k, |t k| < 4 * N + 1) :
    ∑ ν ∈ cube d (2 * N), chE N ν t = if t = 0 then (4 * N + 1 : ℂ) ^ d else 0 := by
  classical
  simp only [chE_prod]
  unfold cube
  rw [← Finset.prod_univ_sum (fun _ => Finset.Icc (-((2 * N : ℕ) : ℤ)) ((2 * N : ℕ) : ℤ))
    (fun k n => Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * (t k : ℂ)) / (4 * N + 1)))]
  simp only [sum_line N _ (ht _)]
  split_ifs with h
  · subst h
    simp
  · obtain ⟨k, hk⟩ : ∃ k, t k ≠ 0 := by
      by_contra hc
      push Not at hc
      exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])

theorem mem_cube_iff' {n : ℕ} {x : Pt d} :
    x ∈ cube d n ↔ ∀ k, -(n : ℤ) ≤ x k ∧ x k ≤ n := by
  simp [cube, Fintype.mem_piFinset]

/-- **Parseval** on the finite torus `ℤ^d / Mℤ^d`, `M = 4N + 1`, for functions on `Q_N`. -/
theorem parseval (N : ℕ) (g : Pt d → ℝ) :
    ∑ ν ∈ cube d (2 * N), ‖∑ x ∈ cube d N, (g x : ℂ) * chE N ν x‖ ^ 2 =
      (4 * (N : ℝ) + 1) ^ d * ∑ x ∈ cube d N, g x ^ 2 := by
  classical
  have hsq : ∀ z : ℂ, (‖z‖ : ℂ) ^ 2 = z * (starRingEnd ℂ) z := by
    intro z; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
  have key : ∀ x ∈ cube d N, ∀ y ∈ cube d N,
      ∑ ν ∈ cube d (2 * N), chE N ν x * chE N ν (-y) =
        if x = y then (4 * N + 1 : ℂ) ^ d else 0 := by
    intro x hx y hy
    have h1 : ∀ ν, chE N ν x * chE N ν (-y) = chE N ν (x - y) := by
      intro ν; rw [sub_eq_add_neg, chE_add]
    simp only [h1]
    rw [sum_chE N (x - y) ?_]
    · simp only [sub_eq_zero]
    · intro k
      have hxk := (mem_cube_iff'.mp hx) k
      have hyk := (mem_cube_iff'.mp hy) k
      rw [Pi.sub_apply, abs_lt]
      constructor <;> omega
  have expand : ∀ ν, ((‖∑ x ∈ cube d N, (g x : ℂ) * chE N ν x‖ ^ 2 : ℝ) : ℂ) =
      ∑ x ∈ cube d N, ∑ y ∈ cube d N, (g x : ℂ) * g y * (chE N ν x * chE N ν (-y)) := by
    intro ν
    push_cast
    rw [hsq, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [map_mul, Complex.conj_ofReal, chE_conj]
    ring
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp only [expand]
  calc ∑ ν ∈ cube d (2 * N), ∑ x ∈ cube d N, ∑ y ∈ cube d N,
        (g x : ℂ) * g y * (chE N ν x * chE N ν (-y))
      = ∑ x ∈ cube d N, ∑ y ∈ cube d N,
          (g x : ℂ) * g y * ∑ ν ∈ cube d (2 * N), chE N ν x * chE N ν (-y) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.mul_sum]
    _ = ∑ x ∈ cube d N, ∑ y ∈ cube d N,
          (g x : ℂ) * g y * if x = y then (4 * N + 1 : ℂ) ^ d else 0 := by
        refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
        rw [key x hx y hy]
    _ = (((4 * (N : ℝ) + 1) ^ d * ∑ x ∈ cube d N, g x ^ 2 : ℝ) : ℂ) := by
        simp only [mul_ite, mul_zero, Finset.sum_ite_eq]
        push_cast
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [if_pos hx]
        ring

/-! ### The symbol bound by compactness -/

/-- Every `θ` has a representative in `[-π, π]^d` with the same `e^{iθ_j}` and the same complex
symbols. -/
theorem exists_box_rep_c (θ : Fin d → ℝ) : ∃ θ' : Fin d → ℝ,
    (∀ i, θ' i ∈ Set.Icc (-Real.pi) Real.pi) ∧
    (∀ i, Complex.exp ((θ' i : ℂ) * Complex.I) = Complex.exp ((θ i : ℂ) * Complex.I)) ∧
    ∀ S : Op d, S.csymbol θ' = S.csymbol θ := by
  set θ' : Fin d → ℝ := fun i => toIcoMod Real.two_pi_pos (-Real.pi) (θ i) with hθ'
  set n : Fin d → ℤ := fun i => toIcoDiv Real.two_pi_pos (-Real.pi) (θ i) with hn
  have e : ∀ i, θ i = θ' i + n i * (2 * Real.pi) := by
    intro i
    have := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos (-Real.pi) (θ i)
    rw [zsmul_eq_mul] at this
    exact this.symm
  have hexp : ∀ t : ℝ, ∀ m : ℤ, Complex.exp (((t + m * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((t : ℂ) * Complex.I) := by
    intro t m
    rw [show (((t + m * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) =
      (t : ℂ) * Complex.I + (m : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  refine ⟨θ', fun i => ?_, fun i => ?_, fun S => ?_⟩
  · have := toIcoMod_mem_Ico Real.two_pi_pos (-Real.pi) (θ i)
    exact ⟨this.1, by linarith [this.2]⟩
  · rw [e i, hexp]
  · unfold Op.csymbol
    refine Finset.sum_congr rfl fun b _ => ?_
    congr 1
    have : (∑ k, (b k : ℝ) * θ k) =
        (∑ k, (b k : ℝ) * θ' k) + ((∑ k, b k * n k : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [e k]; ring
    rw [this, mul_comm Complex.I, mul_comm Complex.I, hexp]

theorem continuous_csymbol (S : Op d) : Continuous S.csymbol := by
  unfold Op.csymbol
  fun_prop

/-- **The compactness step of Section 1.6, third extension**: if `σ_S` vanishes on `𝕋^d` only at `(1, …, 1)`, then
for every `ε > 0` there is `B` with `|1 - e^{iφ_j}|² ≤ ε² + B² |σ_S(φ)|²` for every `φ`. -/
theorem symbol_bound_compact (S : Op d)
    (hzero : ∀ θ : Fin d → ℝ, S.csymbol θ = 0 → ∀ j, Complex.exp ((θ j : ℂ) * Complex.I) = 1)
    {ε : ℝ} (hε : 0 < ε) (j : Fin d) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ φ : Fin d → ℝ, ‖1 - Complex.exp ((φ j : ℂ) * Complex.I)‖ ^ 2 ≤
      ε ^ 2 + B ^ 2 * ‖S.csymbol φ‖ ^ 2 := by
  set K : Set (Fin d → ℝ) := Set.pi Set.univ fun _ => Set.Icc (-Real.pi) Real.pi with hKdef
  have hcont1 : Continuous fun φ : Fin d → ℝ => ‖1 - Complex.exp ((φ j : ℂ) * Complex.I)‖ := by
    fun_prop
  set Kε : Set (Fin d → ℝ) := K ∩ {φ | ε ≤ ‖1 - Complex.exp ((φ j : ℂ) * Complex.I)‖}
    with hKεdef
  have hKε : IsCompact Kε :=
    (isCompact_univ_pi fun _ => isCompact_Icc).inter_right (isClosed_le continuous_const hcont1)
  have hle2 : ∀ φ : Fin d → ℝ, ‖1 - Complex.exp ((φ j : ℂ) * Complex.I)‖ ≤ 2 := by
    intro φ
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, Complex.norm_exp_ofReal_mul_I]
    norm_num
  rcases Kε.eq_empty_or_nonempty with hempty | hne
  · refine ⟨0, le_rfl, fun φ => ?_⟩
    obtain ⟨φ', hφ'K, hexp, -⟩ := exists_box_rep_c φ
    have hlt : ‖1 - Complex.exp ((φ' j : ℂ) * Complex.I)‖ < ε := by
      by_contra hc
      push Not at hc
      have : φ' ∈ Kε := ⟨fun i _ => hφ'K i, hc⟩
      rw [hempty] at this
      exact this
    rw [← hexp j]
    nlinarith [norm_nonneg (1 - Complex.exp ((φ' j : ℂ) * Complex.I))]
  · obtain ⟨φ₀, hφ₀, hmin⟩ := hKε.exists_isMinOn hne (continuous_csymbol S).norm.continuousOn
    set δ := ‖S.csymbol φ₀‖ with hδdef
    have hδ : 0 < δ := by
      rcases (norm_nonneg (S.csymbol φ₀)).lt_or_eq with h | h
      · exact h
      · exfalso
        have h0 : S.csymbol φ₀ = 0 := norm_eq_zero.1 h.symm
        have h1 := hzero φ₀ h0 j
        have h2 := hφ₀.2
        simp only [Set.mem_setOf_eq, h1, sub_self, norm_zero] at h2
        linarith
    refine ⟨2 / δ, by positivity, fun φ => ?_⟩
    obtain ⟨φ', hφ'K, hexp, hcs⟩ := exists_box_rep_c φ
    rw [← hexp j, ← hcs S]
    by_cases hφ' : ε ≤ ‖1 - Complex.exp ((φ' j : ℂ) * Complex.I)‖
    · have hmem : φ' ∈ Kε := ⟨fun i _ => hφ'K i, hφ'⟩
      have h1 : δ ≤ ‖S.csymbol φ'‖ := hmin hmem
      have h2 := hle2 φ'
      have h3 : (2 / δ) ^ 2 * ‖S.csymbol φ'‖ ^ 2 ≥ 4 := by
        have : (2 / δ) * ‖S.csymbol φ'‖ ≥ 2 := by
          rw [ge_iff_le, div_mul_eq_mul_div, le_div_iff₀ hδ]
          linarith
        nlinarith
      nlinarith [norm_nonneg (1 - Complex.exp ((φ' j : ℂ) * Complex.I)), sq_nonneg ε]
    · push Not at hφ'
      nlinarith [norm_nonneg (1 - Complex.exp ((φ' j : ℂ) * Complex.I)),
        sq_nonneg ((2 / δ) * ‖S.csymbol φ'‖)]

/-! ### Transforms of shifts -/

/-- For `f` supported in `Q_{N₁}` and a shift `b` with `|b_k| + N₁ ≤ N`, the transform over `Q_N`
of `f(· + b)` is `e(-b)` times that of `f`. -/
theorem sum_shift_chE (N N₁ M : ℕ) (f : Pt d → ℝ) (hf : ∀ x, f x ≠ 0 → x ∈ cube d N₁)
    (b : Pt d) (hb : ∀ k, |b k| + N₁ ≤ N) (ν : Pt d) :
    ∑ x ∈ cube d N, (f (x + b) : ℂ) * chE M ν x =
      chE M ν (-b) * ∑ x ∈ cube d N, (f x : ℂ) * chE M ν x := by
  classical
  have hsub1 : (cube d N₁).image (· - b) ⊆ cube d N := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
    rw [mem_cube_iff'] at hz ⊢
    intro k
    have h1 := hz k
    have h2 := hb k
    simp only [Pi.sub_apply]
    constructor <;> cases abs_cases (b k) <;> omega
  have h1 : ∑ x ∈ cube d N, (f (x + b) : ℂ) * chE M ν x =
      ∑ x ∈ (cube d N₁).image (· - b), (f (x + b) : ℂ) * chE M ν x := by
    symm
    refine Finset.sum_subset hsub1 fun x _ hx => ?_
    have : f (x + b) = 0 := by
      by_contra hne
      exact hx (Finset.mem_image.2 ⟨x + b, hf _ hne, by simp⟩)
    rw [this, Complex.ofReal_zero, zero_mul]
  have hN₁ : cube d N₁ ⊆ cube d N := by
    intro x hx
    rw [mem_cube_iff'] at hx ⊢
    intro k
    have h1 := hx k
    have h2 := hb k
    constructor <;> cases abs_cases (b k) <;> omega
  have h2 : ∑ x ∈ cube d N, (f x : ℂ) * chE M ν x = ∑ x ∈ cube d N₁, (f x : ℂ) * chE M ν x := by
    symm
    refine Finset.sum_subset hN₁ fun x _ hx => ?_
    have : f x = 0 := by
      by_contra hne
      exact hx (hf _ hne)
    rw [this, Complex.ofReal_zero, zero_mul]
  rw [h1, Finset.sum_image (fun x _ y _ hxy => by simpa using hxy), h2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [sub_add_cancel, sub_eq_add_neg, chE_add]
  ring

/-- `e(-e_j) = e^{iφ_j}` and `Σ_b s_b e(-b) = σ_S(φ)` at `φ = -2πν/M`. -/
theorem chE_neg_unitVec (N : ℕ) (ν : Pt d) (j : Fin d) :
    chE N ν (-unitVec j) =
      Complex.exp (((-(2 * Real.pi * ν j / (4 * N + 1)) : ℝ) : ℂ) * Complex.I) := by
  unfold chE
  congr 1
  simp only [Pi.neg_apply, unitVec, Pi.single_apply, Int.cast_neg, mul_neg, Finset.sum_neg_distrib]
  simp only [apply_ite, Int.cast_one, Int.cast_zero, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  push_cast
  ring

theorem csymbol_chE (S : Op d) (N : ℕ) (ν : Pt d) :
    ∑ b ∈ S.coeff.support, (S.coeff b : ℂ) * chE N ν (-b) =
      S.csymbol (fun k => -(2 * Real.pi * ν k / (4 * N + 1))) := by
  unfold Op.csymbol chE
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 2
  push_cast
  simp only [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Pi.neg_apply, Int.cast_neg]
  ring

theorem exists_cube_support {f : Pt d → ℝ} (hf : (Function.support f).Finite) :
    ∃ N₁ : ℕ, ∀ x, f x ≠ 0 → x ∈ cube d N₁ := by
  classical
  refine ⟨hf.toFinset.sup fun x => Finset.univ.sup fun k => (x k).natAbs, fun x hx => ?_⟩
  rw [mem_cube_iff']
  intro k
  have h1 : (x k).natAbs ≤ Finset.univ.sup fun k => (x k).natAbs :=
    Finset.le_sup (f := fun k => (x k).natAbs) (Finset.mem_univ k)
  have h2 : (Finset.univ.sup fun k => (x k).natAbs) ≤
      hf.toFinset.sup fun x => Finset.univ.sup fun k => (x k).natAbs :=
    Finset.le_sup (f := fun x => Finset.univ.sup fun k => (x k).natAbs)
      (hf.mem_toFinset.2 hx)
  omega

theorem exists_cube_coeff (S : Op d) : ∃ a : ℕ, S.coeff.support ⊆ cube d a := by
  obtain ⟨a, ha⟩ := exists_cube_support (f := fun b => S.coeff b) S.coeff.hasFiniteSupport
  exact ⟨a, fun b hb => ha b (Finsupp.mem_support_iff.1 hb)⟩

/-- **Section 1.6, third extension, the compactness bound**, from the symbol bound and Parseval's identity on a
finite torus containing the supports. -/
theorem compactness_proof (S : Op d)
    (hzero : ∀ θ : Fin d → ℝ, S.csymbol θ = 0 → ∀ j, Complex.exp ((θ j : ℂ) * Complex.I) = 1) :
    ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ f : Pt d → ℝ, (Function.support f).Finite → ∀ j : Fin d,
      Real.sqrt (∑ᶠ x, LSA.fwdDiff j f x ^ 2) ≤
        ε * Real.sqrt (∑ᶠ x, f x ^ 2) + B * Real.sqrt (∑ᶠ x, S.apply f x ^ 2) := by
  intro ε hε
  choose B hB0 hB using fun j => symbol_bound_compact S hzero hε j
  refine ⟨∑ j, B j, fun f hf j => ?_⟩
  obtain ⟨N₁, hN₁⟩ := exists_cube_support hf
  obtain ⟨a, ha⟩ := exists_cube_coeff S
  set N := N₁ + a + 1 with hN
  have hsupp : ∀ g : Pt d → ℝ, (∀ x, g x ≠ 0 → x ∈ cube d N) →
      ∑ᶠ x, g x ^ 2 = ∑ x ∈ cube d N, g x ^ 2 := by
    intro g hg
    apply finsum_eq_sum_of_support_subset
    intro x hx
    by_contra h
    have : g x = 0 := by by_contra h'; exact h (hg x h')
    exact hx (by simp [this])
  have hfN : ∀ x, f x ≠ 0 → x ∈ cube d N := fun x hx => by
    have := (mem_cube_iff'.1 (hN₁ x hx))
    rw [mem_cube_iff']; intro k; have := this k; constructor <;> omega
  have hDN : ∀ x, LSA.fwdDiff j f x ≠ 0 → x ∈ cube d N := by
    intro x hx
    rw [mem_cube_iff']
    intro k
    by_cases h0 : f x = 0
    · have h1 : f (x + unitVec j) ≠ 0 := by
        intro h1; apply hx; simp [LSA.fwdDiff, h0, h1]
      have := mem_cube_iff'.1 (hN₁ _ h1) k
      simp only [Pi.add_apply, unitVec, Pi.single_apply] at this
      split_ifs at this <;> constructor <;> omega
    · have := mem_cube_iff'.1 (hN₁ _ h0) k
      constructor <;> omega
  have hSN : ∀ x, S.apply f x ≠ 0 → x ∈ cube d N := by
    intro x hx
    obtain ⟨b, hb, hfb⟩ : ∃ b ∈ S.coeff.support, f (x + b) ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hx (Finset.sum_eq_zero fun b hb => by rw [hc b hb, mul_zero])
    rw [mem_cube_iff']
    intro k
    have h1 := mem_cube_iff'.1 (hN₁ _ hfb) k
    have h2 := mem_cube_iff'.1 (ha hb) k
    simp only [Pi.add_apply] at h1
    constructor <;> omega
  rw [hsupp _ hfN, hsupp _ hDN, hsupp _ hSN]
  -- the transforms of `D_j f` and `S f`
  set fh : Pt d → ℂ := fun ν => ∑ x ∈ cube d N, (f x : ℂ) * chE N ν x with hfh
  have hD : ∀ ν, ∑ x ∈ cube d N, (LSA.fwdDiff j f x : ℂ) * chE N ν x =
      (chE N ν (-unitVec j) - 1) * fh ν := by
    intro ν
    simp only [LSA.fwdDiff, Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib]
    rw [sum_shift_chE N N₁ N f hN₁ (unitVec j) (fun k => ?_) ν]
    · rw [hfh]; ring
    · simp only [unitVec, Pi.single_apply]
      split_ifs <;> simp [hN] <;> omega
  have hS : ∀ ν, ∑ x ∈ cube d N, (S.apply f x : ℂ) * chE N ν x =
      (∑ b ∈ S.coeff.support, (S.coeff b : ℂ) * chE N ν (-b)) * fh ν := by
    intro ν
    simp only [Op.apply, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b hb => ?_
    simp only [mul_assoc, ← Finset.mul_sum]
    have hbk : ∀ k, |b k| + N₁ ≤ N := by
      intro k
      have := mem_cube_iff'.1 (ha hb) k
      rw [hN]
      cases abs_cases (b k) <;> omega
    rw [sum_shift_chE N N₁ N f hN₁ b hbk ν]
  -- the pointwise multiplier bound on the dual torus
  have hpt : ∀ ν, ‖∑ x ∈ cube d N, (LSA.fwdDiff j f x : ℂ) * chE N ν x‖ ^ 2 ≤
      ε ^ 2 * ‖fh ν‖ ^ 2 + B j ^ 2 * ‖∑ x ∈ cube d N, (S.apply f x : ℂ) * chE N ν x‖ ^ 2 := by
    intro ν
    rw [hD, hS, norm_mul, norm_mul, mul_pow, mul_pow]
    have h1 := hB j (fun k => -(2 * Real.pi * (ν k : ℝ) / (4 * (N : ℝ) + 1)))
    beta_reduce at h1
    rw [← chE_neg_unitVec, ← csymbol_chE, norm_sub_rev] at h1
    nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖fh ν‖)]
  have hsum := Finset.sum_le_sum fun ν (_ : ν ∈ cube d (2 * N)) => hpt ν
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, parseval, hfh, parseval,
    parseval] at hsum
  set X := ∑ x ∈ cube d N, f x ^ 2 with hX
  set Y := ∑ x ∈ cube d N, S.apply f x ^ 2 with hY
  set Z := ∑ x ∈ cube d N, LSA.fwdDiff j f x ^ 2 with hZ
  have hM : 0 < (4 * (N : ℝ) + 1) ^ d := by positivity
  have key : Z ≤ ε ^ 2 * X + B j ^ 2 * Y := by
    have : (4 * (N : ℝ) + 1) ^ d * Z ≤ (4 * (N : ℝ) + 1) ^ d * (ε ^ 2 * X + B j ^ 2 * Y) := by
      linarith
    exact le_of_mul_le_mul_left this hM
  have hX0 : 0 ≤ X := Finset.sum_nonneg fun x _ => sq_nonneg _
  have hY0 : 0 ≤ Y := Finset.sum_nonneg fun x _ => sq_nonneg _
  have hBj : B j ≤ ∑ j, B j := Finset.single_le_sum (fun i _ => hB0 i) (Finset.mem_univ j)
  calc Real.sqrt Z ≤ Real.sqrt (ε ^ 2 * X + B j ^ 2 * Y) := Real.sqrt_le_sqrt key
    _ ≤ ε * Real.sqrt X + B j * Real.sqrt Y := by
        refine Real.sqrt_le_iff.2 ⟨add_nonneg (mul_nonneg hε.le (Real.sqrt_nonneg _))
          (mul_nonneg (hB0 j) (Real.sqrt_nonneg _)), ?_⟩
        have h1 := Real.sq_sqrt hX0
        have h2 := Real.sq_sqrt hY0
        nlinarith [mul_nonneg (mul_nonneg hε.le (hB0 j))
          (mul_nonneg (Real.sqrt_nonneg X) (Real.sqrt_nonneg Y))]
    _ ≤ ε * Real.sqrt X + (∑ j, B j) * Real.sqrt Y := by
        gcongr

theorem compactness_main (S : Op d)
    (hzero : ∀ θ : Fin d → ℝ, S.csymbol θ = 0 → ∀ j, Complex.exp ((θ j : ℂ) * Complex.I) = 1) :
    ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ f : Pt d → ℝ, (Function.support f).Finite → ∀ j : Fin d,
      Real.sqrt (∑ᶠ x, LSA.fwdDiff j f x ^ 2) ≤
        ε * Real.sqrt (∑ᶠ x, f x ^ 2) + B * Real.sqrt (∑ᶠ x, S.apply f x ^ 2) :=
  compactness_proof S hzero

/-! ### `L²` norms on finite sets -/

theorem l2_nonneg (Q : Finset (Pt d)) (f : Pt d → ℝ) : 0 ≤ l2Norm Q f := Real.sqrt_nonneg _

theorem l2_add_le (Q : Finset (Pt d)) (f g : Pt d → ℝ) :
    l2Norm Q (fun x => f x + g x) ≤ l2Norm Q f + l2Norm Q g := by
  unfold l2Norm
  refine Real.sqrt_le_iff.2 ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  have h1 := Real.sq_sqrt (Finset.sum_nonneg fun x (_ : x ∈ Q) => sq_nonneg (f x))
  have h2 := Real.sq_sqrt (Finset.sum_nonneg fun x (_ : x ∈ Q) => sq_nonneg (g x))
  have h3 := Real.sum_mul_le_sqrt_mul_sqrt Q f g
  have e : ∑ x ∈ Q, (f x + g x) ^ 2 =
      ∑ x ∈ Q, f x ^ 2 + 2 * ∑ x ∈ Q, f x * g x + ∑ x ∈ Q, g x ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  rw [e]
  nlinarith

theorem l2_smul (Q : Finset (Pt d)) (c : ℝ) (f : Pt d → ℝ) :
    l2Norm Q (fun x => c * f x) = |c| * l2Norm Q f := by
  unfold l2Norm
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg c), Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

theorem l2_sum_le {ι : Type*} (s : Finset ι) (Q : Finset (Pt d)) (f : ι → Pt d → ℝ) :
    l2Norm Q (fun x => ∑ i ∈ s, f i x) ≤ ∑ i ∈ s, l2Norm Q (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [l2Norm]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (l2_add_le Q (f a) fun x => ∑ i ∈ s, f i x).trans (by linarith)

theorem l2_mono_set {Q Q' : Finset (Pt d)} (h : Q ⊆ Q') (f : Pt d → ℝ) :
    l2Norm Q f ≤ l2Norm Q' f :=
  Real.sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ => sq_nonneg _)

theorem l2_mono_fun (Q : Finset (Pt d)) {f g : Pt d → ℝ} (h : ∀ x ∈ Q, |f x| ≤ |g x|) :
    l2Norm Q f ≤ l2Norm Q g := by
  unfold l2Norm
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun x hx => ?_)
  have := h x hx
  rw [← sq_abs (f x), ← sq_abs (g x)]
  exact pow_le_pow_left₀ (abs_nonneg _) this 2

theorem abs_le_l2 {Q : Finset (Pt d)} {x : Pt d} (hx : x ∈ Q) (f : Pt d → ℝ) :
    |f x| ≤ l2Norm Q f := by
  unfold l2Norm
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun y => f y ^ 2)
    (fun y _ => sq_nonneg _) hx)

theorem l2_le_of_abs_le (Q : Finset (Pt d)) {f : Pt d → ℝ} {G : ℝ} (hG : ∀ x ∈ Q, |f x| ≤ G) :
    l2Norm Q f ≤ Real.sqrt Q.card * G := by
  rcases Q.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp [l2Norm]
  have hG0 : 0 ≤ G := (abs_nonneg _).trans (hG x₀ hx₀)
  unfold l2Norm
  rw [← Real.sqrt_sq hG0, ← Real.sqrt_mul (Nat.cast_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ x ∈ Q, f x ^ 2 ≤ ∑ _x ∈ Q, G ^ 2 := Finset.sum_le_sum fun x hx => by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hG x hx) 2
    _ = Q.card * G ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]

theorem l2_zero_fun (Q : Finset (Pt d)) : l2Norm Q (fun _ => (0 : ℝ)) = 0 := by
  simp [l2Norm]

/-! ### Differences, translates and the operator -/

theorem apply_fwdDiff (S : Op d) (j : Fin d) (h : Pt d → ℝ) :
    S.apply (LSA.fwdDiff j h) = LSA.fwdDiff j (S.apply h) := by
  funext x
  simp only [Op.apply, LSA.fwdDiff, mul_sub, Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [add_right_comm]

theorem apply_iter_fwdDiff (S : Op d) (j : Fin d) (ℓ : ℕ) (h : Pt d → ℝ) :
    S.apply ((LSA.fwdDiff j)^[ℓ] h) = (LSA.fwdDiff j)^[ℓ] (S.apply h) := by
  induction ℓ with
  | zero => rfl
  | succ ℓ ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', apply_fwdDiff, ih]

theorem iter_fwdDiff_zero (j : Fin d) (ℓ : ℕ) :
    (LSA.fwdDiff j)^[ℓ] (fun _ : Pt d => (0 : ℝ)) = fun _ => 0 := by
  induction ℓ with
  | zero => rfl
  | succ ℓ ih =>
    rw [Function.iterate_succ_apply', ih]
    funext x; simp [LSA.fwdDiff]

theorem l2_shift_le {a : ℕ} {b : Pt d} (hb : b ∈ cube d a) (T : ℕ) (h : Pt d → ℝ) :
    l2Norm (cube d T) (fun x => h (x + b)) ≤ l2Norm (cube d (T + a)) h := by
  classical
  unfold l2Norm
  refine Real.sqrt_le_sqrt ?_
  rw [← Finset.sum_image (f := fun y => h y ^ 2) (g := fun x => x + b)
    (fun x _ y _ hxy => add_right_cancel hxy)]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => sq_nonneg _
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
  exact Op.OpAlg.add_mem_cube hx hb

/-- `‖S h‖_{L²(Q_T)} ≤ A ‖h‖_{L²(Q_{T+a})}`, `A = Σ_b |s_b|`, if `S` has shifts in `Q_a`. -/
theorem l2_apply_le (S : Op d) {a : ℕ} (ha : S.coeff.support ⊆ cube d a) (T : ℕ)
    (h : Pt d → ℝ) :
    l2Norm (cube d T) (S.apply h) ≤
      (∑ b ∈ S.coeff.support, |S.coeff b|) * l2Norm (cube d (T + a)) h := by
  calc l2Norm (cube d T) (S.apply h)
      = l2Norm (cube d T) (fun x => ∑ b ∈ S.coeff.support, S.coeff b * h (x + b)) := rfl
    _ ≤ ∑ b ∈ S.coeff.support, l2Norm (cube d T) (fun x => S.coeff b * h (x + b)) :=
        l2_sum_le _ _ _
    _ = ∑ b ∈ S.coeff.support, |S.coeff b| * l2Norm (cube d T) (fun x => h (x + b)) :=
        Finset.sum_congr rfl fun b _ => l2_smul _ _ _
    _ ≤ ∑ b ∈ S.coeff.support, |S.coeff b| * l2Norm (cube d (T + a)) h :=
        Finset.sum_le_sum fun b hb =>
          mul_le_mul_of_nonneg_left (l2_shift_le (ha hb) T h) (abs_nonneg _)
    _ = _ := by rw [Finset.sum_mul]

/-! ### The sup norm and a Lipschitz cutoff -/

/-- `|x|_∞`. -/
def supN (x : Pt d) : ℕ := Finset.univ.sup fun k => (x k).natAbs

theorem mem_cube_iff_supN {n : ℕ} {x : Pt d} : x ∈ cube d n ↔ supN x ≤ n := by
  rw [mem_cube_iff', supN, Finset.sup_le_iff]
  refine forall_congr' fun k => ?_
  simp only [Finset.mem_univ, true_implies]
  omega

theorem supN_add_le (x b : Pt d) : supN (x + b) ≤ supN x + supN b := by
  rw [supN, Finset.sup_le_iff]
  intro k _
  have h1 : (x k).natAbs ≤ supN x := Finset.le_sup (f := fun k => (x k).natAbs) (mem_univ k)
  have h2 : (b k).natAbs ≤ supN b := Finset.le_sup (f := fun k => (b k).natAbs) (mem_univ k)
  simp only [Pi.add_apply]
  omega

theorem supN_le_add (x b : Pt d) : supN x ≤ supN (x + b) + supN b := by
  rw [supN, Finset.sup_le_iff]
  intro k _
  have h1 : ((x + b) k).natAbs ≤ supN (x + b) :=
    Finset.le_sup (f := fun k => ((x + b) k).natAbs) (mem_univ k)
  have h2 : (b k).natAbs ≤ supN b := Finset.le_sup (f := fun k => (b k).natAbs) (mem_univ k)
  simp only [Pi.add_apply] at h1
  omega

/-- The cutoff `χ = 1` on `Q_{t+1}`, `χ = 0` off `Q_{t+w-1}`, linear in `|x|_∞` in between. -/
def chi (t w : ℕ) (x : Pt d) : ℝ :=
  min 1 (max 0 (((t + w : ℝ) - supN x) / ((w : ℝ) - 1)))

theorem chi_nonneg (t w : ℕ) (x : Pt d) : 0 ≤ chi t w x :=
  le_min zero_le_one (le_max_left _ _)

theorem chi_le_one (t w : ℕ) (x : Pt d) : chi t w x ≤ 1 := min_le_left _ _

theorem chi_eq_one {t w : ℕ} (hw : 2 ≤ w) {x : Pt d} (hx : supN x ≤ t + 1) : chi t w x = 1 := by
  have hw1 : (0 : ℝ) < (w : ℝ) - 1 := by
    have : (2 : ℝ) ≤ w := by exact_mod_cast hw
    linarith
  have hx' : (supN x : ℝ) ≤ t + 1 := by exact_mod_cast hx
  have : 1 ≤ ((t + w : ℝ) - supN x) / ((w : ℝ) - 1) := by
    rw [le_div_iff₀ hw1]; linarith
  unfold chi
  rw [min_eq_left (le_max_of_le_right this)]

theorem chi_eq_zero {t w : ℕ} (hw : 2 ≤ w) {x : Pt d} (hx : t + w ≤ supN x) :
    chi t w x = 0 := by
  have hw1 : (0 : ℝ) < (w : ℝ) - 1 := by
    have : (2 : ℝ) ≤ w := by exact_mod_cast hw
    linarith
  have hx' : (t + w : ℝ) ≤ supN x := by exact_mod_cast hx
  have : ((t + w : ℝ) - supN x) / ((w : ℝ) - 1) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) hw1.le
  unfold chi
  rw [max_eq_left this, min_eq_right zero_le_one]

theorem chi_lip {t w : ℕ} (hw : 2 ≤ w) (x b : Pt d) :
    |chi t w (x + b) - chi t w x| ≤ supN b / ((w : ℝ) - 1) := by
  have hw1 : (0 : ℝ) < (w : ℝ) - 1 := by
    have : (2 : ℝ) ≤ w := by exact_mod_cast hw
    linarith
  unfold chi
  set u := ((t + w : ℝ) - supN (x + b)) / ((w : ℝ) - 1)
  set v := ((t + w : ℝ) - supN x) / ((w : ℝ) - 1)
  refine (abs_min_sub_min_le_max (1 : ℝ) (max 0 u) 1 (max 0 v)).trans ?_
  rw [sub_self, abs_zero]
  refine max_le (div_nonneg (Nat.cast_nonneg _) hw1.le) ?_
  refine (abs_max_sub_max_le_max (0 : ℝ) u 0 v).trans ?_
  rw [sub_self, abs_zero]
  refine max_le (div_nonneg (Nat.cast_nonneg _) hw1.le) ?_
  rw [← sub_div, abs_div, abs_of_pos hw1]
  refine div_le_div_of_nonneg_right ?_ hw1.le
  have h1 := supN_add_le x b
  have h2 := supN_le_add x b
  have h1' : (supN (x + b) : ℝ) ≤ supN x + supN b := by exact_mod_cast h1
  have h2' : (supN x : ℝ) ≤ supN (x + b) + supN b := by exact_mod_cast h2
  rw [abs_le]
  constructor <;> linarith

theorem finsum_sq_eq_sum {F : Pt d → ℝ} {Q : Finset (Pt d)} (hF : ∀ x, F x ≠ 0 → x ∈ Q) :
    ∑ᶠ x, F x ^ 2 = ∑ x ∈ Q, F x ^ 2 := by
  apply finsum_eq_sum_of_support_subset
  intro x hx
  by_contra h
  have : F x = 0 := by by_contra h'; exact h (hF x h')
  exact hx (by simp [this])

/-- The remainder `Σ_b s_b (χ(x + b) - χ(x)) g(x + b)` of the commutator `[S, χ]`. -/
theorem l2_commutator_le (S : Op d) {a : ℕ} (ha : S.coeff.support ⊆ cube d a) {t w : ℕ}
    (hw : 2 ≤ w) (T : ℕ) (g : Pt d → ℝ) :
    l2Norm (cube d T) (fun x => ∑ b ∈ S.coeff.support,
        S.coeff b * ((chi t w (x + b) - chi t w x) * g (x + b))) ≤
      (∑ b ∈ S.coeff.support, |S.coeff b|) * (a / ((w : ℝ) - 1)) *
        l2Norm (cube d (T + a)) g := by
  have hw1 : (0 : ℝ) < (w : ℝ) - 1 := by
    have : (2 : ℝ) ≤ w := by exact_mod_cast hw
    linarith
  have hpt : ∀ x ∈ cube d T, |∑ b ∈ S.coeff.support,
      S.coeff b * ((chi t w (x + b) - chi t w x) * g (x + b))| ≤
      |(∑ b ∈ S.coeff.support, |S.coeff b| * ((a : ℝ) / ((w : ℝ) - 1)) * |g (x + b)|)| := by
    intro x _
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun b hb => ?_).trans (le_abs_self _))
    rw [abs_mul, abs_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
      (abs_nonneg _)
    refine (chi_lip hw x b).trans (div_le_div_of_nonneg_right ?_ hw1.le)
    exact_mod_cast mem_cube_iff_supN.1 (ha hb)
  refine (l2_mono_fun _ hpt).trans ?_
  refine (l2_sum_le _ _ _).trans ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun b hb => ?_
  have hc : 0 ≤ |S.coeff b| * ((a : ℝ) / ((w : ℝ) - 1)) :=
    mul_nonneg (abs_nonneg _) (div_nonneg (Nat.cast_nonneg _) hw1.le)
  rw [l2_smul, abs_of_nonneg hc]
  refine mul_le_mul_of_nonneg_left ?_ hc
  refine (l2_mono_fun _ fun x _ => by rw [abs_abs]).trans (l2_shift_le (ha hb) T g)

theorem supN_unitVec_le (j : Fin d) : supN (unitVec j : Pt d) ≤ 1 := by
  rw [supN, Finset.sup_le_iff]
  intro k _
  simp only [unitVec, Pi.single_apply]
  split_ifs <;> simp

/-- **The compactness bound localized with a cutoff**: if `B (Σ_b |s_b|) a ≤ ε (w - 1)`, then
`‖D_j g‖_{L²(Q_t)} ≤ 2ε ‖g‖_{L²(Q_{t+w+2a})} + B ‖S g‖_{L²(Q_{t+w+2a})}` for every `g`. -/
theorem local_bound (S : Op d) {a : ℕ} (ha : S.coeff.support ⊆ cube d a) {ε B : ℝ}
    (hε : 0 < ε) (hB0 : 0 ≤ B) (j : Fin d)
    (hC : ∀ f : Pt d → ℝ, (Function.support f).Finite →
      Real.sqrt (∑ᶠ x, LSA.fwdDiff j f x ^ 2) ≤
        ε * Real.sqrt (∑ᶠ x, f x ^ 2) + B * Real.sqrt (∑ᶠ x, S.apply f x ^ 2))
    {w : ℕ} (hw : 2 ≤ w)
    (hwB : B * ((∑ b ∈ S.coeff.support, |S.coeff b|) * (a / ((w : ℝ) - 1))) ≤ ε)
    (t : ℕ) (g : Pt d → ℝ) :
    l2Norm (cube d t) (LSA.fwdDiff j g) ≤
      2 * ε * l2Norm (cube d (t + w + 2 * a)) g +
        B * l2Norm (cube d (t + w + 2 * a)) (S.apply g) := by
  set f : Pt d → ℝ := fun x => chi t w x * g x with hf
  have hfsupp : ∀ x, f x ≠ 0 → x ∈ cube d (t + w) := by
    intro x hx
    rw [mem_cube_iff_supN]
    by_contra h
    push Not at h
    exact hx (by rw [hf]; simp only [chi_eq_zero hw h.le, zero_mul])
  have hfin : (Function.support f).Finite :=
    (cube d (t + w)).finite_toSet.subset fun x hx => hfsupp x hx
  have hDsupp : ∀ x, LSA.fwdDiff j f x ≠ 0 → x ∈ cube d (t + w + 1) := by
    intro x hx
    by_cases h0 : f x = 0
    · have h1 : f (x + unitVec j) ≠ 0 := by
        intro h1; apply hx; simp [LSA.fwdDiff, h0, h1]
      have := mem_cube_iff_supN.1 (hfsupp _ h1)
      have h2 := supN_le_add x (unitVec j)
      have h3 := supN_unitVec_le (d := d) j
      rw [mem_cube_iff_supN]; omega
    · exact cube_mono (by omega) (hfsupp x h0)
  have hSsupp : ∀ x, S.apply f x ≠ 0 → x ∈ cube d (t + w + a) := by
    intro x hx
    obtain ⟨b, hb, hfb⟩ : ∃ b ∈ S.coeff.support, f (x + b) ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hx (Finset.sum_eq_zero fun b hb => by rw [hc b hb, mul_zero])
    have h1 := mem_cube_iff_supN.1 (hfsupp _ hfb)
    have h2 := supN_le_add x b
    have h3 := mem_cube_iff_supN.1 (ha hb)
    rw [mem_cube_iff_supN]; omega
  have hCf := hC f hfin
  rw [finsum_sq_eq_sum hDsupp, finsum_sq_eq_sum hfsupp, finsum_sq_eq_sum hSsupp] at hCf
  -- the left side: `D_j f = D_j g` on `Q_t`
  have hL : l2Norm (cube d t) (LSA.fwdDiff j g) ≤ l2Norm (cube d (t + w + 1)) (LSA.fwdDiff j f) := by
    refine le_trans (le_of_eq ?_) (l2_mono_set (cube_mono (show t ≤ t + w + 1 by omega)) _)
    unfold l2Norm
    congr 1
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx' := mem_cube_iff_supN.1 hx
    have h2 := supN_add_le x (unitVec j)
    have h3 := supN_unitVec_le (d := d) j
    simp only [LSA.fwdDiff, hf, chi_eq_one hw (show supN x ≤ t + 1 by omega),
      chi_eq_one hw (show supN (x + unitVec j) ≤ t + 1 by omega), one_mul]
  -- `‖f‖ ≤ ‖g‖`
  have hF : l2Norm (cube d (t + w)) f ≤ l2Norm (cube d (t + w + 2 * a)) g := by
    refine (l2_mono_fun _ fun x _ => ?_).trans
      (l2_mono_set (cube_mono (show t + w ≤ t + w + 2 * a by omega)) _)
    rw [hf]; simp only [abs_mul, abs_of_nonneg (chi_nonneg t w x)]
    exact mul_le_of_le_one_left (abs_nonneg _) (chi_le_one t w x)
  -- `S f = χ S g + [S, χ] g`
  have hSf : S.apply f = fun x => chi t w x * S.apply g x + ∑ b ∈ S.coeff.support,
      S.coeff b * ((chi t w (x + b) - chi t w x) * g (x + b)) := by
    funext x
    simp only [Op.apply, hf, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  have hS1 : l2Norm (cube d (t + w + a)) (fun x => chi t w x * S.apply g x) ≤
      l2Norm (cube d (t + w + 2 * a)) (S.apply g) := by
    refine (l2_mono_fun _ fun x _ => ?_).trans
      (l2_mono_set (cube_mono (show t + w + a ≤ t + w + 2 * a by omega)) _)
    simp only [abs_mul, abs_of_nonneg (chi_nonneg t w x)]
    exact mul_le_of_le_one_left (abs_nonneg _) (chi_le_one t w x)
  have hS2 := l2_commutator_le S ha (t := t) hw (t + w + a) g
  have e2 : t + w + a + a = t + w + 2 * a := by ring
  rw [e2] at hS2
  have hSfb : l2Norm (cube d (t + w + a)) (S.apply f) ≤
      l2Norm (cube d (t + w + 2 * a)) (S.apply g) +
        (∑ b ∈ S.coeff.support, |S.coeff b|) * (a / ((w : ℝ) - 1)) *
          l2Norm (cube d (t + w + 2 * a)) g := by
    rw [hSf]; exact (l2_add_le _ _ _).trans (add_le_add hS1 hS2)
  have hX := l2_nonneg (cube d (t + w + 2 * a)) g
  calc l2Norm (cube d t) (LSA.fwdDiff j g)
      ≤ ε * l2Norm (cube d (t + w)) f + B * l2Norm (cube d (t + w + a)) (S.apply f) := hL.trans hCf
    _ ≤ ε * l2Norm (cube d (t + w + 2 * a)) g + B * (l2Norm (cube d (t + w + 2 * a)) (S.apply g) +
        (∑ b ∈ S.coeff.support, |S.coeff b|) * (a / ((w : ℝ) - 1)) *
          l2Norm (cube d (t + w + 2 * a)) g) := by gcongr
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hwB hX]

/-- **Iterating the localized bound** for solutions of `S^r g = 0`: with `μ = α + BA/λ`,
`‖D_j^ℓ g‖_{L²(Q_t)} ≤ μ^ℓ λ^{r-1} ‖g‖_{L²(Q_{t + ℓ(W + a)})}` for every `λ ≥ 1`. -/
theorem iter_bound (S : Op d) {a : ℕ} (j : Fin d) {α B A lam : ℝ} {W : ℕ}
    (hα : 0 ≤ α) (hB : 0 ≤ B) (hA : 0 ≤ A) (hlam : 1 ≤ lam)
    (hbase : ∀ (h : Pt d → ℝ) (t : ℕ), l2Norm (cube d t) (LSA.fwdDiff j h) ≤
      α * l2Norm (cube d (t + W)) h + B * l2Norm (cube d (t + W)) (S.apply h))
    (hS : ∀ (h : Pt d → ℝ) (T : ℕ), l2Norm (cube d T) (S.apply h) ≤
      A * l2Norm (cube d (T + a)) h) :
    ∀ ℓ r : ℕ, 1 ≤ r → ∀ g : Pt d → ℝ, (S ^ r).apply g = 0 → ∀ t : ℕ,
      l2Norm (cube d t) ((LSA.fwdDiff j)^[ℓ] g) ≤
        (α + B * A / lam) ^ ℓ * lam ^ (r - 1) * l2Norm (cube d (t + ℓ * (W + a))) g := by
  have hlam0 : 0 < lam := by linarith
  have hμ : 0 ≤ α + B * A / lam := by positivity
  intro ℓ
  induction ℓ with
  | zero =>
    intro r _ g _ t
    simp only [Function.iterate_zero, id, pow_zero, one_mul, zero_mul, add_zero]
    exact le_mul_of_one_le_left (l2_nonneg _ _) (one_le_pow₀ hlam)
  | succ ℓ ih =>
    intro r hr g hg t
    set μ := α + B * A / lam with hμdef
    set X := l2Norm (cube d (t + (ℓ + 1) * (W + a))) g with hX
    have hX0 : 0 ≤ X := l2_nonneg _ _
    have e1 : t + W + ℓ * (W + a) + a = t + (ℓ + 1) * (W + a) := by ring
    have hmono : l2Norm (cube d (t + W + ℓ * (W + a))) g ≤ X :=
      l2_mono_set (cube_mono (by rw [← e1]; omega)) g
    rw [Function.iterate_succ_apply']
    have h1 := hbase ((LSA.fwdDiff j)^[ℓ] g) t
    have h2 : l2Norm (cube d (t + W)) ((LSA.fwdDiff j)^[ℓ] g) ≤ μ ^ ℓ * lam ^ (r - 1) * X :=
      (ih r hr g hg (t + W)).trans (mul_le_mul_of_nonneg_left hmono (by positivity))
    have h3 : l2Norm (cube d (t + W)) (S.apply ((LSA.fwdDiff j)^[ℓ] g)) ≤
        μ ^ ℓ * lam ^ (r - 1) / lam * A * X := by
      rw [apply_iter_fwdDiff]
      rcases Nat.lt_or_ge r 2 with hr1 | hr2
      · have hr1' : r = 1 := by omega
        subst hr1'
        rw [pow_one] at hg
        rw [hg]
        have : (LSA.fwdDiff j)^[ℓ] (0 : Pt d → ℝ) = fun _ => 0 := iter_fwdDiff_zero j ℓ
        rw [this, l2_zero_fun]
        positivity
      · have hg' : (S ^ (r - 1)).apply (S.apply g) = 0 := by
          rw [← Op.apply_mul, ← pow_succ, Nat.sub_add_cancel (by omega)]; exact hg
        have h4 := ih (r - 1) (by omega) (S.apply g) hg' (t + W)
        have h5 := hS g (t + W + ℓ * (W + a))
        rw [e1] at h5
        have hpow : lam ^ (r - 1 - 1) = lam ^ (r - 1) / lam := by
          rw [eq_div_iff hlam0.ne', ← pow_succ, Nat.sub_add_cancel (by omega)]
        rw [hpow] at h4
        calc _ ≤ μ ^ ℓ * (lam ^ (r - 1) / lam) *
              l2Norm (cube d (t + W + ℓ * (W + a))) (S.apply g) := h4
          _ ≤ μ ^ ℓ * (lam ^ (r - 1) / lam) * (A * X) :=
              mul_le_mul_of_nonneg_left h5 (by positivity)
          _ = _ := by ring
    calc l2Norm (cube d t) (LSA.fwdDiff j ((LSA.fwdDiff j)^[ℓ] g))
        ≤ α * (μ ^ ℓ * lam ^ (r - 1) * X) + B * (μ ^ ℓ * lam ^ (r - 1) / lam * A * X) :=
          h1.trans (add_le_add (mul_le_mul_of_nonneg_left h2 hα)
            (mul_le_mul_of_nonneg_left h3 hB))
      _ = μ ^ (ℓ + 1) * lam ^ (r - 1) * X := by
          rw [hμdef, pow_succ]
          field_simp

/-! ### Newton interpolation on a line -/

/-- A polynomial function of one variable, composed with the coordinate `x ↦ x_j`. -/
theorem isPolyDeg_comp_coord (j : Fin d) :
    ∀ (D : ℕ) (P : Pt 1 → ℝ), IsPolyDeg D P → IsPolyDeg D (fun x : Pt d => P (fun _ => x j)) := by
  intro D
  induction D with
  | zero =>
    intro P hP x y
    exact hP _ _
  | succ D ih =>
    intro P hP b
    have := ih (fun z => P (z + fun _ => b j) - P z) (hP (fun _ => b j))
    convert this using 2 with x
    have e : (fun _ : Fin 1 => (x + b) j) = (fun _ => x j) + fun _ => b j := by
      funext; simp
    simp only []
    rw [e]

theorem iterDiff_one (β : Fin 1 → ℕ) (u : Pt 1 → ℝ) :
    LSA.iterDiff β u = (LSA.fwdDiff 0)^[β 0] u := by
  simp [LSA.iterDiff, List.finRange_succ]

theorem iter_line_eq (j : Fin d) (y : Pt d) (v : Pt d → ℝ) (k : ℕ) (z : Pt 1) :
    (LSA.fwdDiff 0)^[k] (fun z : Pt 1 => v (Function.update y j (z 0))) z =
      (LSA.fwdDiff j)^[k] v (Function.update y j (z 0)) := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    simp only [LSA.fwdDiff]
    rw [ih, ih]
    have : (z + unitVec (0 : Fin 1)) 0 = z 0 + 1 := by simp [unitVec]
    rw [this, LSA.Roots.update_add_one]

/-- **Newton interpolation on a line in direction `e_j`**: if the `(m+1)`-st differences of `v`
along the segment `{update y j s : |s| ≤ q}` are at most `δ`, then `v` is within `C(2q, m+1) δ` of a
polynomial function of degree at most `m` on the segment. -/
theorem newton_line (j : Fin d) (y : Pt d) (v : Pt d → ℝ) (q m : ℕ) (δ : ℝ)
    (hδ : ∀ s : ℤ, -(q : ℤ) ≤ s → s ≤ q →
      |(LSA.fwdDiff j)^[m + 1] v (Function.update y j s)| ≤ δ) :
    ∃ P : Pt d → ℝ, IsPolyDeg m P ∧ ∀ s : ℤ, -(q : ℤ) ≤ s → s ≤ q →
      |v (Function.update y j s) - P (Function.update y j s)| ≤
        ((2 * q).choose (m + 1) : ℝ) * δ := by
  set φ : Pt 1 → ℝ := fun z => v (Function.update y j (z 0)) with hφ
  have hmem : ∀ z : Pt 1, z ∈ cube 1 q → -(q : ℤ) ≤ z 0 ∧ z 0 ≤ q := fun z hz => by
    simpa using Fintype.mem_piFinset.1 hz 0
  obtain ⟨P₁, hP₁, hP₁b⟩ := LSA.newton (d := 1) q (m + 1) (by omega) φ δ (fun β hβ z hz => by
    have hβ0 : β 0 = m + 1 := by simpa using hβ
    rw [iterDiff_one, hβ0, hφ, iter_line_eq]
    exact hδ _ (hmem z hz).1 (hmem z hz).2)
  refine ⟨fun x => P₁ (fun _ => x j), isPolyDeg_comp_coord j m P₁ (by simpa using hP₁),
    fun s hs1 hs2 => ?_⟩
  have hz : (fun _ : Fin 1 => s) ∈ cube 1 q := by
    simp only [cube, Fintype.mem_piFinset, Finset.mem_Icc]
    exact fun _ => ⟨hs1, hs2⟩
  have := hP₁b _ hz
  simp only [hφ, Function.update_self] at this ⊢
  simpa using this

/-- `C(n, m) ≤ (en/m)^m` (copied from `LSA.Analyticity`, where it is private). -/
theorem choose_le_exp_mul_div_pow' (n m : ℕ) (hm : 1 ≤ m) :
    (n.choose m : ℝ) ≤ (Real.exp 1 * n / m) ^ m := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hexp := Real.pow_div_factorial_le_exp _ hmpos.le m
  rw [← Real.exp_one_pow] at hexp
  have hfac : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  calc (n.choose m : ℝ) ≤ (n : ℝ) ^ m / m.factorial := Nat.choose_le_pow_div m n
    _ = ((n : ℝ) / m) ^ m * ((m : ℝ) ^ m / m.factorial) := by
        rw [div_pow]; field_simp
    _ ≤ ((n : ℝ) / m) ^ m * Real.exp 1 ^ m := by gcongr
    _ = (Real.exp 1 * n / m) ^ m := by rw [← mul_pow]; ring

/-! ### Counting and sign lemmas for the root count -/

/-- `(7N)^d ≤ e^{cN}` for `N` large. -/
theorem poly_le_exp (d : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ N₀ : ℝ, 1 ≤ N₀ ∧ ∀ N : ℝ, N₀ ≤ N → (7 * N) ^ d ≤ Real.exp (c * N) := by
  refine ⟨max 1 (7 ^ d * (d + 1).factorial / c ^ (d + 1)), le_max_left _ _, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := (le_max_left _ _).trans hN
  have hN0 : 0 < N := by linarith
  have hN2 : 7 ^ d * (d + 1).factorial / c ^ (d + 1) ≤ N := (le_max_right _ _).trans hN
  have hfac : (0 : ℝ) < (d + 1).factorial := by exact_mod_cast Nat.factorial_pos _
  have h1 := Real.pow_div_factorial_le_exp (c * N) (by positivity) (d + 1)
  refine le_trans ?_ h1
  rw [le_div_iff₀ hfac, mul_pow, mul_pow, pow_succ, pow_succ]
  rw [div_le_iff₀ (by positivity), pow_succ] at hN2
  have hNd : 0 ≤ N ^ d := by positivity
  have := mul_le_mul_of_nonneg_left hN2 hNd
  linarith

/-- If `|F| > τ ≥ 0`, `|U| ≥ 1` and `|F U - P| < τ`, then `F P` has the sign of `U`. -/
theorem sign_of_approx' {F U P τ : ℝ} (hτ : 0 ≤ τ) (hF : τ < |F|) (hU : 1 ≤ |U|)
    (hP : |F * U - P| < τ) : 0 < F * P * U := by
  have hF0 : 0 < |F| := lt_of_le_of_lt hτ hF
  have hU0 : 0 < |U| := by linarith
  have h1 : |F * U * (F * U - P)| < (F * U) ^ 2 := by
    rw [abs_mul, abs_mul, ← sq_abs (F * U), abs_mul]
    have : |F - 0| = |F| := by rw [sub_zero]
    calc |F| * |U| * |F * U - P| < |F| * |U| * |F| :=
          mul_lt_mul_of_pos_left (hP.trans hF) (mul_pos hF0 hU0)
      _ ≤ (|F| * |U|) ^ 2 := by nlinarith
  have e : F * P * U = (F * U) ^ 2 - F * U * (F * U - P) := by ring
  rw [e]
  linarith [neg_abs_le (F * U * (F * U - P)), le_abs_self (F * U * (F * U - P))]

/-- The pairs of `C` with `|g| ≤ τ` at an endpoint number at most twice the sites of `Q_n` with
`|g| ≤ τ` (adapted from `LSA.Core`, where it is private). -/
theorem card_split_le' (j : Fin d) (n : ℕ) (g : Pt d → ℝ) (τ : ℝ) (C : Finset (Pt d))
    (hC : ∀ x ∈ C, x ∈ cube d n ∧ x + unitVec j ∈ cube d n) :
    C.card ≤ (C.filter (fun x => τ < |g x| ∧ τ < |g (x + unitVec j)|)).card +
      2 * ((cube d n).filter (fun x => |g x| ≤ τ)).card := by
  classical
  set Bad := (cube d n).filter (fun x => |g x| ≤ τ) with hBad
  rw [← Finset.card_filter_add_card_filter_not
    (fun x => τ < |g x| ∧ τ < |g (x + unitVec j)|)]
  gcongr
  calc (C.filter (fun x => ¬ (τ < |g x| ∧ τ < |g (x + unitVec j)|))).card
      ≤ (Bad ∪ Bad.image (fun y => y - unitVec j)).card := by
        apply Finset.card_le_card
        intro x hx
        rw [Finset.mem_filter] at hx
        obtain ⟨hxC, hx⟩ := hx
        rw [not_and_or, not_lt, not_lt] at hx
        rcases hx with h | h
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨(hC x hxC).1, h⟩)
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨x + unitVec j, Finset.mem_filter.mpr ⟨(hC x hxC).2, h⟩, by simp⟩)
    _ ≤ Bad.card + (Bad.image (fun y => y - unitVec j)).card := Finset.card_union_le _ _
    _ ≤ Bad.card + Bad.card := Nat.add_le_add_left Finset.card_image_le _
    _ = 2 * Bad.card := by ring

/-- The sites of `Q_n` with `y_j = 0`, one on each line in direction `e_j`. -/
theorem card_slice_le' (j : Fin d) (n : ℕ) :
    ((cube d n).filter (fun y => y j = 0)).card ≤ (2 * n + 1) ^ (d - 1) := by
  classical
  have h : (cube d n).filter (fun y => y j = 0) =
      Fintype.piFinset (fun i => if i = j then ({0} : Finset ℤ) else Finset.Icc (-(n : ℤ)) n) := by
    ext y
    simp only [Finset.mem_filter, cube, Fintype.mem_piFinset]
    constructor
    · rintro ⟨h1, h2⟩ i
      by_cases hi : i = j
      · subst hi; simp [h2]
      · simp [hi, h1 i]
    · intro h
      have hj : y j = 0 := by simpa using h j
      refine ⟨fun i => ?_, hj⟩
      by_cases hi : i = j
      · subst hi; simp [hj]
      · simpa [hi] using h i
  rw [h, Fintype.card_piFinset, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  rw [if_pos rfl, Finset.card_singleton, one_mul]
  rw [Finset.prod_congr rfl (fun i hi => by rw [if_neg (Finset.ne_of_mem_erase hi)]),
    Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
    Fintype.card_fin, Int.card_Icc]
  apply le_of_eq
  congr 1
  omega

/-- The error count of the root count: with `4ε ≤ p/(64e)`, the Newton error
`C(2q, m+1) (4ε)^{m+1} λ^D c G` is less than `(2 B^k)⁻¹` once `λ^D ≤ 2^m`, `B^k ≤ X`, `X⁴ = 2^m` and
`c G ≤ 2^m X³`. -/
theorem error_lt {p ε lam G Br X c : ℝ} {q m k D : ℕ} (hq : 1 ≤ q)
    (hm : p * q < m + 1) (hε : 0 < ε) (hεp : Real.exp 1 * 2 * (4 * ε) ≤ p / 8)
    (hlam0 : 0 ≤ lam) (hlam : lam ^ D ≤ 2 ^ m) (hX0 : 0 < X) (hX : X ^ 4 = 2 ^ m)
    (hBr0 : 0 < Br) (hBr : Br ^ k ≤ X) (hc0 : 0 ≤ c) (hG0 : 0 ≤ G)
    (hcard : c * G ≤ 2 ^ m * X ^ 3) :
    ((2 * q).choose (m + 1) : ℝ) * ((4 * ε) ^ (m + 1) * lam ^ D * (c * G)) <
      (2 * Br ^ k)⁻¹ := by
  have hm1 : (0 : ℝ) < m + 1 := by positivity
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have h1 := choose_le_exp_mul_div_pow' (2 * q) (m + 1) (by omega)
  have h2 : Real.exp 1 * ((2 * q : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) * (4 * ε) ≤ 1 / 8 := by
    push_cast
    rw [div_mul_eq_mul_div, div_le_iff₀ hm1]
    have : Real.exp 1 * (2 * q) * (4 * ε) = Real.exp 1 * 2 * (4 * ε) * q := by ring
    rw [this]
    nlinarith [mul_le_mul_of_nonneg_right hεp hq0.le]
  have h3 : ((2 * q).choose (m + 1) : ℝ) * (4 * ε) ^ (m + 1) ≤ (1 / 8) ^ (m + 1) := by
    calc ((2 * q).choose (m + 1) : ℝ) * (4 * ε) ^ (m + 1)
        ≤ (Real.exp 1 * ((2 * q : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ (m + 1) * (4 * ε) ^ (m + 1) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (Real.exp 1 * ((2 * q : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) * (4 * ε)) ^ (m + 1) :=
          (mul_pow _ _ _).symm
      _ ≤ (1 / 8) ^ (m + 1) := pow_le_pow_left₀ (by positivity) h2 _
  set t : ℝ := (2 : ℝ) ^ m with ht
  have ht0 : 0 < t := by positivity
  have h8 : ((1 : ℝ) / 8) ^ (m + 1) = 1 / (8 * t ^ 3) := by
    rw [ht, one_div_pow, pow_succ, ← pow_mul, show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_mul,
      mul_comm 3 m]
    ring
  have hlhs : ((2 * q).choose (m + 1) : ℝ) * ((4 * ε) ^ (m + 1) * lam ^ D * (c * G)) ≤
      1 / (8 * t ^ 3) * (t * (t * X ^ 3)) := by
    rw [← h8]
    calc ((2 * q).choose (m + 1) : ℝ) * ((4 * ε) ^ (m + 1) * lam ^ D * (c * G))
        = (((2 * q).choose (m + 1) : ℝ) * (4 * ε) ^ (m + 1)) * (lam ^ D * (c * G)) := by ring
      _ ≤ (1 / 8) ^ (m + 1) * (t * (t * X ^ 3)) :=
          mul_le_mul h3 (mul_le_mul hlam hcard (by positivity) (by positivity))
            (by positivity) (by positivity)
  have hrhs : (2 * X)⁻¹ ≤ (2 * Br ^ k)⁻¹ :=
    inv_anti₀ (by positivity) (by linarith)
  refine lt_of_le_of_lt hlhs (lt_of_lt_of_le ?_ hrhs)
  rw [show 1 / (8 * t ^ 3) * (t * (t * X ^ 3)) = X ^ 3 / (8 * t) by field_simp]
  rw [div_lt_iff₀ (by positivity), inv_mul_eq_div, lt_div_iff₀ (by positivity)]
  nlinarith [hX]

/-- **The root count on lines**: if on every line in direction `e_j` through `Q_q` the product
`F u` is within `τ` of a polynomial function of degree at most `m`, then the pairs satisfying (1.1)
with `|F| > τ` at both ends number at most `(dk + m) n^{d-1}`, since on each line `F P` changes
sign across each of them. -/
theorem root_count (j : Fin d) {q m k : ℕ} (u : Pt d → ℝ) (F : MvPolynomial (Fin d) ℝ)
    (hF : ∀ i, F.degreeOf i ≤ k) {τ : ℝ} (hτ : 0 ≤ τ)
    (happrox : ∀ y ∈ cube d q, y j = 0 → ∃ P : Pt d → ℝ, IsPolyDeg m P ∧
      ∀ s : ℤ, -(q : ℤ) ≤ s → s ≤ q →
        |evalZ F (Function.update y j s) * u (Function.update y j s) -
          P (Function.update y j s)| < τ)
    (Good : Finset (Pt d))
    (hGood : ∀ x ∈ Good, x ∈ cube d q ∧ x + unitVec j ∈ cube d q ∧ SignPair u j x ∧
      τ < |evalZ F x| ∧ τ < |evalZ F (x + unitVec j)|) :
    Good.card ≤ (d * k + m) * (2 * q + 1) ^ (d - 1) := by
  classical
  by_contra hlt
  push Not at hlt
  set slice := (cube d q).filter (fun y => y j = 0) with hslice
  have hmaps : ∀ x ∈ Good, Function.update x j 0 ∈ slice := by
    intro x hx
    rw [hslice, Finset.mem_filter, Function.update_self]
    refine ⟨?_, rfl⟩
    have := mem_cube_iff'.1 (hGood x hx).1
    rw [mem_cube_iff']
    intro i
    by_cases hi : i = j
    · subst hi; simp
    · rw [Function.update_of_ne hi]; exact this i
  have hcard : slice.card * (d * k + m) < Good.card :=
    lt_of_le_of_lt (by rw [mul_comm]; exact Nat.mul_le_mul_left _ (card_slice_le' j q)) hlt
  obtain ⟨y, hy, hfib⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmaps hcard
  have hyq : y ∈ cube d q := (Finset.mem_filter.1 hy).1
  have hyj : y j = 0 := (Finset.mem_filter.1 hy).2
  obtain ⟨P, hP, hPb⟩ := happrox y hyq hyj
  set fib := Good.filter (fun x => Function.update x j 0 = y) with hfibdef
  have hxy : ∀ x ∈ fib, x = Function.update y j (x j) := by
    intro x hx
    rw [← (Finset.mem_filter.1 hx).2, Function.update_idem, Function.update_eq_self]
  set T := fib.image (fun x => x j) with hT
  have hTcard : T.card = fib.card := Finset.card_image_of_injOn fun x hx x' hx' h => by
    rw [hxy x hx, hxy x' hx', h]
  have hJ : IsPolyDeg (d * k + m) ((fun x : Pt d => MvPolynomial.eval (fun i => (x i : ℝ)) F) * P) :=
    IsPolyDeg.mul (isPolyDeg_eval F hF) hP
  have hsign := card_sign_changes_le hJ y j T (fun t ht => by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ht
    have hxG := (Finset.mem_filter.1 hx).1
    obtain ⟨hxq, hx1q, ⟨hu, hu1, hu2⟩, hF1, hF2⟩ := hGood x hxG
    have e0 := hxy x hx
    have e1 : Function.update y j (x j + 1) = x + unitVec j := by
      rw [LSA.Roots.update_add_one, ← e0]
    have hq1 := (mem_cube_iff'.1 hxq) j
    have hq2 := (mem_cube_iff'.1 hx1q) j
    simp only [Pi.add_apply, unitVec, Pi.single_eq_same] at hq2
    have hA := hPb (x j) hq1.1 hq1.2
    have hB := hPb (x j + 1) (by omega) (by omega)
    rw [← e0] at hA
    rw [e1] at hB
    have s1 := sign_of_approx' hτ hF1 hu1 hA
    have s2 := sign_of_approx' hτ hF2 hu2 hB
    simp only [Pi.mul_apply]
    rw [← e0, e1]
    have key : (evalZ F x * P x) * (evalZ F (x + unitVec j) * P (x + unitVec j)) *
        (u x * u (x + unitVec j)) > 0 := by nlinarith
    by_contra hc
    push Not at hc
    have : (evalZ F x * P x) * (evalZ F (x + unitVec j) * P (x + unitVec j)) *
        (u x * u (x + unitVec j)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hc hu.le
    exact absurd key (not_lt.2 this))
  omega

/-- The approximation on each line: from the bound on `D_j^{m+1} v` in `L²(Q_q)` and `|v| ≤ G` on
`Q_T`, Newton interpolation gives a polynomial of degree at most `m` within `τ` of `v` on every
segment of a line in direction `e_j` through `Q_q`. -/
theorem line_approx (j : Fin d) {μ lam G τ : ℝ} {W q m r T : ℕ} (hμ : 0 ≤ μ) (hlam : 0 ≤ lam)
    (v : Pt d → ℝ)
    (hiter : l2Norm (cube d q) ((LSA.fwdDiff j)^[m + 1] v) ≤
      μ ^ (m + 1) * lam ^ (r - 1) * l2Norm (cube d (q + (m + 1) * W)) v)
    (hT : q + (m + 1) * W ≤ T) (hG : ∀ x ∈ cube d T, |v x| ≤ G)
    (herr : ((2 * q).choose (m + 1) : ℝ) *
      (μ ^ (m + 1) * lam ^ (r - 1) * (Real.sqrt ((cube d T).card) * G)) < τ) :
    ∀ y ∈ cube d q, y j = 0 → ∃ P : Pt d → ℝ, IsPolyDeg m P ∧
      ∀ s : ℤ, -(q : ℤ) ≤ s → s ≤ q →
        |v (Function.update y j s) - P (Function.update y j s)| < τ := by
  intro y hy _
  have hδ : ∀ s : ℤ, -(q : ℤ) ≤ s → s ≤ q →
      |(LSA.fwdDiff j)^[m + 1] v (Function.update y j s)| ≤
        μ ^ (m + 1) * lam ^ (r - 1) * (Real.sqrt ((cube d T).card) * G) := by
    intro s hs1 hs2
    have hmem : Function.update y j s ∈ cube d q := by
      have := mem_cube_iff'.1 hy
      rw [mem_cube_iff']
      intro i
      by_cases hi : i = j
      · subst hi; simp [hs1, hs2]
      · rw [Function.update_of_ne hi]; exact this i
    calc |(LSA.fwdDiff j)^[m + 1] v (Function.update y j s)|
        ≤ l2Norm (cube d q) ((LSA.fwdDiff j)^[m + 1] v) := abs_le_l2 hmem _
      _ ≤ μ ^ (m + 1) * lam ^ (r - 1) * l2Norm (cube d (q + (m + 1) * W)) v := hiter
      _ ≤ μ ^ (m + 1) * lam ^ (r - 1) * l2Norm (cube d T) v :=
          mul_le_mul_of_nonneg_left (l2_mono_set (cube_mono hT) v) (by positivity)
      _ ≤ μ ^ (m + 1) * lam ^ (r - 1) * (Real.sqrt ((cube d T).card) * G) :=
          mul_le_mul_of_nonneg_left (l2_le_of_abs_le _ hG) (by positivity)
  obtain ⟨P, hP, hPb⟩ := newton_line j y v q m _ hδ
  exact ⟨P, hP, fun s hs1 hs2 => (hPb s hs1 hs2).trans_lt herr⟩

/-- **The proof of Theorem 1.2 for one `N`**, with the approximation on lines in place of
Lemma 3.1: under the numerical conditions, `|E| ≥ (k + 1)^d` for `E = {x ∈ Q_{3N} : |u(x)| > G}`. -/
theorem core_fixed (hd : 1 ≤ d) (S : Op d) (j : Fin d) {p ε lam G N ρ CR BR : ℝ}
    {W q m k : ℕ}
    (hiter : ∀ g : Pt d → ℝ, (S ^ (d * k + 1)).apply g = 0 →
      l2Norm (cube d q) ((LSA.fwdDiff j)^[m + 1] g) ≤
        (4 * ε) ^ (m + 1) * lam ^ (d * k) * l2Norm (cube d (q + (m + 1) * W)) g)
    (hq : 1 ≤ q) (hqN : (q : ℝ) ≤ N) (hρ : 0 < ρ) (hρn : ρ * N ≤ ((2 * q + 1 : ℕ) : ℝ))
    (hp : 0 < p) (hp1 : p ≤ 1) (hm : (m : ℝ) ≤ p * q) (hpq : p * q < m + 1)
    (hdk : ((d * k : ℕ) : ℝ) ≤ m / 4)
    (hkR : (k : ℝ) ≤ (2 : ℝ) ^ (-((d : ℝ) + 1)) * (p / 16) * ((2 * q + 1 : ℕ) : ℝ))
    (hBR : (CR / (p / 16 * ρ)) ^ d ≤ BR) (hBR2 : 2 ≤ BR) (hBRk : BR ^ k ≤ (2 : ℝ) ^ ((m : ℝ) / 4))
    (hε : 0 < ε) (hεp : Real.exp 1 * 2 * (4 * ε) ≤ p / 8) (hlam0 : 0 ≤ lam)
    (hlamk : lam ^ (d * k) ≤ 2 ^ m) (hbox : q + (m + 1) * W ≤ ⌊3 * N⌋₊) (hN : 0 < N)
    (hG0 : 0 ≤ G) (hcardG : Real.sqrt ((cube d ⌊3 * N⌋₊).card) * G ≤ 2 ^ m) (hCR : 0 < CR)
    (hRemez : ∀ (N : ℝ) (q : ℕ), 1 ≤ q → (q : ℝ) ≤ N → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∀ A : Finset (Pt d), A ⊆ cube d q → δ * ((2 * q + 1 : ℕ) : ℝ) ^ d ≤ (A.card : ℝ) →
      ∀ (F : MvPolynomial (Fin d) ℝ) (k : ℕ), (∀ i, F.degreeOf i ≤ k) →
        (k : ℝ) ≤ (2 : ℝ) ^ (-((d : ℝ) + 1)) * δ * ((2 * q + 1 : ℕ) : ℝ) →
      ∀ M : ℝ, (∀ x ∈ A, |evalZ F x| ≤ M) →
        ∀ y : Fin d → ℝ, (∀ i, |y i| ≤ 3 * N) →
          |MvPolynomial.eval y F| ≤ (CR * N / (δ * ((2 * q + 1 : ℕ) : ℝ))) ^ (d * k) * M)
    (u : Pt d → ℝ) (hu : ∀ x, S.apply u x = 0)
    (hfrac : AtLeastFraction (edgesIn (cube d q) j) (SignPair u j) p) :
    (k + 1) ^ d ≤ ((cube d ⌊3 * N⌋₊).filter (fun x => G < |u x|)).card := by
  classical
  by_contra hlt
  push Not at hlt
  set E := (cube d ⌊3 * N⌋₊).filter (fun x => G < |u x|) with hE
  obtain ⟨F, hFdeg, hFE, hFle, hFmax⟩ := vanishing_poly N hN k E hlt
  set v : Pt d → ℝ := fun x => evalZ F x * u x with hv
  have hvG : ∀ x ∈ cube d ⌊3 * N⌋₊, |v x| ≤ G := by
    intro x hx
    by_cases hxE : x ∈ E
    · rw [hv]; simp only [hFE x hxE, zero_mul, abs_zero]; exact hG0
    · have hux : |u x| ≤ G := by
        by_contra h; push Not at h; exact hxE (Finset.mem_filter.2 ⟨hx, h⟩)
      have hFx : |evalZ F x| ≤ 1 := by
        refine hFle (fun i => (x i : ℝ)) fun i => ?_
        have h1 := (mem_cube_iff'.1 hx) i
        have h2 : ((⌊3 * N⌋₊ : ℕ) : ℝ) ≤ 3 * N := Nat.floor_le (by positivity)
        have h3 : |(x i : ℝ)| ≤ ((⌊3 * N⌋₊ : ℕ) : ℝ) := by
          rw [abs_le]; constructor <;> exact_mod_cast (by omega)
        linarith
      rw [hv]; simp only [abs_mul]
      calc |evalZ F x| * |u x| ≤ 1 * G :=
            mul_le_mul hFx hux (abs_nonneg _) zero_le_one
        _ = G := one_mul G
  have hvS : (S ^ (d * k + 1)).apply v = 0 :=
    funext (eq_3_1 S hu F (d * k) (Products.totalDegree_le_of_degreeOf_le F hFdeg))
  set τ : ℝ := (2 * BR ^ k)⁻¹ with hτ
  have hBR0 : 0 < BR := by linarith
  have hτ0 : 0 ≤ τ := by positivity
  set X : ℝ := (2 : ℝ) ^ ((m : ℝ) / 4) with hXdef
  have hX0 : 0 < X := by positivity
  have hX1 : 1 ≤ X := Real.one_le_rpow (by norm_num) (by positivity)
  have hX4 : X ^ 4 = 2 ^ m := by
    rw [hXdef, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hcard' : Real.sqrt ((cube d ⌊3 * N⌋₊).card) * G ≤ 2 ^ m * X ^ 3 :=
    hcardG.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hX1))
  have herr := error_lt hq hpq hε hεp hlam0 hlamk hX0 hX4 hBR0 hBRk (Real.sqrt_nonneg _) hG0
    hcard'
  have happrox := line_approx j (μ := 4 * ε) (lam := lam) (r := d * k + 1) (by positivity)
    hlam0 v (by rw [Nat.add_sub_cancel]; exact hiter v hvS) hbox hvG
    (by rw [Nat.add_sub_cancel]; exact herr)
  -- the pairs satisfying (1.1), and those with `|F| > τ` at both ends
  set C := (edgesIn (cube d q) j).filter (SignPair u j) with hC
  set Good := C.filter (fun x => τ < |evalZ F x| ∧ τ < |evalZ F (x + unitVec j)|) with hGood
  have hCmem : ∀ x ∈ C, x ∈ cube d q ∧ x + unitVec j ∈ cube d q := by
    intro x hx
    have := (Finset.mem_filter.1 (Finset.mem_filter.1 hx).1)
    exact ⟨this.1, this.2⟩
  have hroot := root_count j u F hFdeg hτ0 happrox Good (fun x hx => by
    have h1 := Finset.mem_filter.1 hx
    have h2 := Finset.mem_filter.1 h1.1
    exact ⟨(hCmem x h1.1).1, (hCmem x h1.1).2, h2.2, h1.2.1, h1.2.2⟩)
  have hsplit := card_split_le' j q (evalZ F) τ C hCmem
  have hsmall := few_small_F hd hCR hRemez hq hqN hρ hρn (δ := p / 16) (by positivity)
    (by linarith) hkR hBR hBR2 F hFdeg hFmax
  have hfrac' : p * ((edgesIn (cube d q) j).card : ℝ) ≤ (C.card : ℝ) := hfrac
  have hedges : ((edgesIn (cube d q) j).card : ℝ) = 2 * (q : ℝ) * (2 * (q : ℝ) + 1) ^ (d - 1) :=
    LSA.Prob.card_edges j q
  -- the count: `2pq n^{d-1} ≤ (dk + m) n^{d-1} + 2 (p/16) n^d`, but `dk + m + pn/8 < 2pq`
  set M : ℝ := (2 * (q : ℝ) + 1) ^ (d - 1) with hM
  have hM0 : 0 < M := by positivity
  have hq0 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hnd : (((2 * q + 1 : ℕ) : ℝ)) ^ d = (2 * (q : ℝ) + 1) * M := by
    rw [hM]; push_cast
    rw [← pow_succ', Nat.sub_add_cancel hd]
  have hroot' : (Good.card : ℝ) ≤ ((d * k : ℕ) + m : ℝ) * M := by
    have := hroot
    rw [hM]
    exact_mod_cast this
  have hsplit' : (C.card : ℝ) ≤ Good.card + 2 * ((cube d q).filter
      (fun x => |evalZ F x| ≤ τ)).card := by exact_mod_cast hsplit
  rw [hnd] at hsmall
  rw [hedges] at hfrac'
  set sm : ℝ := (((cube d q).filter (fun x => |evalZ F x| ≤ τ)).card : ℝ) with hsm
  set dk : ℝ := ((d * k : ℕ) : ℝ) with hdkdef
  have h1 : p * (2 * (q : ℝ) * M) ≤ (dk + m) * M + 2 * sm := by linarith
  have h3 : p * (2 * (q : ℝ) * M) < (dk + m) * M + 2 * (p / 16 * ((2 * (q : ℝ) + 1) * M)) := by
    linarith
  have hpq1 : p * 1 ≤ p * q := mul_le_mul_of_nonneg_left hq0 hp.le
  have hpq0 : 0 < p * q := by positivity
  have hlt2 : dk + m + 2 * (p / 16) * (2 * q + 1) < p * (2 * q) := by
    have e : 2 * (p / 16) * (2 * (q : ℝ) + 1) = (p * q) / 4 + (p * 1) / 8 := by ring
    rw [e]
    linarith
  have h4 := mul_lt_mul_of_pos_right hlt2 hM0
  have e1 : p * (2 * (q : ℝ) * M) = p * (2 * q) * M := by ring
  have e2 : (dk + m) * M + 2 * (p / 16 * ((2 * (q : ℝ) + 1) * M)) =
      (dk + m + 2 * (p / 16) * (2 * q + 1)) * M := by ring
  linarith

/-- The constants of the difference bound: with `ε = p/(64e)`, solutions of `S^r g = 0` satisfy
`‖D_j^ℓ g‖_{L²(Q_t)} ≤ (4ε)^ℓ λ^{r-1} ‖g‖_{L²(Q_{t+ℓW})}`, with `λ ≥ 1` and `W` depending on `S`
and `p`. -/
theorem op_constants (S : Op d)
    (hzero : ∀ θ : Fin d → ℝ, S.csymbol θ = 0 → ∀ j, Complex.exp ((θ j : ℂ) * Complex.I) = 1)
    {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    ∃ lam : ℝ, 1 ≤ lam ∧ ∃ W : ℕ, ∀ j : Fin d, ∀ ℓ r : ℕ, 1 ≤ r → ∀ g : Pt d → ℝ,
      (S ^ r).apply g = 0 → ∀ t : ℕ, l2Norm (cube d t) ((LSA.fwdDiff j)^[ℓ] g) ≤
        (4 * (p / (64 * Real.exp 1))) ^ ℓ * lam ^ (r - 1) * l2Norm (cube d (t + ℓ * W)) g := by
  set ε : ℝ := p / (64 * Real.exp 1) with hεdef
  have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hε : 0 < ε := by positivity
  have hε1 : 2 * ε ≤ 1 := by
    have : 2 * ε = p / (32 * Real.exp 1) := by rw [hεdef]; ring
    rw [this, div_le_one (by positivity)]
    linarith
  obtain ⟨a, ha⟩ := exists_cube_coeff S
  set A₀ := ∑ b ∈ S.coeff.support, |S.coeff b| with hA₀
  set A := max 1 A₀ with hA
  have hA1 : 1 ≤ A := le_max_left _ _
  have hA₀A : A₀ ≤ A := le_max_right _ _
  have hA₀0 : 0 ≤ A₀ := Finset.sum_nonneg fun b _ => abs_nonneg _
  obtain ⟨B₀, hB₀⟩ := compactness_proof S hzero ε hε
  set B := max 1 B₀ with hB
  have hB1 : 1 ≤ B := le_max_left _ _
  have hC : ∀ j : Fin d, ∀ f : Pt d → ℝ, (Function.support f).Finite →
      Real.sqrt (∑ᶠ x, LSA.fwdDiff j f x ^ 2) ≤
        ε * Real.sqrt (∑ᶠ x, f x ^ 2) + B * Real.sqrt (∑ᶠ x, S.apply f x ^ 2) := by
    intro j f hf
    refine (hB₀ f hf j).trans ?_
    gcongr
    exact le_max_right _ _
  set w : ℕ := ⌈B * A * a / ε⌉₊ + 2 with hw
  have hw2 : 2 ≤ w := by omega
  have hw1 : (0 : ℝ) < (w : ℝ) - 1 := by
    have : (2 : ℝ) ≤ w := by exact_mod_cast hw2
    linarith
  have hwB : B * (A₀ * (a / ((w : ℝ) - 1))) ≤ ε := by
    have hceil : B * A * a / ε ≤ (w : ℝ) - 1 := by
      have := Nat.le_ceil (B * A * a / ε)
      rw [hw]; push_cast; linarith
    rw [div_le_iff₀ hε] at hceil
    calc B * (A₀ * (a / ((w : ℝ) - 1))) ≤ B * (A * (a / ((w : ℝ) - 1))) := by
          gcongr
      _ = B * A * a / ((w : ℝ) - 1) := by ring
      _ ≤ ε := by rw [div_le_iff₀ hw1]; linarith
  set lam : ℝ := A * B / (2 * ε) with hlam
  have hlam1 : 1 ≤ lam := by
    rw [hlam, le_div_iff₀ (by positivity), one_mul]
    nlinarith
  refine ⟨lam, hlam1, w + 2 * a + a, fun j ℓ r hr g hg t => ?_⟩
  have hbase : ∀ (h : Pt d → ℝ) (t : ℕ), l2Norm (cube d t) (LSA.fwdDiff j h) ≤
      2 * ε * l2Norm (cube d (t + (w + 2 * a))) h +
        B * l2Norm (cube d (t + (w + 2 * a))) (S.apply h) := by
    intro h t
    have := local_bound S ha hε (by linarith) j (hC j) hw2 hwB t h
    rwa [← add_assoc]
  have hS : ∀ (h : Pt d → ℝ) (T : ℕ), l2Norm (cube d T) (S.apply h) ≤
      A * l2Norm (cube d (T + a)) h := fun h T =>
    (l2_apply_le S ha T h).trans (mul_le_mul_of_nonneg_right hA₀A (l2_nonneg _ _))
  have := iter_bound S j (by positivity) (by linarith) (by linarith) hlam1 hbase hS ℓ r hr g hg t
  have hμ : 2 * ε + B * A / lam = 4 * ε := by
    rw [hlam]; field_simp; ring
  rwa [hμ] at this

/-- **The growth estimate centred at the origin**, with `ρ` depending on `p`: for `N` large and any
threshold `1 ≤ G ≤ e^{ηN}`, if a fraction `p` of the pairs in `Q_{ρN}` satisfy (1.1), then
`|u| > G` on a fraction `κ` of `Q_{3N}`. -/
theorem core (hd : 1 ≤ d) (S : Op d)
    (hzero : ∀ θ : Fin d → ℝ, S.csymbol θ = 0 → ∀ j, Complex.exp ((θ j : ℂ) * Complex.I) = 1)
    {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 / 4 ∧ ∃ κ : ℝ, 0 < κ ∧ ∃ η : ℝ, 0 < η ∧ ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
      ∀ G : ℝ, 1 ≤ G → G ≤ Real.exp (η * N) → ∀ u : Pt d → ℝ, (∀ x, S.apply u x = 0) →
      ∀ j : Fin d, AtLeastFraction (edgesIn (cube d ⌊ρ * N⌋₊) j) (SignPair u j) p →
        AtLeastFraction (cube d ⌊3 * N⌋₊) (fun x => G < |u x|) κ := by
  obtain ⟨lam, hlam1, W, hiter⟩ := op_constants S hzero hp hp1
  set ε : ℝ := p / (64 * Real.exp 1) with hεdef
  have hε : 0 < ε := by positivity
  have hεp : Real.exp 1 * 2 * (4 * ε) ≤ p / 8 := by
    rw [hεdef]; field_simp; ring_nf; rfl
  set ρ : ℝ := 1 / (8 * ((W : ℝ) + 1)) with hρdef
  have hρ : 0 < ρ := by positivity
  have hρ4 : ρ ≤ 1 / 4 := by
    rw [hρdef]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [(Nat.cast_nonneg W : (0 : ℝ) ≤ W)])
  have hρW : ρ * ((W : ℝ) + 1) = 1 / 8 := by rw [hρdef]; field_simp
  obtain ⟨CR, hCR, hRemez⟩ := lemma_4_1 hd
  set BR : ℝ := max 2 ((CR / (p / 16 * ρ)) ^ d) with hBRdef
  obtain ⟨γ₁, hγ₁, hγ₁'⟩ := eq_4_1 (d := d) hd hCR hρ hp hp1
  have hloglam : 0 ≤ Real.log lam := Real.log_nonneg hlam1
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  set γ₂ : ℝ := Real.log 2 / (d * (Real.log lam + 1)) with hγ₂
  have hγ₂0 : 0 < γ₂ := by positivity
  set γ := min γ₁ γ₂ with hγ
  have hγ0 : 0 < γ := lt_min hγ₁ hγ₂0
  set c₀ : ℝ := Real.log 2 * (p * ρ) / 2 with hc₀
  have hc₀0 : 0 < c₀ := by positivity
  obtain ⟨N₁, hN₁1, hN₁⟩ := poly_le_exp d (c := c₀ / 2) (by positivity)
  refine ⟨ρ, hρ, hρ4, (γ * p * ρ / 14) ^ d, by positivity, c₀ / 2, by positivity,
    max (max N₁ (W : ℝ)) (max (1 / ρ) (4 / (p * ρ))), fun N hN G hG1 hGη u hu j hfrac => ?_⟩
  have hNN₁ : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNW : (W : ℝ) ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hNρ : 1 / ρ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hNpρ : 4 / (p * ρ) ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hN1 : 1 ≤ N := hN₁1.trans hNN₁
  have hN0 : 0 < N := by linarith
  have hρN1 : 1 ≤ ρ * N := by rwa [div_le_iff₀ hρ, mul_comm] at hNρ
  have hpρN : 4 ≤ p * ρ * N := by rwa [div_le_iff₀ (by positivity), mul_comm] at hNpρ
  set q := ⌊ρ * N⌋₊ with hqdef
  set m := ⌊p * (q : ℝ)⌋₊ with hmdef
  set k := ⌊γ * (m : ℝ)⌋₊ with hkdef
  have hq1 : 1 ≤ q := Nat.le_floor (by exact_mod_cast hρN1)
  have hqle : (q : ℝ) ≤ ρ * N := Nat.floor_le (by positivity)
  have hqgt : ρ * N < q + 1 := Nat.lt_floor_add_one _
  have hmle : (m : ℝ) ≤ p * q := Nat.floor_le (by positivity)
  have hmgt : p * q < m + 1 := Nat.lt_floor_add_one _
  have hmρ : p * ρ * N / 2 ≤ m := by
    have h1 : p * (ρ * N - 1) ≤ p * q := mul_le_mul_of_nonneg_left (by linarith) hp.le
    nlinarith
  -- the parameters of (4.1), for `k ≤ ⌊γ₁ m⌋`
  obtain ⟨h41a, h41b, h41c⟩ := hγ₁' N hN0.le
  set k₁ := ⌊γ₁ * (m : ℝ)⌋₊ with hk₁
  have hkk₁ : k ≤ k₁ :=
    Nat.floor_mono (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _))
  have hdk : ((d * k : ℕ) : ℝ) ≤ m / 4 :=
    le_trans (by exact_mod_cast Nat.mul_le_mul_left d hkk₁) h41a
  have hkR : (k : ℝ) ≤ (2 : ℝ) ^ (-((d : ℝ) + 1)) * (p / 16) * ((2 * q + 1 : ℕ) : ℝ) :=
    le_trans (by exact_mod_cast hkk₁) h41b
  have hBR1 : 1 ≤ BR := le_trans (by norm_num) (le_max_left _ _)
  have hBRk : BR ^ k ≤ (2 : ℝ) ^ ((m : ℝ) / 4) := (pow_le_pow_right₀ hBR1 hkk₁).trans h41c
  -- `λ^{dk} ≤ 2^m` by the choice of `γ₂`
  have hlam0 : 0 < lam := by linarith
  have hlamk : lam ^ (d * k) ≤ 2 ^ m := by
    have hk : (k : ℝ) ≤ γ₂ * m := (Nat.floor_le (by positivity)).trans
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _))
    have hdk2 : ((d * k : ℕ) : ℝ) * Real.log lam ≤ m * Real.log 2 := by
      push_cast
      calc (d : ℝ) * k * Real.log lam ≤ d * (γ₂ * m) * Real.log lam := by gcongr
        _ = m * Real.log 2 * (Real.log lam / (Real.log lam + 1)) := by
            rw [hγ₂]; field_simp
        _ ≤ m * Real.log 2 * 1 := by
            gcongr; exact div_le_one_of_le₀ (by linarith) (by positivity)
        _ = m * Real.log 2 := by ring
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    exact hdk2
  -- the boxes
  have hρN4 : ρ * N ≤ 1 / 4 * N := mul_le_mul_of_nonneg_right hρ4 hN0.le
  have hqN : (q : ℝ) ≤ N := by linarith
  have hρn : ρ * N ≤ ((2 * q + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hm1 : (m : ℝ) ≤ ρ * N :=
    calc (m : ℝ) ≤ p * q := hmle
      _ ≤ 1 * q := mul_le_mul_of_nonneg_right hp1 (Nat.cast_nonneg _)
      _ = q := one_mul _
      _ ≤ ρ * N := hqle
  have hbox : q + (m + 1) * W ≤ ⌊3 * N⌋₊ := by
    apply Nat.le_floor
    push_cast
    have hW0 : (0 : ℝ) ≤ W := Nat.cast_nonneg W
    have h1 : ((m : ℝ) + 1) * W ≤ (ρ * N + 1) * W := mul_le_mul_of_nonneg_right (by linarith) hW0
    have h2 : ρ * N * ((W : ℝ) + 1) = N / 8 := by
      rw [mul_comm ρ N, mul_assoc, hρW]; ring
    have h3 : (ρ * N + 1) * W = ρ * N * ((W : ℝ) + 1) - ρ * N + W := by ring
    linarith
  -- `|Q_{3N}|^{1/2} G ≤ (7N)^d e^{ηN} ≤ e^{c₀N} ≤ 2^m`
  have hcard : (((cube d ⌊3 * N⌋₊).card : ℕ) : ℝ) ≤ (7 * N) ^ d := by
    rw [LSA.Prob.card_cube]
    have : (2 * ((⌊3 * N⌋₊ : ℕ) : ℝ) + 1) ≤ 7 * N := by
      have := Nat.floor_le (show (0 : ℝ) ≤ 3 * N by positivity)
      linarith
    exact pow_le_pow_left₀ (by positivity) this d
  have hcard1 : (1 : ℝ) ≤ (((cube d ⌊3 * N⌋₊).card : ℕ) : ℝ) := by
    rw [LSA.Prob.card_cube]
    have : (0 : ℝ) ≤ ((⌊3 * N⌋₊ : ℕ) : ℝ) := Nat.cast_nonneg _
    exact one_le_pow₀ (by linarith)
  have hsq : Real.sqrt (((cube d ⌊3 * N⌋₊).card : ℕ) : ℝ) ≤ (((cube d ⌊3 * N⌋₊).card : ℕ) : ℝ) :=
    Real.sqrt_le_iff.2 ⟨by linarith, by rw [sq]; exact le_mul_of_one_le_left (by linarith) hcard1⟩
  have h2m : Real.exp (c₀ * N) ≤ 2 ^ m := by
    rw [← Real.exp_log (show (0 : ℝ) < 2 by norm_num), ← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left hmρ (Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num))
    have e : c₀ * N = Real.log 2 * (p * ρ * N / 2) := by rw [hc₀]; ring
    rw [e, mul_comm (m : ℝ)]
    exact this
  have hcardG : Real.sqrt (((cube d ⌊3 * N⌋₊).card : ℕ) : ℝ) * G ≤ 2 ^ m := by
    calc Real.sqrt (((cube d ⌊3 * N⌋₊).card : ℕ) : ℝ) * G
        ≤ Real.exp (c₀ / 2 * N) * Real.exp (c₀ / 2 * N) :=
          mul_le_mul (hsq.trans (hcard.trans (hN₁ N hNN₁))) hGη (by linarith)
            (Real.exp_pos _).le
      _ = Real.exp (c₀ * N) := by rw [← Real.exp_add]; ring_nf
      _ ≤ 2 ^ m := h2m
  have hiter' : ∀ g : Pt d → ℝ, (S ^ (d * k + 1)).apply g = 0 →
      l2Norm (cube d q) ((LSA.fwdDiff j)^[m + 1] g) ≤
        (4 * ε) ^ (m + 1) * lam ^ (d * k) * l2Norm (cube d (q + (m + 1) * W)) g := by
    intro g hg
    have := hiter j (m + 1) (d * k + 1) (by omega) g hg q
    rwa [Nat.add_sub_cancel] at this
  have hfix := core_fixed hd S j hiter' hq1 hqN hρ hρn hp hp1 hmle hmgt hdk hkR
    (le_max_right _ _) (le_max_left _ _) hBRk hε hεp hlam0.le hlamk hbox hN0 (by linarith)
    hcardG hCR hRemez u hu hfrac
  -- `κ |Q_{3N}| ≤ (γ p ρ N/2)^d ≤ (γ m)^d < (k + 1)^d ≤ |E|`
  unfold AtLeastFraction
  have hγm : γ * (p * ρ * N / 2) ≤ γ * m := mul_le_mul_of_nonneg_left hmρ hγ0.le
  have hk1 : γ * m < k + 1 := Nat.lt_floor_add_one _
  have hfix' : ((k + 1 : ℕ) : ℝ) ^ d ≤ (((cube d ⌊3 * N⌋₊).filter (fun x => G < |u x|)).card : ℝ) := by
    exact_mod_cast hfix
  calc (γ * p * ρ / 14) ^ d * (((cube d ⌊3 * N⌋₊).card : ℕ) : ℝ)
      ≤ (γ * p * ρ / 14) ^ d * (7 * N) ^ d := mul_le_mul_of_nonneg_left hcard (by positivity)
    _ = (γ * (p * ρ * N / 2)) ^ d := by rw [← mul_pow]; ring_nf
    _ ≤ ((k + 1 : ℕ) : ℝ) ^ d := by
        refine pow_le_pow_left₀ (by positivity) ?_ d
        push_cast; linarith
    _ ≤ _ := by convert hfix' using 3

/-! ### Choosing a sub-box -/

/-- A pair `{y, y + e_j} ⊂ Q_{n₀}` lies in `x₀ + Q_{q'}` for at least `q'^d` centres
`x₀ ∈ Q_{n₀}` (`1 ≤ q' ≤ n₀`). -/
theorem card_centres (j : Fin d) {n₀ q' : ℕ} (hq' : 1 ≤ q') (hqn : q' ≤ n₀) {y : Pt d}
    (hy : y ∈ edgesIn (cube d n₀) j) :
    q' ^ d ≤ ((cube d n₀).filter (fun x₀ => y - x₀ ∈ edgesIn (cube d q') j)).card := by
  classical
  set I : Finset (Pt d) := Fintype.piFinset (fun i =>
    if 0 ≤ y i then Finset.Icc (y i - q' + 1) (y i) else Finset.Icc (y i + 1) (y i + q'))
    with hI
  have hIcard : I.card = q' ^ d := by
    rw [hI, Fintype.card_piFinset]
    have : ∀ i, (if 0 ≤ y i then Finset.Icc (y i - q' + 1) (y i)
        else Finset.Icc (y i + 1) (y i + q')).card = q' := by
      intro i
      split_ifs <;> rw [Int.card_Icc] <;> omega
    simp [this]
  have hy1 := mem_cube_iff'.1 (Finset.mem_filter.1 hy).1
  have hy2 := mem_cube_iff'.1 (Finset.mem_filter.1 hy).2
  rw [← hIcard]
  refine Finset.card_le_card fun x₀ hx₀ => ?_
  have hx := Fintype.mem_piFinset.1 hx₀
  have hc : ∀ i, (0 ≤ y i → y i - q' + 1 ≤ x₀ i ∧ x₀ i ≤ y i) ∧
      (y i < 0 → y i + 1 ≤ x₀ i ∧ x₀ i ≤ y i + q') := by
    intro i
    have := hx i
    split_ifs at this with h
    · exact ⟨fun _ => Finset.mem_Icc.1 this, fun h' => absurd h (not_le.2 h')⟩
    · exact ⟨fun h' => absurd h' h, fun _ => Finset.mem_Icc.1 this⟩
  refine Finset.mem_filter.2 ⟨?_, Finset.mem_filter.2 ⟨?_, ?_⟩⟩
  · rw [mem_cube_iff']
    intro i
    have h1 := hy1 i
    have h2 := hc i
    rcases le_or_gt 0 (y i) with h | h
    · have := h2.1 h; constructor <;> omega
    · have := h2.2 h; constructor <;> omega
  · rw [mem_cube_iff']
    intro i
    have h2 := hc i
    simp only [Pi.sub_apply]
    rcases le_or_gt 0 (y i) with h | h
    · have := h2.1 h; constructor <;> omega
    · have := h2.2 h; constructor <;> omega
  · rw [mem_cube_iff']
    intro i
    have h2 := hc i
    simp only [Pi.add_apply, Pi.sub_apply, unitVec, Pi.single_apply]
    rcases le_or_gt 0 (y i) with h | h
    · have := h2.1 h; split_ifs <;> constructor <;> omega
    · have := h2.2 h; split_ifs <;> constructor <;> omega

/-- **Choosing a sub-box**: if a fraction `p` of the pairs in `Q_{n₀}` satisfy `P`, then for some
`x₀ ∈ Q_{n₀}` a fraction `p/(2·3^d)` of the pairs in `x₀ + Q_{q'}` satisfy `P` (double counting). -/
theorem select_subbox (j : Fin d) {n₀ q' : ℕ} (hq' : 1 ≤ q') (hqn : q' ≤ n₀) (P : Pt d → Prop)
    {p : ℝ} (hp : 0 ≤ p) (h : AtLeastFraction (edgesIn (cube d n₀) j) P p) :
    ∃ x₀ ∈ cube d n₀, AtLeastFraction (edgesIn (cube d q') j) (fun x => P (x₀ + x))
      (p / (2 * 3 ^ d)) := by
  classical
  unfold AtLeastFraction at h ⊢
  set E₀ := edgesIn (cube d n₀) j with hE₀
  set E' := edgesIn (cube d q') j with hE'
  set Good := E₀.filter P with hGood
  by_contra hall
  push Not at hall
  -- `Σ_{x₀} #{x ∈ E' : P(x₀ + x)} ≥ Σ_{y ∈ Good} #{x₀ : y - x₀ ∈ E'} ≥ |Good| q'^d`
  have hlow : ∀ x₀ ∈ cube d n₀, (Good.filter (fun y => y - x₀ ∈ E')).card ≤
      (E'.filter (fun x => P (x₀ + x))).card := by
    intro x₀ _
    refine Finset.card_le_card_of_injOn (fun y => y - x₀) (fun y hy => ?_)
      (fun y _ y' _ hyy => by simpa using hyy)
    have h1 := Finset.mem_filter.1 hy
    refine Finset.mem_filter.2 ⟨h1.2, ?_⟩
    simp only [add_sub_cancel]
    exact (Finset.mem_filter.1 h1.1).2
  have hsum : (Good.card : ℝ) * (q' : ℝ) ^ d ≤
      ∑ x₀ ∈ cube d n₀, ((E'.filter (fun x => P (x₀ + x))).card : ℝ) := by
    calc (Good.card : ℝ) * (q' : ℝ) ^ d = ∑ y ∈ Good, ((q' ^ d : ℕ) : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]; push_cast; ring
      _ ≤ ∑ y ∈ Good, (((cube d n₀).filter (fun x₀ => y - x₀ ∈ E')).card : ℝ) :=
          Finset.sum_le_sum fun y hy => by
            exact_mod_cast card_centres j hq' hqn (Finset.mem_filter.1 hy).1
      _ = ∑ x₀ ∈ cube d n₀, ((Good.filter (fun y => y - x₀ ∈ E')).card : ℝ) := by
          simp only [Finset.card_filter]
          push_cast
          exact Finset.sum_comm
      _ ≤ _ := Finset.sum_le_sum fun x₀ hx₀ => by exact_mod_cast hlow x₀ hx₀
  have hup : ∑ x₀ ∈ cube d n₀, ((E'.filter (fun x => P (x₀ + x))).card : ℝ) <
      ∑ _x₀ ∈ cube d n₀, p / (2 * 3 ^ d) * (E'.card : ℝ) :=
    Finset.sum_lt_sum_of_nonempty ⟨0, Op.OpAlg.zero_mem_cube _⟩ hall
  rw [Finset.sum_const, nsmul_eq_mul] at hup
  -- the sizes: `|E₀| = 2n₀ (2n₀+1)^{d-1}`, `|Q_{n₀}| = (2n₀+1)^d`, `|E'| ≤ 3^d q'^d`
  have hE₀c : (E₀.card : ℝ) = 2 * (n₀ : ℝ) * (2 * (n₀ : ℝ) + 1) ^ (d - 1) := LSA.Prob.card_edges j n₀
  have hcc : ((cube d n₀).card : ℝ) = (2 * (n₀ : ℝ) + 1) ^ d := LSA.Prob.card_cube d n₀
  have hE'c : (E'.card : ℝ) = 2 * (q' : ℝ) * (2 * (q' : ℝ) + 1) ^ (d - 1) := LSA.Prob.card_edges j q'
  have hq1 : (1 : ℝ) ≤ q' := by exact_mod_cast hq'
  have hn1 : (1 : ℝ) ≤ n₀ := by exact_mod_cast hq'.trans hqn
  have hd1 : 1 ≤ d := Fin.pos j
  set M := (2 * (n₀ : ℝ) + 1) ^ (d - 1) with hM
  have hM0 : 0 < M := by positivity
  have hpow : ∀ x : ℝ, x ^ d = x * x ^ (d - 1) := fun x => by
    rw [← pow_succ', Nat.sub_add_cancel hd1]
  have hE'le : (E'.card : ℝ) ≤ 3 ^ d * (q' : ℝ) ^ d := by
    rw [hE'c, ← mul_pow, hpow (3 * (q' : ℝ))]
    have h1 : (2 * (q' : ℝ) + 1) ^ (d - 1) ≤ (3 * (q' : ℝ)) ^ (d - 1) :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    have h2 : 2 * (q' : ℝ) ≤ 3 * q' := by linarith
    exact mul_le_mul h2 h1 (by positivity) (by positivity)
  have hq'd : (0 : ℝ) ≤ (q' : ℝ) ^ d := by positivity
  have h3d : (0 : ℝ) < 3 ^ d := by positivity
  have hA : ((cube d n₀).card : ℝ) * (p / (2 * 3 ^ d) * (E'.card : ℝ)) ≤
      (2 * (n₀ : ℝ) + 1) * M * (p / 2 * (q' : ℝ) ^ d) := by
    rw [hcc, hpow]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc p / (2 * 3 ^ d) * (E'.card : ℝ) ≤ p / (2 * 3 ^ d) * (3 ^ d * (q' : ℝ) ^ d) :=
          mul_le_mul_of_nonneg_left hE'le (by positivity)
      _ = p / 2 * (q' : ℝ) ^ d := by field_simp
  have hB : (2 * (n₀ : ℝ) + 1) * M * (p / 2 * (q' : ℝ) ^ d) ≤
      p * (E₀.card : ℝ) * (q' : ℝ) ^ d := by
    rw [hE₀c]
    have : (2 * (n₀ : ℝ) + 1) / 2 ≤ 2 * n₀ := by linarith
    have hpM : 0 ≤ p * M * (q' : ℝ) ^ d := by positivity
    calc (2 * (n₀ : ℝ) + 1) * M * (p / 2 * (q' : ℝ) ^ d)
        = (2 * (n₀ : ℝ) + 1) / 2 * (p * M * (q' : ℝ) ^ d) := by ring
      _ ≤ 2 * n₀ * (p * M * (q' : ℝ) ^ d) := mul_le_mul_of_nonneg_right this hpM
      _ = _ := by ring
  have hC : p * (E₀.card : ℝ) * (q' : ℝ) ^ d ≤ (Good.card : ℝ) * (q' : ℝ) ^ d :=
    mul_le_mul_of_nonneg_right h hq'd
  linarith

theorem growth_main (hd : 1 ≤ d) (S : Op d) (h1 : S.apply (fun _ => (1 : ℝ)) = 0)
    (hzero : ∀ θ : Fin d → ℝ, S.csymbol θ = 0 → ∀ j, Complex.exp ((θ j : ℂ) * Complex.I) = 1) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ p : ℝ, 0 < p → p ≤ 1 → ∃ κ : ℝ, 0 < κ ∧ ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
      ∀ u : Pt d → ℝ, (∀ x, S.apply u x = 0) → ∀ j : Fin d,
        AtLeastFraction (edgesIn (cube d ⌊ρ * N⌋₊) j) (SignPair u j) p →
        AtLeastFraction (cube d ⌊3 * N⌋₊) (fun x => Real.exp (Real.sqrt N) < |u x|) κ := by
  have _ := h1
  refine ⟨1, one_pos, fun p hp hp1 => ?_⟩
  set p' := p / (2 * 3 ^ d) with hp'
  have hp'0 : 0 < p' := by positivity
  have hp'1 : p' ≤ 1 := by
    rw [hp', div_le_one (by positivity)]
    have : (1 : ℝ) ≤ 3 ^ d := one_le_pow₀ (by norm_num)
    linarith
  obtain ⟨ρ', hρ', hρ'4, κ', hκ', η, hη, N₀', HN⟩ := core hd S hzero hp'0 hp'1
  refine ⟨κ' / 2 ^ d, by positivity,
    max (max (3 / 2 * N₀') (3 / (2 * ρ'))) (max 2 ((3 / (2 * η)) ^ 2)),
    fun N hN u hu j hfrac => ?_⟩
  have hNa : 3 / 2 * N₀' ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNb : 3 / (2 * ρ') ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN2 : 2 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hNc : (3 / (2 * η)) ^ 2 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hN0 : 0 < N := by linarith
  set N' : ℝ := 2 * N / 3 with hN'def
  have hN' : N₀' ≤ N' := by rw [hN'def]; linarith
  have hρ'N' : 1 ≤ ρ' * N' := by
    rw [div_le_iff₀ (by positivity)] at hNb
    rw [hN'def]; nlinarith
  -- a sub-box `x₀ + Q_{q'}` with a fraction `p'` of pairs satisfying (1.1)
  set q' := ⌊ρ' * N'⌋₊ with hq'
  have hq'1 : 1 ≤ q' := Nat.le_floor (by exact_mod_cast hρ'N')
  have hq'n : q' ≤ ⌊1 * N⌋₊ := Nat.floor_mono (by rw [hN'def]; nlinarith)
  obtain ⟨x₀, hx₀, hsel⟩ := select_subbox j hq'1 hq'n (SignPair u j) hp.le hfrac
  set u' : Pt d → ℝ := fun x => u (x₀ + x) with hu'def
  have hu' : ∀ x, S.apply u' x = 0 := by
    intro x
    have e : u' = fun y => u (y + x₀) := by funext y; rw [hu'def, add_comm]
    rw [e, Op.apply_shift]
    exact hu _
  have hsel' : AtLeastFraction (edgesIn (cube d ⌊ρ' * N'⌋₊) j) (SignPair u' j) p' := by
    have e : (fun x => SignPair u j (x₀ + x)) = SignPair u' j := by
      funext x; simp only [SignPair, hu'def, add_assoc]
    rw [← e]; exact hsel
  -- the threshold `e^{√N} ≤ e^{ηN'}`
  have hG1 : 1 ≤ Real.exp (Real.sqrt N) := Real.one_le_exp (Real.sqrt_nonneg _)
  have hGη : Real.exp (Real.sqrt N) ≤ Real.exp (η * N') := by
    refine Real.exp_le_exp.2 ?_
    have hs : 3 / (2 * η) ≤ Real.sqrt N := Real.le_sqrt_of_sq_le hNc
    have hsq := Real.sq_sqrt hN0.le
    have hs0 := Real.sqrt_nonneg N
    rw [div_le_iff₀ (by positivity)] at hs
    rw [hN'def]; nlinarith
  have hcore := HN N' hN' _ hG1 hGη u' hu' j hsel'
  unfold AtLeastFraction at hcore ⊢
  have e3 : ⌊3 * N'⌋₊ = ⌊2 * N⌋₊ := by rw [hN'def]; congr 1; ring
  rw [e3] at hcore
  -- translate back: `x ↦ x₀ + x` maps the large sites of `Q_{2N}` into those of `Q_{3N}`
  have hsub : ⌊1 * N⌋₊ + ⌊2 * N⌋₊ ≤ ⌊3 * N⌋₊ := by
    apply Nat.le_floor
    push_cast
    have := Nat.floor_le (show (0 : ℝ) ≤ 1 * N by positivity)
    have := Nat.floor_le (show (0 : ℝ) ≤ 2 * N by positivity)
    linarith
  have hinj : (((cube d ⌊2 * N⌋₊).filter (fun x => Real.exp (Real.sqrt N) < |u' x|)).card : ℝ) ≤
      (((cube d ⌊3 * N⌋₊).filter (fun x => Real.exp (Real.sqrt N) < |u x|)).card : ℝ) := by
    refine Nat.cast_le.2 (Finset.card_le_card_of_injOn (fun x => x₀ + x) (fun x hx => ?_)
      (fun x _ y _ hxy => add_left_cancel hxy))
    have h1 := Finset.mem_filter.1 hx
    exact Finset.mem_filter.2 ⟨cube_mono hsub (Op.OpAlg.add_mem_cube hx₀ h1.1), h1.2⟩
  have hcmp : (((cube d ⌊3 * N⌋₊).card : ℕ) : ℝ) ≤ 2 ^ d * (((cube d ⌊2 * N⌋₊).card : ℕ) : ℝ) := by
    rw [LSA.Prob.card_cube, LSA.Prob.card_cube, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ d
    have := Nat.floor_le (show (0 : ℝ) ≤ 3 * N by positivity)
    have := Nat.lt_floor_add_one (2 * N)
    linarith
  calc κ' / 2 ^ d * (((cube d ⌊3 * N⌋₊).card : ℕ) : ℝ)
      ≤ κ' / 2 ^ d * (2 ^ d * (((cube d ⌊2 * N⌋₊).card : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hcmp (by positivity)
    _ = κ' * (((cube d ⌊2 * N⌋₊).card : ℕ) : ℝ) := by field_simp
    _ ≤ _ := hcore.trans hinj

/-! ### Replacing `S` by `L S` -/

theorem lapOp_apply_const (c : ℝ) : (lapOp d).apply (fun _ => c) = 0 := by
  funext x
  rw [Op.apply_const, symbol_lapOp]
  simp

theorem csymbol_lapOp_eq_zero {θ : Fin d → ℝ} (h : (lapOp d).csymbol θ = 0) :
    ∀ j, Complex.exp ((θ j : ℂ) * Complex.I) = 1 := by
  rw [Op.csymbol_eq_symbol isSymm_lapOp, symbol_lapOp] at h
  have h' : ∑ j, ‖1 - Complex.exp ((θ j : ℂ) * Complex.I)‖ ^ 2 = 0 := by exact_mod_cast h
  intro j
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).1 h' j (Finset.mem_univ j)
  have h2 : ‖1 - Complex.exp ((θ j : ℂ) * Complex.I)‖ = 0 := pow_eq_zero_iff two_ne_zero |>.1 this
  rw [norm_eq_zero, sub_eq_zero] at h2
  exact h2.symm

/-- An operator annihilating constants maps `(u - t)/a` to `S u / a`. -/
theorem apply_affine (T : Op d) (hT : T.apply (fun _ => (1 : ℝ)) = 0) (u : Pt d → ℝ) (t a : ℝ)
    (x : Pt d) : T.apply (fun x => (u x - t) / a) x = T.apply u x / a := by
  have hc : ∑ b ∈ T.coeff.support, T.coeff b * 1 = 0 := congrFun hT x
  simp only [Op.apply]
  have : ∑ b ∈ T.coeff.support, T.coeff b * ((u (x + b) - t) / a) =
      (∑ b ∈ T.coeff.support, T.coeff b * u (x + b)) / a -
        (t / a) * ∑ b ∈ T.coeff.support, T.coeff b * 1 := by
    rw [Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [this, hc, mul_zero, sub_zero]

/-- **Section 1.6, third extension, the converse direction**, for probability spaces in any universe: if `σ_S`
vanishes on `𝕋^d` only at `(1, …, 1)`, every stationary solution of `Sh = 0` is constant. After
replacing `S` by `LS` we may assume `S1 = 0`; the growth estimate with threshold `e^{√N}` and the
proof of Section 1.1 (`deduction`) give the claim. -/
theorem stat_const (hd : 1 ≤ d) (S : Op d)
    (hzero : ∀ θ : Fin d → ℝ, S.csymbol θ = 0 → ∀ j, Complex.exp ((θ j : ℂ) * Complex.I) = 1)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → Pt d → ℝ) (hmeas : ∀ x, Measurable fun ω => h ω x)
    (hstat : ∀ y : Pt d, P.map (fun ω x => h ω (x + y)) = P.map h)
    (hS : ∀ᵐ ω ∂P, ∀ x, S.apply (h ω) x = 0) : ∀ᵐ ω ∂P, ∀ x, h ω x = h ω 0 := by
  set T := lapOp d * S with hTdef
  have hT1 : T.apply (fun _ => (1 : ℝ)) = 0 := by
    rw [hTdef, Op.apply_mul]
    have e : S.apply (fun _ => (1 : ℝ)) = fun _ => S.symbol 0 * 1 :=
      funext fun y => Op.apply_const S 1 y
    rw [e, lapOp_apply_const]
  have hTzero : ∀ θ : Fin d → ℝ, T.csymbol θ = 0 →
      ∀ j, Complex.exp ((θ j : ℂ) * Complex.I) = 1 := by
    intro θ hθ
    rw [hTdef, Op.csymbol_mul] at hθ
    rcases mul_eq_zero.1 hθ with h0 | h0
    · exact csymbol_lapOp_eq_zero h0
    · exact hzero θ h0
  obtain ⟨ρ, hρ, H⟩ := growth_main hd T hT1 hTzero
  refine deduction {u | ∀ x, T.apply u x = 0} ?_ hρ ?_ P h hmeas (pair_law P h hmeas hstat) ?_
  · intro u hu t a _ x
    rw [apply_affine T hT1 u t a x, hu x, zero_div]
  · intro p hp hp1
    obtain ⟨κ, hκ, N₀, HN⟩ := H p hp hp1
    exact ⟨κ, hκ, fun N => Real.exp (Real.sqrt N),
      Real.tendsto_exp_atTop.comp Real.tendsto_sqrt_atTop, N₀,
      fun N hN u hu j hfrac => HN N hN u hu j hfrac⟩
  · filter_upwards [hS] with ω hω
    intro x
    show T.apply (h ω) x = 0
    rw [hTdef, Op.apply_mul, show S.apply (h ω) = 0 from funext hω, Op.OpAlg.apply_zero_fun]
    rfl

/-! ### A further extension: periodic Markov chains -/

section Chains

variable {ι : Type} [Fintype ι] [DecidableEq ι] (X : PeriodicChain d ι)

/-- The rows of the matrix of translation operators, applied to the orbit functions. -/
theorem opMatrix_apply (h : Pt d × ι → ℝ) (i : ι) (x : Pt d) :
    ∑ k, (X.opMatrix i k).apply (fun y => h (y, k)) x =
      h (x, i) - ∑ k, ∑ b ∈ cube d X.R, X.P i k b * h (x + b, k) := by
  simp only [PeriodicChain.opMatrix, Op.apply_sub, Op.apply_sum, Pi.sub_apply, Finset.sum_apply,
    Op.apply_single, apply_ite_zero, Op.apply_one]
  rw [Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_eq_single i (fun k _ hk => by rw [if_neg (Ne.symm hk)]; rfl)
    (fun h => absurd (Finset.mem_univ i) h), if_pos rfl]

/-- The determinant annihilates the orbit functions of a harmonic function (cofactor identity). -/
theorem detOp_apply_eq_zero (h : Pt d × ι → ℝ) (hh : ∀ v, X.HarmonicAt h v) (i : ι) :
    X.detOp.apply (fun x => h (x, i)) = 0 := by
  set f : ι → Pt d → ℝ := fun j x => h (x, j) with hf
  have hL : ∀ j, ∑ k, Op.apply (X.opMatrix j k) (f k) = 0 := by
    intro j; funext x
    rw [Finset.sum_apply, Pi.zero_apply]
    rw [opMatrix_apply X h j x, sub_eq_zero]
    exact (hh (x, j)).symm
  have hdet : ∀ k, (X.opMatrix.adjugate * X.opMatrix) i k = if i = k then X.detOp else 0 := by
    intro k
    rw [Matrix.adjugate_mul, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp [PeriodicChain.detOp]
  have : X.detOp.apply (f i) = ∑ k, Op.apply ((X.opMatrix.adjugate * X.opMatrix) i k) (f k) := by
    simp only [hdet, apply_ite_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  change X.detOp.apply (f i) = 0
  rw [this]
  simp only [Matrix.mul_apply, Op.apply_sum, Op.apply_mul]
  rw [Finset.sum_comm]
  simp only [← apply_fsum, hL, apply_fzero, Finset.sum_const_zero]

/-- The symbol matrix `I - P(e^{iθ})`. -/
def symbMatrix (θ : Fin d → ℝ) : Matrix ι ι ℂ := fun i k =>
  (if i = k then 1 else 0) - ∑ b ∈ cube d X.R, (X.P i k b : ℂ) * ez θ b

theorem csymbol_detOp (θ : Fin d → ℝ) : X.detOp.csymbol θ = (symbMatrix X θ).det := by
  rw [← csymbolHom_apply, PeriodicChain.detOp, RingHom.map_det]
  congr 1
  ext i k
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, PeriodicChain.opMatrix, map_sub, map_sum,
    csymbolHom_apply, csymbol_single, symbMatrix]
  congr 1
  split_ifs
  · exact map_one (csymbolHom θ)
  · exact map_zero (csymbolHom θ)

theorem ez_add' (θ : Fin d → ℝ) (b c : Pt d) : ez θ (b + c) = ez θ b * ez θ c :=
  Op.OpAlg.chr_add θ b c

theorem ez_eq_one_of (θ : Fin d → ℝ) (hθ : ∀ j, Complex.exp ((θ j : ℂ) * Complex.I) = 1)
    (b : Pt d) : ez θ b = 1 := by
  have hn : ∀ k, ∃ n : ℤ, θ k = n * (2 * Real.pi) := by
    intro k
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 (hθ k)
    refine ⟨n, ?_⟩
    have := congrArg Complex.im hn
    simpa using this
  choose n hn using hn
  have : (∑ k, (b k : ℝ) * θ k) = ((∑ k, b k * n k : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hn k]; ring
  rw [ez, this]
  have e : Complex.I * (((∑ k, b k * n k : ℤ) : ℝ) * (2 * Real.pi) : ℝ) =
      ((∑ k, b k * n k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [e, Complex.exp_int_mul_two_pi_mul_I]

/-- A convex combination of points of modulus at most `|c|` equals `c` only if every point with
positive weight equals `c` (the equality case behind the maximum modulus principle). -/
theorem eq_of_convex_max {α : Type*} (s : Finset α) (w : α → ℝ) (z : α → ℂ) (c : ℂ)
    (hw : ∀ a ∈ s, 0 ≤ w a) (hsum : ∑ a ∈ s, w a = 1) (hz : ∀ a ∈ s, ‖z a‖ ≤ ‖c‖)
    (hc : c = ∑ a ∈ s, (w a : ℂ) * z a) : ∀ a ∈ s, 0 < w a → z a = c := by
  intro a ha hwa
  by_cases hc0 : c = 0
  · have := hz a ha
    rw [hc0, norm_zero] at this
    rw [hc0]
    exact norm_le_zero_iff.1 this
  set ζ : α → ℂ := fun a => z a / c with hζ
  have hζn : ∀ a ∈ s, ‖ζ a‖ ≤ 1 := by
    intro a ha
    rw [hζ, norm_div]
    exact (div_le_one (norm_pos_iff.2 hc0)).2 (hz a ha)
  have hζsum : ∑ a ∈ s, (w a : ℂ) * ζ a = 1 := by
    simp only [hζ, mul_div_assoc', ← Finset.sum_div, ← hc, div_self hc0]
  have hre : ∑ a ∈ s, w a * (ζ a).re = 1 := by
    have := congrArg Complex.re hζsum
    rw [Complex.re_sum] at this
    simpa [Complex.re_ofReal_mul] using this
  have hzero : ∑ a ∈ s, w a * (1 - (ζ a).re) = 0 := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hsum, hre, sub_self]
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun b hb => mul_nonneg (hw b hb)
    (sub_nonneg.2 ((Complex.re_le_norm _).trans (hζn b hb)))).1 hzero a ha
  have hre1 : (ζ a).re = 1 := by
    rcases mul_eq_zero.1 hterm with h0 | h0
    · exact absurd h0 hwa.ne'
    · linarith
  have him : (ζ a).im = 0 := by
    have h1 := hζn a ha
    have h2 : ‖ζ a‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (ζ a)]
    rw [Complex.sq_norm, Complex.normSq_apply, hre1] at h2
    nlinarith [sq_nonneg (ζ a).im]
  have hζ1 : ζ a = 1 := Complex.ext (by simp [hre1]) (by simp [him])
  have : z a = c * ζ a := by rw [hζ]; field_simp
  rw [this, hζ1, mul_one]

end Chains

/-! ### Section 1.6, fourth extension: the operator `Σ_{y∼0} c(0, y)(T^y - I)` -/

/-- `Σ_j c(0, j)(T^{e_j} - I) + c(-e_j, j)(T^{-e_j} - I)`. -/
def condOp (c : Pt d → Fin d → ℝ) : Op d :=
  ∑ j : Fin d, (AddMonoidAlgebra.single (unitVec j) (c 0 j) +
    AddMonoidAlgebra.single (-unitVec j) (c (0 - unitVec j) j) -
    AddMonoidAlgebra.single 0 (c 0 j + c (0 - unitVec j) j))

theorem condOp_apply (c : Pt d → Fin d → ℝ) (F : Pt d → ℝ) (x : Pt d) :
    (condOp c).apply F x = ∑ j, (c 0 j * (F (x + unitVec j) - F x) +
      c (0 - unitVec j) j * (F (x - unitVec j) - F x)) := by
  simp only [condOp, Op.apply_sum, Op.apply_add, Op.apply_sub, Finset.sum_apply, Pi.add_apply,
    Pi.sub_apply, Op.apply_single, add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← sub_eq_add_neg]
  ring

theorem condOp_csymbol_zero {c : Pt d → Fin d → ℝ} (hc : ∀ x j, 0 < c x j) {θ : Fin d → ℝ}
    (h : (condOp c).csymbol θ = 0) : ∀ j, Complex.exp ((θ j : ℂ) * Complex.I) = 1 := by
  rw [← csymbolHom_apply] at h
  have key : ∀ j, ((csymbolHom θ) (AddMonoidAlgebra.single (unitVec j) (c 0 j) +
      AddMonoidAlgebra.single (-unitVec j) (c (0 - unitVec j) j) -
      AddMonoidAlgebra.single 0 (c 0 j + c (0 - unitVec j) j))).re =
        (c 0 j + c (0 - unitVec j) j) * (Real.cos (θ j) - 1) := by
    intro j
    simp only [map_add, map_sub, csymbolHom_apply, csymbol_single, ez_zero, ez_unitVec,
      ez_neg_unitVec, Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul,
      Complex.exp_ofReal_mul_I_re, Real.cos_neg, mul_one, Complex.ofReal_re]
    ring
  have hre := congrArg Complex.re h
  simp only [condOp, map_sum, Complex.re_sum, Complex.zero_re] at hre
  simp only [key] at hre
  have hterm := (Finset.sum_eq_zero_iff_of_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos
    (add_pos (hc 0 j) (hc _ j)).le (by linarith [Real.cos_le_one (θ j)])).1 hre
  intro j
  have hj := hterm j (Finset.mem_univ j)
  have hcos : Real.cos (θ j) = 1 := by
    rcases mul_eq_zero.1 hj with h0 | h0
    · linarith [hc 0 j, hc (0 - unitVec j) j]
    · linarith
  have hsin : Real.sin (θ j) = 0 := by
    nlinarith [Real.sin_sq_add_cos_sq (θ j)]
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re, hcos, Complex.one_re]
  · rw [Complex.exp_ofReal_mul_I_im, hsin, Complex.one_im]

end StationaryAux

open StationaryAux Network.DetAux OperatorsAux

/-- **Section 1.6, third extension.** Every stationary solution of `Sh = 0` is constant if and only if `σ_S` has no
zero on `𝕋^d` other than `(1, …, 1)`. -/
theorem symbol_criterion (hd : 1 ≤ d) (S : Op d) :
    (∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (h : Ω → Pt d → ℝ), (∀ x, Measurable fun ω => h ω x) →
        (∀ y : Pt d, P.map (fun ω x => h ω (x + y)) = P.map h) →
        (∀ᵐ ω ∂P, ∀ x, S.apply (h ω) x = 0) → ∀ᵐ ω ∂P, ∀ x, h ω x = h ω 0) ↔
      ∀ θ : Fin d → ℝ, S.csymbol θ = 0 → ∀ j, Complex.exp ((θ j : ℂ) * Complex.I) = 1 := by
  constructor
  · intro H θ hθ
    by_contra hne
    push Not at hne
    obtain ⟨hP, hm, hst, hsol, hnc⟩ := example_main S θ hθ hne
    exact hnc (@H ℝ _ _ hP _ hm hst (Filter.Eventually.of_forall fun Θ x => hsol Θ x))
  · intro hzero Ω _ P _ h hmeas hstat hS
    exact stat_const hd S hzero P h hmeas hstat hS

/-- Section 1.6, third extension: if `σ_S(z) = 0` for some `z = e^{iθ} ≠ (1, …, 1)`, then `Re(e^{iΘ} z^x)`, with `Θ`
uniform on `[0, 2π)`, is a nonconstant stationary solution of `Sh = 0`. -/
theorem symbol_criterion_example (S : Op d) (θ : Fin d → ℝ) (hθ : S.csymbol θ = 0)
    (hne : ∃ j, Complex.exp ((θ j : ℂ) * Complex.I) ≠ 1) :
    let P : Measure ℝ := ProbabilityTheory.cond volume (Set.Ico 0 (2 * Real.pi))
    let h : ℝ → Pt d → ℝ := fun Θ x =>
      (Complex.exp ((Θ : ℂ) * Complex.I) *
        Complex.exp (((∑ k, (x k : ℝ) * θ k : ℝ) : ℂ) * Complex.I)).re
    IsProbabilityMeasure P ∧ (∀ x, Measurable fun Θ => h Θ x) ∧
      (∀ y : Pt d, P.map (fun Θ x => h Θ (x + y)) = P.map h) ∧
      (∀ Θ x, S.apply (h Θ) x = 0) ∧ ¬ (∀ᵐ Θ ∂P, ∀ x, h Θ x = h Θ 0) := by
  exact example_main S θ hθ hne

/-- Section 1.6, third extension: if `σ_S` vanishes on `𝕋^d` only at `(1, …, 1)`, then by compactness, for every
`ε > 0` there is `B` such that `‖D_j f‖₂ ≤ ε ‖f‖₂ + B ‖Sf‖₂` for finitely supported `f`. -/
theorem symbol_criterion_compactness (S : Op d)
    (hzero : ∀ θ : Fin d → ℝ, S.csymbol θ = 0 → ∀ j, Complex.exp ((θ j : ℂ) * Complex.I) = 1) :
    ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ f : Pt d → ℝ, (Function.support f).Finite → ∀ j : Fin d,
      Real.sqrt (∑ᶠ x, LSA.fwdDiff j f x ^ 2) ≤
        ε * Real.sqrt (∑ᶠ x, f x ^ 2) + B * Real.sqrt (∑ᶠ x, S.apply f x ^ 2) := by
  exact compactness_main S hzero

/-- Section 1.6, third extension: if `S1 = 0` and `σ_S` vanishes on `𝕋^d` only at `(1, …, 1)`, then "Newton
interpolation on each line in direction `e_j` gives an approximation good enough for the root count
in the proof of Theorem 1.2, with `e^{√N}` in place of `e^{bpN}`": the conclusion of Theorem 1.2 for
solutions of `Su = 0` with threshold `e^{√N}` (constants depending on `S`). -/
theorem symbol_criterion_growth (hd : 1 ≤ d) (S : Op d) (h1 : S.apply (fun _ => (1 : ℝ)) = 0)
    (hzero : ∀ θ : Fin d → ℝ, S.csymbol θ = 0 → ∀ j, Complex.exp ((θ j : ℂ) * Complex.I) = 1) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ p : ℝ, 0 < p → p ≤ 1 → ∃ κ : ℝ, 0 < κ ∧ ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
      ∀ u : Pt d → ℝ, (∀ x, S.apply u x = 0) → ∀ j : Fin d,
        AtLeastFraction (edgesIn (cube d ⌊ρ * N⌋₊) j) (SignPair u j) p →
        AtLeastFraction (cube d ⌊3 * N⌋₊) (fun x => Real.exp (Real.sqrt N) < |u x|) κ := by
  exact growth_main hd S h1 hzero

/-- A further extension, Markov chains: the determinant of the matrix of translation operators that represents `I - P`
in the coordinates `(x, i)` annihilates each `h_i` for `h` harmonic for the chain, and, for an
irreducible chain on a nonempty set of orbits, its symbol vanishes on `𝕋^d` exactly at
`(1, …, 1)` (it vanishes there since the rows of `P` sum to one, and only there by the maximum
modulus principle along paths of the chain). -/
theorem markov_chain_det (hd : 1 ≤ d) {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (X : PeriodicChain d ι) (hX : X.Irreducible) :
    (∀ h : Pt d × ι → ℝ, (∀ v, X.HarmonicAt h v) → ∀ i, X.detOp.apply (fun x => h (x, i)) = 0) ∧
      ∀ θ : Fin d → ℝ, X.detOp.csymbol θ = 0 ↔
        ∀ j, Complex.exp ((θ j : ℂ) * Complex.I) = 1 := by
  have _ := hd
  refine ⟨fun h hh i => detOp_apply_eq_zero X h hh i, fun θ => ?_⟩
  rw [csymbol_detOp]
  constructor
  · intro hdet
    obtain ⟨a, ha0, ha⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
    -- the equations `a_i = Σ_k Σ_b P(i, k, b) e^{ib·θ} a_k`
    have heq : ∀ i, a i = ∑ k, ∑ b ∈ cube d X.R, (X.P i k b : ℂ) * (ez θ b * a k) := by
      intro i
      have := congrFun ha i
      simp only [Matrix.mulVec, dotProduct, symbMatrix, Pi.zero_apply, sub_mul,
        Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        if_true, Finset.sum_mul] at this
      rw [sub_eq_zero] at this
      rw [this]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ => by ring
    obtain ⟨i₀, hi₀⟩ := Finite.exists_max (fun i => ‖a i‖)
    have ha₀ : a i₀ ≠ 0 := by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 ha0
      intro h0
      have := hi₀ i
      rw [h0, norm_zero] at this
      exact hi (norm_le_zero_iff.1 this)
    -- `φ(x, i) = e^{ix·θ} a_i` is harmonic for the chain, with maximal modulus at `(0, i₀)`
    set φ : Pt d × ι → ℂ := fun v => ez θ v.1 * a v.2 with hφ
    have hnormez : ∀ b, ‖ez θ b‖ = 1 := fun b => by
      rw [ez, mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
    have hφn : ∀ v, ‖φ v‖ ≤ ‖a i₀‖ := fun v => by
      simp only [hφ, norm_mul, hnormez, one_mul]; exact hi₀ v.2
    have hstep : ∀ u v : Pt d × ι, φ u = a i₀ → 0 < X.P u.2 v.2 (v.1 - u.1) → φ v = a i₀ := by
      intro u v hu huv
      have hharm : φ u = ∑ kb ∈ (Finset.univ ×ˢ cube d X.R),
          (X.P u.2 kb.1 kb.2 : ℂ) * φ (u.1 + kb.2, kb.1) := by
        rw [Finset.sum_product]
        simp only [hφ, ez_add']
        rw [heq u.2, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => by ring
      have hb : v.1 - u.1 ∈ cube d X.R := X.finiteRange _ _ _ huv.ne'
      have hsum : ∑ kb ∈ (Finset.univ ×ˢ cube d X.R), X.P u.2 kb.1 kb.2 = 1 := by
        rw [Finset.sum_product]; exact X.sum_one u.2
      have := eq_of_convex_max (Finset.univ ×ˢ cube d X.R) (fun kb => X.P u.2 kb.1 kb.2)
        (fun kb => φ (u.1 + kb.2, kb.1)) (φ u) (fun kb _ => X.nonneg _ _ _) hsum
        (fun kb _ => by rw [hu]; exact hφn _) hharm (v.2, v.1 - u.1)
        (Finset.mem_product.2 ⟨Finset.mem_univ _, hb⟩) huv
      have e : u.1 + (v.1 - u.1) = v.1 := by abel
      simp only [e] at this
      rw [← hu, ← this]
    have hall : ∀ v, Relation.ReflTransGen
        (fun u v : Pt d × ι => 0 < X.P u.2 v.2 (v.1 - u.1)) (0, i₀) v → φ v = a i₀ := by
      intro v hv
      induction hv with
      | refl => simp [hφ, ez_zero]
      | tail _ hbc ih => exact hstep _ _ ih hbc
    intro j
    have h1 := hall (unitVec j, i₀) (hX _ _)
    simp only [hφ, ez_unitVec] at h1
    exact mul_right_cancel₀ ha₀ (h1.trans (one_mul _).symm)
  · intro hθ
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨fun _ => 1, fun h0 => by simpa using congrFun h0 (Classical.arbitrary ι), ?_⟩
    funext i
    simp only [Matrix.mulVec, dotProduct, symbMatrix, mul_one, ez_eq_one_of θ hθ,
      Pi.zero_apply]
    rw [Finset.sum_sub_distrib]
    have h1 : (∑ k, ∑ b ∈ cube d X.R, (X.P i k b : ℂ)) = 1 := by
      exact_mod_cast X.sum_one i
    simp [h1]

/-- **A further extension: Markov chains.** Corollary 1.4 holds for every irreducible Markov chain on `V` whose
transition probabilities have finite range and are invariant under the action, reversible or not. -/
theorem corollary_1_4_markov (hd : 1 ≤ d) {ι : Type} [Fintype ι] [Nonempty ι] (X : PeriodicChain d ι)
    (hX : X.Irreducible) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → Pt d × ι → ℝ) (hmeas : ∀ v, Measurable fun ω => h ω v)
    (hstat : ∀ a : Pt d, P.map (fun ω v => h ω (v.1 + a, v.2)) = P.map h)
    (hharm : ∀ᵐ ω ∂P, ∀ v, X.HarmonicAt (h ω) v) :
    ∀ᵐ ω ∂P, ∀ v w, h ω v = h ω w := by
  classical
  obtain ⟨hdet, hsymb⟩ := markov_chain_det hd X hX
  have hh : Measurable h := measurable_pi_lambda _ hmeas
  -- every orbit function `h_i` is a stationary solution of `(det) h_i = 0`, hence constant
  have hconst : ∀ i, ∀ᵐ ω ∂P, ∀ x, h ω (x, i) = h ω (0, i) := by
    intro i
    have hπ : Measurable (fun F : Pt d × ι → ℝ => fun x : Pt d => F (x, i)) :=
      measurable_pi_lambda _ (fun x => measurable_pi_apply _)
    refine stat_const hd X.detOp (fun θ hθ => (hsymb θ).1 hθ) P (fun ω x => h ω (x, i))
      (fun x => hmeas (x, i)) (fun a => ?_) ?_
    · have hsh : Measurable (fun ω (v : Pt d × ι) => h ω (v.1 + a, v.2)) :=
        measurable_pi_lambda _ (fun v => hmeas _)
      have e1 : (fun ω x => h ω (x + a, i)) = (fun F : Pt d × ι → ℝ => fun x : Pt d => F (x, i)) ∘
          (fun ω (v : Pt d × ι) => h ω (v.1 + a, v.2)) := rfl
      have e2 : (fun ω x => h ω (x, i)) =
          (fun F : Pt d × ι → ℝ => fun x : Pt d => F (x, i)) ∘ h := rfl
      show P.map (fun ω x => h ω (x + a, i)) = P.map (fun ω x => h ω (x, i))
      rw [e1, e2, ← Measure.map_map hπ hsh, hstat a, Measure.map_map hπ hh]
    · filter_upwards [hharm] with ω hω
      intro x
      show X.detOp.apply (fun x => h ω (x, i)) x = 0
      rw [hdet (h ω) hω i]
      rfl
  rw [← ae_all_iff] at hconst
  filter_upwards [hconst, hharm] with ω hc hω
  -- the orbit values are harmonic for the irreducible chain on the orbits (Levin–Peres 1.16)
  set f : ι → ℝ := fun i => h ω (0, i) with hfdef
  set M : Matrix ι ι ℝ := fun i k => ∑ b ∈ cube d X.R, X.P i k b with hM
  have hf : ∀ i, ∑ k, M i k * f k = f i := by
    intro i
    have := hω (0, i)
    simp only [PeriodicChain.HarmonicAt, zero_add] at this
    rw [hfdef]
    simp only []
    rw [← this]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hM]
    simp only []
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hc k b]
  have hirr : ∀ i k, Relation.ReflTransGen (fun i k => 0 < M i k) i k := by
    intro i k
    refine (hX (0, i) (0, k)).lift Prod.snd fun u v huv => ?_
    exact lt_of_lt_of_le huv (Finset.single_le_sum (fun b _ => X.nonneg _ _ b)
      (X.finiteRange _ _ _ huv.ne'))
  have hall := harmonic_const_of_irreducible M
    (fun i k => Finset.sum_nonneg fun b _ => X.nonneg i k b) X.sum_one hirr f hf
  intro v w
  rw [show v = (v.1, v.2) from rfl, show w = (w.1, w.2) from rfl, hc v.2 v.1, hc w.2 w.1]
  exact hall v.2 w.2

/-- Section 1.6, fourth extension: for deterministic conductances `c` on `ℤ^d`, a stationary `c`-harmonic function
`h` satisfies `Σ_{y∼0} c(0, y)(h(x + y) - h(x)) = 0` for every `x`, by stationarity. -/
theorem deterministic_shift_eq (c : Pt d → Fin d → ℝ) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Pt d → ℝ)
    (hmeas : ∀ x, Measurable fun ω => h ω x)
    (hstat : ∀ y : Pt d, P.map (fun ω x => h ω (x + y)) = P.map h)
    (hharm : ∀ᵐ ω ∂P, CHarmonic c (h ω)) :
    ∀ᵐ ω ∂P, ∀ x, ∑ j, (c 0 j * (h ω (x + unitVec j) - h ω x) +
      c (0 - unitVec j) j * (h ω (x - unitVec j) - h ω x)) = 0 := by
  rw [ae_all_iff]
  intro x
  set A : Set (Pt d → ℝ) := {F | condLap c F 0 = 0} with hA
  have hAm : MeasurableSet A := by
    apply measurableSet_eq_fun _ measurable_const
    unfold condLap
    fun_prop
  have h0 : P {ω | h ω ∈ Aᶜ} = 0 := by
    have : ∀ᵐ ω ∂P, h ω ∈ A := hharm.mono fun ω hω => hω 0
    rw [ae_iff] at this
    exact this
  have h1 := Prob.measure_shift h hmeas hstat x hAm.compl
  rw [h0] at h1
  have h2 : ∀ᵐ ω ∂P, (fun y => h ω (y + x)) ∈ A := by
    rw [ae_iff]; exact h1
  filter_upwards [h2] with ω hω
  simp only [hA, Set.mem_setOf_eq, condLap] at hω
  rw [← hω]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e1 : (0 : Pt d) + unitVec j + x = x + unitVec j := by abel
  have e2 : (0 : Pt d) - unitVec j + x = x - unitVec j := by abel
  rw [e1, e2, zero_add]

/-- **Section 1.6, fourth extension.** If `c` are deterministic (positive) conductances on `ℤ^d`, every stationary
`c`-harmonic function is almost surely constant. -/
theorem theorem_1_5_deterministic (hd : 1 ≤ d) (c : Pt d → Fin d → ℝ) (hc : ∀ x j, 0 < c x j)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → Pt d → ℝ) (hmeas : ∀ x, Measurable fun ω => h ω x)
    (hstat : ∀ y : Pt d, P.map (fun ω x => h ω (x + y)) = P.map h)
    (hharm : ∀ᵐ ω ∂P, CHarmonic c (h ω)) :
    ∀ᵐ ω ∂P, ∀ x, h ω x = h ω 0 := by
  have hsol := deterministic_shift_eq c P h hmeas hstat hharm
  exact stat_const hd (condOp c) (fun θ hθ => condOp_csymbol_zero hc hθ) P h hmeas hstat
    (hsol.mono fun ω hω x => by rw [condOp_apply]; exact hω x)

/-- Section 1.6, fourth extension: "This applies conditionally on `c` if `c` is random and independent of `h`." -/
theorem theorem_1_5_independent (hd : 1 ≤ d) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (c : Ω → Pt d → Fin d → ℝ) (hcm : ∀ x j, Measurable fun ω => c ω x j)
    (hc : ∀ ω x j, 0 < c ω x j) (h : Ω → Pt d → ℝ) (hmeas : ∀ x, Measurable fun ω => h ω x)
    (hindep : ProbabilityTheory.IndepFun c h P)
    (hstat : ∀ y : Pt d, P.map (fun ω x => h ω (x + y)) = P.map h)
    (hharm : ∀ᵐ ω ∂P, CHarmonic (c ω) (h ω)) :
    ∀ᵐ ω ∂P, ∀ x, h ω x = h ω 0 := by
  have hcm' : Measurable c :=
    measurable_pi_lambda _ fun x => measurable_pi_lambda _ fun j => hcm x j
  have hhm : Measurable h := measurable_pi_lambda _ hmeas
  set G : Set ((Pt d → Fin d → ℝ) × (Pt d → ℝ)) := {z | CHarmonic z.1 z.2} with hGdef
  have hG : MeasurableSet G := by
    have : G = ⋂ x, {z | condLap z.1 z.2 x = 0} := by
      ext z; simp [hGdef, CHarmonic]
    rw [this]
    refine MeasurableSet.iInter fun x => measurableSet_eq_fun ?_ measurable_const
    unfold condLap
    fun_prop
  -- the joint law is the product of the laws (independence)
  have h1 : ∀ᵐ z ∂(P.map fun ω => (c ω, h ω)), z ∈ G :=
    (ae_map_iff (hcm'.prodMk hhm).aemeasurable hG).2 hharm
  rw [(ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map hcm'.aemeasurable
    hhm.aemeasurable).1 hindep] at h1
  have h2 := Measure.ae_ae_of_ae_prod h1
  have h3 : ∀ᵐ ω ∂P, ∀ᵐ F ∂(P.map h), (c ω, F) ∈ G := ae_of_ae_map hcm'.aemeasurable h2
  -- condition on one realization `c(ω₀)` of the conductances
  obtain ⟨ω₀, hω₀⟩ := h3.exists
  have h4 : ∀ᵐ ω ∂P, CHarmonic (c ω₀) (h ω) := ae_of_ae_map hhm.aemeasurable hω₀
  exact theorem_1_5_deterministic hd (c ω₀) (hc ω₀) P h hmeas hstat h4

end StationaryHarmonic.Homogenization
