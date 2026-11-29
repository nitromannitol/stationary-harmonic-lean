import StationaryHarmonic.Homogenization.Analyticity
import StationaryHarmonic.LSA.Energy
import StationaryHarmonic.LSA.Caccioppoli

/-!
# Section 5: the interior estimates of Thomée–Westergren

Paper: Section 5, proof of Theorem 1.3, second paragraph: the
interior estimates of Thomée–Westergren, *Elliptic difference equations and interior regularity*,
Numer. Math. 11 (1968), Theorems 3.1 and 3.2 (pp. 202 and 206), as used:
for `𝒮 f = 0` in `Q_{t+w}` and `w ≥ C(𝒮)`,
`‖D_j f‖_{L²(Q_t)} ≤ C w^{-1} ‖f‖_{L²(Q_{t+w})}` and `‖f‖_{L^∞(Q_t)} ≤ C w^{-D/2} ‖f‖_{L²(Q_{t+w})}`. The numbers in this file (Section 5) are those of the text this proof was first written from, not of the paper.

The paper checks the hypotheses of Thomée–Westergren for `𝒮 = S` and `𝒮 = S + L₁`: real symmetric
coefficients, `𝒮1 = 0` (zero constant and linear terms of the symbol at the origin), a positive
definite quadratic term, and a symbol nonzero at every nonzero frequency of the torus. All of these
follow from `IsSymm`, `𝒮1 = 0` and `SymbolBound 𝒮 c` with `c > 0`, which is how the cited theorem
is stated here (`thomeeWestergren`).

**Proof.** We prove the instance directly. Thomée–Westergren's global estimate for compactly
supported functions (their Lemma 3.1), for first differences, is the energy bound
`‖D_j u‖₂² ≤ c⁻¹ ⟨u, 𝒮u⟩`. It follows from the symbol bound by Plancherel on a finite torus
`(ℤ/Mℤ)^D` with `M` large compared with the supports (`ThomeeAux.plancherel`,
`ThomeeAux.energyBound_of_symbolBound`). The cutoff argument of `LSA.caccioppoli_real` then gives
the first estimate. For the second, apply the Caccioppoli inequality `|U|` times to the mixed
differences `Δ_U f = ∏_{j ∈ U} D_j f`, `U ⊆ {1, …, D}`, with gaps `G ≍ w`. This works because
differences commute with `𝒮` (`ThomeeAux.iterate_cacc`). Then use the discrete Sobolev inequality
`|g(0)|² ≤ Σ_U (2/n)^{D-|U|} (2n)^{|U|} ‖Δ_U g‖²_{L²(Q_n)}`, which comes from the
one-dimensional inequality in each coordinate (`ThomeeAux.sobolev`). The hypothesis `𝒮1 = 0` is
not needed.

| Lean | Paper |
| --- | --- |
| `ThomeeAux.plancherel` | Plancherel on the torus `(ℤ/Mℤ)^D` |
| `ThomeeAux.energyBound_of_symbolBound` | Thomée–Westergren, Lemma 3.1, for first differences: `‖D_j u‖₂² ≤ c⁻¹ ⟨u, 𝒮u⟩` |
| `ThomeeAux.iterate_cacc` | the Caccioppoli inequality iterated over the mixed differences `Δ_U` |
| `ThomeeAux.sobolev` | a discrete Sobolev inequality with mixed differences |
| `ThomeeAux.linfty_sq` | the `L^∞` estimate, squared |
| `thomeeWestergren` | Thomée–Westergren, Theorems 3.1 and 3.2, in the instance used: both estimates |
| `lemma_2_1_tw` | "The proof of Lemma 2.1 now applies to `𝒮f = 0`" |
-/

noncomputable section

open Finset

namespace StationaryHarmonic.Homogenization

open LSA

variable {D : ℕ}

namespace ThomeeAux

/-! ### Sites, cubes and supports -/

theorem cube_mono {a b : ℕ} (h : a ≤ b) : cube D a ⊆ cube D b := by
  intro x hx
  simp only [cube, Fintype.mem_piFinset, Finset.mem_Icc] at hx ⊢
  intro i
  have := hx i
  constructor <;> omega

/-- Every finite set of sites lies in a cube. -/
theorem exists_cube_superset (s : Finset (Pt D)) : ∃ K : ℕ, s ⊆ cube D K := by
  refine ⟨s.sup fun x => Finset.univ.sup fun k => (x k).natAbs, fun x hx => ?_⟩
  simp only [cube, Fintype.mem_piFinset, Finset.mem_Icc]
  intro k
  have h1 : (x k).natAbs ≤ Finset.univ.sup fun k => (x k).natAbs :=
    Finset.le_sup (f := fun k => (x k).natAbs) (Finset.mem_univ k)
  have h2 := Finset.le_sup (f := fun x : Pt D => Finset.univ.sup fun k => (x k).natAbs) hx
  have h3 : (x k).natAbs ≤ s.sup fun x => Finset.univ.sup fun k => (x k).natAbs := h1.trans h2
  omega

theorem unitVec_mem_cube (j : Fin D) {R : ℕ} (hR : 1 ≤ R) : unitVec j ∈ cube D R := by
  simp only [cube, Fintype.mem_piFinset, Finset.mem_Icc, unitVec]
  intro k
  by_cases h : k = j
  · subst h; simp; omega
  · simp [h]

theorem finsum_eq_sum_of_zero {F : Pt D → ℝ} {s : Finset (Pt D)} (h : ∀ x ∉ s, F x = 0) :
    ∑ᶠ x, F x = ∑ x ∈ s, F x :=
  finsum_eq_sum_of_support_subset F fun x hx => by
    by_contra h'
    exact hx (h x h')

theorem hfs_of_zero {F : Pt D → ℝ} {s : Finset (Pt D)} (h : ∀ x ∉ s, F x = 0) :
    Function.HasFiniteSupport F :=
  s.finite_toSet.subset fun x hx => by
    by_contra h'
    exact hx (h x h')

/-! ### Discrete Fourier analysis on the torus `(ℤ/Mℤ)^D`, `M = 4N + 1`

The characters and their orthogonality. -/

/-- The character `y ↦ e^{2πi ν·y/M}` with `M = 4N + 1`. -/
def E (N : ℕ) (ν y : Pt D) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (∑ k, (ν k : ℂ) * (y k : ℂ)) / (4 * N + 1))

theorem M_ne_zero (N : ℕ) : (4 * (N : ℂ) + 1) ≠ 0 := by
  exact_mod_cast (by omega : 4 * N + 1 ≠ 0)

theorem E_add (N : ℕ) (ν x y : Pt D) : E N ν (x + y) = E N ν x * E N ν y := by
  unfold E
  rw [← Complex.exp_add]
  congr 1
  simp only [Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib]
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

theorem E_prod (N : ℕ) (ν t : Pt D) :
    E N ν t = ∏ k, Complex.exp (2 * Real.pi * Complex.I * ((ν k : ℂ) * (t k : ℂ)) /
      (4 * N + 1)) := by
  unfold E
  rw [← Complex.exp_sum, Finset.mul_sum, Finset.sum_div]

/-- Orthogonality of the characters on `Q_{2N}`. -/
theorem sum_E (N : ℕ) (t : Pt D) (ht : ∀ k, |t k| < 4 * N + 1) :
    ∑ ν ∈ cube D (2 * N), E N ν t = if t = 0 then (4 * N + 1 : ℂ) ^ D else 0 := by
  classical
  simp only [E_prod]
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

/-- The frequency `θ_ν = 2πν/M`. -/
def theta (N : ℕ) (ν : Pt D) : Fin D → ℝ := fun k => 2 * Real.pi * ν k / (4 * N + 1)

/-- `E N ν b = e^{i b·θ_ν}`. -/
theorem E_eq_exp (N : ℕ) (ν b : Pt D) :
    E N ν b = Complex.exp (((∑ k, (b k : ℝ) * theta N ν k : ℝ) : ℂ) * Complex.I) := by
  unfold E theta
  congr 1
  push_cast
  rw [Finset.mul_sum, Finset.sum_div, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem E_re (N : ℕ) (ν b : Pt D) :
    (E N ν b).re = Real.cos (∑ k, (b k : ℝ) * theta N ν k) := by
  rw [E_eq_exp, Complex.exp_ofReal_mul_I_re]

theorem E_conj (N : ℕ) (ν y : Pt D) : (starRingEnd ℂ) (E N ν y) = E N ν (-y) := by
  rw [E_eq_exp, E_eq_exp, ← Complex.exp_conj]
  congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  simp only [Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib]
  push_cast
  ring

/-- The discrete Fourier transform `û(ν) = Σ_{x ∈ Q_K} u(x) e^{i x·θ_ν}`. -/
def uhat (N K : ℕ) (u : Pt D → ℝ) (ν : Pt D) : ℂ := ∑ x ∈ cube D K, (u x : ℂ) * E N ν x

/-- **Plancherel on the torus**: for `u` supported in `Q_K` and `b ∈ Q_R` with `2K + R < M`,
`Σ_x u(x) u(x + b) = M^{-D} Σ_ν |û(ν)|² cos(b·θ_ν)`. -/
theorem plancherel (N K R : ℕ) (hNKR : 2 * K + R < 4 * N + 1) (u : Pt D → ℝ)
    (hu : ∀ x ∉ cube D K, u x = 0) (b : Pt D) (hb : b ∈ cube D R) :
    ∑ x ∈ cube D K, u x * u (x + b) = ((4 * N + 1 : ℝ) ^ D)⁻¹ *
      ∑ ν ∈ cube D (2 * N), ‖uhat N K u ν‖ ^ 2 * Real.cos (∑ k, (b k : ℝ) * theta N ν k) := by
  classical
  have hM : ((4 * N + 1 : ℝ) ^ D) ≠ 0 := by positivity
  have hC : ∑ ν ∈ cube D (2 * N), ((‖uhat N K u ν‖ ^ 2 : ℝ) : ℂ) * E N ν b =
      ((4 * N + 1 : ℂ) ^ D) * ∑ x ∈ cube D K, ((u x * u (x + b) : ℝ) : ℂ) := by
    have h1 : ∀ ν, ((‖uhat N K u ν‖ ^ 2 : ℝ) : ℂ) =
        uhat N K u ν * (starRingEnd ℂ) (uhat N K u ν) := by
      intro ν
      rw [Complex.mul_conj']
      push_cast
      ring
    have h2 : ∀ ν, uhat N K u ν * (starRingEnd ℂ) (uhat N K u ν) * E N ν b =
        ∑ x ∈ cube D K, ∑ y ∈ cube D K, ((u x : ℂ) * (u y : ℂ)) * E N ν (x + b - y) := by
      intro ν
      unfold uhat
      rw [map_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [map_mul, Complex.conj_ofReal, E_conj, sub_eq_add_neg, E_add, E_add]
      ring
    simp only [h1, h2]
    rw [Finset.sum_comm]
    have h3 : ∀ x ∈ cube D K, ∑ ν ∈ cube D (2 * N), ∑ y ∈ cube D K,
        ((u x : ℂ) * (u y : ℂ)) * E N ν (x + b - y) =
        (4 * N + 1 : ℂ) ^ D * ((u x * u (x + b) : ℝ) : ℂ) := by
      intro x hx
      rw [Finset.sum_comm]
      have h4 : ∀ y ∈ cube D K, ∑ ν ∈ cube D (2 * N), ((u x : ℂ) * (u y : ℂ)) * E N ν (x + b - y)
          = if x + b = y then (4 * N + 1 : ℂ) ^ D * ((u x : ℂ) * (u y : ℂ)) else 0 := by
        intro y hy
        rw [← Finset.mul_sum, sum_E]
        · simp only [sub_eq_zero]
          split_ifs <;> ring
        · intro k
          have hxk := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hx k)
          have hyk := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hy k)
          have hbk := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hb k)
          simp only [Pi.sub_apply, Pi.add_apply]
          rw [abs_lt]
          constructor <;> omega
      rw [Finset.sum_congr rfl h4, Finset.sum_ite_eq]
      split_ifs with hxb
      · push_cast; ring
      · rw [hu _ hxb]; push_cast; ring
    rw [Finset.sum_congr rfl h3, Finset.mul_sum]
  have hre := congrArg Complex.re hC
  rw [Complex.re_sum, show ((4 * N + 1 : ℂ) ^ D) = (((4 * N + 1 : ℝ) ^ D : ℝ) : ℂ) by push_cast; rfl,
    Complex.re_ofReal_mul, ← Complex.ofReal_sum, Complex.ofReal_re] at hre
  simp only [Complex.re_ofReal_mul, E_re] at hre
  rw [hre]
  field_simp

/-- `|1 - e^{iθ}|² = 2 - 2 cos θ`. -/
theorem norm_one_sub_exp_sq (θ : ℝ) :
    ‖1 - Complex.exp ((θ : ℂ) * Complex.I)‖ ^ 2 = 2 - 2 * Real.cos θ := by
  rw [norm_sub_rev, Complex.norm_sub_one_sq_eq_of_norm_eq_one (Complex.norm_exp_ofReal_mul_I θ),
    Complex.exp_ofReal_mul_I_re]
  ring

theorem sum_unitVec_mul (j : Fin D) (θ : Fin D → ℝ) :
    ∑ k, ((unitVec j : Pt D) k : ℝ) * θ k = θ j := by
  simp [unitVec, Pi.single_apply]

/-- **The energy bound from the symbol bound**, by Plancherel (Thomée–Westergren, Lemma 3.1, for
first differences): `‖D_j u‖₂² ≤ c⁻¹ ⟨u, S u⟩` for finitely supported `u`. -/
theorem energyBound_of_symbolBound (S : Op D) {c : ℝ} (hc : 0 < c) (hb : SymbolBound S c) :
    EnergyBound S c⁻¹ := by
  classical
  intro u hu j
  obtain ⟨K, hK⟩ := exists_cube_superset hu.toFinset
  obtain ⟨R₀, hR₀⟩ := exists_cube_superset S.coeff.support
  have hSR : S.coeff.support ⊆ cube D (R₀ + 1) := hR₀.trans (cube_mono (by omega))
  have huK : ∀ x ∉ cube D K, u x = 0 := fun x hx => by
    by_contra h
    exact hx (hK (hu.mem_toFinset.mpr h))
  have hN : 2 * K + (R₀ + 1) < 4 * (K + (R₀ + 1)) + 1 := by omega
  set N := K + (R₀ + 1) with hNdef
  set m : ℝ := ((4 * N + 1 : ℝ) ^ D)⁻¹ with hm
  have hm0 : 0 ≤ m := by positivity
  set F : Pt D → ℝ := fun ν => ‖uhat N K u ν‖ ^ 2 with hF
  have hF0 : ∀ ν, 0 ≤ F ν := fun ν => sq_nonneg _
  have hP := plancherel N K (R₀ + 1) hN u huK
  -- `⟨u, S u⟩ = M^{-D} Σ_ν |û|² σ_S(θ_ν)`
  have hS : ∑ᶠ x, u x * S.apply u x = m * ∑ ν ∈ cube D (2 * N), F ν * S.symbol (theta N ν) := by
    rw [finsum_eq_sum_of_zero (s := cube D K) fun x hx => by rw [huK x hx, zero_mul]]
    simp only [Op.apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    have h1 : ∀ b ∈ S.coeff.support, ∑ x ∈ cube D K, u x * (S.coeff b * u (x + b)) =
        ∑ ν ∈ cube D (2 * N),
          m * (F ν * (S.coeff b * Real.cos (∑ k, (b k : ℝ) * theta N ν k))) := by
      intro b hb'
      have := hP b (hSR hb')
      calc ∑ x ∈ cube D K, u x * (S.coeff b * u (x + b))
          = S.coeff b * ∑ x ∈ cube D K, u x * u (x + b) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
        _ = _ := by
            rw [this, Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun ν _ => by ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    simp only [Op.symbol, Finset.mul_sum]
  -- `‖D_j u‖² = M^{-D} Σ_ν |û|² (2 - 2 cos θ_ν,j)`
  have hDj : ∑ᶠ x, fwdDiff j u x ^ 2 =
      m * ∑ ν ∈ cube D (2 * N), F ν * (2 - 2 * Real.cos (theta N ν j)) := by
    have e1 : ∀ x, fwdDiff j u x ^ 2 =
        u (x + unitVec j) ^ 2 + (u x ^ 2 - 2 * (u x * u (x + unitVec j))) := by
      intro x; simp only [LSA.fwdDiff]; ring
    have hA : Function.HasFiniteSupport fun x => u (x + unitVec j) ^ 2 :=
      EnergyAux.sq_hasFiniteSupport (EnergyAux.shift_hasFiniteSupport hu _)
    have hA' : Function.HasFiniteSupport fun x => u x ^ 2 := EnergyAux.sq_hasFiniteSupport hu
    have hB0 : ∀ x ∉ cube D K, u x ^ 2 - 2 * (u x * u (x + unitVec j)) = 0 := fun x hx => by
      rw [huK x hx]; ring
    have hB : Function.HasFiniteSupport fun x => u x ^ 2 - 2 * (u x * u (x + unitVec j)) :=
      hfs_of_zero hB0
    have hsh := EnergyAux.finsum_shift (fun x => u x ^ 2) (unitVec j)
    simp only [e1]
    rw [finsum_add_distrib hA hB, hsh, ← finsum_add_distrib hA' hB,
      finsum_eq_sum_of_zero (s := cube D K) fun x hx => by rw [huK x hx]; ring]
    have h2 : ∑ x ∈ cube D K, (u x ^ 2 + (u x ^ 2 - 2 * (u x * u (x + unitVec j)))) =
        2 * ∑ x ∈ cube D K, u x * u (x + 0) - 2 * ∑ x ∈ cube D K, u x * u (x + unitVec j) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [add_zero]; ring
    rw [h2, hP 0 (Op.OpAlg.zero_mem_cube _), hP (unitVec j) (unitVec_mem_cube j (by omega))]
    simp only [Pi.zero_apply, Int.cast_zero, zero_mul, Finset.sum_const_zero, Real.cos_zero,
      sum_unitVec_mul]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun ν _ => by ring
  rw [hDj, hS, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun ν _ => ?_
  have h1 := hb (theta N ν) j
  rw [norm_one_sub_exp_sq] at h1
  have h2 : 2 - 2 * Real.cos (theta N ν j) ≤ c⁻¹ * S.symbol (theta N ν) := by
    rw [le_inv_mul_iff₀ hc]; exact h1
  calc m * (F ν * (2 - 2 * Real.cos (theta N ν j)))
      ≤ m * (F ν * (c⁻¹ * S.symbol (theta N ν))) := by
        gcongr
    _ = c⁻¹ * (m * (F ν * S.symbol (theta N ν))) := by ring

/-! ### Mixed differences `Δ_U = ∏_{j ∈ U} D_j` -/

/-- `Δ_U = ∏_{j ∈ U} (T^{e_j} - I)`, so that `Δ_U f = ∏_{j ∈ U} D_j f`. -/
def dOp (U : Finset (Fin D)) : Op D := ∏ j ∈ U, (AddMonoidAlgebra.single (unitVec j) 1 - 1)

theorem dOp_empty (h : Pt D → ℝ) : (dOp (∅ : Finset (Fin D))).apply h = h := by
  rw [dOp, Finset.prod_empty, Op.apply_one]

theorem dOp_insert {U : Finset (Fin D)} {j : Fin D} (hj : j ∉ U) (h : Pt D → ℝ) :
    (dOp (insert j U)).apply h = LSA.fwdDiff j ((dOp U).apply h) := by
  classical
  rw [dOp, Finset.prod_insert hj, Op.apply_mul, Op.apply_sub, Op.apply_one, ← dOp]
  funext x
  rw [Pi.sub_apply, Op.apply_single, one_mul, LSA.fwdDiff]

/-- Differences commute with `S`. -/
theorem dOp_comm (S : Op D) (U : Finset (Fin D)) (h : Pt D → ℝ) :
    S.apply ((dOp U).apply h) = (dOp U).apply (S.apply h) := by
  rw [← Op.apply_mul, mul_comm, Op.apply_mul]

/-- `Δ_U h (y)` only sees `h` on `y + Q_{|U|}`. -/
theorem dOp_eq_zero (U : Finset (Fin D)) :
    ∀ (h : Pt D → ℝ) (y : Pt D), (∀ z ∈ cube D U.card, h (y + z) = 0) → (dOp U).apply h y = 0 := by
  classical
  induction U using Finset.induction_on with
  | empty =>
    intro h y hz
    rw [dOp_empty]
    simpa using hz 0 (Op.OpAlg.zero_mem_cube _)
  | insert j U hj ih =>
    intro h y hz
    rw [Finset.card_insert_of_notMem hj] at hz
    rw [dOp_insert hj, LSA.fwdDiff, ih h (y + unitVec j), ih h y, sub_zero]
    · intro z hzU
      exact hz z (cube_mono (by omega) hzU)
    · intro z hzU
      rw [add_assoc]
      refine hz _ ?_
      have := Op.OpAlg.add_mem_cube (unitVec_mem_cube j le_rfl) hzU
      rwa [add_comm 1] at this

/-! ### The discrete Sobolev inequality -/

/-- The box `{k : k_i ∈ [0, n) for i ∈ T, k_i = 0 for i ∉ T}`. -/
def boxT (n : ℕ) (T : Finset (Fin D)) : Finset (Pt D) :=
  Fintype.piFinset fun i => if i ∈ T then Finset.Ico (0 : ℤ) n else {0}

theorem sum_boxT_insert (n : ℕ) {T : Finset (Fin D)} {j : Fin D} (hj : j ∉ T)
    (F : Pt D → ℝ) :
    ∑ k ∈ boxT n (insert j T), F k =
      ∑ k ∈ boxT n T, ∑ l ∈ Finset.range n, F (k + l • unitVec j) := by
  classical
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_nbij' (fun p => p.1 + p.2 • unitVec j)
    (fun k => (Function.update k j 0, (k j).toNat)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨k, l⟩ hkl
    simp only [Finset.mem_product, boxT, Fintype.mem_piFinset, Finset.mem_range] at hkl ⊢
    obtain ⟨hk, hl⟩ := hkl
    intro i
    have hki := hk i
    by_cases hij : i = j
    · subst hij
      simp only [hj, if_false, Finset.mem_singleton] at hki
      simp [unitVec, hki]
      omega
    · simp only [Pi.add_apply, Pi.smul_apply, unitVec, Pi.single_apply, hij, if_false,
        smul_zero, add_zero, Finset.mem_insert]
      simpa [hij] using hki
  · intro k hk
    simp only [Finset.mem_product, boxT, Fintype.mem_piFinset, Finset.mem_range] at hk ⊢
    have hkj := hk j
    simp only [Finset.mem_insert, true_or, if_true, Finset.mem_Ico] at hkj
    refine ⟨fun i => ?_, by omega⟩
    by_cases hij : i = j
    · subst hij; simp [hj]
    · have hki := hk i
      simp only [Function.update_apply, hij, if_false]
      simpa [hij] using hki
  · rintro ⟨k, l⟩ hkl
    simp only [Finset.mem_product, boxT, Fintype.mem_piFinset] at hkl
    have hkj := hkl.1 j
    simp only [hj, if_false, Finset.mem_singleton] at hkj
    simp only [Prod.mk.injEq]
    constructor
    · funext i
      by_cases hij : i = j
      · subst hij; simp [hkj]
      · simp [hij, unitVec]
    · simp [unitVec, hkj]
  · intro k hk
    simp only [boxT, Fintype.mem_piFinset] at hk
    have hkj := hk j
    simp only [Finset.mem_insert, true_or, if_true, Finset.mem_Ico] at hkj
    funext i
    by_cases hij : i = j
    · subst hij; simp [unitVec]; omega
    · simp [hij, unitVec]
  · intro p _
    rfl

theorem boxT_univ_subset (n : ℕ) : boxT n (Finset.univ : Finset (Fin D)) ⊆ cube D n := by
  intro k hk
  simp only [boxT, Fintype.mem_piFinset, Finset.mem_univ, if_true, Finset.mem_Ico] at hk
  simp only [cube, Fintype.mem_piFinset, Finset.mem_Icc]
  intro i
  have := hk i
  constructor <;> omega

/-- The one-dimensional inequality: `h(y)² ≤ (2/n) Σ_{l<n} h(y + l e_j)² + 2n Σ_{l<n}
(D_j h(y + l e_j))²`, from `h(y) = h(y + l e_j) - Σ_{i<l} D_j h(y + i e_j)`. -/
theorem one_dim (n : ℕ) (hn : 1 ≤ n) (j : Fin D) (h : Pt D → ℝ) (y : Pt D) :
    h y ^ 2 ≤ 2 / n * ∑ l ∈ Finset.range n, h (y + l • unitVec j) ^ 2 +
      2 * n * ∑ l ∈ Finset.range n, LSA.fwdDiff j h (y + l • unitVec j) ^ 2 := by
  have tele : ∀ l : ℕ, h (y + l • unitVec j) - h y =
      ∑ i ∈ Finset.range l, LSA.fwdDiff j h (y + i • unitVec j) := by
    intro l
    induction l with
    | zero => simp
    | succ l ih =>
      rw [Finset.sum_range_succ, ← ih, LSA.fwdDiff, succ_nsmul, add_assoc]
      ring
  set B := ∑ i ∈ Finset.range n, LSA.fwdDiff j h (y + i • unitVec j) ^ 2 with hB
  have hl : ∀ l ∈ Finset.range n, h y ^ 2 ≤ 2 * h (y + l • unitVec j) ^ 2 + 2 * n * B := by
    intro l hl
    rw [Finset.mem_range] at hl
    set A := ∑ i ∈ Finset.range l, LSA.fwdDiff j h (y + i • unitVec j) with hA
    have h1 : h y = h (y + l • unitVec j) - A := by rw [hA, ← tele]; ring
    have h2 : A ^ 2 ≤ n * B := by
      calc A ^ 2 ≤ (Finset.range l).card * ∑ i ∈ Finset.range l,
            LSA.fwdDiff j h (y + i • unitVec j) ^ 2 := sq_sum_le_card_mul_sum_sq
        _ ≤ n * B := by
          rw [Finset.card_range]
          exact mul_le_mul (Nat.cast_le.mpr hl.le)
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hl.le)
              fun i _ _ => sq_nonneg _)
            (Finset.sum_nonneg fun i _ => sq_nonneg _) (Nat.cast_nonneg n)
    rw [h1]
    nlinarith [sq_nonneg (h (y + l • unitVec j) + A)]
  have hsum := Finset.sum_le_sum hl
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have : (n : ℝ) * (2 / n * ∑ l ∈ Finset.range n, h (y + l • unitVec j) ^ 2 + 2 * n * B) =
      2 * ∑ l ∈ Finset.range n, h (y + l • unitVec j) ^ 2 + n * (2 * n * B) := by
    field_simp
  exact le_of_mul_le_mul_left (by rw [this]; exact hsum) hn0

/-- The Sobolev inequality over the coordinates in `T`. -/
theorem sobolev_T (n : ℕ) (hn : 1 ≤ n) (T : Finset (Fin D)) :
    ∀ (h : Pt D → ℝ) (y : Pt D), h y ^ 2 ≤ ∑ U ∈ T.powerset,
      (2 / n : ℝ) ^ (T.card - U.card) * (2 * n : ℝ) ^ U.card *
        ∑ k ∈ boxT n T, (dOp U).apply h (y + k) ^ 2 := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    intro h y
    have hb : boxT n (∅ : Finset (Fin D)) = {0} := by
      ext k
      simp only [boxT, Fintype.mem_piFinset, Finset.notMem_empty, if_false,
        Finset.mem_singleton]
      exact ⟨fun hk => funext hk, fun hk i => by rw [hk]; rfl⟩
    simp [hb, dOp_empty]
  | insert j T hj ih =>
    intro h y
    refine (ih h y).trans ?_
    rw [Finset.sum_powerset_insert hj, Finset.card_insert_of_notMem hj, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun U hU => ?_
    have hUT : U ⊆ T := Finset.mem_powerset.mp hU
    have hjU : j ∉ U := fun h' => hj (hUT h')
    have hcard : U.card ≤ T.card := Finset.card_le_card hUT
    rw [Finset.card_insert_of_notMem hjU, sum_boxT_insert n hj, sum_boxT_insert n hj,
      show T.card + 1 - U.card = T.card - U.card + 1 by omega,
      show T.card + 1 - (U.card + 1) = T.card - U.card by omega, pow_succ, pow_succ (2 * (n : ℝ))]
    set c := (2 / n : ℝ) ^ (T.card - U.card) * (2 * n : ℝ) ^ U.card with hc
    have hc0 : 0 ≤ c := by positivity
    have hpt : ∀ k, (dOp U).apply h (y + k) ^ 2 ≤
        2 / n * ∑ l ∈ Finset.range n, (dOp U).apply h (y + (k + l • unitVec j)) ^ 2 +
        2 * n * ∑ l ∈ Finset.range n, (dOp (insert j U)).apply h (y + (k + l • unitVec j)) ^ 2 := by
      intro k
      have := one_dim n hn j ((dOp U).apply h) (y + k)
      simp only [dOp_insert hjU, ← add_assoc]
      exact this
    calc c * ∑ k ∈ boxT n T, (dOp U).apply h (y + k) ^ 2
        ≤ c * ∑ k ∈ boxT n T, (2 / n * ∑ l ∈ Finset.range n,
            (dOp U).apply h (y + (k + l • unitVec j)) ^ 2 +
          2 * n * ∑ l ∈ Finset.range n,
            (dOp (insert j U)).apply h (y + (k + l • unitVec j)) ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hpt k) hc0
      _ = _ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hc]
          ring

/-- **A discrete Sobolev inequality** at the origin, with mixed differences:
`h(0)² ≤ Σ_U (2/n)^{D-|U|} (2n)^{|U|} ‖Δ_U h‖²_{L²(Q_n)}`. -/
theorem sobolev (n : ℕ) (hn : 1 ≤ n) (h : Pt D → ℝ) :
    h 0 ^ 2 ≤ ∑ U ∈ (Finset.univ : Finset (Fin D)).powerset,
      (2 / n : ℝ) ^ (D - U.card) * (2 * n : ℝ) ^ U.card * boxNormSq n ((dOp U).apply h) := by
  refine (sobolev_T n hn Finset.univ h 0).trans ?_
  rw [Finset.card_univ, Fintype.card_fin]
  refine Finset.sum_le_sum fun U _ => ?_
  gcongr
  simp only [zero_add, boxNormSq]
  exact Finset.sum_le_sum_of_subset_of_nonneg (boxT_univ_subset n) fun _ _ _ => sq_nonneg _

/-! ### Iterating the Caccioppoli inequality -/

theorem boxNormSq_nonneg (a : ℕ) (f : Pt D → ℝ) : 0 ≤ boxNormSq a f :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem boxNormSq_mono {a b : ℕ} (h : a ≤ b) (f : Pt D → ℝ) : boxNormSq a f ≤ boxNormSq b f :=
  Finset.sum_le_sum_of_subset_of_nonneg (cube_mono h) fun _ _ _ => sq_nonneg _

theorem boxNormSq_eq_zero {a : ℕ} {f : Pt D → ℝ} (h : ∀ x ∈ cube D a, f x = 0) :
    boxNormSq a f = 0 :=
  Finset.sum_eq_zero fun x hx => by rw [h x hx]; ring

/-- The Caccioppoli inequality applied `|U|` times, with gaps `G`, to the differences in `U`:
if `S g = 0` in `Q_M` and `a + |U| (G + 1) ≤ M`, then
`‖Δ_U g‖_{L²(Q_a)} ≤ (C₁/G)^{|U|} ‖g‖_{L²(Q_M)}`. -/
theorem iterate_cacc (S : Op D) {R : ℕ} {C₁ : ℝ} (hC₁ : 1 ≤ C₁) (hcac : CaccioppoliBound S R C₁)
    {G : ℕ} (hG : 4 * (R + 2) ≤ G) {M : ℕ} {g : Pt D → ℝ}
    (hg : ∀ x ∈ cube D M, S.apply g x = 0) (U : Finset (Fin D)) :
    ∀ a : ℕ, a + U.card * (G + 1) ≤ M →
      Real.sqrt (boxNormSq a ((dOp U).apply g)) ≤ (C₁ / G) ^ U.card * Real.sqrt (boxNormSq M g) := by
  classical
  induction U using Finset.induction_on with
  | empty =>
    intro a ha
    rw [dOp_empty, Finset.card_empty, pow_zero, one_mul]
    exact Real.sqrt_le_sqrt (boxNormSq_mono (by simpa using ha) g)
  | insert j U hj ih =>
    intro a ha
    rw [Finset.card_insert_of_notMem hj] at ha ⊢
    rw [dOp_insert hj]
    have ha' : a + G + U.card * (G + 1) + 1 ≤ M := by
      rw [add_mul, one_mul] at ha; omega
    have h1 := hcac ((dOp U).apply g) j a G hG
    have h0 : boxNormSq (a + G) (S.apply ((dOp U).apply g)) = 0 := by
      refine boxNormSq_eq_zero fun x hx => ?_
      rw [dOp_comm]
      refine dOp_eq_zero U _ x fun z hz => hg _ ?_
      refine cube_mono ?_ (Op.OpAlg.add_mem_cube hx hz)
      have : U.card ≤ U.card * (G + 1) := Nat.le_mul_of_pos_right _ (by omega)
      omega
    rw [h0, Real.sqrt_zero, mul_zero, add_zero] at h1
    have hG0 : (0 : ℝ) ≤ C₁ / G := by positivity
    calc Real.sqrt (boxNormSq a (LSA.fwdDiff j ((dOp U).apply g)))
        ≤ C₁ / G * Real.sqrt (boxNormSq (a + G) ((dOp U).apply g)) := h1
      _ ≤ C₁ / G * ((C₁ / G) ^ U.card * Real.sqrt (boxNormSq M g)) := by
          gcongr
          exact ih (a + G) (by omega)
      _ = (C₁ / G) ^ (U.card + 1) * Real.sqrt (boxNormSq M g) := by ring

/-- The coefficient of the Sobolev inequality times the iteration factor. -/
theorem coeff_eq {G : ℝ} (hG : 0 < G) (C₁ : ℝ) {k : ℕ} (hk : k ≤ D) :
    (2 / G) ^ (D - k) * (2 * G) ^ k * ((C₁ / G) ^ k) ^ 2 = 2 ^ D * C₁ ^ (2 * k) * (G ^ D)⁻¹ := by
  obtain ⟨m, rfl⟩ : ∃ m, D = m + k := ⟨D - k, by omega⟩
  rw [Nat.add_sub_cancel]
  calc (2 / G) ^ m * (2 * G) ^ k * ((C₁ / G) ^ k) ^ 2
      = 2 ^ m * 2 ^ k * C₁ ^ (2 * k) * G⁻¹ ^ m * G⁻¹ ^ k * (G * G⁻¹) ^ k := by ring
    _ = 2 ^ (m + k) * C₁ ^ (2 * k) * (G ^ (m + k))⁻¹ := by
        rw [mul_inv_cancel₀ hG.ne', one_pow, mul_one]
        ring

/-- The `L^∞` estimate in squared form: for `S f = 0` in `Q_{t+w}`, `w` large and `x ∈ Q_t`,
`f(x)² ≤ 4^D C₁^{2D} (4(D+2))^D w^{-D} ‖f‖²_{L²(Q_{t+w})}`. -/
theorem linfty_sq (S : Op D) {R : ℕ} {C₁ : ℝ} (hC₁ : 1 ≤ C₁) (hcac : CaccioppoliBound S R C₁)
    (t w : ℝ) (ht : 0 ≤ t) (hw : 16 * ((R : ℝ) + 2) * ((D : ℝ) + 3) ^ 2 ≤ w) (f : Pt D → ℝ)
    (hf : ∀ x ∈ cube D ⌊t + w⌋₊, S.apply f x = 0) (x : Pt D) (hx : x ∈ cube D ⌊t⌋₊) :
    f x ^ 2 ≤ 4 ^ D * C₁ ^ (2 * D) * (4 * ((D : ℝ) + 2)) ^ D * (w ^ D)⁻¹ *
      boxNormSq ⌊t + w⌋₊ f := by
  classical
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have hDD : (D : ℝ) + 2 ≤ ((D : ℝ) + 3) ^ 2 := by nlinarith
  have hw1 : 16 * ((R : ℝ) + 2) * ((D : ℝ) + 2) ≤ w :=
    le_trans (by gcongr) hw
  have hw2 : 4 * ((D : ℝ) + 2) ≤ w := by nlinarith
  have hw3 : 2 * (D : ℝ) + 2 ≤ w := by nlinarith
  have hw0 : 0 < w := by linarith
  have hD2 : (0 : ℝ) < 4 * ((D : ℝ) + 2) := by positivity
  -- the gap `G = ⌊w / (2(D+2))⌋`
  set G := ⌊w / (2 * ((D : ℝ) + 2))⌋₊ with hGdef
  have hGle : (G : ℝ) ≤ w / (2 * ((D : ℝ) + 2)) := Nat.floor_le (by positivity)
  have hGgt : w / (2 * ((D : ℝ) + 2)) - 1 < G := Nat.sub_one_lt_floor _
  have hq : w / (2 * ((D : ℝ) + 2)) = 2 * (w / (4 * ((D : ℝ) + 2))) := by field_simp; ring
  have hq1 : 1 ≤ w / (4 * ((D : ℝ) + 2)) := by rw [le_div_iff₀ hD2]; linarith
  have hGlow : w / (4 * ((D : ℝ) + 2)) ≤ G := by linarith
  have hGR' : (4 * ((R : ℝ) + 2)) ≤ G := by
    refine le_trans ?_ hGlow
    rw [le_div_iff₀ hD2]; nlinarith
  have hGR : 4 * (R + 2) ≤ G := by exact_mod_cast hGR'
  have hG1 : 1 ≤ G := by omega
  have hG0 : (0 : ℝ) < G := by exact_mod_cast hG1
  -- the width `W = ⌊t + w⌋ - ⌊t⌋ ≥ ⌊w⌋`
  have hfl : ⌊t⌋₊ + ⌊w⌋₊ ≤ ⌊t + w⌋₊ := by
    refine Nat.le_floor ?_
    push_cast
    linarith [Nat.floor_le ht, Nat.floor_le hw0.le]
  set W := ⌊t + w⌋₊ - ⌊t⌋₊ with hWdef
  have hWt : W + ⌊t⌋₊ = ⌊t + w⌋₊ := Nat.sub_add_cancel (by omega)
  have hGW : G + D * (G + 1) ≤ W := by
    have h1 : ((D : ℝ) + 1) * G ≤ w / 2 := by
      calc ((D : ℝ) + 1) * G ≤ ((D : ℝ) + 1) * (w / (2 * ((D : ℝ) + 2))) := by gcongr
        _ ≤ w / 2 := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
    have h2 : ((G + D * (G + 1) : ℕ) : ℝ) < ⌊w⌋₊ := by
      push_cast
      linarith [Nat.sub_one_lt_floor w]
    have h3 : G + D * (G + 1) < ⌊w⌋₊ := by exact_mod_cast h2
    omega
  -- the translate `g = f(· + x)` solves `S g = 0` in `Q_W`
  set g : Pt D → ℝ := fun y => f (y + x) with hgdef
  have hg : ∀ y ∈ cube D W, S.apply g y = 0 := by
    intro y hy
    rw [hgdef, Op.apply_shift]
    refine hf _ ?_
    rw [← hWt]
    exact Op.OpAlg.add_mem_cube hy hx
  have hgf : boxNormSq W g ≤ boxNormSq ⌊t + w⌋₊ f := by
    unfold boxNormSq
    rw [hgdef]
    have hinj : Set.InjOn (fun y : Pt D => y + x) (cube D W : Set (Pt D)) :=
      fun a _ b _ hab => add_right_cancel hab
    rw [← Finset.sum_image (f := fun z => f z ^ 2) hinj]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => sq_nonneg _
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    rw [← hWt]
    exact Op.OpAlg.add_mem_cube hy hx
  -- Sobolev, then the iterated Caccioppoli inequality
  have hsob := sobolev G hG1 g
  have hterm : ∀ U ∈ (Finset.univ : Finset (Fin D)).powerset,
      (2 / G : ℝ) ^ (D - U.card) * (2 * G : ℝ) ^ U.card * boxNormSq G ((dOp U).apply g) ≤
        2 ^ D * C₁ ^ (2 * D) * ((G : ℝ) ^ D)⁻¹ * boxNormSq W g := by
    intro U _
    have hU : U.card ≤ D := by
      have := Finset.card_le_univ U
      rwa [Fintype.card_fin] at this
    have hit := iterate_cacc S hC₁ hcac hGR hg U G (by
      have : U.card * (G + 1) ≤ D * (G + 1) := Nat.mul_le_mul_right _ hU
      omega)
    have hsq : boxNormSq G ((dOp U).apply g) ≤ ((C₁ / G) ^ U.card) ^ 2 * boxNormSq W g := by
      have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hit 2
      rwa [mul_pow, Real.sq_sqrt (boxNormSq_nonneg _ _),
        Real.sq_sqrt (boxNormSq_nonneg _ _)] at h1
    calc (2 / G : ℝ) ^ (D - U.card) * (2 * G : ℝ) ^ U.card * boxNormSq G ((dOp U).apply g)
        ≤ (2 / G : ℝ) ^ (D - U.card) * (2 * G : ℝ) ^ U.card *
            (((C₁ / G) ^ U.card) ^ 2 * boxNormSq W g) := by gcongr
      _ = 2 ^ D * C₁ ^ (2 * U.card) * ((G : ℝ) ^ D)⁻¹ * boxNormSq W g := by
          rw [← mul_assoc, coeff_eq hG0 C₁ hU]
      _ ≤ 2 ^ D * C₁ ^ (2 * D) * ((G : ℝ) ^ D)⁻¹ * boxNormSq W g := by
          have := boxNormSq_nonneg W g
          gcongr
  have hsum := hsob.trans (Finset.sum_le_sum hterm)
  rw [Finset.sum_const, Finset.card_powerset, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum
  have hGD : ((G : ℝ) ^ D)⁻¹ ≤ (4 * ((D : ℝ) + 2)) ^ D * (w ^ D)⁻¹ := by
    have h1 : (w / (4 * ((D : ℝ) + 2))) ^ D ≤ (G : ℝ) ^ D := by gcongr
    calc ((G : ℝ) ^ D)⁻¹ ≤ ((w / (4 * ((D : ℝ) + 2))) ^ D)⁻¹ :=
          inv_anti₀ (by positivity) h1
      _ = (4 * ((D : ℝ) + 2)) ^ D * (w ^ D)⁻¹ := by
          rw [div_pow]; field_simp
  have hx0 : f x = g 0 := by simp only [hgdef, zero_add]
  rw [hx0]
  have hB := boxNormSq_nonneg W g
  calc g 0 ^ 2 ≤ ((2 : ℕ) ^ D : ℕ) * (2 ^ D * C₁ ^ (2 * D) * ((G : ℝ) ^ D)⁻¹ * boxNormSq W g) :=
        hsum
    _ ≤ (2 : ℝ) ^ D * (2 ^ D * C₁ ^ (2 * D) * ((4 * ((D : ℝ) + 2)) ^ D * (w ^ D)⁻¹) *
          boxNormSq ⌊t + w⌋₊ f) := by
        push_cast
        gcongr
    _ = 4 ^ D * C₁ ^ (2 * D) * (4 * ((D : ℝ) + 2)) ^ D * (w ^ D)⁻¹ * boxNormSq ⌊t + w⌋₊ f := by
        rw [show (4 : ℝ) ^ D = 2 ^ D * 2 ^ D by rw [← mul_pow]; norm_num]
        ring

end ThomeeAux

/-- **Thomée–Westergren, Theorems 3.1 and 3.2**, in the instance used in Section 5: if `𝒮` has real
symmetric coefficients, `𝒮1 = 0` and `σ_𝒮(z) ≥ c max_j |1 - z_j|²` with `c > 0`, then for some `C`
and `w₀`, whenever `𝒮 f = 0` in `Q_{t+w}` and `w ≥ w₀`,
`‖D_j f‖_{L²(Q_t)} ≤ C w^{-1} ‖f‖_{L²(Q_{t+w})}` and `‖f‖_{L^∞(Q_t)} ≤ C w^{-D/2} ‖f‖_{L²(Q_{t+w})}`. -/
theorem thomeeWestergren (hD : 1 ≤ D) (S : Op D) (hS : S.IsSymm)
    (h1 : S.apply (fun _ => (1 : ℝ)) = 0) {c : ℝ} (hc : 0 < c) (hb : SymbolBound S c) :
    ∃ C : ℝ, 0 < C ∧ ∃ w₀ : ℝ, 0 < w₀ ∧ InteriorEstimates S C w₀ := by
  -- `S1 = 0` is not used: the energy method needs only the symmetry and the symbol bound
  have _ := h1
  obtain ⟨R, hR⟩ := ThomeeAux.exists_cube_superset S.coeff.support
  -- the energy bound (Thomée–Westergren, Lemma 3.1) and the Caccioppoli inequality
  have hE := ThomeeAux.energyBound_of_symbolBound S hc hb
  have hc' : 0 < c⁻¹ := inv_pos.mpr hc
  obtain ⟨C₁, hC₁, hcr⟩ := caccioppoli_real S hR hS hc' hE
  obtain ⟨C₂, hC₂, hcn⟩ := caccioppoli S hR hS hc' hE
  set K : ℝ := 4 ^ D * C₂ ^ (2 * D) * (4 * ((D : ℝ) + 2)) ^ D with hK
  have hK0 : 0 ≤ K := by positivity
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  refine ⟨max C₁ (Real.sqrt K), lt_of_lt_of_le (by linarith) (le_max_left _ _),
    16 * ((R : ℝ) + 2) * ((D : ℝ) + 3) ^ 2, by positivity, ?_⟩
  intro t w ht hw f hf
  have hw4 : 4 * ((R : ℝ) + 2) ≤ w := by
    refine le_trans ?_ hw
    have : (1 : ℝ) ≤ ((D : ℝ) + 3) ^ 2 := by nlinarith [(Nat.cast_nonneg D : (0 : ℝ) ≤ D)]
    nlinarith
  have hw0 : 0 < w := by linarith
  have hB0 : 0 ≤ l2Norm (cube D ⌊t + w⌋₊) f := Real.sqrt_nonneg _
  refine ⟨fun j => ?_, fun x hx => ?_⟩
  · -- the first estimate: Caccioppoli with `S f = 0`
    have h1 := hcr f j t w ht hw4
    rw [ThomeeAux.boxNormSq_eq_zero hf, Real.sqrt_zero, mul_zero, add_zero] at h1
    calc l2Norm (cube D ⌊t⌋₊) (LSA.fwdDiff j f) ≤ C₁ / w * l2Norm (cube D ⌊t + w⌋₊) f := h1
      _ ≤ max C₁ (Real.sqrt K) / w * l2Norm (cube D ⌊t + w⌋₊) f := by
          gcongr
          exact le_max_left _ _
  · -- the second estimate: iterated Caccioppoli and the discrete Sobolev inequality
    have h2 := ThomeeAux.linfty_sq S hC₂ hcn t w ht hw f hf x hx
    have hwpow : (w ^ (-(D : ℝ) / 2)) ^ 2 = (w ^ D)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hw0.le,
        show -(D : ℝ) / 2 * ((2 : ℕ) : ℝ) = -(D : ℝ) by push_cast; ring,
        Real.rpow_neg hw0.le, Real.rpow_natCast]
    have hpos : 0 ≤ max C₁ (Real.sqrt K) * w ^ (-(D : ℝ) / 2) * l2Norm (cube D ⌊t + w⌋₊) f := by
      have : 0 ≤ max C₁ (Real.sqrt K) := le_trans (by linarith) (le_max_left _ _)
      positivity
    refine abs_le_of_sq_le_sq ?_ hpos
    calc f x ^ 2 ≤ K * (w ^ D)⁻¹ * boxNormSq ⌊t + w⌋₊ f := h2
      _ = (Real.sqrt K * w ^ (-(D : ℝ) / 2) * l2Norm (cube D ⌊t + w⌋₊) f) ^ 2 := by
          rw [mul_pow, mul_pow, hwpow, Real.sq_sqrt hK0, l2Norm,
            Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
          rfl
      _ ≤ (max C₁ (Real.sqrt K) * w ^ (-(D : ℝ) / 2) * l2Norm (cube D ⌊t + w⌋₊) f) ^ 2 := by
          gcongr
          exact le_max_right _ _

/-- "The proof of Lemma 2.1 now applies to `𝒮f = 0`, since differences commute with `𝒮`": Lemma 2.1
for operators satisfying the hypotheses of `thomeeWestergren`. -/
theorem lemma_2_1_tw (hD : 1 ≤ D) (S : Op D) (hS : S.IsSymm)
    (h1 : S.apply (fun _ => (1 : ℝ)) = 0) {c : ℝ} (hc : 0 < c) (hb : SymbolBound S c) :
    ∀ α : ℝ, 0 < α → α < 1 → ∃ c' : ℝ, 0 < c' ∧ ∃ R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R →
      ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ c' * R → ∀ f : Pt D → ℝ,
        (∀ x ∈ cube D ⌊3 * R⌋₊, S.apply f x = 0) →
        ∃ P : MvPolynomial (Fin D) ℝ, P.totalDegree ≤ m ∧
          ∀ x ∈ cube D ⌊c' * R⌋₊, |f x - evalZ P x| ≤ α ^ m * avgL2 (cube D ⌊3 * R⌋₊) f := by
  obtain ⟨C, hC, w₀, -, hIE⟩ := thomeeWestergren hD S hS h1 hc hb
  exact lemma_2_1_of_interior hD S hC hIE

end StationaryHarmonic.Homogenization
