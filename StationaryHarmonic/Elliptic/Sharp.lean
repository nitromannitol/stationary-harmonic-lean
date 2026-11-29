import StationaryHarmonic.Elliptic.Sharp.Bounded

/-!
# Theorem 1.5(b): counterexamples on the square lattice

Paper: Theorem 1.5(b) (`\label{t.random}`) and Section 5.2
(`\label{s.examples}`), "Proof of Theorem 1.5(b)" (Steps 1–4). Theorem 1.5(b) reads: "There are
random conductances `a ≤ 1` and a random function `h` on `ℤ²` such that `(a, h)` is jointly
stationary and `h` is almost surely `a`-harmonic and not constant. There are also such `a` and `h`
with `a ≥ 1`." (Conductances are positive by definition, Section 1.3.)

The first example is `theorem_1_5_b_le_one` (Steps 1–3), the second `theorem_1_5_b_one_le`
(Step 4), which also gives `|h| < 1/2`, as in the proof ("`h̃` is bounded"). The construction is in
`Elliptic/Sharp/Basic.lean` (for an arbitrary assignment of the two arrow patterns to the blocks),
`Elliptic/Sharp/Prob.lean` (the labels, uniform on `[0, 1]`, and the random shift) and
`Elliptic/Sharp/Bounded.lean` (Step 4); the dictionary is in their headers. Conductances are `c x j` on
the edge `{x, x + e_j}`, as in `Homogenization.condLap`. The number `𝒟(x)` of descendants of `x` is the Lean
`N pat x`.

| Lean | Paper |
| --- | --- |
| `theorem_1_5_b_step_1_mono` | Step 1: the larger of the two labels of a block does not decrease along arrows |
| `theorem_1_5_b_step_1` | Step 1: almost surely, `𝒟(x) < ∞` for every site `x` |
| `theorem_1_5_b_step_2_signs` | Step 2: two neighbours have the same sign exactly when one is the parent of the other |
| `theorem_1_5_b_step_2_acyclic` | Step 2: there are no cycles |
| `theorem_1_5_b_step_2_current` | Step 2: the current `J` is `σ(x)(2𝒟(x) + 1)`, `-σ(x)(2𝒟(y) + 1)` or `-σ(x)`, so `\|J\| ≥ 1` |
| `theorem_1_5_b_step_2_count` | Step 2: `𝒟(x) = 1 + Σ_{p(y)=x} 𝒟(y)`, so `𝒟(p(x)) ≥ 𝒟(x) + 1` |
| `theorem_1_5_b_step_2_bounds` | Step 2: `0 < a ≤ 1` |
| `theorem_1_5_b_step_2_opp` | Step 2: a site with `k` children has `3 - k` neighbours of the other sign |
| `theorem_1_5_b_step_2` | Step 2: `h = σ𝒟²` is `a`-harmonic |
| `theorem_1_5_b_step_3_stationary` | Step 3: `(a, h)` is jointly stationary |
| `theorem_1_5_b_step_3_nonconst` | Step 3: `h` is not constant |
| `theorem_1_5_b_le_one` | **Theorem 1.5(b)**: the example with `0 < a ≤ 1` |
| `theorem_1_5_b_step_4_phi` | Step 4: `φ` is strictly increasing with values in `(-1/2, 1/2)` |
| `theorem_1_5_b_step_4` | Step 4: `ã > \|J\| ≥ 1` and `h̃` is `ã`-harmonic |
| `theorem_1_5_b_step_4_stationary` | Step 4: `(ã, h̃)` is jointly stationary and `h̃` is bounded and not constant |
| `theorem_1_5_b_one_le` | **Theorem 1.5(b)**: the example with `a ≥ 1` |
-/

noncomputable section

open MeasureTheory

namespace StationaryHarmonic.Elliptic

open StationaryHarmonic.Homogenization Sharp

/-- **Theorem 1.5(b), Step 1** (monotonicity). "An arrow that leaves a block stays in
its row of blocks if the row label of the block is larger, and in its column of blocks otherwise. So
the larger of the two labels of a block does not decrease along arrows." -/
theorem theorem_1_5_b_step_1_mono (L : Labels) (x : Pt 2) :
    bmax L (blk x) ≤ bmax L (blk (par (patOf L) x)) :=
  bmax_par L x

/-- **Theorem 1.5(b), Step 1.** "We prove that, almost surely, `𝒟(x) < ∞` for every site `x`.
[...] Almost surely, some rows of blocks above and below `x`, and some columns to its left and
right, have labels larger than `m`, and these enclose all the descendants of `x`" (the second
Borel–Cantelli lemma). -/
theorem theorem_1_5_b_step_1 : ∀ᵐ L ∂PL, ∀ x, (desc (patOf L) x).Finite :=
  ae_desc_finite

/-- **Theorem 1.5(b), Step 2** (signs). "Checking neighboring blocks shows that two neighbors
have the same sign exactly when one of them is the parent of the other." This holds for every
assignment of the two patterns to the blocks. -/
theorem theorem_1_5_b_step_2_signs (pat : Pt 2 → Bool) {x y : Pt 2} (hy : y ∈ nbrs x) :
    sgn pat x = sgn pat y ↔ par pat x = y ∨ par pat y = x :=
  sgn_eq_iff pat hy

/-- **Theorem 1.5(b), Step 2** (no cycles). "Hence the arrows along a path all point east or
north, or all point west or south, so there are no cycles": `σ` is constant along arrows and
`σ(x)(x₁ + x₂)` increases by one along each arrow, so `p^k(x) ≠ x` for `k ≥ 1`. -/
theorem theorem_1_5_b_step_2_acyclic (pat : Pt 2 → Bool) (x : Pt 2) {k : ℕ} (hk : 1 ≤ k) :
    (par pat)^[k] x ≠ x := by
  intro h
  have := pot_iter pat x k
  rw [h] at this
  omega

/-- **Theorem 1.5(b), Step 2** (descendant counts). "Since
`𝒟(x) = 1 + Σ_{p(y)=x} 𝒟(y)`, we have `𝒟(p(x)) ≥ 𝒟(x) + 1`." -/
theorem theorem_1_5_b_step_2_count (pat : Pt 2 → Bool) (hfin : ∀ y, (desc pat y).Finite)
    (x : Pt 2) :
    N pat x = 1 + ∑ y ∈ children pat x, N pat y ∧ N pat x + 1 ≤ N pat (par pat x) :=
  ⟨N_eq pat hfin x, N_lt_par pat hfin x⟩

/-- **Theorem 1.5(b), Step 2** (bounds). The conductances
`a(x, p(x)) = (2𝒟(x) + 1)/(𝒟(p(x))² - 𝒟(x)²)` and `a(x, y) = 1/(𝒟(x)² + 𝒟(y)²)` if `σ(x) ≠ σ(y)`
satisfy `0 < a ≤ 1`. -/
theorem theorem_1_5_b_step_2_bounds (pat : Pt 2 → Bool) (hfin : ∀ y, (desc pat y).Finite)
    (x y : Pt 2) : 0 < edgeA pat x y ∧ edgeA pat x y ≤ 1 :=
  edgeA_mem pat hfin x y

/-- **Theorem 1.5(b), Step 2** (the other sign). A site `x` with `k` children has `3 - k`
neighbours `y` with `σ(y) ≠ σ(x)` (the term `3 - k` of the paper's display). -/
theorem theorem_1_5_b_step_2_opp (pat : Pt 2 → Bool) (x : Pt 2) :
    ((nbrs x).filter fun y => sgn pat y ≠ sgn pat x).card = 3 - (children pat x).card :=
  card_opp pat x

/-- **Theorem 1.5(b), Step 2.** "We prove that `h := σ𝒟²` is `a`-harmonic for some conductances
`0 < a ≤ 1`": `σ(x) Σ_{|y-x|=1} J(x, y) = 2𝒟(x) + 1 - Σ_{p(y)=x} (2𝒟(y) + 1) - (3 - k) = 0`. -/
theorem theorem_1_5_b_step_2 (pat : Pt 2 → Bool) (hfin : ∀ y, (desc pat y).Finite) :
    CHarmonic (cond pat) (hgt pat) :=
  harmonic pat hfin

/-- **Theorem 1.5(b), Step 3** (stationarity). "Translations by `2ℤ²` preserve the law of the
labels, so translating `a` and `h` by a uniform element of `{0,1}²`, independent of the labels,
makes `(a, h)` jointly stationary." -/
theorem theorem_1_5_b_step_3_stationary (z : Pt 2) :
    P.map (fun ω => (shiftC z (cF ω), shiftF z (hF ω))) = P.map (fun ω => (cF ω, hF ω)) :=
  stationary z

/-- **Theorem 1.5(b), Step 3** (nonconstancy). "Since every block contains sites of both signs,
`h` is not constant." -/
theorem theorem_1_5_b_step_3_nonconst : ∀ᵐ ω ∂P, ∃ x, hF ω x ≠ hF ω 0 := by
  filter_upwards [ae_desc_finite_P] with ω hω
  exact nonconst ω hω

/-- **Theorem 1.5(b)**, the first example. There are random conductances `0 < a ≤ 1` and a random
function `h` on `ℤ²` such that `(a, h)` is jointly stationary and `h` is almost surely `a`-harmonic
and not constant. -/
theorem theorem_1_5_b_le_one :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (c : Ω → Pt 2 → Fin 2 → ℝ) (h : Ω → Pt 2 → ℝ),
      (∀ x j, Measurable fun ω => c ω x j) ∧ (∀ x, Measurable fun ω => h ω x) ∧
      (∀ z : Pt 2, P.map (fun ω => (shiftC z (c ω), shiftF z (h ω))) =
        P.map (fun ω => (c ω, h ω))) ∧
      (∀ ω x j, 0 < c ω x j ∧ c ω x j ≤ 1) ∧ (∀ᵐ ω ∂P, CHarmonic (c ω) (h ω)) ∧
      ∀ᵐ ω ∂P, ∃ x, h ω x ≠ h ω 0 := by
  refine ⟨Ωs, inferInstance, Sharp.P, inferInstance, cF, hF, measurable_cF, measurable_hF,
    theorem_1_5_b_step_3_stationary, cF_mem, ?_, theorem_1_5_b_step_3_nonconst⟩
  filter_upwards [ae_desc_finite_P] with ω hω
  exact harmonic_F ω hω

/-- **Theorem 1.5(b), Step 2** (the current). The current `J(x, y) := a(x, y)(h(y) - h(x))` from
`x` to a neighbour `y` is `σ(x)(2𝒟(x) + 1)` if `y = p(x)`, `-σ(x)(2𝒟(y) + 1)` if `p(y) = x`, and
`-σ(x)` if `σ(y) ≠ σ(x)`; in absolute value, `2𝒟(x) + 1` on the edge to the parent and `1` on the
edges to neighbours of the other sign, so `|J| ≥ 1` ("By Step 2, `|J| ≥ 1`", Step 4). -/
theorem theorem_1_5_b_step_2_current (pat : Pt 2 → Bool) (hfin : ∀ y, (desc pat y).Finite) :
    (∀ x, |curr pat x (par pat x)| = 2 * (N pat x : ℝ) + 1) ∧
      (∀ x y, y ∈ nbrs x → par pat x ≠ y → par pat y ≠ x → |curr pat x y| = 1) ∧
      ∀ x y, y ∈ nbrs x → 1 ≤ |curr pat x y| := by
  refine ⟨fun x => ?_, fun x y hy h1 h2 => ?_, fun x y hy => one_le_abs_curr pat hfin hy⟩
  · rw [abs_curr pat hfin (par_mem_nbrs pat x), if_pos rfl]
  · rw [abs_curr pat hfin hy, if_neg h1, if_neg h2]

/-- **Theorem 1.5(b), Step 4** (the function `φ`). "The function
`φ(r) := r/(1 + 2|r|)` is strictly increasing with values in `(-1/2, 1/2)`." -/
theorem theorem_1_5_b_step_4_phi : StrictMono phi ∧ ∀ r, |phi r| < 1 / 2 :=
  ⟨phi_strictMono, abs_phi_lt⟩

/-- **Theorem 1.5(b), Step 4.** "Let `h̃ := φ ∘ h`, and let `ã(x, y) := J(x, y)/(h̃(y) - h̃(x))`.
Since `φ` is increasing and `|h̃(y) - h̃(x)| < 1`, we have `ã > |J| ≥ 1`. Moreover,
`Σ_{|y-x|=1} ã(x, y)(h̃(y) - h̃(x)) = Σ_{|y-x|=1} J(x, y) = 0`, so `h̃` is `ã`-harmonic." -/
theorem theorem_1_5_b_step_4 (pat : Pt 2 → Bool) (hfin : ∀ y, (desc pat y).Finite) :
    (∀ x y, y ∈ nbrs x → 1 ≤ |curr pat x y| ∧ |curr pat x y| < edgeA2 pat x y) ∧
      (∀ x y, y ∈ nbrs x → edgeA2 pat x y * (hgt2 pat y - hgt2 pat x) = curr pat x y) ∧
      CHarmonic (cond2 pat) (hgt2 pat) :=
  ⟨fun _ _ hy => ⟨one_le_abs_curr pat hfin hy, edgeA2_gt pat hfin hy⟩,
    fun _ _ hy => edgeA2_mul pat hfin hy, harmonic2 pat hfin⟩

/-- **Theorem 1.5(b), Step 4** (conclusion). "The pair `(ã, h̃)` is jointly
stationary, and `h̃` is bounded and not constant." -/
theorem theorem_1_5_b_step_4_stationary :
    (∀ z : Pt 2, P.map (fun ω => (shiftC z (cF2 ω), shiftF z (hF2 ω))) =
      P.map (fun ω => (cF2 ω, hF2 ω))) ∧
      (∀ ω x, |hF2 ω x| < 1 / 2) ∧ ∀ᵐ ω ∂P, ∃ x, hF2 ω x ≠ hF2 ω 0 := by
  refine ⟨stationary2, abs_hF2_lt, ?_⟩
  filter_upwards [ae_desc_finite_P] with ω hω
  exact nonconst2 ω hω

/-- **Theorem 1.5(b)**, the second example (Step 4). There are random conductances `a ≥ 1` and a
random function `h` on `ℤ²` such that `(a, h)` is jointly stationary and `h` is almost surely
`a`-harmonic and not constant; moreover `|h| < 1/2`. -/
theorem theorem_1_5_b_one_le :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (c : Ω → Pt 2 → Fin 2 → ℝ) (h : Ω → Pt 2 → ℝ),
      (∀ x j, Measurable fun ω => c ω x j) ∧ (∀ x, Measurable fun ω => h ω x) ∧
      (∀ z : Pt 2, P.map (fun ω => (shiftC z (c ω), shiftF z (h ω))) =
        P.map (fun ω => (c ω, h ω))) ∧
      (∀ ω x j, 1 ≤ c ω x j) ∧ (∀ ω x, |h ω x| < 1 / 2) ∧
      (∀ᵐ ω ∂P, CHarmonic (c ω) (h ω)) ∧ ∀ᵐ ω ∂P, ∃ x, h ω x ≠ h ω 0 := by
  obtain ⟨hstat, hbd, hnc⟩ := theorem_1_5_b_step_4_stationary
  refine ⟨Ωs, inferInstance, Sharp.P, inferInstance, cF2, hF2, measurable_cF2, measurable_hF2,
    hstat, one_le_cF2, hbd, ?_, hnc⟩
  filter_upwards [ae_desc_finite_P] with ω hω
  exact harmonic_F2 ω hω

end StationaryHarmonic.Elliptic
