import StationaryHarmonic.LSA.Defs
import StationaryHarmonic.LSA.Remez
import StationaryHarmonic.Mask

/-!
# A polynomial vanishing where the function is large

The numbers in this file (Section 4, Lemma 2.2) are those of the text this proof was first written from, not of the paper.

Section 4, Steps 2 and 3. Polynomials are `MvPolynomial (Fin d) ℝ`, evaluated at the
real point `(x_i)` of a lattice point `x`.

* `isPolyDeg_eval` (Step 2): a polynomial of degree at most `k` in each variable has total degree at
  most `dk`, in the sense of `IsPolyDeg`; this is the input of Lemma 2.2 for `F²`. The proof expands
  `F` into monomials (`StationaryHarmonic.Mask.isPolyDeg_monomial`).
* `exists_vanishing_poly` (Step 2): the polynomials of degree at most `k` in each variable form a
  space of dimension `(k + 1)^d > |E|` (`Mask.exists_coeff`), so a nonzero `F` in it vanishes on
  `E`. It is normalized so that the maximum of `|F|` on the compact cube `[-3N, 3N]^d ⊂ ℝ^d` is `1`;
  this maximum is positive because `F` does not vanish on a grid of `k + 1` points per coordinate
  in the cube (`MvPolynomial.eq_zero_of_eval_zero_at_prod_finset`).
* `few_small_values` (Step 3): with `Λ = 2 (24N/k)^k`, if `g` has degree at most `k` and
  `H = max_I |g| > 0` for `I = [-3N, 3N]`, then fewer than `2k` integers `ξ ∈ I` satisfy
  `|g(ξ)| ≤ Λ⁻¹ H`, since otherwise the discrete Remez inequality (BLMS, Corollary 2.2:
  `remez_discrete`, with `ℓ = k` and `|I| = 6N`) would give `H ≤ H / 2`.
* `few_small_sites` (Step 3): starting from a point of `[-3N, 3N]^d` at which `|F| = 1`, replace
  its coordinates one at a time by integers in `[-q, q]`. The restriction of `F` to the line
  through the current point has maximum modulus on `I` at least the current value, so by
  `few_small_values` at least `n - 2k` of the `n = 2q + 1` choices multiply `|F|` by more than
  `Λ⁻¹`. Distinct choices give distinct sites, so at least `(n - 2k)^d` sites of `Q_q` satisfy
  `|F| > Λ^{-d}`, and the others number at most `n^d - (n - 2k)^d ≤ 2dk n^{d-1}`
  (`Mask.pow_le_pow_add`).
-/

noncomputable section

open MvPolynomial

namespace StationaryHarmonic.LSA

variable {d : ℕ}

/-- A polynomial of degree at most `k` in each variable is, on `ℤ^d`, a polynomial function of
total degree at most `dk` (in the sense of `IsPolyDeg`). -/
theorem isPolyDeg_eval {k : ℕ} (F : MvPolynomial (Fin d) ℝ) (hF : ∀ i, F.degreeOf i ≤ k) :
    IsPolyDeg (d * k) (fun x : Pt d => eval (fun i => (x i : ℝ)) F) := by
  have h : (fun x : Pt d => eval (fun i => (x i : ℝ)) F) =
      fun x => ∑ m ∈ F.support, F.coeff m * ∏ i, ((x i : ℤ) : ℝ) ^ m i := by
    funext x; exact eval_eq' _ F
  rw [h]
  refine Mask.isPolyDeg_sum _ fun m hm => Mask.isPolyDeg_const_mul _ ?_
  refine IsPolyDeg.mono (Mask.isPolyDeg_monomial fun i => m i) ?_
  calc ∑ i, m i ≤ ∑ _i : Fin d, k :=
        Finset.sum_le_sum fun i _ => (monomial_le_degreeOf i hm).trans (hF i)
    _ = d * k := by simp

/-- The polynomial `Σ_e c_e x^e` of `StationaryHarmonic.Mask.exists_coeff`, as an `MvPolynomial`. -/
private theorem exists_mvPoly_of_coeff {k : ℕ} (c : (Fin d → Fin (k + 1)) → ℝ) (hc : c ≠ 0) :
    ∃ P : MvPolynomial (Fin d) ℝ, (∀ i, P.degreeOf i ≤ k) ∧
      (∀ x : Pt d, eval (fun i => (x i : ℝ)) P = Mask.poly c x) ∧ P ≠ 0 := by
  classical
  obtain ⟨e₀, he₀⟩ := Function.ne_iff.1 hc
  let toF : (Fin d → Fin (k + 1)) → (Fin d →₀ ℕ) :=
    fun e => Finsupp.equivFunOnFinite.symm (fun i => (e i : ℕ))
  have htoF : Function.Injective toF := by
    intro e e' h
    have h' := congrArg Finsupp.equivFunOnFinite h
    simp only [toF, Equiv.apply_symm_apply] at h'
    funext i
    exact Fin.ext (congr_fun h' i)
  let P : MvPolynomial (Fin d) ℝ := ∑ e, MvPolynomial.monomial (toF e) (c e)
  have hcoeff : ∀ m, P.coeff m = ∑ e, if toF e = m then c e else 0 := by
    intro m
    simp only [P, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  have hcoeff₀ : P.coeff (toF e₀) = c e₀ := by
    rw [hcoeff, Finset.sum_eq_single e₀]
    · simp
    · intro b _ hb; simp [htoF.ne hb]
    · simp
  refine ⟨P, fun i => ?_, fun x => ?_, fun hP => he₀ ?_⟩
  · refine MvPolynomial.degreeOf_le_iff.2 fun m hm => ?_
    rw [MvPolynomial.mem_support_iff, hcoeff] at hm
    obtain ⟨e, _, he⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
    have hem : toF e = m := by by_contra h; simp [h] at he
    rw [← hem]
    simpa [toF] using Nat.lt_succ_iff.1 (e i).isLt
  · simp only [P, map_sum, MvPolynomial.eval_monomial, Mask.poly, Mask.mono]
    apply Finset.sum_congr rfl
    intro e _
    rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
    simp [toF]
  · rw [← hcoeff₀, hP, MvPolynomial.coeff_zero]; rfl

/-- Section 4, Step 2: a nonzero polynomial of degree at most `k` in each variable vanishing on `E`,
normalized so that the maximum of `|F|` on `[-3N, 3N]^d` is `1`. -/
theorem exists_vanishing_poly (N k : ℕ) (hN : 1 ≤ N) (E : Finset (Pt d))
    (hE : E.card < (k + 1) ^ d) :
    ∃ F : MvPolynomial (Fin d) ℝ, (∀ i, F.degreeOf i ≤ k) ∧
      (∀ x ∈ E, eval (fun i => (x i : ℝ)) F = 0) ∧
      (∀ y ∈ Set.pi Set.univ (fun _ : Fin d => Set.Icc (-(3 * N : ℝ)) (3 * N)), |eval y F| ≤ 1) ∧
      ∃ y ∈ Set.pi Set.univ (fun _ : Fin d => Set.Icc (-(3 * N : ℝ)) (3 * N)), |eval y F| = 1 := by
  classical
  obtain ⟨c, hc0, hcE⟩ := Mask.exists_coeff E hE
  obtain ⟨P, hPdeg, hPeval, hP0⟩ := exists_mvPoly_of_coeff c hc0
  set K := Set.pi Set.univ (fun _ : Fin d => Set.Icc (-(3 * N : ℝ)) (3 * N)) with hKdef
  have hN3 : (1 : ℝ) ≤ 3 * N := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  have hKne : K.Nonempty :=
    ⟨0, fun i _ => ⟨by rw [Pi.zero_apply]; linarith, by rw [Pi.zero_apply]; linarith⟩⟩
  -- `P` does not vanish on the cube: it would vanish on a grid of `k + 1` points per coordinate.
  obtain ⟨y₀, hy₀K, hy₀⟩ : ∃ y ∈ K, eval y P ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hP0
    have hinj : Function.Injective fun j : ℕ => (j : ℝ) / (k + 1) := by
      intro a b h
      have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
      exact_mod_cast (div_left_inj' hk1).1 h
    apply eq_zero_of_eval_zero_at_prod_finset P
      (fun _ => (Finset.range (k + 1)).image fun j : ℕ => (j : ℝ) / (k + 1))
    · intro i
      rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
      exact Nat.lt_succ_of_le (hPdeg i)
    · intro x hx
      apply hall
      intro i _
      obtain ⟨j, hj, hjx⟩ := Finset.mem_image.1 (hx i)
      rw [← hjx]
      have hj' : (j : ℝ) < k + 1 := by exact_mod_cast Finset.mem_range.1 hj
      have hk1 : (0 : ℝ) < k + 1 := by positivity
      have h0 : (0 : ℝ) ≤ j / (k + 1) := by positivity
      have h1 : (j : ℝ) / (k + 1) ≤ 1 := (div_le_one hk1).2 hj'.le
      exact ⟨by linarith, by linarith⟩
  obtain ⟨y, hyK, hymax⟩ := hK.exists_isMaxOn hKne
    (continuous_abs.comp (MvPolynomial.continuous_eval P)).continuousOn
  have hymax' := isMaxOn_iff.1 hymax
  set M := |eval y P| with hMdef
  have hM : 0 < M := lt_of_lt_of_le (abs_pos.2 hy₀) (hymax' y₀ hy₀K)
  refine ⟨C M⁻¹ * P, fun i => (degreeOf_C_mul_le P i _).trans (hPdeg i), ?_, ?_, y, hyK, ?_⟩
  · intro x hx
    rw [map_mul, hPeval, hcE x hx, mul_zero]
  · intro z hz
    rw [map_mul, eval_C, abs_mul, abs_inv, abs_of_pos hM]
    exact (inv_mul_le_one₀ hM).2 (hymax' z hz)
  · rw [map_mul, eval_C, abs_mul, abs_inv, abs_of_pos hM, ← hMdef]
    exact inv_mul_cancel₀ hM.ne'

/-- Section 4, Step 3, one variable: with `Λ = 2 (24N/k)^k`, fewer than `2k` integers
`ξ ∈ [-3N, 3N]` satisfy `|g(ξ)| ≤ Λ⁻¹ max_{[-3N, 3N]} |g|`. -/
theorem few_small_values {N k : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k) (g : Polynomial ℝ) (hg : g.natDegree ≤ k) {H : ℝ}
    (hH : 0 < H) (hmax : ∀ t ∈ Set.Icc (-(3 * N : ℝ)) (3 * N), |g.eval t| ≤ H)
    (hatt : ∃ t ∈ Set.Icc (-(3 * N : ℝ)) (3 * N), |g.eval t| = H) :
    ((Finset.Icc (-(3 * N : ℤ)) (3 * N)).filter fun ξ : ℤ =>
      |g.eval (ξ : ℝ)| ≤ (2 * (24 * (N : ℝ) / k) ^ k)⁻¹ * H).card < 2 * k := by
  have _ := hmax  -- the bound `|g| ≤ H` on `I` is not needed, only that `H` is attained
  by_contra h
  push Not at h
  obtain ⟨T, hTs, hTc⟩ := Finset.exists_subset_card_eq h
  -- `2k` integers of `I = [-3N, 3N]` with `|g| ≤ Λ⁻¹ H`: the discrete Remez inequality, `ℓ = k`
  have hR := remez_discrete g hg hk (a := -(3 * N : ℝ)) (b := 3 * N)
    (M := (2 * (24 * (N : ℝ) / k) ^ k)⁻¹ * H) T (by rw [hTc]; ring)
    (fun t ht => by
      have := Finset.mem_Icc.1 (Finset.mem_filter.1 (hTs ht)).1
      exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩)
    (fun t ht => (Finset.mem_filter.1 (hTs ht)).2)
  obtain ⟨t, ht, hgt⟩ := hatt
  have hHle := hR t ht
  rw [hgt, show (4 * (3 * N - -(3 * N)) / k : ℝ) = 24 * N / k by ring] at hHle
  -- `(24N/k)^k Λ⁻¹ H ≤ H / 2`
  set X := (24 * (N : ℝ) / k) ^ k with hX
  have hX0 : 0 ≤ X := by positivity
  have hhalf : X * ((2 * X)⁻¹ * H) ≤ H / 2 := by
    rcases hX0.eq_or_lt with h0 | hpos
    · rw [← h0]; linarith
    · rw [← mul_assoc, mul_inv, ← mul_assoc, mul_comm X, mul_assoc 2⁻¹, mul_inv_cancel₀ hpos.ne']
      linarith
  linarith

/-! ### Restriction to a line and the coordinate-by-coordinate count -/

/-- The restriction `t ↦ F(z + (t - z_{i₀}) e_{i₀})` of `F` to the line through `z` in direction
`i₀`, as a polynomial in one variable. -/
private def lineRestr (F : MvPolynomial (Fin d) ℝ) (z : Fin d → ℝ) (i₀ : Fin d) : Polynomial ℝ :=
  ∑ m ∈ F.support, Polynomial.C (F.coeff m * ∏ i ∈ Finset.univ.erase i₀, z i ^ m i) *
    Polynomial.X ^ (m i₀)

private theorem lineRestr_natDegree {k : ℕ} (F : MvPolynomial (Fin d) ℝ)
    (hF : ∀ i, F.degreeOf i ≤ k) (z : Fin d → ℝ) (i₀ : Fin d) :
    (lineRestr F z i₀).natDegree ≤ k := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ((monomial_le_degreeOf i₀ hm).trans (hF i₀))

private theorem lineRestr_eval (F : MvPolynomial (Fin d) ℝ) (z : Fin d → ℝ) (i₀ : Fin d) (t : ℝ) :
    (lineRestr F z i₀).eval t = eval (Function.update z i₀ t) F := by
  classical
  rw [eval_eq']
  simp only [lineRestr, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  apply Finset.sum_congr rfl
  intro m _
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), Function.update_self]
  have hp : ∏ i ∈ Finset.univ.erase i₀, Function.update z i₀ t i ^ m i =
      ∏ i ∈ Finset.univ.erase i₀, z i ^ m i :=
    Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [hp]
  ring

/-- The current point of the replacement: the coordinates below `s` are those of the lattice
point `x`, the others those of the starting point `y`. -/
private def curPt (y : Fin d → ℝ) (s : ℕ) (x : Pt d) : Fin d → ℝ :=
  fun i => if (i : ℕ) < s then (x i : ℝ) else y i

/-- Lattice points whose coordinates below `s` lie in `[-q, q]` and whose other coordinates
vanish (they record the replaced coordinates). -/
private def Good (q s : ℕ) (x : Pt d) : Prop :=
  (∀ i : Fin d, (i : ℕ) < s → x i ∈ Finset.Icc (-(q : ℤ)) q) ∧ (∀ i : Fin d, s ≤ (i : ℕ) → x i = 0)

/-- One replacement: if `|F| ≥ θ > 0` at the current points of `G`, then replacing coordinate `s`
by an integer of `[-q, q]` gives at least `(n - 2k) |G|` sites with `|F| > Λ⁻¹ θ`. -/
private theorem step {N k q : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k) (hq : q ≤ 3 * N) (F : MvPolynomial (Fin d) ℝ)
    (hF : ∀ i, F.degreeOf i ≤ k) (y : Fin d → ℝ)
    (hy : y ∈ Set.pi Set.univ (fun _ : Fin d => Set.Icc (-(3 * N : ℝ)) (3 * N)))
    (s : ℕ) (hs : s < d) (G : Finset (Pt d)) (θ : ℝ) (hθ : 0 < θ)
    (hG : ∀ x ∈ G, Good q s x ∧ θ ≤ |eval (curPt y s x) F|) :
    ∃ G' : Finset (Pt d), (2 * q + 1 - 2 * k) * G.card ≤ G'.card ∧
      ∀ x ∈ G', Good q (s + 1) x ∧
        (2 * (24 * (N : ℝ) / k) ^ k)⁻¹ * θ < |eval (curPt y (s + 1) x) F| := by
  classical
  set L : ℝ := (2 * (24 * (N : ℝ) / k) ^ k)⁻¹ with hL
  have hL0 : 0 ≤ L := by positivity
  let i₀ : Fin d := ⟨s, hs⟩
  have hcur : ∀ (x : Pt d) (t : ℤ),
      curPt y (s + 1) (Function.update x i₀ t) = Function.update (curPt y s x) i₀ (t : ℝ) := by
    intro x t
    funext i
    by_cases hi : i = i₀
    · subst hi; simp [curPt, i₀]
    · have hi' : (i : ℕ) ≠ s := fun h => hi (Fin.ext h)
      rw [Function.update_of_ne hi, curPt, curPt, Function.update_of_ne hi]
      by_cases h : (i : ℕ) < s
      · rw [if_pos (by omega), if_pos h]
      · rw [if_neg (by omega), if_neg h]
  have hcur0 : ∀ x : Pt d, Function.update (curPt y s x) i₀ (y i₀) = curPt y s x := by
    intro x
    rw [Function.update_eq_iff]
    refine ⟨by simp [curPt, i₀], fun _ _ => rfl⟩
  let good : Pt d → Finset ℤ := fun x =>
    (Finset.Icc (-(q : ℤ)) q).filter
      (fun t => L * θ < |eval (curPt y (s + 1) (Function.update x i₀ t)) F|)
  refine ⟨(G.sigma good).image (fun p => Function.update p.1 i₀ p.2), ?_, ?_⟩
  · rw [Finset.card_image_of_injOn, Finset.card_sigma]
    · calc (2 * q + 1 - 2 * k) * G.card = ∑ _x ∈ G, (2 * q + 1 - 2 * k) := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ x ∈ G, (good x).card := by
            apply Finset.sum_le_sum
            intro x hx
            -- the line restriction `g` and its maximum modulus `H` on `I = [-3N, 3N]`
            set g := lineRestr F (curPt y s x) i₀ with hg
            obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn
              (Set.nonempty_Icc.2 (by
                have : (0 : ℝ) ≤ N := by positivity
                linarith : -(3 * N : ℝ) ≤ 3 * N))
              (continuous_abs.comp g.continuous).continuousOn
            have hmax' := isMaxOn_iff.1 hmax
            set H := |g.eval t₀| with hH
            have hθH : θ ≤ H := by
              have h1 : |g.eval (y i₀)| ≤ H := hmax' (y i₀) (hy i₀ (Set.mem_univ _))
              have h2 : |g.eval (y i₀)| = |eval (curPt y s x) F| := by
                rw [hg, lineRestr_eval, hcur0]
              rw [h2] at h1
              exact (hG x hx).2.trans h1
            have hbad := few_small_values hN hk g (lineRestr_natDegree F hF _ _) (H := H)
              (hθ.trans_le hθH) (fun t ht => hmax' t ht) ⟨t₀, ht₀, rfl⟩
            rw [← hL] at hbad
            have hsub : (Finset.Icc (-(q : ℤ)) q).filter
                (fun t => ¬ L * θ < |eval (curPt y (s + 1) (Function.update x i₀ t)) F|) ⊆
                (Finset.Icc (-(3 * N : ℤ)) (3 * N)).filter
                  (fun ξ : ℤ => |g.eval (ξ : ℝ)| ≤ L * H) := by
              intro t ht
              rw [Finset.mem_filter] at ht ⊢
              obtain ⟨ht1, ht2⟩ := ht
              refine ⟨?_, ?_⟩
              · rw [Finset.mem_Icc] at ht1 ⊢; constructor <;> omega
              · rw [hg, lineRestr_eval, ← hcur]
                push Not at ht2
                exact ht2.trans (mul_le_mul_of_nonneg_left hθH hL0)
            have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.Icc (-(q : ℤ)) q)
              (fun t => L * θ < |eval (curPt y (s + 1) (Function.update x i₀ t)) F|)
            have hle := Finset.card_le_card hsub
            rw [Int.card_Icc] at hsplit
            simp only [good]
            omega
    · intro p hp p' hp' h
      simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe] at hp hp'
      have h2 : p.2 = p'.2 := by
        have := congr_fun h i₀
        simpa using this
      have h1 : p.1 = p'.1 := by
        funext i
        by_cases hi : i = i₀
        · subst hi
          rw [(hG p.1 hp.1).1.2 _ le_rfl, (hG p'.1 hp'.1).1.2 _ le_rfl]
        · have := congr_fun h i
          simpa [Function.update_of_ne hi] using this
      exact Sigma.ext h1 (heq_of_eq h2)
  · intro z hz
    obtain ⟨⟨x, t⟩, hp, rfl⟩ := Finset.mem_image.1 hz
    rw [Finset.mem_sigma] at hp
    obtain ⟨hx, ht⟩ := hp
    simp only [good, Finset.mem_filter] at ht
    refine ⟨⟨?_, ?_⟩, ht.2⟩
    · intro i hi
      by_cases h : i = i₀
      · subst h; simpa using ht.1
      · rw [Function.update_of_ne h]
        apply (hG x hx).1.1 i
        have : (i : ℕ) ≠ s := fun h' => h (Fin.ext h')
        omega
    · intro i hi
      have h : i ≠ i₀ := fun h' => by subst h'; simp [i₀] at hi
      rw [Function.update_of_ne h]
      exact (hG x hx).1.2 i (by omega)

/-- Section 4, Step 3: with `Λ = 2 (24N/k)^k`, `q ≤ 3N` and `n = 2q + 1 > 2k`, at most
`2dk n^{d-1}` sites of `Q_q` satisfy `|F| ≤ Λ^{-d}`. -/
theorem few_small_sites (hd : 0 < d) {N k q : ℕ} (hk : 1 ≤ k) (hq : q ≤ 3 * N)
    (hn : 2 * k < 2 * q + 1) (F : MvPolynomial (Fin d) ℝ) (hF : ∀ i, F.degreeOf i ≤ k)
    (hmax : ∀ y ∈ Set.pi Set.univ (fun _ : Fin d => Set.Icc (-(3 * N : ℝ)) (3 * N)), |eval y F| ≤ 1)
    (hatt : ∃ y ∈ Set.pi Set.univ (fun _ : Fin d => Set.Icc (-(3 * N : ℝ)) (3 * N)),
      |eval y F| = 1) :
    ((cube d q).filter fun x =>
      |eval (fun i => (x i : ℝ)) F| ≤ ((2 * (24 * (N : ℝ) / k) ^ k)⁻¹) ^ d).card ≤
        2 * d * k * (2 * q + 1) ^ (d - 1) := by
  classical
  have _ := hmax  -- only the starting point with `|F| = 1` is used
  obtain ⟨y, hy, hy1⟩ := hatt
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  set L : ℝ := (2 * (24 * (N : ℝ) / k) ^ k)⁻¹ with hL
  have hLpos : 0 < L := inv_pos.2 (mul_pos two_pos (pow_pos (by positivity) k))
  -- replacing the coordinates `0, …, s` gives `(n - 2k)^{s+1}` sites with `|F| > Λ^{-(s+1)}`
  have claim : ∀ s, s + 1 ≤ d → ∃ G : Finset (Pt d), (2 * q + 1 - 2 * k) ^ (s + 1) ≤ G.card ∧
      ∀ x ∈ G, Good q (s + 1) x ∧ L ^ (s + 1) < |eval (curPt y (s + 1) x) F| := by
    intro s
    induction s with
    | zero =>
      intro h1
      obtain ⟨G', h1', h2'⟩ := step (show 1 ≤ N by omega) hk hq F hF y hy 0 (by omega) {0} 1 one_pos (by
        intro x hx
        rw [Finset.mem_singleton] at hx
        subst hx
        refine ⟨⟨fun i hi => absurd hi (Nat.not_lt_zero _), fun i _ => rfl⟩, ?_⟩
        have : curPt y 0 (0 : Pt d) = y := by funext i; simp [curPt]
        rw [this, hy1])
      refine ⟨G', by simpa using h1', fun x hx => ?_⟩
      simpa [← hL] using h2' x hx
    | succ s ih =>
      intro h
      obtain ⟨G, hG1, hG2⟩ := ih (by omega)
      obtain ⟨G', h1', h2'⟩ := step (show 1 ≤ N by omega) hk hq F hF y hy (s + 1) (by omega) G (L ^ (s + 1))
        (pow_pos hLpos _) (fun x hx => ⟨(hG2 x hx).1, (hG2 x hx).2.le⟩)
      refine ⟨G', ?_, fun x hx => ⟨(h2' x hx).1, ?_⟩⟩
      · calc (2 * q + 1 - 2 * k) ^ (s + 1 + 1) =
              (2 * q + 1 - 2 * k) * (2 * q + 1 - 2 * k) ^ (s + 1) := by ring
          _ ≤ (2 * q + 1 - 2 * k) * G.card := Nat.mul_le_mul_left _ hG1
          _ ≤ G'.card := h1'
      · have := (h2' x hx).2
        rw [← hL] at this
        rw [pow_succ']; exact this
  obtain ⟨G, hG1, hG2⟩ := claim (d - 1) (by omega)
  rw [Nat.sub_add_cancel hd] at hG1 hG2
  have hfull : ∀ x : Pt d, curPt y d x = fun i => (x i : ℝ) := by
    intro x; funext i; simp [curPt, i.isLt]
  have hsub : G ⊆ (cube d q).filter
      (fun x => ¬ |eval (fun i => (x i : ℝ)) F| ≤ L ^ d) := by
    intro x hx
    rw [Finset.mem_filter, ← hfull]
    exact ⟨Fintype.mem_piFinset.2 fun i => (hG2 x hx).1.1 i i.isLt, not_le.2 (hG2 x hx).2⟩
  have hcube : (cube d q).card = (2 * q + 1) ^ d := by
    rw [cube, Fintype.card_piFinset, Finset.prod_const, Int.card_Icc, Finset.card_univ,
      Fintype.card_fin]
    congr 1
    omega
  have hsplit := Finset.card_filter_add_card_filter_not (s := cube d q)
    (fun x => |eval (fun i => (x i : ℝ)) F| ≤ L ^ d)
  have hG := Finset.card_le_card hsub
  -- `n^d - (n - 2k)^d ≤ 2dk n^{d-1}`
  have hpow : (2 * q + 1) ^ d ≤ (2 * q + 1 - 2 * k) ^ d + 2 * d * k * (2 * q + 1) ^ (d - 1) := by
    have := Mask.pow_le_pow_add (2 * q + 1 - 2 * k) (2 * k) (d - 1)
    rw [Nat.sub_add_cancel hd, Nat.sub_add_cancel (by omega : 2 * k ≤ 2 * q + 1)] at this
    calc (2 * q + 1) ^ d ≤ (2 * q + 1 - 2 * k) ^ d + d * (2 * k) * (2 * q + 1) ^ (d - 1) := this
      _ = (2 * q + 1 - 2 * k) ^ d + 2 * d * k * (2 * q + 1) ^ (d - 1) := by ring
  rw [hcube] at hsplit
  omega

end StationaryHarmonic.LSA
