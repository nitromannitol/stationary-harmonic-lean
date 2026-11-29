import StationaryHarmonic.PolyDeg

/-!
# The mask

Since `(k + 1)^d > |E|`, a nonzero polynomial `F` of degree at most `k` in each
variable vanishes on `E`; normalise `max_{Q_{2N}} |F| = 1`. Lagrange interpolation shows that a
univariate polynomial of degree at most `k` with outer-grid maximum `H > 0` has at most `k`
inner-grid values of modulus at most `H / A`, `A = 2 (8eN/k)^k`. Varying the coordinates of an
outer maximiser one at a time, at most `d k n^{d-1}` inner sites have `|F| ≤ A^{-d}`, `n = 2N + 1`.
-/

noncomputable section

open Finset

namespace StationaryHarmonic

namespace Mask

theorem factorial_le_prod_lt (l : ℤ) (S : Finset ℤ) (hS : ∀ m ∈ S, m < l) :
    ((S.card).factorial : ℝ) ≤ ∏ m ∈ S, |(l : ℝ) - m| := by
  induction S using Finset.induction_on_min with
  | empty => simp
  | insert a s has ih =>
    have ha : a ∉ s := fun h => lt_irrefl a (has a h)
    rw [card_insert_of_notMem ha, prod_insert ha, Nat.factorial_succ, Nat.cast_mul]
    have hal : a < l := hS a (mem_insert_self a s)
    have hsub : s ⊆ Ioo a l := fun x hx => mem_Ioo.2 ⟨has x hx, hS x (mem_insert_of_mem hx)⟩
    have hcard := card_le_card hsub
    rw [Int.card_Ioo] at hcard
    have h1 : ((s.card : ℕ) : ℤ) + 1 ≤ l - a := by omega
    have h2 : ((s.card + 1 : ℕ) : ℝ) ≤ |(l : ℝ) - a| := by
      rw [abs_of_pos (by exact_mod_cast sub_pos.2 hal)]
      exact_mod_cast h1
    exact mul_le_mul h2 (ih fun m hm => hS m (mem_insert_of_mem hm)) (by positivity)
      (abs_nonneg _)

theorem factorial_le_prod_gt (l : ℤ) (S : Finset ℤ) (hS : ∀ m ∈ S, l < m) :
    ((S.card).factorial : ℝ) ≤ ∏ m ∈ S, |(l : ℝ) - m| := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a s has ih =>
    have ha : a ∉ s := fun h => lt_irrefl a (has a h)
    rw [card_insert_of_notMem ha, prod_insert ha, Nat.factorial_succ, Nat.cast_mul]
    have hal : l < a := hS a (mem_insert_self a s)
    have hsub : s ⊆ Ioo l a := fun x hx => mem_Ioo.2 ⟨hS x (mem_insert_of_mem hx), has x hx⟩
    have hcard := card_le_card hsub
    rw [Int.card_Ioo] at hcard
    have h1 : ((s.card : ℕ) : ℤ) + 1 ≤ a - l := by omega
    have h2 : ((s.card + 1 : ℕ) : ℝ) ≤ |(l : ℝ) - a| := by
      rw [abs_sub_comm, abs_of_pos (by exact_mod_cast sub_pos.2 hal)]
      exact_mod_cast h1
    exact mul_le_mul h2 (ih fun m hm => hS m (mem_insert_of_mem hm)) (by positivity)
      (abs_nonneg _)

/-- `k! ≥ (k/e)^k` in the form used: `(6N)^k / k! ≤ (8eN/k)^k`. -/
theorem six_pow_div_factorial_le {N k : ℕ} (hk : 1 ≤ k) :
    (6 * (N : ℝ)) ^ k / (k.factorial : ℝ) ≤ (8 * Real.exp 1 * N / k) ^ k := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hfac : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hexp := Real.pow_div_factorial_le_exp _ (le_of_lt hkpos) k
  rw [← Real.exp_one_pow] at hexp
  -- (6N)^k / k! = (6N/k)^k * (k^k / k!)
  have h1 : (6 * (N : ℝ)) ^ k / (k.factorial : ℝ) = (6 * N / k) ^ k * ((k : ℝ) ^ k / k.factorial) := by
    rw [div_pow]; field_simp
  rw [h1]
  calc (6 * (N : ℝ) / k) ^ k * ((k : ℝ) ^ k / k.factorial)
      ≤ (6 * (N : ℝ) / k) ^ k * Real.exp 1 ^ k := by gcongr
    _ = (6 * Real.exp 1 * N / k) ^ k := by rw [← mul_pow]; ring
    _ ≤ (8 * Real.exp 1 * N / k) ^ k := by
        gcongr
        norm_num

/-- Lagrange bound: a polynomial of degree at most `k` bounded by `B` at `k + 1` integer nodes of
`[-N, N]` is bounded by `(A/2) B` on the integers of `[-2N, 2N]`. -/
theorem interp_bound {N k : ℕ} (hk : 1 ≤ k) (Q : Polynomial ℝ) (hQ : Q.natDegree ≤ k)
    (T : Finset ℤ) (hT : T.card = k + 1) (hTN : ∀ y ∈ T, y ∈ Icc (-(N : ℤ)) N) (B : ℝ)
    (hB : ∀ y ∈ T, |Q.eval (y : ℝ)| ≤ B) (w : ℤ)
    (hw : w ∈ Icc (-((2 * N : ℕ) : ℤ)) ((2 * N : ℕ) : ℤ)) :
    |Q.eval (w : ℝ)| ≤ maskConst N k / 2 * B := by
  classical
  set v : ℤ → ℝ := fun y => (y : ℝ) with hv
  have hinj : Set.InjOn v T := fun a _ b _ h => Int.cast_injective h
  have hdeg : Q.degree < T.card := by
    rw [hT]
    refine lt_of_le_of_lt Polynomial.degree_le_natDegree ?_
    exact_mod_cast Nat.lt_succ_of_le hQ
  have hTne : T.Nonempty := by rw [← card_pos, hT]; omega
  have hB0 : 0 ≤ B := by
    obtain ⟨y, hy⟩ := hTne
    exact (abs_nonneg _).trans (hB y hy)
  -- the rank of a node
  set a : ℤ → ℕ := fun l => ((T.erase l).filter (· < l)).card with ha
  have ha_le : ∀ l ∈ T, a l ≤ k := by
    intro l hl
    have := card_filter_le (T.erase l) (· < l)
    rw [card_erase_of_mem hl, hT] at this
    simpa [ha] using this
  have ha_inj : Set.InjOn a T := by
    have hlt : ∀ l ∈ T, ∀ l' ∈ T, l < l' → a l < a l' := by
      intro l hl l' hl' hll'
      apply card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨l, ?_, ?_⟩
        · simp [mem_filter, mem_erase, hl, hll', ne_of_lt hll']
        · simp [mem_filter]
      · intro m hm
        simp only [mem_filter, mem_erase] at hm ⊢
        exact ⟨⟨ne_of_lt (hm.2.trans hll'), hm.1.2⟩, hm.2.trans hll'⟩
    intro l hl l' hl' h
    rcases lt_trichotomy l l' with h' | h' | h'
    · exact absurd h (ne_of_lt (hlt l hl l' hl' h'))
    · exact h'
    · exact absurd h (ne_of_gt (hlt l' hl' l hl h'))
  -- bound on each Lagrange basis polynomial
  have key : ∀ l ∈ T, |∏ m ∈ T.erase l, ((l : ℝ) - m)⁻¹ * ((w : ℝ) - m)| ≤
      (3 * N : ℝ) ^ k * (k.choose (a l) : ℝ) / (k.factorial : ℝ) := by
    intro l hl
    rw [abs_prod]
    simp_rw [abs_mul, abs_inv]
    rw [prod_mul_distrib, prod_inv_distrib]
    have hcard : (T.erase l).card = k := by rw [card_erase_of_mem hl, hT]; rfl
    have hnum : ∏ m ∈ T.erase l, |(w : ℝ) - m| ≤ (3 * N : ℝ) ^ k := by
      rw [← hcard, ← prod_const]
      apply prod_le_prod (fun _ _ => abs_nonneg _)
      intro m hm
      have hm' := hTN m (mem_of_mem_erase hm)
      simp only [mem_Icc] at hm' hw
      push_cast at hw
      rw [abs_le]
      constructor
      · have : (-(3 * N : ℤ)) ≤ w - m := by omega
        exact_mod_cast this
      · have : w - m ≤ (3 * N : ℤ) := by omega
        exact_mod_cast this
    have hal := ha_le l hl
    have hsplit := card_filter_add_card_filter_not (s := T.erase l) (fun m => m < l)
    rw [hcard] at hsplit
    have hden : ((a l).factorial * (k - a l).factorial : ℝ) ≤ ∏ m ∈ T.erase l, |(l : ℝ) - m| := by
      rw [← prod_filter_mul_prod_filter_not (T.erase l) (· < l)]
      have hb : ((T.erase l).filter (fun m => ¬ m < l)).card = k - a l := by
        simp only [ha]; omega
      apply mul_le_mul
      · exact factorial_le_prod_lt l _ (fun m hm => (mem_filter.1 hm).2)
      · rw [← hb]
        apply factorial_le_prod_gt l _
        intro m hm
        rw [mem_filter, mem_erase] at hm
        exact lt_of_le_of_ne (not_lt.1 hm.2) (Ne.symm hm.1.1)
      · positivity
      · exact prod_nonneg fun _ _ => abs_nonneg _
    have hpos : (0 : ℝ) < (a l).factorial * (k - a l).factorial := by positivity
    have hchoose : (k.factorial : ℝ) = (k.choose (a l)) * (a l).factorial * (k - a l).factorial := by
      exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hal).symm
    have hcpos : (0 : ℝ) < k.choose (a l) := by exact_mod_cast Nat.choose_pos hal
    rw [hchoose]
    calc (∏ m ∈ T.erase l, |(l : ℝ) - m|)⁻¹ * ∏ m ∈ T.erase l, |(w : ℝ) - m|
        ≤ ((a l).factorial * (k - a l).factorial : ℝ)⁻¹ * (3 * N : ℝ) ^ k := by
          apply mul_le_mul (inv_anti₀ hpos hden) hnum (prod_nonneg fun _ _ => abs_nonneg _)
          positivity
      _ = (3 * N : ℝ) ^ k * (k.choose (a l) : ℝ) /
            ((k.choose (a l)) * (a l).factorial * (k - a l).factorial) := by
          field_simp
  -- the interpolation formula
  have hQeq := Lagrange.eq_interpolate hinj hdeg
  rw [hQeq, Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Lagrange.basis, Polynomial.eval_prod,
    Lagrange.basisDivisor, Polynomial.eval_X, Polynomial.eval_sub, hv]
  calc |∑ l ∈ T, Q.eval (l : ℝ) * ∏ m ∈ T.erase l, ((l : ℝ) - m)⁻¹ * ((w : ℝ) - m)|
      ≤ ∑ l ∈ T, |Q.eval (l : ℝ) * ∏ m ∈ T.erase l, ((l : ℝ) - m)⁻¹ * ((w : ℝ) - m)| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ l ∈ T, B * ((3 * N : ℝ) ^ k * (k.choose (a l) : ℝ) / (k.factorial : ℝ)) := by
        apply sum_le_sum
        intro l hl
        rw [abs_mul]
        exact mul_le_mul (hB l hl) (key l hl) (abs_nonneg _) hB0
    _ = B * (3 * N : ℝ) ^ k / (k.factorial : ℝ) * ∑ l ∈ T, (k.choose (a l) : ℝ) := by
        rw [mul_sum]; apply sum_congr rfl; intro l _; ring
    _ ≤ B * (3 * N : ℝ) ^ k / (k.factorial : ℝ) * 2 ^ k := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [← sum_image (f := fun j => (k.choose j : ℝ)) ha_inj]
        calc ∑ j ∈ T.image a, (k.choose j : ℝ) ≤ ∑ j ∈ range (k + 1), (k.choose j : ℝ) := by
              apply sum_le_sum_of_subset_of_nonneg
              · intro j hj
                obtain ⟨l, hl, rfl⟩ := mem_image.1 hj
                exact mem_range.2 (Nat.lt_succ_of_le (ha_le l hl))
              · intro _ _ _; positivity
          _ = 2 ^ k := by exact_mod_cast Nat.sum_range_choose k
    _ = B * ((6 * (N : ℝ)) ^ k / (k.factorial : ℝ)) := by
        rw [show (6 * (N : ℝ)) ^ k = (3 * N) ^ k * 2 ^ k by rw [← mul_pow]; ring]; ring
    _ ≤ B * (8 * Real.exp 1 * N / k) ^ k := mul_le_mul_of_nonneg_left (six_pow_div_factorial_le hk) hB0
    _ = maskConst N k / 2 * B := by unfold maskConst; ring


variable {d : ℕ}

theorem isPolyDeg_const (D : ℕ) (c : ℝ) : IsPolyDeg D (fun _ : Pt d => c) :=
  IsPolyDeg.mono (D := 0) (fun _ _ => rfl) (Nat.zero_le D)

theorem isPolyDeg_add {D : ℕ} {F G : Pt d → ℝ} (hF : IsPolyDeg D F) (hG : IsPolyDeg D G) :
    IsPolyDeg D (fun x => F x + G x) := by
  induction D generalizing F G with
  | zero =>
    intro x y
    simp only [IsPolyDeg] at hF hG
    show F x + G x = F y + G y
    rw [hF x y, hG x y]
  | succ D ih =>
    intro b
    have := ih (hF b) (hG b)
    convert this using 2
    ring

theorem isPolyDeg_sum {D : ℕ} {ι : Type*} (s : Finset ι) {F : ι → Pt d → ℝ}
    (hF : ∀ i ∈ s, IsPolyDeg D (F i)) : IsPolyDeg D (fun x => ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPolyDeg_const D 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact isPolyDeg_add (hF a (mem_insert_self a s))
      (ih fun i hi => hF i (mem_insert_of_mem hi))

theorem isPolyDeg_const_mul {D : ℕ} (c : ℝ) {F : Pt d → ℝ} (hF : IsPolyDeg D F) :
    IsPolyDeg D (fun x => c * F x) := by
  have := IsPolyDeg.mul (isPolyDeg_const 0 c) hF
  rw [zero_add] at this
  exact this

theorem isPolyDeg_coord (i : Fin d) : IsPolyDeg 1 (fun x : Pt d => ((x i : ℤ) : ℝ)) := by
  intro b x y
  simp

theorem isPolyDeg_coord_pow (i : Fin d) (n : ℕ) :
    IsPolyDeg n (fun x : Pt d => ((x i : ℤ) : ℝ) ^ n) := by
  induction n with
  | zero => simpa using isPolyDeg_const 0 (1 : ℝ)
  | succ n ih =>
    have := IsPolyDeg.mul ih (isPolyDeg_coord i)
    convert this using 1
    funext x
    simp [pow_succ]

theorem isPolyDeg_monomial (e : Fin d → ℕ) :
    IsPolyDeg (∑ i, e i) (fun x : Pt d => ∏ i, ((x i : ℤ) : ℝ) ^ e i) := by
  classical
  suffices h : ∀ s : Finset (Fin d),
      IsPolyDeg (∑ i ∈ s, e i) (fun x : Pt d => ∏ i ∈ s, ((x i : ℤ) : ℝ) ^ e i) from h univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using isPolyDeg_const 0 (1 : ℝ)
  | insert a s ha ih =>
    have := IsPolyDeg.mul (isPolyDeg_coord_pow a (e a)) ih
    simp only [Finset.sum_insert ha, Finset.prod_insert ha]
    exact this


theorem card_small_le {N k : ℕ} (hk : 1 ≤ k) (Q : Polynomial ℝ) (hQ : Q.natDegree ≤ k) (B : ℝ)
    (w : ℤ) (hw : w ∈ Icc (-((2 * N : ℕ) : ℤ)) ((2 * N : ℕ) : ℤ))
    (hQw : maskConst N k / 2 * B < |Q.eval (w : ℝ)|) :
    ((Icc (-(N : ℤ)) N).filter (fun t : ℤ => |Q.eval (t : ℝ)| ≤ B)).card ≤ k := by
  by_contra h
  obtain ⟨T, hTs, hTc⟩ := exists_subset_card_eq (Nat.succ_le_of_lt (not_le.1 h))
  have := interp_bound hk Q hQ T hTc (fun y hy => (mem_filter.1 (hTs hy)).1) B
    (fun y hy => (mem_filter.1 (hTs hy)).2) w hw
  linarith

/-- The monomial `x ↦ ∏ᵢ xᵢ^{eᵢ}`. -/
def mono {d k : ℕ} (e : Fin d → Fin (k + 1)) (x : Pt d) : ℝ := ∏ i, ((x i : ℤ) : ℝ) ^ (e i : ℕ)

/-- The polynomial `x ↦ Σₑ cₑ xᵉ` of degree at most `k` in each variable. -/
def poly {d k : ℕ} (c : (Fin d → Fin (k + 1)) → ℝ) (x : Pt d) : ℝ := ∑ e, c e * mono e x

theorem isPolyDeg_poly {d k : ℕ} (c : (Fin d → Fin (k + 1)) → ℝ) : IsPolyDeg (d * k) (poly c) := by
  apply isPolyDeg_sum
  intro e _
  apply isPolyDeg_const_mul
  apply IsPolyDeg.mono (isPolyDeg_monomial fun i => (e i : ℕ))
  calc ∑ i, (e i : ℕ) ≤ ∑ _i : Fin d, k := sum_le_sum fun i _ => Nat.lt_succ_iff.1 (e i).isLt
    _ = d * k := by simp

/-- The restriction of `poly c` to the line through `x` in direction `i₀`, as a polynomial. -/
def restr {d k : ℕ} (c : (Fin d → Fin (k + 1)) → ℝ) (x : Pt d) (i₀ : Fin d) : Polynomial ℝ :=
  ∑ e, Polynomial.C (c e * ∏ i ∈ univ.erase i₀, ((x i : ℤ) : ℝ) ^ (e i : ℕ)) *
    Polynomial.X ^ (e i₀ : ℕ)

theorem restr_natDegree {d k : ℕ} (c : (Fin d → Fin (k + 1)) → ℝ) (x : Pt d) (i₀ : Fin d) :
    (restr c x i₀).natDegree ≤ k := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro e _
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 (e i₀).isLt)

theorem restr_eval {d k : ℕ} (c : (Fin d → Fin (k + 1)) → ℝ) (x : Pt d) (i₀ : Fin d) (t : ℤ) :
    (restr c x i₀).eval (t : ℝ) = poly c (Function.update x i₀ t) := by
  classical
  simp only [restr, poly, mono, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  apply sum_congr rfl
  intro e _
  rw [← mul_prod_erase univ _ (mem_univ i₀), Function.update_self, mul_assoc, mul_comm _ ((t : ℝ) ^ _)]
  congr 2
  apply prod_congr rfl
  intro i hi
  rw [Function.update_of_ne (ne_of_mem_erase hi)]


theorem exists_coeff {d k : ℕ} (E : Finset (Pt d)) (hcard : E.card < (k + 1) ^ d) :
    ∃ c : (Fin d → Fin (k + 1)) → ℝ, c ≠ 0 ∧ ∀ x ∈ E, poly c x = 0 := by
  let f : ((Fin d → Fin (k + 1)) → ℝ) →ₗ[ℝ] (E → ℝ) :=
    { toFun := fun c x => poly c x
      map_add' := by
        intro c c'; funext x; simp [poly, add_mul, sum_add_distrib]
      map_smul' := by
        intro r c; funext x; simp [poly, mul_sum, mul_assoc] }
  have hlt : Module.finrank ℝ (E → ℝ) < Module.finrank ℝ ((Fin d → Fin (k + 1)) → ℝ) := by
    simpa [Module.finrank_fintype_fun_eq_card] using hcard
  obtain ⟨c, hc, hc0⟩ :=
    (Submodule.ne_bot_iff _).1 (LinearMap.ker_ne_bot_of_finrank_lt (f := f) hlt)
  refine ⟨c, hc0, fun x hx => ?_⟩
  have := congr_fun (LinearMap.mem_ker.1 hc) ⟨x, hx⟩
  simpa [f] using this

theorem exists_ne_zero_outer {d k N : ℕ} (hkN : k ≤ N) (c : (Fin d → Fin (k + 1)) → ℝ)
    (hc : c ≠ 0) : ∃ x ∈ cube d (2 * N), poly c x ≠ 0 := by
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
    rw [hcoeff, sum_eq_single e₀]
    · simp
    · intro b _ hb; simp [htoF.ne hb]
    · simp
  have heval : ∀ x : Pt d, MvPolynomial.eval (fun i => ((x i : ℤ) : ℝ)) P = poly c x := by
    intro x
    simp only [P, map_sum, MvPolynomial.eval_monomial, poly, mono]
    apply sum_congr rfl
    intro e _
    rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
    simp [toF]
  let S : Fin d → Finset ℝ := fun _ =>
    (Icc (-((2 * N : ℕ) : ℤ)) ((2 * N : ℕ) : ℤ)).image (fun t : ℤ => (t : ℝ))
  have hS : ∀ i, (S i).card = 4 * N + 1 := by
    intro i
    simp only [S]
    rw [card_image_of_injective _ Int.cast_injective, Int.card_Icc]
    omega
  have hdeg : ∀ i, P.degreeOf i < (S i).card := by
    intro i
    rw [hS i]
    refine lt_of_le_of_lt (MvPolynomial.degreeOf_le_iff.2 ?_) (by omega : k < 4 * N + 1)
    intro m hm
    rw [MvPolynomial.mem_support_iff, hcoeff] at hm
    obtain ⟨e, _, he⟩ := exists_ne_zero_of_sum_ne_zero hm
    have hem : toF e = m := by by_contra h; simp [h] at he
    rw [← hem]
    simpa [toF] using Nat.lt_succ_iff.1 (e i).isLt
  by_contra hall
  push Not at hall
  have hP : P = 0 := by
    apply MvPolynomial.eq_zero_of_eval_zero_at_prod_finset P S hdeg
    intro x hx
    choose z hz using fun i => mem_image.1 (hx i)
    have hx' : x = fun i => ((z i : ℤ) : ℝ) := funext fun i => (hz i).2.symm
    rw [hx', heval]
    exact hall z (Fintype.mem_piFinset.2 fun i => (hz i).1)
  exact he₀ (by rw [← hcoeff₀, hP, MvPolynomial.coeff_zero]; rfl)

theorem pow_le_pow_add (m k d : ℕ) : (m + k) ^ (d + 1) ≤ m ^ (d + 1) + (d + 1) * k * (m + k) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    calc (m + k) ^ (d + 2) = (m + k) * (m + k) ^ (d + 1) := by ring
      _ ≤ (m + k) * (m ^ (d + 1) + (d + 1) * k * (m + k) ^ d) := Nat.mul_le_mul_left _ ih
      _ = m ^ (d + 2) + k * m ^ (d + 1) + (d + 1) * k * (m + k) ^ (d + 1) := by ring
      _ ≤ m ^ (d + 2) + k * (m + k) ^ (d + 1) + (d + 1) * k * (m + k) ^ (d + 1) := by
          gcongr; omega
      _ = m ^ (d + 2) + (d + 1 + 1) * k * (m + k) ^ (d + 1) := by ring

/-- Points whose coordinates below `s` lie in `[-N, N]` and whose other coordinates agree with
`xs`. -/
def Good {d : ℕ} (N : ℕ) (xs : Pt d) (s : ℕ) (x : Pt d) : Prop :=
  (∀ i : Fin d, (i : ℕ) < s → x i ∈ Icc (-(N : ℤ)) N) ∧ (∀ i : Fin d, s ≤ (i : ℕ) → x i = xs i)

theorem step {d N k : ℕ} (hk : 1 ≤ k) (hA : 0 < maskConst N k) (c : (Fin d → Fin (k + 1)) → ℝ)
    (xs : Pt d) (hxs : xs ∈ cube d (2 * N)) (s : ℕ) (hs : s < d) (G : Finset (Pt d)) (θ : ℝ)
    (hθ : 0 < θ) (hG : ∀ x ∈ G, Good N xs s x ∧ θ ≤ |poly c x|) :
    ∃ G' : Finset (Pt d), (2 * N + 1 - k) * G.card ≤ G'.card ∧
      ∀ x ∈ G', Good N xs (s + 1) x ∧ θ * (maskConst N k)⁻¹ < |poly c x| := by
  classical
  set A := maskConst N k with hAdef
  let i₀ : Fin d := ⟨s, hs⟩
  let good : Pt d → Finset ℤ := fun x =>
    (Icc (-(N : ℤ)) N).filter (fun t => θ * A⁻¹ < |poly c (Function.update x i₀ t)|)
  refine ⟨(G.sigma good).image (fun p => Function.update p.1 i₀ p.2), ?_, ?_⟩
  · rw [card_image_of_injOn, card_sigma]
    · calc (2 * N + 1 - k) * G.card = ∑ _x ∈ G, (2 * N + 1 - k) := by
            rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ x ∈ G, (good x).card := by
            apply sum_le_sum
            intro x hx
            have hxi : x i₀ = xs i₀ := (hG x hx).1.2 i₀ le_rfl
            have hw : x i₀ ∈ Icc (-((2 * N : ℕ) : ℤ)) ((2 * N : ℕ) : ℤ) := by
              rw [hxi]; exact Fintype.mem_piFinset.1 hxs i₀
            have hlt : A / 2 * (θ * A⁻¹) < |(restr c x i₀).eval ((x i₀ : ℤ) : ℝ)| := by
              rw [restr_eval, Function.update_eq_self]
              have : A / 2 * (θ * A⁻¹) = θ / 2 := by field_simp
              rw [this]
              linarith [(hG x hx).2]
            have hbad := card_small_le hk (restr c x i₀) (restr_natDegree c x i₀) (θ * A⁻¹)
              (x i₀) hw hlt
            have hsplit := card_filter_add_card_filter_not (s := Icc (-(N : ℤ)) N)
              (fun t => θ * A⁻¹ < |poly c (Function.update x i₀ t)|)
            have hfeq : ((Icc (-(N : ℤ)) N).filter
                (fun t => ¬ θ * A⁻¹ < |poly c (Function.update x i₀ t)|)) =
                ((Icc (-(N : ℤ)) N).filter
                (fun t : ℤ => |(restr c x i₀).eval (t : ℝ)| ≤ θ * A⁻¹)) := by
              apply filter_congr
              intro t _
              rw [restr_eval, not_lt]
            rw [hfeq, Int.card_Icc] at hsplit
            simp only [good]
            omega
    · intro p hp q hq h
      simp only [coe_sigma, Set.mem_sigma_iff, mem_coe] at hp hq
      have h2 : p.2 = q.2 := by
        have := congr_fun h i₀
        simpa using this
      have h1 : p.1 = q.1 := by
        funext i
        by_cases hi : i = i₀
        · subst hi
          rw [(hG p.1 hp.1).1.2 _ le_rfl, (hG q.1 hq.1).1.2 _ le_rfl]
        · have := congr_fun h i
          simpa [Function.update_of_ne hi] using this
      exact Sigma.ext h1 (heq_of_eq h2)
  · intro y hy
    obtain ⟨⟨x, t⟩, hp, rfl⟩ := mem_image.1 hy
    rw [mem_sigma] at hp
    obtain ⟨hx, ht⟩ := hp
    simp only [good, mem_filter] at ht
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

end Mask

open Mask in
theorem mask_exists {d : ℕ} (hd : 0 < d) {N k : ℕ} (hk : 1 ≤ k) (hkN : k ≤ N)
    (E : Finset (Pt d)) (hE : E ⊆ cube d (2 * N)) (hcard : E.card < (k + 1) ^ d) :
    ∃ F : Pt d → ℝ, IsPolyDeg (d * k) F ∧ (∀ x ∈ E, F x = 0) ∧
      (∀ x ∈ cube d (2 * N), |F x| ≤ 1) ∧
      ((cube d N).filter fun x => |F x| ≤ (maskConst N k)⁻¹ ^ d).card ≤
        d * k * (2 * N + 1) ^ (d - 1) := by
  classical
  have _ := hE  -- `E ⊆ Q_{2N}` is not needed
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hA : 0 < maskConst N k := by
    unfold maskConst
    have : 0 < 8 * Real.exp 1 * N / k := by positivity
    positivity
  set A := maskConst N k with hAdef
  obtain ⟨c, hc0, hcE⟩ := exists_coeff E hcard
  obtain ⟨z, hz, hz0⟩ := exists_ne_zero_outer hkN c hc0
  obtain ⟨xs, hxs, hmax⟩ := exists_max_image (cube d (2 * N)) (fun x => |poly c x|) ⟨z, hz⟩
  set M := |poly c xs| with hMdef
  have hM : 0 < M := lt_of_lt_of_le (abs_pos.2 hz0) (hmax z hz)
  set c' : (Fin d → Fin (k + 1)) → ℝ := fun e => c e / M with hc'
  have hpoly' : ∀ x, poly c' x = poly c x / M := by
    intro x
    simp only [poly, hc', sum_div]
    apply sum_congr rfl
    intro e _
    ring
  refine ⟨poly c', isPolyDeg_poly c', ?_, ?_, ?_⟩
  · intro x hx; rw [hpoly', hcE x hx, zero_div]
  · intro x hx
    rw [hpoly', abs_div, abs_of_pos hM, div_le_one hM]
    exact hmax x hx
  · have hxs1 : |poly c' xs| = 1 := by rw [hpoly', abs_div, abs_of_pos hM, div_self hM.ne']
    have claim : ∀ s, s + 1 ≤ d → ∃ G : Finset (Pt d), (2 * N + 1 - k) ^ (s + 1) ≤ G.card ∧
        ∀ x ∈ G, Good N xs (s + 1) x ∧ A⁻¹ ^ (s + 1) < |poly c' x| := by
      intro s
      induction s with
      | zero =>
        intro h1
        obtain ⟨G', h1', h2'⟩ := step hk hA c' xs hxs 0 (by omega) {xs} 1 one_pos (by
          intro x hx
          rw [mem_singleton] at hx
          subst hx
          refine ⟨⟨fun i hi => absurd hi (Nat.not_lt_zero _), fun i _ => rfl⟩, hxs1.ge⟩)
        refine ⟨G', by simpa using h1', fun x hx => ?_⟩
        simpa using h2' x hx
      | succ s ih =>
        intro h
        obtain ⟨G, hG1, hG2⟩ := ih (by omega)
        obtain ⟨G', h1', h2'⟩ := step hk hA c' xs hxs (s + 1) (by omega) G (A⁻¹ ^ (s + 1))
          (by positivity) (fun x hx => ⟨(hG2 x hx).1, (hG2 x hx).2.le⟩)
        refine ⟨G', ?_, fun x hx => ⟨(h2' x hx).1, ?_⟩⟩
        · calc (2 * N + 1 - k) ^ (s + 1 + 1) = (2 * N + 1 - k) * (2 * N + 1 - k) ^ (s + 1) := by
                ring
            _ ≤ (2 * N + 1 - k) * G.card := Nat.mul_le_mul_left _ hG1
            _ ≤ G'.card := h1'
        · rw [pow_succ]; exact (h2' x hx).2
    obtain ⟨G, hG1, hG2⟩ := claim (d - 1) (by omega)
    rw [Nat.sub_add_cancel hd] at hG1 hG2
    have hsub : G ⊆ (cube d N).filter (fun x => ¬ |poly c' x| ≤ A⁻¹ ^ d) := by
      intro x hx
      rw [mem_filter]
      refine ⟨Fintype.mem_piFinset.2 fun i => (hG2 x hx).1.1 i i.isLt, not_le.2 (hG2 x hx).2⟩
    have hcube : (cube d N).card = (2 * N + 1) ^ d := by
      rw [cube, Fintype.card_piFinset, prod_const, Int.card_Icc, card_univ, Fintype.card_fin]
      congr 1
      omega
    have hsplit := card_filter_add_card_filter_not (s := cube d N)
      (fun x => |poly c' x| ≤ A⁻¹ ^ d)
    have hG := card_le_card hsub
    have hpow := pow_le_pow_add (2 * N + 1 - k) k (d - 1)
    rw [Nat.sub_add_cancel hd, Nat.sub_add_cancel (by omega : k ≤ 2 * N + 1)] at hpow
    rw [hcube] at hsplit
    omega

end StationaryHarmonic
