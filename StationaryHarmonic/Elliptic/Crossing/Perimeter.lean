import StationaryHarmonic.Homogenization.SquareLattice

/-!
# The crossing estimate, step 2: energy along the square perimeters

Helper file of `Elliptic/Crossing.lean`. Everything is centred at `0`. The perimeter
`∂Q_j = {z : |z|_∞ = j}` (`j ≥ 1`) is the union of its four sides `sidePt j i σ k`, `k ≤ 2j`: the side
with edges in direction `e_i`, on the line `z_{1-i} = ±j` (`σ` the sign). Between two sites of
`∂Q_j`, `u` varies by at most twice its total variation along the sides; by Cauchy–Schwarz,
`(u(p) - u(q))² ≤ 32 j Σ_{side edges} (Δu)²`. The side edges of distinct perimeters are distinct
edges of `Q_{2n+1}`.
-/

noncomputable section

open Finset

namespace StationaryHarmonic.Elliptic.CrossingAux

open StationaryHarmonic.Homogenization StationaryHarmonic.Homogenization.SqLat.Rec

/-- The `k`-th site (`0 ≤ k ≤ 2j`) of the side of `∂Q_j` with edges in direction `e_i` on the line
`z_{1-i} = ±j` (sign `σ`): coordinate `i` is `-j + k`, the other coordinate is `±j`. -/
def sidePt (j : ℕ) (i : Fin 2) (σ : Bool) (k : ℕ) : Pt 2 :=
  fun l => if l = i then -(j : ℤ) + k else if σ then (j : ℤ) else -(j : ℤ)

lemma sidePt_succ (j : ℕ) (i : Fin 2) (σ : Bool) (k : ℕ) :
    sidePt j i σ k + unitVec i = sidePt j i σ (k + 1) := by
  funext l
  simp only [sidePt, Pi.add_apply, unitVec, Pi.single_apply]
  split_ifs <;> push_cast <;> ring

lemma nrm_sidePt {j k : ℕ} (hk : k ≤ 2 * j) (i : Fin 2) (σ : Bool) :
    nrm (sidePt j i σ k) = j := by
  fin_cases i <;> cases σ <;> simp [nrm, sidePt] <;> omega

lemma sidePt_cover {j : ℕ} {p : Pt 2} (hp : nrm p = j) :
    ∃ i σ k, k ≤ 2 * j ∧ p = sidePt j i σ k := by
  simp only [nrm] at hp
  by_cases h0 : (p 0).natAbs = j
  · refine ⟨1, decide (p 0 = j), (p 1 + j).toNat, by omega, ?_⟩
    funext l
    fin_cases l
    · by_cases hs : p 0 = j
      · simp [sidePt, hs]
      · simp [sidePt, hs]
        omega
    · simp [sidePt]
      omega
  · have h1 : (p 1).natAbs = j := by omega
    refine ⟨0, decide (p 1 = j), (p 0 + j).toNat, by omega, ?_⟩
    funext l
    fin_cases l
    · simp [sidePt]
      omega
    · by_cases hs : p 1 = j
      · simp [sidePt, hs]
      · simp [sidePt, hs]
        omega

lemma sidePt_inj {j j' : ℕ} (hj : 1 ≤ j) {i : Fin 2} {σ σ' : Bool} {k k' : ℕ}
    (h : sidePt j i σ k = sidePt j' i σ' k') : j = j' ∧ σ = σ' ∧ k = k' := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  fin_cases i <;> cases σ <;> cases σ' <;> simp [sidePt] at h0 h1 <;>
    first | exact ⟨by omega, rfl, by omega⟩ | (exfalso; omega)

/-- Telescoping: `|F(a) - F(N)| ≤ Σ_{k<N} |F(k+1) - F(k)|` for `a ≤ N`. -/
lemma telescope (F : ℕ → ℝ) {a N : ℕ} (ha : a ≤ N) :
    |F a - F N| ≤ ∑ k ∈ range N, |F (k + 1) - F k| := by
  induction N with
  | zero =>
    obtain rfl : a = 0 := by omega
    simp
  | succ N ih =>
    rcases Nat.lt_or_ge a (N + 1) with h | h
    · rw [Finset.sum_range_succ]
      calc |F a - F (N + 1)| ≤ |F a - F N| + |F N - F (N + 1)| := abs_sub_le _ _ _
        _ ≤ _ := by
          rw [abs_sub_comm (F N)]
          exact add_le_add (ih (by omega)) le_rfl
    · obtain rfl : a = N + 1 := by omega
      simp only [sub_self, abs_zero]
      exact Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- The variation of `u` along the four sides of `∂Q_j`. -/
def perimVar (u : Pt 2 → ℝ) (j : ℕ) : ℝ :=
  ∑ i : Fin 2, ∑ σ : Bool, ∑ k ∈ range (2 * j),
    |u (sidePt j i σ k + unitVec i) - u (sidePt j i σ k)|

/-- The energy (without conductances) of `u` along the four sides of `∂Q_j`. -/
def perimSq (u : Pt 2 → ℝ) (j : ℕ) : ℝ :=
  ∑ i : Fin 2, ∑ σ : Bool, ∑ k ∈ range (2 * j),
    (u (sidePt j i σ k + unitVec i) - u (sidePt j i σ k)) ^ 2

/-- The variation of `u` along one side of `∂Q_j`. -/
def sideVar (u : Pt 2 → ℝ) (j : ℕ) (i : Fin 2) (σ : Bool) : ℝ :=
  ∑ k ∈ range (2 * j), |u (sidePt j i σ k + unitVec i) - u (sidePt j i σ k)|

lemma sideVar_nonneg (u : Pt 2 → ℝ) (j : ℕ) (i : Fin 2) (σ : Bool) : 0 ≤ sideVar u j i σ :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma side_tel (u : Pt 2 → ℝ) {j a : ℕ} (ha : a ≤ 2 * j) (i : Fin 2) (σ : Bool) :
    |u (sidePt j i σ a) - u (sidePt j i σ (2 * j))| ≤ sideVar u j i σ := by
  unfold sideVar
  simp_rw [sidePt_succ]
  exact telescope (fun k => u (sidePt j i σ k)) ha

lemma perimVar_eq (u : Pt 2 → ℝ) (j : ℕ) : perimVar u j =
    sideVar u j 0 true + sideVar u j 0 false + sideVar u j 1 true + sideVar u j 1 false := by
  simp only [perimVar, sideVar, Fin.sum_univ_two, Fintype.sum_bool]
  ring

lemma corner_1 (j : ℕ) : sidePt j 1 true (2 * j) = sidePt j 0 true (2 * j) := by
  funext l
  fin_cases l <;> simp [sidePt] <;> omega

lemma corner_2 (j : ℕ) : sidePt j 1 false (2 * j) = sidePt j 0 true 0 := by
  funext l
  fin_cases l <;> simp [sidePt]
  omega

lemma corner_3 (j : ℕ) : sidePt j 0 false (2 * j) = sidePt j 1 true 0 := by
  funext l
  fin_cases l <;> simp [sidePt]
  omega

/-- Every site of `∂Q_j` is within `perimVar u j` of the corner `(j, j)`. -/
lemma corner_var (u : Pt 2 → ℝ) {j : ℕ} {p : Pt 2} (hp : nrm p = j) :
    |u p - u (sidePt j 0 true (2 * j))| ≤ perimVar u j := by
  obtain ⟨i, σ, a, ha, rfl⟩ := sidePt_cover hp
  rw [perimVar_eq]
  have n0t := sideVar_nonneg u j 0 true
  have n0f := sideVar_nonneg u j 0 false
  have n1t := sideVar_nonneg u j 1 true
  have n1f := sideVar_nonneg u j 1 false
  have t := side_tel u ha i σ
  have t0 := side_tel u (Nat.zero_le (2 * j)) 0 true
  have t1 := side_tel u (Nat.zero_le (2 * j)) 1 true
  rw [corner_1] at t1
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · cases σ
    · rw [corner_3] at t
      have := abs_sub_le (u (sidePt j 0 false a)) (u (sidePt j 1 true 0))
        (u (sidePt j 0 true (2 * j)))
      linarith
    · linarith
  · cases σ
    · rw [corner_2] at t
      have := abs_sub_le (u (sidePt j 1 false a)) (u (sidePt j 0 true 0))
        (u (sidePt j 0 true (2 * j)))
      linarith
    · rw [corner_1] at t
      linarith

lemma perim_var (u : Pt 2 → ℝ) {j : ℕ} {p q : Pt 2} (hp : nrm p = j) (hq : nrm q = j) :
    |u p - u q| ≤ 2 * perimVar u j := by
  have h1 := corner_var u hp
  have h2 := corner_var u hq
  calc |u p - u q| ≤ |u p - u (sidePt j 0 true (2 * j))| + |u (sidePt j 0 true (2 * j)) - u q| :=
        abs_sub_le _ _ _
    _ ≤ 2 * perimVar u j := by
        rw [abs_sub_comm (u (sidePt j 0 true (2 * j)))]
        linarith

/-- The energy (without conductances) of `u` along one side of `∂Q_j`. -/
def sideSq (u : Pt 2 → ℝ) (j : ℕ) (i : Fin 2) (σ : Bool) : ℝ :=
  ∑ k ∈ range (2 * j), (u (sidePt j i σ k + unitVec i) - u (sidePt j i σ k)) ^ 2

lemma perimSq_eq (u : Pt 2 → ℝ) (j : ℕ) : perimSq u j =
    sideSq u j 0 true + sideSq u j 0 false + sideSq u j 1 true + sideSq u j 1 false := by
  simp only [perimSq, sideSq, Fin.sum_univ_two, Fintype.sum_bool]
  ring

/-- Cauchy–Schwarz along one side. -/
lemma side_cs (u : Pt 2 → ℝ) (j : ℕ) (i : Fin 2) (σ : Bool) :
    sideVar u j i σ ^ 2 ≤ 2 * j * sideSq u j i σ := by
  have := sq_sum_le_card_mul_sum_sq (s := range (2 * j))
    (f := fun k => |u (sidePt j i σ k + unitVec i) - u (sidePt j i σ k)|)
  simpa [sideVar, sideSq, sq_abs] using this

/-- Cauchy–Schwarz along the perimeter. -/
lemma perim_sq (u : Pt 2 → ℝ) {j : ℕ} {p q : Pt 2} (hp : nrm p = j) (hq : nrm q = j) :
    (u p - u q) ^ 2 ≤ 32 * j * perimSq u j := by
  have hv := perim_var u hp hq
  have hsq : (u p - u q) ^ 2 ≤ (2 * perimVar u j) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hv 2
  rw [perimVar_eq] at hsq
  rw [perimSq_eq]
  have c1 := side_cs u j 0 true
  have c2 := side_cs u j 0 false
  have c3 := side_cs u j 1 true
  have c4 := side_cs u j 1 false
  set a := sideVar u j 0 true
  set b := sideVar u j 0 false
  set c := sideVar u j 1 true
  set d := sideVar u j 1 false
  have h4 : (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
    nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d), sq_nonneg (b - c),
      sq_nonneg (b - d), sq_nonneg (c - d)]
  have h2 : (2 * (a + b + c + d)) ^ 2 = 4 * (a + b + c + d) ^ 2 := by ring
  linarith

/-- An injective reindexing of nonnegative terms into a larger finite set does not increase sums. -/
lemma sum_comp_le_of_injOn {α β : Type*} [DecidableEq β] (f : α → β) (g : β → ℝ)
    (s : Finset α) (t : Finset β) (hf : Set.InjOn f s) (hst : ∀ a ∈ s, f a ∈ t)
    (hg : ∀ b ∈ t, 0 ≤ g b) : ∑ a ∈ s, g (f a) ≤ ∑ b ∈ t, g b := by
  rw [← Finset.sum_image hf]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun b hb _ => hg b hb
  intro b hb
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
  exact hst a ha

/-- The side edges of the perimeters `∂Q_j`, `j₀ ≤ j ≤ n`, are distinct edges of `Q_{2n+1}`. -/
lemma perim_sum_le (T : Pt 2 → Fin 2 → ℝ) (hT : ∀ z i, 0 ≤ T z i) {j₀ n : ℕ} (hj₀ : 1 ≤ j₀) :
    ∑ j ∈ Icc j₀ n, ∑ i : Fin 2, ∑ σ : Bool, ∑ k ∈ range (2 * j), T (sidePt j i σ k) i ≤
      ∑ z ∈ cube 2 (2 * n + 1), ∑ i, T z i := by
  classical
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => ?_
  have hre : ∀ j, ∑ σ : Bool, ∑ k ∈ range (2 * j), T (sidePt j i σ k) i =
      ∑ x ∈ (univ : Finset Bool) ×ˢ range (2 * j), T (sidePt j i x.1 x.2) i :=
    fun j => (Finset.sum_product (univ : Finset Bool) (range (2 * j))
      fun x => T (sidePt j i x.1 x.2) i).symm
  simp_rw [hre]
  rw [Finset.sum_sigma']
  refine sum_comp_le_of_injOn (fun x : (Σ _ : ℕ, Bool × ℕ) => sidePt x.1 i x.2.1 x.2.2)
    (fun z => T z i) _ _ ?_ ?_ fun z _ => hT z i
  · rintro ⟨j, σ, k⟩ hx ⟨j', σ', k'⟩ _ h
    simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_Icc] at hx
    replace h : sidePt j i σ k = sidePt j' i σ' k' := h
    obtain ⟨rfl, rfl, rfl⟩ := sidePt_inj (by omega) h
    rfl
  · rintro ⟨j, σ, k⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_product, Finset.mem_univ,
      Finset.mem_range, true_and] at hx
    show sidePt j i σ k ∈ cube 2 (2 * n + 1)
    rw [mem_cube_iff, nrm_sidePt (by omega)]
    omega

end StationaryHarmonic.Elliptic.CrossingAux
