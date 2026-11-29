import StationaryHarmonic.Elliptic.Crossing

/-!
# Section 5.1: Lemma 5.2 (Hölder decay at the boundary)

Paper: Section 5.1, Lemma 5.2 (`\label{l.hitting}`), cited from
Chelkak, Lemma 2.11, without proof: "There are `C, β > 0`, depending only on `λ`, with the following
property. Let `x ∈ ℤ²`, let `1 ≤ s ≤ R`, and let `S ⊆ ℤ²` be infinite and connected with
`S ∩ Q_s(x) ≠ ∅`. If `w : ℤ² → [0, 1]` vanishes on `S` and is `a`-subharmonic on `Q_R(x) ∖ S`,
then `w ≤ C(s/R)^β` on `Q_s(x)`."

The Lean proof iterates the crossing estimate `crossing_estimate` (`Elliptic/Crossing.lean`, the
instance of Chelkak, Lemma 2.10, used here): in each square `Q_{Rr}(x)` with `r ≥ s`, the walk from
`Q_r(x)` hits `S` before leaving `Q_{Rr}(x)` with probability at least `δ`, so by the minimum
principle `min_principle` the maximum of `w` decreases by the factor `1 - δ` from `Q_{Rr+1}(x)` to
`Q_r(x)`.

| Lean | Paper |
| --- | --- |
| `lemma_5_2` | **Lemma 5.2** |
-/

noncomputable section

open Finset

namespace StationaryHarmonic.Elliptic

open StationaryHarmonic.Homogenization StationaryHarmonic.Lattice StationaryHarmonic.Planarity

namespace HittingAux

/-- `Q_s(x)` is finite. -/
theorem boxAt_finite (x : Pt 2) (s : ℝ) : (boxAt x s).Finite := by
  refine ((cube 2 ⌊s⌋₊ : Set (Pt 2)).toFinite.image (· + x)).subset fun z hz => ?_
  refine ⟨z - x, ?_, by simp⟩
  have h : supNorm (z - x) ≤ ⌊s⌋₊ := Nat.le_floor hz
  simp only [supNorm, max_le_iff, Pi.sub_apply] at h
  rw [Finset.mem_coe, cube, Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_Icc]
  fin_cases i <;> simp <;> omega

/-- `Q_s(x) ⊆ Q_{s'}(x)` for `s ≤ s'`. -/
theorem boxAt_mono (x : Pt 2) {s s' : ℝ} (h : s ≤ s') : boxAt x s ⊆ boxAt x s' :=
  fun _ hz => le_trans hz h

/-- The maximum norm changes by at most one between neighbours. -/
theorem supNorm_adj {y z : Pt 2} (hyz : ZAdj y z) (x : Pt 2) :
    supNorm (z - x) ≤ supNorm (y - x) + 1 := by
  obtain ⟨j, hj | hj⟩ := hyz <;> subst hj <;> fin_cases j <;>
    simp [supNorm, unitVec] <;> omega

/-- A neighbour of a site of `Q_s(x)` lies in `Q_{s+1}(x)`. -/
theorem mem_boxAt_of_adj {x y z : Pt 2} {s : ℝ} (hy : y ∈ boxAt x s) (hyz : ZAdj y z) :
    z ∈ boxAt x (s + 1) := by
  have h : (supNorm (z - x) : ℝ) ≤ supNorm (y - x) + 1 := by exact_mod_cast supNorm_adj hyz x
  exact h.trans (by have : (supNorm (y - x) : ℝ) ≤ s := hy; linarith)

/-- The radii `r₀ = d`, `r_{i+1} = R r_i + 1`. -/
def radius (R : ℕ) (d : ℝ) : ℕ → ℝ
  | 0 => d
  | i + 1 => R * radius R d i + 1

/-- `d ≤ r_i ≤ (R + 1)^i d`. -/
theorem radius_props {R : ℕ} (hR : 1 ≤ R) {d : ℝ} (hd : 1 ≤ d) (i : ℕ) :
    d ≤ radius R d i ∧ radius R d i ≤ ((R : ℝ) + 1) ^ i * d := by
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  induction i with
  | zero => simp [radius]
  | succ i ih =>
    have h1 : (1 : ℝ) ≤ ((R : ℝ) + 1) ^ i * d :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) hd
    simp only [radius, pow_succ]
    constructor <;> nlinarith [ih.1, ih.2]

/-- `r_i ≤ r_k` for `i ≤ k`. -/
theorem radius_mono {R : ℕ} (hR : 1 ≤ R) {d : ℝ} (hd : 1 ≤ d) {i k : ℕ} (hik : i ≤ k) :
    radius R d i ≤ radius R d k := by
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  refine monotone_nat_of_le_succ (fun j => ?_) hik
  have := (radius_props hR hd j).1
  simp only [radius]
  nlinarith

/-- A function with `condLap c f y ≥ 0` is at most its one-step mean at `y`. -/
theorem le_walkMean_of_condLap_nonneg (c : Pt 2 → Fin 2 → ℝ) (hc : ∀ x j, 0 < c x j)
    (f : Pt 2 → ℝ) (y : Pt 2) (h : 0 ≤ condLap c f y) : f y ≤ walkMean c f y := by
  have hpos := condSum_pos c hc y
  have key : condLap c f y = (∑ j, (c y j * f (y + unitVec j) +
      c (y - unitVec j) j * f (y - unitVec j))) - condSum c y * f y := by
    simp only [condLap, condSum, Fin.sum_univ_two]; ring
  rw [walkMean, le_div_iff₀ hpos]
  linarith

/-- One scale of the decay: if `0 ≤ w ≤ M` on `Q_{Kr+1}(x)`, `w` vanishes on the connected set `S`,
which meets `Q_r(x)` and leaves `Q_{Kr}(x)`, and `w` is subharmonic on `Q_{Kr}(x) ∖ S`, where the
walk hits `S` before leaving `Q_{Kr}(x)` with probability at least `δ` on `Q_r(x)`, then
`w ≤ (1 - δ) M` on `Q_r(x)`. -/
theorem one_scale (c : Pt 2 → Fin 2 → ℝ) (hc : ∀ x j, 0 < c x j) {K : ℕ} (hK : 1 ≤ K) {δ : ℝ} (hδ1 : δ ≤ 1)
    (x : Pt 2) {r : ℝ} (hr : 1 ≤ r) (S : Set (Pt 2))
    (hδ : ∀ y ∈ boxAt x r, δ ≤ hitBefore c S (boxAt x (K * r)) y)
    (w : Pt 2 → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hwM : ∀ z ∈ boxAt x (K * r + 1), w z ≤ M) (hwS : ∀ z ∈ S, w z = 0)
    (hsub : SubharmonicOn c w (boxAt x (K * r) \ S)) :
    ∀ y ∈ boxAt x r, w y ≤ (1 - δ) * M := by
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  set Q := boxAt x (K * r) with hQ
  have key := min_principle c hc (Q \ S) ((boxAt_finite _ _).subset Set.sdiff_subset)
    (fun z => (-M) * hitBefore c S Q z + (-1) * w z + M) ?_ ?_
  · intro y hy
    by_cases hyS : y ∈ S
    · rw [hwS y hyS]; exact mul_nonneg (by linarith) hM
    · have hyQ : y ∈ Q := boxAt_mono x (by nlinarith) hy
      have := key y ⟨hyQ, hyS⟩
      nlinarith [hδ y hy]
  · intro z hz
    rw [WalkAux.walkMean_affine c hc, show walkMean c (hitBefore c S Q) z = hitBefore c S Q z
      from stopProb_harmonic c hc (Q \ S) (S ∩ Q) hz]
    linarith [le_walkMean_of_condLap_nonneg c hc w z (hsub z hz)]
  · intro z hz ⟨y, hy, hadj⟩
    have hz1 : hitBefore c S Q z ≤ 1 := (stopProb_mem_Icc c hc (Q \ S) (S ∩ Q) z).2
    by_cases hzS : z ∈ S
    · show 0 ≤ (-M) * hitBefore c S Q z + (-1) * w z + M
      rw [hwS z hzS]
      nlinarith [mul_nonneg hM (sub_nonneg.2 hz1)]
    · have hzQ : z ∉ Q := fun h => hz ⟨h, hzS⟩
      have h0 : hitBefore c S Q z = 0 := by
        rw [hitBefore, stopProb_of_notMem _ _ _ hz, if_neg fun h => hzQ h.2]
      show 0 ≤ (-M) * hitBefore c S Q z + (-1) * w z + M
      rw [h0]
      linarith [hwM z (mem_boxAt_of_adj hy.1 hadj)]

/-- The iteration over the radii `r_i`: if `(K + 1)^k s ≤ R'`, then `w ≤ (1 - δ)^j` on `Q_{r_{k-j}}(x)`
for `j ≤ k`. -/
theorem iterate_decay (c : Pt 2 → Fin 2 → ℝ) (hc : ∀ x j, 0 < c x j) {K : ℕ} (hK : 1 ≤ K)
    {δ : ℝ} (hδ1 : δ ≤ 1)
    (hcross : ∀ (x : Pt 2) (r : ℝ), 1 ≤ r → ∀ γ : Set (Pt 2), ZConnected γ →
      (γ ∩ boxAt x r).Nonempty → (γ \ boxAt x (K * r)).Nonempty →
      ∀ y ∈ boxAt x r, δ ≤ hitBefore c γ (boxAt x (K * r)) y)
    (x : Pt 2) {s : ℝ} (hs : 1 ≤ s) (S : Set (Pt 2)) (hS : S.Infinite) (hSc : ZConnected S)
    (hSs : (S ∩ boxAt x s).Nonempty) (w : Pt 2 → ℝ) (hw : ∀ z, w z ∈ Set.Icc (0 : ℝ) 1)
    (hwS : ∀ z ∈ S, w z = 0) {R' : ℝ} (hsub : SubharmonicOn c w (boxAt x R' \ S)) (k : ℕ)
    (hk : ((K : ℝ) + 1) ^ k * s ≤ R') :
    ∀ j ≤ k, ∀ y ∈ boxAt x (radius K s (k - j)), w y ≤ (1 - δ) ^ j := by
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hrk : ∀ i ≤ k, radius K s i ≤ R' := fun i hi =>
    ((radius_mono hK hs hi).trans (radius_props hK hs k).2).trans hk
  intro j
  induction j with
  | zero =>
    intro _ y _
    rw [pow_zero]
    exact (hw y).2
  | succ j ih =>
    intro hj
    set i := k - (j + 1) with hi
    have hi1 : k - j = i + 1 := by omega
    have hri := (radius_props hK hs i).1
    have hrK : (K : ℝ) * radius K s i ≤ R' := by
      have := hrk (i + 1) (by omega); simp only [radius] at this; linarith
    have hpow : 0 ≤ (1 - δ) ^ j := pow_nonneg (by linarith) j
    have hres := one_scale c hc hK hδ1 x (by linarith : 1 ≤ radius K s i) S
      (hcross x _ (by linarith) S hSc
        (hSs.mono (Set.inter_subset_inter_right _ (boxAt_mono x hri)))
        (hS.sdiff (boxAt_finite _ _)).nonempty)
      w hpow (fun z hz => by
        rw [show (K : ℝ) * radius K s i + 1 = radius K s (k - j) by rw [hi1]; rfl] at hz
        exact ih (by omega) z hz) hwS
      (fun z hz => hsub z ⟨boxAt_mono x hrK hz.1, hz.2⟩)
    intro y hy
    rw [pow_succ']
    exact hres y hy

/-- The exponent: for `0 < q < 1`, `B > 1` and `0 < s ≤ R'`, some `k` has `B^k s ≤ R'` and
`q^k ≤ q⁻¹ (s / R')^β` with `β = log_B (q⁻¹)`. -/
theorem decay_exponent {q B : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hB : 1 < B) {s R' : ℝ} (hs : 0 < s)
    (hsR : s ≤ R') : ∃ k : ℕ, B ^ k * s ≤ R' ∧
      q ^ k ≤ q⁻¹ * (s / R') ^ Real.logb B q⁻¹ := by
  have hB0 : 0 < B := by linarith
  have hR0 : 0 < R' := lt_of_lt_of_le hs hsR
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (R' / s) hB
  have hP : ∃ n : ℕ, R' < B ^ n * s := ⟨n, by rwa [div_lt_iff₀ hs] at hn⟩
  classical
  have hspec := Nat.find_spec hP
  have hm0 : Nat.find hP ≠ 0 := by
    intro h
    rw [h] at hspec
    simp at hspec
    linarith
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm0
  have hnot : ¬ R' < B ^ k * s := Nat.find_min hP (by omega)
  have hspec' : R' < B ^ (k + 1) * s := by rw [hk] at hspec; exact hspec
  refine ⟨k, not_lt.1 hnot, ?_⟩
  have hBk : 0 < B ^ (k + 1) := pow_pos hB0 _
  have hle : (B ^ (k + 1))⁻¹ ≤ s / R' := by
    rw [inv_eq_one_div, div_le_div_iff₀ hBk hR0]
    linarith [hspec']
  have hβ : B ^ Real.logb B q⁻¹ = q⁻¹ := Real.rpow_logb hB0 hB.ne' (inv_pos.2 hq0)
  have hβ0 : 0 ≤ Real.logb B q⁻¹ := (Real.logb_pos hB ((one_lt_inv₀ hq0).2 hq1)).le
  have h2 : ((B ^ (k + 1))⁻¹) ^ Real.logb B q⁻¹ ≤ (s / R') ^ Real.logb B q⁻¹ :=
    Real.rpow_le_rpow (inv_nonneg.2 hBk.le) hle hβ0
  have h3 : ((B ^ (k + 1))⁻¹) ^ Real.logb B q⁻¹ = q ^ (k + 1) := by
    rw [Real.inv_rpow hBk.le, ← Real.rpow_pow_comm hB0.le, hβ, inv_pow, inv_inv]
  calc q ^ k = q⁻¹ * q ^ (k + 1) := by rw [pow_succ]; field_simp
    _ ≤ q⁻¹ * (s / R') ^ Real.logb B q⁻¹ := by
      rw [← h3]; exact mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hq0.le)

end HittingAux

/-- **Lemma 5.2** (Hölder decay at the boundary; see Chelkak, Lemma 2.11). There are `C, β > 0`,
depending only on `λ`, with the following property. Let `x ∈ ℤ²`, let `1 ≤ s ≤ R`, and let `S ⊆ ℤ²` be
infinite and connected with `S ∩ Q_s(x) ≠ ∅`. If `w : ℤ² → [0, 1]` vanishes on `S` and is
`a`-subharmonic on `Q_R(x) ∖ S`, then `w ≤ C(s/R)^β` on `Q_s(x)`. -/
theorem lemma_5_2 {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ C β : ℝ, 0 < C ∧ 0 < β ∧ ∀ c : Pt 2 → Fin 2 → ℝ, CondBounds Λ c →
      ∀ (x : Pt 2) (s R : ℝ), 1 ≤ s → s ≤ R → ∀ S : Set (Pt 2), S.Infinite → ZConnected S →
        (S ∩ boxAt x s).Nonempty → ∀ w : Pt 2 → ℝ, (∀ z, w z ∈ Set.Icc (0 : ℝ) 1) →
          (∀ z ∈ S, w z = 0) → SubharmonicOn c w (boxAt x R \ S) →
            ∀ y ∈ boxAt x s, w y ≤ C * (s / R) ^ β := by
  obtain ⟨K, hK2, δ, hδ, hcross⟩ := crossing_estimate hΛ
  have hK : 1 ≤ K := by omega
  set δ' := min δ (1 / 2) with hδ'
  have hδ'0 : 0 < δ' := lt_min hδ (by norm_num)
  have hδ'1 : δ' ≤ 1 / 2 := min_le_right _ _
  have hq0 : 0 < 1 - δ' := by linarith
  have hq1 : 1 - δ' < 1 := by linarith
  have hB : 1 < (K : ℝ) + 1 := by
    have : (1 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  refine ⟨(1 - δ')⁻¹, Real.logb ((K : ℝ) + 1) (1 - δ')⁻¹, inv_pos.2 hq0,
    Real.logb_pos hB ((one_lt_inv₀ hq0).2 hq1), ?_⟩
  intro c hc x s R hs hsR S hS hSc hSs w hw hwS hsub y hy
  have hcp : ∀ x j, 0 < c x j := fun x j =>
    lt_of_lt_of_le (inv_pos.2 (by linarith)) (hc x j).1
  obtain ⟨k, hk, hkq⟩ := HittingAux.decay_exponent hq0 hq1 hB (by linarith : 0 < s) hsR
  refine le_trans ?_ hkq
  have := HittingAux.iterate_decay c hcp hK (by linarith)
    (fun x r hr γ hγ h1 h2 y hy => (min_le_left _ _).trans (hcross c hc x r hr γ hγ h1 h2 y hy))
    x hs S hS hSc hSs w hw hwS hsub k hk k le_rfl y (by
      rw [Nat.sub_self]; exact hy)
  exact this

end StationaryHarmonic.Elliptic
