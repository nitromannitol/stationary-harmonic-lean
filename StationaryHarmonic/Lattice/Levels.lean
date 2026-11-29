import StationaryHarmonic.Lattice.Defs
import StationaryHarmonic.Homogenization.Construction

/-!
# Section 5.3: the construction of Theorem 1.6 ((a)–(c), Step 1, stationarity)

Paper: Section 5.3, the proof of Theorem 1.6: the plane
functions (5.2), the construction (a)–(c) with (5.3), Step 1 (`|h| ≥ 1` and (5.4)) and the
stationarity of `h`; Figure 2. The name `eq_5_5` keeps the number of the text this file was first
written from, where the display is (5.5).
`Planarity/Higher.lean` restates these results.

Dictionary (paper ↔ Lean). Lean indices `0, 1, 2` stand for the paper's `1, 2, 3`; the
planes `{x_{i+1} + x_{i+2} = s}` are `{uLin i = s}`; `i ≡ k + 1` modulo `3` is `levIdx k`; the
residues `(U_k)_{k ≥ 0}` are a point of `OmegaU` with law `PU`; "marked in round `k`" is
`Marked U k`; the last round in which `x` is marked is `level U x`; `▱x`, the set of sites strictly
inside the parallelogram containing `x`, is `piece U x`; `ℓ_j` is `ellMin U x j`; `β` is `K`, and
`β^k (3+2√2)^{3(2^k-1)}` is `amp K k`; `h` is `hLev K U` (with `h ≡ 1` on the null event where some
site is marked in infinitely many rounds, `¬ HasTop U`). The results hold for every `β ≥ 1`; the
proof takes `β > 108/(1 - λ⁻¹)`.

| Lean | Paper |
| --- | --- |
| `Homogenization.mu_add_inv`, `Homogenization.plane_harmonic` | `μ + μ⁻¹ = 6`, `μ = 3 + 2√2`; (5.2): the plane functions are harmonic (reused) |
| `marked_zero` | (a): in round `0` every plane of the first family is marked |
| `hasTop_ae` | (a): a site is marked in round `k` with probability `2^{-k}`; by Borel–Cantelli, almost surely every site is marked in only finitely many rounds |
| `mem_piece` | Step 1: `x` lies on none of the planes marked in rounds `k + 1` and `k + 2`, so `▱x` is well defined (`x ∈ ▱x`) |
| `piece_coord_bound` | Step 1: `0 ≤ x_i - ℓ_i < 3 · 2^k` |
| `hLev_bounds` | Step 1: `β^k(3+2√2)^{3(2^k-1)} ≤ |h(x)| < β⁻¹ · β^{k+1}(3+2√2)^{3(2^{k+1}-1)}` |
| `one_le_abs_hLev` | Step 1: `|h| ≥ 1` |
| `eq_5_5` | (5.4): if `y` was last marked in a later round than `x`, then `|h(x)| < β⁻¹ |h(y)|` |
| `hLev_shift`, `PU_shiftU` | "translating the lattice shifts the random residue classes without changing their law": `U_k ↦ U_k - v_{i_k}(z)` mod `2^k` |
| `hLev_measurable`, `hLev_stationary` | "so `h` is stationary" (a measurable function of `(U_k)`) |
-/

noncomputable section

open Finset MeasureTheory

namespace StationaryHarmonic.Lattice

open StationaryHarmonic.Homogenization.Construction (mu_pos one_lt_mu)

/-- (a): every site is marked in round `0`. -/
theorem marked_zero (U : OmegaU) (x : Pt 3) : Marked U 0 x := by
  simp [Marked]

/-! ## Helpers: index arithmetic, the last round of a site, measurability of the marks -/

namespace LevelsAux

/-- `i_{k+1} = i_k + 1`. -/
lemma levIdx_add_one (k : ℕ) : levIdx (k + 1) = levIdx k + 1 := by
  ext; simp [levIdx, Fin.val_add]

/-- `i_{k+2} = i_k + 2`. -/
lemma levIdx_add_two (k : ℕ) : levIdx (k + 2) = levIdx k + 2 := by
  ext; simp [levIdx, Fin.val_add]

/-- `v_i` is additive. -/
lemma uLin_add (i : Fin 3) (x z : Pt 3) : uLin i (x + z) = uLin i x + uLin i z := by
  simp only [uLin, Pi.add_apply]; ring

/-- `2 z_i = v_{i+1}(z) + v_{i+2}(z) - v_i(z)`. -/
lemma two_mul_coord (i : Fin 3) (z : Pt 3) :
    2 * z i = uLin (i + 1) z + uLin (i + 2) z - uLin i z := by
  fin_cases i <;> simp [uLin] <;> ring

/-- Every index is `i`, `i + 1` or `i + 2`. -/
lemma fin3_cases (i l : Fin 3) : l = i ∨ l = i + 1 ∨ l = i + 2 := by
  fin_cases i <;> fin_cases l <;> decide

/-- On `HasTop`, `x` is marked in the round `level U x`. -/
lemma level_mem {U : OmegaU} (hU : HasTop U) (x : Pt 3) : Marked U (level U x) x :=
  Nat.sSup_mem ⟨0, marked_zero U x⟩ (hU x)

/-- On `HasTop`, `level U x` is the last round in which `x` is marked. -/
lemma le_level {U : OmegaU} (hU : HasTop U) {x : Pt 3} {k : ℕ} (h : Marked U k x) :
    k ≤ level U x :=
  le_csSup (hU x) h

/-- On `HasTop`, `x` is not marked in a round after `level U x`. -/
lemma not_marked_of_level_lt {U : OmegaU} (hU : HasTop U) {x : Pt 3} {k : ℕ}
    (h : level U x < k) : ¬ Marked U k x := fun hm => absurd (le_level hU hm) (not_le.2 h)

/-- The event `{x marked in round k}` depends on `U_k` only. -/
lemma measurable_marked (k : ℕ) (x : Pt 3) : Measurable fun U : OmegaU => Marked U k x :=
  (measurable_of_countable (fun u : Fin (2 ^ k) =>
    (2 : ℤ) ^ k ∣ uLin (levIdx k) x - ((u : ℕ) : ℤ))).comp (measurable_pi_apply k)

/-- (a): `P(x marked in round k) ≤ 2^{-k}` (it is `2^{-k}`: exactly one residue marks `x`). -/
lemma PU_marked_le (k : ℕ) (x : Pt 3) : PU {U | Marked U k x} ≤ (2⁻¹ : ENNReal) ^ k := by
  classical
  set A : Set (Fin (2 ^ k)) := {u | (2 : ℤ) ^ k ∣ uLin (levIdx k) x - ((u : ℕ) : ℤ)} with hA
  have hpre : {U : OmegaU | Marked U k x} = (fun U : OmegaU => U k) ⁻¹' A := rfl
  have hsub : A.Subsingleton := by
    intro u hu v hv
    have hu1 : (2 : ℤ) ^ k ∣ uLin (levIdx k) x - ((u : ℕ) : ℤ) := hu
    have hv1 : (2 : ℤ) ^ k ∣ uLin (levIdx k) x - ((v : ℕ) : ℤ) := hv
    have h : (2 : ℤ) ^ k ∣ ((v : ℕ) : ℤ) - ((u : ℕ) : ℤ) := by
      have := dvd_sub hu1 hv1
      rwa [show uLin (levIdx k) x - ((u : ℕ) : ℤ) - (uLin (levIdx k) x - ((v : ℕ) : ℤ)) =
        ((v : ℕ) : ℤ) - ((u : ℕ) : ℤ) by ring] at this
    have hu' : ((u : ℕ) : ℤ) < 2 ^ k := by exact_mod_cast u.isLt
    have hv' : ((v : ℕ) : ℤ) < 2 ^ k := by exact_mod_cast v.isLt
    have h0 : ((v : ℕ) : ℤ) - ((u : ℕ) : ℤ) = 0 := by
      refine Int.eq_zero_of_abs_lt_dvd h ?_
      rw [abs_sub_lt_iff]; constructor <;> omega
    exact Fin.ext (by omega)
  have hcard : Fintype.card A ≤ 1 :=
    Fintype.card_le_one_iff_subsingleton.2 (Set.subsingleton_coe A |>.2 hsub)
  rw [hpre, ← Measure.map_apply (measurable_pi_apply k) (MeasurableSet.of_discrete), PU,
    Measure.infinitePi_map_eval, PMF.toMeasure_uniformOfFintype_apply _ MeasurableSet.of_discrete,
    Fintype.card_fin, ← ENNReal.inv_pow, ← one_div]
  push_cast
  exact ENNReal.div_le_div_right (by exact_mod_cast hcard) _

end LevelsAux

open LevelsAux

/-- (a): since `x` is marked in round `k` with probability `2^{-k}`, by the Borel–Cantelli lemma,
almost surely every site is marked in only finitely many rounds. -/
theorem hasTop_ae : ∀ᵐ U ∂PU, HasTop U := by
  unfold HasTop
  rw [ae_all_iff]
  intro x
  have hsum : ∑' k, PU {U | Marked U k x} ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum (PU_marked_le · x))
    rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two]
    simp
  filter_upwards [ae_eventually_notMem hsum] with U hU
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hU
  refine ⟨N, fun k hk => ?_⟩
  by_contra h
  exact hN k (le_of_lt (not_le.1 h)) hk

/-- Step 1: `x` lies on none of the planes marked in rounds `k + 1` and `k + 2`, so `x ∈ ▱x`. -/
theorem mem_piece (U : OmegaU) (hU : HasTop U) (x : Pt 3) : x ∈ piece U x := by
  refine ⟨rfl, fun j hj => ⟨rfl, not_marked_of_level_lt hU ?_⟩⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  omega

/-! ## Helpers: the parallelogram `▱x` -/

namespace LevelsAux

/-- Two integers with the same quotient by `m`, neither divisible by `m`, differ by at most
`m - 2` (they lie strictly between two consecutive multiples of `m`). -/
lemma sub_le_of_ediv_eq {m w w' : ℤ} (hm : 0 < m) (hq : w / m = w' / m) (hw : ¬ m ∣ w)
    (hw' : ¬ m ∣ w') : w' - w ≤ m - 2 := by
  have h1 := Int.mul_ediv_add_emod w m
  have h2 := Int.mul_ediv_add_emod w' m
  have r1 := Int.emod_nonneg w hm.ne'
  have r2 := Int.emod_lt_of_pos w' hm
  have r3 : w % m ≠ 0 := fun h => hw (Int.dvd_of_emod_eq_zero h)
  have r4 : w' % m ≠ 0 := fun h => hw' (Int.dvd_of_emod_eq_zero h)
  have r5 := Int.emod_nonneg w' hm.ne'
  have r6 := Int.emod_lt_of_pos w hm
  rw [hq] at h1
  generalize w % m = r at *
  generalize w' % m = r' at *
  generalize w' / m = q at *
  have : 1 ≤ r := by omega
  have : r' ≤ m - 1 := by omega
  linarith

/-- On `▱x`, `v_{i_k + j}` (`j = 1, 2`, `k = level U x`) moves by at most `2^{k+j} - 2`. -/
lemma piece_uLin_bound {U : OmegaU} (hU : HasTop U) {x z : Pt 3} (hz : z ∈ piece U x) {j : ℕ}
    (hj : j ∈ ({1, 2} : Finset ℕ)) :
    |uLin (levIdx (level U x + j)) z - uLin (levIdx (level U x + j)) x| ≤
      2 ^ (level U x + j) - 2 := by
  obtain ⟨hq, hnz⟩ := hz.2 j hj
  have hnx := ((mem_piece U hU x).2 j hj).2
  have hm : (0 : ℤ) < 2 ^ (level U x + j) := by positivity
  rw [abs_le]
  constructor
  · have := sub_le_of_ediv_eq hm hq hnz hnx
    linarith
  · have := sub_le_of_ediv_eq hm hq.symm hnx hnz
    linarith

/-- On `▱x`, every `v_l` moves by at most `2^{k+2}`, `k = level U x`. -/
lemma piece_uLin_bound' {U : OmegaU} (hU : HasTop U) {x z : Pt 3} (hz : z ∈ piece U x)
    (l : Fin 3) : |uLin l z - uLin l x| ≤ 2 ^ (level U x + 2) := by
  have h1 := piece_uLin_bound hU hz (j := 1) (by simp)
  have h2 := piece_uLin_bound hU hz (j := 2) (by simp)
  rw [levIdx_add_one] at h1
  rw [levIdx_add_two] at h2
  have hp : (2 : ℤ) ^ (level U x + 1) ≤ 2 ^ (level U x + 2) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  rcases fin3_cases (levIdx (level U x)) l with rfl | rfl | rfl
  · rw [hz.1, sub_self, abs_zero]; positivity
  · linarith
  · linarith

/-- `▱x` is finite. -/
lemma piece_finite {U : OmegaU} (hU : HasTop U) (x : Pt 3) : (piece U x).Finite := by
  refine (Set.Finite.pi (t := fun j => Set.Icc (x j - 2 ^ (level U x + 3))
    (x j + 2 ^ (level U x + 3))) fun j => Set.finite_Icc _ _).subset ?_
  intro z hz
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_const]
  intro j
  have e1 := two_mul_coord j z
  have e2 := two_mul_coord j x
  have b0 := abs_le.1 (piece_uLin_bound' hU hz j)
  have b1 := abs_le.1 (piece_uLin_bound' hU hz (j + 1))
  have b2 := abs_le.1 (piece_uLin_bound' hU hz (j + 2))
  have hp : (2 : ℤ) ^ (level U x + 3) = 2 * 2 ^ (level U x + 2) := by ring
  constructor <;> linarith [b0.1, b0.2, b1.1, b1.2, b2.1, b2.2]

/-- On `▱x`, `x_i - z_i ≤ 3 · 2^k - 2`, `k = level U x`, `i = i_k`. -/
lemma coord_sub_le {U : OmegaU} (hU : HasTop U) {x z : Pt 3} (hz : z ∈ piece U x) :
    x (levIdx (level U x)) - z (levIdx (level U x)) ≤ 3 * 2 ^ level U x - 2 := by
  have h1 := abs_le.1 (piece_uLin_bound hU hz (j := 1) (by simp))
  have h2 := abs_le.1 (piece_uLin_bound hU hz (j := 2) (by simp))
  rw [levIdx_add_one] at h1
  rw [levIdx_add_two] at h2
  have e1 := two_mul_coord (levIdx (level U x)) z
  have e2 := two_mul_coord (levIdx (level U x)) x
  have h0 := hz.1
  have p1 : (2 : ℤ) ^ (level U x + 1) = 2 * 2 ^ level U x := by ring
  have p2 : (2 : ℤ) ^ (level U x + 2) = 4 * 2 ^ level U x := by ring
  linarith [h1.1, h2.1]

/-- The coordinates of the sites of `▱x` are bounded below and attained: `ℓ_j` is a minimum. -/
lemma ellMin_mem {U : OmegaU} (hU : HasTop U) (x : Pt 3) (j : Fin 3) :
    ∃ z ∈ piece U x, z j = ellMin U x j :=
  Int.csInf_mem (s := (fun z : Pt 3 => z j) '' piece U x) ⟨x j, x, mem_piece U hU x, rfl⟩
    ((piece_finite hU x).image _).bddBelow

/-- `ℓ_j ≤ x_j`. -/
lemma ellMin_le {U : OmegaU} (hU : HasTop U) (x : Pt 3) (j : Fin 3) : ellMin U x j ≤ x j :=
  csInf_le ((piece_finite hU x).image _).bddBelow ⟨x, mem_piece U hU x, rfl⟩

end LevelsAux

/-- Step 1: `0 ≤ x_i - ℓ_i < 3 · 2^k`, where `k = level U x` and `i = i_k` (and `▱x` is finite and
nonempty, so `ℓ_i` is attained). -/
theorem piece_coord_bound (U : OmegaU) (hU : HasTop U) (x : Pt 3) :
    (piece U x).Finite ∧ 0 ≤ x (levIdx (level U x)) - ellMin U x (levIdx (level U x)) ∧
      x (levIdx (level U x)) - ellMin U x (levIdx (level U x)) < 3 * 2 ^ level U x := by
  obtain ⟨z, hz, hzl⟩ := ellMin_mem hU x (levIdx (level U x))
  have := coord_sub_le hU hz
  refine ⟨piece_finite hU x, sub_nonneg.2 (ellMin_le hU x _), ?_⟩
  rw [← hzl]
  linarith

/-! ## Helpers: the factors `amp K k = β^k (3+2√2)^{3(2^k-1)}` and `|h|` -/

namespace LevelsAux

/-- `amp K k > 0`. -/
lemma amp_pos {K : ℝ} (hK : 1 ≤ K) : ∀ k, 0 < amp K k
  | 0 => by simp [amp]
  | k + 1 => by
    show 0 < K * mu ^ (3 * 2 ^ k) * amp K k
    exact mul_pos (mul_pos (by linarith) (pow_pos mu_pos _)) (amp_pos hK k)

/-- `amp K k ≤ amp K (k + 1)`. -/
lemma amp_le_succ {K : ℝ} (hK : 1 ≤ K) (k : ℕ) : amp K k ≤ amp K (k + 1) := by
  show amp K k ≤ K * mu ^ (3 * 2 ^ k) * amp K k
  have h1 : 1 ≤ K * mu ^ (3 * 2 ^ k) :=
    one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ one_lt_mu.le)
  nlinarith [amp_pos hK k]

/-- `amp K k` is nondecreasing in `k`. -/
lemma amp_mono {K : ℝ} (hK : 1 ≤ K) : Monotone (amp K) :=
  monotone_nat_of_le_succ (amp_le_succ hK)

/-- `amp K k ≥ 1`. -/
lemma one_le_amp {K : ℝ} (hK : 1 ≤ K) (k : ℕ) : 1 ≤ amp K k :=
  le_of_eq_of_le (by simp [amp]) (amp_mono hK (Nat.zero_le k))

/-- `amp K (k + 1) / β = μ^{3·2^k} amp K k`. -/
lemma amp_succ_div {K : ℝ} (hK : 1 ≤ K) (k : ℕ) :
    amp K (k + 1) / K = mu ^ (3 * 2 ^ k) * amp K k := by
  show K * mu ^ (3 * 2 ^ k) * amp K k / K = _
  field_simp

/-- `|h(x)| = amp K k · μ^{x_i - ℓ_i}` on `HasTop`, `k = level U x`. -/
lemma abs_hLev {K : ℝ} (hK : 1 ≤ K) {U : OmegaU} (hU : HasTop U) (x : Pt 3) :
    |hLev K U x| = amp K (level U x) *
      mu ^ (x (levIdx (level U x)) - ellMin U x (levIdx (level U x))) := by
  rw [hLev, if_pos hU, abs_mul, abs_mul, abs_neg_one_zpow, mul_one, abs_of_pos (zpow_pos mu_pos _),
    abs_of_pos (amp_pos hK _)]

end LevelsAux

/-- Step 1: `amp K k ≤ |h(x)| < amp K (k + 1) / β`, `k = level U x`. -/
theorem hLev_bounds {K : ℝ} (hK : 1 ≤ K) (U : OmegaU) (hU : HasTop U) (x : Pt 3) :
    amp K (level U x) ≤ |hLev K U x| ∧ |hLev K U x| < amp K (level U x + 1) / K := by
  obtain ⟨-, h0, h1⟩ := piece_coord_bound U hU x
  have hA := amp_pos hK (level U x)
  rw [abs_hLev hK hU, amp_succ_div hK]
  constructor
  · exact le_mul_of_one_le_right hA.le (one_le_zpow₀ one_lt_mu.le h0)
  · rw [mul_comm (mu ^ _)]
    refine mul_lt_mul_of_pos_left ?_ hA
    rw [← zpow_natCast]
    exact zpow_lt_zpow_right₀ one_lt_mu (by push_cast; exact h1)

/-- Step 1: `|h| ≥ 1`. -/
theorem one_le_abs_hLev {K : ℝ} (hK : 1 ≤ K) (U : OmegaU) (x : Pt 3) : 1 ≤ |hLev K U x| := by
  by_cases hU : HasTop U
  · exact (one_le_amp hK _).trans (hLev_bounds hK U hU x).1
  · simp [hLev, hU]

/-- (5.4): if `y` was last marked in a later round than `x`, then `|h(x)| < β⁻¹ |h(y)|`. -/
theorem eq_5_5 {K : ℝ} (hK : 1 ≤ K) (U : OmegaU) (hU : HasTop U) {x y : Pt 3}
    (hxy : level U x < level U y) : |hLev K U x| < K⁻¹ * |hLev K U y| := by
  calc |hLev K U x| < amp K (level U x + 1) / K := (hLev_bounds hK U hU x).2
    _ ≤ amp K (level U y) / K :=
        div_le_div_of_nonneg_right (amp_mono hK (by omega)) (by linarith)
    _ ≤ |hLev K U y| / K := div_le_div_of_nonneg_right (hLev_bounds hK U hU y).1 (by linarith)
    _ = K⁻¹ * |hLev K U y| := by rw [div_eq_inv_mul]

/-! ## Helpers: translating the sites -/

namespace LevelsAux

/-- `ℓ_j ≤ z_j` on `▱x`. -/
lemma ellMin_le_of_mem {U : OmegaU} (hU : HasTop U) {x z : Pt 3} (hz : z ∈ piece U x)
    (j : Fin 3) : ellMin U x j ≤ z j :=
  csInf_le ((piece_finite hU x).image _).bddBelow ⟨z, hz, rfl⟩

/-- The shifted residue as an integer: `U_k - v_{i_k}(z)` modulo `2^k`. -/
lemma shiftU_val (z : Pt 3) (U : OmegaU) (k : ℕ) :
    ((shiftU z U k : ℕ) : ℤ) = (((U k : ℕ) : ℤ) - uLin (levIdx k) z) % 2 ^ k := by
  have h2 : (0 : ℤ) < ((2 ^ k : ℕ) : ℤ) := by positivity
  simp only [shiftU]
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ h2.ne')]
  push_cast; rfl

/-- `v_{i_k}(w) - U'_k = (v_{i_k}(w + z) - U_k) + 2^k q` with `U'_k` the shifted residue. -/
lemma shift_key (z : Pt 3) (U : OmegaU) (k : ℕ) (w : Pt 3) :
    uLin (levIdx k) w - ((shiftU z U k : ℕ) : ℤ) =
      (uLin (levIdx k) (w + z) - ((U k : ℕ) : ℤ)) +
        2 ^ k * ((((U k : ℕ) : ℤ) - uLin (levIdx k) z) / 2 ^ k) := by
  rw [shiftU_val, Int.emod_def, uLin_add]; ring

/-- `x` is marked for the shifted residues iff `x + z` is marked for `U`. -/
lemma marked_shiftU (z : Pt 3) (U : OmegaU) (k : ℕ) (x : Pt 3) :
    Marked (shiftU z U) k x ↔ Marked U k (x + z) := by
  unfold Marked; rw [shift_key]; exact dvd_add_left (dvd_mul_right _ _)

lemma hasTop_shiftU (z : Pt 3) (U : OmegaU) : HasTop (shiftU z U) ↔ HasTop U := by
  unfold HasTop; simp only [marked_shiftU]
  constructor
  · intro h x; simpa using h (x - z)
  · intro h x; exact h (x + z)

lemma level_shiftU (z : Pt 3) (U : OmegaU) (x : Pt 3) : level (shiftU z U) x = level U (x + z) := by
  simp only [level, marked_shiftU]

lemma sameCell_shiftU (z : Pt 3) (U : OmegaU) (k : ℕ) (x w : Pt 3) :
    sameCell (shiftU z U) k x w ↔ sameCell U k (x + z) (w + z) := by
  unfold sameCell
  refine and_congr (by rw [uLin_add, uLin_add]; constructor <;> intro h <;> linarith)
    (forall₂_congr fun j _ => and_congr ?_ (not_congr (marked_shiftU _ _ _ _)))
  rw [shift_key, shift_key, Int.add_mul_ediv_left _ _ (by positivity),
    Int.add_mul_ediv_left _ _ (by positivity), add_left_inj]

lemma mem_piece_shiftU (z : Pt 3) (U : OmegaU) (x w : Pt 3) :
    w ∈ piece (shiftU z U) x ↔ w + z ∈ piece U (x + z) := by
  show sameCell (shiftU z U) (level (shiftU z U) x) x w ↔
    sameCell U (level U (x + z)) (x + z) (w + z)
  rw [level_shiftU, sameCell_shiftU]

/-- Translating the sites translates the minima `ℓ_j`. -/
lemma ellMin_shiftU {U : OmegaU} (hU : HasTop U) (z x : Pt 3) (j : Fin 3) :
    ellMin (shiftU z U) x j = ellMin U (x + z) j - z j := by
  have hU' := (hasTop_shiftU z U).2 hU
  obtain ⟨v, hv, hvj⟩ := ellMin_mem hU (x + z) j
  apply le_antisymm
  · have hv' : v - z ∈ piece (shiftU z U) x := by
      rw [mem_piece_shiftU, sub_add_cancel]; exact hv
    have := ellMin_le_of_mem hU' hv' j
    rw [Pi.sub_apply, hvj] at this
    exact this
  · refine le_csInf ⟨x j, x, mem_piece _ hU' x, rfl⟩ ?_
    rintro _ ⟨w, hw, rfl⟩
    have := ellMin_le_of_mem hU ((mem_piece_shiftU z U x w).1 hw) j
    rw [Pi.add_apply] at this
    linarith

end LevelsAux

/-- Stationarity: translating the lattice by `z` amounts to replacing each `U_k` by
`U_k - v_{i_k}(z)` modulo `2^k`. -/
theorem hLev_shift (K : ℝ) (U : OmegaU) (z x : Pt 3) :
    hLev K U (x + z) = hLev K (shiftU z U) x := by
  by_cases hU : HasTop U
  · have hU' := (hasTop_shiftU z U).2 hU
    have e : ∀ i, (x + z) i - ellMin U (x + z) i = x i - (ellMin U (x + z) i - z i) := fun i => by
      rw [Pi.add_apply]; ring
    rw [hLev, hLev, if_pos hU, if_pos hU', level_shiftU, ellMin_shiftU hU, ellMin_shiftU hU, e, e]
  · have hU' : ¬ HasTop (shiftU z U) := fun h => hU ((hasTop_shiftU z U).1 h)
    rw [hLev, hLev, if_neg hU, if_neg hU']

/-! ## Helpers: the law of the residues and measurability -/

namespace LevelsAux

/-- The coordinate map `u ↦ u - v_{i_k}(z)` modulo `2^k` of `shiftU z`. -/
def shiftFin (z : Pt 3) (k : ℕ) (u : Fin (2 ^ k)) : Fin (2 ^ k) :=
  ⟨((((u : ℕ) : ℤ) - uLin (levIdx k) z) % ((2 ^ k : ℕ) : ℤ)).toNat, by
    have h2 : (0 : ℤ) < ((2 ^ k : ℕ) : ℤ) := by positivity
    have h1 := Int.emod_lt_of_pos (((u : ℕ) : ℤ) - uLin (levIdx k) z) h2
    have h0 := Int.emod_nonneg (((u : ℕ) : ℤ) - uLin (levIdx k) z) h2.ne'
    omega⟩

lemma shiftU_eq (z : Pt 3) : shiftU z = fun U k => shiftFin z k (U k) := rfl

/-- Each coordinate map of `shiftU z` is a bijection of `{0, …, 2^k - 1}`. -/
lemma shiftFin_bijective (z : Pt 3) (k : ℕ) : Function.Bijective (shiftFin z k) := by
  refine Finite.injective_iff_bijective.1 fun u u' h => ?_
  have h2 : (0 : ℤ) < ((2 ^ k : ℕ) : ℤ) := by positivity
  have hv := congrArg (fun a : Fin (2 ^ k) => ((a : ℕ) : ℤ)) h
  simp only [shiftFin, Int.toNat_of_nonneg (Int.emod_nonneg _ h2.ne')] at hv
  have hd : ((2 ^ k : ℕ) : ℤ) ∣ ((u' : ℕ) : ℤ) - ((u : ℕ) : ℤ) := by
    have := Int.ModEq.dvd hv
    rwa [show ((u' : ℕ) : ℤ) - uLin (levIdx k) z - (((u : ℕ) : ℤ) - uLin (levIdx k) z) =
      ((u' : ℕ) : ℤ) - ((u : ℕ) : ℤ) by ring] at this
  have hu : ((u : ℕ) : ℤ) < ((2 ^ k : ℕ) : ℤ) := by exact_mod_cast u.isLt
  have hu' : ((u' : ℕ) : ℤ) < ((2 ^ k : ℕ) : ℤ) := by exact_mod_cast u'.isLt
  have h0 := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_sub_lt_iff]; constructor <;> omega)
  exact Fin.ext (by omega)

/-- The uniform law on a finite set is invariant under bijections. -/
lemma uniform_map_bijective {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] {f : α → α} (hf : Function.Bijective f) :
    (PMF.uniformOfFintype α).toMeasure.map f = (PMF.uniformOfFintype α).toMeasure := by
  rw [PMF.toMeasure_map _ _ Measurable.of_discrete]
  congr 1
  ext b
  obtain ⟨a, rfl⟩ := hf.2 b
  rw [PMF.map_apply, tsum_eq_single a]
  · simp
  · intro a' ha'
    simp [hf.1.ne (Ne.symm ha')]

/-- `shiftU z` is measurable. -/
lemma measurable_shiftU (z : Pt 3) : Measurable (shiftU z) := by
  rw [shiftU_eq]
  exact measurable_pi_lambda _ fun k =>
    (measurable_of_countable (shiftFin z k)).comp (measurable_pi_apply k)

end LevelsAux

/-- Stationarity: the replacement preserves the law of `(U_k)_{k ≥ 0}`. -/
theorem PU_shiftU (z : Pt 3) : PU.map (shiftU z) = PU := by
  rw [shiftU_eq, PU, Measure.infinitePi_map_pi _ (fun k => measurable_of_countable (shiftFin z k))]
  congr 1
  funext k
  exact uniform_map_bijective (shiftFin_bijective z k)

namespace LevelsAux

/-- A function of finitely many residues `U_k`, `k ∈ s`, is measurable. -/
lemma measurable_of_eqOn_finset {β : Type*} [MeasurableSpace β] (s : Finset ℕ)
    {f : OmegaU → β} (hf : ∀ U U' : OmegaU, (∀ k ∈ s, U k = U' k) → f U = f U') :
    Measurable f := by
  classical
  let e : ((k : s) → Fin (2 ^ (k : ℕ))) → OmegaU := fun p k =>
    if h : k ∈ s then p ⟨k, h⟩ else ⟨0, by positivity⟩
  have hfe : f = (f ∘ e) ∘ s.restrict := by
    funext U
    exact hf _ _ fun k hk => by simp [e, hk, Finset.restrict]
  rw [hfe]
  exact (measurable_of_countable _).comp (Finset.measurable_restrict _)

/-- The event `HasTop` is measurable. -/
lemma measurableSet_hasTop : MeasurableSet {U : OmegaU | HasTop U} := by
  have : {U : OmegaU | HasTop U} = {U | ∀ x, ∃ N : ℕ, ∀ k, Marked U k x → k ≤ N} := rfl
  rw [this, measurableSet_setOf]
  exact Measurable.forall fun x => Measurable.exists fun N => Measurable.forall fun k =>
    (measurable_marked k x).imp measurable_const

/-- `level U x = n` in terms of the marks (`level U x = 0` when `x` is marked in infinitely many rounds). -/
lemma level_eq_iff (U : OmegaU) (x : Pt 3) (n : ℕ) :
    level U x = n ↔ (Marked U n x ∧ ∀ k, Marked U k x → k ≤ n) ∨
      ((¬ ∃ N, ∀ k, Marked U k x → k ≤ N) ∧ n = 0) := by
  by_cases hb : BddAbove {k | Marked U k x}
  · have hb' : ∃ N, ∀ k, Marked U k x → k ≤ N := hb
    simp only [hb', not_true_eq_false, false_and, or_false]
    constructor
    · rintro rfl; exact ⟨Nat.sSup_mem ⟨0, marked_zero U x⟩ hb, fun k hk => le_csSup hb hk⟩
    · rintro ⟨h1, h2⟩; exact IsGreatest.csSup_eq ⟨h1, fun k hk => h2 k hk⟩
  · have hb' : ¬ ∃ N, ∀ k, Marked U k x → k ≤ N := hb
    have h0 : level U x = 0 := by
      rw [level, csSup_of_not_bddAbove hb, csSup_empty]; rfl
    rw [h0]
    constructor
    · rintro rfl; exact Or.inr ⟨hb', rfl⟩
    · rintro (⟨-, h2⟩ | ⟨-, rfl⟩)
      · exact absurd ⟨n, h2⟩ hb'
      · rfl

/-- `level U x` is a measurable function of `(U_k)`. -/
lemma measurable_level (x : Pt 3) : Measurable fun U : OmegaU => level U x := by
  refine measurable_to_countable' fun n => ?_
  have : (fun U : OmegaU => level U x) ⁻¹' {n} =
      {U | (Marked U n x ∧ ∀ k, Marked U k x → k ≤ n) ∨
        ((¬ ∃ N, ∀ k, Marked U k x → k ≤ N) ∧ n = 0)} := by
    ext U; exact level_eq_iff U x n
  rw [this, measurableSet_setOf]
  have hb : ∀ N, Measurable fun U : OmegaU => ∀ k, Marked U k x → k ≤ N := fun N =>
    Measurable.forall fun k => (measurable_marked k x).imp measurable_const
  exact ((measurable_marked n x).and (hb n)).or
    ((Measurable.exists hb).not.and measurable_const)

/-- The value of `h(x)` when `level U x = n`. -/
def hAt (K : ℝ) (U : OmegaU) (x : Pt 3) (n : ℕ) : ℝ :=
  amp K n *
    (-1 : ℝ) ^ (x (levIdx n + 1) -
      sInf ((fun z : Pt 3 => z (levIdx n + 1)) '' {z | sameCell U n x z})) *
    mu ^ (x (levIdx n) - sInf ((fun z : Pt 3 => z (levIdx n)) '' {z | sameCell U n x z}))

/-- For fixed `level U x = n`, the value depends on `U_{n+1}` and `U_{n+2}` only. -/
lemma measurable_hAt (K : ℝ) (x : Pt 3) (n : ℕ) : Measurable fun U => hAt K U x n := by
  refine measurable_of_eqOn_finset {n + 1, n + 2} fun U U' h => ?_
  have : {z | sameCell U n x z} = {z | sameCell U' n x z} := by
    ext z
    simp only [Set.mem_setOf_eq, sameCell, Marked]
    refine and_congr Iff.rfl (forall₂_congr fun j hj => ?_)
    have hj' : n + j ∈ ({n + 1, n + 2} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj ⊢; omega
    rw [h _ hj']
  simp only [hAt, this]

end LevelsAux

/-- Stationarity: `h` is a measurable function of `(U_k)`. -/
theorem hLev_measurable (K : ℝ) (x : Pt 3) : Measurable fun U : OmegaU => hLev K U x := by
  have h2 : Measurable fun U : OmegaU => hAt K U x (level U x) :=
    (measurable_from_prod_countable_left (f := fun p : OmegaU × ℕ => hAt K p.1 x p.2)
      fun n => measurable_hAt K x n).comp (measurable_id.prodMk (measurable_level x))
  exact Measurable.ite measurableSet_hasTop h2 measurable_const

/-- Stationarity: `h` is stationary. -/
theorem hLev_stationary (K : ℝ) (z : Pt 3) :
    PU.map (fun U x => hLev K U (x + z)) = PU.map (hLev K) := by
  have hm : Measurable (hLev K) := measurable_pi_lambda _ (hLev_measurable K)
  have : (fun U x => hLev K U (x + z)) = hLev K ∘ shiftU z := by
    funext U x; exact hLev_shift K U z x
  rw [this, ← Measure.map_map hm (measurable_shiftU z), PU_shiftU]

end StationaryHarmonic.Lattice
