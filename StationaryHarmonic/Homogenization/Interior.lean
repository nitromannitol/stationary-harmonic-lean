import StationaryHarmonic.Homogenization.Defs
import StationaryHarmonic.LSA.Caccioppoli

/-!
# Section 2: the interior estimates (2.1)

Paper: Section 2, proof of Lemma 2.1, the display (2.1) and the
two sentences after it; Section 6.1 (the bounds of Delmotte used for the harmonic coordinates). The numbers in this file (Section 2, Lemma 2.1, (2.1), Section 6.1) are those of the text this proof was first written from, not of the paper.

The first estimate of (2.1) is the discrete Caccioppoli inequality of Benjamini–Duminil-Copin–
Kozma–Yadin (BDCKY), Proposition 12, whose cutoff proof is applied with a cutoff equal to one on
`Q_{t+1}`, supported in `Q_{t+w-1}`, with first differences at most `C/w`. The second comes from
the proof of Delmotte, Proposition 5.3 (a Moser iteration), applied to the subsolution `|g|` on balls
of radius comparable to `w`. (Delmotte's Harnack inequality and Proposition 6.2, used in Section 6.1,
are in `Harnack.lean`.) Here balls are boxes `x₀ + Q_n` (balls of the `ℓ^∞` metric); the Moser
iteration is stated for conductances in `[Λ⁻¹, Λ]`, since Section 6.1 uses it for the harmonic
coordinates (`Λ = 1` gives `ℤ^d`, where `condLap 1 u = 2d Δu`). Every statement is to be **proved**.

| Lean | Paper |
| --- | --- |
| `lapOp_apply` | `L = -2dΔ` (Section 3, first line) |
| `condLap_one` | unit conductances: `Σ_{y∼x} (u(y) - u(x)) = 2d Δu(x)` |
| `bdcky_prop_12` | BDCKY, Proposition 12, in the cutoff form its proof gives, on `ℤ^d` |
| `abs_subsolution` | "`|g|` is a subsolution, `𝓛|g| ≤ 0`, by the averaging equation" |
| `pow_subsolution` | powers `v^q`, `q ≥ 1`, of nonnegative subsolutions are subsolutions (Delmotte, proof of Prop. 5.3) |
| `sobolev_box` | a discrete Sobolev inequality on boxes |
| `caccioppoli_subsolution` | the Caccioppoli inequality for nonnegative subsolutions |
| `moser_step` | Delmotte, proof of Prop. 5.3: `φ(2ν, n) ≤ (C[1 + n²/h²])^{1/2} φ(2, n + h)` |
| `delmotte_5_3` | Delmotte, Prop. 5.3 (sign corrected): `max_{B'} v ≤ C φ(2, 2B')` for subsolutions `v ≥ 0` |
| `eq_2_1_caccioppoli` | (2.1), first estimate |
| `eq_2_1_linfty` | (2.1), second estimate |
| `eq_2_1` | (2.1) in the form `InteriorEstimates (lapOp d) C 4` |

## Proofs

* `bdcky_prop_12`, `caccioppoli_subsolution`: BDCKY's cutoff argument. Summation by parts
  (`Interior.sum_mul_condLap`) with `w = η² v` and a completed square give
  `Σ c ½(η_x² + η_y²)(v_y - v_x)² ≤ Σ c (η_y - η_x)² (v_y + v_x)²` (`Interior.cacc_core`) when
  `Σ η² v 𝓛v ≥ 0`; the cutoff is `Interior.cutoff`, a clamped linear function of `‖x - x₀‖_∞`.
* `sobolev_box`: for `d ≥ 2`, `ν = d/(d-1)`. The discrete Gagliardo–Nirenberg inequality
  `‖G‖_{d/(d-1)} ≤ Σ |∇G|` (`Interior.gns_l1`) is Mathlib's grid-lines lemma
  `MeasureTheory.lintegral_prod_lintegral_pow_le` with counting measure, after the one-dimensional
  bound `|G(x)| ≤ Σ_line |∇G|`. Applied to `G = f²`, with Cauchy–Schwarz and Hölder's inequality on
  the box, it gives the stated inequality. For `d = 1`, `ν = 2`, from `max f² ≤ Σ |∇ f²|`.
* `moser_step`: `sobolev_box` for `η v` and the cutoff bound, as in Delmotte's proof.
* `delmotte_5_3`: Delmotte's iteration, with radii `n + 2^k - 1` (`2^N ≤ n < 2^{N+1}`), gaps `2^k`
  and exponents `2ν^j`, `pow_subsolution` for `v^{ν^j}`, and `Interior.iterate_bound`.
* `eq_2_1_linfty`: `delmotte_5_3` with `Λ = 1` for `|g|` (a subsolution by `abs_subsolution`) on the
  box of radius `⌊(⌊t+w⌋ - ⌊t⌋ - 1)/2⌋` centred at the point.
-/

noncomputable section

open Finset

namespace StationaryHarmonic.Homogenization

open LSA

variable {d : ℕ}

/-- `L = -2dΔ`: `L u = -2d Δu` (Section 3, first line). -/
theorem lapOp_apply (u : Pt d → ℝ) (x : Pt d) :
    (lapOp d).apply u x = -(2 * (d : ℝ)) * discreteLaplacian u x := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [lapOp, discreteLaplacian, Op.OpAlg.apply_zero_op]
  · have h : (2 * (d : ℝ)) ≠ 0 := by positivity
    rw [lapOp, Op.apply_sum, Finset.sum_apply, discreteLaplacian, ← mul_assoc, neg_mul,
      mul_inv_cancel₀ h, neg_one_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Op.apply_sub, Op.apply_sub, Pi.sub_apply, Pi.sub_apply, Op.apply_single, Op.apply_single,
      Op.apply_single, add_zero, ← sub_eq_add_neg]
    ring

/-- With unit conductances, `Σ_{y ∼ x} (u(y) - u(x)) = 2d Δu(x)`. -/
theorem condLap_one (u : Pt d → ℝ) (x : Pt d) :
    condLap (fun _ _ => 1) u x = 2 * (d : ℝ) * discreteLaplacian u x := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [condLap, discreteLaplacian]
  · have h : (2 * (d : ℝ)) ≠ 0 := by positivity
    rw [discreteLaplacian, ← mul_assoc, mul_inv_cancel₀ h, one_mul, condLap]
    simp only [one_mul]

namespace Interior

/-! ### Neighbourhoods -/

theorem mem_nbhd_iff {U : Finset (Pt d)} {y : Pt d} :
    y ∈ nbhd U ↔ y ∈ U ∨ ∃ j, y - unitVec j ∈ U ∨ y + unitVec j ∈ U := by
  unfold nbhd
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
  refine or_congr Iff.rfl (exists_congr fun j => or_congr ?_ ?_)
  · constructor
    · rintro ⟨z, hz, rfl⟩; simpa using hz
    · intro h; exact ⟨y - unitVec j, h, by simp⟩
  · constructor
    · rintro ⟨z, hz, rfl⟩; simpa using hz
    · intro h; exact ⟨y + unitVec j, h, by simp⟩

theorem mem_nbhd_of_mem {U : Finset (Pt d)} {x : Pt d} (hx : x ∈ U) : x ∈ nbhd U :=
  mem_nbhd_iff.2 (Or.inl hx)

theorem add_mem_nbhd {U : Finset (Pt d)} {x : Pt d} (hx : x ∈ U) (j : Fin d) :
    x + unitVec j ∈ nbhd U :=
  mem_nbhd_iff.2 (Or.inr ⟨j, Or.inl (by simpa using hx)⟩)

theorem sub_mem_nbhd {U : Finset (Pt d)} {x : Pt d} (hx : x ∈ U) (j : Fin d) :
    x - unitVec j ∈ nbhd U :=
  mem_nbhd_iff.2 (Or.inr ⟨j, Or.inr (by simpa using hx)⟩)

theorem subset_nbhd (U : Finset (Pt d)) : U ⊆ nbhd U := fun _ hx => mem_nbhd_of_mem hx

/-- The tangent line inequality `t^q - s^q ≥ (q s^q / s)(t - s)` for `s > 0`, `t ≥ 0`, `q ≥ 1`
(Bernoulli's inequality). -/
theorem rpow_sub_rpow_ge {s t q : ℝ} (hs : 0 < s) (ht : 0 ≤ t) (hq : 1 ≤ q) :
    q * s ^ q / s * (t - s) ≤ t ^ q - s ^ q := by
  have hb := one_add_mul_self_le_rpow_one_add (s := t / s - 1) (by
    have : 0 ≤ t / s := div_nonneg ht hs.le
    linarith) hq
  rw [add_sub_cancel, Real.div_rpow ht hs.le] at hb
  have hsq : 0 < s ^ q := Real.rpow_pos_of_pos hs q
  rw [le_div_iff₀ hsq] at hb
  have e : q * s ^ q / s * (t - s) = (q * (t / s - 1)) * s ^ q := by
    field_simp
  rw [e]
  linarith


/-! ### Summation by parts and the cutoff Caccioppoli bound -/

/-- Reindexing a sum by a translation. -/
theorem sum_shift_eq {F : Pt d → ℝ} (a : Pt d) {A B : Finset (Pt d)}
    (hA : ∀ x, F x ≠ 0 → x ∈ A) (hB : ∀ x, F x ≠ 0 → x - a ∈ B) :
    ∑ y ∈ B, F (y + a) = ∑ x ∈ A, F x := by
  refine Finset.sum_bij_ne_zero (fun y _ _ => y + a) (fun y _ h => hA _ h)
    (fun y₁ _ _ y₂ _ _ h => add_right_cancel h)
    (fun x _ h => ⟨x - a, hB x h, by simpa using h, by simp⟩) (fun _ _ _ => rfl)

/-- Summation by parts: `Σ_S w 𝓛v = -Σ_{edges} c (w(y) - w(x)) (v(y) - v(x))` for `w`
vanishing off `S`. -/
theorem sum_mul_condLap (c : Pt d → Fin d → ℝ) (S : Finset (Pt d)) (w v : Pt d → ℝ)
    (hw : ∀ x ∉ S, w x = 0) :
    ∑ x ∈ S, w x * condLap c v x =
      -∑ x ∈ nbhd S, ∑ j, c x j * (w (x + unitVec j) - w x) * (v (x + unitVec j) - v x) := by
  unfold condLap
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (s := nbhd S), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp_rw [mul_add, Finset.sum_add_distrib]
  have h1 : ∑ x ∈ S, w x * (c x j * (v (x + unitVec j) - v x)) =
      ∑ x ∈ nbhd S, w x * (c x j * (v (x + unitVec j) - v x)) := by
    refine Finset.sum_subset (subset_nbhd S) fun x _ hx => ?_
    rw [hw x hx, zero_mul]
  have h2 := sum_shift_eq
    (F := fun x => w x * (c (x - unitVec j) j * (v (x - unitVec j) - v x))) (unitVec j)
    (A := S) (B := nbhd S)
    (fun x hx => by
      by_contra h
      exact hx (by rw [hw x h, zero_mul]))
    (fun x hx => by
      have : x ∈ S := by
        by_contra h
        exact hx (by rw [hw x h, zero_mul])
      exact sub_mem_nbhd this j)
  simp only [add_sub_cancel_right] at h2
  rw [h1, ← h2, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ => by ring

/-- The cutoff form of the Caccioppoli inequality: if `η` vanishes off `S` and
`Σ_S η² v 𝓛v ≥ 0`, then `Σ c ½(η_x² + η_y²)(v_y - v_x)² ≤ Σ c (η_y - η_x)² (v_y + v_x)²`, the
sums over the edges `{x, y = x + e_j}` with `x ∈ nbhd S`. -/
theorem cacc_core (c : Pt d → Fin d → ℝ) (hc : ∀ x j, 0 ≤ c x j) (S : Finset (Pt d))
    (η v : Pt d → ℝ) (hη : ∀ x ∉ S, η x = 0)
    (hsub : 0 ≤ ∑ x ∈ S, η x ^ 2 * v x * condLap c v x) :
    ∑ x ∈ nbhd S, ∑ j, c x j * ((η x ^ 2 + η (x + unitVec j) ^ 2) / 2) *
        (v (x + unitVec j) - v x) ^ 2 ≤
      ∑ x ∈ nbhd S, ∑ j, c x j * (η (x + unitVec j) - η x) ^ 2 *
        (v (x + unitVec j) + v x) ^ 2 := by
  have hid := sum_mul_condLap c S (fun x => η x ^ 2 * v x) v (fun x hx => by simp [hη x hx])
  have hE : ∑ x ∈ nbhd S, ∑ j, c x j * (η (x + unitVec j) ^ 2 * v (x + unitVec j) -
      η x ^ 2 * v x) * (v (x + unitVec j) - v x) ≤ 0 := by
    have : 0 ≤ -∑ x ∈ nbhd S, ∑ j, c x j * (η (x + unitVec j) ^ 2 * v (x + unitVec j) -
        η x ^ 2 * v x) * (v (x + unitVec j) - v x) := hid ▸ hsub
    linarith
  have hpt : ∀ x j, c x j * ((η x ^ 2 + η (x + unitVec j) ^ 2) / 2) *
      (v (x + unitVec j) - v x) ^ 2 ≤
      2 * (c x j * (η (x + unitVec j) ^ 2 * v (x + unitVec j) - η x ^ 2 * v x) *
        (v (x + unitVec j) - v x)) +
        c x j * (η (x + unitVec j) - η x) ^ 2 * (v (x + unitVec j) + v x) ^ 2 := by
    intro x j
    have hc' := hc x j
    generalize η x = a, η (x + unitVec j) = b, v x = p, v (x + unitVec j) = q
    have h : (a ^ 2 + b ^ 2) / 2 * (q - p) ^ 2 ≤
        2 * ((b ^ 2 * q - a ^ 2 * p) * (q - p)) + (b - a) ^ 2 * (q + p) ^ 2 := by
      nlinarith [sq_nonneg ((b + a) * (q - p) / 2 + (b - a) * (q + p)),
        sq_nonneg ((b - a) * (q - p))]
    have := mul_le_mul_of_nonneg_left h hc'
    nlinarith [this]
  calc _ ≤ ∑ x ∈ nbhd S, ∑ j, (2 * (c x j * (η (x + unitVec j) ^ 2 * v (x + unitVec j) -
          η x ^ 2 * v x) * (v (x + unitVec j) - v x)) +
          c x j * (η (x + unitVec j) - η x) ^ 2 * (v (x + unitVec j) + v x) ^ 2) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun j _ => hpt x j
    _ = 2 * ∑ x ∈ nbhd S, ∑ j, c x j * (η (x + unitVec j) ^ 2 * v (x + unitVec j) -
          η x ^ 2 * v x) * (v (x + unitVec j) - v x) +
        ∑ x ∈ nbhd S, ∑ j, c x j * (η (x + unitVec j) - η x) ^ 2 *
          (v (x + unitVec j) + v x) ^ 2 := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := by linarith

/-- `Σ_{edges} (η_y - η_x)² (u_x + u_y) ≤ 2d ε² Σ_{nbhd S} u` for `η` vanishing off `S` with
`|η_y - η_x| ≤ ε` and `u ≥ 0`. -/
theorem sum_cut_sq_le (S : Finset (Pt d)) (η u : Pt d → ℝ) (hη : ∀ x ∉ S, η x = 0) {ε : ℝ}
    (hε : ∀ x j, |η (x + unitVec j) - η x| ≤ ε) (hu : ∀ x, 0 ≤ u x) :
    ∑ x ∈ nbhd S, ∑ j, (η (x + unitVec j) - η x) ^ 2 * (u x + u (x + unitVec j)) ≤
      2 * d * ε ^ 2 * ∑ x ∈ nbhd S, u x := by
  have hsq : ∀ x j, (η (x + unitVec j) - η x) ^ 2 ≤ ε ^ 2 := fun x j => by
    have h0 := abs_nonneg (η (x + unitVec j) - η x)
    calc _ = |η (x + unitVec j) - η x| ^ 2 := (sq_abs _).symm
      _ ≤ ε ^ 2 := pow_le_pow_left₀ h0 (hε x j) 2
  simp_rw [mul_add, Finset.sum_add_distrib]
  have h1 : ∑ x ∈ nbhd S, ∑ j, (η (x + unitVec j) - η x) ^ 2 * u x ≤
      d * ε ^ 2 * ∑ x ∈ nbhd S, u x := by
    calc _ ≤ ∑ x ∈ nbhd S, ∑ _j : Fin d, ε ^ 2 * u x :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_right (hsq x j) (hu x)
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by ring
  have h2 : ∑ x ∈ nbhd S, ∑ j, (η (x + unitVec j) - η x) ^ 2 * u (x + unitVec j) ≤
      d * ε ^ 2 * ∑ x ∈ nbhd S, u x := by
    rw [Finset.sum_comm]
    calc _ ≤ ∑ _j : Fin d, ε ^ 2 * ∑ x ∈ nbhd S, u x := Finset.sum_le_sum fun j _ => ?_
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
    have hne : ∀ y, (η y - η (y - unitVec j)) ^ 2 * u y ≠ 0 → y ∈ S ∨ y - unitVec j ∈ S := by
      intro y hy
      by_contra h
      push Not at h
      apply hy
      rw [hη _ h.1, hη _ h.2]
      ring
    have := sum_shift_eq (F := fun y => (η y - η (y - unitVec j)) ^ 2 * u y) (unitVec j)
      (A := nbhd S) (B := nbhd S)
      (fun y hy => by
        rcases hne y hy with h | h
        · exact mem_nbhd_of_mem h
        · have := add_mem_nbhd h j
          rwa [sub_add_cancel] at this)
      (fun y hy => by
        rcases hne y hy with h | h
        · exact sub_mem_nbhd h j
        · exact mem_nbhd_of_mem h)
    simp only [add_sub_cancel_right] at this
    rw [this, Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right ?_ (hu y)
    have := hsq (y - unitVec j) j
    rwa [sub_add_cancel] at this
  linarith

/-! ### Boxes and the cutoff -/

theorem mem_boxAt_iff {x₀ x : Pt d} {n : ℕ} : x ∈ boxAt x₀ n ↔ ‖x - x₀‖ ≤ (n : ℝ) := by
  rw [← LSA.Cacc.mem_cube_iff_norm, boxAt, Finset.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · intro h
    exact ⟨x - x₀, h, by abel⟩

theorem boxAt_mono (x₀ : Pt d) {m m' : ℕ} (h : m ≤ m') : boxAt x₀ m ⊆ boxAt x₀ m' := by
  intro x hx
  rw [mem_boxAt_iff] at hx ⊢
  exact hx.trans (by exact_mod_cast h)

theorem nbhd_boxAt_subset (x₀ : Pt d) (m : ℕ) : nbhd (boxAt x₀ m) ⊆ boxAt x₀ (m + 1) := by
  intro y hy
  rw [mem_nbhd_iff] at hy
  rw [mem_boxAt_iff]
  push_cast
  rcases hy with hy | ⟨j, hy | hy⟩
  · rw [mem_boxAt_iff] at hy
    linarith
  · rw [mem_boxAt_iff] at hy
    have h1 := norm_sub_le (y - unitVec j - x₀) (-unitVec j)
    have h2 := LSA.Cacc.norm_unitVec_le j
    rw [norm_neg] at h1
    have e : y - unitVec j - x₀ - -unitVec j = y - x₀ := by abel
    rw [e] at h1
    linarith
  · rw [mem_boxAt_iff] at hy
    have h1 := norm_sub_le (y + unitVec j - x₀) (unitVec j)
    have h2 := LSA.Cacc.norm_unitVec_le j
    have e : y + unitVec j - x₀ - unitVec j = y - x₀ := by abel
    rw [e] at h1
    linarith

theorem card_cube (d n : ℕ) : (cube d n).card = (2 * n + 1) ^ d := by
  unfold cube
  simp only [Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  congr 1
  omega

theorem card_boxAt (x₀ : Pt d) (n : ℕ) : (boxAt x₀ n).card = (2 * n + 1) ^ d := by
  rw [boxAt, Finset.card_image_of_injective _ (add_right_injective x₀), card_cube]

/-- A site outside `Q_m` has sup norm at least `m + 1`. -/
theorem le_norm_of_not_mem_cube {m : ℕ} {y : Pt d} (h : y ∉ cube d m) : (m : ℝ) + 1 ≤ ‖y‖ := by
  simp only [cube, Fintype.mem_piFinset, Finset.mem_Icc, not_forall] at h
  obtain ⟨i, hi⟩ := h
  have h1 : (m : ℤ) + 1 ≤ |y i| := by
    rw [le_abs]
    omega
  calc (m : ℝ) + 1 ≤ |(y i : ℝ)| := by exact_mod_cast h1
    _ = ‖y i‖ := (Int.norm_eq_abs _).symm
    _ ≤ ‖y‖ := norm_le_pi_norm y i

theorem le_norm_of_not_mem_boxAt {x₀ x : Pt d} {m : ℕ} (h : x ∉ boxAt x₀ m) :
    (m : ℝ) + 1 ≤ ‖x - x₀‖ := by
  apply le_norm_of_not_mem_cube
  intro hc
  exact h (mem_boxAt_iff.2 (LSA.Cacc.mem_cube_iff_norm.1 hc))

/-- The cutoff `η(x) = max 0 (min 1 ((b - ‖x - x₀‖)/(b - a)))`: it equals `1` on `x₀ + Q_a`,
vanishes off `x₀ + Q_{b-1}`, and its first differences are at most `1/(b - a)`. -/
def cutoff (x₀ : Pt d) (a b : ℕ) (x : Pt d) : ℝ :=
  max 0 (min 1 (((b : ℝ) - ‖x - x₀‖) / ((b : ℝ) - a)))

theorem cutoff_nonneg (x₀ : Pt d) (a b : ℕ) (x : Pt d) : 0 ≤ cutoff x₀ a b x := le_max_left _ _

theorem cutoff_le_one (x₀ : Pt d) (a b : ℕ) (x : Pt d) : cutoff x₀ a b x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

theorem cutoff_eq_one {x₀ : Pt d} {a b : ℕ} (hab : a < b) {x : Pt d} (hx : x ∈ boxAt x₀ a) :
    cutoff x₀ a b x = 1 := by
  rw [mem_boxAt_iff] at hx
  have hba : (0 : ℝ) < (b : ℝ) - a := by
    have : (a : ℝ) < b := by exact_mod_cast hab
    linarith
  have h1 : 1 ≤ ((b : ℝ) - ‖x - x₀‖) / ((b : ℝ) - a) := by
    rw [le_div_iff₀ hba]; linarith
  rw [cutoff, min_eq_left h1, max_eq_right zero_le_one]

theorem cutoff_eq_zero {x₀ : Pt d} {a b : ℕ} (hab : a < b) {x : Pt d}
    (hx : x ∉ boxAt x₀ (b - 1)) : cutoff x₀ a b x = 0 := by
  have h := le_norm_of_not_mem_boxAt hx
  have hb : ((b - 1 : ℕ) : ℝ) + 1 = b := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hb] at h
  have hba : (0 : ℝ) < (b : ℝ) - a := by
    have : (a : ℝ) < b := by exact_mod_cast hab
    linarith
  have h1 : ((b : ℝ) - ‖x - x₀‖) / ((b : ℝ) - a) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) hba.le
  rw [cutoff, max_eq_left ((min_le_right _ _).trans h1)]

/-- The clamp `z ↦ max 0 (min 1 z)` is `1`-Lipschitz. -/
theorem abs_clamp_sub_le (z z' : ℝ) :
    |max 0 (min 1 z) - max 0 (min 1 z')| ≤ |z - z'| := by
  have h1 := le_abs_self (z - z')
  have h2 := neg_abs_le (z - z')
  rw [abs_le]
  simp only [max_def, min_def]
  split_ifs <;> constructor <;> linarith

theorem abs_cutoff_sub_le {x₀ : Pt d} {a b : ℕ} (hab : a < b) (x : Pt d) (j : Fin d) :
    |cutoff x₀ a b (x + unitVec j) - cutoff x₀ a b x| ≤ 1 / ((b : ℝ) - a) := by
  have hba : (0 : ℝ) < (b : ℝ) - a := by
    have : (a : ℝ) < b := by exact_mod_cast hab
    linarith
  refine (abs_clamp_sub_le _ _).trans ?_
  rw [← sub_div, abs_div, abs_of_pos hba]
  refine div_le_div_of_nonneg_right ?_ hba.le
  have h1 := abs_norm_sub_norm_le (x + unitVec j - x₀) (x - x₀)
  have e : x + unitVec j - x₀ - (x - x₀) = unitVec j := by abel
  rw [e] at h1
  have h2 := LSA.Cacc.norm_unitVec_le j
  have e2 : (b : ℝ) - ‖x + unitVec j - x₀‖ - ((b : ℝ) - ‖x - x₀‖) =
      -(‖x + unitVec j - x₀‖ - ‖x - x₀‖) := by ring
  rw [e2, abs_neg]
  linarith

/-- The cutoff from `x₀ + Q_n` to `x₀ + Q_{n+k+1}` vanishes off `x₀ + Q_{n+k}`. -/
theorem cutoff_vanish (x₀ : Pt d) (n k : ℕ) :
    ∀ x ∉ boxAt x₀ (n + k), cutoff x₀ n (n + k + 1) x = 0 := fun x hx =>
  cutoff_eq_zero (by omega) (by simpa using hx)

theorem abs_cutoff_sub_le' (x₀ : Pt d) (n k : ℕ) (x : Pt d) (j : Fin d) :
    |cutoff x₀ n (n + k + 1) (x + unitVec j) - cutoff x₀ n (n + k + 1) x| ≤ 1 / ((k : ℝ) + 1) := by
  have := abs_cutoff_sub_le (x₀ := x₀) (a := n) (b := n + k + 1) (by omega) x j
  convert this using 2
  push_cast; ring

/-- The cutoff error term: `Σ (η_y - η_x)² (v_y + v_x)² ≤ 4d (k+1)⁻² Σ_{x₀+Q_{n+k+1}} v²`. -/
theorem cut_T_le (x₀ : Pt d) (n k : ℕ) (v : Pt d → ℝ) :
    ∑ x ∈ nbhd (boxAt x₀ (n + k)), ∑ j,
        (cutoff x₀ n (n + k + 1) (x + unitVec j) - cutoff x₀ n (n + k + 1) x) ^ 2 *
          (v (x + unitVec j) + v x) ^ 2 ≤
      4 * d / ((k : ℝ) + 1) ^ 2 * ∑ x ∈ boxAt x₀ (n + k + 1), v x ^ 2 := by
  set η := cutoff x₀ n (n + k + 1)
  have hcut := sum_cut_sq_le (boxAt x₀ (n + k)) η (fun x => v x ^ 2) (cutoff_vanish x₀ n k)
    (abs_cutoff_sub_le' x₀ n k) (fun x => sq_nonneg (v x))
  have h1 : ∑ x ∈ nbhd (boxAt x₀ (n + k)), ∑ j,
        (η (x + unitVec j) - η x) ^ 2 * (v (x + unitVec j) + v x) ^ 2 ≤
      2 * ∑ x ∈ nbhd (boxAt x₀ (n + k)), ∑ j, (η (x + unitVec j) - η x) ^ 2 *
        (v x ^ 2 + v (x + unitVec j) ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have := sq_nonneg (η (x + unitVec j) - η x)
    nlinarith [sq_nonneg (v (x + unitVec j) - v x)]
  have h2 : ∑ x ∈ nbhd (boxAt x₀ (n + k)), v x ^ 2 ≤ ∑ x ∈ boxAt x₀ (n + k + 1), v x ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (nbhd_boxAt_subset x₀ (n + k))
      fun x _ _ => sq_nonneg _
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have e : 4 * (d : ℝ) / ((k : ℝ) + 1) ^ 2 = 2 * (2 * d * (1 / ((k : ℝ) + 1)) ^ 2) := by
    field_simp; ring
  rw [e]
  have h3 : 0 ≤ 2 * (d : ℝ) * (1 / ((k : ℝ) + 1)) ^ 2 := by positivity
  calc _ ≤ _ := h1
    _ ≤ 2 * (2 * d * (1 / ((k : ℝ) + 1)) ^ 2 * ∑ x ∈ nbhd (boxAt x₀ (n + k)), v x ^ 2) := by
        linarith
    _ ≤ _ := by
        rw [mul_assoc (2 : ℝ) (2 * (d : ℝ) * (1 / ((k : ℝ) + 1)) ^ 2)]
        gcongr

/-- The cutoff Caccioppoli bound for nonnegative subsolutions with conductances in `[Λ⁻¹, Λ]`:
`Σ ½(η_x² + η_y²)(v_y - v_x)² ≤ Λ² Σ (η_y - η_x)² (v_y + v_x)²`. -/
theorem cut_A_le {Λ : ℝ} (hΛ : 1 ≤ Λ) (c : Pt d → Fin d → ℝ) (hc : CondBounds Λ c) (x₀ : Pt d)
    (n k : ℕ) (v : Pt d → ℝ) (hv : ∀ y ∈ boxAt x₀ (n + k), 0 ≤ v y)
    (hsub : ∀ x ∈ boxAt x₀ (n + k), 0 ≤ condLap c v x) :
    ∑ x ∈ nbhd (boxAt x₀ (n + k)), ∑ j, ((cutoff x₀ n (n + k + 1) x ^ 2 +
        cutoff x₀ n (n + k + 1) (x + unitVec j) ^ 2) / 2) * (v (x + unitVec j) - v x) ^ 2 ≤
      Λ ^ 2 * ∑ x ∈ nbhd (boxAt x₀ (n + k)), ∑ j,
        (cutoff x₀ n (n + k + 1) (x + unitVec j) - cutoff x₀ n (n + k + 1) x) ^ 2 *
          (v (x + unitVec j) + v x) ^ 2 := by
  set η := cutoff x₀ n (n + k + 1)
  have hΛ0 : 0 < Λ := by linarith
  have hc0 : ∀ x j, 0 ≤ c x j := fun x j => (inv_nonneg.2 hΛ0.le).trans (hc x j).1
  have hs : 0 ≤ ∑ x ∈ boxAt x₀ (n + k), η x ^ 2 * v x * condLap c v x :=
    Finset.sum_nonneg fun x hx => mul_nonneg (mul_nonneg (sq_nonneg _) (hv x hx)) (hsub x hx)
  have hcore := cacc_core c hc0 (boxAt x₀ (n + k)) η v (cutoff_vanish x₀ n k) hs
  have hl : ∑ x ∈ nbhd (boxAt x₀ (n + k)), ∑ j, ((η x ^ 2 + η (x + unitVec j) ^ 2) / 2) *
        (v (x + unitVec j) - v x) ^ 2 ≤
      Λ * ∑ x ∈ nbhd (boxAt x₀ (n + k)), ∑ j, c x j * ((η x ^ 2 + η (x + unitVec j) ^ 2) / 2) *
        (v (x + unitVec j) - v x) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have h1 : 1 ≤ Λ * c x j := by
      have := (hc x j).1
      rw [inv_le_iff_one_le_mul₀ hΛ0] at this
      linarith
    have h2 : 0 ≤ ((η x ^ 2 + η (x + unitVec j) ^ 2) / 2) * (v (x + unitVec j) - v x) ^ 2 := by
      positivity
    nlinarith
  have hr : ∑ x ∈ nbhd (boxAt x₀ (n + k)), ∑ j, c x j * (η (x + unitVec j) - η x) ^ 2 *
        (v (x + unitVec j) + v x) ^ 2 ≤
      Λ * ∑ x ∈ nbhd (boxAt x₀ (n + k)), ∑ j, (η (x + unitVec j) - η x) ^ 2 *
        (v (x + unitVec j) + v x) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have h1 := (hc x j).2
    have h2 : 0 ≤ (η (x + unitVec j) - η x) ^ 2 * (v (x + unitVec j) + v x) ^ 2 := by positivity
    nlinarith
  calc _ ≤ _ := hl
    _ ≤ Λ * (Λ * ∑ x ∈ nbhd (boxAt x₀ (n + k)), ∑ j, (η (x + unitVec j) - η x) ^ 2 *
        (v (x + unitVec j) + v x) ^ 2) := by
        gcongr
        exact hcore.trans hr
    _ = _ := by ring

/-! ### The Sobolev inequality -/

theorem update_add_unitVec (x : Pt d) (i : Fin d) (t : ℤ) :
    Function.update x i t + unitVec i = Function.update x i (t + 1) := by
  ext k
  by_cases hk : k = i
  · subst hk; simp [unitVec]
  · simp [unitVec, hk]

/-- The one-dimensional bound: telescoping along the line through `x` in direction `e_i`. -/
theorem line_bound (G : Pt d → ℝ) (hfin : (Function.support G).Finite) (x : Pt d) (i : Fin d) :
    ∃ n : ℕ, |G x| ≤ ∑ k ∈ Finset.range n,
      |G (Function.update x i (x i + k) + unitVec i) - G (Function.update x i (x i + k))| := by
  set h : ℕ → ℝ := fun k => G (Function.update x i (x i + k)) with hh
  obtain ⟨n, hn⟩ : ∃ n : ℕ, h n = 0 := by
    by_contra hcon
    push Not at hcon
    apply Set.not_infinite.2 hfin
    refine Set.infinite_of_injective_forall_mem
      (f := fun k : ℕ => Function.update x i (x i + k)) ?_ hcon
    intro a b hab
    have := congr_fun hab i
    simpa using this
  refine ⟨n, ?_⟩
  have htel : ∑ k ∈ Finset.range n, (h (k + 1) - h k) = h n - h 0 := Finset.sum_range_sub h n
  have h0 : h 0 = G x := by simp [hh]
  have hsum : ∀ k : ℕ, G (Function.update x i (x i + k) + unitVec i) -
      G (Function.update x i (x i + k)) = h (k + 1) - h k := by
    intro k
    simp only [hh, update_add_unitVec]
    push_cast
    ring_nf
  calc |G x| = |∑ k ∈ Finset.range n, (h (k + 1) - h k)| := by
        rw [htel, hn, h0, zero_sub, abs_neg]
    _ ≤ ∑ k ∈ Finset.range n, |h (k + 1) - h k| := Finset.abs_sum_le_sum_abs _ _
    _ = _ := Finset.sum_congr rfl fun k _ => by rw [hsum]

open MeasureTheory in
/-- The discrete **Gagliardo–Nirenberg inequality** `‖G‖_{d/(d-1)} ≤ Σ_x Σ_j |G(x + e_j) - G(x)|`
for `d ≥ 2`, from the grid-lines lemma of Mathlib with counting measure. -/
theorem gns_l1 (hd : 2 ≤ d) (G : Pt d → ℝ) (s t : Finset (Pt d)) (hs : ∀ x ∉ s, G x = 0)
    (ht : ∀ x j, G (x + unitVec j) - G x ≠ 0 → x ∈ t) :
    ∑ x ∈ s, |G x| ^ ((d : ℝ) / (d - 1)) ≤
      (∑ x ∈ t, ∑ j, |G (x + unitVec j) - G x|) ^ ((d : ℝ) / (d - 1)) := by
  classical
  set g : Pt d → ℝ := fun x => ∑ j, |G (x + unitVec j) - G x| with hgdef
  have hg0 : ∀ x, 0 ≤ g x := fun x => Finset.sum_nonneg fun j _ => abs_nonneg _
  have hgt : ∀ x ∉ t, g x = 0 := by
    intro x hx
    refine Finset.sum_eq_zero fun j _ => ?_
    by_contra h
    exact hx (ht x j (abs_ne_zero.mp h))
  have hfin : (Function.support G).Finite :=
    s.finite_toSet.subset fun x hx => by
      by_contra h
      exact hx (hs x h)
  set F : Pt d → ENNReal := fun x => ENNReal.ofReal (g x) with hF
  set p : ℝ := (d : ℝ) / (d - 1) with hpdef
  have hd1 : (1 : ℝ) < d := by exact_mod_cast hd
  have hp0 : 0 < p := by rw [hpdef]; apply div_pos <;> linarith
  have hp : Real.HolderConjugate (Fintype.card (Fin d) : ℝ) p := by
    rw [Fintype.card_fin]; exact Real.HolderConjugate.conjExponent hd1
  let μ : Fin d → Measure ℤ := fun _ => Measure.count
  have hGL := lintegral_prod_lintegral_pow_le μ hp (f := F) (measurable_of_countable _)
  simp only [Fintype.card_fin] at hGL
  have hpi : ∀ H : Pt d → ENNReal, ∫⁻ x, H x ∂(Measure.pi μ) = ∑' x, H x := by
    intro H
    rw [lintegral_countable']
    congr 1
    ext x
    rw [Measure.pi_singleton]
    simp [μ]
  have hline : ∀ (x : Pt d) (i : Fin d),
      ∫⁻ t, F (Function.update x i t) ∂(μ i) = ∑' t, F (Function.update x i t) :=
    fun x i => lintegral_count _
  have hb : ∀ x i, ENNReal.ofReal |G x| ≤ ∫⁻ t, F (Function.update x i t) ∂(μ i) := by
    intro x i
    rw [hline]
    obtain ⟨n, hn⟩ := line_bound G hfin x i
    have h1 : |G x| ≤ ∑ k ∈ Finset.range n, g (Function.update x i (x i + k)) := by
      refine hn.trans (Finset.sum_le_sum fun k _ => ?_)
      exact Finset.single_le_sum (f := fun j => |G (Function.update x i (x i + k) + unitVec j) -
        G (Function.update x i (x i + k))|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    calc ENNReal.ofReal |G x| ≤ ENNReal.ofReal (∑ k ∈ Finset.range n,
          g (Function.update x i (x i + k))) := ENNReal.ofReal_le_ofReal h1
      _ = ∑ k ∈ Finset.range n, F (Function.update x i (x i + k)) :=
          ENNReal.ofReal_sum_of_nonneg fun k _ => hg0 _
      _ = ∑ t ∈ (Finset.range n).image (fun k : ℕ => x i + k), F (Function.update x i t) := by
          rw [Finset.sum_image]
          intro a _ b _ hab
          simpa using hab
      _ ≤ ∑' t, F (Function.update x i t) := ENNReal.sum_le_tsum _
  have hpt : ∀ x, ENNReal.ofReal (|G x| ^ p) ≤
      ∏ i, (∫⁻ t, F (Function.update x i t) ∂(μ i)) ^ ((1 : ℝ) / ((d : ℝ) - 1)) := by
    intro x
    have e : ENNReal.ofReal (|G x| ^ p) =
        ∏ _i : Fin d, (ENNReal.ofReal |G x|) ^ ((1 : ℝ) / ((d : ℝ) - 1)) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.rpow_natCast,
        ← ENNReal.rpow_mul, ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _)]
      · congr 1
        rw [hpdef]
        field_simp
      · positivity
    rw [e]
    exact Finset.prod_le_prod' fun i _ => ENNReal.rpow_le_rpow (hb x i) (by
      have : (0 : ℝ) < (d : ℝ) - 1 := by linarith
      positivity)
  have hL : ENNReal.ofReal (∑ x ∈ s, |G x| ^ p) =
      ∫⁻ x, ENNReal.ofReal (|G x| ^ p) ∂(Measure.pi μ) := by
    rw [hpi, ENNReal.ofReal_sum_of_nonneg (fun x _ => by positivity)]
    refine (tsum_eq_sum fun x hx => ?_).symm
    rw [hs x hx, abs_zero, Real.zero_rpow hp0.ne', ENNReal.ofReal_zero]
  have hR : ∫⁻ x, F x ∂(Measure.pi μ) = ENNReal.ofReal (∑ x ∈ t, g x) := by
    rw [hpi, ENNReal.ofReal_sum_of_nonneg (fun x _ => hg0 x)]
    refine tsum_eq_sum fun x hx => ?_
    rw [hF]
    simp only
    rw [hgt x hx, ENNReal.ofReal_zero]
  have hmain : ENNReal.ofReal (∑ x ∈ s, |G x| ^ p) ≤ ENNReal.ofReal ((∑ x ∈ t, g x) ^ p) := by
    rw [hL, ← ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun x _ => hg0 x) hp0.le, ← hR]
    exact (lintegral_mono hpt).trans hGL
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hmain

/-- A sum of nonnegative terms over `s` is at most the sum over `t` if the nonzero terms of `s`
lie in `t`. -/
theorem sum_le_sum_of_ne_zero' {α : Type*} {s t : Finset α} {φ : α → ℝ} (hφ : ∀ x, 0 ≤ φ x)
    (h : ∀ x ∈ s, φ x ≠ 0 → x ∈ t) : ∑ x ∈ s, φ x ≤ ∑ x ∈ t, φ x := by
  classical
  rw [← Finset.sum_filter_ne_zero]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ => hφ x
  intro x hx
  rw [Finset.mem_filter] at hx
  exact h x hx.1 hx.2

/-- Cauchy–Schwarz for double sums. -/
theorem double_sum_mul_sq_le (T : Finset (Pt d)) (a b : Pt d → Fin d → ℝ) :
    (∑ x ∈ T, ∑ j, a x j * b x j) ^ 2 ≤
      (∑ x ∈ T, ∑ j, a x j ^ 2) * ∑ x ∈ T, ∑ j, b x j ^ 2 := by
  have := Finset.sum_mul_sq_le_sq_mul_sq (T ×ˢ Finset.univ) (fun p => a p.1 p.2)
    (fun p => b p.1 p.2)
  simpa only [Finset.sum_product] using this

/-- The differences of `f²` vanish off the neighbourhood of a set off which `f` vanishes. -/
theorem sq_grad_vanish (B : Finset (Pt d)) (f : Pt d → ℝ) (hf : ∀ x ∉ B, f x = 0) :
    ∀ x j, f (x + unitVec j) ^ 2 - f x ^ 2 ≠ 0 → x ∈ nbhd B := by
  intro x j h
  by_cases hx : x ∈ B
  · exact mem_nbhd_of_mem hx
  · by_cases hy : x + unitVec j ∈ B
    · have := sub_mem_nbhd hy j
      rwa [add_sub_cancel_right] at this
    · exact absurd (by rw [hf x hx, hf _ hy]; ring) h

/-- `Σ_{edges} |f_y² - f_x²|` squared is at most `4d Σ_B f² · Σ_{edges} (f_y - f_x)²`. -/
theorem sob_cs (B : Finset (Pt d)) (f : Pt d → ℝ) (hf : ∀ x ∉ B, f x = 0) :
    (∑ x ∈ nbhd B, ∑ j, |f (x + unitVec j) ^ 2 - f x ^ 2|) ^ 2 ≤
      4 * d * (∑ x ∈ B, f x ^ 2) * ∑ x ∈ nbhd B, ∑ j, (f (x + unitVec j) - f x) ^ 2 := by
  have e : ∀ x j, |f (x + unitVec j) ^ 2 - f x ^ 2| =
      |f (x + unitVec j) - f x| * |f (x + unitVec j) + f x| := by
    intro x j
    rw [← abs_mul]
    congr 1
    ring
  simp_rw [e]
  refine (double_sum_mul_sq_le _ _ _).trans ?_
  simp_rw [sq_abs]
  have h1 : ∑ x ∈ nbhd B, ∑ j, (f (x + unitVec j) + f x) ^ 2 ≤ 4 * d * ∑ x ∈ B, f x ^ 2 := by
    have h2 : ∀ j, ∑ x ∈ nbhd B, f (x + unitVec j) ^ 2 = ∑ x ∈ B, f x ^ 2 := by
      intro j
      have := sum_shift_eq (F := fun x => f x ^ 2) (unitVec j) (A := B) (B := nbhd B)
        (fun x hx => by
          by_contra h
          exact hx (by rw [hf x h]; ring))
        (fun x hx => by
          have : x ∈ B := by
            by_contra h
            exact hx (by rw [hf x h]; ring)
          exact sub_mem_nbhd this j)
      exact this
    have h3 : ∑ x ∈ nbhd B, f x ^ 2 = ∑ x ∈ B, f x ^ 2 := by
      refine (Finset.sum_subset (subset_nbhd B) fun x _ hx => ?_).symm
      rw [hf x hx]; ring
    calc _ ≤ ∑ x ∈ nbhd B, ∑ j, 2 * (f (x + unitVec j) ^ 2 + f x ^ 2) :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun j _ => by
            nlinarith [sq_nonneg (f (x + unitVec j) - f x)]
      _ = 2 * (∑ j, ∑ x ∈ nbhd B, f (x + unitVec j) ^ 2 + ∑ _j : Fin d, ∑ x ∈ nbhd B, f x ^ 2) := by
          rw [Finset.sum_comm]
          simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = _ := by
          simp only [h2, h3, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hD : 0 ≤ ∑ x ∈ nbhd B, ∑ j, (f (x + unitVec j) - f x) ^ 2 :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  calc _ = (∑ x ∈ nbhd B, ∑ j, (f (x + unitVec j) - f x) ^ 2) *
        ∑ x ∈ nbhd B, ∑ j, (f (x + unitVec j) + f x) ^ 2 := rfl
    _ ≤ (∑ x ∈ nbhd B, ∑ j, (f (x + unitVec j) - f x) ^ 2) * (4 * d * ∑ x ∈ B, f x ^ 2) :=
        mul_le_mul_of_nonneg_left h1 hD
    _ = _ := by ring

/-- `Y ≤ K` from `Y² ≤ K Y` and `0 ≤ Y`, `0 ≤ K`. -/
theorem le_of_sq_le_mul {Y K : ℝ} (hY : 0 ≤ Y) (hK : 0 ≤ K) (h : Y ^ 2 ≤ K * Y) : Y ≤ K := by
  rcases hY.eq_or_lt with h0 | h0
  · rw [← h0]; exact hK
  · nlinarith

theorem sq_add_le_aux {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ 2 ≤ 2 * (b + 1) ^ 2 + 2 * a ^ 2 := by
  nlinarith [sq_nonneg (a - (b + 1))]

/-! ### The Moser iteration -/

theorem nbhd_mono {U V : Finset (Pt d)} (h : U ⊆ V) : nbhd U ⊆ nbhd V := by
  intro y hy
  rw [mem_nbhd_iff] at hy ⊢
  rcases hy with hy | ⟨j, hy | hy⟩
  · exact Or.inl (h hy)
  · exact Or.inr ⟨j, Or.inl (h hy)⟩
  · exact Or.inr ⟨j, Or.inr (h hy)⟩

theorem nbhd_singleton_subset {x₀ x : Pt d} {m : ℕ} (hx : x ∈ boxAt x₀ m) :
    nbhd {x} ⊆ boxAt x₀ (m + 1) :=
  (nbhd_mono (Finset.singleton_subset_iff.2 hx)).trans (nbhd_boxAt_subset x₀ m)

/-- `Σ_{i<N} (i+1) r^i ≤ (1 - r)⁻²` for `0 ≤ r < 1`. -/
theorem sum_succ_mul_pow_le {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (N : ℕ) :
    ∑ i ∈ Finset.range N, ((i : ℝ) + 1) * r ^ i ≤ 1 / (1 - r) ^ 2 := by
  have key : ∀ N : ℕ, (∑ i ∈ Finset.range N, ((i : ℝ) + 1) * r ^ i) * (1 - r) ^ 2 =
      1 - ((N : ℝ) + 1) * r ^ N + N * r ^ (N + 1) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, add_mul, ih]
      push_cast
      ring
  have hpos : 0 < (1 - r) ^ 2 := by
    have : 0 < 1 - r := by linarith
    positivity
  rw [le_div_iff₀ hpos, key]
  have h2 : r ^ (N + 1) ≤ r ^ N := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg h0 N) h1.le
  have h3 : (N : ℝ) * r ^ (N + 1) ≤ ((N : ℝ) + 1) * r ^ N := by
    have := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) N)
    nlinarith [pow_nonneg h0 N]
  linarith

/-- The iteration of Delmotte's proof of Proposition 5.3: if `B_{j+1} ≤ (D^{j+1})^{ν^{-j}} B_j` for
`j < N`, then `B_N ≤ D^{(ν/(ν-1))²} B_0`. -/
theorem iterate_bound {ν D : ℝ} (hν : 1 < ν) (hD : 1 ≤ D) (B : ℕ → ℝ) (N : ℕ)
    (hB0 : ∀ j, 0 ≤ B j) (hstep : ∀ j < N, B (j + 1) ≤ (D ^ (j + 1)) ^ (1 / ν ^ j) * B j) :
    B N ≤ D ^ ((ν / (ν - 1)) ^ 2) * B 0 := by
  have hν0 : 0 < ν := by linarith
  have hD0 : 0 < D := by linarith
  set r : ℝ := 1 / ν with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by rw [hr, div_lt_one hν0]; exact hν
  have claim : ∀ j ≤ N, B j ≤ D ^ (∑ i ∈ Finset.range j, ((i : ℝ) + 1) * r ^ i) * B 0 := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have h1 := hstep j (by omega)
      have h2 := ih (by omega)
      have e : (D ^ (j + 1)) ^ (1 / ν ^ j) = D ^ (((j : ℝ) + 1) * r ^ j) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hD0.le, hr, one_div_pow]
        push_cast
        ring_nf
      calc B (j + 1) ≤ D ^ (((j : ℝ) + 1) * r ^ j) * B j := by rw [← e]; exact h1
        _ ≤ D ^ (((j : ℝ) + 1) * r ^ j) * (D ^ (∑ i ∈ Finset.range j, ((i : ℝ) + 1) * r ^ i) *
            B 0) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = _ := by rw [Finset.sum_range_succ, Real.rpow_add hD0]; ring
  have hS : ∑ i ∈ Finset.range N, ((i : ℝ) + 1) * r ^ i ≤ (ν / (ν - 1)) ^ 2 := by
    refine (sum_succ_mul_pow_le hr0 hr1 N).trans (le_of_eq ?_)
    rw [hr]
    have : ν - 1 ≠ 0 := by linarith
    field_simp
  calc B N ≤ _ := claim N le_rfl
    _ ≤ D ^ ((ν / (ν - 1)) ^ 2) * B 0 :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hD hS) (hB0 0)

/-! ### Floors -/

theorem boxAt_zero (n : ℕ) : boxAt (0 : Pt d) n = cube d n := by
  ext x
  rw [mem_boxAt_iff, sub_zero, LSA.Cacc.mem_cube_iff_norm]

/-- The gap between `Q_⌊t⌋` and `Q_⌊t+w⌋`: `⌊t + w⌋ - ⌊t⌋ > w - 1`. -/
theorem floor_gap {t w : ℝ} (ht : 0 ≤ t) :
    (⌊t⌋₊ : ℝ) ≤ t ∧ t + w - 1 < (⌊t + w⌋₊ : ℝ) := by
  refine ⟨Nat.floor_le ht, ?_⟩
  have := Nat.lt_floor_add_one (t + w)
  linarith

end Interior

open Interior

/-- **BDCKY, Proposition 12** (reverse Poincaré inequality), on `ℤ^d` with unit conductances
(`ν(y, z) = 1`, `ν(y) = 2d`), in the form its cutoff proof gives: if `g` is harmonic at every point
of a finite set `U`, `φ` vanishes off `U` and `|φ(y) - φ(z)| ≤ ε` for `y ∼ z`, then
`Σ_{edges {y,z}} ½(φ_y² + φ_z²)(g_z - g_y)² ≤ 4ε² Σ_y g_y² ν(y)`, the last sum over `U` and its
neighbours. (BDCKY take `φ = 1` on `B_x(n)`, `φ = 0` off `B_x(2n - 1)`, `ε = 1/n`.) -/
theorem bdcky_prop_12 (U : Finset (Pt d)) (φ : Pt d → ℝ) (ε : ℝ) (hφU : ∀ x ∉ U, φ x = 0)
    (hφε : ∀ x j, |φ (x + unitVec j) - φ x| ≤ ε) (g : Pt d → ℝ)
    (hg : ∀ x ∈ U, discreteLaplacian g x = 0) :
    ∑ x ∈ nbhd U, ∑ j, (φ x ^ 2 + φ (x + unitVec j) ^ 2) / 2 * (g (x + unitVec j) - g x) ^ 2 ≤
      4 * ε ^ 2 * ∑ x ∈ nbhd U, 2 * (d : ℝ) * g x ^ 2 := by
  have hsub : 0 ≤ ∑ x ∈ U, φ x ^ 2 * g x * condLap (fun _ _ => 1) g x := by
    refine le_of_eq (Finset.sum_eq_zero fun x hx => ?_).symm
    rw [condLap_one, hg x hx, mul_zero, mul_zero]
  have hcore := cacc_core (fun _ _ => 1) (fun _ _ => zero_le_one) U φ g hφU hsub
  simp only [one_mul] at hcore
  have hcut := sum_cut_sq_le U φ (fun x => g x ^ 2) hφU hφε (fun x => sq_nonneg (g x))
  have hR : ∑ x ∈ nbhd U, ∑ j, (φ (x + unitVec j) - φ x) ^ 2 * (g (x + unitVec j) + g x) ^ 2 ≤
      2 * ∑ x ∈ nbhd U, ∑ j, (φ (x + unitVec j) - φ x) ^ 2 *
        (g x ^ 2 + g (x + unitVec j) ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have := sq_nonneg (φ (x + unitVec j) - φ x)
    nlinarith [sq_nonneg (g (x + unitVec j) - g x)]
  have hg0 : 0 ≤ ∑ x ∈ nbhd U, g x ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
  have : ∑ x ∈ nbhd U, 2 * (d : ℝ) * g x ^ 2 = 2 * d * ∑ x ∈ nbhd U, g x ^ 2 := by
    rw [Finset.mul_sum]
  rw [this]
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  nlinarith [sq_nonneg ε, mul_nonneg (mul_nonneg hd0 (sq_nonneg ε)) hg0]

/-- `|g|` is a subsolution where `g` is harmonic: if `Σ_{y∼x} c(x,y)(g(y) - g(x)) = 0` with
`c ≥ 0`, then `Σ_{y∼x} c(x,y)(|g(y)| - |g(x)|) ≥ 0` (in Delmotte's convention `𝓛|g| ≤ 0`). -/
theorem abs_subsolution (c : Pt d → Fin d → ℝ) (hc : ∀ x j, 0 ≤ c x j) (g : Pt d → ℝ) (x : Pt d)
    (hg : condLap c g x = 0) : 0 ≤ condLap c (fun y => |g y|) x := by
  obtain ⟨s, hs1, hs2⟩ : ∃ s : ℝ, |g x| = s * g x ∧ ∀ y : ℝ, s * y ≤ |y| := by
    rcases le_total 0 (g x) with h | h
    · exact ⟨1, by rw [abs_of_nonneg h, one_mul], fun y => by rw [one_mul]; exact le_abs_self y⟩
    · exact ⟨-1, by rw [abs_of_nonpos h]; ring, fun y => by rw [neg_one_mul]; exact neg_le_abs y⟩
  have key : s * condLap c g x ≤ condLap c (fun y => |g y|) x := by
    unfold condLap
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    simp only
    rw [hs1]
    have h1 := hs2 (g (x + unitVec j))
    have h2 := hs2 (g (x - unitVec j))
    have h3 := hc x j
    have h4 := hc (x - unitVec j) j
    have e : s * (c x j * (g (x + unitVec j) - g x) + c (x - unitVec j) j *
        (g (x - unitVec j) - g x)) = c x j * (s * g (x + unitVec j) - s * g x) +
          c (x - unitVec j) j * (s * g (x - unitVec j) - s * g x) := by ring
    rw [e]
    gcongr
  rw [hg, mul_zero] at key
  exact key


/-- Powers `v^q`, `q ≥ 1`, of a nonnegative subsolution are subsolutions (by Jensen's inequality);
Delmotte applies this to `u^{r/2}`, `r ≥ 2`, in the proof of Proposition 5.3. -/
theorem pow_subsolution (c : Pt d → Fin d → ℝ) (hc : ∀ x j, 0 ≤ c x j) (v : Pt d → ℝ) (x : Pt d)
    (hv : ∀ y ∈ nbhd {x}, 0 ≤ v y) (hx : 0 ≤ condLap c v x) {q : ℝ} (hq : 1 ≤ q) :
    0 ≤ condLap c (fun y => v y ^ q) x := by
  have hx0 : 0 ≤ v x := hv x (mem_nbhd_of_mem (Finset.mem_singleton_self x))
  have hp : ∀ j, 0 ≤ v (x + unitVec j) := fun j => hv _ (add_mem_nbhd (Finset.mem_singleton_self x) j)
  have hm : ∀ j, 0 ≤ v (x - unitVec j) := fun j => hv _ (sub_mem_nbhd (Finset.mem_singleton_self x) j)
  have hq0 : q ≠ 0 := by linarith
  rcases hx0.eq_or_lt with h0 | hpos
  · unfold condLap
    refine Finset.sum_nonneg fun j _ => ?_
    simp only [← h0, Real.zero_rpow hq0, sub_zero]
    have := hc x j
    have := hc (x - unitVec j) j
    have := Real.rpow_nonneg (hp j) q
    have := Real.rpow_nonneg (hm j) q
    positivity
  · set K := q * v x ^ q / v x with hK
    have hK0 : 0 ≤ K := by positivity
    have key : K * condLap c v x ≤ condLap c (fun y => v y ^ q) x := by
      unfold condLap
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      simp only
      have h1 := rpow_sub_rpow_ge hpos (hp j) hq
      have h2 := rpow_sub_rpow_ge hpos (hm j) hq
      have h3 := hc x j
      have h4 := hc (x - unitVec j) j
      rw [mul_add, ← mul_assoc, ← mul_assoc, mul_comm K, mul_comm K, mul_assoc, mul_assoc]
      exact add_le_add (mul_le_mul_of_nonneg_left h1 h3) (mul_le_mul_of_nonneg_left h2 h4)
    exact (mul_nonneg hK0 hx).trans key

/-- A discrete **Sobolev inequality on boxes**: for some `ν > 1` and every `f` vanishing off the box
`B = x₀ + Q_n`, `(Σ_B |f|^{2ν})^{1/ν} ≤ C n² |Q_n|^{1/ν - 1} Σ_{edges} |∇f|²`, i.e.
`(|B|⁻¹ Σ_B |f|^{2ν})^{1/ν} ≤ C n² |B|⁻¹ Σ |∇f|²`. -/
theorem sobolev_box (hd : 1 ≤ d) :
    ∃ ν : ℝ, 1 < ν ∧ ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 1 ≤ n → ∀ (x₀ : Pt d) (f : Pt d → ℝ),
      (∀ x ∉ boxAt x₀ n, f x = 0) →
      (∑ x ∈ boxAt x₀ n, |f x| ^ (2 * ν)) ^ (1 / ν) ≤
        C * (n : ℝ) ^ 2 * ((cube d n).card : ℝ) ^ (1 / ν - 1) *
          ∑ x ∈ nbhd (boxAt x₀ n), ∑ j, (f (x + unitVec j) - f x) ^ 2 := by
  rcases Nat.lt_or_ge 1 d with h2 | h1
  · have hd1 : (1 : ℝ) < d := by exact_mod_cast h2
    have hdm : (0 : ℝ) < (d : ℝ) - 1 := by linarith
    have hν1 : 1 < (d : ℝ) / (d - 1) := by rw [one_lt_div hdm]; linarith
    refine ⟨(d : ℝ) / (d - 1), hν1, 36 * d, by positivity, fun n hn x₀ f hf => ?_⟩
    set ν : ℝ := (d : ℝ) / (d - 1) with hν
    have hν0 : 0 < ν := by linarith
    set B := boxAt x₀ n with hB
    set D := ∑ x ∈ nbhd B, ∑ j, (f (x + unitVec j) - f x) ^ 2 with hDdef
    set P := ∑ x ∈ B, f x ^ 2 with hPdef
    set Y := ∑ x ∈ nbhd B, ∑ j, |f (x + unitVec j) ^ 2 - f x ^ 2| with hYdef
    set Z := ∑ x ∈ B, |f x| ^ (2 * ν) with hZdef
    have hD0 : 0 ≤ D := Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun j _ => sq_nonneg _
    have hY0 : 0 ≤ Y := Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun j _ => abs_nonneg _
    have hZ0 : 0 ≤ Z := Finset.sum_nonneg fun x _ => by positivity
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hZ : Z = ∑ x ∈ B, |f x ^ 2| ^ ν := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Real.rpow_mul (abs_nonneg _), Real.rpow_two, abs_pow]
    have hGN : Z ≤ Y ^ ν := by
      rw [hZ]
      exact gns_l1 h2 (fun x => f x ^ 2) B (nbhd B) (fun x hx => by simp [hf x hx])
        (sq_grad_vanish B f hf)
    have hX : Z ^ (1 / ν) ≤ Y := by
      calc Z ^ (1 / ν) ≤ (Y ^ ν) ^ (1 / ν) := Real.rpow_le_rpow hZ0 hGN (by positivity)
        _ = Y := by rw [← Real.rpow_mul hY0, mul_one_div_cancel hν0.ne', Real.rpow_one]
    have hHol : P ≤ Z ^ (1 / ν) * (2 * n + 1) := by
      have hc : ν.HolderConjugate d := (Real.HolderConjugate.conjExponent hd1).symm
      have := Real.inner_le_Lp_mul_Lq (s := B) (f := fun x => f x ^ 2) (g := fun _ => (1 : ℝ)) hc
      simp only [mul_one, abs_one, Real.one_rpow, Finset.sum_const, nsmul_eq_mul] at this
      rw [hZ]
      refine this.trans (le_of_eq ?_)
      congr 1
      rw [hB, card_boxAt]
      push_cast
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_one_div_cancel (by positivity),
        Real.rpow_one]
    have hcs := sob_cs B f hf
    have hY : Y ≤ 4 * d * (2 * n + 1) * D := by
      refine le_of_sq_le_mul hY0 (by positivity) ?_
      calc Y ^ 2 ≤ 4 * d * P * D := hcs
        _ ≤ 4 * d * (Y * (2 * n + 1)) * D := by
            gcongr
            exact hHol.trans (by gcongr)
        _ = _ := by ring
    have hcard : ((cube d n).card : ℝ) ^ (1 / ν - 1) = ((2 : ℝ) * n + 1)⁻¹ := by
      rw [card_cube]
      push_cast
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_neg_one]
      congr 1
      rw [hν]
      field_simp
      ring
    rw [hcard]
    have h3 : (2 : ℝ) * n + 1 ≤ 3 * n := by linarith
    have h4 : 4 * (d : ℝ) * (2 * (n : ℝ) + 1) ≤ 36 * (d : ℝ) * (n : ℝ) ^ 2 * (2 * (n : ℝ) + 1)⁻¹ := by
      rw [le_mul_inv_iff₀ (by positivity)]
      have : (2 * (n : ℝ) + 1) ^ 2 ≤ 9 * n ^ 2 := by nlinarith
      nlinarith [Nat.cast_nonneg (α := ℝ) d]
    calc Z ^ (1 / ν) ≤ Y := hX
      _ ≤ 4 * d * (2 * n + 1) * D := hY
      _ ≤ _ := mul_le_mul_of_nonneg_right h4 hD0
  · obtain rfl : d = 1 := le_antisymm h1 hd
    refine ⟨2, by norm_num, 36, by norm_num, fun n hn x₀ f hf => ?_⟩
    set B := boxAt x₀ n with hB
    set D := ∑ x ∈ nbhd B, ∑ j, (f (x + unitVec j) - f x) ^ 2 with hDdef
    set P := ∑ x ∈ B, f x ^ 2 with hPdef
    set Y := ∑ x ∈ nbhd B, ∑ j, |f (x + unitVec j) ^ 2 - f x ^ 2| with hYdef
    have hD0 : 0 ≤ D := Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun j _ => sq_nonneg _
    have hY0 : 0 ≤ Y := Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun j _ => abs_nonneg _
    have hP0 : 0 ≤ P := Finset.sum_nonneg fun x _ => sq_nonneg _
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hlin : ∀ x, f x ^ 2 ≤ Y := by
      intro x
      have hfin : (Function.support (fun y => f y ^ 2)).Finite :=
        B.finite_toSet.subset fun y hy => by
          by_contra h
          exact hy (by simp [hf y h])
      obtain ⟨m, hm⟩ := line_bound (fun y => f y ^ 2) hfin x 0
      set g : Pt 1 → ℝ := fun y => ∑ j, |f (y + unitVec j) ^ 2 - f y ^ 2| with hg
      have hg0 : ∀ y, 0 ≤ g y := fun y => Finset.sum_nonneg fun j _ => abs_nonneg _
      calc f x ^ 2 = |f x ^ 2| := (abs_of_nonneg (sq_nonneg _)).symm
        _ ≤ _ := hm
        _ ≤ ∑ k ∈ Finset.range m, g (Function.update x 0 (x 0 + k)) :=
            Finset.sum_le_sum fun k _ => Finset.single_le_sum
              (f := fun j => |f (Function.update x 0 (x 0 + k) + unitVec j) ^ 2 -
                f (Function.update x 0 (x 0 + k)) ^ 2|) (fun j _ => abs_nonneg _)
              (Finset.mem_univ 0)
        _ = ∑ y ∈ (Finset.range m).image (fun k : ℕ => Function.update x 0 (x 0 + k)), g y := by
            rw [Finset.sum_image]
            intro a _ b _ hab
            have := congr_fun hab 0
            simpa using this
        _ ≤ ∑ y ∈ nbhd B, g y := by
            refine sum_le_sum_of_ne_zero' hg0 fun y _ hy => ?_
            obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
            exact sq_grad_vanish B f hf y j (abs_ne_zero.mp hj)
    have hcardB : ((B.card : ℕ) : ℝ) = 2 * n + 1 := by
      rw [hB, card_boxAt]; push_cast; ring
    have hPY : P ≤ (2 * n + 1) * Y := by
      calc P ≤ ∑ _x ∈ B, Y := Finset.sum_le_sum fun x _ => hlin x
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hcardB]
    have hcs : Y ^ 2 ≤ 4 * P * D := by
      have := sob_cs B f hf
      simp only [Nat.cast_one, mul_one] at this
      exact this
    have hY : Y ≤ 4 * (2 * (n : ℝ) + 1) * D := by
      refine le_of_sq_le_mul hY0 (mul_nonneg (by positivity) hD0) ?_
      calc Y ^ 2 ≤ 4 * P * D := hcs
        _ ≤ 4 * ((2 * n + 1) * Y) * D :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPY (by norm_num)) hD0
        _ = _ := by ring
    set Q := ∑ x ∈ B, |f x| ^ ((2 : ℝ) * 2) with hQ
    have hQe : Q = ∑ x ∈ B, f x ^ 2 * f x ^ 2 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [show (2 : ℝ) * 2 = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [show |f x| ^ 4 = (|f x| ^ 2) ^ 2 by ring, sq_abs]
      ring
    have hQ1 : Q ≤ Y * P := by
      rw [hQe, hPdef, Finset.mul_sum]
      exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hlin x) (sq_nonneg _)
    have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun x _ => by positivity
    have hcard : ((cube 1 n).card : ℝ) ^ (1 / (2 : ℝ) - 1) = ((2 * n + 1 : ℝ) ^ (1 / (2 : ℝ)))⁻¹ := by
      rw [card_cube, ← Real.rpow_neg (by positivity)]
      push_cast
      norm_num
    rw [hcard]
    clear_value Q D P Y
    simp only [← Real.sqrt_eq_rpow]
    have hs : 0 < Real.sqrt (2 * n + 1) := Real.sqrt_pos.2 (by positivity)
    have hss : Real.sqrt (2 * n + 1) ^ 2 = 2 * n + 1 := Real.sq_sqrt (by positivity)
    have hR0 : 0 ≤ 36 * (n : ℝ) ^ 2 * (Real.sqrt (2 * n + 1))⁻¹ * D :=
      mul_nonneg (by positivity) hD0
    rw [← Real.sqrt_sq hR0]
    apply Real.sqrt_le_sqrt
    have hQ2 : Q ≤ 16 * (2 * (n : ℝ) + 1) ^ 3 * D ^ 2 := by
      calc Q ≤ Y * P := hQ1
        _ ≤ Y * ((2 * n + 1) * Y) := mul_le_mul_of_nonneg_left hPY hY0
        _ = (2 * n + 1) * Y ^ 2 := by ring
        _ ≤ (2 * n + 1) * (4 * (2 * (n : ℝ) + 1) * D) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hY0 hY 2) (by positivity)
        _ = 16 * (2 * (n : ℝ) + 1) ^ 3 * D ^ 2 := by ring
    have e : (36 * (n : ℝ) ^ 2 * (Real.sqrt (2 * n + 1))⁻¹ * D) ^ 2 =
        1296 * (n : ℝ) ^ 4 * D ^ 2 / (2 * n + 1) := by
      rw [mul_pow, mul_pow, mul_pow, inv_pow, hss]
      ring
    rw [e, le_div_iff₀ (by positivity)]
    have h3 : (2 * (n : ℝ) + 1) ≤ 3 * n := by linarith
    have h4 : (2 * (n : ℝ) + 1) ^ 4 ≤ 81 * (n : ℝ) ^ 4 := by
      have := pow_le_pow_left₀ (by positivity) h3 4
      nlinarith [this]
    have hD2 : 0 ≤ D ^ 2 := sq_nonneg D
    have h5 : 0 < 2 * (n : ℝ) + 1 := by positivity
    calc Q * (2 * n + 1) ≤ 16 * (2 * (n : ℝ) + 1) ^ 3 * D ^ 2 * (2 * n + 1) :=
          mul_le_mul_of_nonneg_right hQ2 h5.le
      _ = 16 * (2 * (n : ℝ) + 1) ^ 4 * D ^ 2 := by ring
      _ ≤ 16 * (81 * (n : ℝ) ^ 4) * D ^ 2 := by gcongr
      _ = _ := by ring


/-- The **Caccioppoli inequality for nonnegative subsolutions** with conductances in `[Λ⁻¹, Λ]`:
`Σ_{x ∈ x₀+Q_n} Σ_j (v(x + e_j) - v(x))² ≤ (C/h²) Σ_{x₀+Q_{n+h}} v²`. -/
theorem caccioppoli_subsolution (hd : 1 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c : Pt d → Fin d → ℝ), CondBounds Λ c → ∀ (x₀ : Pt d) (n h : ℕ), 1 ≤ h →
      ∀ v : Pt d → ℝ, (∀ y ∈ boxAt x₀ (n + h + 1), 0 ≤ v y) →
      (∀ x ∈ boxAt x₀ (n + h), 0 ≤ condLap c v x) →
      ∑ x ∈ boxAt x₀ n, ∑ j, (v (x + unitVec j) - v x) ^ 2 ≤
        C / (h : ℝ) ^ 2 * ∑ x ∈ boxAt x₀ (n + h), v x ^ 2 := by
  have hΛ0 : 0 < Λ := by linarith
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  refine ⟨8 * d * Λ ^ 2, by positivity, fun c hc x₀ n h hh v hv hsub => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
  set η := cutoff x₀ n (n + k + 1)
  have hv' : ∀ y ∈ boxAt x₀ (n + k), 0 ≤ v y := fun y hy => hv y (boxAt_mono x₀ (by omega) hy)
  have hsub' : ∀ x ∈ boxAt x₀ (n + k), 0 ≤ condLap c v x :=
    fun x hx => hsub x (boxAt_mono x₀ (by omega) hx)
  have hA := cut_A_le hΛ c hc x₀ n k v hv' hsub'
  have hT := cut_T_le x₀ n k v
  have hlow : ∑ x ∈ boxAt x₀ n, ∑ j, (v (x + unitVec j) - v x) ^ 2 ≤
      2 * ∑ x ∈ nbhd (boxAt x₀ (n + k)), ∑ j, ((η x ^ 2 + η (x + unitVec j) ^ 2) / 2) *
        (v (x + unitVec j) - v x) ^ 2 := by
    rw [Finset.mul_sum]
    calc _ ≤ ∑ x ∈ boxAt x₀ n, 2 * ∑ j, ((η x ^ 2 + η (x + unitVec j) ^ 2) / 2) *
          (v (x + unitVec j) - v x) ^ 2 := by
          refine Finset.sum_le_sum fun x hx => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun j _ => ?_
          have h1 : η x = 1 := cutoff_eq_one (by omega) hx
          rw [h1]
          nlinarith [sq_nonneg (η (x + unitVec j)), sq_nonneg (v (x + unitVec j) - v x),
            mul_nonneg (sq_nonneg (η (x + unitVec j))) (sq_nonneg (v (x + unitVec j) - v x))]
      _ ≤ _ := by
          refine Finset.sum_le_sum_of_subset_of_nonneg
            ((boxAt_mono x₀ (Nat.le_add_right n k)).trans (subset_nbhd _)) fun x _ _ => ?_
          refine mul_nonneg zero_le_two (Finset.sum_nonneg fun j _ => ?_)
          positivity
  have e : (n + (k + 1) : ℕ) = n + k + 1 := by omega
  rw [e]
  push_cast
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have e2 : 8 * (d : ℝ) * Λ ^ 2 / ((k : ℝ) + 1) ^ 2 = 2 * Λ ^ 2 * (4 * d / ((k : ℝ) + 1) ^ 2) := by
    field_simp; ring
  rw [e2]
  calc _ ≤ _ := hlow
    _ ≤ 2 * (Λ ^ 2 * (4 * d / ((k : ℝ) + 1) ^ 2 * ∑ x ∈ boxAt x₀ (n + k + 1), v x ^ 2)) := by
        gcongr
        exact hA.trans (by gcongr)
    _ = _ := by ring

/-- **Delmotte, proof of Proposition 5.3**, the step `φ(2ν, n) ≤ (C[1 + n²/h²])^{1/2} φ(2, n + h)`
for nonnegative subsolutions, where `φ(p, n) = (|x₀+Q_n|⁻¹ Σ_{x₀+Q_n} v^p)^{1/p}` (counting
measure, equivalent to Delmotte's measure for conductances in `[Λ⁻¹, Λ]`), and `1 ≤ h ≤ n`. -/
theorem moser_step (hd : 1 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ ν : ℝ, 1 < ν ∧ ∃ C : ℝ, 0 < C ∧ ∀ (c : Pt d → Fin d → ℝ), CondBounds Λ c →
      ∀ (x₀ : Pt d) (n h : ℕ), 1 ≤ h → h ≤ n →
      ∀ v : Pt d → ℝ, (∀ y ∈ boxAt x₀ (n + h + 1), 0 ≤ v y) →
      (∀ x ∈ boxAt x₀ (n + h), 0 ≤ condLap c v x) →
      ((((boxAt x₀ n).card : ℝ))⁻¹ * ∑ x ∈ boxAt x₀ n, v x ^ (2 * ν)) ^ (1 / (2 * ν)) ≤
        Real.sqrt (C * (1 + (n : ℝ) ^ 2 / (h : ℝ) ^ 2)) *
          Real.sqrt ((((boxAt x₀ (n + h)).card : ℝ))⁻¹ * ∑ x ∈ boxAt x₀ (n + h), v x ^ 2) := by
  obtain ⟨ν, hν1, CS, hCS, hsob⟩ := sobolev_box hd
  have hΛ0 : 0 < Λ := by linarith
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  set K₁ : ℝ := 4 * d * (2 * Λ ^ 2 + 1) with hK₁
  have hK₁0 : 0 < K₁ := by positivity
  refine ⟨ν, hν1, 2 * 6 ^ d * CS * K₁, by positivity, fun c hc x₀ n h hh hhn v hv hsub => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
  have hν0 : 0 < ν := by linarith
  have e1 : n + (k + 1) = n + k + 1 := by omega
  rw [e1]
  set η := cutoff x₀ n (n + k + 1) with hη
  set f : Pt d → ℝ := fun x => η x * v x with hfdef
  have hf : ∀ x ∉ boxAt x₀ (n + k), f x = 0 := fun x hx => by
    simp only [hfdef, hη, cutoff_vanish x₀ n k x hx, zero_mul]
  have hS := hsob (n + k) (by omega) x₀ f hf
  have hv' : ∀ y ∈ boxAt x₀ (n + k), 0 ≤ v y := fun y hy => hv y (boxAt_mono x₀ (by omega) hy)
  have hsub' : ∀ x ∈ boxAt x₀ (n + k), 0 ≤ condLap c v x :=
    fun x hx => hsub x (boxAt_mono x₀ (by omega) hx)
  have hA := cut_A_le hΛ c hc x₀ n k v hv' hsub'
  have hT := cut_T_le x₀ n k v
  set Y := ∑ x ∈ boxAt x₀ (n + k + 1), v x ^ 2 with hYdef
  have hY0 : 0 ≤ Y := Finset.sum_nonneg fun x _ => sq_nonneg _
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  -- the gradient of `η v`
  have hgrad : ∑ x ∈ nbhd (boxAt x₀ (n + k)), ∑ j, (f (x + unitVec j) - f x) ^ 2 ≤
      K₁ / ((k : ℝ) + 1) ^ 2 * Y := by
    have hpt : ∀ x j, (f (x + unitVec j) - f x) ^ 2 ≤
        2 * ((η x ^ 2 + η (x + unitVec j) ^ 2) / 2 * (v (x + unitVec j) - v x) ^ 2) +
          (η (x + unitVec j) - η x) ^ 2 * (v (x + unitVec j) + v x) ^ 2 := by
      intro x j
      simp only [hfdef]
      generalize η x = a, η (x + unitVec j) = b, v x = p, v (x + unitVec j) = q
      nlinarith [sq_nonneg ((a + b) * (q - p) / 2 - (b - a) * (q + p) / 2),
        sq_nonneg ((a - b) * (q - p)), sq_nonneg ((b - a) * (q + p))]
    set A := ∑ x ∈ nbhd (boxAt x₀ (n + k)), ∑ j, (η x ^ 2 + η (x + unitVec j) ^ 2) / 2 *
      (v (x + unitVec j) - v x) ^ 2 with hAdef
    set T := ∑ x ∈ nbhd (boxAt x₀ (n + k)), ∑ j, (η (x + unitVec j) - η x) ^ 2 *
      (v (x + unitVec j) + v x) ^ 2 with hTdef
    have hT0 : 0 ≤ T := Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun j _ => by positivity
    calc _ ≤ ∑ x ∈ nbhd (boxAt x₀ (n + k)), ∑ j,
          (2 * ((η x ^ 2 + η (x + unitVec j) ^ 2) / 2 * (v (x + unitVec j) - v x) ^ 2) +
            (η (x + unitVec j) - η x) ^ 2 * (v (x + unitVec j) + v x) ^ 2) :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun j _ => hpt x j
      _ = 2 * A + T := by
          simp only [hAdef, hTdef, Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ 2 * (Λ ^ 2 * T) + T := by linarith
      _ = (2 * Λ ^ 2 + 1) * T := by ring
      _ ≤ (2 * Λ ^ 2 + 1) * (4 * d / ((k : ℝ) + 1) ^ 2 * Y) := by gcongr
      _ = _ := by rw [hK₁]; ring
  -- the left side
  set Z := ∑ x ∈ boxAt x₀ n, v x ^ (2 * ν) with hZdef
  have hZ0 : 0 ≤ Z := Finset.sum_nonneg fun x hx =>
    Real.rpow_nonneg (hv x (boxAt_mono x₀ (by omega) hx)) _
  have hZle : Z ≤ ∑ x ∈ boxAt x₀ (n + k), |f x| ^ (2 * ν) := by
    calc Z = ∑ x ∈ boxAt x₀ n, |f x| ^ (2 * ν) := by
          refine Finset.sum_congr rfl fun x hx => ?_
          have h1 : η x = 1 := cutoff_eq_one (by omega) hx
          simp only [hfdef, h1, one_mul]
          rw [abs_of_nonneg (hv x (boxAt_mono x₀ (by omega) hx))]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (boxAt_mono x₀ (by omega))
          fun x _ _ => by positivity
  have hZ1 : Z ^ (1 / ν) ≤ CS * ((n + k : ℕ) : ℝ) ^ 2 *
      ((cube d (n + k)).card : ℝ) ^ (1 / ν - 1) * (K₁ / ((k : ℝ) + 1) ^ 2 * Y) := by
    calc Z ^ (1 / ν) ≤ (∑ x ∈ boxAt x₀ (n + k), |f x| ^ (2 * ν)) ^ (1 / ν) :=
          Real.rpow_le_rpow hZ0 hZle (by positivity)
      _ ≤ _ := hS
      _ ≤ _ := by gcongr
  -- cardinalities
  set N₀ : ℝ := ((boxAt x₀ n).card : ℝ) with hN₀
  set N' : ℝ := ((cube d (n + k)).card : ℝ) with hN'
  set N₁ : ℝ := ((boxAt x₀ (n + k + 1)).card : ℝ) with hN₁
  have hN₀e : N₀ = (2 * (n : ℝ) + 1) ^ d := by rw [hN₀, card_boxAt]; push_cast; ring
  have hN'e : N' = (2 * ((n : ℝ) + k) + 1) ^ d := by rw [hN', card_cube]; push_cast; ring
  have hN₁e : N₁ = (2 * ((n : ℝ) + k + 1) + 1) ^ d := by rw [hN₁, card_boxAt]; push_cast; ring
  clear_value N₀ N' N₁ Y Z K₁
  have hN₀0 : 0 < N₀ := by rw [hN₀e]; positivity
  have hN'0 : 0 < N' := by rw [hN'e]; positivity
  have hN₁0 : 0 < N₁ := by rw [hN₁e]; positivity
  have hkn : (k : ℝ) + 1 ≤ n := by exact_mod_cast hhn
  have hr1 : 1 ≤ N₀⁻¹ * N' := by
    rw [le_inv_mul_iff₀ hN₀0, mul_one, hN₀e, hN'e]
    gcongr
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have hr2 : N₀⁻¹ * N' ≤ 2 ^ d := by
    rw [inv_mul_le_iff₀ hN₀0, hN₀e, hN'e, ← mul_pow]
    gcongr
    linarith
  have hr3 : N'⁻¹ ≤ 3 ^ d * N₁⁻¹ := by
    have h1 : N₁ ≤ 3 ^ d * N' := by
      rw [hN₁e, hN'e, ← mul_pow]
      gcongr
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    have h2 := inv_anti₀ hN₁0 h1
    have h3 : N'⁻¹ = 3 ^ d * (3 ^ d * N')⁻¹ := by
      rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    rw [h3]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have hW : (N₀⁻¹) ^ (1 / ν) * N' ^ (1 / ν - 1) ≤ 6 ^ d * N₁⁻¹ := by
    rw [Real.rpow_sub_one hN'0.ne', mul_div_assoc', ← Real.mul_rpow (inv_nonneg.2 hN₀0.le) hN'0.le,
      div_eq_mul_inv]
    have h1 : (N₀⁻¹ * N') ^ (1 / ν) ≤ 2 ^ d := by
      refine (Real.rpow_le_self_of_one_le hr1 ?_).trans hr2
      rw [div_le_one hν0]; linarith
    calc (N₀⁻¹ * N') ^ (1 / ν) * N'⁻¹ ≤ 2 ^ d * (3 ^ d * N₁⁻¹) := by
          gcongr
      _ = _ := by rw [← mul_assoc, ← mul_pow]; norm_num
  have hnk : ((n + k : ℕ) : ℝ) ^ 2 / ((k : ℝ) + 1) ^ 2 ≤
      2 * (1 + (n : ℝ) ^ 2 / ((k : ℝ) + 1) ^ 2) := by
    rw [div_le_iff₀ (by positivity)]
    have e : 2 * (1 + (n : ℝ) ^ 2 / ((k : ℝ) + 1) ^ 2) * ((k : ℝ) + 1) ^ 2 =
        2 * ((k : ℝ) + 1) ^ 2 + 2 * n ^ 2 := by
      field_simp
    rw [e]
    push_cast
    have := sq_add_le_aux (Nat.cast_nonneg (α := ℝ) n) (Nat.cast_nonneg (α := ℝ) k)
    linarith
  -- the inner bound
  have hN₀i : 0 ≤ N₀⁻¹ := inv_nonneg.2 hN₀0.le
  have hW0 : 0 ≤ (N₀⁻¹) ^ (1 / ν) * N' ^ (1 / ν - 1) :=
    mul_nonneg (Real.rpow_nonneg hN₀i _) (Real.rpow_nonneg hN'0.le _)
  have ha : 0 ≤ CS * K₁ * Y := mul_nonneg (mul_nonneg hCS.le hK₁0.le) hY0
  have hq : 0 ≤ 2 * (1 + (n : ℝ) ^ 2 / ((k : ℝ) + 1) ^ 2) := by positivity
  have hinner : (N₀⁻¹ * Z) ^ (1 / ν) ≤
      2 * 6 ^ d * CS * K₁ * (1 + (n : ℝ) ^ 2 / ((k : ℝ) + 1) ^ 2) * (N₁⁻¹ * Y) := by
    rw [Real.mul_rpow hN₀i hZ0]
    calc (N₀⁻¹) ^ (1 / ν) * Z ^ (1 / ν) ≤ (N₀⁻¹) ^ (1 / ν) * (CS * ((n + k : ℕ) : ℝ) ^ 2 *
          N' ^ (1 / ν - 1) * (K₁ / ((k : ℝ) + 1) ^ 2 * Y)) :=
          mul_le_mul_of_nonneg_left hZ1 (Real.rpow_nonneg hN₀i _)
      _ = CS * K₁ * Y * (((n + k : ℕ) : ℝ) ^ 2 / ((k : ℝ) + 1) ^ 2) *
          ((N₀⁻¹) ^ (1 / ν) * N' ^ (1 / ν - 1)) := by ring
      _ ≤ CS * K₁ * Y * (2 * (1 + (n : ℝ) ^ 2 / ((k : ℝ) + 1) ^ 2)) * (6 ^ d * N₁⁻¹) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hnk ha) hW hW0 (mul_nonneg ha hq)
      _ = _ := by ring
  -- take square roots
  have hNZ : 0 ≤ N₀⁻¹ * Z := mul_nonneg hN₀i hZ0
  have hsq : (N₀⁻¹ * Z) ^ (1 / (2 * ν)) = Real.sqrt ((N₀⁻¹ * Z) ^ (1 / ν)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hNZ]
    congr 1
    field_simp
  have hC0 : 0 ≤ 2 * 6 ^ d * CS * K₁ * (1 + (n : ℝ) ^ 2 / (((k + 1 : ℕ) : ℝ)) ^ 2) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hCS.le) hK₁0.le) (by positivity)
  rw [hsq, ← Real.sqrt_mul hC0]
  apply Real.sqrt_le_sqrt
  push_cast
  calc _ ≤ _ := hinner
    _ = _ := by ring


/-- **Delmotte, Proposition 5.3**, with the sign of the printed hypothesis corrected (the paper,
Section 2): a nonnegative subsolution `v` on `2B' = x₀ + Q_{2n}` satisfies
`max_{B'} v ≤ C φ(2, 2B')`, `φ(2, 2B') = (|2B'|⁻¹ Σ_{2B'} v²)^{1/2}`, for conductances in
`[Λ⁻¹, Λ]`. -/
theorem delmotte_5_3 (hd : 1 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c : Pt d → Fin d → ℝ), CondBounds Λ c → ∀ (x₀ : Pt d) (n : ℕ), 1 ≤ n →
      ∀ v : Pt d → ℝ, (∀ y ∈ boxAt x₀ (2 * n + 1), 0 ≤ v y) →
      (∀ x ∈ boxAt x₀ (2 * n), 0 ≤ condLap c v x) →
      ∀ x ∈ boxAt x₀ n, v x ≤
        C * Real.sqrt ((((boxAt x₀ (2 * n)).card : ℝ))⁻¹ * ∑ y ∈ boxAt x₀ (2 * n), v y ^ 2) := by
  obtain ⟨ν, hν1, CM, hCM, hmoser⟩ := moser_step hd hΛ
  have hν0 : 0 < ν := by linarith
  set D : ℝ := 128 * CM + 4 with hD
  have hD1 : 1 ≤ D := by linarith
  set S : ℝ := (ν / (ν - 1)) ^ 2 with hS
  set Kc : ℝ := 2 + 1 / (ν - 1) with hKc
  have hKc0 : 0 ≤ Kc := by
    have : 0 < ν - 1 := by linarith
    positivity
  set C2 : ℝ := 2 ^ ((d : ℝ) * Kc) * D ^ S * 2 ^ d with hC2
  have hC20 : 0 < C2 := by positivity
  refine ⟨Real.sqrt C2, Real.sqrt_pos.2 hC20, fun c hc x₀ n hn v hv hsub x hx => ?_⟩
  have hΛ0 : 0 < Λ := by linarith
  have hc0 : ∀ y j, 0 ≤ c y j := fun y j => (inv_nonneg.2 hΛ0.le).trans (hc y j).1
  obtain ⟨N, hN1, hN2⟩ : ∃ N : ℕ, 2 ^ N ≤ n ∧ n < 2 ^ (N + 1) :=
    ⟨Nat.log 2 n, Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by norm_num) n⟩
  -- the radii `R k = n + 2^k - 1`
  set R : ℕ → ℕ := fun k => n - 1 + 2 ^ k with hRdef
  have hR : ∀ k, R (k + 1) = R k + 2 ^ k := fun k => by simp only [hRdef, pow_succ]; ring
  have hR0 : R 0 = n := by simp only [hRdef, pow_zero]; omega
  have hRle : ∀ k ≤ N, R k ≤ 2 * n - 1 := by
    intro k hk
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) hk
    simp only [hRdef]
    omega
  have hRge : ∀ k, n ≤ R k := fun k => by
    have := Nat.one_le_two_pow (n := k)
    simp only [hRdef]
    omega
  have hRpow : ∀ k, 2 ^ k ≤ R k := fun k => by simp only [hRdef]; omega
  clear_value R
  have hvR : ∀ k ≤ N, ∀ y ∈ boxAt x₀ (R k + 1), 0 ≤ v y := fun k hk y hy =>
    hv y (boxAt_mono x₀ (by have := hRle k hk; omega) hy)
  -- the quantities `A_j = φ(2ν^j, R_{N-j})^{2ν^j}` and `B_j = φ(2ν^j, R_{N-j})^2`
  set A : ℕ → ℝ := fun j => (((boxAt x₀ (R (N - j))).card : ℝ))⁻¹ *
    ∑ y ∈ boxAt x₀ (R (N - j)), v y ^ (2 * ν ^ j) with hAdef
  set B : ℕ → ℝ := fun j => A j ^ (1 / ν ^ j) with hBdef
  have hA0 : ∀ j, 0 ≤ A j := fun j => mul_nonneg (by positivity)
    (Finset.sum_nonneg fun y hy => Real.rpow_nonneg (hvR (N - j) (Nat.sub_le N j) y
      (boxAt_mono x₀ (Nat.le_succ _) hy)) _)
  have hB0 : ∀ j, 0 ≤ B j := fun j => Real.rpow_nonneg (hA0 j) _
  have hstep : ∀ j < N, B (j + 1) ≤ (D ^ (j + 1)) ^ (1 / ν ^ j) * B j := by
    intro j hj
    obtain ⟨i, hi⟩ : ∃ i, N - j = i + 1 := ⟨N - j - 1, by omega⟩
    have hi' : N - (j + 1) = i := by omega
    have hiN : i + 1 ≤ N := by omega
    have hmh : R i + 2 ^ i = R (N - j) := by rw [hi, hR]
    have hq : 1 ≤ ν ^ j := one_le_pow₀ hν1.le
    have hw0 : ∀ y ∈ boxAt x₀ (R i + 2 ^ i + 1), 0 ≤ v y ^ (ν ^ j) := fun y hy =>
      Real.rpow_nonneg (hvR (i + 1) hiN y (by rwa [hR])) _
    have hwsub : ∀ y ∈ boxAt x₀ (R i + 2 ^ i), 0 ≤ condLap c (fun z => v z ^ (ν ^ j)) y := by
      intro y hy
      rw [← hR] at hy
      refine pow_subsolution c hc0 v y (fun z hz => hvR (i + 1) hiN z
        (nbhd_singleton_subset hy hz)) (hsub y (boxAt_mono x₀ ?_ hy)) hq
      have := hRle (i + 1) hiN
      omega
    have hM := hmoser c hc x₀ (R i) (2 ^ i) Nat.one_le_two_pow (hRpow i)
      (fun z => v z ^ (ν ^ j)) hw0 hwsub
    have hAj1 : A (j + 1) = ((boxAt x₀ (R i)).card : ℝ)⁻¹ *
        ∑ y ∈ boxAt x₀ (R i), (v y ^ (ν ^ j)) ^ (2 * ν) := by
      simp only [hAdef]
      rw [hi']
      congr 1
      refine Finset.sum_congr rfl fun y hy => ?_
      rw [← Real.rpow_mul (hvR i (by omega) y (boxAt_mono x₀ (Nat.le_succ _) hy))]
      congr 1
      ring
    have hAj : A j = ((boxAt x₀ (R i + 2 ^ i)).card : ℝ)⁻¹ *
        ∑ y ∈ boxAt x₀ (R i + 2 ^ i), (v y ^ (ν ^ j)) ^ 2 := by
      simp only [hAdef]
      rw [hmh]
      congr 1
      refine Finset.sum_congr rfl fun y hy => ?_
      rw [← Real.rpow_natCast (v y ^ (ν ^ j)) 2, ← Real.rpow_mul (hvR (N - j) (Nat.sub_le _ _) y
        (boxAt_mono x₀ (Nat.le_succ _) hy))]
      congr 1
      push_cast
      ring
    rw [← hAj1, ← hAj] at hM
    set K : ℝ := CM * (1 + ((R i : ℕ) : ℝ) ^ 2 / (((2 ^ i : ℕ) : ℝ)) ^ 2) with hKdef
    have hK0 : 0 ≤ K := by positivity
    -- `K ≤ D^{j+1}`
    have hK : K ≤ D ^ (j + 1) := by
      have hlt : R i < 2 ^ i * 2 ^ (j + 3) := by
        have h1 := hRle i (by omega)
        have h2 : 2 ^ i * 2 ^ (j + 3) = 2 * 2 ^ (N + 1) := by
          rw [← pow_add, ← pow_succ']
          congr 1
          omega
        omega
      have h1 : ((R i : ℕ) : ℝ) ≤ (2 : ℝ) ^ i * 2 ^ (j + 3) := by exact_mod_cast hlt.le
      have h2 : ((R i : ℕ) : ℝ) ^ 2 / (((2 ^ i : ℕ) : ℝ)) ^ 2 ≤ 64 * (4 : ℝ) ^ j := by
        push_cast
        rw [div_le_iff₀ (by positivity)]
        calc ((R i : ℕ) : ℝ) ^ 2 ≤ ((2 : ℝ) ^ i * 2 ^ (j + 3)) ^ 2 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
          _ = 64 * ((2 : ℝ) ^ j) ^ 2 * ((2 : ℝ) ^ i) ^ 2 := by ring
          _ = 64 * (4 : ℝ) ^ j * ((2 : ℝ) ^ i) ^ 2 := by
              rw [← pow_mul, mul_comm j 2, pow_mul]
              norm_num
      have h4 : (1 : ℝ) ≤ 4 ^ j := one_le_pow₀ (by norm_num)
      have h5 : (4 : ℝ) ^ j ≤ D ^ j := pow_le_pow_left₀ (by norm_num) (by linarith) j
      calc K ≤ CM * (1 + 64 * (4 : ℝ) ^ j) := by rw [hKdef]; gcongr
        _ ≤ (65 * CM) * (4 : ℝ) ^ j := by nlinarith
        _ ≤ D * D ^ j := mul_le_mul (by linarith) h5 (by positivity) (by linarith)
        _ = D ^ (j + 1) := by ring
    have hsqr : A (j + 1) ^ (1 / ν) ≤ K * A j := by
      have := pow_le_pow_left₀ (Real.rpow_nonneg (hA0 _) _) hM 2
      rw [mul_pow, Real.sq_sqrt hK0, Real.sq_sqrt (hA0 j), ← Real.rpow_natCast,
        ← Real.rpow_mul (hA0 _)] at this
      refine le_of_eq_of_le ?_ this
      congr 1
      push_cast
      field_simp
    calc B (j + 1) = (A (j + 1) ^ (1 / ν)) ^ (1 / ν ^ j) := by
          simp only [hBdef]
          rw [← Real.rpow_mul (hA0 _)]
          congr 1
          rw [pow_succ]
          field_simp
      _ ≤ (K * A j) ^ (1 / ν ^ j) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (hA0 _) _) hsqr (by positivity)
      _ = K ^ (1 / ν ^ j) * B j := Real.mul_rpow hK0 (hA0 j)
      _ ≤ (D ^ (j + 1)) ^ (1 / ν ^ j) * B j :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hK0 hK (by positivity)) (hB0 j)
  have hiter := iterate_bound hν1 hD1 B N hB0 hstep
  -- `B_0` is the mean of `v²` over `x₀ + Q_{R_N}`, at most `2^d` times the mean over `2B'`
  have hB0e : B 0 = ((boxAt x₀ (R N)).card : ℝ)⁻¹ * ∑ y ∈ boxAt x₀ (R N), v y ^ 2 := by
    simp only [hBdef, hAdef, pow_zero, div_one, Real.rpow_one, Nat.sub_zero, mul_one]
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    exact Real.rpow_two (v y)
  set M : ℝ := (((boxAt x₀ (2 * n)).card : ℝ))⁻¹ * ∑ y ∈ boxAt x₀ (2 * n), v y ^ 2 with hMdef
  have hM0 : 0 ≤ M := mul_nonneg (by positivity) (Finset.sum_nonneg fun y _ => sq_nonneg _)
  have hB0M : B 0 ≤ 2 ^ d * M := by
    rw [hB0e, hMdef]
    have hcn : ((boxAt x₀ n).card : ℝ) ≤ ((boxAt x₀ (R N)).card : ℝ) := by
      rw [card_boxAt, card_boxAt]
      push_cast
      gcongr
      exact_mod_cast hRge N
    have hc2 : ((boxAt x₀ (2 * n)).card : ℝ) ≤ 2 ^ d * ((boxAt x₀ n).card : ℝ) := by
      rw [card_boxAt, card_boxAt]
      push_cast
      rw [← mul_pow]
      gcongr
      linarith
    have hpos : (0 : ℝ) < ((boxAt x₀ n).card : ℝ) := by rw [card_boxAt]; positivity
    have hpos2 : (0 : ℝ) < ((boxAt x₀ (2 * n)).card : ℝ) := by rw [card_boxAt]; positivity
    have hs : ∑ y ∈ boxAt x₀ (R N), v y ^ 2 ≤ ∑ y ∈ boxAt x₀ (2 * n), v y ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (boxAt_mono x₀ (by have := hRle N le_rfl; omega))
        fun y _ _ => sq_nonneg _
    have hs0 : 0 ≤ ∑ y ∈ boxAt x₀ (2 * n), v y ^ 2 := Finset.sum_nonneg fun y _ => sq_nonneg _
    have hi1 : ((boxAt x₀ (R N)).card : ℝ)⁻¹ ≤ ((boxAt x₀ n).card : ℝ)⁻¹ := inv_anti₀ hpos hcn
    have hi2 : ((boxAt x₀ n).card : ℝ)⁻¹ ≤ 2 ^ d * ((boxAt x₀ (2 * n)).card : ℝ)⁻¹ := by
      have h2 := inv_anti₀ hpos2 hc2
      have h3 : ((boxAt x₀ n).card : ℝ)⁻¹ = 2 ^ d * (2 ^ d * ((boxAt x₀ n).card : ℝ))⁻¹ := by
        rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
      rw [h3]
      exact mul_le_mul_of_nonneg_left h2 (by positivity)
    calc ((boxAt x₀ (R N)).card : ℝ)⁻¹ * ∑ y ∈ boxAt x₀ (R N), v y ^ 2 ≤
        ((boxAt x₀ n).card : ℝ)⁻¹ * ∑ y ∈ boxAt x₀ (2 * n), v y ^ 2 :=
          mul_le_mul hi1 hs (Finset.sum_nonneg fun y _ => sq_nonneg _) (by positivity)
      _ ≤ (2 ^ d * ((boxAt x₀ (2 * n)).card : ℝ)⁻¹) * ∑ y ∈ boxAt x₀ (2 * n), v y ^ 2 :=
          mul_le_mul_of_nonneg_right hi2 hs0
      _ = _ := by ring
  -- `v(x)^{2ν^N} ≤ |B'| A_N`
  have hvx0 : 0 ≤ v x := hvR 0 (Nat.zero_le _) x (boxAt_mono x₀ (by rw [hR0]; omega) hx)
  set Nn : ℝ := ((boxAt x₀ n).card : ℝ) with hNn
  have hNn0 : 0 < Nn := by rw [hNn, card_boxAt]; positivity
  have hpt : v x ^ (2 * ν ^ N) ≤ Nn * A N := by
    simp only [hAdef, Nat.sub_self, hR0]
    rw [← mul_assoc, mul_inv_cancel₀ hNn0.ne', one_mul]
    exact Finset.single_le_sum (f := fun y => v y ^ (2 * ν ^ N))
      (fun y hy => Real.rpow_nonneg (hvR 0 (Nat.zero_le _) y
        (boxAt_mono x₀ (by rw [hR0]; omega) hy)) _) hx
  have hνN : 0 < ν ^ N := by positivity
  have hvx2 : v x ^ 2 ≤ Nn ^ (1 / ν ^ N) * B N := by
    calc v x ^ 2 = (v x ^ (2 * ν ^ N)) ^ (1 / ν ^ N) := by
          rw [← Real.rpow_mul hvx0, ← Real.rpow_two]
          congr 1
          field_simp
      _ ≤ (Nn * A N) ^ (1 / ν ^ N) :=
          Real.rpow_le_rpow (Real.rpow_nonneg hvx0 _) hpt (by positivity)
      _ = Nn ^ (1 / ν ^ N) * B N := Real.mul_rpow hNn0.le (hA0 N)
  -- `|B'|^{1/ν^N} ≤ 2^{d K}`
  have hcard : Nn ^ (1 / ν ^ N) ≤ 2 ^ ((d : ℝ) * Kc) := by
    have h1 : Nn ≤ (2 : ℝ) ^ ((N + 2) * d) := by
      rw [hNn, card_boxAt, pow_mul]
      push_cast
      gcongr
      have : 2 * n + 1 ≤ 2 ^ (N + 2) := by rw [pow_succ]; omega
      exact_mod_cast this
    have hbern : 1 + (N : ℝ) * (ν - 1) ≤ ν ^ N := by
      have := one_add_mul_le_pow (a := ν - 1) (by linarith) N
      simpa using this
    have h2 : ((N : ℝ) + 2) ≤ Kc * ν ^ N := by
      have hν1' : 0 < ν - 1 := by linarith
      have e : Kc * (1 + (N : ℝ) * (ν - 1)) = 2 + 2 * N * (ν - 1) + 1 / (ν - 1) + N := by
        rw [hKc]
        field_simp
        ring
      have h3 : Kc * (1 + (N : ℝ) * (ν - 1)) ≤ Kc * ν ^ N :=
        mul_le_mul_of_nonneg_left hbern hKc0
      have h4 : (0 : ℝ) ≤ 2 * N * (ν - 1) := by positivity
      have h5 : (0 : ℝ) ≤ 1 / (ν - 1) := by positivity
      linarith
    calc Nn ^ (1 / ν ^ N) ≤ ((2 : ℝ) ^ ((N + 2) * d)) ^ (1 / ν ^ N) :=
          Real.rpow_le_rpow hNn0.le h1 (by positivity)
      _ = (2 : ℝ) ^ (((N : ℝ) + 2) * d * (1 / ν ^ N)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          push_cast
          ring_nf
      _ ≤ 2 ^ ((d : ℝ) * Kc) := by
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          rw [mul_one_div, div_le_iff₀ hνN]
          have := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) d)
          linarith
  have hfinal : v x ^ 2 ≤ C2 * M := by
    calc v x ^ 2 ≤ Nn ^ (1 / ν ^ N) * B N := hvx2
      _ ≤ 2 ^ ((d : ℝ) * Kc) * (D ^ S * B 0) :=
          mul_le_mul hcard hiter (hB0 N) (by positivity)
      _ ≤ 2 ^ ((d : ℝ) * Kc) * (D ^ S * (2 ^ d * M)) := by gcongr
      _ = C2 * M := by rw [hC2]; ring
  calc v x = Real.sqrt (v x ^ 2) := (Real.sqrt_sq hvx0).symm
    _ ≤ Real.sqrt (C2 * M) := Real.sqrt_le_sqrt hfinal
    _ = Real.sqrt C2 * Real.sqrt M := Real.sqrt_mul hC20.le M


/-- **(2.1), first estimate** (the discrete Caccioppoli inequality): for real `t ≥ 0` and `w ≥ 4`, if
`g` is harmonic in `Q_{t+w}`, then `‖D_j g‖_{L²(Q_t)} ≤ (C/w) ‖g‖_{L²(Q_{t+w})}`. -/
theorem eq_2_1_caccioppoli (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ t w : ℝ, 0 ≤ t → 4 ≤ w → ∀ g : Pt d → ℝ,
      (∀ x ∈ cube d ⌊t + w⌋₊, discreteLaplacian g x = 0) → ∀ j : Fin d,
        l2Norm (cube d ⌊t⌋₊) (LSA.fwdDiff j g) ≤ C / w * l2Norm (cube d ⌊t + w⌋₊) g := by
  have hd0 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨6 * d, by positivity, fun t w ht hw g hg j => ?_⟩
  obtain ⟨ha, hb⟩ := floor_gap (w := w) ht
  set a := ⌊t⌋₊ with hadef
  set b := ⌊t + w⌋₊ with hbdef
  have hab : a + 3 < b := by
    have : (a : ℝ) + 3 < b := by linarith
    exact_mod_cast this
  have hw0 : 0 < w := by linarith
  set ε : ℝ := 1 / ((b : ℝ) - a) with hε
  set η := cutoff (0 : Pt d) a b with hη
  have hηU : ∀ x ∉ boxAt (0 : Pt d) (b - 1), η x = 0 := fun x hx => cutoff_eq_zero (by omega) hx
  have hηε : ∀ x j, |η (x + unitVec j) - η x| ≤ ε := fun x j => abs_cutoff_sub_le (by omega) x j
  have hgU : ∀ x ∈ boxAt (0 : Pt d) (b - 1), discreteLaplacian g x = 0 := fun x hx =>
    hg x (by rw [← boxAt_zero]; exact boxAt_mono 0 (by omega) hx)
  have hbd := bdcky_prop_12 (boxAt (0 : Pt d) (b - 1)) η ε hηU hηε g hgU
  have hsub1 : nbhd (boxAt (0 : Pt d) (b - 1)) ⊆ cube d b := by
    rw [← boxAt_zero]
    exact (nbhd_boxAt_subset 0 (b - 1)).trans (boxAt_mono 0 (by omega))
  have hlow : ∑ x ∈ cube d a, LSA.fwdDiff j g x ^ 2 ≤
      2 * ∑ x ∈ nbhd (boxAt (0 : Pt d) (b - 1)), ∑ j, (η x ^ 2 + η (x + unitVec j) ^ 2) / 2 *
        (g (x + unitVec j) - g x) ^ 2 := by
    rw [Finset.mul_sum]
    calc _ ≤ ∑ x ∈ cube d a, 2 * ∑ j, (η x ^ 2 + η (x + unitVec j) ^ 2) / 2 *
          (g (x + unitVec j) - g x) ^ 2 := by
          refine Finset.sum_le_sum fun x hx => ?_
          have h1 : η x = 1 := cutoff_eq_one (by omega) (by rw [boxAt_zero]; exact hx)
          have h2 : (g (x + unitVec j) - g x) ^ 2 ≤ 2 * ((η x ^ 2 + η (x + unitVec j) ^ 2) / 2 *
              (g (x + unitVec j) - g x) ^ 2) := by
            rw [h1]
            nlinarith [mul_nonneg (sq_nonneg (η (x + unitVec j))) (sq_nonneg (g (x + unitVec j) - g x))]
          refine h2.trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
          exact Finset.single_le_sum (f := fun j => (η x ^ 2 + η (x + unitVec j) ^ 2) / 2 *
            (g (x + unitVec j) - g x) ^ 2) (fun j _ => by positivity) (Finset.mem_univ j)
      _ ≤ _ := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ => ?_
          · rw [← boxAt_zero]
            exact (boxAt_mono 0 (by omega)).trans (subset_nbhd _)
          · exact mul_nonneg zero_le_two (Finset.sum_nonneg fun j _ => by positivity)
  have hup : ∑ x ∈ nbhd (boxAt (0 : Pt d) (b - 1)), 2 * (d : ℝ) * g x ^ 2 ≤
      2 * d * ∑ x ∈ cube d b, g x ^ 2 := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg hsub1 fun x _ _ => sq_nonneg _) (by positivity)
  have hε2 : ε ^ 2 ≤ 16 / (9 * w ^ 2) := by
    have h1 : 3 * w / 4 ≤ (b : ℝ) - a := by linarith
    have h2 : ε ≤ 1 / (3 * w / 4) := one_div_le_one_div_of_le (by positivity) h1
    have h3 : 0 ≤ ε := by rw [hε]; exact one_div_nonneg.2 (by linarith)
    calc ε ^ 2 ≤ (1 / (3 * w / 4)) ^ 2 := pow_le_pow_left₀ h3 h2 2
      _ = 16 / (9 * w ^ 2) := by field_simp; ring
  have hg0 : 0 ≤ ∑ x ∈ cube d b, g x ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
  have key : ∑ x ∈ cube d a, LSA.fwdDiff j g x ^ 2 ≤ (6 * d / w) ^ 2 * ∑ x ∈ cube d b, g x ^ 2 := by
    have h1 : ∑ x ∈ cube d a, LSA.fwdDiff j g x ^ 2 ≤ 16 * d * ε ^ 2 * ∑ x ∈ cube d b, g x ^ 2 := by
      calc _ ≤ _ := hlow
        _ ≤ 2 * (4 * ε ^ 2 * (2 * d * ∑ x ∈ cube d b, g x ^ 2)) := by
            gcongr
            exact hbd.trans (by gcongr)
        _ = _ := by ring
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ hg0)
    calc 16 * (d : ℝ) * ε ^ 2 ≤ 16 * d * (16 / (9 * w ^ 2)) := by gcongr
      _ ≤ (6 * d / w) ^ 2 := by
          rw [div_pow, show 16 * (d : ℝ) * (16 / (9 * w ^ 2)) = (256 * d / 9) / w ^ 2 by
            field_simp; norm_num]
          gcongr
          nlinarith
  unfold l2Norm
  rw [show 6 * (d : ℝ) / w * Real.sqrt (∑ x ∈ cube d b, g x ^ 2) =
      Real.sqrt ((6 * d / w) ^ 2 * ∑ x ∈ cube d b, g x ^ 2) by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]]
  exact Real.sqrt_le_sqrt key

/-- **(2.1), second estimate** (`L^∞` from `L²`): for real `t ≥ 0` and `w ≥ 4`, if `g` is harmonic in
`Q_{t+w}`, then `‖g‖_{L^∞(Q_t)} ≤ C w^{-d/2} ‖g‖_{L²(Q_{t+w})}`. -/
theorem eq_2_1_linfty (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ t w : ℝ, 0 ≤ t → 4 ≤ w → ∀ g : Pt d → ℝ,
      (∀ x ∈ cube d ⌊t + w⌋₊, discreteLaplacian g x = 0) →
      ∀ x ∈ cube d ⌊t⌋₊, |g x| ≤ C * w ^ (-(d : ℝ) / 2) * l2Norm (cube d ⌊t + w⌋₊) g := by
  obtain ⟨C₅, hC₅, hdel⟩ := delmotte_5_3 hd (le_refl (1 : ℝ))
  refine ⟨C₅ * 2 ^ d, by positivity, fun t w ht hw g hg x hx => ?_⟩
  obtain ⟨ha, hb⟩ := floor_gap (w := w) ht
  set a := ⌊t⌋₊ with hadef
  set b := ⌊t + w⌋₊ with hbdef
  have hab : a + 3 < b := by
    have : (a : ℝ) + 3 < b := by linarith
    exact_mod_cast this
  have hw0 : 0 < w := by linarith
  set m := (b - a - 1) / 2 with hm
  have hm1 : 1 ≤ m := by omega
  have hm2 : 2 * m + 1 ≤ b - a := by omega
  have hxa : ‖x‖ ≤ (a : ℝ) := LSA.Cacc.mem_cube_iff_norm.1 hx
  have hbox : ∀ k ≤ 2 * m + 1, boxAt x k ⊆ cube d b := by
    intro k hk y hy
    rw [mem_boxAt_iff] at hy
    rw [LSA.Cacc.mem_cube_iff_norm]
    have h1 := norm_add_le (y - x) x
    rw [sub_add_cancel] at h1
    have h2 : ((k : ℕ) : ℝ) + a ≤ b := by exact_mod_cast (show k + a ≤ b by omega)
    linarith
  have hcb : CondBounds 1 (fun (_ : Pt d) (_ : Fin d) => (1 : ℝ)) := fun _ _ => by norm_num
  have hv : ∀ y ∈ boxAt x (2 * m + 1), 0 ≤ |g y| := fun y _ => abs_nonneg _
  have hsub : ∀ y ∈ boxAt x (2 * m), 0 ≤ condLap (fun _ _ => 1) (fun z => |g z|) y := by
    intro y hy
    refine abs_subsolution _ (fun _ _ => zero_le_one) g y ?_
    rw [condLap_one, hg y (hbox (2 * m) (by omega) hy), mul_zero]
  have hxm : x ∈ boxAt x m := by rw [mem_boxAt_iff, sub_self, norm_zero]; positivity
  have h1 := hdel _ hcb x m hm1 (fun z => |g z|) hv hsub x hxm
  simp only [sq_abs] at h1
  set Nm : ℝ := ((boxAt x (2 * m)).card : ℝ) with hNm
  have hNm0 : 0 < Nm := by rw [hNm, card_boxAt]; positivity
  have hs : ∑ y ∈ boxAt x (2 * m), g y ^ 2 ≤ ∑ y ∈ cube d b, g y ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (hbox (2 * m) (by omega)) fun y _ _ => sq_nonneg _
  have h2 : |g x| ≤ C₅ * (Real.sqrt Nm)⁻¹ * l2Norm (cube d b) g := by
    calc |g x| ≤ C₅ * Real.sqrt (Nm⁻¹ * ∑ y ∈ boxAt x (2 * m), g y ^ 2) := h1
      _ ≤ C₅ * Real.sqrt (Nm⁻¹ * ∑ y ∈ cube d b, g y ^ 2) := by gcongr
      _ = _ := by
          rw [Real.sqrt_mul (inv_nonneg.2 hNm0.le), Real.sqrt_inv, l2Norm]
          ring
  -- `(√|Q_{2m}|)⁻¹ ≤ 2^d w^{-d/2}`
  have h3 : (Real.sqrt Nm)⁻¹ ≤ 2 ^ d * w ^ (-(d : ℝ) / 2) := by
    have hwm : w ≤ 4 * (4 * (m : ℝ) + 1) := by
      have : (2 : ℝ) * m + 2 ≥ (b : ℝ) - a := by
        have : b - a ≤ 2 * m + 2 := by omega
        have h' : ((b - a : ℕ) : ℝ) ≤ 2 * m + 2 := by exact_mod_cast this
        rw [Nat.cast_sub (by omega)] at h'
        linarith
      linarith
    have hNe : Nm = (4 * (m : ℝ) + 1) ^ d := by rw [hNm, card_boxAt]; push_cast; ring
    have hwd : w ^ ((d : ℝ) / 2) = Real.sqrt (w ^ d) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hw0.le]
      congr 1
      ring
    rw [neg_div, Real.rpow_neg hw0.le, hwd]
    have hs1 : 0 < Real.sqrt (w ^ d) := Real.sqrt_pos.2 (by positivity)
    have hs2 : 0 < Real.sqrt Nm := Real.sqrt_pos.2 hNm0
    have h4 : Real.sqrt (w ^ d) ≤ Real.sqrt ((4 : ℝ) ^ d * Nm) := by
      apply Real.sqrt_le_sqrt
      rw [hNe, ← mul_pow]
      exact pow_le_pow_left₀ hw0.le hwm d
    rw [Real.sqrt_mul (by positivity)] at h4
    have h5 : Real.sqrt ((4 : ℝ) ^ d) = 2 ^ d := by
      rw [show (4 : ℝ) ^ d = (2 ^ d) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
      exact Real.sqrt_sq (by positivity)
    rw [h5] at h4
    have h6 := inv_anti₀ hs1 h4
    have h7 : (Real.sqrt Nm)⁻¹ = 2 ^ d * (2 ^ d * Real.sqrt Nm)⁻¹ := by
      rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    rw [h7]
    exact mul_le_mul_of_nonneg_left h6 (by positivity)
  have hl : 0 ≤ l2Norm (cube d b) g := Real.sqrt_nonneg _
  calc |g x| ≤ C₅ * (Real.sqrt Nm)⁻¹ * l2Norm (cube d b) g := h2
    _ ≤ C₅ * (2 ^ d * w ^ (-(d : ℝ) / 2)) * l2Norm (cube d b) g := by gcongr
    _ = _ := by ring

/-- **(2.1)**, both estimates, as `InteriorEstimates` for `L = -2dΔ` with `w₀ = 4`. -/
theorem eq_2_1 (hd : 1 ≤ d) : ∃ C : ℝ, 0 < C ∧ InteriorEstimates (lapOp d) C 4 := by
  obtain ⟨C₁, hC₁, h1⟩ := eq_2_1_caccioppoli hd
  obtain ⟨C₂, hC₂, h2⟩ := eq_2_1_linfty hd
  refine ⟨max C₁ C₂, lt_max_of_lt_left hC₁, fun t w ht hw f hf => ?_⟩
  have h2d : -(2 * (d : ℝ)) ≠ 0 := by
    have : (0 : ℝ) < d := by exact_mod_cast hd
    linarith
  have hf' : ∀ x ∈ cube d ⌊t + w⌋₊, discreteLaplacian f x = 0 := fun x hx => by
    have := hf x hx
    rw [lapOp_apply] at this
    exact (mul_eq_zero.1 this).resolve_left h2d
  have hw0 : 0 < w := by linarith
  have hl2 : 0 ≤ l2Norm (cube d ⌊t + w⌋₊) f := Real.sqrt_nonneg _
  refine ⟨fun j => (h1 t w ht hw f hf' j).trans ?_, fun x hx => (h2 t w ht hw f hf' x hx).trans ?_⟩
  · gcongr
    exact le_max_left _ _
  · have : 0 ≤ w ^ (-(d : ℝ) / 2) := Real.rpow_nonneg hw0.le _
    gcongr
    exact le_max_right _ _

end StationaryHarmonic.Homogenization
