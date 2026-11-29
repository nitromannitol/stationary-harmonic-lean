import StationaryHarmonic.Elliptic.Walk
import StationaryHarmonic.Elliptic.Crossing.Setup
import StationaryHarmonic.Elliptic.Crossing.Core

/-!
# Section 5.1: the crossing estimate cited in the proof of Lemma 5.2

Paper: Section 5.1, proof of Lemma 5.2: "For every path that
crosses an annulus with a fixed ratio of radii, the walk hits this path while crossing the annulus
with probability bounded below by a constant that depends only on `λ` [Chelkak, Lemma 2.10]."

The cited estimate is stated in the instance used. The proof is by energy: let `u = 1 - hitBefore c γ Q` be the probability of
leaving `Q = Q_{Rr}(x)` before hitting `γ`; test its equation against `η²u` for a cutoff `η` that is
`1` on the inner half and changes by at most `1/n` per edge, which bounds the energy of `ηu` by
`Cλ`; on each square perimeter `∂Q_j(x)` between the radii, `γ` has a site with `u = 0` and the
maximum principle gives a site with `u ≥ u(y)`, so Cauchy–Schwarz along the perimeter bounds the
energy there below by `u(y)²/(32λj)`; summing over `j` gives `u(y)² log(R/8) ≤ 3136λ²`. With
`R = ⌈8 exp(12544λ²)⌉` this gives `u(y) ≤ 1/2`, so `δ = 1/2`.

The steps are in the helper files (namespace `StationaryHarmonic.Elliptic.CrossingAux`):
`Crossing/Setup.lean` (the escape probability from `Elliptic/Walk.lean`, the site of `γ` on each perimeter,
the maximum principle via `Elliptic.min_principle`), `Crossing/Energy.lean` (the Caccioppoli bound, by
`Homogenization.SqLat.Rec.sbp`), `Crossing/Perimeter.lean` (Cauchy–Schwarz along the four sides of `∂Q_j`; the
perimeters are disjoint) and `Crossing/Core.lean` (the sum over `j`, the harmonic sum). Here:
`radii` (the constants), `perim_sites`, `escape_le_half`.

| Lean | Paper |
| --- | --- |
| `crossing_estimate` | "the walk hits every path that crosses an annulus with a fixed ratio of radii, while it crosses this annulus, with probability bounded below by a constant that depends only on `λ`" (Chelkak, Lemma 2.10, in the instance used) |
-/

noncomputable section

open Finset

namespace StationaryHarmonic.Elliptic

open StationaryHarmonic.Homogenization StationaryHarmonic.Lattice StationaryHarmonic.Planarity

namespace CrossingAux

open StationaryHarmonic.Homogenization.SqLat.Rec

/-- The radii: for `R ≥ 8` and `r ≥ 1`, `n = ⌊(Rr - 1)/2⌋` and `j₀ = ⌈r⌉` satisfy `1 ≤ n`,
`2n + 1 ≤ Rr`, `1 ≤ j₀`, `r ≤ j₀` and `log(R/8) ≤ log(n + 1) - log j₀`. -/
lemma radii {R : ℕ} (hR : 8 ≤ R) {r : ℝ} (hr : 1 ≤ r) :
    ∃ n j₀ : ℕ, 1 ≤ n ∧ 2 * (n : ℝ) + 1 ≤ R * r ∧ 1 ≤ j₀ ∧ r ≤ j₀ ∧
      Real.log (R / 8) ≤ Real.log (n + 1) - Real.log j₀ := by
  have hR' : (8 : ℝ) ≤ R := by exact_mod_cast hR
  have hRr : (R : ℝ) ≤ R * r := by nlinarith
  refine ⟨⌊((R : ℝ) * r - 1) / 2⌋₊, ⌈r⌉₊, ?_⟩
  set n := ⌊((R : ℝ) * r - 1) / 2⌋₊
  set j₀ := ⌈r⌉₊
  have hfl : (n : ℝ) ≤ (R * r - 1) / 2 := Nat.floor_le (by linarith)
  have hfl2 : (R * r - 1) / 2 < n + 1 := Nat.lt_floor_add_one _
  have hc1 : r ≤ j₀ := Nat.le_ceil r
  have hc2 : (j₀ : ℝ) < r + 1 := Nat.ceil_lt_add_one (by linarith)
  have hj1 : 1 ≤ j₀ := by exact_mod_cast hr.trans hc1
  have hn1 : 1 ≤ n := by
    have : (0 : ℝ) < n := by linarith
    have : 0 < n := by exact_mod_cast this
    omega
  refine ⟨hn1, by linarith, hj1, hc1, ?_⟩
  have hj0pos : (0 : ℝ) < j₀ := by linarith
  rw [← Real.log_div (by positivity) hj0pos.ne']
  apply Real.log_le_log (by positivity)
  rw [div_le_div_iff₀ (by norm_num) hj0pos]
  have : (R : ℝ) * j₀ ≤ R * (r + 1) := mul_le_mul_of_nonneg_left hc2.le (by positivity)
  nlinarith

/-- The two sites on each perimeter `∂Q_j(x)`, `⌈r⌉ ≤ j ≤ n`, in the original coordinates: a site
of `γ` (where the escape probability `u` vanishes) and a site where `u ≥ u(y)`. -/
lemma perim_sites {Λ : ℝ} (hΛ : 1 ≤ Λ) (c : Pt 2 → Fin 2 → ℝ) (hc : CondBounds Λ c) (x : Pt 2)
    {r N : ℝ} (γ : Set (Pt 2)) (hγ : ZConnected γ) (h1 : (γ ∩ boxAt x r).Nonempty)
    (h2 : (γ \ boxAt x N).Nonempty) {y : Pt 2} (hy : y ∈ boxAt x r) {j : ℕ} (hrj : r ≤ j)
    (hjN : (j : ℝ) ≤ N) :
    ∃ p q, supNorm (p - x) = j ∧ supNorm (q - x) = j ∧ 1 - hitBefore c γ (boxAt x N) p = 0 ∧
      1 - hitBefore c γ (boxAt x N) y ≤ 1 - hitBefore c γ (boxAt x N) q := by
  have hc' := cond_pos hΛ hc
  obtain ⟨a, haγ, har⟩ := h1
  obtain ⟨b, hbγ, hbN⟩ := h2
  have har' : (supNorm (a - x) : ℝ) ≤ r := har
  have hbN' : ¬ ((supNorm (b - x) : ℝ) ≤ N) := hbN
  have hy' : (supNorm (y - x) : ℝ) ≤ r := hy
  have haj : supNorm (a - x) ≤ j := by exact_mod_cast har'.trans hrj
  have hbj : j ≤ supNorm (b - x) := by
    have : (j : ℝ) ≤ supNorm (b - x) := by linarith [not_le.1 hbN']
    exact_mod_cast this
  obtain ⟨p, hpγ, hpj⟩ := exists_perim_of_connected hγ haγ hbγ x haj hbj
  have hpQ : p ∈ boxAt x N := by
    show (supNorm (p - x) : ℝ) ≤ N
    rw [hpj]
    exact hjN
  have hyj : supNorm (y - x) ≤ j := by exact_mod_cast hy'.trans hrj
  have hsub : ∀ z, supNorm (z - x) < j → 1 - hitBefore c γ (boxAt x N) z ≤
      walkMean c (fun w => 1 - hitBefore c γ (boxAt x N) w) z := by
    intro z hz
    apply escape_sub c hc' γ _
    show (supNorm (z - x) : ℝ) ≤ N
    have : (supNorm (z - x) : ℝ) < j := by exact_mod_cast hz
    linarith
  obtain ⟨q, hqj, hq⟩ := exists_perim_ge c hc' (fun z => 1 - hitBefore c γ (boxAt x N) z) x
    hsub hyj
  exact ⟨p, q, hpj, hqj, escape_zero c γ _ hpγ hpQ, hq⟩

/-- The crossing estimate with `δ = 1/2` for `R ≥ 8` with `log(R/8) ≥ 12544 Λ²`. -/
lemma escape_le_half {Λ : ℝ} (hΛ : 1 ≤ Λ) {R : ℕ} (hR : 8 ≤ R)
    (hRlog : 12544 * Λ ^ 2 ≤ Real.log (R / 8)) (c : Pt 2 → Fin 2 → ℝ) (hc : CondBounds Λ c)
    (x : Pt 2) (r : ℝ) (hr : 1 ≤ r) (γ : Set (Pt 2)) (hγ : ZConnected γ)
    (h1 : (γ ∩ boxAt x r).Nonempty) (h2 : (γ \ boxAt x (R * r)).Nonempty) (y : Pt 2)
    (hy : y ∈ boxAt x r) : 1 - hitBefore c γ (boxAt x (R * r)) y ≤ 1 / 2 := by
  obtain ⟨n, j₀, hn1, h2n, hj1, hrj, hlog⟩ := radii hR hr
  have hc' := cond_pos hΛ hc
  have hcb : CondBounds Λ (fun w i => c (w + x) i) := fun w i => hc (w + x) i
  have hu0 : ∀ z, 0 ≤ 1 - hitBefore c γ (boxAt x (R * r)) (z + x) :=
    fun z => (escape_mem c hc' γ _ (z + x)).1
  have hu1 : ∀ z, 1 - hitBefore c γ (boxAt x (R * r)) (z + x) ≤ 1 :=
    fun z => (escape_mem c hc' γ _ (z + x)).2
  have hharm : ∀ z ∈ cube 2 (2 * n), 1 - hitBefore c γ (boxAt x (R * r)) (z + x) = 0 ∨
      condLap (fun w i => c (w + x) i)
        (fun w => 1 - hitBefore c γ (boxAt x (R * r)) (w + x)) z = 0 := by
    intro z hz
    have hzQ : z + x ∈ boxAt x (R * r) := by
      show (supNorm (z + x - x) : ℝ) ≤ R * r
      rw [add_sub_cancel_right, supNorm_eq_nrm]
      have : (nrm z : ℝ) ≤ 2 * n := by exact_mod_cast (mem_cube_iff z (2 * n)).1 hz
      linarith
    by_cases hzγ : z + x ∈ γ
    · exact Or.inl (escape_zero c γ _ hzγ hzQ)
    · exact Or.inr ((condLap_shift c (fun w => 1 - hitBefore c γ (boxAt x (R * r)) w) x z).trans
        ((walkMean_eq_iff c hc' (fun w => 1 - hitBefore c γ (boxAt x (R * r)) w) (z + x)).1
          (escape_harm c hc' γ _ hzQ hzγ)))
  have hv := (escape_mem c hc' γ (boxAt x (R * r)) y).1
  have hperim : ∀ j ∈ Icc j₀ n, ∃ p q, nrm p = j ∧ nrm q = j ∧
      1 - hitBefore c γ (boxAt x (R * r)) (p + x) = 0 ∧
      1 - hitBefore c γ (boxAt x (R * r)) y ≤ 1 - hitBefore c γ (boxAt x (R * r)) (q + x) := by
    intro j hj
    obtain ⟨hj0, hjn⟩ := Finset.mem_Icc.1 hj
    have hjn' : (j : ℝ) ≤ n := by exact_mod_cast hjn
    obtain ⟨p, q, hp, hq, hup, huq⟩ := perim_sites hΛ c hc x γ hγ h1 h2 hy (j := j)
      (hrj.trans (by exact_mod_cast hj0)) (by linarith)
    refine ⟨p - x, q - x, hp, hq, ?_, ?_⟩
    · rw [sub_add_cancel]
      exact hup
    · rw [sub_add_cancel]
      exact huq
  have key := core hΛ (fun w i => c (w + x) i) hcb
    (fun w => 1 - hitBefore c γ (boxAt x (R * r)) (w + x)) hu0 hu1 hn1 hharm hj1 hv hperim
  have hH := log_le_harmonic_sum hj1 n
  have hH' : 12544 * Λ ^ 2 ≤ ∑ j ∈ Icc j₀ n, (1 / (j : ℝ)) := by linarith
  have hΛ2 : 0 < Λ ^ 2 := by positivity
  set v := 1 - hitBefore c γ (boxAt x (R * r)) y
  have hv2 : v ^ 2 ≤ 1 / 4 := by
    by_contra hcon
    have hcon' : 1 / 4 < v ^ 2 := lt_of_not_ge hcon
    nlinarith [mul_le_mul_of_nonneg_left hH' (sq_nonneg v), mul_pos (sub_pos.2 hcon') hΛ2]
  nlinarith

end CrossingAux

/-- The crossing estimate cited in the proof of Lemma 5.2 (Chelkak, Lemma 2.10), in the instance
used: there are an integer `R ≥ 2` and `δ > 0`, depending only on `λ`, such that for conductances
`λ⁻¹ ≤ a ≤ λ`, every connected set `γ` that crosses the annulus between `Q_r(x)` and `Q_{Rr}(x)`
(`r ≥ 1`), and every `y ∈ Q_r(x)`, the walk started at `y` hits `γ` before leaving `Q_{Rr}(x)` with
probability at least `δ`. -/
theorem crossing_estimate {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ R : ℕ, 2 ≤ R ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ c : Pt 2 → Fin 2 → ℝ, CondBounds Λ c →
      ∀ (x : Pt 2) (r : ℝ), 1 ≤ r → ∀ γ : Set (Pt 2), ZConnected γ →
        (γ ∩ boxAt x r).Nonempty → (γ \ boxAt x (R * r)).Nonempty →
        ∀ y ∈ boxAt x r, δ ≤ hitBefore c γ (boxAt x (R * r)) y := by
  obtain ⟨R, hR⟩ : ∃ R : ℕ, 8 * Real.exp (12544 * Λ ^ 2) ≤ R := ⟨_, Nat.le_ceil _⟩
  have he : 1 ≤ Real.exp (12544 * Λ ^ 2) := Real.one_le_exp (by positivity)
  have hR8 : 8 ≤ R := by exact_mod_cast (show (8 : ℝ) ≤ R by linarith)
  refine ⟨R, by omega, 1 / 2, by norm_num, fun c hc x r hr γ hγ h1 h2 y hy => ?_⟩
  have hlog : 12544 * Λ ^ 2 ≤ Real.log (R / 8) := by
    calc 12544 * Λ ^ 2 = Real.log (Real.exp (12544 * Λ ^ 2)) := (Real.log_exp _).symm
      _ ≤ Real.log (R / 8) := Real.log_le_log (Real.exp_pos _) (by linarith)
  have := CrossingAux.escape_le_half hΛ hR8 hlog c hc x r hr γ hγ h1 h2 y hy
  linarith

end StationaryHarmonic.Elliptic
