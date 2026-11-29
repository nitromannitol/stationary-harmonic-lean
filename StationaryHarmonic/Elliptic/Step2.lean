import StationaryHarmonic.Elliptic.Hitting
import StationaryHarmonic.Elliptic.Planar.MaxPrin
import StationaryHarmonic.Elliptic.Step2.Geom

/-!
# Section 5.1: Step 2 of the proof of Theorem 1.5(a) (`h > t_n/2` on a square with `cn²` sites)

Paper: Section 5.1, proof of Theorem 1.5(a), Step 2: "We prove
that `h > t_n/2` on a square in `U` with at least `c(λ)n²` sites. Let `δ = δ(λ) > 0` be small, and
let `v` be a site of the arc in `U` with `min_{z ∈ A} |v - z|_∞ = ⌊δn⌋`. Then `Q_{δn/2}(v) ⊆ U`, and
`Q_{n/12}(v)` lies in the annulus that contains `U` and is disjoint from `Q_n`. Let
`w := (t_n - h)₊/(2t_n)` on `U` and `w := 0` elsewhere. Then `0 ≤ w ≤ 1`. Since `(t_n - h)₊` is
subharmonic and vanishes on `A₊`, the only part of `A` adjacent to `U`, the function `w` is
`a`-subharmonic on `Q_{n/12}(v)`. We apply Lemma 5.2 with `s = δn` and `R = n/12`, and with `S` a
component of `A` that meets `Q_{δn}(v)`. It gives `w ≤ C(12δ)^β` on `Q_{δn}(v)`, which is less than
`1/4` if `δ` is small enough. So `h > t_n/2` on `Q_{δn/2}(v) ⊆ Q_{4n}`."

`c₀` is the paper's `c` (it depends only on `λ`), and `δ` is chosen from the constants `C, β` of
`lemma_5_2`. In the proof, the paper's `⌊δn⌋` is the natural number `d`, and the square is
`Q_m(v)` with `m = ⌊d/2⌋`.

| Lean | Paper |
| --- | --- |
| `theorem_1_5_a_step_2_w` | `0 ≤ w ≤ 1` and `w` is `a`-subharmonic on `Q_{n/12}(v)` |
| `theorem_1_5_a_step_2` | Step 2: `h > t_n/2` on a square in `U ∩ Q_{4n}` with at least `cn²` sites |
-/

noncomputable section

open Finset

namespace StationaryHarmonic.Elliptic

open StationaryHarmonic.Homogenization StationaryHarmonic.Lattice StationaryHarmonic.Planarity


namespace Step2Aux

/-! ## `t_n` and the sites of `A` -/

theorem abs_le_tMax (h : Pt 2 → ℝ) (n : ℕ) {x : Pt 2} (hx : x ∈ cube 2 (2 * n)) :
    |h x| ≤ tMax h n :=
  le_csSup (((cube 2 (2 * n)).finite_toSet.image _).bddAbove) (Set.mem_image_of_mem _ hx)

theorem tMax_pos (h : Pt 2 → ℝ) (n : ℕ) (hnc : ∃ x ∈ cube 2 (2 * n), h x ≠ h 0) :
    0 < tMax h n := by
  obtain ⟨x, hx, hne⟩ := hnc
  have h0 : (0 : Pt 2) ∈ cube 2 (2 * n) := by
    rw [mem_cube_iff]; simp [supNorm]
  by_contra hle
  replace hle := not_lt.1 hle
  have h1 := (abs_le_tMax h n hx).trans hle
  have h2 := (abs_le_tMax h n h0).trans hle
  exact hne (by rw [abs_nonpos_iff.1 h1, abs_nonpos_iff.1 h2])

/-- The sites of `A` lie outside `Q_{2n}`. -/
theorem le_supNorm_of_mem_bigSet (h : Pt 2 → ℝ) (n : ℕ) {a : Pt 2}
    (ha : a ∈ bigSet h (tMax h n)) : 2 * n ≤ supNorm a := by
  by_contra hlt
  have hmem : a ∈ cube 2 (2 * n) := by rw [mem_cube_iff]; omega
  exact absurd (abs_le_tMax h n hmem) (not_le.2 ha)

/-- A site of `∂Q_{2n}` has `|w|_∞ ≤ 2n + 1`. -/
theorem supNorm_le_of_outerBoundary {n : ℕ} {w : Pt 2}
    (hw : w ∈ outerBoundary (cube 2 (2 * n) : Set (Pt 2))) : supNorm w ≤ 2 * n + 1 := by
  obtain ⟨-, y, hy, hadj⟩ := hw
  have h1 := supNorm_sub_le w y 0
  simp only [sub_zero] at h1
  rw [supNorm_sub_comm w y, zadj_supNorm hadj] at h1
  have := mem_cube_iff.1 (Finset.mem_coe.1 hy)
  omega

/-- A site of `A` lies in an infinite connected subset of `A` (`comps_infinite`). -/
theorem exists_infinite_comp (c : Pt 2 → Fin 2 → ℝ) (hc : ∀ x j, 0 < c x j) (h : Pt 2 → ℝ)
    (hh : CHarmonic c h) (t : ℝ) {a : Pt 2} (ha : a ∈ bigSet h t) :
    ∃ S : Set (Pt 2), S.Infinite ∧ ZConnected S ∧ a ∈ S ∧ S ⊆ bigSet h t := by
  have hinf := comps_infinite c hc h hh t a
  rcases lt_abs.1 (show t < |h a| from ha) with h1 | h1
  · refine ⟨_, hinf.1 h1, LevelSetsAux.zconnected_compOf _ _, LevelSetsAux.mem_compOf_self _ _,
      fun y hy => ?_⟩
    exact lt_of_lt_of_le (show t < h y from LevelSetsAux.compOf_subset (A := {y | t < h y}) h1 hy)
      (le_abs_self _)
  · have h1' : h a < -t := by linarith
    refine ⟨_, hinf.2 h1', LevelSetsAux.zconnected_compOf _ _, LevelSetsAux.mem_compOf_self _ _,
      fun y hy => ?_⟩
    have := LevelSetsAux.compOf_subset (A := {y | h y < -t}) h1' hy
    exact lt_of_lt_of_le (show t < -h y by simp only [Set.mem_setOf_eq] at this; linarith)
      (neg_le_abs _)

/-! ## Geometry of the arc -/

/-- The arc contains a site `x` at distance `d` from `A`. -/
theorem exists_site (h : Pt 2 → ℝ) (n : ℕ) (w : Pt 2) (j : Fin 3) (x₀ x₁ : Pt 2)
    (hconn : Connection h n w j x₀ x₁) (hA : ∀ a ∈ bigSet h (tMax h n), 2 * n ≤ supNorm a)
    (d : ℕ) (hd1 : 1 ≤ d) (hdn : d + 1 ≤ n) :
    ∃ x, x ∈ midThird w n j ∧ x ∈ compOf (connSet h n w j) x₀ ∧
      distTo (bigSet h (tMax h n)) x = d := by
  obtain ⟨hx₀, ⟨k, hk, hadjk⟩, ⟨a, ha, hadja⟩, hpath⟩ := hconn
  have hAne : (bigSet h (tMax h n)).Nonempty := ⟨a, ha⟩
  have h₀ : d ≤ distTo (bigSet h (tMax h n)) x₀ := by
    obtain ⟨a', ha', h'⟩ := distTo_spec hAne x₀
    have h1 := supNorm_sub_le a' x₀ 0
    have h2 := supNorm_sub_le x₀ k 0
    simp only [sub_zero] at h1 h2
    rw [supNorm_sub_comm a' x₀, h'] at h1
    rw [supNorm_sub_comm x₀ k, zadj_supNorm hadjk] at h2
    have h3 := mem_cube_iff.1 hk
    have h4 := hA a' ha'
    omega
  have h₁ : distTo (bigSet h (tMax h n)) x₁ ≤ d := by
    have := distTo_le (z := x₁) ha
    rw [supNorm_sub_comm, zadj_supNorm hadja] at this
    omega
  obtain ⟨x, hxP, hpx, hfx⟩ := path_ivt (P := fun z => z ∈ connSet h n w j ∩ midThird w n j)
    (distTo (bigSet h (tMax h n))) (fun u v huv => distTo_adj hAne huv) hx₀ hpath d h₀ h₁
  exact ⟨x, hxP.2, LevelSetsAux.rtg_mono Set.inter_subset_left hpx, hfx⟩

/-- `Q_s(x)` lies in the annulus when `x` is in its middle third and `s < n/9`. -/
theorem box_annulus {w x z : Pt 2} {n : ℕ} {j : Fin 3} {s : ℝ}
    (hx : x ∈ midThird w n j) (hs : 9 * s < n) (hz : z ∈ boxAt x s) : z ∈ annulus w n j := by
  have hz' : (supNorm (z - x) : ℝ) ≤ s := hz
  have h1 : (supNorm (x - w) : ℝ) ≤ supNorm (z - x) + supNorm (z - w) := by
    have := supNorm_sub_le x z w
    rw [supNorm_sub_comm x z] at this
    exact_mod_cast this
  have h2 : (supNorm (z - w) : ℝ) ≤ supNorm (z - x) + supNorm (x - w) := by
    exact_mod_cast supNorm_sub_le z x w
  obtain ⟨hx1, hx2⟩ := hx
  constructor <;> linarith

/-- `Q_s(x)` does not meet `K = Q_n` (`x` is at distance `d` from a site `a` with `|a|_∞ ≥ 2n`). -/
theorem box_not_cube {x a z : Pt 2} {n : ℕ} {s : ℝ} (ha : 2 * n ≤ supNorm a)
    (hs : (supNorm (x - a) : ℝ) + s < n) (hz : z ∈ boxAt x s) : z ∉ cube 2 n := by
  intro hzK
  have hz' : (supNorm (z - x) : ℝ) ≤ s := hz
  have h1 := supNorm_sub_le a x 0
  have h2 := supNorm_sub_le x z 0
  simp only [sub_zero] at h1 h2
  rw [supNorm_sub_comm a x] at h1
  rw [supNorm_sub_comm x z] at h2
  have h3 : (supNorm z : ℝ) ≤ n := by exact_mod_cast mem_cube_iff.1 hzK
  have h4 : (2 * n : ℝ) ≤ supNorm (x - a) + supNorm (z - x) + supNorm z := by
    exact_mod_cast ha.trans (h1.trans (by omega))
  linarith

/-- `Q_{d/2}(x)` does not meet `A`. -/
theorem small_box_not_mem {A : Set (Pt 2)} {x z : Pt 2} {d : ℕ} (hd : 1 ≤ d)
    (hx : distTo A x = d) (hz : z ∈ boxAt x ((d : ℝ) / 2)) : z ∉ A := by
  intro hzA
  have hz' : (supNorm (z - x) : ℝ) ≤ d / 2 := hz
  have h1 := distTo_le (z := x) hzA
  rw [hx, supNorm_sub_comm] at h1
  have h2 : (d : ℝ) ≤ supNorm (z - x) := by exact_mod_cast h1
  have h3 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  linarith

/-- `Q_s(x)` lies in `Q_{4n}` when `24 s ≤ n`, `n ≥ 15` and `x` is in the middle third. -/
theorem small_box_cube {w x z : Pt 2} {n : ℕ} {j : Fin 3} {s : ℝ} (hw : supNorm w ≤ 2 * n + 1)
    (hx : x ∈ midThird w n j) (hs : 24 * s ≤ n) (hn : 15 ≤ n) (hz : z ∈ boxAt x s) :
    z ∈ cube 2 (4 * n) := by
  have hz' : (supNorm (z - x) : ℝ) ≤ s := hz
  have h1 := supNorm_sub_le z x 0
  have h2 := supNorm_sub_le x w 0
  simp only [sub_zero] at h1 h2
  have h3 : (supNorm z : ℝ) ≤ supNorm (z - x) + supNorm (x - w) + supNorm w := by
    exact_mod_cast h1.trans (by omega)
  have hw' : (supNorm w : ℝ) ≤ 2 * n + 1 := by exact_mod_cast hw
  have hn' : (15 : ℝ) ≤ n := by exact_mod_cast hn
  have hj : (j.val : ℝ) * n ≤ 2 * n :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (show j.val ≤ 2 by omega)) (Nat.cast_nonneg n)
  have hx2 := hx.2
  rw [mem_cube_iff]
  have : (supNorm z : ℝ) ≤ (4 * n : ℕ) := by push_cast; linarith
  exact_mod_cast this

theorem boxAt_mono (x : Pt 2) {s s' : ℝ} (h : s ≤ s') : boxAt x s ⊆ boxAt x s' :=
  fun _ hz => le_trans hz h

/-- `Q_m(v)` contains at least `(2m + 1)²` sites. -/
theorem sq_le_ncard (v : Pt 2) (m : ℕ) : (2 * (m : ℝ) + 1) ^ 2 ≤ ((boxAt v m).ncard : ℝ) := by
  classical
  have hsub : (((cube 2 m).image (· + v) : Finset (Pt 2)) : Set (Pt 2)) ⊆ boxAt v m := by
    intro z hz
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
    show (supNorm (k + v - v) : ℝ) ≤ (m : ℝ)
    rw [add_sub_cancel_right]
    exact_mod_cast mem_cube_iff.1 hk
  have := Set.ncard_le_ncard hsub (boxAt_finite v m)
  rw [Set.ncard_coe_finset, card_image_of_injective _ (add_left_injective v)] at this
  rw [← card_cube2]
  exact_mod_cast this

end Step2Aux

/-- Step 2: for `t > 0`, a `c`-harmonic `h` and `U ⊆ {|h| ≤ t}`, let `w = (t - h)₊/(2t)` on `U` and
`w = 0` elsewhere. Then `0 ≤ w ≤ 1`, and `w` is `a`-subharmonic on every set `D` such that every
neighbour outside `U` of a site of `D ∩ U` lies in `A₊ = {h > t}` ("since `(t_n - h)₊` is
subharmonic and vanishes on `A₊`, the only part of `A` adjacent to `U`, the function `w` is
`a`-subharmonic on `Q_{n/12}(v)`"). -/
theorem theorem_1_5_a_step_2_w (c : Pt 2 → Fin 2 → ℝ) (hc : ∀ x j, 0 < c x j) (h : Pt 2 → ℝ)
    (hh : CHarmonic c h) {t : ℝ} (ht : 0 < t) (U D : Set (Pt 2)) (hU : U ⊆ {x | |h x| ≤ t})
    (hnb : ∀ z ∈ D ∩ U, ∀ y, ZAdj z y → y ∉ U → t < h y) :
    (∀ z, U.indicator (fun z => max (t - h z) 0 / (2 * t)) z ∈ Set.Icc (0 : ℝ) 1) ∧
      SubharmonicOn c (U.indicator fun z => max (t - h z) 0 / (2 * t)) D := by
  set f : Pt 2 → ℝ := fun z => max (t - h z) 0 / (2 * t) with hf
  set g : Pt 2 → ℝ := fun z => (t - h z) / (2 * t) with hg
  have h2t : 0 < 2 * t := by linarith
  have hUz : ∀ z ∈ U, f z = g z := fun z hz => by
    have := (abs_le.1 (show |h z| ≤ t from hU hz)).2
    simp only [hf, hg]
    rw [max_eq_left (by linarith)]
  have hfg : ∀ z, g z ≤ f z := fun z =>
    div_le_div_of_nonneg_right (le_max_left _ _) h2t.le
  refine ⟨fun z => ?_, ?_⟩
  · by_cases hz : z ∈ U
    · rw [Set.indicator_of_mem hz]
      obtain ⟨h1, h2⟩ := abs_le.1 (show |h z| ≤ t from hU hz)
      refine ⟨div_nonneg (le_max_right _ _) h2t.le, ?_⟩
      rw [div_le_one h2t]
      exact max_le (by linarith) (by linarith)
    · rw [Set.indicator_of_notMem hz]
      simp
  · intro z hzD
    have hgz : condLap c g z = 0 := by
      have : condLap c g z = -(1 / (2 * t)) * condLap c h z := by
        simp only [condLap, hg, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        field_simp
        ring
      rw [this, hh z, mul_zero]
    have edge : ∀ y, ZAdj z y → (z ∈ U → g y - g z ≤ U.indicator f y - U.indicator f z) ∧
        (z ∉ U → 0 ≤ U.indicator f y - U.indicator f z) := by
      intro y hzy
      have hy0 : 0 ≤ U.indicator f y := by
        by_cases hy : y ∈ U
        · rw [Set.indicator_of_mem hy]
          exact div_nonneg (le_max_right _ _) h2t.le
        · rw [Set.indicator_of_notMem hy]
      refine ⟨fun hz => ?_, fun hz => ?_⟩
      · rw [Set.indicator_of_mem hz, hUz z hz]
        by_cases hy : y ∈ U
        · rw [Set.indicator_of_mem hy]
          linarith [hfg y]
        · rw [Set.indicator_of_notMem hy]
          have := hnb z ⟨hzD, hz⟩ y hzy hy
          have : g y ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) h2t.le
          linarith
      · rw [Set.indicator_of_notMem hz]
        linarith
    by_cases hz : z ∈ U
    · have : condLap c g z ≤ condLap c (U.indicator f) z := by
        refine Finset.sum_le_sum fun j _ => ?_
        have e1 := (edge _ ⟨j, Or.inl rfl⟩).1 hz
        have e2 := (edge _ ⟨j, Or.inr rfl⟩).1 hz
        have := mul_le_mul_of_nonneg_left e1 (hc z j).le
        have := mul_le_mul_of_nonneg_left e2 (hc (z - unitVec j) j).le
        linarith
      linarith
    · refine Finset.sum_nonneg fun j _ => ?_
      exact add_nonneg (mul_nonneg (hc z j).le ((edge _ ⟨j, Or.inl rfl⟩).2 hz))
        (mul_nonneg (hc (z - unitVec j) j).le ((edge _ ⟨j, Or.inr rfl⟩).2 hz))

/-- **Step 2.** There are `c > 0` and `n₀`, depending only on `λ`, with the following property.
Let `a` be conductances with `λ⁻¹ ≤ a ≤ λ`, let `h` be `a`-harmonic and not constant on `Q_{2n}`
with `n ≥ n₀`, and let `w ∈ ∂Q_{2n}` lie in `A`, with an arc as in Step 1 in the annulus `j` about
`w`, whose component `U` is not adjacent to `A₋`. Then `h > t_n/2` on a square in `U ∩ Q_{4n}`
with at least `cn²` sites. -/
theorem theorem_1_5_a_step_2 {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ n₀ : ℕ, ∀ c : Pt 2 → Fin 2 → ℝ, CondBounds Λ c → ∀ h : Pt 2 → ℝ,
      CHarmonic c h → ∀ n : ℕ, n₀ ≤ n → (∃ x ∈ cube 2 (2 * n), h x ≠ h 0) →
      ∀ (w : Pt 2) (j : Fin 3) (x₀ x₁ : Pt 2), w ∈ outerBoundary (cube 2 (2 * n) : Set (Pt 2)) →
        w ∈ bigSet h (tMax h n) → Connection h n w j x₀ x₁ →
        ¬ Adjacent (compOf (connSet h n w j) x₀) (subSet h (tMax h n)) →
        ∃ (v : Pt 2) (r : ℝ), boxAt v r ⊆ compOf (connSet h n w j) x₀ ∧
          boxAt v r ⊆ (cube 2 (4 * n) : Set (Pt 2)) ∧
          c₀ * (n : ℝ) ^ 2 ≤ ((boxAt v r).ncard : ℝ) ∧ ∀ y ∈ boxAt v r, tMax h n / 2 < h y := by
  obtain ⟨C, β, hC, hβ, hL⟩ := lemma_5_2 hΛ
  -- the constant `δ`: `δ ≤ 1/24` and `C (12 δ)^β < 1/4`
  have hδex : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 24 ∧ C * (12 * δ) ^ β < 1 / 4 := by
    set δ₀ : ℝ := (1 / (8 * C)) ^ (1 / β) / 12 with hδ₀
    have hδ₀pos : 0 < δ₀ := by positivity
    refine ⟨min δ₀ (1 / 24), lt_min hδ₀pos (by norm_num), min_le_right _ _, ?_⟩
    have h1 : (12 * min δ₀ (1 / 24)) ^ β ≤ (12 * δ₀) ^ β :=
      Real.rpow_le_rpow (by have := lt_min hδ₀pos (by norm_num : (0 : ℝ) < 1 / 24); positivity)
        (by linarith [min_le_left δ₀ (1 / 24)]) hβ.le
    have h2 : (12 * δ₀) ^ β = 1 / (8 * C) := by
      rw [hδ₀, show 12 * ((1 / (8 * C)) ^ (1 / β) / 12) = (1 / (8 * C)) ^ (1 / β) by ring,
        ← Real.rpow_mul (by positivity), one_div_mul_cancel hβ.ne', Real.rpow_one]
    have h3 : C * (12 * min δ₀ (1 / 24)) ^ β ≤ C * (1 / (8 * C)) :=
      mul_le_mul_of_nonneg_left (h1.trans h2.le) hC.le
    have h4 : C * (1 / (8 * C)) = 1 / 8 := by field_simp
    linarith
  obtain ⟨δ, hδpos, hδ24, hCδ⟩ := hδex
  refine ⟨δ ^ 2 / 4, by positivity, ⌈2 / δ⌉₊ + 37, ?_⟩
  intro c hc h hh n hn hnc w j x₀ x₁ hw hwA hconn hnot
  have hc' : ∀ x j, 0 < c x j := fun x j =>
    lt_of_lt_of_le (inv_pos.2 (by linarith)) (hc x j).1
  have ht := Step2Aux.tMax_pos h n hnc
  have hA2 : ∀ a ∈ bigSet h (tMax h n), 2 * n ≤ supNorm a := fun a ha =>
    Step2Aux.le_supNorm_of_mem_bigSet h n ha
  have hw2 := Step2Aux.supNorm_le_of_outerBoundary hw
  -- the numbers
  have hn37 : (37 : ℝ) ≤ n := by
    have : 37 ≤ n := by omega
    exact_mod_cast this
  have hnδ : 2 / δ ≤ n := by
    have : ⌈2 / δ⌉₊ ≤ n := by omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast this)
  have hδn : 2 ≤ δ * n := by
    rw [div_le_iff₀ hδpos] at hnδ
    linarith
  set d : ℕ := ⌊δ * n⌋₊ with hd
  have hdle : (d : ℝ) ≤ δ * n := Nat.floor_le (by positivity)
  have hdlt : δ * n < d + 1 := Nat.lt_floor_add_one _
  have hd24 : (d : ℝ) ≤ n / 24 := by nlinarith
  have hd1R : (1 : ℝ) ≤ d := by linarith
  have hd1 : 1 ≤ d := by exact_mod_cast hd1R
  have hdn : d + 1 ≤ n := by
    have : (d : ℝ) + 1 ≤ n := by linarith
    exact_mod_cast this
  obtain ⟨v, hvmid, hvU, hvd⟩ := Step2Aux.exists_site h n w j x₀ x₁ hconn hA2 d hd1 hdn
  obtain ⟨a, ha, hva⟩ := Step2Aux.distTo_spec ⟨w, hwA⟩ v
  rw [hvd] at hva
  have hx₀ : x₀ ∈ connSet h n w j := hconn.1.1
  -- geometry of `Q_{n/12 + 1}(v)`
  have hQ1 : ∀ y ∈ boxAt v ((n : ℝ) / 12 + 1), y ∈ annulus w n j := fun y hy =>
    Step2Aux.box_annulus hvmid (by linarith) hy
  have hQ2 : ∀ y ∈ boxAt v ((n : ℝ) / 12 + 1), y ∉ cube 2 n := fun y hy =>
    Step2Aux.box_not_cube (hA2 a ha) (by rw [hva]; linarith) hy
  have hUsub : compOf (connSet h n w j) x₀ ⊆ connSet h n w j :=
    LevelSetsAux.compOf_subset hx₀
  have hU' : compOf (connSet h n w j) x₀ ⊆ {x | |h x| ≤ tMax h n} := fun z hz =>
    show |h z| ≤ tMax h n from not_lt.1 fun h' => (hUsub hz).2 (Set.mem_union_right _ h')
  have hnb : ∀ z ∈ boxAt v ((n : ℝ) / 12) ∩ compOf (connSet h n w j) x₀, ∀ y, ZAdj z y →
      y ∉ compOf (connSet h n w j) x₀ → tMax h n < h y := by
    rintro z ⟨hzQ, hzU⟩ y hzy hyU
    have hyQ : y ∈ boxAt v ((n : ℝ) / 12 + 1) := by
      have h1 := Step2Aux.supNorm_sub_le y z v
      rw [Step2Aux.zadj_supNorm hzy] at h1
      have : (supNorm (z - v) : ℝ) ≤ n / 12 := hzQ
      show (supNorm (y - v) : ℝ) ≤ n / 12 + 1
      have : (supNorm (y - v) : ℝ) ≤ 1 + supNorm (z - v) := by exact_mod_cast h1
      linarith
    by_contra hle
    rw [not_lt] at hle
    by_cases hyA : y ∈ bigSet h (tMax h n)
    · have hlt : h y < -tMax h n := by
        rcases lt_abs.1 (show tMax h n < |h y| from hyA) with h1 | h1
        · linarith
        · linarith
      exact hnot ⟨z, hzU, y, hlt, hzy⟩
    · exact hyU (LevelSetsAux.compOf_step hx₀ hzU hzy ⟨hQ1 y hyQ, fun hy' =>
        hy'.elim (hQ2 y hyQ) hyA⟩)
  obtain ⟨hw01, hsub⟩ := theorem_1_5_a_step_2_w c hc' h hh ht (compOf (connSet h n w j) x₀)
    (boxAt v ((n : ℝ) / 12)) hU' hnb
  obtain ⟨S, hSinf, hSconn, haS, hSA⟩ := Step2Aux.exists_infinite_comp c hc' h hh _ ha
  have hSbox : (S ∩ boxAt v d).Nonempty :=
    ⟨a, haS, show (supNorm (a - v) : ℝ) ≤ d by rw [Step2Aux.supNorm_sub_comm, hva]⟩
  have hW0 : ∀ z ∈ S, (compOf (connSet h n w j) x₀).indicator
      (fun z => max (tMax h n - h z) 0 / (2 * tMax h n)) z = 0 := fun z hz =>
    Set.indicator_of_notMem (fun hzU => absurd (show |h z| ≤ tMax h n from hU' hzU) (not_le.2 (hSA hz))) _
  have hbound := hL c hc v (d : ℝ) ((n : ℝ) / 12) hd1R (by linarith) S hSinf hSconn hSbox _ hw01
    hW0 (fun z hz => hsub z hz.1)
  -- the bound `w < 1/4` on `Q_d(v)`
  have hquarter : ∀ y ∈ boxAt v (d : ℝ), (compOf (connSet h n w j) x₀).indicator
      (fun z => max (tMax h n - h z) 0 / (2 * tMax h n)) y < 1 / 4 := by
    intro y hy
    refine lt_of_le_of_lt (hbound y hy) (lt_of_le_of_lt ?_ hCδ)
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_ hβ.le) hC.le
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  -- the square `Q_m(v)`, `m = ⌊d/2⌋`
  have hm : ((d / 2 : ℕ) : ℝ) ≤ (d : ℝ) / 2 := Nat.cast_div_le
  have hsmall : boxAt v ((d : ℝ) / 2) ⊆ boxAt v ((n : ℝ) / 12 + 1) := 
    Step2Aux.boxAt_mono v (by linarith)
  have hbox : boxAt v ((d : ℝ) / 2) ⊆ connSet h n w j := fun z hz =>
    ⟨hQ1 z (hsmall hz), fun hzu =>
      hzu.elim (hQ2 z (hsmall hz)) (Step2Aux.small_box_not_mem hd1 hvd hz)⟩
  have hboxU : ∀ z ∈ boxAt v ((d : ℝ) / 2), z ∈ compOf (connSet h n w j) x₀ := by
    intro z hz
    rw [← LevelSetsAux.compOf_eq hvU]
    exact LevelSetsAux.compOf_mono hbox v (Step2Aux.mem_compOf_boxAt hz)
  have hmd : ((d / 2 : ℕ) : ℝ) ≤ d := by exact_mod_cast Nat.div_le_self d 2
  refine ⟨v, ((d / 2 : ℕ) : ℝ), fun z hz => hboxU z (le_trans hz hm), ?_, ?_, ?_⟩
  · intro z hz
    exact Finset.mem_coe.2 (Step2Aux.small_box_cube hw2 hvmid (s := ((d / 2 : ℕ) : ℝ))
      (by linarith) (by omega) hz)
  · have h2m : (d : ℝ) ≤ 2 * ((d / 2 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (show d ≤ 2 * (d / 2) + 1 by omega)
    have h3 : δ * n / 2 ≤ 2 * ((d / 2 : ℕ) : ℝ) + 1 := by linarith
    calc δ ^ 2 / 4 * (n : ℝ) ^ 2 = (δ * n / 2) ^ 2 := by ring
      _ ≤ (2 * ((d / 2 : ℕ) : ℝ) + 1) ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
      _ ≤ _ := Step2Aux.sq_le_ncard v _
  · intro y hy
    have hyU := hboxU y (le_trans hy hm)
    have h1 := hquarter y (le_trans hy hmd)
    rw [Set.indicator_of_mem hyU, div_lt_iff₀ (by linarith)] at h1
    have h2 := lt_of_le_of_lt (le_max_left _ _) h1
    linarith

end StationaryHarmonic.Elliptic
