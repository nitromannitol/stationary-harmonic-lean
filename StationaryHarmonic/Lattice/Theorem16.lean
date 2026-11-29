import StationaryHarmonic.Lattice.Levels
import StationaryHarmonic.Lattice.Correction
import StationaryHarmonic.Homogenization.Counterexample

/-!
# Section 5.3: Theorem 1.6 (Steps 2–3)

Paper: Section 5.3, the proof of Theorem 1.6, Steps 2
and 3, and Theorem 1.6 (Section 1.3). The names `levels_step_3` and `levels_step_4` keep the step
numbers of the text this file was first written from, where the paper's Steps 2 and 3 are Steps 3 and 4.
`Planarity/Higher.lean` restates these results.

Notation as in `Lattice/Levels.lean` (`β` is `K`, the last round in which `y` is marked is `level U y`,
`▱x` is `piece U x`). `𝒩(x)`, the set of `x` and its six neighbours, is `starY x`; `k`, the last round
in which a site of `𝒩(x)` is marked, is `(starY x).sup (level U)`; `𝒩^{(k)}(x)` is the set of
`y ∈ starY x` with `level U y = k`; the comparison function `u` of Step 2 is the `g` of
`levels_step_3`; `p(x)` is `parent dir (hLev K U) x` for an order `dir` of the six directions. "It
suffices to treat `d = 3`, since an example on `ℤ³` extends to `ℤ^d` by stacking copies": Homogenization's
`extend_dim` (constant in the other coordinates, conductance `1` on the other edges).

| Lean | Paper |
| --- | --- |
| `levels_step_3` | Step 2: a function `u` with `Δu = 0`, `u = h` on `𝒩^{(k)}(x)` and `u = 0` on `𝒩(x) ∖ 𝒩^{(k)}(x)` |
| `levels_step_4` | Step 3: (5.1) holds with `ε = 12/β` |
| `theorem_1_6_three` | Step 3, conclusion: "Lemma 5.3 now completes the proof", for `d = 3` and every `β > 108/(1 - λ⁻¹)` |
| `Homogenization.extend_dim` | "an example on `ℤ³` extends to `ℤ^d` by stacking copies" (reused) |
| `theorem_1_6` | **Theorem 1.6** (same statement as `Homogenization.theorem_1_6_construction`) |
-/

noncomputable section

open Finset MeasureTheory

namespace StationaryHarmonic.Lattice

open StationaryHarmonic.LSA (discreteLaplacian)
open StationaryHarmonic.Homogenization.Construction (mu_pos one_lt_mu lap_eq uLin_add_unitVec uLin_sub_unitVec
  fin3_facts parent_max)
open LevelsAux

/-! ## Helpers: the set `𝒩(x)`, and the sites of `𝒩(x)` on one plane -/

namespace Thm16Aux

lemma mem_starY_self (x : Pt 3) : x ∈ starY x := Finset.mem_insert_self _ _

lemma add_mem_starY (x : Pt 3) (j : Fin 3) : x + unitVec j ∈ starY x := by
  refine Finset.mem_insert_of_mem
    (Finset.mem_image.2 ⟨⟨j.val, by omega⟩, Finset.mem_univ _, ?_⟩)
  fin_cases j <;> rfl

lemma sub_mem_starY (x : Pt 3) (j : Fin 3) : x - unitVec j ∈ starY x := by
  refine Finset.mem_insert_of_mem
    (Finset.mem_image.2 ⟨⟨j.val + 3, by omega⟩, Finset.mem_univ _, ?_⟩)
  rw [sub_eq_add_neg]
  fin_cases j <;> rfl

/-- A site of `𝒩(x)` is `x` or `x ± e_j`. -/
lemma starY_cases {x y : Pt 3} (hy : y ∈ starY x) :
    y = x ∨ ∃ j, y = x + unitVec j ∨ y = x - unitVec j := by
  rcases Finset.mem_insert.1 hy with rfl | hy
  · exact Or.inl rfl
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hy
  right
  fin_cases k
  exacts [⟨0, .inl rfl⟩, ⟨1, .inl rfl⟩, ⟨2, .inl rfl⟩,
    ⟨0, .inr (sub_eq_add_neg _ _).symm⟩, ⟨1, .inr (sub_eq_add_neg _ _).symm⟩,
    ⟨2, .inr (sub_eq_add_neg _ _).symm⟩]

/-- On `𝒩(x)`, each `v_l` takes values within `1` of `v_l(x)`. -/
lemma uLin_starY (l : Fin 3) {x y : Pt 3} (hy : y ∈ starY x) : |uLin l y - uLin l x| ≤ 1 := by
  rcases starY_cases hy with rfl | ⟨j, rfl | rfl⟩
  · simp
  · rw [uLin_add_unitVec]; split_ifs <;> simp
  · rw [uLin_sub_unitVec]; split_ifs <;> simp

/-- The parent of `x` lies in `𝒩(x)`. -/
lemma parent_mem_starY {dir : Fin 6 → Pt 3} (hdir : ValidDirs dir) (h : Pt 3 → ℝ) (x : Pt 3) :
    parent dir h x ∈ starY x := by
  obtain ⟨i, hi | hi⟩ := hdir.2 (Fin.find _ (Homogenization.exists_maxDir dir h x))
  · unfold parent; rw [hi]; exact add_mem_starY x i
  · unfold parent; rw [hi, ← sub_eq_add_neg]; exact sub_mem_starY x i

/-- `(c + 1)/m = c/m` unless `m ∣ c + 1`. -/
lemma ediv_add_one_eq {m c : ℤ} (hm : 0 < m) (h : ¬ m ∣ c + 1) : (c + 1) / m = c / m := by
  have h1 := Int.mul_ediv_add_emod c m
  have r0 := Int.emod_nonneg c hm.ne'
  have r1 := Int.emod_lt_of_pos c hm
  have r2 : c % m + 1 ≠ m := by
    intro he
    exact h ⟨c / m + 1, by linarith⟩
  refine ((Int.ediv_emod_unique (r := c % m + 1) hm).2 ⟨?_, ?_, ?_⟩).1
  · linarith
  · omega
  · omega

/-- Two integers at distance at most `1`, neither divisible by `m`, have the same quotient. -/
lemma ediv_eq_of_not_dvd {m a b : ℤ} (hm : 0 < m) (ha : ¬ m ∣ a) (hb : ¬ m ∣ b)
    (hab : |b - a| ≤ 1) : b / m = a / m := by
  rcases abs_le.1 hab with ⟨h1, h2⟩
  rcases (by omega : b = a - 1 ∨ b = a ∨ b = a + 1) with rfl | rfl | rfl
  · have := ediv_add_one_eq hm (c := a - 1) (by rwa [sub_add_cancel])
    rw [sub_add_cancel] at this
    exact this.symm
  · rfl
  · exact ediv_add_one_eq hm hb

/-- No site of `𝒩(x)` is marked in a round after `k`, the last round in which a site of `𝒩(x)` is
marked. -/
lemma not_marked_starY {U : OmegaU} (hU : HasTop U) {x y : Pt 3} (hy : y ∈ starY x) {k : ℕ}
    (hk : (starY x).sup (level U) < k) : ¬ Marked U k y :=
  not_marked_of_level_lt hU (lt_of_le_of_lt (Finset.le_sup (f := level U) hy) hk)

/-- The planes marked in rounds `k + 1`, `k + 2` do not meet `𝒩(x)`, and the values of `v_{i+1}`,
`v_{i+2}` on `𝒩(x)` are within `1` of those at `x`: all of `𝒩(x)` lies between consecutive marked
planes of each family. -/
lemma quot_starY {U : OmegaU} (hU : HasTop U) {x y : Pt 3} (hy : y ∈ starY x) {j : ℕ}
    (hj : 0 < j) :
    (uLin (levIdx ((starY x).sup (level U) + j)) y -
        ((U ((starY x).sup (level U) + j) : ℕ) : ℤ)) / 2 ^ ((starY x).sup (level U) + j) =
      (uLin (levIdx ((starY x).sup (level U) + j)) x -
        ((U ((starY x).sup (level U) + j) : ℕ) : ℤ)) / 2 ^ ((starY x).sup (level U) + j) := by
  refine ediv_eq_of_not_dvd (by positivity) (not_marked_starY hU (mem_starY_self x) (by omega))
    (not_marked_starY hU hy (by omega)) ?_
  rw [sub_sub_sub_cancel_right]
  exact uLin_starY _ hy

/-- Sites of `𝒩(x)` on one plane `Π = {v_i = s}` marked in round `k`, `i = i_k`, lie in a single
parallelogram. -/
lemma sameCell_starY {U : OmegaU} (hU : HasTop U) {x y y' : Pt 3} (hy : y ∈ starY x)
    (hy' : y' ∈ starY x)
    (hv : uLin (levIdx ((starY x).sup (level U))) y' =
      uLin (levIdx ((starY x).sup (level U))) y) :
    sameCell U ((starY x).sup (level U)) y y' := by
  refine ⟨hv, fun j hj => ⟨?_, not_marked_starY hU hy' ?_⟩⟩
  · have hj0 : 0 < j := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj; omega
    rw [quot_starY hU hy' hj0, quot_starY hU hy hj0]
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hj; omega

/-- Sites in the same parallelogram have the same parallelograms. -/
lemma sameCell_iff {U : OmegaU} {k : ℕ} {a b : Pt 3} (h : sameCell U k a b) (z : Pt 3) :
    sameCell U k a z ↔ sameCell U k b z := by
  obtain ⟨h1, h2⟩ := h
  constructor
  · rintro ⟨hz1, hz2⟩
    exact ⟨hz1.trans h1.symm,
      fun j hj => ⟨(hz2 j hj).1.trans (h2 j hj).1.symm, (hz2 j hj).2⟩⟩
  · rintro ⟨hz1, hz2⟩
    exact ⟨hz1.trans h1, fun j hj => ⟨(hz2 j hj).1.trans (h2 j hj).1, (hz2 j hj).2⟩⟩

/-- Sites last marked in the same round, in the same parallelogram, have the same minima `ℓ_j`. -/
lemma ellMin_eq_of_sameCell {U : OmegaU} {k : ℕ} {a b : Pt 3} (hla : level U a = k)
    (hlb : level U b = k) (h : sameCell U k a b) (j : Fin 3) : ellMin U b j = ellMin U a j := by
  have : piece U b = piece U a := by
    ext z
    show sameCell U (level U b) b z ↔ sameCell U (level U a) a z
    rw [hla, hlb]
    exact (sameCell_iff h z).symm
  simp only [ellMin, this]

/-- Being marked in round `k` depends on `v_{i_k}` only. -/
lemma marked_iff_of_uLin_eq {U : OmegaU} {k : ℕ} {a b : Pt 3}
    (h : uLin (levIdx k) a = uLin (levIdx k) b) : Marked U k a ↔ Marked U k b := by
  unfold Marked; rw [h]

/-- A site of `𝒩(x)` lies in `𝒩^{(k)}(x)` iff it is marked in round `k`. -/
lemma level_eq_sup_iff {U : OmegaU} (hU : HasTop U) {x y : Pt 3} (hy : y ∈ starY x) :
    level U y = (starY x).sup (level U) ↔ Marked U ((starY x).sup (level U)) y := by
  constructor
  · intro h; rw [← h]; exact level_mem hU y
  · intro h; exact le_antisymm (Finset.le_sup (f := level U) hy) (le_level hU h)

/-- The harmonic function (5.2), `(-1)^{z_{i+1}} μ^{z_i} 1{v_i(z) = s}`, supported on a plane. -/
def planeFn (i : Fin 3) (s : ℤ) (z : Pt 3) : ℝ :=
  if uLin i z = s then (-1 : ℝ) ^ (z (i + 1)) * mu ^ (z i) else 0

lemma lap_const_mul (C : ℝ) (f : Pt 3 → ℝ) (y : Pt 3) :
    discreteLaplacian (fun z => C * f z) y = C * discreteLaplacian f y := by
  unfold discreteLaplacian
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma lap_add3 (f₁ f₂ f₃ : Pt 3 → ℝ) (y : Pt 3) :
    discreteLaplacian (fun z => f₁ z + f₂ z + f₃ z) y =
      discreteLaplacian f₁ y + discreteLaplacian f₂ y + discreteLaplacian f₃ y := by
  unfold discreteLaplacian
  rw [← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

end Thm16Aux

open Thm16Aux

/-- Step 2: for every site `x`, with `k` the last round in which a site of `𝒩(x)` is marked, there
is `u : ℤ³ → ℝ` with `Δu = 0`, `u = h` on `𝒩^{(k)}(x)` and `u = 0` on `𝒩(x) ∖ 𝒩^{(k)}(x)` (the
function `g` below). -/
theorem levels_step_3 (K : ℝ) (U : OmegaU) (hU : HasTop U) (x : Pt 3) :
    ∃ g : Pt 3 → ℝ, (∀ y, discreteLaplacian g y = 0) ∧
      ∀ y ∈ starY x, g y = if level U y = (starY x).sup (level U) then hLev K U y else 0 := by
  set r := (starY x).sup (level U) with hr
  -- the term for the plane `Π = {v_i = v_i(ρ)}`, `i = i_k`, through a site `ρ ∈ 𝒩^{(k)}(x)`
  let G : Pt 3 → Pt 3 → ℝ := fun ρ z => if uLin (levIdx r) z = uLin (levIdx r) ρ then
    amp K r * (-1 : ℝ) ^ (z (levIdx r + 1) - ellMin U ρ (levIdx r + 1)) *
      mu ^ (z (levIdx r) - ellMin U ρ (levIdx r)) else 0
  let F : Pt 3 → Pt 3 → ℝ := fun ρ z => if level U ρ = r then G ρ z else 0
  have hG : ∀ ρ y, discreteLaplacian (G ρ) y = 0 := by
    intro ρ y
    have : G ρ = fun z => (amp K r * ((-1 : ℝ) ^ ellMin U ρ (levIdx r + 1))⁻¹ *
        (mu ^ ellMin U ρ (levIdx r))⁻¹) * planeFn (levIdx r) (uLin (levIdx r) ρ) z := by
      funext z
      simp only [G, planeFn]
      split_ifs
      · rw [zpow_sub₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_sub₀ mu_pos.ne']; ring
      · simp
    rw [this, lap_const_mul]
    exact mul_eq_zero_of_right _ (Homogenization.plane_harmonic _ _ y)
  have hF : ∀ ρ y, discreteLaplacian (F ρ) y = 0 := by
    intro ρ y
    by_cases hρ : level U ρ = r
    · have : F ρ = G ρ := funext fun z => if_pos hρ
      rw [this]; exact hG ρ y
    · have : F ρ = fun _ => 0 := funext fun z => if_neg hρ
      rw [this]; simp [discreteLaplacian]
  refine ⟨fun z => F (x - unitVec (levIdx r + 1)) z + F x z + F (x + unitVec (levIdx r + 1)) z,
    fun y => by rw [lap_add3, hF, hF, hF]; ring, ?_⟩
  intro y hy
  -- the term vanishes off `Π`
  have hF0 : ∀ ρ, uLin (levIdx r) y ≠ uLin (levIdx r) ρ → F ρ y = 0 := by
    intro ρ hne; simp only [F, G, if_neg hne]; split_ifs <;> rfl
  -- on `𝒩(x) ∩ Π`, the term equals `h` on `𝒩^{(k)}(x)` and `0` elsewhere
  have hF1 : ∀ ρ ∈ starY x, uLin (levIdx r) y = uLin (levIdx r) ρ →
      F ρ y = if level U y = r then hLev K U y else 0 := by
    intro ρ hρ heq
    have hlev : level U ρ = r ↔ level U y = r := by
      rw [hr, level_eq_sup_iff hU hρ, level_eq_sup_iff hU hy]
      exact marked_iff_of_uLin_eq heq.symm
    simp only [F]
    by_cases hy' : level U y = r
    · rw [if_pos (hlev.2 hy'), if_pos hy']
      simp only [G, if_pos heq]
      have hsc : sameCell U r ρ y := sameCell_starY hU hρ hy heq
      rw [hLev, if_pos hU, hy', ellMin_eq_of_sameCell (hlev.2 hy') hy' hsc,
        ellMin_eq_of_sameCell (hlev.2 hy') hy' hsc]
    · rw [if_neg (mt hlev.1 hy'), if_neg hy']
  have hc := abs_le.1 (uLin_starY (levIdx r) hy)
  have v1 : uLin (levIdx r) (x - unitVec (levIdx r + 1)) = uLin (levIdx r) x - 1 := by
    rw [uLin_sub_unitVec, if_neg (fin3_facts _).1]
  have v2 : uLin (levIdx r) (x + unitVec (levIdx r + 1)) = uLin (levIdx r) x + 1 := by
    rw [uLin_add_unitVec, if_neg (fin3_facts _).1]
  have m1 := sub_mem_starY x (levIdx r + 1)
  have m2 := add_mem_starY x (levIdx r + 1)
  have m0 := mem_starY_self x
  show F (x - unitVec (levIdx r + 1)) y + F x y + F (x + unitVec (levIdx r + 1)) y = _
  rcases (by omega : uLin (levIdx r) y = uLin (levIdx r) x - 1 ∨
      uLin (levIdx r) y = uLin (levIdx r) x ∨ uLin (levIdx r) y = uLin (levIdx r) x + 1)
    with h | h | h
  · rw [hF1 _ m1 (by rw [v1, h]), hF0 _ (by omega), hF0 _ (by rw [v2]; omega)]; ring
  · rw [hF1 _ m0 h, hF0 _ (by rw [v1]; omega), hF0 _ (by rw [v2]; omega)]; ring
  · rw [hF1 _ m2 (by rw [v2, h]), hF0 _ (by rw [v1]; omega), hF0 _ (by omega)]; ring

/-- Step 3: (5.1) holds with `ε = 12/β`: `|h(p(x))| ≥ (3+2√2)|h(x)|` and `6|Δh(x)| ≤ 12β⁻¹|h(p(x))|`. -/
theorem levels_step_4 {K : ℝ} (hK : mu < K) (U : OmegaU) (hU : HasTop U) (dir : Fin 6 → Pt 3)
    (hdir : ValidDirs dir) (x : Pt 3) :
    mu * |hLev K U x| ≤ |hLev K U (parent dir (hLev K U) x)| ∧
      6 * |discreteLaplacian (hLev K U) x| ≤ 12 / K * |hLev K U (parent dir (hLev K U) x)| := by
  have hK1 : 1 ≤ K := by linarith [one_lt_mu]
  have hK0 : 0 < K := by linarith
  set r := (starY x).sup (level U) with hr
  have hle : ∀ y ∈ starY x, level U y ≤ r := fun y hy => Finset.le_sup (f := level U) hy
  -- the parent maximizes `|h|` over the neighbours of `x`
  have hmax : ∀ y ∈ starY x, y ≠ x →
      |hLev K U y| ≤ |hLev K U (parent dir (hLev K U) x)| := by
    intro y hy hyx
    rcases starY_cases hy with rfl | ⟨j, rfl | rfl⟩
    · exact absurd rfl hyx
    · exact (parent_max dir hdir _ x j).1
    · exact (parent_max dir hdir _ x j).2
  -- a neighbour `y₀ ∈ 𝒩^{(k)}(x)` with `|h(y₀)| ≥ (3+2√2)|h(x)|`
  have hnb : ∃ y₀ ∈ starY x, y₀ ≠ x ∧ level U y₀ = r ∧
      mu * |hLev K U x| ≤ |hLev K U y₀| := by
    by_cases hx : level U x = r
    · -- `x + e_i` lies on the same plane and in the same piece as `x`
      have hm1 := add_mem_starY x (levIdx r)
      have hv : uLin (levIdx r) (x + unitVec (levIdx r)) = uLin (levIdx r) x := by
        rw [uLin_add_unitVec, if_pos rfl, add_zero]
      have hl1 : level U (x + unitVec (levIdx r)) = r := by
        rw [hr, level_eq_sup_iff hU hm1, marked_iff_of_uLin_eq hv, ← level_eq_sup_iff hU
          (mem_starY_self x)]
        exact hx
      have hsc := sameCell_starY hU (mem_starY_self x) hm1 hv
      refine ⟨_, hm1, fun he => ?_, hl1, le_of_eq ?_⟩
      · have := congrFun he (levIdx r)
        simp [unitVec] at this
      · rw [abs_hLev hK1 hU, abs_hLev hK1 hU, hl1, hx,
          ellMin_eq_of_sameCell hx hl1 hsc, Homogenization.Construction.add_unitVec_self,
          show x (levIdx r) + 1 - ellMin U x (levIdx r) = x (levIdx r) - ellMin U x (levIdx r) + 1
            by ring, zpow_add_one₀ mu_pos.ne']
        ring
    · -- otherwise some neighbour has level `r > m(x)`, and there `|h| > K|h(x)|` by (5.4)
      obtain ⟨y₀, hy₀, hy₀r⟩ :=
        Finset.exists_mem_eq_sup (starY x) ⟨x, mem_starY_self x⟩ (level U)
      have hlt : level U x < r := lt_of_le_of_ne (hle x (mem_starY_self x)) hx
      refine ⟨y₀, hy₀, fun he => hx (by rw [hr, hy₀r, he]), hy₀r.symm, ?_⟩
      have h1 := eq_5_5 hK1 U hU (hy₀r ▸ hlt : level U x < level U y₀)
      have h2 : K * |hLev K U x| < |hLev K U y₀| := by
        rwa [lt_inv_mul_iff₀ hK0] at h1
      nlinarith [abs_nonneg (hLev K U x)]
  obtain ⟨y₀, hy₀, hy₀x, hy₀r, hy₀h⟩ := hnb
  have hpar := hmax y₀ hy₀ hy₀x
  -- `p(x) ∈ 𝒩^{(k)}(x)`, by (5.4)
  have hpY := parent_mem_starY hdir (hLev K U) x
  have hpr : level U (parent dir (hLev K U) x) = r := by
    refine le_antisymm (hle _ hpY) (not_lt.1 fun hlt => ?_)
    have := eq_5_5 hK1 U hU (hy₀r ▸ hlt)
    have : K⁻¹ * |hLev K U y₀| ≤ |hLev K U y₀| :=
      mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ hK1)
    linarith
  refine ⟨hy₀h.trans hpar, ?_⟩
  -- `|h - u| < β⁻¹|h(p(x))|` on `𝒩(x)`, by (5.4)
  obtain ⟨g, hg, hgY⟩ := levels_step_3 K U hU x
  have hb : ∀ y ∈ starY x,
      |hLev K U y - g y| ≤ K⁻¹ * |hLev K U (parent dir (hLev K U) x)| := by
    intro y hy
    rw [hgY y hy]
    split_ifs with hyr
    · rw [sub_self, abs_zero]; positivity
    · rw [sub_zero]
      exact (eq_5_5 hK1 U hU (hpr ▸ lt_of_le_of_ne (hle y hy) hyr)).le
  have e1 := lap_eq (hLev K U) x 0
  have e2 := lap_eq g x 0
  have e3 := hg x
  have b0 := abs_le.1 (hb x (mem_starY_self x))
  have b1 := abs_le.1 (hb _ (add_mem_starY x 0))
  have b2 := abs_le.1 (hb _ (sub_mem_starY x 0))
  have b3 := abs_le.1 (hb _ (add_mem_starY x (0 + 1)))
  have b4 := abs_le.1 (hb _ (sub_mem_starY x (0 + 1)))
  have b5 := abs_le.1 (hb _ (add_mem_starY x (0 + 2)))
  have b6 := abs_le.1 (hb _ (sub_mem_starY x (0 + 2)))
  rw [show 12 / K * |hLev K U (parent dir (hLev K U) x)| =
    12 * (K⁻¹ * |hLev K U (parent dir (hLev K U) x)|) by ring,
    show 6 * |discreteLaplacian (hLev K U) x| = |6 * discreteLaplacian (hLev K U) x| by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]]
  rw [abs_le]
  constructor <;> linarith

/-- Step 3, conclusion: Theorem 1.6 for `d = 3`, with `h = hLev K` on `(OmegaU, PU)` and the
conductances of Lemma 5.3 (`a ≡ 1` on the null event where some site is marked in infinitely many
rounds). -/
theorem theorem_1_6_three {Λ : ℝ} (hΛ : 1 < Λ) {K : ℝ} (hK : 108 / (1 - Λ⁻¹) < K) :
    ∃ c : OmegaU → Pt 3 → Fin 3 → ℝ, (∀ x j, Measurable fun U => c U x j) ∧
      (∀ z : Pt 3, PU.map (fun U => (shiftC z (c U), shiftF z (hLev K U))) =
        PU.map (fun U => (c U, hLev K U))) ∧
      (∀ U x j, Λ⁻¹ < c U x j ∧ c U x j < Λ) ∧ (∀ᵐ U ∂PU, CHarmonic (c U) (hLev K U)) ∧
      ∀ᵐ U ∂PU, ∃ x, hLev K U x ≠ hLev K U 0 := by
  classical
  have hΛ0 : 0 < Λ := by linarith
  have hε1 : 0 < 1 - Λ⁻¹ := by rw [sub_pos]; exact inv_lt_one_of_one_lt₀ hΛ
  have hε1' : 1 - Λ⁻¹ < 1 := by have := inv_pos.2 hΛ0; linarith
  have h108 : 108 < K := by
    have : 108 < 108 / (1 - Λ⁻¹) := by rw [lt_div_iff₀ hε1]; linarith
    linarith
  have hK0 : 0 < K := by linarith
  have hK1 : 1 ≤ K := by linarith
  have hmuK : mu < K := by
    have : mu < 6 := by have := Homogenization.mu_add_inv; have := inv_pos.2 mu_pos; linarith
    linarith
  -- `ε = 12/β`: `9ε = 108/β < 1 - λ⁻¹ ≤ λ - 1`
  have hε : 0 < 12 / K := by positivity
  have hε9 : 12 / K < 1 / 9 := by rw [div_lt_div_iff₀ hK0 (by norm_num)]; linarith
  have h9ε : 9 * (12 / K) < 1 - Λ⁻¹ := by
    rw [show 9 * (12 / K) = 108 / K by ring, div_lt_iff₀ hK0]
    rw [div_lt_iff₀ hε1] at hK
    linarith
  obtain ⟨Φ, hΦm, hΦ⟩ := lemma_5_6 hε hε9 stdDirs Homogenization.CounterexampleAux.validDirs_std
  -- Steps 1 and 3: `|h| ≥ 1` and (5.1) on the almost sure event `HasTop`
  have hhyp : ∀ U, HasTop U → (∀ x, 1 ≤ |hLev K U x|) ∧
      ∀ x, mu * |hLev K U x| ≤ |hLev K U (parent stdDirs (hLev K U) x)| ∧
        6 * |discreteLaplacian (hLev K U) x| ≤
          12 / K * |hLev K U (parent stdDirs (hLev K U) x)| :=
    fun U hU => ⟨fun x => one_le_abs_hLev hK1 U x,
      fun x => levels_step_4 hmuK U hU stdDirs Homogenization.CounterexampleAux.validDirs_std x⟩
  -- the conductances of Lemma 5.3 on `HasTop`, and `1` on the null event of (a)
  let c : OmegaU → Pt 3 → Fin 3 → ℝ := fun U =>
    if HasTop U then Φ (hLev K U) else fun _ _ => 1
  have hHm : Measurable fun U : OmegaU => hLev K U := measurable_pi_lambda _ (hLev_measurable K)
  have hcm : Measurable c := Measurable.ite measurableSet_hasTop (hΦm.comp hHm) measurable_const
  refine ⟨c, fun x j => (measurable_pi_apply j).comp ((measurable_pi_apply x).comp hcm),
    ?_, ?_, ?_, ?_⟩
  · -- joint stationarity: translating the sites is `shiftU z`, which preserves `PU`
    intro z
    have hpt : (fun U => (shiftC z (c U), shiftF z (hLev K U))) =
        (fun U => (c U, hLev K U)) ∘ shiftU z := by
      funext U
      have hh : shiftF z (hLev K U) = hLev K (shiftU z U) :=
        funext fun x => hLev_shift K U z x
      simp only [Function.comp_apply, Prod.mk.injEq]
      refine ⟨?_, hh⟩
      by_cases hU : HasTop U
      · have hU' : HasTop (shiftU z U) := (hasTop_shiftU z U).2 hU
        simp only [c, if_pos hU, if_pos hU']
        rw [← hh]
        exact ((hΦ _ (hhyp U hU).1 (hhyp U hU).2).2.2 z).symm
      · have hU' : ¬ HasTop (shiftU z U) := fun h => hU ((hasTop_shiftU z U).1 h)
        simp only [c, if_neg hU, if_neg hU']
        rfl
    rw [hpt, ← Measure.map_map (hcm.prodMk hHm) (measurable_shiftU z), PU_shiftU]
  · -- `λ⁻¹ < c < λ`
    intro U x j
    by_cases hU : HasTop U
    · have hb := abs_le.1 ((hΦ _ (hhyp U hU).1 (hhyp U hU).2).1 x j)
      have hΛ2 := Homogenization.CounterexampleAux.one_sub_inv_le hΛ
      simp only [c, if_pos hU]
      constructor <;> linarith [hb.1, hb.2]
    · simp only [c, if_neg hU]
      exact ⟨inv_lt_one_of_one_lt₀ hΛ, hΛ⟩
  · -- `h` is almost surely `c`-harmonic
    filter_upwards [hasTop_ae] with U hU
    simp only [c, if_pos hU]
    exact (hΦ _ (hhyp U hU).1 (hhyp U hU).2).2.1
  · -- since `|h(p(x))| > |h(x)|`, `h` is almost surely not constant
    filter_upwards [hasTop_ae] with U hU
    refine ⟨parent stdDirs (hLev K U) 0, fun he => ?_⟩
    have h1 := ((hhyp U hU).2 0).1
    have h2 := (hhyp U hU).1 0
    rw [he] at h1
    nlinarith [one_lt_mu]

/-- **Theorem 1.6.** Let `d ≥ 3` and `λ > 1`. There are random conductances `a` and a random function
`h` on `ℤ^d` such that `(a, h)` is jointly stationary, `λ⁻¹ < a < λ`, and `h` is almost surely
`a`-harmonic and not constant. -/
theorem theorem_1_6 {d : ℕ} (hd : 3 ≤ d) {Λ : ℝ} (hΛ : 1 < Λ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (c : Ω → Pt d → Fin d → ℝ) (h : Ω → Pt d → ℝ),
      (∀ x j, Measurable fun ω => c ω x j) ∧ (∀ x, Measurable fun ω => h ω x) ∧
      (∀ z : Pt d, P.map (fun ω => (shiftC z (c ω), shiftF z (h ω))) =
        P.map (fun ω => (c ω, h ω))) ∧
      (∀ ω x j, Λ⁻¹ < c ω x j ∧ c ω x j < Λ) ∧ (∀ᵐ ω ∂P, CHarmonic (c ω) (h ω)) ∧
      ∀ᵐ ω ∂P, ∃ x, h ω x ≠ h ω 0 := by
  haveI : IsProbabilityMeasure PU := by unfold PU; infer_instance
  set K : ℝ := 108 / (1 - Λ⁻¹) + 1
  obtain ⟨c, hcm, hjoint, hbd, hharm, hnc⟩ :=
    theorem_1_6_three hΛ (lt_add_one (108 / (1 - Λ⁻¹)))
  -- "an example on `ℤ³` extends to `ℤ^d` by stacking copies"
  obtain ⟨c', h', -, -, hc'm, hh'm, hjoint', hbd', hharm', hnc'⟩ :=
    Homogenization.extend_dim hd hΛ PU c (hLev K) hcm (hLev_measurable K) hjoint hbd hharm hnc
  exact ⟨OmegaU, inferInstance, PU, inferInstance, c', h', hc'm, hh'm, hjoint', hbd', hharm',
    hnc'⟩

end StationaryHarmonic.Lattice
