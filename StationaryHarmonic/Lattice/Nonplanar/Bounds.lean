import StationaryHarmonic.Lattice.Nonplanar.Glue

/-!
# Formalization, second extension: bounds on the corrected conductances

The two-level estimate for the base conductances of `Glue.lean`. At an active
site `x` with parent `π(x)`, harmonicity gives

  `c(x, π(x)) = Σ_{v ≠ π(x) − x} c(x, x + v)(h(x) − h(x + v)) / (h(π(x)) − h(x))`,

where `c(x, x + v)` is the base conductance, or the conductance of the parent edge of the child
`x + v` (bounded by induction). Interior sites: `c ∈ [κ_int, λ_c]`, using the guaranteed downward
pull at `x + v₁` or `x + v₂` (a collar site or a site of opposite sign, so that `D(x) > 0`).
Collar sites: `c ∈ [κ_coll, λ_c]`, using the parent rule (the extreme neighbour opposite to the sum
of the other strip neighbours).

| Lean | Statement |
| --- | --- |
| `Hyp.int_bound` | the interior estimate (the downward pull `D(x) > 0`) |
| `Hyp.col_bound` | the collar estimate (the parent rule at collar sites) |
| `Hyp.par_bound` | the two-level induction along the parents |
| `Hyp.cond_edge` | "corrected conductances lie in `[κ, λ_c]`" |
-/

noncomputable section

open Finset

namespace StationaryHarmonic.Lattice.NonplanarAux

namespace GlueData

variable {T : Finset (Pt 2)} {g : GlueData T}

/-! ### Constants -/

lemma Hyp.C_nonneg (hg : g.Hyp) : 0 ≤ g.C := by
  have h1 := hg.cC 0
  have h2 := hg.K_nonneg 0
  have h3 := (g.sd 0).hlam
  have h4 := g.H_nonneg hg.symm (0 + 1)
  nlinarith

lemma Hyp.BC_one (hg : g.Hyp) : 1 ≤ g.BC := by
  unfold BC
  have := hg.zpow_mono hg.C_nonneg
  rwa [zpow_zero] at this

lemma Hyp.BC_pos (hg : g.Hyp) : 0 < g.BC := by have := hg.BC_one; linarith

lemma Hyp.lamc_ge (_hg : g.Hyp) : 2 * (T.card : ℝ) * (1 + g.BC) + 1 ≤ g.lamc := le_refl _

lemma Hyp.lamc_one (hg : g.Hyp) : 1 ≤ g.lamc := by
  unfold lamc
  have := hg.BC_one
  have : (0 : ℝ) ≤ T.card := Nat.cast_nonneg _
  nlinarith

lemma Hyp.kcoll_pos (hg : g.Hyp) : 0 < g.kcoll := by
  unfold kcoll; have := hg.BC_pos; positivity

lemma Hyp.kcoll_le (hg : g.Hyp) : g.kcoll ≤ 1 / 4 := by
  unfold kcoll
  have := hg.BC_one
  have : g.BC⁻¹ ≤ 1 := inv_le_one_of_one_le₀ this
  linarith

lemma Hyp.kint_pos (hg : g.Hyp) : 0 < g.kint := by
  unfold kint; have := hg.kcoll_pos; have := hg.BC_pos; positivity

lemma Hyp.kint_le (hg : g.Hyp) : g.kint ≤ g.kcoll := by
  unfold kint
  have h1 := hg.kcoll_pos
  have h2 := hg.BC_one
  rw [div_le_iff₀ (by linarith)]
  nlinarith

lemma Hyp.eta_le_one (hg : g.Hyp) : g.η ≤ 1 := by
  have h1 := hg.hη
  have h2 := hg.BC_one
  have h3 := hg.hη0
  have : (0 : ℝ) ≤ T.card := Nat.cast_nonneg _
  have : 1 ≤ 16 * ((T.card : ℝ) + 1) * g.BC ^ 2 := by nlinarith
  nlinarith

/-- `η · |T| · B^C ≤ κ_coll / 4`. -/
lemma Hyp.eta_small (hg : g.Hyp) : g.η * T.card * g.BC ≤ g.kcoll / 4 := by
  have h1 := hg.hη
  have h2 := hg.BC_pos
  have h3 := hg.hη0
  have h4 : (0 : ℝ) ≤ T.card := Nat.cast_nonneg _
  unfold kcoll
  rw [show g.BC⁻¹ / 4 / 4 = 1 / (16 * g.BC) by field_simp; ring]
  rw [le_div_iff₀ (by positivity)]
  nlinarith

/-! ### Base conductances -/

lemma c0p_of_same {ξ ξ' : Ph} {f : Fin 2} (hts : g.TopS f ξ) (hts' : g.TopS f ξ')
    (hpr : g.prio f ξ = g.prio f ξ') (hpos : 0 < g.hv ξ * g.hv ξ') : g.c0p ξ ξ' = g.η := by
  unfold c0p; rw [if_pos ⟨⟨f, hts, hts', hpr⟩, hpos⟩]

lemma c0p_of_nonpos {ξ ξ' : Ph} (h : g.hv ξ * g.hv ξ' ≤ 0) : g.c0p ξ ξ' = 1 := by
  unfold c0p; rw [if_neg (fun h' => absurd h'.2 (not_lt.2 h))]

lemma c0p_of_not_same {ξ ξ' : Ph} (h : ¬ g.SameTop ξ ξ') : g.c0p ξ ξ' = 1 := by
  unfold c0p; rw [if_neg (fun h' => h h'.1)]

lemma TopS_unique {ξ : Ph} {f f' : Fin 2} (h : g.TopS f ξ) (h' : g.TopS f' ξ) : f = f' := by
  rcases fin2_cases f with rfl | rfl <;> rcases fin2_cases f' with rfl | rfl
  · rfl
  · exact absurd ⟨h, h'⟩ (not_TopS_both ξ)
  · exact absurd ⟨h', h⟩ (not_TopS_both ξ)
  · rfl

lemma not_SameTop_of {ξ ξ' : Ph} {f : Fin 2} (hts : g.TopS f ξ) (hn : ¬ g.inS f ξ') :
    ¬ g.SameTop ξ ξ' := by
  rintro ⟨f', h1, h2, -⟩
  rw [TopS_unique h1 hts] at h2
  exact hn h2.1

lemma not_SameTop_of' {ξ ξ' : Ph} {f : Fin 2} (hn : ¬ g.inS f ξ) (hts' : g.TopS f ξ') :
    ¬ g.SameTop ξ ξ' := by
  rw [SameTop_comm]; exact not_SameTop_of hts' hn

lemma Hyp.c0p_nonneg (hg : g.Hyp) (ξ ξ' : Ph) : 0 ≤ g.c0p ξ ξ' := by
  unfold c0p; split_ifs
  · exact hg.hη0.le
  · norm_num

lemma Hyp.c0p_le_one (hg : g.Hyp) (ξ ξ' : Ph) : g.c0p ξ ξ' ≤ 1 := by
  unfold c0p; split_ifs
  · exact hg.eta_le_one
  · norm_num

/-! ### Interior sites: one term -/

lemma sgn_cases (f : Fin 2) (y : Pt 2) :
    ((g.sd f).s y : ℝ) = 1 ∨ ((g.sd f).s y : ℝ) = -1 := by
  rcases (g.sd f).hs y with h | h <;> rw [h] <;> norm_num

lemma sgn_sq (f : Fin 2) (y : Pt 2) : ((g.sd f).s y : ℝ) * ((g.sd f).s y : ℝ) = 1 := by
  rcases sgn_cases f y with h | h <;> rw [h] <;> norm_num

lemma model_eq (f : Fin 2) (ξ : Ph) :
    g.model f ξ = ((g.sd f).s (g.Ymod f ξ) : ℝ) * (g.B : ℝ) ^ g.ex f ξ := rfl

/-- The exponent at a strip neighbour of an interior site is within `C`. -/
lemma Hyp.ex_self_diff (hg : g.Hyp) {ξ : Ph} (hξ : PhGood ξ) {f : Fin 2} (htc : g.TopC f ξ)
    (hs : g.inS f ξ) {v : Pt 2} (hv : v ∈ T)
    (hin : 0 ≤ g.pos f ξ + dot (g.nn f) v ∧ g.pos f ξ + dot (g.nn f) v < g.W f) :
    |g.ex f (ξ + g.nu v) - g.ex f ξ| ≤ g.C := by
  obtain ⟨-, hp, hY, -⟩ := hg.nb_in hξ f htc hv hin
  unfold ex
  rw [hp, hY, add_sub_add_left_eq_sub]
  have e : dot (g.nn f) (g.Ymod f ξ) = g.pos f ξ := by unfold Ymod; rw [dot_Ypt]
  apply hg.L_diff f (g.Ymod_strip f hs)
  · rw [dot_add, e]; exact hin
  · rw [dot_add, add_sub_cancel_left]
    have := g.step_le (f := f + 1) hv
    have := g.step_ge hg.symm (f := f + 1) hv
    have := g.H_nonneg hg.symm (f + 1)
    rw [abs_le]; constructor <;> linarith

/-! Real arithmetic for one term. -/

lemma arith_child {a x wv lam : ℝ} (ha : 0 < a) (hx : |x| < a) (hw : 0 ≤ wv ∧ wv ≤ lam) :
    0 ≤ wv * (a - x) ∧ wv * (a - x) ≤ 2 * lam * a := by
  rw [abs_lt] at hx
  constructor
  · exact mul_nonneg hw.1 (by linarith)
  · have : wv * (a - x) ≤ lam * (a - x) := mul_le_mul_of_nonneg_right hw.2 (by linarith)
    nlinarith

lemma arith_same {a b η BC : ℝ} (_ha : 0 < a) (hb : 0 < b) (hbBC : b ≤ BC * a) (hη : 0 < η) :
    -(η * BC * a) ≤ η * (a - b) ∧ η * (a - b) ≤ η * a := by
  constructor <;> nlinarith

lemma arith_opp {a b BC : ℝ} (_ha : 0 < a) (hb : 0 < b) (hbBC : b ≤ BC * a) :
    a ≤ 1 * (a - -b) ∧ 1 * (a - -b) ≤ (1 + BC) * a := by
  constructor <;> nlinarith

lemma arith_out {a x wv k lam : ℝ} (ha : 0 < a) (hx : |x| ≤ a / 16) (hk : k ≤ wv)
    (hw : wv ≤ lam) (hk0 : 0 < k) :
    k * a / 2 ≤ wv * (a - x) ∧ wv * (a - x) ≤ 2 * lam * a := by
  rw [abs_le] at hx
  have hw0 : 0 ≤ wv := by linarith
  constructor
  · have : k * (a - x) ≤ wv * (a - x) := mul_le_mul_of_nonneg_right hk (by linarith)
    nlinarith
  · have : wv * (a - x) ≤ lam * (a - x) := mul_le_mul_of_nonneg_right hw (by linarith)
    nlinarith

lemma sgn_mul_cases (f f' : Fin 2) (y y' : Pt 2) :
    ((g.sd f).s y : ℝ) * ((g.sd f').s y' : ℝ) = 1 ∨
      ((g.sd f).s y : ℝ) * ((g.sd f').s y' : ℝ) = -1 := by
  rcases sgn_cases (g := g) f y with h | h <;> rcases sgn_cases (g := g) f' y' with h' | h' <;>
    rw [h, h'] <;> norm_num

/-- **One term at an interior site.** `t = w · s(h(x) − h(x + v))`, with `s` the sign of `h(x)`
and `a = |h(x)|`. -/
lemma Hyp.int_term (hg : g.Hyp) {ξ : Ph} (hξ : PhGood ξ) {f : Fin 2} (htc : g.TopC f ξ)
    (hs : g.inS f ξ) {v : Pt 2} (hv : v ∈ T) (wv : ℝ) (hw : 0 ≤ wv ∧ wv ≤ g.lamc) (c : Prop)
    (h2 : ¬ c → wv = g.c0p ξ (ξ + g.nu v)) (h3 : c → |g.hv (ξ + g.nu v)| < |g.hv ξ|)
    (h4 : c → ¬ g.inS f (ξ + g.nu v) → g.kcoll ≤ wv) :
    -(g.η * g.BC * (g.B : ℝ) ^ g.ex f ξ) ≤
        wv * (((g.sd f).s (g.Ymod f ξ) : ℝ) * (g.hv ξ - g.hv (ξ + g.nu v))) ∧
      wv * (((g.sd f).s (g.Ymod f ξ) : ℝ) * (g.hv ξ - g.hv (ξ + g.nu v))) ≤
        (2 * g.lamc + 1 + g.BC) * (g.B : ℝ) ^ g.ex f ξ ∧
      (¬ (0 ≤ g.pos f ξ + dot (g.nn f) v ∧ g.pos f ξ + dot (g.nn f) v < g.W f) →
        g.kcoll * (g.B : ℝ) ^ g.ex f ξ / 2 ≤
          wv * (((g.sd f).s (g.Ymod f ξ) : ℝ) * (g.hv ξ - g.hv (ξ + g.nu v)))) ∧
      ((0 ≤ g.pos f ξ + dot (g.nn f) v ∧ g.pos f ξ + dot (g.nn f) v < g.W f) → ¬ c →
        ((g.sd f).s (g.Ymod f ξ) : ℝ) * ((g.sd f).s (g.Ymod f (ξ + g.nu v)) : ℝ) = -1 →
        (g.B : ℝ) ^ g.ex f ξ ≤
          wv * (((g.sd f).s (g.Ymod f ξ) : ℝ) * (g.hv ξ - g.hv (ξ + g.nu v)))) := by
  have ha : 0 < (g.B : ℝ) ^ g.ex f ξ := hg.zpos _
  have hxa : g.hv ξ = ((g.sd f).s (g.Ymod f ξ) : ℝ) * (g.B : ℝ) ^ g.ex f ξ := by
    rw [(hg.hv_int htc hs).1, model_eq]
  have hss := sgn_sq (g := g) f (g.Ymod f ξ)
  have hsh : ((g.sd f).s (g.Ymod f ξ) : ℝ) * g.hv ξ = (g.B : ℝ) ^ g.ex f ξ := by
    rw [hxa, ← mul_assoc, hss, one_mul]
  have hlam := hg.lamc_one
  have hBC := hg.BC_one
  have hη := hg.hη0
  have hη1 := hg.eta_le_one
  have hkc := hg.kcoll_le
  have hkc0 := hg.kcoll_pos
  have habs : |g.hv ξ| = (g.B : ℝ) ^ g.ex f ξ := (hg.hv_int htc hs).2
  have hsv : |((g.sd f).s (g.Ymod f ξ) : ℝ) * g.hv (ξ + g.nu v)| = |g.hv (ξ + g.nu v)| := by
    rw [abs_mul]; rcases sgn_cases (g := g) f (g.Ymod f ξ) with h | h <;> rw [h] <;> simp
  have key : wv * (((g.sd f).s (g.Ymod f ξ) : ℝ) * (g.hv ξ - g.hv (ξ + g.nu v))) =
      wv * ((g.B : ℝ) ^ g.ex f ξ - ((g.sd f).s (g.Ymod f ξ) : ℝ) * g.hv (ξ + g.nu v)) := by
    rw [mul_sub, hsh]
  rw [key]
  generalize hA : (g.B : ℝ) ^ g.ex f ξ = a at *
  generalize hX : ((g.sd f).s (g.Ymod f ξ) : ℝ) * g.hv (ξ + g.nu v) = x at *
  have hexp : (2 * g.lamc + 1 + g.BC) * a = 2 * g.lamc * a + (1 + g.BC) * a := by ring
  have hla : 0 ≤ g.lamc * a := by positivity
  have hBa : 0 ≤ (1 + g.BC) * a := by positivity
  have hlamBC : 2 * g.lamc * a ≤ (2 * g.lamc + 1 + g.BC) * a := by linarith
  have hetaBC : -(g.η * g.BC * a) ≤ 0 := by
    have := mul_pos (mul_pos hη (by linarith : (0 : ℝ) < g.BC)) ha; linarith
  by_cases hin : 0 ≤ g.pos f ξ + dot (g.nn f) v ∧ g.pos f ξ + dot (g.nn f) v < g.W f
  · obtain ⟨hts', hpr, -, hv'⟩ := hg.nb_in hξ f htc hv hin
    have hdiff := hg.ex_self_diff hξ htc hs hv hin
    rw [abs_le] at hdiff
    have hb : 0 < (g.B : ℝ) ^ g.ex f (ξ + g.nu v) := hg.zpos _
    have hbBC : (g.B : ℝ) ^ g.ex f (ξ + g.nu v) ≤ g.BC * a := by
      rw [← hA, BC, ← hg.zpow_add]; exact hg.zpow_mono (by linarith)
    have hxe : x = ((g.sd f).s (g.Ymod f ξ) : ℝ) * ((g.sd f).s (g.Ymod f (ξ + g.nu v)) : ℝ) *
        (g.B : ℝ) ^ g.ex f (ξ + g.nu v) := by
      rw [← hX, hv', model_eq, mul_assoc]
    have hprod : g.hv ξ * g.hv (ξ + g.nu v) =
        ((g.sd f).s (g.Ymod f ξ) : ℝ) * ((g.sd f).s (g.Ymod f (ξ + g.nu v)) : ℝ) *
          (a * (g.B : ℝ) ^ g.ex f (ξ + g.nu v)) := by
      rw [hxa, hv', model_eq]; ring
    by_cases hc : c
    · have h3' := h3 hc
      rw [habs, ← hsv] at h3'
      obtain ⟨r1, r2⟩ := arith_child ha h3' hw
      exact ⟨by linarith, by linarith, fun h => absurd hin h, fun _ h => absurd hc h⟩
    · rw [h2 hc]
      rcases sgn_mul_cases (g := g) f f (g.Ymod f ξ) (g.Ymod f (ξ + g.nu v)) with hr | hr
      · have hc0 : g.c0p ξ (ξ + g.nu v) = g.η := by
          apply c0p_of_same (hg.TopS_of_TopC htc hs) hts' hpr.symm
          rw [hprod, hr, one_mul]; positivity
        rw [hc0, hxe, hr, one_mul]
        obtain ⟨r1, r2⟩ := arith_same ha hb hbBC hη
        refine ⟨r1, by nlinarith, fun h => absurd hin h, fun _ _ h => by norm_num at h⟩
      · have hc0 : g.c0p ξ (ξ + g.nu v) = 1 := by
          apply c0p_of_nonpos
          rw [hprod, hr]; nlinarith
        rw [hc0, hxe, hr, neg_one_mul]
        obtain ⟨r1, r2⟩ := arith_opp ha hb hbBC
        exact ⟨by linarith, by linarith, fun h => absurd hin h, fun _ _ _ => r1⟩
  · -- outside the strip: a lower-priority value
    have hlow := hg.abs_low (g.phGood_add hξ v) (q := g.prio f ξ) (hg.nb_out f htc hv hin)
    have hlo := (hg.ex_bounds hξ (hg.TopS_of_TopC htc hs)).1
    have hsmall : |x| ≤ a / 16 := by
      rw [hsv]
      have h1 : (g.B : ℝ) ^ (g.lo (g.prio f ξ) - g.M) * (g.B : ℝ) ^ g.M ≤ a := by
        rw [hg.zpow_sub_M, ← hA]; exact hg.zpow_mono hlo
      have := hg.BM
      have := hg.zpos (g.lo (g.prio f ξ) - g.M)
      nlinarith
    have hwge : g.kcoll ≤ wv := by
      by_cases hc : c
      · exact h4 hc ((hg.nb_strip f htc.1 hv).2 hin)
      · rw [h2 hc, c0p_of_not_same (not_SameTop_of (hg.TopS_of_TopC htc hs)
          ((hg.nb_strip f htc.1 hv).2 hin))]
        linarith
    obtain ⟨r1, r2⟩ := arith_out ha hsmall hwge hw.2 hkc0
    have : 0 ≤ g.kcoll * a / 2 := by positivity
    exact ⟨by linarith, by linarith, fun _ => r1, fun h => absurd h hin⟩

/-! ### Sums -/

lemma sum_lower {S : Finset (Pt 2)} {t : Pt 2 → ℝ} {m L : ℝ} (hm : 0 ≤ m)
    (hL : ∀ v ∈ S, -m ≤ t v) {v₀ : Pt 2} (hv₀ : v₀ ∈ S) (h₀ : L ≤ t v₀) :
    L - S.card * m ≤ ∑ v ∈ S, t v := by
  rw [← add_sum_erase S t hv₀]
  have h1 : ∑ v ∈ S.erase v₀, -m ≤ ∑ v ∈ S.erase v₀, t v :=
    sum_le_sum fun v hv => hL v (mem_of_mem_erase hv)
  rw [sum_const, card_erase_of_mem hv₀, nsmul_eq_mul] at h1
  have h2 : ((S.card - 1 : ℕ) : ℝ) ≤ S.card := by exact_mod_cast Nat.sub_le _ _
  nlinarith

lemma sum_upper {S : Finset (Pt 2)} {t : Pt 2 → ℝ} {m : ℝ} (hU : ∀ v ∈ S, t v ≤ m) :
    ∑ v ∈ S, t v ≤ S.card * m := by
  have := sum_le_sum hU
  rwa [sum_const, nsmul_eq_mul] at this

/-! ### Interior sites -/

lemma arith_lamc {c BC B L : ℝ} (hc : 0 ≤ c) (hBC : 1 ≤ BC) (hB : 4 * c + 4 ≤ B)
    (hL : L = 2 * c * (1 + BC) + 1) : c * (2 * L + 1 + BC) ≤ (B - 1) * L := by
  subst hL
  have h1 : 0 ≤ 2 * c * (1 + BC) + 1 := by positivity
  have h2 : 0 ≤ (B - 4 * c - 4) * (2 * c * (1 + BC) + 1) := mul_nonneg (by linarith) h1
  have h3 : 0 ≤ c * BC := by positivity
  nlinarith

/-- **The bound at an interior site.** -/
theorem Hyp.int_bound (hg : g.Hyp) {ξ : Ph} (hξ : PhGood ξ) {f : Fin 2} (htc : g.TopC f ξ)
    (hs : g.inS f ξ) (w : Pt 2 → ℝ) (child : Pt 2 → Prop)
    (hW1 : ∀ v ∈ T.erase (g.parOff ξ), 0 ≤ w v ∧ w v ≤ g.lamc)
    (hW2 : ∀ v ∈ T.erase (g.parOff ξ), ¬ child v → w v = g.c0p ξ (ξ + g.nu v))
    (hW3 : ∀ v ∈ T.erase (g.parOff ξ), child v → |g.hv (ξ + g.nu v)| < |g.hv ξ|)
    (hW4 : ∀ v ∈ T.erase (g.parOff ξ), child v → ¬ g.inS f (ξ + g.nu v) → g.kcoll ≤ w v)
    (hW5 : ∀ v ∈ T.erase (g.parOff ξ), child v → g.inS f (ξ + g.nu v) →
      0 < g.hv ξ * g.hv (ξ + g.nu v)) :
    g.kint ≤ (∑ v ∈ T.erase (g.parOff ξ), w v * (g.hv ξ - g.hv (ξ + g.nu v))) /
        (g.hv (ξ + g.nu (g.parOff ξ)) - g.hv ξ) ∧
      (∑ v ∈ T.erase (g.parOff ξ), w v * (g.hv ξ - g.hv (ξ + g.nu v))) /
        (g.hv (ξ + g.nu (g.parOff ξ)) - g.hv ξ) ≤ g.lamc := by
  set s := ((g.sd f).s (g.Ymod f ξ) : ℝ) with hsdef
  set a := (g.B : ℝ) ^ g.ex f ξ with hadef
  set P := (g.B : ℝ) ^ g.ex f (ξ + g.nu (g.parOff ξ)) with hPdef
  have ha : 0 < a := hg.zpos _
  have hss : s * s = 1 := sgn_sq f _
  have hxa : g.hv ξ = s * a := by rw [(hg.hv_int htc hs).1, model_eq]
  obtain ⟨-, -, hYp, hvp⟩ := hg.par_interior hξ htc hs
  obtain ⟨he1, he2, hsgn⟩ := hg.ex_par_int hξ htc hs
  have hpa : g.hv (ξ + g.nu (g.parOff ξ)) = s * P := by rw [hvp, model_eq, hsgn]
  have hPB : (g.B : ℝ) * a ≤ P := by
    have := hg.zpow_mono he1
    rwa [hg.zpow_add, zpow_one, mul_comm] at this
  have hPC : P ≤ g.BC * a := by
    rw [hPdef, hadef, BC, ← hg.zpow_add]; exact hg.zpow_mono (by linarith)
  have hB := hg.B_real
  have hPa : 0 < P - a := by nlinarith
  -- the terms
  set t : Pt 2 → ℝ := fun v => w v * (s * (g.hv ξ - g.hv (ξ + g.nu v))) with htdef
  have hterm : ∀ v ∈ T.erase (g.parOff ξ),
      -(g.η * g.BC * a) ≤ t v ∧ t v ≤ (2 * g.lamc + 1 + g.BC) * a := by
    intro v hv
    obtain ⟨r1, r2, -, -⟩ := hg.int_term hξ htc hs (mem_of_mem_erase hv) (w v) (hW1 v hv)
      (child v) (hW2 v hv) (hW3 v hv) (hW4 v hv)
    exact ⟨r1, r2⟩
  have hstar : ∃ v ∈ T.erase (g.parOff ξ), g.kcoll * a / 2 ≤ t v := by
    obtain ⟨hpm, hp1, hp2⟩ := hg.par_strip htc
    have hH := g.H_nonneg hg.symm f
    have hpos0 := hs.1
    have hv1 : dot (g.nn f) (g.sd f).v₁ = g.H f := rfl
    by_cases hHW : g.W f ≤ g.pos f ξ + g.H f
    · have hne : (g.sd f).v₁ ≠ g.parOff ξ := by
        intro h; rw [← h, hv1] at hp2; linarith
      have hmem : (g.sd f).v₁ ∈ T.erase (g.parOff ξ) := mem_erase.2 ⟨hne, (g.sd f).hv₁⟩
      obtain ⟨-, -, r3, -⟩ := hg.int_term hξ htc hs (g.sd f).hv₁ (w _) (hW1 _ hmem)
        (child _) (hW2 _ hmem) (hW3 _ hmem) (hW4 _ hmem)
      exact ⟨_, hmem, r3 (by rw [hv1]; intro h; linarith [h.2])⟩
    · push Not at hHW
      have hin1 : 0 ≤ g.pos f ξ + dot (g.nn f) (g.sd f).v₁ ∧
          g.pos f ξ + dot (g.nn f) (g.sd f).v₁ < g.W f := ⟨by rw [hv1]; linarith, by rw [hv1]; exact hHW⟩
      have hin2 : 0 ≤ g.pos f ξ + dot (g.nn f) ((g.sd f).v₁ + (g.sd f).k • (g.sd f).τ) ∧
          g.pos f ξ + dot (g.nn f) ((g.sd f).v₁ + (g.sd f).k • (g.sd f).τ) < g.W f := by
        rw [v₂_dot]; exact ⟨by linarith, hHW⟩
      obtain ⟨-, -, hY1, -⟩ := hg.nb_in hξ f htc (g.sd f).hv₁ hin1
      obtain ⟨-, -, hY2, -⟩ := hg.nb_in hξ f htc (g.sd f).hv₂ hin2
      have hanti : ((g.sd f).s (g.Ymod f (ξ + g.nu ((g.sd f).v₁ + (g.sd f).k • (g.sd f).τ))) : ℝ) =
          -((g.sd f).s (g.Ymod f (ξ + g.nu (g.sd f).v₁)) : ℝ) := by
        rw [hY2, hY1, ← add_assoc]
        have e : dot (g.nn f) (g.Ymod f ξ) = g.pos f ξ := by unfold Ymod; rw [dot_Ypt]
        rw [(g.sd f).hanti _ (by rw [dot_add, e]; exact hin1.1) (by rw [dot_add, e]; exact hin1.2)]
        push_cast; ring
      -- the extreme neighbour of opposite sign
      have hpar_sgn : s * ((g.sd f).s (g.Ymod f (ξ + g.nu (g.parOff ξ))) : ℝ) = 1 := by
        rw [hsgn]; exact hss
      have key : ∀ u ∈ T, (0 ≤ g.pos f ξ + dot (g.nn f) u ∧ g.pos f ξ + dot (g.nn f) u < g.W f) →
          s * ((g.sd f).s (g.Ymod f (ξ + g.nu u)) : ℝ) = -1 →
          ∃ v ∈ T.erase (g.parOff ξ), g.kcoll * a / 2 ≤ t v := by
        intro u hu hin hsu
        have hne : u ≠ g.parOff ξ := by intro h; rw [h] at hsu; rw [hpar_sgn] at hsu; norm_num at hsu
        have hmem : u ∈ T.erase (g.parOff ξ) := mem_erase.2 ⟨hne, hu⟩
        have hnc : ¬ child u := by
          intro hc
          have h5 := hW5 u hmem hc ((hg.nb_strip f htc.1 hu).1 hin).1
          obtain ⟨-, -, -, hvu⟩ := hg.nb_in hξ f htc hu hin
          rw [hxa, hvu, model_eq] at h5
          have : s * a * (((g.sd f).s (g.Ymod f (ξ + g.nu u)) : ℝ) *
              (g.B : ℝ) ^ g.ex f (ξ + g.nu u)) = -(a * (g.B : ℝ) ^ g.ex f (ξ + g.nu u)) := by
            have : s * a * (((g.sd f).s (g.Ymod f (ξ + g.nu u)) : ℝ) *
              (g.B : ℝ) ^ g.ex f (ξ + g.nu u)) = (s * ((g.sd f).s (g.Ymod f (ξ + g.nu u)) : ℝ)) *
              (a * (g.B : ℝ) ^ g.ex f (ξ + g.nu u)) := by ring
            rw [this, hsu]; ring
          rw [this] at h5
          have := mul_pos ha (hg.zpos (g.ex f (ξ + g.nu u)))
          linarith
        obtain ⟨-, -, -, r4⟩ := hg.int_term hξ htc hs hu (w u) (hW1 u hmem) (child u)
          (hW2 u hmem) (hW3 u hmem) (hW4 u hmem)
        refine ⟨u, hmem, ?_⟩
        have := r4 hin hnc hsu
        have hkc := hg.kcoll_le
        have : g.kcoll * a / 2 ≤ a := by nlinarith
        linarith
      rcases sgn_cases (g := g) f (g.Ymod f ξ) with h0 | h0 <;>
        rcases sgn_cases (g := g) f (g.Ymod f (ξ + g.nu (g.sd f).v₁)) with h1 | h1
      · exact key _ (g.sd f).hv₂ hin2 (by rw [hanti, h1, hsdef, h0]; norm_num)
      · exact key _ (g.sd f).hv₁ hin1 (by rw [h1, hsdef, h0]; norm_num)
      · exact key _ (g.sd f).hv₁ hin1 (by rw [h1, hsdef, h0]; norm_num)
      · exact key _ (g.sd f).hv₂ hin2 (by rw [hanti, h1, hsdef, h0]; norm_num)
  -- summing up
  have hsum : ∑ v ∈ T.erase (g.parOff ξ), w v * (g.hv ξ - g.hv (ξ + g.nu v)) =
      s * ∑ v ∈ T.erase (g.parOff ξ), t v := by
    rw [mul_sum]; refine sum_congr rfl fun v _ => ?_
    rw [htdef]; simp only
    rw [show s * (w v * (s * (g.hv ξ - g.hv (ξ + g.nu v)))) =
      (s * s) * (w v * (g.hv ξ - g.hv (ξ + g.nu v))) by ring, hss, one_mul]
  have hden : g.hv (ξ + g.nu (g.parOff ξ)) - g.hv ξ = s * (P - a) := by rw [hpa, hxa]; ring
  have hq : (∑ v ∈ T.erase (g.parOff ξ), w v * (g.hv ξ - g.hv (ξ + g.nu v))) /
      (g.hv (ξ + g.nu (g.parOff ξ)) - g.hv ξ) = (∑ v ∈ T.erase (g.parOff ξ), t v) / (P - a) := by
    rw [hsum, hden, mul_div_mul_left _ _ (by intro h; rw [h] at hss; norm_num at hss)]
  rw [hq]
  have hcard : ((T.erase (g.parOff ξ)).card : ℝ) ≤ T.card := by
    exact_mod_cast card_erase_le
  have hcard0 : (0 : ℝ) ≤ (T.erase (g.parOff ξ)).card := Nat.cast_nonneg _
  have hη := hg.hη0
  have hBC := hg.BC_one
  have hsmall := hg.eta_small
  obtain ⟨v₀, hv₀, h₀⟩ := hstar
  have hlow := sum_lower (by positivity) (fun v hv => (hterm v hv).1) hv₀ h₀
  have hup := sum_upper (fun v hv => (hterm v hv).2)
  have hkc := hg.kcoll_pos
  constructor
  · rw [le_div_iff₀ hPa]
    have h1 : ((T.erase (g.parOff ξ)).card : ℝ) * (g.η * g.BC * a) ≤ g.kcoll * a / 4 := by
      have : ((T.erase (g.parOff ξ)).card : ℝ) * (g.η * g.BC * a) ≤
          (T.card : ℝ) * (g.η * g.BC * a) := by
        apply mul_le_mul_of_nonneg_right hcard; positivity
      have : (T.card : ℝ) * (g.η * g.BC * a) = (g.η * T.card * g.BC) * a := by ring
      nlinarith
    have h2 : g.kint * (P - a) ≤ g.kint * (g.BC * a) := by
      apply mul_le_mul_of_nonneg_left (by linarith) hg.kint_pos.le
    have h3 : g.kint * (g.BC * a) = g.kcoll * a / 4 := by
      unfold kint; field_simp
    linarith
  · rw [div_le_iff₀ hPa]
    have hlam := hg.lamc_one
    have hT0 : (0 : ℝ) ≤ T.card := Nat.cast_nonneg _
    have h1 : ((T.erase (g.parOff ξ)).card : ℝ) * ((2 * g.lamc + 1 + g.BC) * a) ≤
        (T.card : ℝ) * ((2 * g.lamc + 1 + g.BC) * a) := by
      apply mul_le_mul_of_nonneg_right hcard; positivity
    have h2 := arith_lamc hT0 hBC hg.hdeg rfl
    have h3 : ((g.B : ℝ) - 1) * a ≤ P - a := by linarith
    have h4 : (T.card : ℝ) * ((2 * g.lamc + 1 + g.BC) * a) ≤ g.lamc * (((g.B : ℝ) - 1) * a) := by
      calc (T.card : ℝ) * ((2 * g.lamc + 1 + g.BC) * a)
          = ((T.card : ℝ) * (2 * g.lamc + 1 + g.BC)) * a := by ring
        _ ≤ (((g.B : ℝ) - 1) * g.lamc) * a := mul_le_mul_of_nonneg_right h2 ha.le
        _ = g.lamc * (((g.B : ℝ) - 1) * a) := by ring
    have h5 : g.lamc * (((g.B : ℝ) - 1) * a) ≤ g.lamc * (P - a) :=
      mul_le_mul_of_nonneg_left h3 (by linarith)
    linarith

/-! ### Collar sites -/

/-- Splitting a sum over the steps other than one extreme. -/
lemma sum_split (S : Finset (Pt 2)) (inn O : Pt 2 → Prop) [DecidablePred inn] [DecidablePred O]
    (a b v₀ e : Pt 2) (F : Pt 2 → ℝ) (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) (hia : inn a)
    (hib : inn b) (hO : ∀ v, O v ↔ inn v ∧ v ≠ a ∧ v ≠ b)
    (hv : (v₀ = a ∧ e = b) ∨ (v₀ = b ∧ e = a)) :
    ∑ v ∈ S.erase v₀, F v = F e + ∑ v ∈ S, (if O v then F v else 0) +
      ∑ v ∈ S, (if ¬ inn v then F v else 0) := by
  have hv₀ : v₀ ∈ S := by rcases hv with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> assumption
  have hpt : ∀ v ∈ S, F v = (if a = v then F v else 0) + (if b = v then F v else 0) +
      (if O v then F v else 0) + (if ¬ inn v then F v else 0) := by
    intro v _
    by_cases h1 : a = v
    · subst h1
      have : ¬ O a := fun h => ((hO a).1 h).2.1 rfl
      simp [Ne.symm hab, hia, this]
    · by_cases h2 : b = v
      · subst h2
        have : ¬ O b := fun h => ((hO b).1 h).2.2 rfl
        simp [hib, h1, this]
      · by_cases h3 : inn v
        · have : O v := (hO v).2 ⟨h3, Ne.symm h1, Ne.symm h2⟩
          simp [h1, h2, h3, this]
        · have : ¬ O v := fun h => h3 ((hO v).1 h).1
          simp [h1, h2, h3, this]
  have htot : ∑ v ∈ S, F v = F a + F b + ∑ v ∈ S, (if O v then F v else 0) +
      ∑ v ∈ S, (if ¬ inn v then F v else 0) := by
    rw [sum_congr rfl hpt, sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_ite_eq,
      sum_ite_eq, if_pos ha, if_pos hb]
  have herase := add_sum_erase S F hv₀
  rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith

lemma Hyp.ex_ne (_hg : g.Hyp) (f : Fin 2) (ξ : Ph) : g.ex1 f ξ ≠ g.ex2 f ξ := by
  intro h
  unfold ex1 ex2 at h
  have h2 := congrArg (dot (g.nn (f + 1))) h
  rw [dot_smul, dot_smul, dot_add, dot_smul] at h2
  have hk := (g.sd f).hk
  have hD := g.DD_pos f
  have hDD : dot (g.nn (f + 1)) (g.sd f).τ = g.DD f := rfl
  rw [hDD] at h2
  rcases g.eps_cases f ξ with he | he <;> rw [he] at h2 <;> nlinarith

lemma Hyp.card_two (hg : g.Hyp) : (2 : ℝ) ≤ T.card := by
  have h1 := (g.sd 0).hv₁
  have h2 := hg.symm _ h1
  have hne : (g.sd 0).v₁ ≠ -(g.sd 0).v₁ := by
    intro h
    have : (g.sd 0).v₁ = 0 := by
      have := congrArg (· + (g.sd 0).v₁) h
      simp only [neg_add_cancel] at this
      rw [← two_smul ℤ] at this
      exact (smul_eq_zero.1 this).resolve_left (by norm_num)
    exact hg.zero (this ▸ h1)
  have : ({(g.sd 0).v₁, -(g.sd 0).v₁} : Finset (Pt 2)) ⊆ T := by
    intro x hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hc := card_le_card this
  rw [card_pair hne] at hc
  exact_mod_cast hc

lemma abs_sum_ite_le (S : Finset (Pt 2)) (P : Pt 2 → Prop) [DecidablePred P] (G : Pt 2 → ℝ)
    {m : ℝ} (hm : 0 ≤ m)
    (hG : ∀ v ∈ S, P v → |G v| ≤ m) :
    |∑ v ∈ S, (if P v then G v else 0)| ≤ S.card * m := by
  refine le_trans (abs_sum_le_sum_abs _ _) ?_
  have : ∀ v ∈ S, |(if P v then G v else 0)| ≤ m := by
    intro v hv; split_ifs with h
    · exact hG v hv h
    · simpa using hm
  exact sum_upper this

/-- The parent rule at a collar site, as real arithmetic. -/
lemma parent_rule {s1 b1 b2 So : ℝ} (hs1 : s1 = 1 ∨ s1 = -1) (hb1 : 0 < b1) :
    (0 ≤ (s1 * b1) * So → (-s1) * (-((s1 * b1) + So)) = b1 + |So|) ∧
      ((s1 * b1) * So < 0 → s1 * (-(((-s1) * b2) + So)) = b2 + |So|) := by
  rcases hs1 with rfl | rfl
  · constructor
    · intro h
      have : 0 ≤ So := by nlinarith
      rw [abs_of_nonneg this]; ring
    · intro h
      have : So < 0 := by nlinarith
      rw [abs_of_neg this]; ring
  · constructor
    · intro h
      have : So ≤ 0 := by nlinarith
      rw [abs_of_nonpos this]; ring
    · intro h
      have : 0 < So := by nlinarith
      rw [abs_of_pos this]; ring

/-- The extreme neighbours of a collar site have opposite signs. -/
lemma Hyp.ex_sign (hg : g.Hyp) {ξ : Ph} (hξ : PhGood ξ) {f : Fin 2} (htc : g.TopC f ξ)
    (hs : ¬ g.inS f ξ) :
    ((g.sd f).s (g.Ymod f (ξ + g.nu (g.ex2 f ξ))) : ℝ) =
      -((g.sd f).s (g.Ymod f (ξ + g.nu (g.ex1 f ξ))) : ℝ) := by
  have hin := hg.ex_in htc.1 hs
  obtain ⟨-, -, hY1, -⟩ := hg.nb_in hξ f htc (hg.ex1_mem f ξ) (by rw [ex1_dot]; exact hin)
  obtain ⟨-, -, hY2, -⟩ := hg.nb_in hξ f htc (hg.ex2_mem f ξ) (by rw [ex2_dot]; exact hin)
  rw [hY1, hY2]
  have e : dot (g.nn f) (g.Ymod f ξ) = g.pos f ξ := by unfold Ymod; rw [dot_Ypt]
  have hv2 := v₂_dot (g := g) f
  unfold ex1 ex2
  rcases g.eps_cases f ξ with he | he <;> rw [he]
  · simp only [one_smul]
    rw [← add_assoc]
    have h1 : 0 ≤ dot (g.nn f) (g.Ymod f ξ + (g.sd f).v₁) := by
      rw [dot_add, e]; have := hin.1; rw [he] at this; unfold H at this; linarith
    have h2 : dot (g.nn f) (g.Ymod f ξ + (g.sd f).v₁) < (g.sd f).W := by
      rw [dot_add, e]; have := hin.2; rw [he] at this; unfold H W at this; linarith
    rw [(g.sd f).hanti _ h1 h2]; push_cast; ring
  · simp only [neg_smul, one_smul, neg_add]
    set y := g.Ymod f ξ + (-(g.sd f).v₁ + -((g.sd f).k • (g.sd f).τ)) with hy
    have hy' : g.Ymod f ξ + -(g.sd f).v₁ = y + (g.sd f).k • (g.sd f).τ := by
      rw [hy]; abel
    have h1 : 0 ≤ dot (g.nn f) y := by
      rw [hy, dot_add, e, dot_add, dot_neg, dot_neg, dot_smul, (g.sd f).hτ]
      have := hin.1; rw [he] at this; unfold H at this; linarith
    have h2 : dot (g.nn f) y < (g.sd f).W := by
      rw [hy, dot_add, e, dot_add, dot_neg, dot_neg, dot_smul, (g.sd f).hτ]
      have := hin.2; rw [he] at this; unfold H W at this; linarith
    rw [hy', (g.sd f).hanti _ h1 h2]; push_cast; ring

lemma arith_col_final {b BC δ R0 E card lam : ℝ} (hb : 0 < b) (hBC : 1 ≤ BC) (hcard : 2 ≤ card)
    (hlam : lam = 2 * card * (1 + BC) + 1) (_hδ : 0 ≤ δ) (hδb : δ ≤ b / 16)
    (hE : |E| ≤ b / (2 * BC)) (hR1 : b / BC ≤ R0) (hR2 : R0 ≤ (1 + card) * BC * b)
    {σh : ℝ} (hσh : |σh| ≤ δ) :
    BC⁻¹ / 4 ≤ (R0 + E) / (b - σh) ∧ (R0 + E) / (b - σh) ≤ lam := by
  rw [abs_le] at hE hσh
  have hden : 15 * b / 16 ≤ b - σh := by linarith
  have hden' : b - σh ≤ 17 * b / 16 := by linarith
  have hd0 : 0 < b - σh := by linarith
  have hBC0 : 0 < BC := by linarith
  have h2BC : b / (2 * BC) = (b / BC) / 2 := by field_simp
  constructor
  · rw [le_div_iff₀ hd0]
    have h1 : b / (2 * BC) ≤ R0 + E := by rw [h2BC] at hE ⊢; linarith
    have h3 : BC⁻¹ / 4 * (b - σh) ≤ BC⁻¹ / 4 * (17 * b / 16) :=
      mul_le_mul_of_nonneg_left hden' (by positivity)
    have h4 : BC⁻¹ / 4 * (17 * b / 16) ≤ b / (2 * BC) := by
      have e : BC⁻¹ / 4 * (17 * b / 16) = (17 / 32) * (b / (2 * BC)) := by field_simp; ring
      have : 0 ≤ b / (2 * BC) := by positivity
      linarith
    linarith
  · rw [div_le_iff₀ hd0]
    have hb2 : b / (2 * BC) ≤ b / 2 := by
      apply div_le_div_of_nonneg_left hb.le (by norm_num) (by linarith)
    have h1 : R0 + E ≤ (1 + card) * BC * b + b / 2 := by linarith
    have h3 : lam * (15 * b / 16) ≤ lam * (b - σh) :=
      mul_le_mul_of_nonneg_left hden (by rw [hlam]; positivity)
    have h4 : (1 + card) * BC * b + b / 2 ≤ lam * (15 * b / 16) := by
      rw [hlam]
      have : 0 ≤ (card - 2) * BC * b := by
        apply mul_nonneg (mul_nonneg (by linarith) hBC0.le) hb.le
      nlinarith
    linarith

/-- **The bound at a collar site.** -/
theorem Hyp.col_bound (hg : g.Hyp) {ξ : Ph} (hξ : PhGood ξ) {f : Fin 2} (htc : g.TopC f ξ)
    (hs : ¬ g.inS f ξ) (w : Pt 2 → ℝ) (child : Pt 2 → Prop)
    (hW1 : ∀ v ∈ T.erase (g.parOff ξ), 0 ≤ w v ∧ w v ≤ g.lamc)
    (hW2 : ∀ v ∈ T.erase (g.parOff ξ), ¬ child v → w v = g.c0p ξ (ξ + g.nu v))
    (hW3 : ∀ v ∈ T.erase (g.parOff ξ), child v → |g.hv (ξ + g.nu v)| < |g.hv ξ|) :
    g.kcoll ≤ (∑ v ∈ T.erase (g.parOff ξ), w v * (g.hv ξ - g.hv (ξ + g.nu v))) /
        (g.hv (ξ + g.nu (g.parOff ξ)) - g.hv ξ) ∧
      (∑ v ∈ T.erase (g.parOff ξ), w v * (g.hv ξ - g.hv (ξ + g.nu v))) /
        (g.hv (ξ + g.nu (g.parOff ξ)) - g.hv ξ) ≤ g.lamc := by
  classical
  set q := g.prio f ξ with hq
  set δ := (g.B : ℝ) ^ (g.lo q - g.M) with hδdef
  have hδ0 : 0 < δ := hg.zpos _
  have hδM : δ * (g.B : ℝ) ^ g.M = (g.B : ℝ) ^ g.lo q := hg.zpow_sub_M _
  have hBM := hg.BM
  have hxδ : |g.hv ξ| ≤ δ := hg.hv_col hξ htc hs
  -- the strip neighbours
  set inn : Pt 2 → Prop := fun v => 0 ≤ g.pos f ξ + dot (g.nn f) v ∧
    g.pos f ξ + dot (g.nn f) v < g.W f with hinn
  have hin_val : ∀ v ∈ T, inn v → g.TopS f (ξ + g.nu v) ∧
      |g.hv (ξ + g.nu v)| = (g.B : ℝ) ^ g.ex f (ξ + g.nu v) ∧
      g.lo q ≤ g.ex f (ξ + g.nu v) := by
    intro v hv hi
    obtain ⟨a, b, -, d⟩ := hg.nb_in hξ f htc hv hi
    have hb := (hg.ex_bounds (g.phGood_add hξ v) a).1
    rw [b] at hb
    exact ⟨a, by rw [d, hg.model_abs], hb⟩
  have hin_big : ∀ v ∈ T, inn v → 16 * δ ≤ |g.hv (ξ + g.nu v)| := by
    intro v hv hi
    obtain ⟨-, h1, h2⟩ := hin_val v hv hi
    rw [h1]
    have := hg.zpow_mono h2
    nlinarith
  have hout_small : ∀ v ∈ T, ¬ inn v → |g.hv (ξ + g.nu v)| ≤ δ := fun v hv ho =>
    hg.abs_low (g.phGood_add hξ v) (hg.nb_out f htc hv ho)
  -- weights
  have hw_in : ∀ v ∈ T.erase (g.parOff ξ), inn v → w v = 1 := by
    intro v hv hi
    have hnc : ¬ child v := by
      intro hc
      have := hW3 v hv hc
      have := hin_big v (mem_of_mem_erase hv) hi
      linarith
    rw [hW2 v hv hnc, c0p_of_not_same (not_SameTop_of' hs (hin_val v (mem_of_mem_erase hv) hi).1)]
  -- the extremes and the parent
  set e1 := g.ex1 f ξ with he1
  set e2 := g.ex2 f ξ with he2
  have hexin := hg.ex_in htc.1 hs
  have hi1 : inn e1 := by rw [hinn]; simp only; rw [he1, ex1_dot]; exact hexin
  have hi2 : inn e2 := by rw [hinn]; simp only; rw [he2, ex2_dot]; exact hexin
  have hT1 : e1 ∈ T := hg.ex1_mem f ξ
  have hT2 : e2 ∈ T := hg.ex2_mem f ξ
  have hne := hg.ex_ne f ξ
  set So := g.Sother f ξ with hSo
  set h1 := g.hv (ξ + g.nu e1) with hh1
  have hv0 : g.parOff ξ = if 0 ≤ h1 * So then e2 else e1 := by
    rw [g.parOff_of_TopC htc]; unfold parOffF; rw [if_neg hs]
  -- the signs of the extremes
  have hsg := hg.ex_sign hξ htc hs
  obtain ⟨-, -, -, hv1m⟩ := hg.nb_in hξ f htc hT1 hi1
  obtain ⟨-, -, -, hv2m⟩ := hg.nb_in hξ f htc hT2 hi2
  set s1 := ((g.sd f).s (g.Ymod f (ξ + g.nu e1)) : ℝ) with hs1
  set b1 := (g.B : ℝ) ^ g.ex f (ξ + g.nu e1) with hb1
  set b2 := (g.B : ℝ) ^ g.ex f (ξ + g.nu e2) with hb2
  have hh1e : h1 = s1 * b1 := by rw [hh1, hv1m, model_eq]
  have hh2e : g.hv (ξ + g.nu e2) = (-s1) * b2 := by rw [hv2m, model_eq, hsg]
  have hs1c : s1 = 1 ∨ s1 = -1 := sgn_cases (g := g) f (g.Ymod f (ξ + g.nu e1))
  have hb1p : 0 < b1 := hg.zpos _
  obtain ⟨pr1, pr2⟩ := parent_rule (b2 := b2) (So := So) hs1c hb1p
  have habs1 : |h1| = b1 := by
    rw [hh1e, abs_mul, abs_of_pos hb1p]; rcases hs1c with h | h <;> rw [h] <;> simp
  have habs2 : |g.hv (ξ + g.nu e2)| = b2 := by
    rw [hh2e, abs_mul, abs_of_pos (show (0 : ℝ) < b2 from hg.zpos _)]
    rcases hs1c with h | h <;> rw [h] <;> simp
  -- the other extreme `e'` and the sign `σ` of the parent value
  have hcase : ∃ e' : Pt 2, ∃ σ : ℝ, ((g.parOff ξ = e1 ∧ e' = e2) ∨ (g.parOff ξ = e2 ∧ e' = e1)) ∧
      (σ = 1 ∨ σ = -1) ∧
      g.hv (ξ + g.nu (g.parOff ξ)) = σ * (g.B : ℝ) ^ g.ex f (ξ + g.nu (g.parOff ξ)) ∧
      σ * (-(g.hv (ξ + g.nu e') + So)) = |g.hv (ξ + g.nu e')| + |So| := by
    by_cases hc : 0 ≤ h1 * So
    · have hp : g.parOff ξ = e2 := by rw [hv0, if_pos hc]
      refine ⟨e1, -s1, Or.inr ⟨hp, rfl⟩, ?_, ?_, ?_⟩
      · rcases hs1c with h | h <;> rw [h] <;> norm_num
      · rw [hp, hh2e]
      · rw [← hh1, habs1, hh1e]; exact pr1 (by rw [← hh1e]; exact hc)
    · have hp : g.parOff ξ = e1 := by rw [hv0, if_neg hc]
      refine ⟨e2, s1, Or.inl ⟨hp, rfl⟩, hs1c, ?_, ?_⟩
      · rw [hp, ← hh1, hh1e]
      · rw [habs2, hh2e]; exact pr2 (by rw [← hh1e]; exact not_le.1 hc)
  obtain ⟨e', σ, hvv, hσ, hσh, hmain⟩ := hcase
  have hσσ : σ * σ = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have hv0T : g.parOff ξ ∈ T := by rcases hvv with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> assumption
  have he'T : e' ∈ T := by rcases hvv with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> assumption
  have hv0i : inn (g.parOff ξ) := by rcases hvv with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> assumption
  have he'i : inn e' := by rcases hvv with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> assumption
  have he'ne : e' ≠ g.parOff ξ := by
    rcases hvv with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;> rw [h1', h2']
    · exact hne.symm
    · exact hne
  have he'mem : e' ∈ T.erase (g.parOff ξ) := mem_erase.2 ⟨he'ne, he'T⟩
  -- the sum
  set b := (g.B : ℝ) ^ g.ex f (ξ + g.nu (g.parOff ξ)) with hbdef
  have hbp : 0 < b := hg.zpos _
  have hlob : (g.B : ℝ) ^ g.lo q ≤ b := hg.zpow_mono (hin_val _ hv0T hv0i).2.2
  have hsplit := sum_split T inn (g.InO f ξ) e1 e2 (g.parOff ξ) e'
    (fun v => w v * (g.hv ξ - g.hv (ξ + g.nu v))) hT1 hT2 hne hi1 hi2 (fun v => Iff.rfl)
    (by rcases hvv with h | h
        · exact Or.inl h
        · exact Or.inr h)
  have hFe' : w e' * (g.hv ξ - g.hv (ξ + g.nu e')) = g.hv ξ - g.hv (ξ + g.nu e') := by
    rw [hw_in e' he'mem he'i, one_mul]
  have hFO : ∑ v ∈ T, (if g.InO f ξ v then w v * (g.hv ξ - g.hv (ξ + g.nu v)) else 0) =
      ∑ v ∈ T, (if g.InO f ξ v then g.hv ξ else 0) - So := by
    rw [hSo, Sother, ← sum_sub_distrib]
    refine sum_congr rfl fun v hv => ?_
    by_cases hP : g.InO f ξ v
    · rw [if_pos hP, if_pos hP, if_pos hP]
      have hP' : inn v ∧ v ≠ e1 ∧ v ≠ e2 := hP
      have hvm : v ∈ T.erase (g.parOff ξ) := by
        refine mem_erase.2 ⟨?_, hv⟩
        rcases hvv with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
        · exact hP'.2.1
        · exact hP'.2.2
      rw [hw_in v hvm hP'.1, one_mul]
    · rw [if_neg hP, if_neg hP, if_neg hP]; ring
  obtain ⟨E1, hE1⟩ : ∃ E1 : ℝ, E1 = g.hv ξ +
      ∑ v ∈ T, (if g.InO f ξ v then g.hv ξ else 0) +
      ∑ v ∈ T, (if ¬ inn v then w v * (g.hv ξ - g.hv (ξ + g.nu v)) else 0) := ⟨_, rfl⟩
  have hR : ∑ v ∈ T.erase (g.parOff ξ), w v * (g.hv ξ - g.hv (ξ + g.nu v)) =
      -(g.hv (ξ + g.nu e') + So) + E1 := by
    rw [hsplit, hFe', hFO, hE1]; ring
  -- the error
  have hcard := hg.card_two
  have hlam := hg.lamc_one
  have hE1b : |E1| ≤ (1 + T.card + 2 * T.card * g.lamc) * δ := by
    have a1 := abs_sum_ite_le T (g.InO f ξ) (fun _ => g.hv ξ) hδ0.le (fun v _ _ => hxδ)
    have a2 := abs_sum_ite_le T (fun v => ¬ inn v) (fun v => w v * (g.hv ξ - g.hv (ξ + g.nu v)))
      (m := g.lamc * (2 * δ)) (by positivity) (by
        intro v hv ho
        have hvm : v ∈ T.erase (g.parOff ξ) := by
          refine mem_erase.2 ⟨fun h => ?_, hv⟩
          rw [h] at ho; exact ho hv0i
        rw [abs_mul, abs_of_nonneg (hW1 v hvm).1]
        have : |g.hv ξ - g.hv (ξ + g.nu v)| ≤ 2 * δ := by
          have := hout_small v hv ho
          calc _ ≤ |g.hv ξ| + |g.hv (ξ + g.nu v)| := abs_sub _ _
            _ ≤ 2 * δ := by linarith
        exact mul_le_mul (hW1 v hvm).2 this (abs_nonneg _) (by linarith))
    have a0 : |E1| ≤ |g.hv ξ| + |∑ v ∈ T, (if g.InO f ξ v then g.hv ξ else 0)| +
        |∑ v ∈ T, (if ¬ inn v then w v * (g.hv ξ - g.hv (ξ + g.nu v)) else 0)| := by
      rw [hE1]; exact le_trans (abs_add_le _ _) (by gcongr; exact abs_add_le _ _)
    have a3 : δ + T.card * δ + T.card * (g.lamc * (2 * δ)) =
        (1 + T.card + 2 * T.card * g.lamc) * δ := by ring
    linarith
  have hEsmall : (1 + T.card + 2 * T.card * g.lamc) * δ ≤ b / (2 * g.BC) := by
    have hM2 := hg.hM2
    have hBC := hg.BC_pos
    rw [le_div_iff₀ (by positivity)]
    have h1 : (1 + T.card + 2 * T.card * g.lamc) ≤ ((T.card : ℝ) + 1) * (1 + 2 * g.lamc) := by
      have e : ((T.card : ℝ) + 1) * (1 + 2 * g.lamc) =
          1 + T.card + 2 * T.card * g.lamc + 2 * g.lamc := by ring
      linarith
    have h2 : (1 + T.card + 2 * T.card * g.lamc) * δ * (2 * g.BC) ≤
        (((T.card : ℝ) + 1) * (1 + 2 * g.lamc)) * (δ * (2 * g.BC)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right h1 (by positivity)
    have h3 : (2 * ((T.card : ℝ) + 1) * (1 + 2 * g.lamc) * g.BC) * δ ≤ (g.B : ℝ) ^ g.M * δ :=
      mul_le_mul_of_nonneg_right hM2 hδ0.le
    have e2 : (((T.card : ℝ) + 1) * (1 + 2 * g.lamc)) * (δ * (2 * g.BC)) =
        (2 * ((T.card : ℝ) + 1) * (1 + 2 * g.lamc) * g.BC) * δ := by ring
    rw [mul_comm ((g.B : ℝ) ^ g.M) δ, hδM] at h3
    linarith
  -- the main term
  have hdiffe := hg.ex_nb_diff hξ htc hv0T he'T hv0i he'i
  rw [abs_le] at hdiffe
  have hBC := hg.BC_one
  have hR0lo : b / g.BC ≤ |g.hv (ξ + g.nu e')| + |So| := by
    have h1 : b / g.BC ≤ |g.hv (ξ + g.nu e')| := by
      rw [(hin_val e' he'T he'i).2.1, div_le_iff₀ (by linarith), hbdef, BC, ← hg.zpow_add]
      exact hg.zpow_mono (by linarith)
    have := abs_nonneg So
    linarith
  have hR0hi : |g.hv (ξ + g.nu e')| + |So| ≤ (1 + T.card) * g.BC * b := by
    have hnb : ∀ v ∈ T, inn v → |g.hv (ξ + g.nu v)| ≤ g.BC * b := by
      intro v hv hi
      have hd := hg.ex_nb_diff hξ htc hv0T hv hv0i hi
      rw [abs_le] at hd
      rw [(hin_val v hv hi).2.1, hbdef, BC, ← hg.zpow_add]
      exact hg.zpow_mono (by linarith)
    have h1 := hnb e' he'T he'i
    have h2 : |So| ≤ T.card * (g.BC * b) := by
      rw [hSo, Sother]
      exact abs_sum_ite_le T (g.InO f ξ) (fun v => g.hv (ξ + g.nu v)) (by positivity)
        (fun v hv hP => hnb v hv hP.1)
    nlinarith
  -- the quotient
  have hq' : (∑ v ∈ T.erase (g.parOff ξ), w v * (g.hv ξ - g.hv (ξ + g.nu v))) /
      (g.hv (ξ + g.nu (g.parOff ξ)) - g.hv ξ) =
      ((|g.hv (ξ + g.nu e')| + |So|) + σ * E1) / (b - σ * g.hv ξ) := by
    rw [hR, hσh, ← hmain]
    have hσ0 : σ ≠ 0 := by rcases hσ with h | h <;> rw [h] <;> norm_num
    rw [← mul_div_mul_left _ _ hσ0]
    congr 1
    · ring
    · rw [mul_sub, ← mul_assoc, hσσ, one_mul]
  rw [hq']
  have hσa : |σ| = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have hσE : |σ * E1| ≤ b / (2 * g.BC) := by
    rw [abs_mul, hσa, one_mul]; exact le_trans hE1b hEsmall
  have hσx : |σ * g.hv ξ| ≤ δ := by
    rw [abs_mul, hσa, one_mul]; exact hxδ
  have hδb : δ ≤ b / 16 := by
    have h16 : δ * 16 ≤ δ * (g.B : ℝ) ^ g.M := mul_le_mul_of_nonneg_left hBM hδ0.le
    linarith
  exact arith_col_final hbp hBC hcard rfl hδ0.le hδb hσE hR0lo hR0hi hσx

/-! ### The induction along the parents -/

/-- A child of an interior site of family `f` has top closure of family `f`. -/
lemma Hyp.child_TopC (hg : g.Hyp) {ξ ξ' : Ph} (hξ' : PhGood ξ') {f : Fin 2} (htc : g.TopC f ξ)
    (hs : g.inS f ξ) (hact : g.Act ξ') (hpar : ξ' + g.nu (g.parOff ξ') = ξ) : g.TopC f ξ' := by
  obtain ⟨f', htc'⟩ := Act_cases hact
  obtain ⟨hts, -⟩ := hg.hv_par hξ' htc'
  rw [hpar] at hts
  rcases eq_or_ne f' f with rfl | hne
  · exact htc'
  have hf' : f' = f + 1 := by
    rcases fin2_cases f with rfl | rfl <;> rcases fin2_cases f' with rfl | rfl <;> simp_all
  subst hf'
  exfalso
  rcases hg.TopC_parent hts with h | ⟨-, h, -⟩
  · have a := htc.2 h.1
    have b := h.2 (by rw [fin2_succ_succ]; exact htc.1)
    simp only [fin2_succ_succ] at b
    omega
  · rw [fin2_succ_succ] at h; exact h hs

/-- A child in the strip of an interior site has the same sign. -/
lemma Hyp.child_sign (hg : g.Hyp) {ξ ξ' : Ph} (hξ' : PhGood ξ') {f : Fin 2} (htc' : g.TopC f ξ')
    (hs' : g.inS f ξ') (hpar : ξ' + g.nu (g.parOff ξ') = ξ) : 0 < g.hv ξ * g.hv ξ' := by
  have h1 := (hg.par_interior hξ' htc' hs').2.2.2
  have h2 := (hg.ex_par_int hξ' htc' hs').2.2
  rw [hpar] at h1 h2
  rw [h1, (hg.hv_int htc' hs').1, model_eq, model_eq, h2]
  have hss := sgn_sq (g := g) f (g.Ymod f ξ')
  have := hg.zpos (g.ex f ξ)
  have := hg.zpos (g.ex f ξ')
  have e : ((g.sd f).s (g.Ymod f ξ') : ℝ) * (g.B : ℝ) ^ g.ex f ξ *
      (((g.sd f).s (g.Ymod f ξ') : ℝ) * (g.B : ℝ) ^ g.ex f ξ') =
      (((g.sd f).s (g.Ymod f ξ') : ℝ) * ((g.sd f).s (g.Ymod f ξ') : ℝ)) *
        ((g.B : ℝ) ^ g.ex f ξ * (g.B : ℝ) ^ g.ex f ξ') := by ring
  rw [e, hss, one_mul]
  positivity

/-- Harmonicity at `x` solved for the conductance of one edge. -/
lemma quot_of_harm {S : Finset (Pt 2)} {p : Pt 2} (hp : p ∈ S) (c hh : Pt 2 → ℝ) (h0 : ℝ)
    (hne : hh p ≠ h0) (hsum : ∑ v ∈ S, c v * (hh v - h0) = 0) :
    c p = (∑ v ∈ S.erase p, c v * (h0 - hh v)) / (hh p - h0) := by
  rw [← add_sum_erase S _ hp] at hsum
  rw [eq_div_iff (sub_ne_zero.2 hne)]
  have : ∑ v ∈ S.erase p, c v * (h0 - hh v) = -∑ v ∈ S.erase p, c v * (hh v - h0) := by
    rw [← sum_neg_distrib]; exact sum_congr rfl fun v _ => by ring
  linarith

/-- What a child `x + v` of `x` (`π(x + v) = x`) satisfies. -/
lemma Hyp.child_facts (hg : g.Hyp) {U : Ph} (hUg : PhGood U) {x v : Pt 2}
    (hch : g.actU U (x + v) ∧ g.parU U (x + v) = x) :
    PhGood (g.ph U x + g.nu v) ∧ g.Act (g.ph U x + g.nu v) ∧
      (g.ph U x + g.nu v) + g.nu (g.parOff (g.ph U x + g.nu v)) = g.ph U x ∧
      |g.hv (g.ph U x + g.nu v)| < |g.hv (g.ph U x)| := by
  have e := g.ph_add U x v
  have hξ' : PhGood (g.ph U x + g.nu v) := g.phGood_add (g.phGood_add hUg x) v
  have hact : g.Act (g.ph U x + g.nu v) := by rw [← e]; exact hch.1
  have hpar : (g.ph U x + g.nu v) + g.nu (g.parOff (g.ph U x + g.nu v)) = g.ph U x := by
    rw [← e, ← ph_par, hch.2]
  refine ⟨hξ', hact, hpar, ?_⟩
  have := hg.par_lt hξ' hact
  rwa [hpar] at this

lemma Hyp.cond_child (hg : g.Hyp) {U : Ph} (hUg : PhGood U) {x v : Pt 2}
    (hch : g.actU U (x + v) ∧ g.parU U (x + v) = x) :
    g.condU U x (x + v) = g.condU U (x + v) (g.parU U (x + v)) := by
  rw [hch.2]
  exact (hg.corrHyp hUg).cCorr_symm _ _

lemma cond_nonchild {U : Ph} {x v : Pt 2} (hv : v ∈ T.erase (g.parOff (g.ph U x)))
    (hch : ¬ (g.actU U (x + v) ∧ g.parU U (x + v) = x)) :
    g.condU U x (x + v) = g.c0p (g.ph U x) (g.ph U x + g.nu v) := by
  unfold condU
  rw [cCorr_other]
  · unfold c0U; rw [ph_add]
  · rw [TreeEdge]
    rintro (⟨-, h⟩ | h)
    · unfold parU at h
      exact (mem_erase.1 hv).1 (add_left_cancel h).symm
    · exact hch h

/-- **The two-level bounds**, by induction along the parents:
`c(x, π(x)) ∈ [κ_int, λ_c]`, and `≥ κ_coll` at collar sites. -/
theorem Hyp.par_bound (hg : g.Hyp) {U : Ph} (hUg : PhGood U) (x : Pt 2) (hx : g.actU U x) :
    g.kint ≤ g.condU U x (g.parU U x) ∧ g.condU U x (g.parU U x) ≤ g.lamc ∧
      (¬ g.Interior (g.ph U x) → g.kcoll ≤ g.condU U x (g.parU U x)) := by
  classical
  have hc := hg.corrHyp hUg
  suffices H : ∀ n x, g.actU U x → ⌈g.GU U x⌉₊ = n →
      g.kint ≤ g.condU U x (g.parU U x) ∧ g.condU U x (g.parU U x) ≤ g.lamc ∧
        (¬ g.Interior (g.ph U x) → g.kcoll ≤ g.condU U x (g.parU U x)) from H _ x hx rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro x hx hn
  set ξ := g.ph U x with hξdef
  have hξ : PhGood ξ := g.phGood_add hUg x
  obtain ⟨f, htc⟩ := Act_cases hx
  have hpT : g.parOff ξ ∈ T := (hg.par_strip htc).1
  have hq := quot_of_harm hpT (fun v => g.condU U x (x + v)) (fun v => g.hv (ξ + g.nu v))
    (g.hv ξ) (hg.par_ne hξ hx) (by
      refine Eq.trans (sum_congr rfl fun v _ => ?_) (hc.cCorr_harmonic x)
      show g.condU U x (x + v) * (g.hv (ξ + g.nu v) - g.hv ξ) =
        g.condU U x (x + v) * (g.hU U (x + v) - g.hU U x)
      rw [GlueData.hU, GlueData.hU, ph_add])
  have hq' : g.condU U x (g.parU U x) = _ := hq
  -- the children
  have hIH : ∀ v, (g.actU U (x + v) ∧ g.parU U (x + v) = x) →
      g.kint ≤ g.condU U x (x + v) ∧ g.condU U x (x + v) ≤ g.lamc ∧
        (¬ g.Interior (ξ + g.nu v) → g.kcoll ≤ g.condU U x (x + v)) := by
    intro v hch
    have hlt := hc.ceil_child hch.1
    rw [hch.2] at hlt
    rw [hg.cond_child hUg hch, ← g.ph_add U x v]
    exact ih _ (by unfold GU at hn hlt ⊢; omega) (x + v) hch.1 rfl
  have hW1 : ∀ v ∈ T.erase (g.parOff ξ),
      0 ≤ g.condU U x (x + v) ∧ g.condU U x (x + v) ≤ g.lamc := by
    intro v hv
    by_cases hch : g.actU U (x + v) ∧ g.parU U (x + v) = x
    · obtain ⟨a, b, -⟩ := hIH v hch
      exact ⟨by linarith [hg.kint_pos], b⟩
    · rw [cond_nonchild hv hch]
      exact ⟨hg.c0p_nonneg _ _, le_trans (hg.c0p_le_one _ _) hg.lamc_one⟩
  have hW2 : ∀ v ∈ T.erase (g.parOff ξ), ¬ (g.actU U (x + v) ∧ g.parU U (x + v) = x) →
      g.condU U x (x + v) = g.c0p ξ (ξ + g.nu v) := fun v hv hch => cond_nonchild hv hch
  have hW3 : ∀ v ∈ T.erase (g.parOff ξ), (g.actU U (x + v) ∧ g.parU U (x + v) = x) →
      |g.hv (ξ + g.nu v)| < |g.hv ξ| := fun v _ hch => (hg.child_facts hUg hch).2.2.2
  by_cases hs : g.inS f ξ
  · have hint : g.Interior ξ := (g.Interior_iff htc).2 hs
    have hb := hg.int_bound hξ htc hs (fun v => g.condU U x (x + v))
      (fun v => g.actU U (x + v) ∧ g.parU U (x + v) = x) hW1 hW2 hW3
      (fun v _ hch hns => by
        obtain ⟨hξ', hact', hpar', -⟩ := hg.child_facts hUg hch
        exact (hIH v hch).2.2 fun hi =>
          hns ((g.Interior_iff (hg.child_TopC hξ' htc hs hact' hpar')).1 hi))
      (fun v _ hch hs' => by
        obtain ⟨hξ', hact', hpar', -⟩ := hg.child_facts hUg hch
        exact hg.child_sign hξ' (hg.child_TopC hξ' htc hs hact' hpar') hs' hpar')
    rw [hq']
    exact ⟨hb.1, hb.2, fun h => absurd hint h⟩
  · have hb := hg.col_bound hξ htc hs (fun v => g.condU U x (x + v))
      (fun v => g.actU U (x + v) ∧ g.parU U (x + v) = x) hW1 hW2 hW3
    rw [hq']
    exact ⟨le_trans hg.kint_le hb.1, hb.2, fun _ => hb.1⟩

/-- **Bounds on every edge**: `c(x, y) ∈ [min(η, κ_int), λ_c]`. -/
theorem Hyp.cond_edge (hg : g.Hyp) {U : Ph} (hUg : PhGood U) (x y : Pt 2) :
    min g.η g.kint ≤ g.condU U x y ∧ g.condU U x y ≤ g.lamc := by
  classical
  by_cases ht : TreeEdge (g.actU U) (g.parU U) x y
  · rcases ht with ⟨hx, rfl⟩ | ⟨hy, rfl⟩
    · obtain ⟨a, b, -⟩ := hg.par_bound hUg x hx
      exact ⟨le_trans (min_le_right _ _) a, b⟩
    · rw [show g.condU U (g.parU U y) y = g.condU U y (g.parU U y) from
        (hg.corrHyp hUg).cCorr_symm _ _]
      obtain ⟨a, b, -⟩ := hg.par_bound hUg y hy
      exact ⟨le_trans (min_le_right _ _) a, b⟩
  · have e : g.condU U x y = g.c0U U x y := cCorr_other ht
    rw [e]
    unfold c0U c0p
    have h1 := hg.lamc_one
    have h2 : g.kint ≤ 1 := by linarith [hg.kint_le, hg.kcoll_le]
    split_ifs
    · exact ⟨min_le_left _ _, le_trans hg.eta_le_one h1⟩
    · exact ⟨le_trans (min_le_right _ _) h2, h1⟩

end GlueData

end StationaryHarmonic.Lattice.NonplanarAux
