import StationaryHarmonic.Lattice.Nonplanar.StripBasis

/-!
# Formalization, second extension: a cycle on the cylinder

For a good normal `n`
with top face `v₁, v₂ = v₁ + kτ`, a closed walk `0 = c₀, c₁, …, c_{ℓ−1}, c₀ + 2Mkτ` with steps in
`T`, whose vertices are pairwise incongruent modulo `kτ`, on the layers `0 ≤ n · c ≤ 3H`:

* Case 1 (a step of height in `(0, H)`) and Case 2 (a top step strictly between `v₁` and `v₂`): the
  word `(+v₂, +v₂, +v₃, −v₁, −v₁, −v₃)`;
* Case 3a (`H = k = 1`, an even horizontal step `dτ`): the one-vertex cycle;
* Case 3c (`H = 1`, `k ≥ 2`, a horizontal step `dτ` with `k ∤ d`): the `(q + 2)`-cycle,
  `q = k / gcd(k, d)`.

| Lean | Statement |
| --- | --- |
| `Cyc` | the cycle `γ` with `γ ∩ ι(γ) = ∅` |
| `cyc_six` | Cases 1 and 2 |
| `cyc_one` | Case 3a |
| `cyc_q` | Case 3c, the `(q + 2)`-cycle |
| `cycle_exists` | the exhaustive case analysis |
-/

noncomputable section

open Finset

namespace StationaryHarmonic.Lattice.NonplanarAux

namespace StripAux

/-- A cycle on the cylinder `Σ / kτ`. -/
structure Cyc (T : Finset (Pt 2)) (n τ : Pt 2) (k Hc : ℤ) where
  ℓ : ℕ
  hℓ : 0 < ℓ
  c : ℕ → Pt 2
  M : ℤ
  hM : 0 < M
  c0 : c 0 = 0
  step : ∀ i, i + 1 < ℓ → c (i + 1) - c i ∈ T
  close : (2 * M * k) • τ - c (ℓ - 1) ∈ T
  layer : ∀ i, i < ℓ → 0 ≤ dot n (c i) ∧ dot n (c i) ≤ Hc
  noncong : ∀ i j, i < ℓ → j < ℓ → ∀ p : ℤ, c i = c j + (p * k) • τ → i = j

lemma mid_ne {k a : ℤ} (hk : 0 < k) (h1 : 0 < a) (h2 : a < k) (p : ℤ) (h : a = p * k) : False := by
  rcases le_or_gt p 0 with hp | hp
  · nlinarith
  · nlinarith

/-- The six vertices of the word `(+v₂, +v₂, +v₃, −v₁, −v₁, −v₃)`. -/
def six (v₁ v₂ v₃ : Pt 2) : ℕ → Pt 2
  | 0 => 0
  | 1 => v₂
  | 2 => v₂ + v₂
  | 3 => v₂ + v₂ + v₃
  | 4 => v₂ + v₂ + v₃ - v₁
  | 5 => v₂ + v₂ + v₃ - v₁ - v₁
  | _ => 0

/-- **Cases 1 and 2**: the word `(+v₂, +v₂, +v₃, −v₁, −v₁, −v₃)`. -/
lemma cyc_six {T : Finset (Pt 2)} (hsymm : ∀ v ∈ T, -v ∈ T) {n m : Pt 2} (hn : Prim n)
    (F : Face T n m) {v₃ : Pt 2} (hv₃ : v₃ ∈ T)
    (hc : (0 < dot n v₃ ∧ dot n v₃ < dot n F.v₁) ∨
      (dot n v₃ = dot n F.v₁ ∧ tc n m F.v₁ < tc n m v₃ ∧ tc n m v₃ < tc n m F.v₁ + F.k)) :
    Nonempty (Cyc T n (tau n m) F.k (3 * dot n F.v₁)) := by
  revert hc
  obtain ⟨v₁, k, hk, hv₁, hv₂', -, hH, -⟩ := F
  intro hc
  dsimp only at hc ⊢
  set v₂ := v₁ + k • tau n m with hv₂
  set τ := tau n m
  have hdτ : dot n τ = 0 := dot_tau n m
  have htτ : tc n m τ = 1 := tc_tau hn m
  have hd2 : dot n v₂ = dot n v₁ := by rw [hv₂, dot_add, dot_smul, hdτ]; ring
  have ht2 : tc n m v₂ = tc n m v₁ + k := by rw [hv₂, tc_add, tc_smul, htτ]; ring
  refine ⟨⟨6, by norm_num, six v₁ v₂ v₃, 1, one_pos, rfl, fun i hi => ?_, ?_, fun i hi => ?_,
    fun i j hi hj p hp => ?_⟩⟩
  · have : i < 5 := by omega
    interval_cases i <;> simp only [six, sub_zero, add_sub_cancel_left, sub_sub_cancel_left,
      add_sub_cancel_left]
    · exact hv₂'
    · exact hv₂'
    · exact hv₃
    · exact hsymm _ hv₁
    · exact hsymm _ hv₁
  · have e : (2 * 1 * k) • τ - six v₁ v₂ v₃ (6 - 1) = -v₃ := by
      apply eq_of_coords hn m
      · simp only [six, dot_sub, dot_add, dot_smul, dot_neg, hdτ, hd2]; ring
      · simp only [six, tc_sub, tc_add, tc_smul, tc_neg, htτ, ht2]; ring
    rw [e]; exact hsymm _ hv₃
  · rcases hc with ⟨c1, c2⟩ | ⟨c1, c2, c3⟩ <;>
      interval_cases i <;> simp only [six, dot_sub, dot_add, dot_zero, hd2] <;> omega
  · have h1 := congrArg (dot n) hp
    have h2 := congrArg (tc n m) hp
    simp only [dot_add, dot_smul, hdτ, mul_zero, add_zero, tc_add, tc_smul, htτ,
      mul_one] at h1 h2
    rcases hc with ⟨c1, c2⟩ | ⟨c1, c2, c3⟩
    · interval_cases i <;> interval_cases j <;>
        simp only [six, dot_sub, dot_add, dot_zero, hd2] at h1 <;> omega
    · have a1 : 0 < tc n m v₃ - tc n m v₁ := by omega
      have a2 : tc n m v₃ - tc n m v₁ < k := by omega
      interval_cases i <;> interval_cases j <;>
        simp only [six, dot_sub, dot_add, dot_zero, hd2, tc_sub, tc_add, tc_zero, ht2] at h1 h2 <;>
        first
        | omega
        | exact (mid_ne hk a1 a2 (p - 1) (by linarith)).elim
        | exact (mid_ne hk a1 a2 (-p - 1) (by linarith)).elim
        | exact (mid_ne hk a1 a2 (-p) (by linarith)).elim
        | exact (mid_ne hk a1 a2 p (by linarith)).elim

/-- **Case 3a**: a horizontal step `2Mkτ` gives the one-vertex cycle. -/
lemma cyc_one {T : Finset (Pt 2)} {n τ : Pt 2} {k Hc M : ℤ} (hHc : 0 ≤ Hc) (hM : 0 < M)
    (hd : (2 * M * k) • τ ∈ T) : Nonempty (Cyc T n τ k Hc) :=
  ⟨⟨1, one_pos, fun _ => 0, M, hM, rfl, fun i hi => by omega, by simpa using hd,
    fun i _ => by simp [hHc], fun i j hi hj _ _ => by omega⟩⟩

/-- The vertices of the `(q + 2)`-cycle: `0, dτ, v₂ + dτ, v₂ + 2dτ, …, v₂ + qdτ`. -/
def qcyc (v₂ τ : Pt 2) (d : ℤ) (i : ℕ) : Pt 2 :=
  if i = 0 then 0 else if i = 1 then d • τ else v₂ + (((i : ℤ) - 1) * d) • τ

lemma qcyc_tc {n m v₂ : Pt 2} (hn : Prim n) (d : ℤ) {i : ℕ} (hi : 2 ≤ i) :
    dot n (qcyc v₂ (tau n m) d i) = dot n v₂ ∧
      tc n m (qcyc v₂ (tau n m) d i) = tc n m v₂ + ((i : ℤ) - 1) * d := by
  unfold qcyc
  rw [if_neg (by omega), if_neg (by omega)]
  simp only [dot_add, dot_smul, dot_tau, mul_zero, add_zero, tc_add, tc_smul, tc_tau hn, mul_one,
    true_and]

/-- **Case 3c**: `H = 1`, `k ≥ 2` and a horizontal step `dτ` with `k ∤ d`: the `(q + 2)`-cycle,
`q = k / gcd(k, d)`, closed by `−v₁` (`d / gcd` odd) or `−v₂` (`d / gcd` even). -/
lemma cyc_q {T : Finset (Pt 2)} (hsymm : ∀ v ∈ T, -v ∈ T) {n m : Pt 2} (hn : Prim n)
    (F : Face T n m) (hH1 : dot n F.v₁ = 1) (hk2 : 2 ≤ F.k) {d : ℤ} (hd0 : 0 < d)
    (hdT : d • tau n m ∈ T) (hkd : ¬ F.k ∣ d) :
    Nonempty (Cyc T n (tau n m) F.k (3 * dot n F.v₁)) := by
  revert hH1 hk2 hkd
  obtain ⟨v₁, k, hk, hv₁, hv₂', -, -, -⟩ := F
  intro hH1 hk2 hkd
  dsimp only at hH1 hk2 hkd ⊢
  set τ := tau n m
  set v₂ := v₁ + k • τ with hv₂
  have hdτ : dot n τ = 0 := dot_tau n m
  have htτ : tc n m τ = 1 := tc_tau hn m
  have hd2 : dot n v₂ = dot n v₁ := by rw [hv₂, dot_add, dot_smul, hdτ]; ring
  have ht2 : tc n m v₂ = tc n m v₁ + k := by rw [hv₂, tc_add, tc_smul, htτ]; ring
  -- `k = qG`, `d = d'G`, `gcd(q, d') = 1`
  have hGn : 0 < Int.gcd k d := Int.gcd_pos_of_ne_zero_left d hk.ne'
  set G : ℤ := (Int.gcd k d : ℤ) with hG
  have hG0 : 0 < G := by rw [hG]; exact_mod_cast hGn
  set q := k / G with hqdef
  set d' := d / G with hd'def
  have hq : k = q * G := (Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)).symm
  have hd' : d = d' * G := (Int.ediv_mul_cancel (Int.gcd_dvd_right _ _)).symm
  have hcop : IsCoprime q d' := Int.isCoprime_iff_gcd_eq_one.2 (Int.gcd_div_gcd_div_gcd hGn)
  have hq0 : 0 < q := by
    rcases le_or_gt q 0 with h | h
    · nlinarith
    · exact h
  have hq2 : 2 ≤ q := by
    by_contra h
    have : q = 1 := by omega
    exact hkd ⟨d', by rw [hd', hq, this]; ring⟩
  have hdp : 0 < d' := by
    rcases le_or_gt d' 0 with h | h
    · nlinarith
    · exact h
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ, (Q : ℤ) = q := ⟨q.toNat, Int.toNat_of_nonneg hq0.le⟩
  set c := qcyc v₂ τ d with hc
  have hc0 : c 0 = 0 := by simp [hc, qcyc]
  have hc1 : c 1 = d • τ := by simp [hc, qcyc]
  have hcd : ∀ i, 2 ≤ i → dot n (c i) = dot n v₁ ∧ tc n m (c i) = tc n m v₂ + ((i : ℤ) - 1) * d :=
    fun i hi => by rw [← hd2]; exact qcyc_tc hn d hi
  -- the closing step
  obtain ⟨M, hM, hclose⟩ : ∃ M : ℤ, 0 < M ∧ (2 * M * k) • τ - c (Q + 1) ∈ T := by
    obtain ⟨h1, h2⟩ := hcd (Q + 1) (by omega)
    rcases Int.even_or_odd d' with ⟨r, hr⟩ | ⟨r, hr⟩
    · refine ⟨r, by omega, ?_⟩
      have e : (2 * r * k) • τ - c (Q + 1) = -v₂ := by
        apply eq_of_coords hn m
        · rw [dot_sub, dot_smul, hdτ, h1, dot_neg, hd2]; ring
        · rw [tc_sub, tc_smul, htτ, h2, tc_neg]; push_cast
          rw [hQ, hq, hd', hr]; ring
      rw [e]; exact hsymm _ hv₂'
    · refine ⟨r + 1, by omega, ?_⟩
      have e : (2 * (r + 1) * k) • τ - c (Q + 1) = -v₁ := by
        apply eq_of_coords hn m
        · rw [dot_sub, dot_smul, hdτ, h1, dot_neg]; ring
        · rw [tc_sub, tc_smul, htτ, h2, tc_neg, ht2]; push_cast
          rw [hQ, hq, hd', hr]; ring
      rw [e]; exact hsymm _ hv₁
  have hc1' : dot n (c 1) = 0 ∧ tc n m (c 1) = d := by
    rw [hc1, dot_smul, hdτ, tc_smul, htτ]; simp
  refine ⟨⟨Q + 2, by omega, c, M, hM, hc0, fun i hi => ?_, by simpa using hclose,
    fun i hi => ?_, fun i j hi hj p hp => ?_⟩⟩
  · rcases (show i = 0 ∨ i = 1 ∨ 2 ≤ i by omega) with rfl | rfl | h2
    · rw [hc0, sub_zero, hc1]; exact hdT
    · have e : c (1 + 1) - c 1 = v₂ := by
        apply eq_of_coords hn m
        · rw [dot_sub, (hcd 2 le_rfl).1, hc1'.1, hd2]; ring
        · rw [tc_sub, (hcd 2 le_rfl).2, hc1'.2]; push_cast; ring
      rw [e]; exact hv₂'
    · have e : c (i + 1) - c i = d • τ := by
        apply eq_of_coords hn m
        · rw [dot_sub, (hcd (i + 1) (by omega)).1, (hcd i h2).1, dot_smul, hdτ]; ring
        · rw [tc_sub, (hcd (i + 1) (by omega)).2, (hcd i h2).2, tc_smul, htτ]; push_cast; ring
      rw [e]; exact hdT
  · rcases (show i = 0 ∨ i = 1 ∨ 2 ≤ i by omega) with rfl | rfl | h2
    · rw [hc0, dot_zero]; omega
    · rw [hc1'.1]; omega
    · rw [(hcd i h2).1]; omega
  · have h1 := congrArg (dot n) hp
    have h2 := congrArg (tc n m) hp
    simp only [dot_add, dot_smul, hdτ, mul_zero, add_zero, tc_add, tc_smul, htτ,
      mul_one] at h1 h2
    have hkd' : ∀ a : ℤ, d ≠ a * k := fun a h => hkd ⟨a, by rw [h]; ring⟩
    rcases (show i = 0 ∨ i = 1 ∨ 2 ≤ i by omega) with rfl | rfl | hi2 <;>
      rcases (show j = 0 ∨ j = 1 ∨ 2 ≤ j by omega) with rfl | rfl | hj2
    · rfl
    · rw [hc0, tc_zero, hc1'.2] at h2; exact absurd (by linarith) (hkd' (-p))
    · rw [hc0, dot_zero, (hcd j hj2).1] at h1; omega
    · rw [hc0, tc_zero, hc1'.2] at h2; exact absurd (by linarith) (hkd' p)
    · rfl
    · rw [hc1'.1, (hcd j hj2).1] at h1; omega
    · rw [hc0, dot_zero, (hcd i hi2).1] at h1; omega
    · rw [hc1'.1, (hcd i hi2).1] at h1; omega
    · rw [(hcd i hi2).2, (hcd j hj2).2] at h2
      have e1 : ((i : ℤ) - j) * d' * G = p * q * G := by
        rw [mul_assoc, ← hd', mul_assoc, ← hq]; linarith
      have e2 : ((i : ℤ) - j) * d' = p * q := mul_right_cancel₀ hG0.ne' e1
      have e3 : q ∣ ((i : ℤ) - j) := hcop.dvd_of_dvd_mul_right ⟨p, by rw [e2]; ring⟩
      have e4 : ((i : ℤ) - j) = 0 := by
        apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs e3
        omega
      omega

lemma prim_tau {n : Pt 2} (hn : Prim n) (m : Pt 2) : Prim (tau n m) := by
  apply HullAux.prim_of_dot_one (v := eps n m • ![-(sig n 1), sig n 0])
  have h1 := dot_sig hn
  have h2 := eps_sq n m
  simp only [dot, sig, Matrix.cons_val_zero, Matrix.cons_val_one] at h1
  simp only [dot, tau, sig, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination (eps n m * eps n m) * h1 + h2

/-- An additive map, as `ℤ`-valued linear forms. -/
def linHom (f : Pt 2 → ℤ) (hf : ∀ x y, f (x + y) = f x + f y) : Pt 2 →+ ℤ :=
  AddMonoidHom.mk' f hf

/-- If a linear form takes values in `aℤ` on a generating set, `a` divides its values. -/
lemma dvd_of_gen {T : Finset (Pt 2)} (hgen : AddSubgroup.closure (T : Set (Pt 2)) = ⊤)
    (f : Pt 2 → ℤ) (hf : ∀ x y, f (x + y) = f x + f y) (a : ℤ) (hT : ∀ v ∈ T, a ∣ f v)
    (x : Pt 2) : a ∣ f x := by
  have hle : AddSubgroup.closure (T : Set (Pt 2)) ≤
      (AddSubgroup.zmultiples a).comap (linHom f hf) :=
    (AddSubgroup.closure_le _).2 fun v hv => by
      show linHom f hf v ∈ AddSubgroup.zmultiples a
      rw [Int.mem_zmultiples_iff]; exact hT v hv
  rw [hgen] at hle
  have := hle (AddSubgroup.mem_top x)
  rw [AddSubgroup.mem_comap, Int.mem_zmultiples_iff] at this
  exact this

/-- **A cycle exists for every good normal**: Cases 1, 2, 3a,
3c. -/
lemma cycle_exists {T : Finset (Pt 2)} (hgen : AddSubgroup.closure (T : Set (Pt 2)) = ⊤)
    (hsymm : ∀ v ∈ T, -v ∈ T) (hzero : (0 : Pt 2) ∉ T) {n m : Pt 2} (hn : Prim n)
    (F : Face T n m) (hob : ¬ Obstr T n) :
    Nonempty (Cyc T n (tau n m) F.k (3 * dot n F.v₁)) := by
  classical
  by_cases h1 : ∃ v ∈ T, 0 < dot n v ∧ dot n v < dot n F.v₁
  · obtain ⟨v, hv, h⟩ := h1; exact cyc_six hsymm hn F hv (Or.inl h)
  by_cases h2 : ∃ v ∈ T, dot n v = dot n F.v₁ ∧ tc n m F.v₁ < tc n m v ∧
      tc n m v < tc n m F.v₁ + F.k
  · obtain ⟨v, hv, h⟩ := h2; exact cyc_six hsymm hn F hv (Or.inr h)
  simp only [not_exists, not_and, not_lt] at h1 h2
  have hH := F.hH
  have hk := F.hk
  have hdτ := dot_tau n m
  have htτ := tc_tau hn m
  have hlev : ∀ v ∈ T, dot n v = dot n F.v₁ ∨ dot n v = 0 ∨ dot n v = -dot n F.v₁ := by
    intro v hv
    have a := F.htop v hv
    have b := F.htop (-v) (hsymm v hv)
    rw [dot_neg] at b
    by_cases hp : 0 < dot n v
    · left; have := h1 v hv hp; omega
    by_cases hm : dot n v < 0
    · right; right
      have := h1 (-v) (hsymm v hv) (by rw [dot_neg]; omega)
      rw [dot_neg] at this; omega
    · right; left; omega
  have htopv : ∀ v ∈ T, dot n v = dot n F.v₁ → v = F.v₁ ∨ v = F.v₁ + F.k • tau n m := by
    intro v hv h
    obtain ⟨a, b⟩ := F.hext v hv h
    rcases eq_or_lt_of_le a with e | e
    · left; exact eq_of_coords hn m h e.symm
    · right
      have := h2 v hv h e
      apply eq_of_coords hn m
      · rw [dot_add, dot_smul, hdτ, mul_zero, add_zero, h]
      · rw [tc_add, tc_smul, htτ]; omega
  have hhor : ∀ v ∈ T, dot n v = 0 → v = tc n m v • tau n m := fun v _ h => by
    conv_lhs => rw [decomp hn m v]
    rw [h, zero_smul, zero_add]
  have htc0 : ∀ v ∈ T, dot n v = 0 → tc n m v ≠ 0 := fun v hv h h' => by
    have := hhor v hv h; rw [h', zero_smul] at this; rw [this] at hv; exact hzero hv
  -- `H = 1`
  have hH1 : dot n F.v₁ = 1 := by
    have := dvd_of_gen hgen (dot n) (dot_add n) (dot n F.v₁) (fun v hv => by
      rcases hlev v hv with h | h | h <;> rw [h] <;> simp) (sig n)
    rw [dot_sig hn] at this
    exact Int.eq_one_of_dvd_one (by omega) this
  rcases (show F.k = 1 ∨ 2 ≤ F.k by omega) with hk1 | hk2
  · -- Case 3a: an even horizontal step
    obtain ⟨v, hv, h0, hodd⟩ : ∃ v ∈ T, dot n v = 0 ∧ ¬ Odd (tc n m v) := by
      by_contra hno
      simp only [not_exists, not_and, not_not] at hno
      apply hob
      refine ⟨F.v₁, F.v₁ + F.k • tau n m, F.hv₁, F.hv₂, fun h => ?_, hH1,
        by rw [dot_add, dot_smul, hdτ, mul_zero, add_zero, hH1], fun v hv => hH1 ▸ F.htop v hv,
        fun v hv h => htopv v hv (h.trans hH1.symm), ?_, fun v hv h => ⟨tc n m v, hno v hv h, ?_⟩⟩
      · have := congrArg (tc n m) h; rw [tc_add, tc_smul, htτ] at this; omega
      · rw [add_sub_cancel_left, hk1, one_smul]; exact prim_tau hn m
      · rw [add_sub_cancel_left, hk1, one_smul]; exact hhor v hv h
    obtain ⟨r, hr⟩ := Int.not_odd_iff_even.1 hodd
    have hne := htc0 v hv h0
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine cyc_one (M := -r) (by omega) (by omega) ?_
      have e : (2 * -r * F.k) • tau n m = -v := by
        rw [hhor v hv h0, hk1, hr, ← neg_smul]; congr 1; ring
      rw [e]; exact hsymm v hv
    · refine cyc_one (M := r) (by omega) (by omega) ?_
      have e : (2 * r * F.k) • tau n m = v := by
        rw [hhor v hv h0, hk1, hr]; congr 1; ring
      rw [e]; exact hv
  · -- Case 3c: a horizontal step `dτ` with `k ∤ d`
    obtain ⟨v, hv, h0, hkd⟩ : ∃ v ∈ T, dot n v = 0 ∧ ¬ F.k ∣ tc n m v := by
      by_contra hno
      simp only [not_exists, not_and, not_not] at hno
      have hφ : ∀ x y, (tc n m (x + y) - dot n (x + y) * tc n m F.v₁) =
          (tc n m x - dot n x * tc n m F.v₁) + (tc n m y - dot n y * tc n m F.v₁) := fun x y => by
        rw [tc_add, dot_add]; ring
      have := dvd_of_gen hgen (fun x => tc n m x - dot n x * tc n m F.v₁) hφ F.k (fun v hv => by
        rcases hlev v hv with h | h | h
        · rcases htopv v hv h with rfl | rfl
          · rw [hH1]; simp
          · rw [h, hH1, tc_add, tc_smul, htτ]; exact ⟨1, by ring⟩
        · rw [h, zero_mul, sub_zero]; exact hno v hv h
        · have h' : dot n (-v) = dot n F.v₁ := by rw [dot_neg, h, neg_neg]
          rcases htopv (-v) (hsymm v hv) h' with e | e
          · rw [show v = -F.v₁ by rw [← e, neg_neg], tc_neg, dot_neg, hH1]; simp
          · rw [show v = -(F.v₁ + F.k • tau n m) by rw [← e, neg_neg], tc_neg, dot_neg, dot_add,
              dot_smul, hdτ, tc_add, tc_smul, htτ, hH1]
            exact ⟨-1, by ring⟩) (tau n m)
      beta_reduce at this
      rw [htτ, hdτ, zero_mul, sub_zero] at this
      have := Int.eq_one_of_dvd_one (by omega) this
      omega
    have hne := htc0 v hv h0
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine cyc_q hsymm hn F hH1 hk2 (d := -tc n m v) (by omega) ?_ (fun h => hkd ?_)
      · rw [neg_smul, ← hhor v hv h0]; exact hsymm v hv
      · exact (Int.dvd_neg).1 h
    · exact cyc_q hsymm hn F hH1 hk2 hgt (by rw [← hhor v hv h0]; exact hv) hkd

end StripAux

end StationaryHarmonic.Lattice.NonplanarAux
