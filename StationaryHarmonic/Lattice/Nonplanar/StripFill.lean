import StationaryHarmonic.Lattice.Nonplanar.StripCycle

/-!
# Formalization, second extension: filling the strip from the cycle

Connectivity of the strip, and parents and exponents by breadth-first search. The cycle is placed at
the layer `z₀`; its orbit `Γ` under `kτ` gets the sign `(−1)^p` and the exponent `2Mi + pℓ` at
`c_i + pkτ`. Every site of the strip `Σ = {0 ≤ n · y < W}` reaches `Γ` inside `Σ` (words for `τ`,
`−τ`, `−σ` in the middle band, and `±v₁` moves); the parent of a site off `Γ` is a neighbour one
step closer to `Γ`, and sign and exponent are read off at the end of the parent chain.

| Lean | Statement |
| --- | --- |
| `Fill.Conn.reach_all` | connectivity of the strip |
| `Fill.dist`, `Fill.par`, `Fill.sF`, `Fill.LF` | the BFS tree rooted on the cycle, the sign and the exponent |
| `Fill.Conn.par_props`, `Fill.Conn.sF_shift`, `Fill.Conn.LF_lin` | the parent rule, anti-periodicity, linear growth |
-/

noncomputable section

open Finset

namespace StationaryHarmonic.Lattice.NonplanarAux

namespace StripAux

/-- The data of the filling: a cycle, its base layer `z₀` and the width `W`. -/
structure Fill (T : Finset (Pt 2)) (n m : Pt 2) where
  k : ℤ
  Hc : ℤ
  C : Cyc T n (tau n m) k Hc
  z₀ : ℤ
  W : ℤ

namespace Fill

variable {T : Finset (Pt 2)} {n m : Pt 2} (D : Fill T n m)

/-- The vertices of the cycle, at the layer `z₀`. -/
def gam (i : ℕ) : Pt 2 := D.z₀ • sig n + D.C.c i

/-- The orbit `Γ` of the cycle under `kτ`. -/
def InG (y : Pt 2) : Prop := ∃ i < D.C.ℓ, ∃ p : ℤ, y = D.gam i + (p * D.k) • tau n m

/-- The strip `Σ = {0 ≤ n · y < W}`. -/
def InS (y : Pt 2) : Prop := 0 ≤ dot n y ∧ dot n y < D.W

/-- `y` reaches `Γ` in at most `d` steps inside `Σ`. -/
def RW : ℕ → Pt 2 → Prop
  | 0, y => D.InG y
  | d + 1, y => RW d y ∨ ∃ v ∈ T, D.InS (y + v) ∧ RW d (y + v)

/-- `y` reaches `Γ` inside `Σ`. -/
def Reach (y : Pt 2) : Prop := ∃ d, D.RW d y

lemma RW_succ {d : ℕ} {y : Pt 2} :
    D.RW (d + 1) y ↔ D.RW d y ∨ ∃ v ∈ T, D.InS (y + v) ∧ D.RW d (y + v) := by
  rw [RW]

lemma RW_mono {d : ℕ} {y : Pt 2} (h : D.RW d y) : D.RW (d + 1) y := D.RW_succ.2 (Or.inl h)

lemma RW_mono' {d e : ℕ} (hde : d ≤ e) {y : Pt 2} (h : D.RW d y) : D.RW e y := by
  induction e with
  | zero => rw [Nat.le_zero.1 hde] at h; exact h
  | succ e ih =>
    rcases Nat.of_le_succ hde with h' | h'
    · exact D.RW_mono (ih h')
    · rw [h'] at h; exact h

lemma reach_step {y v : Pt 2} (hv : v ∈ T) (hs : D.InS (y + v)) (h : D.Reach (y + v)) :
    D.Reach y := by
  obtain ⟨d, hd⟩ := h
  exact ⟨d + 1, Or.inr ⟨v, hv, hs, hd⟩⟩

/-- The total height of a word. -/
def wsum (n : Pt 2) (ω : List (Pt 2)) : ℤ := (ω.map fun v => |dot n v|).sum

lemma wsum_nonneg (ω : List (Pt 2)) : 0 ≤ wsum n ω := by
  unfold wsum
  exact List.sum_nonneg (fun x hx => by
    obtain ⟨v, -, rfl⟩ := List.mem_map.1 hx; exact abs_nonneg _)

/-- A word whose heights stay inside the strip carries reachability back. -/
lemma reach_word (ω : List (Pt 2)) (hω : ∀ v ∈ ω, v ∈ T) : ∀ y : Pt 2,
    wsum n ω ≤ dot n y → dot n y + wsum n ω < D.W → D.Reach (y + ω.sum) → D.Reach y := by
  induction ω with
  | nil => intro y _ _ h; simpa using h
  | cons v ω ih =>
    intro y h1 h2 h
    have hw : wsum n (v :: ω) = |dot n v| + wsum n ω := by simp [wsum]
    have hω' := wsum_nonneg (n := n) ω
    have hav := abs_nonneg (dot n v)
    have hv1 := neg_abs_le (dot n v)
    have hv2 := le_abs_self (dot n v)
    rw [hw] at h1 h2
    have hs : D.InS (y + v) := by unfold InS; rw [dot_add]; constructor <;> linarith
    refine D.reach_step (hω v (by simp)) hs (ih (fun u hu => hω u (by simp [hu])) (y + v)
      (by rw [dot_add]; linarith) (by rw [dot_add]; linarith) ?_)
    rw [List.sum_cons] at h
    rwa [add_assoc]

/-- The data for the connectivity of the strip: words for `τ`, `−τ`, `−σ` of height at most `Mx`,
the top step `v₁`, and the widths. -/
structure Conn (D : Fill T n m) where
  ωp : List (Pt 2)
  ωm : List (Pt 2)
  ωs : List (Pt 2)
  hωp : ∀ v ∈ ωp, v ∈ T
  hωm : ∀ v ∈ ωm, v ∈ T
  hωs : ∀ v ∈ ωs, v ∈ T
  sp : ωp.sum = tau n m
  sm : ωm.sum = -tau n m
  ss : ωs.sum = -sig n
  Mx : ℤ
  hMp : wsum n ωp ≤ Mx
  hMm : wsum n ωm ≤ Mx
  hMs : wsum n ωs ≤ Mx
  v₁ : Pt 2
  hv₁ : v₁ ∈ T
  hH : 1 ≤ dot n v₁
  hz₀ : Mx ≤ D.z₀
  hW : D.z₀ + dot n v₁ + Mx ≤ D.W
  hn : Prim n
  hsymm : ∀ v ∈ T, -v ∈ T

variable {D}

lemma Conn.reach_tau (A : D.Conn) {y : Pt 2} (h1 : A.Mx ≤ dot n y) (h2 : dot n y + A.Mx < D.W)
    (j : ℤ) : D.Reach (y + j • tau n m) → D.Reach y := by
  induction j using Int.induction_on with
  | zero => simp
  | succ i ih =>
    intro h
    apply ih
    have hd : dot n (y + (i : ℤ) • tau n m) = dot n y := by
      rw [dot_add, dot_smul, dot_tau, mul_zero, add_zero]
    refine D.reach_word A.ωp A.hωp _ (by rw [hd]; linarith [A.hMp]) (by rw [hd]; linarith [A.hMp]) ?_
    rw [A.sp, add_assoc]; rw [add_smul, one_smul] at h; exact h
  | pred i ih =>
    intro h
    apply ih
    have hd : dot n (y + (-(i : ℤ)) • tau n m) = dot n y := by
      rw [dot_add, dot_smul, dot_tau, mul_zero, add_zero]
    refine D.reach_word A.ωm A.hωm _ (by rw [hd]; linarith [A.hMm]) (by rw [hd]; linarith [A.hMm]) ?_
    rw [A.sm, add_assoc, ← sub_eq_add_neg]; rw [sub_smul, one_smul] at h; exact h

lemma Conn.reach_sig (A : D.Conn) {y : Pt 2} (h1 : A.Mx ≤ dot n y) (h2 : dot n y + A.Mx < D.W) :
    D.Reach (y - sig n) → D.Reach y := by
  intro h
  refine D.reach_word A.ωs A.hωs _ (by linarith [A.hMs]) (by linarith [A.hMs]) ?_
  rw [A.ss, ← sub_eq_add_neg]; exact h

/-- The middle band reaches `Γ`. -/
lemma Conn.reach_band (A : D.Conn) : ∀ (i : ℕ) (t : ℤ), (i : ℤ) < dot n A.v₁ →
    D.Reach ((D.z₀ + i) • sig n + t • tau n m) := by
  have hσ := dot_sig A.hn
  have hτ := dot_tau n m
  have hz := A.hz₀
  have hW := A.hW
  have hM : 0 ≤ A.Mx := le_trans (wsum_nonneg _) A.hMp
  intro i
  induction i with
  | zero =>
    intro t _
    have hG : D.Reach (D.z₀ • sig n) :=
      ⟨0, 0, D.C.hℓ, 0, by simp [gam, D.C.c0]⟩
    have hd : dot n (((D.z₀ + ((0 : ℕ) : ℤ)) • sig n + t • tau n m)) = D.z₀ := by
      simp only [dot_add, dot_smul, hσ, hτ, mul_zero, add_zero, mul_one, Nat.cast_zero]
    refine A.reach_tau (j := -t) (by rw [hd]; linarith) (by rw [hd]; linarith) ?_
    rw [add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero]
    simpa using hG
  | succ i ih =>
    intro t hi
    push_cast at hi
    have hd : dot n (((D.z₀ + ((i + 1 : ℕ) : ℤ)) • sig n + t • tau n m)) = D.z₀ + i + 1 := by
      simp only [dot_add, dot_smul, hσ, hτ, mul_zero, add_zero, mul_one]; push_cast; ring
    refine A.reach_sig (by rw [hd]; linarith) (by rw [hd]; linarith) ?_
    have e : ((D.z₀ + ((i + 1 : ℕ) : ℤ)) • sig n + t • tau n m) - sig n =
        (D.z₀ + (i : ℤ)) • sig n + t • tau n m := by
      rw [add_sub_right_comm]; congr 1
      rw [show D.z₀ + ((i + 1 : ℕ) : ℤ) = (D.z₀ + i) + 1 by push_cast; ring, add_smul, one_smul,
        add_sub_cancel_right]
    rw [e]; exact ih t (by omega)

/-- **The strip is connected to `Γ`.** -/
lemma Conn.reach_all (A : D.Conn) {y : Pt 2} (hy : D.InS y) : D.Reach y := by
  have hH := A.hH
  have hz := A.hz₀
  have hW := A.hW
  have hM : 0 ≤ A.Mx := le_trans (wsum_nonneg _) A.hMp
  have hband : ∀ y, D.z₀ ≤ dot n y → dot n y < D.z₀ + dot n A.v₁ → D.Reach y := by
    intro y h1 h2
    obtain ⟨i, hi⟩ : ∃ i : ℕ, (i : ℤ) = dot n y - D.z₀ :=
      ⟨(dot n y - D.z₀).toNat, Int.toNat_of_nonneg (by omega)⟩
    have := A.reach_band i (tc n m y) (by omega)
    rwa [show D.z₀ + (i : ℤ) = dot n y by omega, ← decomp A.hn m y] at this
  have hlow : ∀ j : ℕ, ∀ y, 0 ≤ dot n y → dot n y < D.z₀ + dot n A.v₁ →
      D.z₀ ≤ dot n y + j * dot n A.v₁ → D.Reach y := by
    intro j
    induction j with
    | zero => intro y h1 h2 h3; exact hband y (by simpa using h3) h2
    | succ j ih =>
      intro y h1 h2 h3
      by_cases h : D.z₀ ≤ dot n y
      · exact hband y h h2
      push_cast at h3
      refine D.reach_step A.hv₁ ⟨by rw [dot_add]; omega, by rw [dot_add]; omega⟩
        (ih (y + A.v₁) (by rw [dot_add]; omega) (by rw [dot_add]; omega)
          (by rw [dot_add]; linarith))
  have hup : ∀ j : ℕ, ∀ y, D.z₀ ≤ dot n y → dot n y < D.W →
      dot n y < D.z₀ + dot n A.v₁ + j * dot n A.v₁ → D.Reach y := by
    intro j
    induction j with
    | zero => intro y h1 _ h3; exact hband y h1 (by simpa using h3)
    | succ j ih =>
      intro y h1 h2 h3
      by_cases h : dot n y < D.z₀ + dot n A.v₁
      · exact hband y h1 h
      push_cast at h3
      have hv := A.hsymm _ A.hv₁
      refine D.reach_step hv ⟨by rw [dot_add, dot_neg]; omega, by rw [dot_add, dot_neg]; omega⟩
        (ih (y + -A.v₁) (by rw [dot_add, dot_neg]; omega) (by rw [dot_add, dot_neg]; omega)
          (by rw [dot_add, dot_neg]; linarith))
  obtain ⟨hy1, hy2⟩ := hy
  by_cases h : dot n y < D.z₀ + dot n A.v₁
  · refine hlow D.z₀.toNat y hy1 h ?_
    rw [Int.toNat_of_nonneg (by omega)]; nlinarith
  · refine hup D.W.toNat y (by omega) hy2 ?_
    rw [Int.toNat_of_nonneg (by omega)]; nlinarith

/-! ### The orbit `Γ` of the cycle -/

lemma gam_sub (i j : ℕ) : D.gam i - D.gam j = D.C.c i - D.C.c j := by
  unfold gam; abel

/-- A point of `Γ` is `c_i + pkτ` for unique `i, p`. -/
lemma InG_unique (hn : Prim n) (hk : 0 < D.k) {i j : ℕ} {p q : ℤ} (hi : i < D.C.ℓ)
    (hj : j < D.C.ℓ) (h : D.gam i + (p * D.k) • tau n m = D.gam j + (q * D.k) • tau n m) :
    i = j ∧ p = q := by
  have hij : i = j := by
    refine D.C.noncong i j hi hj (q - p) ?_
    have e1 : D.C.c i = D.gam i - D.z₀ • sig n := by unfold gam; abel
    have e2 : D.C.c j = D.gam j - D.z₀ • sig n := by unfold gam; abel
    have h' : D.gam i = D.gam j + (q * D.k) • tau n m - (p * D.k) • tau n m := by rw [← h]; abel
    rw [e1, e2, sub_mul, sub_smul, h']; abel
  subst hij
  refine ⟨rfl, ?_⟩
  have := congrArg (tc n m) (add_left_cancel h)
  rw [tc_smul, tc_smul, tc_tau hn, mul_one, mul_one] at this
  exact mul_right_cancel₀ hk.ne' this

open Classical in
/-- The index of a point of `Γ`. -/
def idx (y : Pt 2) : ℕ := if h : D.InG y then Classical.choose h else 0

open Classical in
/-- The period of a point of `Γ`. -/
def per (y : Pt 2) : ℤ := if h : D.InG y then Classical.choose (Classical.choose_spec h).2 else 0

lemma idx_spec {y : Pt 2} (h : D.InG y) :
    D.idx y < D.C.ℓ ∧ y = D.gam (D.idx y) + (D.per y * D.k) • tau n m := by
  unfold idx per
  rw [dif_pos h, dif_pos h]
  exact ⟨(Classical.choose_spec h).1, Classical.choose_spec (Classical.choose_spec h).2⟩

lemma idx_eq (hn : Prim n) (hk : 0 < D.k) {i : ℕ} {p : ℤ} (hi : i < D.C.ℓ) :
    D.idx (D.gam i + (p * D.k) • tau n m) = i ∧ D.per (D.gam i + (p * D.k) • tau n m) = p := by
  have hG : D.InG (D.gam i + (p * D.k) • tau n m) := ⟨i, hi, p, rfl⟩
  obtain ⟨h1, h2⟩ := D.idx_spec hG
  have := D.InG_unique hn hk h1 hi h2.symm
  exact ⟨this.1, this.2⟩

lemma InG_shift {y : Pt 2} (h : D.InG y) (j : ℤ) : D.InG (y + (j * D.k) • tau n m) := by
  obtain ⟨i, hi, p, rfl⟩ := h
  exact ⟨i, hi, p + j, by rw [add_assoc, ← add_smul, add_mul]⟩

lemma InG_shift_iff (y : Pt 2) (j : ℤ) : D.InG (y + (j * D.k) • tau n m) ↔ D.InG y := by
  refine ⟨fun h => ?_, fun h => D.InG_shift h j⟩
  have := D.InG_shift h (-j)
  rwa [add_assoc, ← add_smul, ← add_mul, add_neg_cancel, zero_mul, zero_smul, add_zero] at this

lemma idx_shift (hn : Prim n) (hk : 0 < D.k) {y : Pt 2} (h : D.InG y) (j : ℤ) :
    D.idx (y + (j * D.k) • tau n m) = D.idx y ∧ D.per (y + (j * D.k) • tau n m) = D.per y + j := by
  obtain ⟨h1, h2⟩ := D.idx_spec h
  have e : y + (j * D.k) • tau n m = D.gam (D.idx y) + ((D.per y + j) * D.k) • tau n m := by
    conv_lhs => rw [h2]
    rw [add_assoc, ← add_smul, add_mul]
  rw [e]
  exact D.idx_eq hn hk h1

open Classical in
/-- The sign on `Γ`: `(−1)^p` at `c_i + pkτ`. -/
def sG (y : Pt 2) : ℤ := if Even (D.per y) then 1 else -1

/-- The exponent on `Γ`: `2Mi + pℓ` at `c_i + pkτ`. -/
def LG (y : Pt 2) : ℤ := 2 * D.C.M * D.idx y + D.per y * D.C.ℓ

open Classical in
/-- The successor on `Γ`. -/
def succG (y : Pt 2) : Pt 2 :=
  if D.idx y + 1 < D.C.ℓ then D.gam (D.idx y + 1) + (D.per y * D.k) • tau n m
  else D.gam 0 + ((D.per y + 2 * D.C.M) * D.k) • tau n m

lemma sG_cases (y : Pt 2) : D.sG y = 1 ∨ D.sG y = -1 := by
  unfold sG; split_ifs <;> simp

lemma succG_props (hn : Prim n) (hk : 0 < D.k) {y : Pt 2} (h : D.InG y) :
    D.InG (D.succG y) ∧ D.succG y - y ∈ T ∧ D.sG (D.succG y) = D.sG y ∧
      D.LG (D.succG y) = D.LG y + 2 * D.C.M := by
  classical
  obtain ⟨i, hi, p, rfl⟩ := h
  have e := D.idx_eq hn hk (p := p) hi
  have hM := D.C.hM
  unfold succG sG LG
  rw [e.1, e.2]
  by_cases h1 : i + 1 < D.C.ℓ
  · simp only [if_pos h1]
    have e' := D.idx_eq hn hk (p := p) h1
    rw [e'.1, e'.2]
    refine ⟨⟨i + 1, h1, p, rfl⟩, ?_, rfl, by push_cast; ring⟩
    rw [show D.gam (i + 1) + (p * D.k) • tau n m - (D.gam i + (p * D.k) • tau n m) =
      D.gam (i + 1) - D.gam i by abel, gam_sub]
    exact D.C.step i h1
  · simp only [if_neg h1]
    have e' := D.idx_eq hn hk (p := p + 2 * D.C.M) D.C.hℓ
    rw [e'.1, e'.2]
    have hl : i = D.C.ℓ - 1 := by omega
    have hev : Even (p + 2 * D.C.M) ↔ Even p :=
      ⟨fun ⟨a, ha⟩ => ⟨a - D.C.M, by linarith⟩, fun ⟨a, ha⟩ => ⟨a + D.C.M, by linarith⟩⟩
    refine ⟨⟨0, D.C.hℓ, _, rfl⟩, ?_, by simp only [hev], ?_⟩
    · have e2 : D.gam 0 + ((p + 2 * D.C.M) * D.k) • tau n m - (D.gam i + (p * D.k) • tau n m) =
          (2 * D.C.M * D.k) • tau n m - D.C.c (D.C.ℓ - 1) := by
        rw [show (p + 2 * D.C.M) * D.k = p * D.k + 2 * D.C.M * D.k by ring, add_smul,
          show D.gam 0 + ((p * D.k) • tau n m + (2 * D.C.M * D.k) • tau n m) -
            (D.gam i + (p * D.k) • tau n m) = (D.gam 0 - D.gam i) + (2 * D.C.M * D.k) • tau n m by
            abel, gam_sub, D.C.c0, hl]
        abel
      rw [e2]; exact D.C.close
    · have hl' : (i : ℤ) = D.C.ℓ - 1 := by omega
      rw [hl']; push_cast; ring

lemma G_shift (hn : Prim n) (hk : 0 < D.k) {y : Pt 2} (h : D.InG y) :
    D.succG (y + D.k • tau n m) = D.succG y + D.k • tau n m ∧
      D.sG (y + D.k • tau n m) = - D.sG y ∧ D.LG (y + D.k • tau n m) = D.LG y + D.C.ℓ := by
  classical
  have e := D.idx_shift hn hk h 1
  rw [one_mul] at e
  unfold succG sG LG
  rw [e.1, e.2]
  refine ⟨?_, ?_, by ring⟩
  · split_ifs
    · rw [show (D.per y + 1) * D.k = D.per y * D.k + D.k by ring, add_smul]; abel
    · rw [show (D.per y + 1 + 2 * D.C.M) * D.k = (D.per y + 2 * D.C.M) * D.k + D.k by ring,
        add_smul]; abel
  · simp only [Int.even_add_one]
    split_ifs <;> simp

/-- `Γ` lies in the strip. -/
lemma InG_InS (hn : Prim n) (hz : 0 ≤ D.z₀) (hW : D.z₀ + D.Hc < D.W) {y : Pt 2} (h : D.InG y) :
    D.InS y := by
  obtain ⟨i, hi, p, rfl⟩ := h
  have := D.C.layer i hi
  unfold InS gam
  rw [dot_add, dot_add, dot_smul, dot_smul, dot_sig hn, dot_tau]
  constructor <;> linarith

/-- The error in the linear growth of the exponent on `Γ`. -/
def KG (m : Pt 2) : ℤ :=
  ∑ i ∈ Finset.range D.C.ℓ, |2 * D.C.M * i * D.k * dot m (tau n m) - D.C.ℓ * dot m (D.gam i)|

/-- Linear growth of the exponent on `Γ`. -/
lemma LG_lin (hn : Prim n) (hk : 0 < D.k) {y : Pt 2} (h : D.InG y) :
    |D.k * dot m (tau n m) * D.LG y - D.C.ℓ * dot m y| ≤ D.KG m := by
  obtain ⟨i, hi, p, rfl⟩ := h
  have e := D.idx_eq hn hk (p := p) hi
  unfold LG
  rw [e.1, e.2, dot_add, dot_smul]
  have : D.k * dot m (tau n m) * (2 * D.C.M * i + p * D.C.ℓ) -
      D.C.ℓ * (dot m (D.gam i) + p * D.k * dot m (tau n m)) =
      2 * D.C.M * i * D.k * dot m (tau n m) - D.C.ℓ * dot m (D.gam i) := by ring
  rw [this]
  exact Finset.single_le_sum (f := fun i : ℕ =>
    |2 * D.C.M * i * D.k * dot m (tau n m) - D.C.ℓ * dot m (D.gam i)|)
    (fun _ _ => abs_nonneg _) (Finset.mem_range.2 hi)

/-! ### Distance to `Γ`, parents, signs and exponents -/

open Classical in
/-- The distance to `Γ` inside the strip. -/
def dist (y : Pt 2) : ℕ := if h : D.Reach y then Nat.find h else 0

lemma dist_spec {y : Pt 2} (h : D.Reach y) :
    D.RW (D.dist y) y ∧ ∀ d < D.dist y, ¬ D.RW d y := by
  classical
  unfold dist
  rw [dif_pos h]
  exact ⟨Nat.find_spec h, fun d hd => Nat.find_min h hd⟩

lemma dist_le {y : Pt 2} {d : ℕ} (h : D.RW d y) : D.dist y ≤ d := by
  classical
  unfold dist
  rw [dif_pos ⟨d, h⟩]
  exact Nat.find_min' _ h

lemma dist_zero_iff {y : Pt 2} (h : D.Reach y) : D.dist y = 0 ↔ D.InG y := by
  constructor
  · intro h0; have := (D.dist_spec h).1; rw [h0] at this; exact this
  · intro hG; exact Nat.le_zero.1 (D.dist_le (d := 0) hG)

/-- Off `Γ`, some neighbour in the strip is one step closer. -/
lemma dist_step {y : Pt 2} (h : D.Reach y) (hG : ¬ D.InG y) :
    ∃ v ∈ T, D.InS (y + v) ∧ D.dist (y + v) + 1 = D.dist y := by
  obtain ⟨h1, h2⟩ := D.dist_spec h
  obtain ⟨d, hd⟩ : ∃ d, D.dist y = d + 1 :=
    Nat.exists_eq_succ_of_ne_zero (fun h0 => hG ((D.dist_zero_iff h).1 h0))
  rw [hd] at h1 ⊢
  rcases D.RW_succ.1 h1 with h1 | ⟨v, hv, hs, hr⟩
  · exact absurd h1 (h2 d (by omega))
  · refine ⟨v, hv, hs, ?_⟩
    have a := D.dist_le hr
    have b : d ≤ D.dist (y + v) := by
      by_contra hlt
      have h3 := (D.dist_spec ⟨d, hr⟩).1
      have h4 := D.dist_le (D.RW_succ.2 (Or.inr ⟨v, hv, hs, h3⟩))
      omega
    omega

/-- The steps to a closer neighbour. -/
def pvP (y v : Pt 2) : Prop := v ∈ T ∧ D.InS (y + v) ∧ D.dist (y + v) + 1 = D.dist y

open Classical in
/-- The step to the parent off `Γ`. -/
def pv (y : Pt 2) : Pt 2 := if h : ∃ v, D.pvP y v then Classical.choose h else 0

open Classical in
/-- The parent: the successor on `Γ`, a closer neighbour off `Γ`. -/
def par (y : Pt 2) : Pt 2 := if D.InG y then D.succG y else y + D.pv y

/-- The end of the parent chain, on `Γ`. -/
def root (y : Pt 2) : Pt 2 := D.par^[D.dist y] y

/-- The sign. -/
def sF (y : Pt 2) : ℤ := D.sG (D.root y)

/-- The exponent. -/
def LF (y : Pt 2) : ℤ := D.LG (D.root y) - D.dist y

lemma pv_spec {y : Pt 2} (h : D.Reach y) (hG : ¬ D.InG y) : D.pvP y (D.pv y) := by
  classical
  have hex : ∃ v, D.pvP y v := by
    obtain ⟨v, hv, hs, hd⟩ := D.dist_step h hG; exact ⟨v, hv, hs, hd⟩
  unfold pv
  rw [dif_pos hex]
  exact Classical.choose_spec hex

lemma par_off {y : Pt 2} (hG : ¬ D.InG y) : D.par y = y + D.pv y := by
  classical
  unfold par; rw [if_neg hG]

lemma par_on {y : Pt 2} (hG : D.InG y) : D.par y = D.succG y := by
  classical
  unfold par; rw [if_pos hG]

lemma root_on {y : Pt 2} (hG : D.InG y) : D.root y = y := by
  unfold root
  rw [(D.dist_zero_iff ⟨0, hG⟩).2 hG]
  rfl

lemma root_off {y : Pt 2} (h : D.Reach y) (hG : ¬ D.InG y) :
    D.root (D.par y) = D.root y ∧ D.dist (D.par y) + 1 = D.dist y := by
  have hp := (D.pv_spec h hG).2.2
  rw [← D.par_off hG] at hp
  refine ⟨?_, hp⟩
  unfold root
  rw [← hp, Function.iterate_succ_apply]

/-- **The parent rule.** -/
lemma Conn.par_props (A : D.Conn) (hk : 0 < D.k) (hz : 0 ≤ D.z₀) (hWc : D.z₀ + D.Hc < D.W)
    {y : Pt 2} (hy : D.InS y) :
    D.par y - y ∈ T ∧ D.InS (D.par y) ∧ D.sF (D.par y) = D.sF y ∧ D.LF y < D.LF (D.par y) := by
  have hR := A.reach_all hy
  by_cases hG : D.InG y
  · obtain ⟨g1, g2, g3, g4⟩ := D.succG_props A.hn hk hG
    rw [D.par_on hG]
    refine ⟨g2, D.InG_InS A.hn hz hWc g1, ?_, ?_⟩
    · unfold sF; rw [D.root_on g1, D.root_on hG, g3]
    · unfold LF
      rw [D.root_on g1, D.root_on hG, (D.dist_zero_iff ⟨0, g1⟩).2 g1, (D.dist_zero_iff hR).2 hG, g4]
      have := D.C.hM
      push_cast; linarith
  · obtain ⟨p1, p2, -⟩ := D.pv_spec hR hG
    obtain ⟨r1, r2⟩ := D.root_off hR hG
    refine ⟨by rw [D.par_off hG, add_sub_cancel_left]; exact p1, by rw [D.par_off hG]; exact p2,
      by unfold sF; rw [r1], ?_⟩
    unfold LF; rw [r1]; omega

/-- The parent chain ends on `Γ`, after `dist` steps of length at most `Cm` for `m`. -/
lemma Conn.root_props (A : D.Conn) (hk : 0 < D.k) (hz : 0 ≤ D.z₀) (hWc : D.z₀ + D.Hc < D.W)
    (m' : Pt 2) : ∀ N : ℕ, ∀ y, D.InS y → D.dist y = N →
      D.InG (D.root y) ∧ |dot m' (D.root y - y)| ≤ N * ∑ v ∈ T, |dot m' v| := by
  intro N
  induction N with
  | zero =>
    intro y hy h0
    have hG := (D.dist_zero_iff (A.reach_all hy)).1 h0
    rw [D.root_on hG, sub_self, dot_zero]
    exact ⟨hG, by simp⟩
  | succ N ih =>
    intro y hy hN
    have hR := A.reach_all hy
    have hG : ¬ D.InG y := fun hG => by rw [(D.dist_zero_iff hR).2 hG] at hN; omega
    obtain ⟨r1, r2⟩ := D.root_off hR hG
    obtain ⟨p1, p2, -, -⟩ := A.par_props hk hz hWc hy
    obtain ⟨i1, i2⟩ := ih (D.par y) p2 (by omega)
    rw [← r1]
    refine ⟨i1, ?_⟩
    have e : D.root (D.par y) - y = (D.root (D.par y) - D.par y) + (D.par y - y) := by abel
    rw [e, dot_add]
    have h3 : |dot m' (D.par y - y)| ≤ ∑ v ∈ T, |dot m' v| :=
      Finset.single_le_sum (f := fun v => |dot m' v|) (fun _ _ => abs_nonneg _) p1
    calc |dot m' (D.root (D.par y) - D.par y) + dot m' (D.par y - y)|
        ≤ |dot m' (D.root (D.par y) - D.par y)| + |dot m' (D.par y - y)| := abs_add_le _ _
      _ ≤ N * ∑ v ∈ T, |dot m' v| + ∑ v ∈ T, |dot m' v| := add_le_add i2 h3
      _ = ((N + 1 : ℕ) : ℤ) * ∑ v ∈ T, |dot m' v| := by push_cast; ring

/-! ### Translation by `kτ` -/

lemma InS_shift (y : Pt 2) (j : ℤ) : D.InS (y + j • tau n m) ↔ D.InS y := by
  unfold InS; rw [dot_add, dot_smul, dot_tau, mul_zero, add_zero]

lemma RW_shift (j : ℤ) : ∀ (d : ℕ) (y : Pt 2), D.RW d (y + (j * D.k) • tau n m) ↔ D.RW d y := by
  intro d
  induction d with
  | zero => intro y; exact D.InG_shift_iff y j
  | succ d ih =>
    intro y
    rw [D.RW_succ, D.RW_succ, ih]
    constructor <;> rintro (h | ⟨v, hv, hs, hr⟩)
    · exact Or.inl h
    · rw [add_right_comm, D.InS_shift] at hs
      rw [add_right_comm, ih] at hr
      exact Or.inr ⟨v, hv, hs, hr⟩
    · exact Or.inl h
    · refine Or.inr ⟨v, hv, ?_, ?_⟩
      · rw [add_right_comm, D.InS_shift]; exact hs
      · rw [add_right_comm, ih]; exact hr

lemma dist_shift (j : ℤ) (y : Pt 2) : D.dist (y + (j * D.k) • tau n m) = D.dist y := by
  classical
  unfold dist
  by_cases h : D.Reach y
  · have h' : D.Reach (y + (j * D.k) • tau n m) := by
      obtain ⟨d, hd⟩ := h; exact ⟨d, (D.RW_shift j d y).2 hd⟩
    rw [dif_pos h, dif_pos h']
    exact Nat.find_congr' (fun {d} => D.RW_shift j d y)
  · have h' : ¬ D.Reach (y + (j * D.k) • tau n m) := by
      rintro ⟨d, hd⟩; exact h ⟨d, (D.RW_shift j d y).1 hd⟩
    rw [dif_neg h, dif_neg h']

lemma pv_shift (y : Pt 2) : D.pv (y + D.k • tau n m) = D.pv y := by
  classical
  have e : D.pvP (y + D.k • tau n m) = D.pvP y := by
    funext v
    unfold pvP
    have h1 := D.dist_shift 1 (y + v)
    have h2 := D.dist_shift 1 y
    rw [one_mul] at h1 h2
    rw [add_right_comm, D.InS_shift, h1, h2]
  unfold pv
  rw [e]

lemma par_shift (hn : Prim n) (hk : 0 < D.k) (y : Pt 2) :
    D.par (y + D.k • tau n m) = D.par y + D.k • tau n m := by
  have hGs := D.InG_shift_iff y 1
  rw [one_mul] at hGs
  by_cases hG : D.InG y
  · rw [D.par_on hG, D.par_on (hGs.2 hG), (D.G_shift hn hk hG).1]
  · rw [D.par_off hG, D.par_off (fun h => hG (hGs.1 h)), D.pv_shift]; abel

lemma iterate_shift (hn : Prim n) (hk : 0 < D.k) :
    ∀ (j : ℕ) (y : Pt 2), D.par^[j] (y + D.k • tau n m) = D.par^[j] y + D.k • tau n m := by
  intro j
  induction j with
  | zero => intro y; rfl
  | succ j ih => intro y; rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      D.par_shift hn hk, ih]

lemma root_shift (hn : Prim n) (hk : 0 < D.k) (y : Pt 2) :
    D.root (y + D.k • tau n m) = D.root y + D.k • tau n m := by
  unfold root
  have h := D.dist_shift 1 y
  rw [one_mul] at h
  rw [h, D.iterate_shift hn hk]

/-- **The sign is anti-periodic.** -/
lemma Conn.sF_shift (A : D.Conn) (hk : 0 < D.k) (hz : 0 ≤ D.z₀) (hWc : D.z₀ + D.Hc < D.W)
    {y : Pt 2} (hy : D.InS y) : D.sF (y + D.k • tau n m) = - D.sF y := by
  unfold sF
  rw [D.root_shift A.hn hk]
  exact (D.G_shift A.hn hk (A.root_props hk hz hWc 0 _ y hy rfl).1).2.1

/-- **The distance is bounded on the strip.** -/
lemma dist_bound (hn : Prim n) (hk : 0 < D.k) : ∃ Dm : ℕ, ∀ y, D.InS y → D.dist y ≤ Dm := by
  classical
  let R := ((Finset.Ico 0 D.W) ×ˢ (Finset.Ico 0 D.k)).image
    (fun zr : ℤ × ℤ => zr.1 • sig n + zr.2 • tau n m)
  refine ⟨R.sup D.dist, fun y hy => ?_⟩
  set t := tc n m y
  have e : y = (dot n y • sig n + (t % D.k) • tau n m) + ((t / D.k) * D.k) • tau n m := by
    conv_lhs => rw [decomp hn m y]
    rw [add_assoc, ← add_smul]
    congr 2
    have := Int.emod_add_mul_ediv t D.k
    linarith [mul_comm (t / D.k) D.k]
  rw [e, D.dist_shift]
  apply Finset.le_sup
  refine Finset.mem_image.2 ⟨(dot n y, t % D.k), ?_, rfl⟩
  simp only [Finset.mem_product, Finset.mem_Ico]
  exact ⟨⟨hy.1, hy.2⟩, Int.emod_nonneg _ hk.ne', Int.emod_lt_of_pos _ hk⟩

/-- **Linear growth of the exponent** on the strip. -/
lemma Conn.LF_lin (A : D.Conn) (hk : 0 < D.k) (hz : 0 ≤ D.z₀) (hWc : D.z₀ + D.Hc < D.W)
    {Dm : ℕ} (hDm : ∀ y, D.InS y → D.dist y ≤ Dm) {y : Pt 2} (hy : D.InS y) :
    |D.k * dot m (tau n m) * D.LF y - D.C.ℓ * dot m y| ≤
      D.KG m + |D.k * dot m (tau n m)| * Dm + D.C.ℓ * (Dm * ∑ v ∈ T, |dot m v|) := by
  obtain ⟨hG, hr⟩ := A.root_props hk hz hWc m _ y hy rfl
  have h1 := D.LG_lin (m := m) A.hn hk hG
  have hd := hDm y hy
  have hCm : 0 ≤ ∑ v ∈ T, |dot m v| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hd' : (D.dist y : ℤ) ≤ Dm := by exact_mod_cast hd
  have e : D.k * dot m (tau n m) * D.LF y - D.C.ℓ * dot m y =
      (D.k * dot m (tau n m) * D.LG (D.root y) - D.C.ℓ * dot m (D.root y)) -
        D.k * dot m (tau n m) * D.dist y + D.C.ℓ * dot m (D.root y - y) := by
    unfold LF; rw [dot_sub]; ring
  rw [e]
  have hl : (0 : ℤ) ≤ D.C.ℓ := Nat.cast_nonneg _
  have a1 : |D.k * dot m (tau n m) * (D.dist y : ℤ)| ≤ |D.k * dot m (tau n m)| * Dm := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (D.dist y : ℤ))]
    exact mul_le_mul_of_nonneg_left hd' (abs_nonneg _)
  have a2 : |(D.C.ℓ : ℤ) * dot m (D.root y - y)| ≤ D.C.ℓ * (Dm * ∑ v ∈ T, |dot m v|) := by
    rw [abs_mul, abs_of_nonneg hl]
    exact mul_le_mul_of_nonneg_left (le_trans hr (mul_le_mul_of_nonneg_right hd' hCm)) hl
  have b1 := abs_add_le ((D.k * dot m (tau n m) * D.LG (D.root y) - D.C.ℓ * dot m (D.root y)) -
    D.k * dot m (tau n m) * (D.dist y : ℤ)) ((D.C.ℓ : ℤ) * dot m (D.root y - y))
  have b2 := abs_sub (D.k * dot m (tau n m) * D.LG (D.root y) - D.C.ℓ * dot m (D.root y))
    (D.k * dot m (tau n m) * (D.dist y : ℤ))
  linarith

end Fill

/-- Every point is a sum of steps of a symmetric generating set. -/
lemma exists_word {T : Finset (Pt 2)} (hgen : AddSubgroup.closure (T : Set (Pt 2)) = ⊤)
    (hsymm : ∀ v ∈ T, -v ∈ T) (x : Pt 2) : ∃ ω : List (Pt 2), (∀ v ∈ ω, v ∈ T) ∧ ω.sum = x := by
  have hx : x ∈ AddSubgroup.closure (T : Set (Pt 2)) := by rw [hgen]; exact AddSubgroup.mem_top x
  induction hx using AddSubgroup.closure_induction with
  | mem v hv => exact ⟨[v], by simpa using hv, by simp⟩
  | zero => exact ⟨[], by simp, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨ω₁, h₁, e₁⟩ := ha
    obtain ⟨ω₂, h₂, e₂⟩ := hb
    exact ⟨ω₁ ++ ω₂, fun v hv => by
      rcases List.mem_append.1 hv with h | h
      · exact h₁ v h
      · exact h₂ v h, by rw [List.sum_append, e₁, e₂]⟩
  | neg a _ ha =>
    obtain ⟨ω, h, e⟩ := ha
    refine ⟨ω.map Neg.neg, fun v hv => ?_, ?_⟩
    · rw [List.mem_map] at hv
      obtain ⟨u, hu, rfl⟩ := hv
      exact hsymm u (h u hu)
    · rw [← e]
      clear h e
      induction ω with
      | nil => simp
      | cons a ω ih => rw [List.map_cons, List.sum_cons, List.sum_cons, ih, neg_add]

end StripAux

end StationaryHarmonic.Lattice.NonplanarAux
