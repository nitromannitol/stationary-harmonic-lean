import StationaryHarmonic.Lattice.Nonplanar.Embed

/-!
# Formalization, second extension: two good face normals

For a covector `n`,
`Top(n)` is the set of steps where `n · v` is largest. `n` is **obstructed** when the largest value
is `1`, attained at exactly two steps `u, w` with `w − u` primitive, and every step with `n · v = 0`
is an odd multiple of `w − u` (the square and triangular normals are obstructed). `n` is **good**
when its largest value is attained at two distinct steps and `n` is not obstructed.

| Lean | Statement |
| --- | --- |
| `Obstr`, `Good` | obstructed and working face normals |
| `HullAux.two_faces` | "a centrally symmetric polygon has two pairs of non-parallel edges" |
| `HullAux.hexagon` | the obstructed case: the hexagon normals `(1, d_r − 1)`, `(−1, d_r)` |
| `classify` | two independent good normals, unless `T` is of planar type |
-/

noncomputable section

open Finset

namespace StationaryHarmonic.Lattice.NonplanarAux

namespace HullAux

/-- `n` is a face normal: its maximum on `T` is attained at two distinct steps. -/
def FN (T : Finset (Pt 2)) (n : Pt 2) : Prop :=
  ∃ u w : Pt 2, u ∈ T ∧ w ∈ T ∧ u ≠ w ∧ dot n u = dot n w ∧ ∀ v ∈ T, dot n v ≤ dot n u

lemma prim_of_dot_one {m v : Pt 2} (h : dot m v = 1) : Prim m := by
  unfold Prim
  have h1 : ((Int.gcd (m 0) (m 1) : ℕ) : ℤ) ∣ dot m v := by
    unfold dot
    exact dvd_add (dvd_mul_of_dvd_left (Int.gcd_dvd_left _ _) _)
      (dvd_mul_of_dvd_left (Int.gcd_dvd_right _ _) _)
  rw [h] at h1
  have := Int.eq_one_of_dvd_one (by positivity) h1
  exact_mod_cast this

/-- Dividing a nonzero covector by the gcd of its coordinates. -/
lemma normalize {m : Pt 2} (hm : m ≠ 0) :
    ∃ (c : ℤ) (m' : Pt 2), 0 < c ∧ Prim m' ∧ m = c • m' := by
  have hpos : 0 < Int.gcd (m 0) (m 1) := by
    rw [Int.gcd_pos_iff]
    by_contra h
    simp only [ne_eq, not_or, not_not] at h
    exact hm (pt2_ext (by simp [h.1]) (by simp [h.2]))
  obtain ⟨a, b, hab, ha, hb⟩ := Int.exists_gcd_one hpos
  refine ⟨Int.gcd (m 0) (m 1), ![a, b], by exact_mod_cast hpos, ?_, ?_⟩
  · unfold Prim; simpa using hab
  · refine pt2_ext ?_ ?_
    · show m 0 = (Int.gcd (m 0) (m 1) : ℤ) * a
      exact ha.trans (mul_comm _ _)
    · show m 1 = (Int.gcd (m 0) (m 1) : ℤ) * b
      exact hb.trans (mul_comm _ _)

lemma FN_of_smul {T : Finset (Pt 2)} {c : ℤ} {m : Pt 2} (hc : 0 < c) (h : FN T (c • m)) :
    FN T m := by
  obtain ⟨u, w, hu, hw, hne, heq, hmax⟩ := h
  simp only [dot_smul_left] at heq hmax
  exact ⟨u, w, hu, hw, hne, mul_left_cancel₀ hc.ne' heq,
    fun v hv => le_of_mul_le_mul_left (hmax v hv) hc⟩

lemma det2_smul_smul (c c' : ℤ) (a b : Pt 2) : det2 (c • a) (c' • b) = c * c' * det2 a b := by
  simp only [det2, Pi.smul_apply, smul_eq_mul]; ring

/-- `n ↦ n · x` as an additive map. -/
def dotHom (m : Pt 2) : Pt 2 →+ ℤ where
  toFun := dot m
  map_zero' := dot_zero m
  map_add' := dot_add m

/-- A generating set is not contained in a line through `0`. -/
lemma not_line {T : Finset (Pt 2)} (hgen : AddSubgroup.closure (T : Set (Pt 2)) = ⊤) {m : Pt 2}
    (hm : m ≠ 0) : ∃ v ∈ T, dot m v ≠ 0 := by
  by_contra h
  simp only [ne_eq, not_exists, not_and, not_not] at h
  have hle : AddSubgroup.closure (T : Set (Pt 2)) ≤ (dotHom m).ker :=
    (AddSubgroup.closure_le _).2 fun v hv => (AddMonoidHom.mem_ker).2 (h v hv)
  rw [hgen] at hle
  have h0 := (AddMonoidHom.mem_ker).1 (hle (AddSubgroup.mem_top ![1, 0]))
  have h1 := (AddMonoidHom.mem_ker).1 (hle (AddSubgroup.mem_top ![0, 1]))
  simp only [dotHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, dot] at h0 h1
  apply hm
  exact pt2_ext (by simpa using h0) (by simpa using h1)

lemma slope_le {a b c d : ℤ} (hb : 0 < b) (hd : 0 < d) (h : (a : ℚ) / b ≤ (c : ℚ) / d) :
    a * d ≤ c * b := by
  rw [div_le_div_iff₀ (by exact_mod_cast hb) (by exact_mod_cast hd)] at h
  exact_mod_cast h

lemma ne_zero_of_coord {m : Pt 2} (h : m 1 ≠ 0) : m ≠ 0 := fun e => h (by rw [e]; rfl)

/-- The lexicographic maximum `u` of `T` and the steps `R` left of it. -/
lemma lex_max {T : Finset (Pt 2)} (hgen : AddSubgroup.closure (T : Set (Pt 2)) = ⊤)
    (hsymm : ∀ v ∈ T, -v ∈ T) :
    ∃ u ∈ T, (∀ v ∈ T, v 0 < u 0 ∨ (v 0 = u 0 ∧ v 1 ≤ u 1)) ∧ ∃ v ∈ T, v 0 < u 0 := by
  have h10 : (![1, 0] : Pt 2) ≠ 0 := fun h => by simpa using congrFun h 0
  obtain ⟨v₀, hv₀, -⟩ := not_line hgen h10
  obtain ⟨u, hu, hmax⟩ := T.exists_max_image (fun v => toLex (v 0, v 1)) ⟨v₀, hv₀⟩
  have hlex : ∀ v ∈ T, v 0 < u 0 ∨ (v 0 = u 0 ∧ v 1 ≤ u 1) := fun v hv =>
    Prod.Lex.toLex_le_toLex.1 (hmax v hv)
  refine ⟨u, hu, hlex, ?_⟩
  by_contra hne
  simp only [not_exists, not_and, not_lt] at hne
  have hall : ∀ v ∈ T, v 0 = u 0 := fun v hv => by
    rcases hlex v hv with h | h
    · exact absurd h (not_lt.2 (hne v hv))
    · exact h.1
  have hu0 : u 0 = 0 := by
    have := hall (-u) (hsymm u hu); simp only [Pi.neg_apply] at this; linarith
  obtain ⟨v, hv, hv'⟩ := not_line hgen h10
  apply hv'
  simp [dot, hall v hv, hu0]

/-- **Two independent face normals**, at the lexicographic maximum `u` of `T`: the steps of
largest and smallest slope `(v₁ − u₁)/(u₀ − v₀)` among the steps left of `u`, or the vertical
normal if a second step lies above `u`. -/
lemma two_faces {T : Finset (Pt 2)} (hgen : AddSubgroup.closure (T : Set (Pt 2)) = ⊤)
    (hsymm : ∀ v ∈ T, -v ∈ T) : ∃ n₁ n₂ : Pt 2, det2 n₁ n₂ ≠ 0 ∧ FN T n₁ ∧ FN T n₂ := by
  classical
  obtain ⟨u, hu, hlex, hRne⟩ := lex_max hgen hsymm
  set R := T.filter (fun v => v 0 < u 0) with hR
  have hRne' : R.Nonempty := by
    obtain ⟨v, hv, h⟩ := hRne; exact ⟨v, by simp [hR, hv, h]⟩
  have memR : ∀ {v}, v ∈ R ↔ v ∈ T ∧ v 0 < u 0 := by intro v; simp [hR]
  let sl : Pt 2 → ℚ := fun v => ((v 1 - u 1 : ℤ) : ℚ) / ((u 0 - v 0 : ℤ) : ℚ)
  obtain ⟨w, hwR, hwmax⟩ := R.exists_max_image sl hRne'
  obtain ⟨hwT, hw0⟩ := memR.1 hwR
  have hmaxw : ∀ v ∈ T, v 0 < u 0 → (v 1 - u 1) * (u 0 - w 0) ≤ (w 1 - u 1) * (u 0 - v 0) :=
    fun v hv h => slope_le (by linarith) (by linarith) (hwmax v (memR.2 ⟨hv, h⟩))
  set n₁ : Pt 2 := ![w 1 - u 1, u 0 - w 0] with hn₁
  have dn₁ : ∀ v, dot n₁ v = (w 1 - u 1) * v 0 + (u 0 - w 0) * v 1 := fun v => by simp [hn₁, dot]
  have hFN₁ : FN T n₁ := by
    refine ⟨u, w, hu, hwT, fun h => by rw [h] at hw0; exact lt_irrefl _ hw0,
      by rw [dn₁, dn₁]; ring, fun v hv => ?_⟩
    rw [dn₁, dn₁]
    rcases hlex v hv with h | ⟨h0, h1⟩
    · have := hmaxw v hv h; nlinarith
    · rw [h0]; nlinarith
  by_cases hA : ∃ w' ∈ T, w' ≠ u ∧ w' 0 = u 0
  · obtain ⟨w', hw'T, hw'u, hw'0⟩ := hA
    refine ⟨n₁, ![1, 0], ?_, hFN₁, ?_⟩
    · simp only [det2, hn₁]; simp; omega
    · refine ⟨u, w', hu, hw'T, Ne.symm hw'u, by simp [dot, hw'0], fun v hv => ?_⟩
      simp only [dot]; simp
      rcases hlex v hv with h | h <;> omega
  · simp only [not_exists, not_and] at hA
    have hRall : ∀ v ∈ T, v ≠ u → v 0 < u 0 := fun v hv hvu => by
      rcases hlex v hv with h | h
      · exact h
      · exact absurd h.1 (hA v hv hvu)
    obtain ⟨w', hw'R, hw'min⟩ := R.exists_min_image sl hRne'
    obtain ⟨hw'T, hw'0⟩ := memR.1 hw'R
    have hminw : ∀ v ∈ T, v 0 < u 0 → (w' 1 - u 1) * (u 0 - v 0) ≤ (v 1 - u 1) * (u 0 - w' 0) :=
      fun v hv h => slope_le (by linarith) (by linarith) (hw'min v (memR.2 ⟨hv, h⟩))
    set n₂ : Pt 2 := ![u 1 - w' 1, w' 0 - u 0] with hn₂
    have dn₂ : ∀ v, dot n₂ v = (u 1 - w' 1) * v 0 + (w' 0 - u 0) * v 1 := fun v => by
      simp [hn₂, dot]
    have hFN₂ : FN T n₂ := by
      refine ⟨u, w', hu, hw'T, fun h => by rw [h] at hw'0; exact lt_irrefl _ hw'0,
        by rw [dn₂, dn₂]; ring, fun v hv => ?_⟩
      by_cases hvu : v = u
      · rw [hvu]
      · rw [dn₂, dn₂]; have := hminw v hv (hRall v hv hvu); nlinarith
    refine ⟨n₁, n₂, ?_, hFN₁, hFN₂⟩
    intro hdet
    have hdet' : (w 1 - u 1) * (u 0 - w' 0) = (u 0 - w 0) * (w' 1 - u 1) := by
      simp only [det2, hn₁, hn₂] at hdet; simp at hdet; linarith
    -- then `n₁` is constant on `T`
    have hconst : ∀ v ∈ T, dot n₁ v = dot n₁ u := by
      intro v hv
      by_cases hvu : v = u
      · rw [hvu]
      have hv0 := hRall v hv hvu
      have h1 := hmaxw v hv hv0
      have h2 := hminw v hv hv0
      have h3 : (u 0 - w 0) * ((w' 1 - u 1) * (u 0 - v 0)) ≤
          (u 0 - w 0) * ((v 1 - u 1) * (u 0 - w' 0)) := mul_le_mul_of_nonneg_left h2 (by linarith)
      have h4 : (w 1 - u 1) * (u 0 - w' 0) * (u 0 - v 0) =
          (u 0 - w 0) * (w' 1 - u 1) * (u 0 - v 0) := by rw [hdet']
      have h5 : (u 0 - w' 0) * ((w 1 - u 1) * (u 0 - v 0)) ≤
          (u 0 - w' 0) * ((v 1 - u 1) * (u 0 - w 0)) := by linarith
      have h6 := le_of_mul_le_mul_left h5 (by linarith)
      rw [dn₁, dn₁]; linarith
    have hu0 : dot n₁ u = 0 := by
      have := hconst (-u) (hsymm u hu); rw [dot_neg] at this; linarith
    obtain ⟨v, hv, hv'⟩ := not_line hgen (ne_zero_of_coord (m := n₁) (by simp [hn₁]; omega))
    exact hv' (by rw [hconst v hv, hu0])

end HullAux

/-- `n` is obstructed for the step set `T`. -/
def Obstr (T : Finset (Pt 2)) (n : Pt 2) : Prop :=
  ∃ u w : Pt 2, u ∈ T ∧ w ∈ T ∧ w ≠ u ∧ dot n u = 1 ∧ dot n w = 1 ∧
    (∀ v ∈ T, dot n v ≤ 1) ∧ (∀ v ∈ T, dot n v = 1 → v = u ∨ v = w) ∧ Prim (w - u) ∧
    ∀ v ∈ T, dot n v = 0 → ∃ d : ℤ, Odd d ∧ v = d • (w - u)

/-- `n` is a good face normal: the largest value of `n · v` on `T` is attained at two distinct
steps, and `n` is not obstructed. -/
def Good (T : Finset (Pt 2)) (n : Pt 2) : Prop :=
  (∃ u w : Pt 2, u ∈ T ∧ w ∈ T ∧ u ≠ w ∧ dot n u = dot n w ∧ ∀ v ∈ T, dot n v ≤ dot n u) ∧
    ¬ Obstr T n

namespace HullAux

open EmbedAux in
/-- **An obstructed normal**: in the basis `u, e = w − u`, the
steps are `±u, ±(u + e)` and odd multiples `de`. If `d = ±1` only, `T` is triangular, hence
planar; otherwise, with `d_r = max d ≥ 3`, the hexagon normals `n₁ · v = (d_r − 1)(n · v) + β(v)`
and `n₂ · v = d_r (n · v) − β(v)` (`β` the `e`-coordinate) are good and independent. -/
lemma hexagon {S : Finset (Pt 2)} (hnp : ¬ Planar (cayleyGraph S)) {n : Pt 2}
    (ho : Obstr (cayleySteps S) n) :
    ∃ n₁ n₂ : Pt 2, Prim n₁ ∧ Prim n₂ ∧ det2 n₁ n₂ ≠ 0 ∧ Good (cayleySteps S) n₁ ∧
      Good (cayleySteps S) n₂ := by
  classical
  set T := cayleySteps S with hTdef
  have hsymm : ∀ v ∈ T, -v ∈ T := fun v hv => neg_mem_cayleySteps hv
  obtain ⟨u, w, hu, hw, hwu, hnu, hnw, hmax, htop, hprim, hodd⟩ := ho
  set e := w - u with he
  have hne : dot n e = 0 := by rw [he, dot_sub, hnu, hnw, sub_self]
  have hnu' : n 0 * u 0 + n 1 * u 1 = 1 := by simpa [dot] using hnu
  have hne' : n 0 * e 0 + n 1 * e 1 = 0 := by simpa [dot] using hne
  set D := det2 u e with hDdef
  have hD0 : e 1 = D * n 0 := by
    simp only [hDdef, det2]; linear_combination (-(e 1)) * hnu' + u 1 * hne'
  have hD1 : e 0 = D * (-n 1) := by
    simp only [hDdef, det2]; linear_combination (-(e 0)) * hnu' + u 0 * hne'
  have hD : D = 1 ∨ D = -1 := by
    have h1 : D ∣ ((Int.gcd (e 0) (e 1) : ℕ) : ℤ) := Int.dvd_coe_gcd ⟨_, hD1⟩ ⟨_, hD0⟩
    rw [show Int.gcd (e 0) (e 1) = 1 from hprim, Nat.cast_one] at h1
    exact Int.isUnit_iff.1 (isUnit_of_dvd_one h1)
  have hDD : D * D = 1 := by rcases hD with h | h <;> rw [h] <;> norm_num
  have hDw : det2 u w = D := by
    rw [hDdef, he, det2_sub_right, det2_self, sub_zero]
  -- the levels
  have hlev : ∀ v ∈ T, dot n v = 1 ∨ dot n v = 0 ∨ dot n v = -1 := fun v hv => by
    have h1 := hmax v hv
    have h2 := hmax (-v) (hsymm v hv)
    rw [dot_neg] at h2
    omega
  by_cases hpl : ∀ v ∈ T, dot n v = 0 → v = e ∨ v = -e
  · exfalso
    apply hnp
    refine planar_of_tri S u w (by rw [hDw]; exact hD) fun v hv => ?_
    rcases hlev v hv with h | h | h
    · rcases htop v hv h with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
    · rcases hpl v hv h with rfl | rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by rw [he, neg_sub])))))
    · have h' : dot n (-v) = 1 := by rw [dot_neg, h]; rfl
      rcases htop (-v) (hsymm v hv) h' with h'' | h''
      · exact Or.inr (Or.inl (by rw [← h'', neg_neg]))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [← h'', neg_neg]))))
  -- a long horizontal step
  simp only [not_forall, not_or] at hpl
  obtain ⟨v₀, hv₀, hnv₀, hv₀e, hv₀e'⟩ := hpl
  obtain ⟨d₀, hd₀, rfl⟩ := hodd v₀ hv₀ hnv₀
  have hd₀1 : d₀ ≠ 1 := fun h => hv₀e (by rw [h, one_smul])
  have hd₀2 : d₀ ≠ -1 := fun h => hv₀e' (by rw [h, neg_one_smul])
  -- the `e`-coordinate
  set β : Pt 2 → ℤ := fun v => D * det2 u v with hβ
  have hβsmul : ∀ d : ℤ, β (d • e) = d := fun d => by
    simp only [hβ, det2_smul_right, ← hDdef]; linear_combination d * hDD
  have hβneg : ∀ v, β (-v) = - β v := fun v => by simp only [hβ, det2_neg_right]; ring
  have hβu : β u = 0 := by simp only [hβ, det2_self, mul_zero]
  have hβw : β w = 1 := by simp only [hβ, hDw, hDD]
  -- the largest horizontal step
  set Z := T.filter (fun v => dot n v = 0) with hZ
  have memZ : ∀ {v}, v ∈ Z ↔ v ∈ T ∧ dot n v = 0 := by intro v; simp [hZ]
  obtain ⟨r, hrZ, hrmax⟩ := Z.exists_max_image β ⟨_, memZ.2 ⟨hv₀, hnv₀⟩⟩
  obtain ⟨hr, hnr⟩ := memZ.1 hrZ
  set dr := β r with hdr
  have hβZ : ∀ v ∈ T, dot n v = 0 → -dr ≤ β v ∧ β v ≤ dr := fun v hv h => by
    have h1 := hrmax v (memZ.2 ⟨hv, h⟩)
    have h2 := hrmax (-v) (memZ.2 ⟨hsymm v hv, by rw [dot_neg, h, neg_zero]⟩)
    rw [hβneg] at h2
    exact ⟨by linarith, h1⟩
  have hdr3 : 3 ≤ dr := by
    have h1 := (hβZ _ hv₀ hnv₀).2
    have h2 := (hβZ _ hv₀ hnv₀).1
    rw [hβsmul] at h1 h2
    obtain ⟨k, rfl⟩ := hd₀
    omega
  -- the hexagon normals
  set n₁ : Pt 2 := ![(dr - 1) * n 0 - D * u 1, (dr - 1) * n 1 + D * u 0] with hn₁
  set n₂ : Pt 2 := ![dr * n 0 + D * u 1, dr * n 1 - D * u 0] with hn₂
  have dn₁ : ∀ v, dot n₁ v = (dr - 1) * dot n v + β v := fun v => by
    simp [hn₁, hβ, dot, det2]; ring
  have dn₂ : ∀ v, dot n₂ v = dr * dot n v - β v := fun v => by
    simp [hn₂, hβ, dot, det2]; ring
  have hbound : ∀ v ∈ T, dot n₁ v ≤ dr ∧ dot n₂ v ≤ dr := fun v hv => by
    rw [dn₁, dn₂]
    rcases hlev v hv with h | h | h
    · rcases htop v hv h with rfl | rfl
      · rw [h, hβu]; constructor <;> linarith
      · rw [h, hβw]; constructor <;> linarith
    · rw [h]; have := hβZ v hv h; constructor <;> linarith
    · have h' : dot n (-v) = 1 := by rw [dot_neg, h]; rfl
      have hb : β v = 0 ∨ β v = -1 := by
        rcases htop (-v) (hsymm v hv) h' with h'' | h''
        · left; have := hβneg v; rw [h'', hβu] at this; linarith
        · right; have := hβneg v; rw [h'', hβw] at this; linarith
      rw [h]; rcases hb with hb | hb <;> rw [hb] <;> constructor <;> linarith
  have hnotob : ∀ m : Pt 2, (∃ v ∈ T, dr ≤ dot m v) → ¬ Obstr T m := by
    rintro m ⟨v, hv, hmv⟩ ⟨_, _, _, _, _, _, _, hm1, _⟩
    have := hm1 v hv; omega
  have hnr' : dot n (-r) = 0 := by rw [dot_neg, hnr, neg_zero]
  have hw₁ : dot n₁ w = dr := by rw [dn₁, hnw, hβw]; ring
  have hr₁ : dot n₁ r = dr := by rw [dn₁, hnr, ← hdr]; ring
  have hu₂ : dot n₂ u = dr := by rw [dn₂, hnu, hβu]; ring
  have hr₂ : dot n₂ (-r) = dr := by rw [dn₂, hnr', hβneg, ← hdr]; ring
  refine ⟨n₁, n₂, ?_, ?_, ?_, ⟨⟨w, r, hw, hr, ?_, by rw [hw₁, hr₁], ?_⟩, ?_⟩,
    ⟨⟨u, -r, hu, hsymm r hr, ?_, by rw [hu₂, hr₂], ?_⟩, ?_⟩⟩
  · apply prim_of_dot_one (v := e)
    rw [dn₁, hne, ← one_smul ℤ e, hβsmul]; ring
  · apply prim_of_dot_one (v := -e)
    rw [dn₂, dot_neg, hne, ← one_smul ℤ e, ← neg_smul, hβsmul]; ring
  · have : det2 n₁ n₂ = -(2 * dr - 1) * D := by
      simp only [hn₁, hn₂, det2]; simp; linear_combination (-(2 * dr - 1) * D) * hnu'
    rw [this]
    rcases hD with h | h <;> rw [h] <;> omega
  · intro h; rw [h, hnr] at hnw; exact absurd hnw (by norm_num)
  · intro v hv; rw [hw₁]; exact (hbound v hv).1
  · exact hnotob n₁ ⟨w, hw, hw₁.ge⟩
  · intro h; rw [h, hnr'] at hnu; exact absurd hnu (by norm_num)
  · intro v hv; rw [hu₂]; exact (hbound v hv).2
  · exact hnotob n₂ ⟨u, hu, hu₂.ge⟩

end HullAux

/-- **Two independent good face normals.** -/
theorem classify (S : Finset (Pt 2)) (hgen : AddSubgroup.closure (S : Set (Pt 2)) = ⊤)
    (hnp : ¬ Planar (cayleyGraph S)) :
    ∃ n₀ n₁ : Pt 2, Prim n₀ ∧ Prim n₁ ∧ det2 n₀ n₁ ≠ 0 ∧ Good (cayleySteps S) n₀ ∧
      Good (cayleySteps S) n₁ := by
  have hsymm : ∀ v ∈ cayleySteps S, -v ∈ cayleySteps S := fun v hv => neg_mem_cayleySteps hv
  obtain ⟨m₁, m₂, hdet, hF₁, hF₂⟩ := HullAux.two_faces (closure_cayleySteps hgen) hsymm
  have hm₁ : m₁ ≠ 0 := fun h => hdet (by simp [h, det2])
  have hm₂ : m₂ ≠ 0 := fun h => hdet (by simp [h, det2])
  obtain ⟨c₁, n₁, hc₁, hp₁, rfl⟩ := HullAux.normalize hm₁
  obtain ⟨c₂, n₂, hc₂, hp₂, rfl⟩ := HullAux.normalize hm₂
  rw [HullAux.det2_smul_smul] at hdet
  have hdet' : det2 n₁ n₂ ≠ 0 := fun h => hdet (by rw [h, mul_zero])
  by_cases ho₁ : Obstr (cayleySteps S) n₁
  · exact HullAux.hexagon hnp ho₁
  by_cases ho₂ : Obstr (cayleySteps S) n₂
  · exact HullAux.hexagon hnp ho₂
  exact ⟨n₁, n₂, hp₁, hp₂, hdet', ⟨HullAux.FN_of_smul hc₁ hF₁, ho₁⟩,
    ⟨HullAux.FN_of_smul hc₂ hF₂, ho₂⟩⟩

end StationaryHarmonic.Lattice.NonplanarAux
