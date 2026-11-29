import StationaryHarmonic.Lattice.Nonplanar.Hull

/-!
# Formalization, second extension: coordinates adapted to a normal

The basis `(τ, σ)` with
`n · τ = 0`, `n · σ = 1`, and the top face `v₁ = (t₁, H)`, `v₂ = (t₁ + k, H)`). For a primitive `n`
and a covector `m` with `det(n, m) ≠ 0`: `σ` is a Bezout vector (`n · σ = 1`), `τ = ±(−n₁, n₀)`
with `m · τ > 0`, and every `v` is `(n · v) σ + t(v) τ` (`decomp`).

| Lean | Statement |
| --- | --- |
| `sig`, `tau`, `tc`, `decomp` | the basis `(τ, σ)` and the coordinate `t` |
| `Face`, `face_exists` | the top face `v₁ = (t₁, H)`, `v₂ = (t₁ + k, H)` |
-/

noncomputable section

open Finset

namespace StationaryHarmonic.Lattice.NonplanarAux

namespace StripAux

/-- A Bezout vector: `n · σ = 1` for primitive `n`. -/
def sig (n : Pt 2) : Pt 2 := ![Int.gcdA (n 0) (n 1), Int.gcdB (n 0) (n 1)]

lemma dot_sig {n : Pt 2} (hn : Prim n) : dot n (sig n) = 1 := by
  have h := Int.gcd_eq_gcd_ab (n 0) (n 1)
  rw [show Int.gcd (n 0) (n 1) = 1 from hn, Nat.cast_one] at h
  simp only [dot, sig, Matrix.cons_val_zero, Matrix.cons_val_one]
  linarith

/-- The orientation sign. -/
def eps (n m : Pt 2) : ℤ := if 0 < det2 n m then 1 else -1

lemma eps_sq (n m : Pt 2) : eps n m * eps n m = 1 := by unfold eps; split_ifs <;> norm_num

/-- The direction of the strips: `τ = ε (−n₁, n₀)`. -/
def tau (n m : Pt 2) : Pt 2 := eps n m • ![-(n 1), n 0]

lemma dot_tau (n m : Pt 2) : dot n (tau n m) = 0 := by
  simp only [dot, tau, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

lemma dot_m_tau {n m : Pt 2} (hnm : det2 n m ≠ 0) : 0 < dot m (tau n m) := by
  have e : dot m (tau n m) = eps n m * det2 n m := by
    simp only [dot, tau, det2, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ring
  rw [e]
  unfold eps
  split_ifs with h
  · linarith
  · have : det2 n m < 0 := lt_of_le_of_ne (not_lt.1 h) hnm
    linarith

/-- The `τ`-coordinate. -/
def tc (n m v : Pt 2) : ℤ := eps n m * det2 (sig n) v

/-- `v = (n · v) σ + t(v) τ`. -/
lemma decomp {n : Pt 2} (hn : Prim n) (m v : Pt 2) :
    v = dot n v • sig n + tc n m v • tau n m := by
  have h1 := dot_sig hn
  have h2 := eps_sq n m
  simp only [dot, sig, Matrix.cons_val_zero, Matrix.cons_val_one] at h1
  refine pt2_ext ?_ ?_ <;>
    simp only [tc, tau, dot, det2, sig, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  · linear_combination (-(v 0)) * h1 +
      n 1 * (Int.gcdA (n 0) (n 1) * v 1 - Int.gcdB (n 0) (n 1) * v 0) * h2
  · linear_combination (-(v 1)) * h1 -
      n 0 * (Int.gcdA (n 0) (n 1) * v 1 - Int.gcdB (n 0) (n 1) * v 0) * h2

@[simp] lemma tc_zero (n m : Pt 2) : tc n m 0 = 0 := by simp [tc, det2]

@[simp] lemma tc_add (n m v w : Pt 2) : tc n m (v + w) = tc n m v + tc n m w := by
  simp only [tc, det2_add_right]; ring

@[simp] lemma tc_neg (n m v : Pt 2) : tc n m (-v) = - tc n m v := by
  simp only [tc, EmbedAux.det2_neg_right]; ring

@[simp] lemma tc_sub (n m v w : Pt 2) : tc n m (v - w) = tc n m v - tc n m w := by
  simp only [tc, det2_sub_right]; ring

@[simp] lemma tc_smul (n m v : Pt 2) (a : ℤ) : tc n m (a • v) = a * tc n m v := by
  simp only [tc, det2_smul_right]; ring

lemma tc_tau {n : Pt 2} (hn : Prim n) (m : Pt 2) : tc n m (tau n m) = 1 := by
  have h1 := dot_sig hn
  have h2 := eps_sq n m
  simp only [dot, sig, Matrix.cons_val_zero, Matrix.cons_val_one] at h1
  simp only [tc, tau, det2, sig, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  linear_combination (eps n m * eps n m) * h1 + h2

/-- A point is determined by its two coordinates. -/
lemma eq_of_coords {n : Pt 2} (hn : Prim n) (m : Pt 2) {v w : Pt 2} (h1 : dot n v = dot n w)
    (h2 : tc n m v = tc n m w) : v = w := by
  rw [decomp hn m v, decomp hn m w, h1, h2]

/-- The top face of `T` for the normal `n`: its ends are `v₁` and `v₂ = v₁ + kτ`. -/
structure Face (T : Finset (Pt 2)) (n m : Pt 2) where
  v₁ : Pt 2
  k : ℤ
  hk : 0 < k
  hv₁ : v₁ ∈ T
  hv₂ : v₁ + k • tau n m ∈ T
  htop : ∀ v ∈ T, dot n v ≤ dot n v₁
  hH : 1 ≤ dot n v₁
  hext : ∀ v ∈ T, dot n v = dot n v₁ → tc n m v₁ ≤ tc n m v ∧ tc n m v ≤ tc n m v₁ + k

lemma prim_ne_zero {n : Pt 2} (hn : Prim n) : n ≠ 0 := by
  intro h
  rw [Prim, h] at hn
  simp at hn

/-- **The top face exists** for a good normal. -/
lemma face_exists {T : Finset (Pt 2)} (hgen : AddSubgroup.closure (T : Set (Pt 2)) = ⊤)
    (hsymm : ∀ v ∈ T, -v ∈ T) {n : Pt 2} (m : Pt 2) (hn : Prim n) (hgood : Good T n) :
    Nonempty (Face T n m) := by
  classical
  obtain ⟨⟨u, w, hu, hw, huw, heq, hmax⟩, -⟩ := hgood
  set Top := T.filter (fun v => dot n v = dot n u) with hTop
  have memTop : ∀ {v}, v ∈ Top ↔ v ∈ T ∧ dot n v = dot n u := by intro v; simp [hTop]
  have huT : u ∈ Top := memTop.2 ⟨hu, rfl⟩
  have hwT : w ∈ Top := memTop.2 ⟨hw, heq.symm⟩
  obtain ⟨v₁, hv₁T, hmin⟩ := Top.exists_min_image (tc n m) ⟨u, huT⟩
  obtain ⟨v₂, hv₂T, hmaxt⟩ := Top.exists_max_image (tc n m) ⟨u, huT⟩
  obtain ⟨hv₁, hd₁⟩ := memTop.1 hv₁T
  obtain ⟨hv₂, hd₂⟩ := memTop.1 hv₂T
  have hk : 0 < tc n m v₂ - tc n m v₁ := by
    have h1 := hmin u huT
    have h2 := hmin w hwT
    have h3 := hmaxt u huT
    have h4 := hmaxt w hwT
    have hne : tc n m u ≠ tc n m w := fun h => huw (eq_of_coords hn m heq h)
    omega
  have e₂ : v₁ + (tc n m v₂ - tc n m v₁) • tau n m = v₂ := by
    apply eq_of_coords hn m
    · rw [dot_add, dot_smul, dot_tau, mul_zero, add_zero, hd₁, hd₂]
    · rw [tc_add, tc_smul, tc_tau hn, mul_one]; ring
  refine ⟨⟨v₁, tc n m v₂ - tc n m v₁, hk, hv₁, by rw [e₂]; exact hv₂, fun v hv => ?_, ?_,
    fun v hv h => ?_⟩⟩
  · rw [hd₁]; exact hmax v hv
  · obtain ⟨v, hv, hv0⟩ := HullAux.not_line hgen (prim_ne_zero hn)
    rw [hd₁]
    rcases lt_or_gt_of_ne hv0 with h | h
    · have := hmax (-v) (hsymm v hv); rw [dot_neg] at this; omega
    · have := hmax v hv; omega
  · have hvT : v ∈ Top := memTop.2 ⟨hv, by rw [h, hd₁]⟩
    exact ⟨hmin v hvT, by have := hmaxt v hvT; omega⟩

end StripAux

end StationaryHarmonic.Lattice.NonplanarAux
