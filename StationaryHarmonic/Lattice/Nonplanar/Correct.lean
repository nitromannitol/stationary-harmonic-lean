import StationaryHarmonic.Lattice.Nonplanar.Basic

/-!
# Formalization, second extension: the bottom-up correction

The bottom-up correction on `Cay(ℤ², T)`, for an abstract parent map. Active sites `x` have
a parent `π(x) = par x`, a neighbour with `h(π(x)) ≠ h(x)`, and a scale `G ≥ 1` that at least
doubles along parents, so every site has finitely many descendants. With base conductances
`c₀` (set to `0` on the parent edges, `cBase`) and `L₀h(x) = Σ_v cBase(x, x+v)(h(x+v) − h(x))`,

  `J(x) = −L₀h(x) + Σ_{π(w) = x} J(w)`,   `c(x, π(x)) = J(x)/(h(π(x)) − h(x))`,

and `c = c₀` on the other edges. Then `c` is symmetric and `h` is `c`-harmonic. `J` is computed with
fuel `⌈G(x)⌉ + 1` (`Jf`), which bounds the depth of the descendants.

| Lean | Statement |
| --- | --- |
| `CorrHyp` | the rank conditions on the parent map |
| `J_rec` | the recursion for `J` |
| `cCorr_harmonic` | "`Δ_{c} h ≡ 0` everywhere" |
-/

noncomputable section

open Finset

namespace StationaryHarmonic.Lattice.NonplanarAux

section Correct

variable (T : Finset (Pt 2)) (act : Pt 2 → Prop) (par : Pt 2 → Pt 2) (h : Pt 2 → ℝ)
  (c0 : Pt 2 → Pt 2 → ℝ) (G : Pt 2 → ℝ)

/-- The edge `{x, y}` is a parent edge. -/
def TreeEdge (x y : Pt 2) : Prop := (act x ∧ par x = y) ∨ (act y ∧ par y = x)

open Classical in
/-- The base conductances with the parent edges removed. -/
def cBase (x y : Pt 2) : ℝ := if TreeEdge act par x y then 0 else c0 x y

/-- `L₀h(x) = Σ_v cBase(x, x + v)(h(x + v) − h(x))`. -/
def L0 (x : Pt 2) : ℝ := ∑ v ∈ T, cBase act par c0 x (x + v) * (h (x + v) - h x)

open Classical in
/-- `J` with fuel: `J_{n+1}(x) = −L₀h(x) + Σ_{π(x+v) = x} J_n(x + v)`. -/
def Jf : ℕ → Pt 2 → ℝ
  | 0, _ => 0
  | n + 1, x => - L0 T act par h c0 x +
      ∑ v ∈ T, if act (x + v) ∧ par (x + v) = x then Jf n (x + v) else 0

/-- `J(x)`, with fuel `⌈G(x)⌉ + 1`. -/
def J (x : Pt 2) : ℝ := Jf T act par h c0 (⌈G x⌉₊ + 1) x

open Classical in
/-- The corrected conductances. -/
def cCorr (x y : Pt 2) : ℝ :=
  if act x ∧ par x = y then J T act par h c0 G x / (h y - h x)
  else if act y ∧ par y = x then J T act par h c0 G y / (h x - h y)
  else c0 x y

/-- The hypotheses of the correction. -/
structure CorrHyp : Prop where
  symm : ∀ v ∈ T, -v ∈ T
  par_mem : ∀ x, act x → par x - x ∈ T
  par_act : ∀ x, act x → act (par x)
  par_ne : ∀ x, act x → h (par x) ≠ h x
  G_one : ∀ x, act x → 1 ≤ G x
  G_two : ∀ x, act x → 2 * G x ≤ G (par x)
  inact : ∀ x, ¬ act x → ∀ v ∈ T, h (x + v) = h x
  c0_symm : ∀ x y, c0 x y = c0 y x

variable {T act par h c0 G}

open Classical

theorem CorrHyp.par_par_ne (hc : CorrHyp T act par h c0 G) {x : Pt 2} (hx : act x) :
    par (par x) ≠ x := by
  intro he
  have h1 := hc.G_two x hx
  have h2 := hc.G_two (par x) (hc.par_act x hx)
  rw [he] at h2
  have := hc.G_one x hx
  linarith

theorem CorrHyp.ceil_child (hc : CorrHyp T act par h c0 G) {w : Pt 2} (hw : act w) :
    ⌈G w⌉₊ + 1 ≤ ⌈G (par w)⌉₊ := by
  have h1 := hc.G_two w hw
  have h2 := hc.G_one w hw
  have h3 : ⌈G w + 1⌉₊ = ⌈G w⌉₊ + 1 := Nat.ceil_add_one (by linarith)
  rw [← h3]
  exact Nat.ceil_mono (by linarith)

/-- The value of `J_n(x)` once the fuel exceeds `⌈G(x)⌉`. -/
theorem CorrHyp.Jf_eq (hc : CorrHyp T act par h c0 G) :
    ∀ (m : ℕ) (x : Pt 2), act x → ⌈G x⌉₊ ≤ m → ∀ n, ⌈G x⌉₊ + 1 ≤ n →
      Jf T act par h c0 n x = - L0 T act par h c0 x +
        ∑ v ∈ T, if act (x + v) ∧ par (x + v) = x then J T act par h c0 G (x + v) else 0 := by
  intro m
  induction m with
  | zero =>
    intro x hx hm n hn
    have := hc.G_one x hx
    have : 1 ≤ ⌈G x⌉₊ := Nat.one_le_iff_ne_zero.2 (by
      intro h0; rw [Nat.ceil_eq_zero] at h0; linarith)
    omega
  | succ m ih =>
    intro x hx hm n hn
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [Jf]
    congr 1
    refine sum_congr rfl fun v _ => ?_
    by_cases hv : act (x + v) ∧ par (x + v) = x
    · rw [if_pos hv, if_pos hv]
      have hlt := hc.ceil_child hv.1
      rw [hv.2] at hlt
      have hw := ih (x + v) hv.1 (by omega)
      rw [hw n' (by omega), J, hw (⌈G (x + v)⌉₊ + 1) le_rfl]
    · rw [if_neg hv, if_neg hv]

/-- **The recursion for `J`**: `J(x) = −L₀h(x) + Σ_{π(w) = x} J(w)`. -/
theorem CorrHyp.J_rec (hc : CorrHyp T act par h c0 G) {x : Pt 2} (hx : act x) :
    J T act par h c0 G x = - L0 T act par h c0 x +
      ∑ v ∈ T, if act (x + v) ∧ par (x + v) = x then J T act par h c0 G (x + v) else 0 :=
  hc.Jf_eq _ x hx le_rfl _ le_rfl

theorem CorrHyp.cCorr_par (_hc : CorrHyp T act par h c0 G) {x : Pt 2} (hx : act x) :
    cCorr T act par h c0 G x (par x) = J T act par h c0 G x / (h (par x) - h x) := by
  rw [cCorr, if_pos ⟨hx, rfl⟩]

theorem CorrHyp.cCorr_child (hc : CorrHyp T act par h c0 G) {w : Pt 2} (hw : act w) :
    cCorr T act par h c0 G (par w) w = J T act par h c0 G w / (h (par w) - h w) := by
  rw [cCorr, if_neg (fun h' => hc.par_par_ne hw h'.2), if_pos ⟨hw, rfl⟩]

theorem cCorr_other {x y : Pt 2} (hxy : ¬ TreeEdge act par x y) :
    cCorr T act par h c0 G x y = c0 x y := by
  rw [TreeEdge, not_or] at hxy
  rw [cCorr, if_neg hxy.1, if_neg hxy.2]

/-- `J(w) = c(w, π(w))(h(π(w)) − h(w))`. -/
theorem CorrHyp.J_eq_mul (hc : CorrHyp T act par h c0 G) {w : Pt 2} (hw : act w) :
    J T act par h c0 G w = cCorr T act par h c0 G w (par w) * (h (par w) - h w) := by
  rw [hc.cCorr_par hw, div_mul_cancel₀]
  exact sub_ne_zero.2 (hc.par_ne w hw)

theorem CorrHyp.cCorr_symm (hc : CorrHyp T act par h c0 G) (x y : Pt 2) :
    cCorr T act par h c0 G x y = cCorr T act par h c0 G y x := by
  by_cases h1 : act x ∧ par x = y
  · obtain ⟨hx, rfl⟩ := h1
    rw [hc.cCorr_par hx, hc.cCorr_child hx]
  · by_cases h2 : act y ∧ par y = x
    · obtain ⟨hy, rfl⟩ := h2
      rw [hc.cCorr_par hy, hc.cCorr_child hy]
    · have h3 : ¬ TreeEdge act par x y := by rw [TreeEdge]; tauto
      have h4 : ¬ TreeEdge act par y x := by rw [TreeEdge]; tauto
      rw [cCorr_other h3, cCorr_other h4, hc.c0_symm]

/-- **`h` is harmonic for the corrected conductances.** -/
theorem CorrHyp.cCorr_harmonic (hc : CorrHyp T act par h c0 G) (x : Pt 2) :
    ∑ v ∈ T, cCorr T act par h c0 G x (x + v) * (h (x + v) - h x) = 0 := by
  classical
  by_cases hx : act x
  · -- split each term into the parent edge, the child edges and the rest
    have key : ∀ v ∈ T, cCorr T act par h c0 G x (x + v) * (h (x + v) - h x) =
        (if par x = x + v then J T act par h c0 G x else 0) -
          (if act (x + v) ∧ par (x + v) = x then J T act par h c0 G (x + v) else 0) +
          cBase act par c0 x (x + v) * (h (x + v) - h x) := by
      intro v _
      by_cases hp : par x = x + v
      · have hnc : ¬ (act (x + v) ∧ par (x + v) = x) := fun h' => by
          have := hc.par_par_ne hx; rw [hp] at this; exact this h'.2
        rw [if_pos hp, if_neg hnc, ← hp, hc.cCorr_par hx, cBase,
          if_pos (show TreeEdge act par x (par x) from Or.inl ⟨hx, rfl⟩),
          div_mul_cancel₀ _ (sub_ne_zero.2 (hc.par_ne x hx))]
        ring
      · by_cases hch : act (x + v) ∧ par (x + v) = x
        · rw [if_neg hp, if_pos hch, cBase,
            if_pos (show TreeEdge act par x (x + v) from Or.inr hch)]
          have := hc.cCorr_child hch.1
          rw [hch.2] at this
          rw [this]
          have hne : h x - h (x + v) ≠ 0 := by
            have := hc.par_ne (x + v) hch.1; rw [hch.2] at this
            exact sub_ne_zero.2 this
          field_simp
          ring
        · have hnt : ¬ TreeEdge act par x (x + v) := by
            rw [TreeEdge]; rintro (⟨_, h'⟩ | h')
            · exact hp h'
            · exact hch h'
          rw [if_neg hp, if_neg hch, cBase, if_neg hnt, cCorr_other hnt]
          ring
    rw [sum_congr rfl key, sum_add_distrib, sum_sub_distrib]
    have hpar : ∑ v ∈ T, (if par x = x + v then J T act par h c0 G x else 0) =
        J T act par h c0 G x := by
      have e : ∀ v ∈ T, (if par x = x + v then J T act par h c0 G x else 0) =
          if par x - x = v then J T act par h c0 G x else 0 := by
        intro v _
        congr 1
        exact propext ⟨fun h' => by rw [h']; abel, fun h' => by rw [← h']; abel⟩
      rw [sum_congr rfl e, sum_ite_eq, if_pos (hc.par_mem x hx)]
    rw [hpar, hc.J_rec hx, L0]
    ring
  · refine sum_eq_zero fun v hv => ?_
    rw [hc.inact x hx v hv, sub_self, mul_zero]

end Correct

end StationaryHarmonic.Lattice.NonplanarAux
