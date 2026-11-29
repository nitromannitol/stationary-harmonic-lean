import StationaryHarmonic.Planarity.Defs

/-!
# Section 5.1, proof of Theorem 1.5, Step 1: the shortest interval

Deterministic part of Step 1 (`Planarity/Theorem15.lean`): for `m` numbers `g(x)`, `x ∈ M`, pairwise at
least `δ` apart, let `I` be a shortest interval containing at least `m/2` of them and
`[s - R, s + R]` one of its thirds containing at least `m/6`. Separation gives
`R ≥ (m/6 - 1)δ/2`, and by the minimality of `I` the interval `[s - 2R, s + 2R]` contains fewer than
`m/2` of them.
-/

noncomputable section

open Finset

namespace StationaryHarmonic.Planarity.Theorem15Aux

variable {α : Type*} [DecidableEq α]

/-- Numbers in an interval `[u, v]` that are pairwise at least `δ` apart are at most
`(v - u)/δ + 1` many. -/
theorem card_sep_le (M : Finset α) (g : α → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ x ∈ M, ∀ x' ∈ M, x ≠ x' → δ ≤ |g x - g x'|) {u v : ℝ} (huv : u ≤ v) :
    ((M.filter fun x => g x ∈ Set.Icc u v).card : ℝ) ≤ (v - u) / δ + 1 := by
  classical
  -- `x ↦ ⌊(g(x) - u)/δ⌋` is injective on the numbers in `[u, v]`
  have hcard : (M.filter fun x => g x ∈ Set.Icc u v).card ≤
      (Finset.range (⌊(v - u) / δ⌋₊ + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun x => ⌊(g x - u) / δ⌋₊) (fun x hx => ?_) ?_
    · obtain ⟨-, hx1, hx2⟩ := Finset.mem_filter.1 hx
      exact Finset.mem_range.2 (Nat.lt_succ_of_le
        (Nat.floor_le_floor (div_le_div_of_nonneg_right (by linarith) hδ.le)))
    · intro x hx x' hx' hxx'
      obtain ⟨hxM, hx1, -⟩ := Finset.mem_filter.1 hx
      obtain ⟨hxM', hx1', -⟩ := Finset.mem_filter.1 hx'
      by_contra hne
      have hs := hsep x hxM x' hxM' hne
      have h0 : 0 ≤ (g x - u) / δ := div_nonneg (by linarith) hδ.le
      have h0' : 0 ≤ (g x' - u) / δ := div_nonneg (by linarith) hδ.le
      have a1 := Nat.floor_le h0
      have a2 := Nat.lt_floor_add_one ((g x - u) / δ)
      have a3 := Nat.floor_le h0'
      have a4 := Nat.lt_floor_add_one ((g x' - u) / δ)
      simp only at hxx'
      rw [hxx'] at a1 a2
      have hlt : |(g x - u) / δ - (g x' - u) / δ| < 1 := abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩
      rw [← sub_div, abs_div, abs_of_pos hδ, div_lt_one hδ] at hlt
      have : g x - u - (g x' - u) = g x - g x' := by ring
      rw [this] at hlt
      linarith
  rw [Finset.card_range] at hcard
  have := Nat.floor_le (div_nonneg (sub_nonneg.2 huv) hδ.le)
  calc ((M.filter fun x => g x ∈ Set.Icc u v).card : ℝ) ≤ ((⌊(v - u) / δ⌋₊ + 1 : ℕ) : ℝ) := by
        exact_mod_cast hcard
    _ ≤ (v - u) / δ + 1 := by push_cast; linarith

/-- The shortest interval and its thirds (Theorem 1.5, Step 1). -/
theorem shortest_interval (M : Finset α) (g : α → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ x ∈ M, ∀ x' ∈ M, x ≠ x' → δ ≤ |g x - g x'|) (hM : 6 < M.card) :
    ∃ s R : ℝ, ((M.card : ℝ) / 6 - 1) * δ / 2 ≤ R ∧
      (M.card : ℝ) / 6 ≤ ((M.filter fun x => g x ∈ Set.Icc (s - R) (s + R)).card : ℝ) ∧
      (M.card : ℝ) / 2 ≤
        ((M.filter fun x => g x ∉ Set.Icc (s - 2 * R) (s + 2 * R)).card : ℝ) := by
  classical
  set m : ℝ := (M.card : ℝ)
  set cnt : ℝ → ℝ → ℝ := fun u v => ((M.filter fun x => g x ∈ Set.Icc u v).card : ℝ) with hcnt
  -- the candidates `[g(x), g(x')]` containing at least `m/2` of the numbers
  set C := (M ×ˢ M).filter fun q => g q.1 ≤ g q.2 ∧ m / 2 ≤ cnt (g q.1) (g q.2)
  have hMne : M.Nonempty := Finset.card_pos.1 (by omega)
  have hm6 : (6 : ℝ) < m := by
    show (6 : ℝ) < (M.card : ℝ)
    exact_mod_cast hM
  -- an interval spanned by the numbers of a subset `W` with at least `m/2` elements is a candidate
  have hcand : ∀ W ⊆ M, W.Nonempty → m / 2 ≤ (W.card : ℝ) → ∃ q ∈ C, q.1 ∈ W ∧ q.2 ∈ W := by
    intro W hW hWne hWc
    obtain ⟨y₀, hy₀, hmin⟩ := W.exists_min_image g hWne
    obtain ⟨y₁, hy₁, hmax⟩ := W.exists_max_image g hWne
    refine ⟨(y₀, y₁), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hW hy₀, hW hy₁⟩,
      hmin y₁ hy₁, hWc.trans ?_⟩, hy₀, hy₁⟩
    show (W.card : ℝ) ≤ ((M.filter fun x => g x ∈ Set.Icc (g y₀) (g y₁)).card : ℝ)
    have hsub : W ⊆ M.filter fun x => g x ∈ Set.Icc (g y₀) (g y₁) := fun w hw =>
      Finset.mem_filter.2 ⟨hW hw, hmin w hw, hmax w hw⟩
    exact_mod_cast Finset.card_le_card hsub
  obtain ⟨q₀, hq₀, -⟩ := hcand M subset_rfl hMne (by simp only [m]; linarith)
  -- `I = [a, b]` a shortest candidate
  obtain ⟨q, hq, hqmin⟩ := C.exists_min_image (fun q => g q.2 - g q.1) ⟨q₀, hq₀⟩
  obtain ⟨-, hab, hIc⟩ := Finset.mem_filter.1 hq
  set a := g q.1
  set b := g q.2
  set R := (b - a) / 6 with hR
  -- one of the three thirds of `I` contains at least `m/6` of the numbers
  have hthirds : cnt a b ≤ cnt a (a + 2 * R) + cnt (a + 2 * R) (a + 4 * R) + cnt (a + 4 * R) b := by
    have hsub : M.filter (fun x => g x ∈ Set.Icc a b) ⊆
        (M.filter fun x => g x ∈ Set.Icc a (a + 2 * R)) ∪
          (M.filter fun x => g x ∈ Set.Icc (a + 2 * R) (a + 4 * R)) ∪
          (M.filter fun x => g x ∈ Set.Icc (a + 4 * R) b) := by
      intro x hx
      obtain ⟨hxM, hx1, hx2⟩ := Finset.mem_filter.1 hx
      simp only [Finset.mem_union, Finset.mem_filter, Set.mem_Icc]
      by_cases h1 : g x ≤ a + 2 * R
      · exact Or.inl (Or.inl ⟨hxM, hx1, h1⟩)
      · by_cases h2 : g x ≤ a + 4 * R
        · exact Or.inl (Or.inr ⟨hxM, by linarith, h2⟩)
        · exact Or.inr ⟨hxM, by linarith, hx2⟩
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le ((M.filter fun x => g x ∈ Set.Icc a (a + 2 * R)) ∪
      (M.filter fun x => g x ∈ Set.Icc (a + 2 * R) (a + 4 * R)))
      (M.filter fun x => g x ∈ Set.Icc (a + 4 * R) b)
    have h3 := Finset.card_union_le (M.filter fun x => g x ∈ Set.Icc a (a + 2 * R))
      (M.filter fun x => g x ∈ Set.Icc (a + 2 * R) (a + 4 * R))
    have := h1.trans (h2.trans (Nat.add_le_add_right h3 _))
    simp only [hcnt]
    exact_mod_cast this
  have hthird : ∃ s, m / 6 ≤ cnt (s - R) (s + R) := by
    by_contra hall
    push Not at hall
    have e1 := hall (a + R)
    have e2 := hall (a + 3 * R)
    have e3 := hall (a + 5 * R)
    rw [show a + R - R = a by ring, show a + R + R = a + 2 * R by ring] at e1
    rw [show a + 3 * R - R = a + 2 * R by ring, show a + 3 * R + R = a + 4 * R by ring] at e2
    rw [show a + 5 * R - R = a + 4 * R by ring, show a + 5 * R + R = b by rw [hR]; ring] at e3
    linarith
  obtain ⟨s, hs⟩ := hthird
  have hR0 : 0 ≤ R := by rw [hR]; linarith
  -- separation: `R ≥ (m/6 - 1)δ/2`
  have hsep' := card_sep_le M g hδ hsep (show s - R ≤ s + R by linarith)
  have hRlow : (m / 6 - 1) * δ / 2 ≤ R := by
    have : (s + R - (s - R)) / δ = 2 * R / δ := by ring_nf
    rw [this] at hsep'
    have h2 : m / 6 - 1 ≤ 2 * R / δ := by linarith
    rw [le_div_iff₀ hδ] at h2
    linarith
  have hRpos : 0 < R := by nlinarith
  refine ⟨s, R, hRlow, hs, ?_⟩
  -- minimality of `I`: `[s - 2R, s + 2R]` contains fewer than `m/2` of the numbers
  have hfew : cnt (s - 2 * R) (s + 2 * R) < m / 2 := by
    by_contra hge
    push Not at hge
    set W := M.filter fun x => g x ∈ Set.Icc (s - 2 * R) (s + 2 * R)
    have hWne : W.Nonempty := Finset.card_pos.1 (by
      have : (0 : ℝ) < W.card := lt_of_lt_of_le (by linarith) hge
      exact_mod_cast this)
    obtain ⟨q', hq', hq'1, hq'2⟩ := hcand W (Finset.filter_subset _ _) hWne hge
    have hmin := hqmin q' hq'
    obtain ⟨-, h11, -⟩ := Finset.mem_filter.1 hq'1
    obtain ⟨-, -, h22⟩ := Finset.mem_filter.1 hq'2
    have : b - a = 6 * R := by rw [hR]; ring
    linarith
  have hsplit := Finset.card_filter_add_card_filter_not (s := M)
    (fun x => g x ∈ Set.Icc (s - 2 * R) (s + 2 * R))
  have : (M.card : ℝ) = cnt (s - 2 * R) (s + 2 * R) +
      ((M.filter fun x => g x ∉ Set.Icc (s - 2 * R) (s + 2 * R)).card : ℝ) := by
    simp only [hcnt]
    exact_mod_cast hsplit.symm
  linarith

end StationaryHarmonic.Planarity.Theorem15Aux
