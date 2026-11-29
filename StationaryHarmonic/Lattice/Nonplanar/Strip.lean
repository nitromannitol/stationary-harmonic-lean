import StationaryHarmonic.Lattice.Nonplanar.StripFill

/-!
# Formalization, second extension: strip data

For a good normal `n` and a covector `m` independent of it, the strip `Σ = {0 ≤ n · y < W}` carries
a sign `s = ±1`, anti-periodic under `kτ`, an exponent `L` growing linearly along `τ`, and a parent
map with `s(par y) = s(y)` and `L(par y) > L(y)`.

| Lean | Statement |
| --- | --- |
| `StripData` | the data `(W, τ, σ, k, v₁, v₂, s, L, π)` |
| `stripData_exists` | strip data exist for every good normal |
-/

noncomputable section

open Finset

namespace StationaryHarmonic.Lattice.NonplanarAux

/-- The strip data for a normal `n`, oriented by `m` (`m · τ > 0`). -/
structure StripData (T : Finset (Pt 2)) (n m : Pt 2) where
  /-- The width of the strip. -/
  W : ℤ
  /-- A vector with `n · σ = 1`. -/
  σ : Pt 2
  /-- The direction of the strip, `n · τ = 0`, `m · τ > 0`. -/
  τ : Pt 2
  /-- The anti-period is `kτ`. -/
  k : ℤ
  /-- The first top step; the second is `v₁ + kτ`. -/
  v₁ : Pt 2
  /-- The sign. -/
  s : Pt 2 → ℤ
  /-- The exponent. -/
  L : Pt 2 → ℤ
  /-- The parent. -/
  par : Pt 2 → Pt 2
  /-- The growth rate of `L`. -/
  lam : ℤ
  /-- The error in the linear growth of `L`. -/
  K : ℤ
  hσ : dot n σ = 1
  hτ : dot n τ = 0
  hmτ : 0 < dot m τ
  basis : ∀ v : Pt 2, ∃ b : ℤ, v = dot n v • σ + b • τ
  hk : 0 < k
  hv₁ : v₁ ∈ T
  hv₂ : v₁ + k • τ ∈ T
  htop : ∀ v ∈ T, dot n v ≤ dot n v₁
  hW : dot n v₁ ≤ W
  hW1 : 0 < W
  hs : ∀ y, s y = 1 ∨ s y = -1
  hanti : ∀ y, 0 ≤ dot n y → dot n y < W → s (y + k • τ) = - s y
  hpar : ∀ y, 0 ≤ dot n y → dot n y < W →
    par y - y ∈ T ∧ 0 ≤ dot n (par y) ∧ dot n (par y) < W ∧ s (par y) = s y ∧ L y < L (par y)
  hlam : 0 ≤ lam
  hlin : ∀ y, 0 ≤ dot n y → dot n y < W → |k * dot m τ * L y - lam * dot m y| ≤ K

/-- **Strip data exist for every good normal.** -/
theorem stripData_exists (S : Finset (Pt 2)) (hgen : AddSubgroup.closure (S : Set (Pt 2)) = ⊤)
    (n m : Pt 2) (hn : Prim n) (hnm : det2 n m ≠ 0) (hgood : Good (cayleySteps S) n) :
    Nonempty (StripData (cayleySteps S) n m) := by
  classical
  have hsymm : ∀ v ∈ cayleySteps S, -v ∈ cayleySteps S := fun v hv => neg_mem_cayleySteps hv
  have hzero := zero_not_mem_cayleySteps S
  have hgenT := closure_cayleySteps hgen
  obtain ⟨F⟩ := StripAux.face_exists hgenT hsymm m hn hgood
  obtain ⟨C⟩ := StripAux.cycle_exists hgenT hsymm hzero hn F hgood.2
  obtain ⟨ωp, hωp, sp⟩ := StripAux.exists_word hgenT hsymm (StripAux.tau n m)
  obtain ⟨ωm, hωm, sm⟩ := StripAux.exists_word hgenT hsymm (-StripAux.tau n m)
  obtain ⟨ωs, hωs, ss⟩ := StripAux.exists_word hgenT hsymm (-StripAux.sig n)
  set H := dot n F.v₁ with hHdef
  have hH := F.hH
  set Mx := StripAux.Fill.wsum n ωp + StripAux.Fill.wsum n ωm + StripAux.Fill.wsum n ωs with hMx
  have hp0 := StripAux.Fill.wsum_nonneg (n := n) ωp
  have hm0 := StripAux.Fill.wsum_nonneg (n := n) ωm
  have hs0 := StripAux.Fill.wsum_nonneg (n := n) ωs
  let D : StripAux.Fill (cayleySteps S) n m := ⟨F.k, 3 * H, C, Mx, 2 * Mx + 4 * H + 1⟩
  have A : D.Conn := ⟨ωp, ωm, ωs, hωp, hωm, hωs, sp, sm, ss, Mx, by simp only [hMx]; linarith,
    by simp only [hMx]; linarith, by simp only [hMx]; linarith, F.v₁, F.hv₁, hH, le_rfl,
    by show Mx + H + Mx ≤ 2 * Mx + 4 * H + 1; linarith, hn, hsymm⟩
  have hk : 0 < D.k := F.hk
  have hz : 0 ≤ D.z₀ := by show 0 ≤ Mx; linarith
  have hWc : D.z₀ + D.Hc < D.W := by show Mx + 3 * H < 2 * Mx + 4 * H + 1; linarith
  obtain ⟨Dm, hDm⟩ := D.dist_bound hn hk
  exact ⟨{
    W := D.W
    σ := StripAux.sig n
    τ := StripAux.tau n m
    k := F.k
    v₁ := F.v₁
    s := D.sF
    L := D.LF
    par := D.par
    lam := D.C.ℓ
    K := D.KG m + |D.k * dot m (StripAux.tau n m)| * Dm +
      D.C.ℓ * (Dm * ∑ v ∈ cayleySteps S, |dot m v|)
    hσ := StripAux.dot_sig hn
    hτ := StripAux.dot_tau n m
    hmτ := StripAux.dot_m_tau hnm
    basis := fun v => ⟨StripAux.tc n m v, StripAux.decomp hn m v⟩
    hk := F.hk
    hv₁ := F.hv₁
    hv₂ := F.hv₂
    htop := F.htop
    hW := by show H ≤ 2 * Mx + 4 * H + 1; linarith
    hW1 := by show 0 < 2 * Mx + 4 * H + 1; linarith
    hs := fun y => StripAux.Fill.sG_cases (D := D) _
    hanti := fun y h1 h2 => A.sF_shift hk hz hWc ⟨h1, h2⟩
    hpar := fun y h1 h2 => by
      obtain ⟨p1, p2, p3, p4⟩ := A.par_props hk hz hWc ⟨h1, h2⟩
      exact ⟨p1, p2.1, p2.2, p3, p4⟩
    hlam := Nat.cast_nonneg _
    hlin := fun y h1 h2 => A.LF_lin hk hz hWc hDm ⟨h1, h2⟩ }⟩

end StationaryHarmonic.Lattice.NonplanarAux
