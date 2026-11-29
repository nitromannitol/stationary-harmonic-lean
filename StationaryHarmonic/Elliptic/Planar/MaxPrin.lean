import StationaryHarmonic.Elliptic.Defs
import StationaryHarmonic.Planarity.LevelSets

/-!
# Lemma 5.1: the maximum principle

`Elliptic.comps_infinite`, used in the proofs of Lemma 5.1 and of Theorem 1.5(a): "by the maximum
principle, every component of `{h > t}` and of `{h < -t}` is infinite". A finite component `C` of `{h > t}` has a maximizer of `h`; the
maximizers in `C` are closed under neighbours (positive conductances), so they form all of `ℤ²`.
-/

noncomputable section

open Finset

namespace StationaryHarmonic.Elliptic.PlanarAux

open StationaryHarmonic.Homogenization StationaryHarmonic.Lattice StationaryHarmonic.Planarity
  StationaryHarmonic.Planarity.LevelSetsAux

/-- At a site where the `c`-harmonic `h` is at least its four neighbours, they are all equal to
it (positive conductances). -/
theorem nbrs_eq_of_le (c : Pt 2 → Fin 2 → ℝ) (hc : ∀ x j, 0 < c x j) (h : Pt 2 → ℝ) (z : Pt 2)
    (hz : condLap c h z = 0) (hle : ∀ y, ZAdj z y → h y ≤ h z) :
    ∀ y, ZAdj z y → h y = h z := by
  have hterm : ∀ j ∈ (univ : Finset (Fin 2)), c z j * (h (z + unitVec j) - h z) +
      c (z - unitVec j) j * (h (z - unitVec j) - h z) ≤ 0 := by
    intro j _
    have h1 := hle _ ⟨j, Or.inl rfl⟩
    have h2 := hle _ ⟨j, Or.inr rfl⟩
    nlinarith [hc z j, hc (z - unitVec j) j]
  have hz0 := (Finset.sum_eq_zero_iff_of_nonpos hterm).1 hz
  intro y hy
  obtain ⟨j, rfl | rfl⟩ := hy
  · have h0 := hz0 j (mem_univ _)
    have h1 := hle _ ⟨j, Or.inl rfl⟩
    have h2 := hle _ ⟨j, Or.inr rfl⟩
    have ha := hc z j
    have hb := hc (z - unitVec j) j
    have e : c z j * (h (z + unitVec j) - h z) = 0 := by nlinarith
    rcases mul_eq_zero.1 e with e | e
    · linarith
    · linarith
  · have h0 := hz0 j (mem_univ _)
    have h1 := hle _ ⟨j, Or.inl rfl⟩
    have h2 := hle _ ⟨j, Or.inr rfl⟩
    have ha := hc z j
    have hb := hc (z - unitVec j) j
    have e : c (z - unitVec j) j * (h (z - unitVec j) - h z) = 0 := by nlinarith
    rcases mul_eq_zero.1 e with e | e
    · linarith
    · linarith

/-- The maximum principle: every component of `{h > t}` is infinite. -/
theorem compOf_super_infinite (c : Pt 2 → Fin 2 → ℝ) (hc : ∀ x j, 0 < c x j) (h : Pt 2 → ℝ)
    (hh : CHarmonic c h) (t : ℝ) (x : Pt 2) (hx : t < h x) :
    (compOf {y | t < h y} x).Infinite := by
  intro hfin
  set A : Set (Pt 2) := {y | t < h y}
  set C := compOf A x
  obtain ⟨z, hzC, hzmax⟩ := Set.exists_max_image C h hfin ⟨x, mem_compOf_self _ _⟩
  have hCA : C ⊆ A := compOf_subset hx
  -- the maximizers of `h` in `C` are closed under neighbours
  set Z : Set (Pt 2) := {y | y ∈ C ∧ h y = h z}
  have hclosed : ∀ u ∈ Z, ∀ v, ZAdj u v → v ∈ (Set.univ : Set (Pt 2)) → v ∈ Z := by
    rintro u ⟨huC, hu⟩ v huv -
    have huA : t < h u := hCA huC
    have hle : ∀ y, ZAdj u y → h y ≤ h u := by
      intro y hy
      by_cases hyA : t < h y
      · rw [hu]; exact hzmax y (compOf_step hx huC hy hyA)
      · push Not at hyA; linarith
    have hv := nbrs_eq_of_le c hc h u (hh u) hle v huv
    exact ⟨compOf_step hx huC huv (show t < h v by rw [hv]; exact huA), hv.trans hu⟩
  have hsub : compOf Set.univ z ⊆ Z := compOf_subset_of_closed ⟨hzC, rfl⟩ hclosed
  have huniv : (Set.univ : Set (Pt 2)) ⊆ C := fun y _ => (hsub (lattice_rtg z y)).1
  exact Set.infinite_univ (hfin.subset huniv)

end StationaryHarmonic.Elliptic.PlanarAux

namespace StationaryHarmonic.Elliptic

open StationaryHarmonic.Homogenization StationaryHarmonic.Lattice StationaryHarmonic.Planarity
  StationaryHarmonic.Planarity.LevelSetsAux StationaryHarmonic.Elliptic.PlanarAux

/-- "By the maximum principle, every component of these two sets is infinite": for positive
conductances and a `c`-harmonic `h`, every component of `{h > t}` and of `{h < -t}` is infinite. -/
theorem comps_infinite (c : Pt 2 → Fin 2 → ℝ) (hc : ∀ x j, 0 < c x j) (h : Pt 2 → ℝ)
    (hh : CHarmonic c h) (t : ℝ) : CompsInfinite h t := by
  intro x
  refine ⟨fun hx => compOf_super_infinite c hc h hh t x hx, fun hx => ?_⟩
  have hh' : CHarmonic c (fun y => -h y) := by
    intro y
    have := hh y
    unfold condLap at this ⊢
    rw [← neg_eq_zero, ← this, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hset : {y | h y < -t} = {y | t < -h y} := by
    ext y; simp only [Set.mem_setOf_eq]; constructor <;> intro <;> linarith
  rw [hset]
  exact compOf_super_infinite c hc _ hh' t x (by linarith)

end StationaryHarmonic.Elliptic
