import StationaryHarmonic.Lattice.PlanarPeriodic.Parity
import StationaryHarmonic.Lattice.PlanarPeriodic.Polyline

/-!
# Crossing parity on `Plane`

The vendored crossing parity (`Parity.lean`, from Lattice-Probability) lives on
`EuclideanSpace ℝ (Fin 2)`; it is transported to `Plane = Fin 2 → ℝ` by the identity on coordinates
(`EuclideanSpace.equiv`). For a closed chain of segments `L` and a direction `d` transverse to them,
`par d L` is constant on preconnected sets off the chain (`par_const`) and flips across an interior
point of a segment met by no other (`par_flip`).
-/

noncomputable section

namespace StationaryHarmonic.Lattice.PlanarPeriodic.PAux

open Set

/-- From `Plane` to the Euclidean plane (the identity on coordinates). -/
abbrev toE : Plane ≃L[ℝ] Parity.Plane := (EuclideanSpace.equiv (Fin 2) ℝ).symm

/-- The segments of a list, in the Euclidean plane. -/
def eL (L : List (Plane × Plane)) : List Parity.Piece := L.map fun P => (toE P.1, toE P.2)

theorem image_segment_toE (a b : Plane) : toE '' segment ℝ a b = segment ℝ (toE a) (toE b) := by
  rw [segment_eq_image', segment_eq_image', Set.image_image]
  congr 1

theorem image_openSegment_toE (a b : Plane) :
    toE '' openSegment ℝ a b = openSegment ℝ (toE a) (toE b) := by
  rw [openSegment_eq_image', openSegment_eq_image', Set.image_image]
  congr 1

theorem cover_eL (L : List (Plane × Plane)) : Parity.cover (eL L) = toE '' PolyAux.poly L := by
  simp only [Parity.cover, eL, PolyAux.poly, List.mem_map, Set.image_iUnion₂]
  ext z
  simp only [Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨_, ⟨P, hP, rfl⟩, hz⟩
    exact ⟨P, hP, by rw [image_segment_toE]; exact hz⟩
  · rintro ⟨P, hP, hz⟩
    exact ⟨_, ⟨P, hP, rfl⟩, by rw [image_segment_toE] at hz; exact hz⟩

theorem mem_cover_eL {L : List (Plane × Plane)} {z : Plane} :
    toE z ∈ Parity.cover (eL L) ↔ z ∈ PolyAux.poly L := by
  rw [cover_eL]; exact toE.injective.mem_set_image

/-- The crossing parity of `L` in the direction `d`, on `Plane`. -/
def par (d : Parity.Plane) (L : List (Plane × Plane)) (q : Plane) : ZMod 2 :=
  Parity.parity d (eL L) (toE q)

/-- A list of segments with vanishing boundary modulo two. -/
def Closed (L : List (Plane × Plane)) : Prop :=
  ∀ f : Plane → ZMod 2, (L.map fun P => f P.1 + f P.2).sum = 0

theorem isClosedChain_eL {L : List (Plane × Plane)} (h : Closed L) :
    Parity.IsClosedChain (eL L) := fun f => by
  have := h (f ∘ toE)
  simpa [eL, List.map_map, Function.comp_def] using this

/-- A direction transverse to all segments of a list of nondegenerate segments. -/
theorem exists_dir (L : List (Plane × Plane)) (hL : ∀ P ∈ L, P.1 ≠ P.2) :
    ∃ d : Parity.Plane, Parity.Plane.IsDirection d ∧
      ∀ P ∈ eL L, Parity.hgt d P.1 ≠ Parity.hgt d P.2 := by
  refine Parity.exists_direction_hgt_ne (eL L) fun P hP => ?_
  simp only [eL, List.mem_map] at hP
  obtain ⟨Q, hQ, rfl⟩ := hP
  exact fun h => hL Q hQ (toE.injective h)

/-- **The parity is constant on preconnected sets off the chain.** -/
theorem par_const {d : Parity.Plane} (hd : Parity.Plane.IsDirection d)
    {L : List (Plane × Plane)} (hL : ∀ P ∈ eL L, Parity.hgt d P.1 ≠ Parity.hgt d P.2)
    (hC : Closed L) {S : Set Plane} (hS : IsPreconnected S) (hSL : ∀ z ∈ S, z ∉ PolyAux.poly L)
    {x y : Plane} (hx : x ∈ S) (hy : y ∈ S) : par d L x = par d L y :=
  Parity.parity_eq_of_isPreconnected hd hL (isClosedChain_eL hC)
    (hS.image _ toE.continuous.continuousOn)
    (by rintro _ ⟨z, hz, rfl⟩ h; exact hSL z hz (mem_cover_eL.1 h)) ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩

/-- **The parity flips across an interior point of a segment met by no other.** -/
theorem par_flip {d : Parity.Plane} (hd : Parity.Plane.IsDirection d)
    {L₁ L₂ : List (Plane × Plane)} {a b p : Plane}
    (hL : ∀ P ∈ eL (L₁ ++ (a, b) :: L₂), Parity.hgt d P.1 ≠ Parity.hgt d P.2)
    (hp : p ∈ openSegment ℝ a b) (h1 : p ∉ PolyAux.poly L₁) (h2 : p ∉ PolyAux.poly L₂) :
    ∃ δ > 0, ∀ t : ℝ, 0 < t → t < δ →
      p - t • toE.symm d ∉ PolyAux.poly (L₁ ++ (a, b) :: L₂) ∧
      p + t • toE.symm d ∉ PolyAux.poly (L₁ ++ (a, b) :: L₂) ∧
      par d (L₁ ++ (a, b) :: L₂) (p - t • toE.symm d) =
        par d (L₁ ++ (a, b) :: L₂) (p + t • toE.symm d) + 1 := by
  have heL : eL (L₁ ++ (a, b) :: L₂) = eL L₁ ++ (toE a, toE b) :: eL L₂ := by
    simp [eL]
  rw [heL] at hL
  have hp' : toE p ∈ openSegment ℝ (toE a) (toE b) := by
    rw [← image_openSegment_toE]; exact ⟨p, hp, rfl⟩
  obtain ⟨δ, hδ, h⟩ := Parity.parity_flip hd hL hp' (fun h => h1 (mem_cover_eL.1 h))
    (fun h => h2 (mem_cover_eL.1 h))
  refine ⟨δ, hδ, fun t ht htδ => ?_⟩
  obtain ⟨k1, k2, k3⟩ := h t ht htδ
  have e1 : toE (p - t • toE.symm d) = toE p - t • d := by
    rw [map_sub, map_smul, ContinuousLinearEquiv.apply_symm_apply]
  have e2 : toE (p + t • toE.symm d) = toE p + t • d := by
    rw [map_add, map_smul, ContinuousLinearEquiv.apply_symm_apply]
  refine ⟨fun h' => k1 ?_, fun h' => k2 ?_, ?_⟩
  · rw [← heL, ← e1]; exact mem_cover_eL.2 h'
  · rw [← heL, ← e2]; exact mem_cover_eL.2 h'
  · simp only [par, heL, e1, e2]; exact k3

end StationaryHarmonic.Lattice.PlanarPeriodic.PAux
