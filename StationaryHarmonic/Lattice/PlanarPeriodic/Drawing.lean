import StationaryHarmonic.Lattice.PlanarPeriodic.Rotation
import StationaryHarmonic.Lattice.PlanarPeriodic.ParityPlane

/-!
# Formalization, first extension: the rotation system of the drawing

The only plane topology of the proof. At a vertex, the polygonal arc of each incident edge starts
with a segment; its direction is the **initial direction** (`initDir`), and distinct edges have
distinct initial directions (D1). The **rotation of the drawing** (`drawingRotation`) orders the
neighbours of a vertex counterclockwise by the angle of their initial directions. It is
translation-invariant (D1), it separates cycles (D2: for a finite subgraph, the two darts of an
edge on a cycle lie in different faces), from which Euler's formula follows
(`RotationSystem.genus0_of_separatesCycles`), and its faces have bounded length (D3).

Both are proved by following one side of an edge arc. A simple polygonal arc is a chain of segments
(`PolyAux.chain_exists`, `Polyline.lean`); a translate of each segment slightly to its right, joined
through the angular sectors at its bends, avoids the drawing (`SecAux.side_path`, `TrAux.arc_side`).
So the corners of consecutive darts of a face lie in one face of the drawing (`CornerAux`,
`RestrAux` for the induced rotation of a subgraph). D3: such a face has at most `L` incident
vertices (`bounded_faces`), so a face has length at most `L · Δ`. D2: the crossing parity of the
polygon of a cycle through `uv` (`Parity.lean`, vendored from Lattice-Probability, transported to
`Plane` in `ParityPlane.lean`) is constant on the corners of the face of `(u, v)`, and flips across
the first segment of the arc of `vu`, between the corner of `(u, v)` and that of the predecessor of
`(v, u)`.

| Lean | Step |
| --- | --- |
| `arc`, `IsInitialDir`, `initDir`, `exists_unique_initialDir`, `initDir_injOn` | D1: initial directions |
| `angleArg`, `ccwAngle`, `drawSucc`, `drawingRotation` | D1: the rotation of the drawing |
| `drawSucc_shift` | D1: translation invariance |
| `drawingRotation_separatesCycles` | D2 (`SecAux`, `TrAux`, `RestrAux`, `CycAux`) |
| `drawingRotation_faceLength` | D3 (`SecAux`, `TrAux`, `CornerAux`, `LenAux`) |
-/

noncomputable section

open Finset

namespace StationaryHarmonic.Lattice.PlanarPeriodic

variable {V : Type}

open Classical in
/-- The arc of the edge `vw` as a set of points (empty if `v`, `w` are not adjacent). -/
def arc (G : PeriodicPlaneGraph V) (v w : V) : Set Plane :=
  if h : G.graph.Adj v w then Set.range (G.embedding.edge h) else ∅

/-- `u` is the initial direction of the arc of `vw` at `v`: a unit vector such that near `pos v` the
arc is the segment from `pos v` in the direction `u`. -/
def IsInitialDir (G : PeriodicPlaneGraph V) (v w : V) (u : Plane) : Prop :=
  ‖u‖ = 1 ∧ ∃ r : ℝ, 0 < r ∧
    arc G v w ∩ Metric.ball (G.pos v) r = (fun t : ℝ => G.pos v + t • u) '' Set.Ico 0 r

namespace DrawAux

open Metric

/-- The ray `{x₀ + t u : 0 ≤ t < r}`. -/
def ray (x₀ u : Plane) (r : ℝ) : Set Plane := (fun t : ℝ => x₀ + t • u) '' Set.Ico 0 r

theorem norm_smul_unit {u : Plane} (hu : ‖u‖ = 1) {t : ℝ} (ht : 0 ≤ t) : ‖t • u‖ = t := by
  rw [norm_smul, hu, mul_one, Real.norm_of_nonneg ht]

theorem self_mem_ray (x₀ u : Plane) {r : ℝ} (hr : 0 < r) : x₀ ∈ ray x₀ u r :=
  ⟨0, ⟨le_rfl, hr⟩, by simp⟩

theorem ray_mono (x₀ u : Plane) {r r' : ℝ} (h : r ≤ r') : ray x₀ u r ⊆ ray x₀ u r' := by
  rintro _ ⟨t, ⟨h0, h1⟩, rfl⟩; exact ⟨t, ⟨h0, lt_of_lt_of_le h1 h⟩, rfl⟩

theorem ray_subset_ball {x₀ u : Plane} (hu : ‖u‖ = 1) (r : ℝ) : ray x₀ u r ⊆ ball x₀ r := by
  rintro _ ⟨t, ⟨h0, h1⟩, rfl⟩
  rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul_unit hu h0]; exact h1

theorem mem_ray_of_dist {x₀ u z : Plane} (hu : ‖u‖ = 1) {r r' : ℝ} (hz : z ∈ ray x₀ u r')
    (hd : dist z x₀ < r) : z ∈ ray x₀ u r := by
  obtain ⟨t, ⟨h0, -⟩, rfl⟩ := hz
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul_unit hu h0] at hd
  exact ⟨t, ⟨h0, hd⟩, rfl⟩

/-- A point of a segment through `x₀` lies on one of the two halves at `x₀`. -/
theorem seg_split {p q x₀ z : Plane} (hx : x₀ ∈ segment ℝ p q) (hz : z ∈ segment ℝ p q) :
    z ∈ segment ℝ x₀ p ∨ z ∈ segment ℝ x₀ q := by
  rw [segment_eq_image'] at hx hz
  obtain ⟨θ₀, ⟨h00, h01⟩, rfl⟩ := hx
  obtain ⟨θ, ⟨h0, h1⟩, rfl⟩ := hz
  rcases le_or_gt θ θ₀ with hle | hlt
  · left
    rcases eq_or_lt_of_le h00 with h | hpos
    · subst h
      have : θ = 0 := le_antisymm hle h0
      subst this; simp
    rw [segment_eq_image']
    refine ⟨(θ₀ - θ) / θ₀, ⟨div_nonneg (by linarith) hpos.le, ?_⟩, ?_⟩
    · rw [div_le_one hpos]; linarith
    · ext i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      field_simp
      ring
  · right
    have hpos : 0 < 1 - θ₀ := by linarith
    rw [segment_eq_image']
    refine ⟨(θ - θ₀) / (1 - θ₀), ⟨div_nonneg (by linarith) hpos.le, ?_⟩, ?_⟩
    · rw [div_le_one hpos]; linarith
    · ext i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      field_simp
      ring

/-- The unit vector of `v ≠ 0`. -/
def unit (v : Plane) : Plane := ‖v‖⁻¹ • v

theorem norm_unit {v : Plane} (hv : v ≠ 0) : ‖unit v‖ = 1 := by
  rw [unit, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]

/-- A point of the half segment `[x₀, q]` near `x₀` lies on the ray towards `q`. -/
theorem mem_ray_of_seg {x₀ q z : Plane} (hq : q ≠ x₀) (hz : z ∈ segment ℝ x₀ q) {r : ℝ}
    (hd : dist z x₀ < r) : z ∈ ray x₀ (unit (q - x₀)) r := by
  have hn : 0 < ‖q - x₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hq)
  rw [segment_eq_image'] at hz
  obtain ⟨s, ⟨h0, h1⟩, rfl⟩ := hz
  refine ⟨s * ‖q - x₀‖, ⟨by positivity, ?_⟩, ?_⟩
  · rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg h0] at hd; exact hd
  · show x₀ + (s * ‖q - x₀‖) • (‖q - x₀‖⁻¹ • (q - x₀)) = x₀ + s • (q - x₀)
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ hn.ne', mul_one]

/-- A ray towards `q` of length at most `‖q - x₀‖` lies in the segment `[x₀, q]`. -/
theorem ray_subset_seg {x₀ q : Plane} (hq : q ≠ x₀) {r : ℝ} (hr : r ≤ ‖q - x₀‖) :
    ray x₀ (unit (q - x₀)) r ⊆ segment ℝ x₀ q := by
  have hn : 0 < ‖q - x₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hq)
  rintro _ ⟨t, ⟨h0, h1⟩, rfl⟩
  rw [segment_eq_image']
  refine ⟨t / ‖q - x₀‖, ⟨div_nonneg h0 hn.le, by rw [div_le_one hn]; linarith⟩, ?_⟩
  show x₀ + (t / ‖q - x₀‖) • (q - x₀) = x₀ + t • (‖q - x₀‖⁻¹ • (q - x₀))
  rw [smul_smul, div_eq_mul_inv]

/-- **The local structure of a segment** at a point: near `x₀`, the segment lies on finitely many
rays from `x₀`, contained in it. -/
theorem seg_rays (p q x₀ : Plane) : ∃ r > 0, ∃ U : Finset Plane, (∀ u ∈ U, ‖u‖ = 1) ∧
    segment ℝ p q ∩ ball x₀ r ⊆ insert x₀ (⋃ u ∈ U, ray x₀ u r) ∧
    (⋃ u ∈ U, ray x₀ u r) ⊆ segment ℝ p q := by
  classical
  by_cases hx : x₀ ∈ segment ℝ p q
  swap
  · have hcl : IsClosed (segment ℝ p q) := by
      have : IsCompact (segment ℝ p q) := by
        rw [segment_eq_image']; exact isCompact_Icc.image (by fun_prop)
      exact this.isClosed
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl x₀ hx
    refine ⟨r, hr, ∅, by simp, fun z hz => absurd hz.1 (hball hz.2), by simp⟩
  set Up : Finset Plane := if p = x₀ then ∅ else {unit (p - x₀)}
  set Uq : Finset Plane := if q = x₀ then ∅ else {unit (q - x₀)}
  set rp := if p = x₀ then 1 else ‖p - x₀‖
  set rq := if q = x₀ then 1 else ‖q - x₀‖
  have hrp : 0 < rp := by
    simp only [rp]; split_ifs with h
    · exact one_pos
    · exact norm_pos_iff.2 (sub_ne_zero.2 h)
  have hrq : 0 < rq := by
    simp only [rq]; split_ifs with h
    · exact one_pos
    · exact norm_pos_iff.2 (sub_ne_zero.2 h)
  have hpseg : p ∈ segment ℝ p q := left_mem_segment ℝ p q
  have hqseg : q ∈ segment ℝ p q := right_mem_segment ℝ p q
  refine ⟨min rp rq, lt_min hrp hrq, Up ∪ Uq, ?_, ?_, ?_⟩
  · intro u hu
    simp only [Up, Uq, Finset.mem_union] at hu
    rcases hu with hu | hu <;> split_ifs at hu with h <;> simp at hu <;> rw [hu]
    · exact norm_unit (sub_ne_zero.2 h)
    · exact norm_unit (sub_ne_zero.2 h)
  · rintro z ⟨hz, hzb⟩
    rw [mem_ball] at hzb
    rcases seg_split hx hz with h | h
    · by_cases hp : p = x₀
      · subst hp; rw [segment_same, Set.mem_singleton_iff] at h; exact Or.inl h
      · right
        refine Set.mem_biUnion (x := unit (p - x₀)) (by simp [Up, hp]) (mem_ray_of_seg hp h hzb)
    · by_cases hq : q = x₀
      · subst hq; rw [segment_same, Set.mem_singleton_iff] at h; exact Or.inl h
      · right
        refine Set.mem_biUnion (x := unit (q - x₀)) (by simp [Uq, hq]) (mem_ray_of_seg hq h hzb)
  · intro z hz
    simp only [Set.mem_iUnion, Finset.mem_union] at hz
    obtain ⟨u, hu, hzu⟩ := hz
    rcases hu with hu | hu
    · simp only [Up] at hu; split_ifs at hu with hp
      · simp at hu
      · rw [Finset.mem_singleton.1 hu] at hzu
        refine (convex_segment p q).segment_subset hx hpseg
          (ray_subset_seg hp ?_ hzu)
        have : rp = ‖p - x₀‖ := by simp [rp, hp]
        rw [← this]; exact min_le_left _ _
    · simp only [Uq] at hu; split_ifs at hu with hq
      · simp at hu
      · rw [Finset.mem_singleton.1 hu] at hzu
        refine (convex_segment p q).segment_subset hx hqseg
          (ray_subset_seg hq ?_ hzu)
        have : rq = ‖q - x₀‖ := by simp [rq, hq]
        rw [← this]; exact min_le_right _ _

/-- **The local structure of a polygonal set** at a point: near `x₀`, a finite union of segments
lies on finitely many rays from `x₀`, contained in it. -/
theorem poly_rays (L : List (Plane × Plane)) (x₀ : Plane) : ∃ r > 0, ∃ U : Finset Plane,
    (∀ u ∈ U, ‖u‖ = 1) ∧ (⋃ p ∈ L, segment ℝ p.1 p.2) ∩ ball x₀ r ⊆ insert x₀ (⋃ u ∈ U, ray x₀ u r) ∧
    (⋃ u ∈ U, ray x₀ u r) ⊆ ⋃ p ∈ L, segment ℝ p.1 p.2 := by
  classical
  induction L with
  | nil => exact ⟨1, one_pos, ∅, by simp, by simp, by simp⟩
  | cons pq L ih =>
    obtain ⟨r₁, hr₁, U₁, hU₁, h₁, h₁'⟩ := ih
    obtain ⟨r₂, hr₂, U₂, hU₂, h₂, h₂'⟩ := seg_rays pq.1 pq.2 x₀
    refine ⟨min r₁ r₂, lt_min hr₁ hr₂, U₁ ∪ U₂, fun u hu => ?_, ?_, ?_⟩
    · rcases Finset.mem_union.1 hu with hu | hu
      · exact hU₁ u hu
      · exact hU₂ u hu
    · rintro z ⟨hz, hzb⟩
      have hzb₁ : z ∈ ball x₀ r₁ := ball_subset_ball (min_le_left _ _) hzb
      have hzb₂ : z ∈ ball x₀ r₂ := ball_subset_ball (min_le_right _ _) hzb
      simp only [List.mem_cons, Set.iUnion_iUnion_eq_or_left, Set.mem_union] at hz
      have key : ∀ {U' : Finset Plane} {r' : ℝ}, (∀ u ∈ U', ‖u‖ = 1) → U' ⊆ U₁ ∪ U₂ →
          z ∈ insert x₀ (⋃ u ∈ U', ray x₀ u r') →
          z ∈ insert x₀ (⋃ u ∈ U₁ ∪ U₂, ray x₀ u (min r₁ r₂)) := by
        intro U' r' hU' hsub hz'
        rcases hz' with rfl | hz'
        · exact Or.inl rfl
        · right
          simp only [Set.mem_iUnion] at hz' ⊢
          obtain ⟨u, hu, hzu⟩ := hz'
          exact ⟨u, hsub hu, mem_ray_of_dist (hU' u hu) hzu hzb⟩
      rcases hz with hz | hz
      · exact key hU₂ Finset.subset_union_right (h₂ ⟨hz, hzb₂⟩)
      · exact key hU₁ Finset.subset_union_left (h₁ ⟨hz, hzb₁⟩)
    · intro z hz
      simp only [Set.mem_iUnion, Finset.mem_union] at hz
      obtain ⟨u, hu, hzu⟩ := hz
      simp only [List.mem_cons, Set.iUnion_iUnion_eq_or_left, Set.mem_union]
      rcases hu with hu | hu
      · right
        exact h₁' (Set.mem_biUnion hu (ray_mono x₀ u (min_le_left _ _) hzu))
      · left
        exact h₂' (Set.mem_biUnion hu (ray_mono x₀ u (min_le_right _ _) hzu))

theorem unit_smul {u : Plane} (hu : ‖u‖ = 1) {t : ℝ} (ht : 0 < t) : unit (t • u) = u := by
  rw [unit, norm_smul_unit hu ht.le, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]

/-- **A simple polygonal arc has one direction at its start.** If an injective path `γ` from `x₀`
has polygonal range, all its points near `x₀` lie on one ray from `x₀`. -/
theorem arc_one_dir {y : Plane} {x₀ : Plane} (γ : Path x₀ y) (hγ : Function.Injective γ)
    {r : ℝ} (hr : 0 < r) {U : Finset Plane} (hU : ∀ u ∈ U, ‖u‖ = 1)
    (hsub : Set.range γ ∩ ball x₀ r ⊆ insert x₀ (⋃ u ∈ U, ray x₀ u r))
    (hsup : (⋃ u ∈ U, ray x₀ u r) ⊆ Set.range γ) :
    ∀ u₁ ∈ U, ∀ u₂ ∈ U, u₁ = u₂ := by
  classical
  have hext : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ s' ∈ Set.Icc (0 : ℝ) 1, γ.extend s = γ.extend s' →
      s = s' := by
    intro s hs s' hs' h
    rw [Path.extend_apply γ hs, Path.extend_apply γ hs'] at h
    exact congrArg Subtype.val (hγ h)
  have h0 : γ.extend 0 = x₀ := γ.extend_zero
  have hrange : Set.range γ = γ.extend '' Set.Icc 0 1 :=
    (γ.image_extend_of_subset le_rfl).symm
  intro u₁ hu₁ u₂ hu₂
  by_contra hne
  -- the directions of `U` other than `u₁` are at distance at least `ε` from `u₁`
  set D := (U.erase u₁).image fun u => dist u u₁
  have hD : D.Nonempty := ⟨_, Finset.mem_image.2 ⟨u₂, Finset.mem_erase.2 ⟨Ne.symm hne, hu₂⟩, rfl⟩⟩
  set ε := D.min' hD
  have hε : 0 < ε := by
    obtain ⟨u, hu, hεu⟩ := Finset.mem_image.1 (D.min'_mem hD)
    show 0 < D.min' hD
    rw [← hεu]; exact dist_pos.2 (Finset.mem_erase.1 hu).1
  have hεle : ∀ u ∈ U, u ≠ u₁ → ε ≤ dist u u₁ := fun u hu hne' =>
    D.min'_le _ (Finset.mem_image.2 ⟨u, Finset.mem_erase.2 ⟨hne', hu⟩, rfl⟩)
  -- `γ` stays in the ball for small parameters
  obtain ⟨δ, hδ, hδb⟩ := Metric.continuous_iff.1 γ.continuous_extend 0 r hr
  set δ' := min δ 1
  have hδ' : 0 < δ' := lt_min hδ one_pos
  -- the points of the arc near `x₀` have small parameters
  have hK : IsCompact (γ.extend '' Set.Icc δ' 1) := isCompact_Icc.image γ.continuous_extend
  have hx₀K : x₀ ∉ γ.extend '' Set.Icc δ' 1 := by
    rintro ⟨s, ⟨hs1, hs2⟩, hs⟩
    have := hext s ⟨hδ'.le.trans hs1, hs2⟩ 0 ⟨le_rfl, zero_le_one⟩ (hs.trans h0.symm)
    linarith
  obtain ⟨r', hr', hr'K⟩ := Metric.isOpen_iff.1 hK.isClosed.isOpen_compl x₀ hx₀K
  have hsmall : ∀ s ∈ Set.Icc (0 : ℝ) 1, dist (γ.extend s) x₀ < r' → s < δ' := by
    intro s hs hd
    by_contra hle
    push Not at hle
    exact hr'K hd ⟨s, ⟨hle, hs.2⟩, rfl⟩
  -- the direction of a point of the arc near `x₀`
  have hdir : ∀ s, 0 < s → s < δ' → ∃ u ∈ U, unit (γ.extend s - x₀) = u := by
    intro s hs0 hsδ
    have hsI : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs0.le, hsδ.le.trans (min_le_right _ _)⟩
    have hball : γ.extend s ∈ ball x₀ r := by
      have := hδb s (by rw [Real.dist_eq, sub_zero, abs_of_pos hs0]; exact hsδ.trans_le (min_le_left _ _))
      rwa [h0] at this
    have hne0 : γ.extend s ≠ x₀ := fun h => by
      have := hext s hsI 0 ⟨le_rfl, zero_le_one⟩ (h.trans h0.symm); linarith
    rcases hsub ⟨hrange ▸ ⟨s, hsI, rfl⟩, hball⟩ with h | h
    · exact absurd h hne0
    · simp only [Set.mem_iUnion] at h
      obtain ⟨u, hu, t, ⟨ht0, -⟩, ht⟩ := h
      have htpos : 0 < t := by
        rcases eq_or_lt_of_le ht0 with h | h
        · subst h; simp at ht; exact absurd ht.symm hne0
        · exact h
      refine ⟨u, hu, ?_⟩
      rw [← ht, add_sub_cancel_left, unit_smul (hU u hu) htpos]
  -- the parameters of two points on the rays of `u₁` and `u₂`
  have hpt : ∀ u ∈ U, ∃ s, 0 < s ∧ s < δ' ∧ unit (γ.extend s - x₀) = u := by
    intro u hu
    set t₀ := min r r' / 2
    have ht₀ : 0 < t₀ := by positivity
    have hz : x₀ + t₀ • u ∈ Set.range γ :=
      hsup (Set.mem_biUnion hu ⟨t₀, ⟨ht₀.le, by simp only [t₀]; linarith [min_le_left r r']⟩, rfl⟩)
    rw [hrange] at hz
    obtain ⟨s, hsI, hs⟩ := hz
    have hd : dist (γ.extend s) x₀ = t₀ := by
      rw [hs, dist_eq_norm, add_sub_cancel_left, norm_smul_unit (hU u hu) ht₀.le]
    have hsδ := hsmall s hsI (by rw [hd]; simp only [t₀]; linarith [min_le_right r r'])
    have hs0 : 0 < s := by
      rcases eq_or_lt_of_le hsI.1 with h | h
      · subst h; rw [h0] at hd; simp at hd; linarith
      · exact h
    exact ⟨s, hs0, hsδ, by rw [hs, add_sub_cancel_left, unit_smul (hU u hu) ht₀]⟩
  obtain ⟨s₁, hs₁, hs₁δ, hs₁u⟩ := hpt u₁ hu₁
  obtain ⟨s₂, hs₂, hs₂δ, hs₂u⟩ := hpt u₂ hu₂
  -- the intermediate value theorem for the distance of the direction to `u₁`
  set F : ℝ → ℝ := fun s => dist (unit (γ.extend s - x₀)) u₁
  have hsub' : Set.uIcc s₁ s₂ ⊆ Set.Ioo 0 δ' := by
    intro s hs
    rw [Set.mem_uIcc] at hs
    constructor <;> rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
  have hFc : ContinuousOn F (Set.uIcc s₁ s₂) := by
    have hne : ∀ s ∈ Set.uIcc s₁ s₂, ‖γ.extend s - x₀‖ ≠ 0 := by
      intro s hs
      obtain ⟨u, hu, hu'⟩ := hdir s (hsub' hs).1 (hsub' hs).2
      intro h0'
      have : unit (γ.extend s - x₀) = 0 := by rw [unit, h0', inv_zero, zero_smul]
      rw [this] at hu'
      have := hU u hu; rw [← hu', norm_zero] at this; exact zero_ne_one this
    show ContinuousOn ((fun z => dist z u₁) ∘ fun s => unit (γ.extend s - x₀)) _
    refine (continuous_id.dist continuous_const).comp_continuousOn ?_
    refine ContinuousOn.smul (ContinuousOn.inv₀ ?_ hne) ?_
    · exact (γ.continuous_extend.sub continuous_const).norm.continuousOn
    · exact (γ.continuous_extend.sub continuous_const).continuousOn
  have hivt := intermediate_value_uIcc hFc
  have hF1 : F s₁ = 0 := by simp only [F, hs₁u, dist_self]
  have hF2 : ε ≤ F s₂ := by simp only [F, hs₂u]; exact hεle u₂ hu₂ (Ne.symm hne)
  obtain ⟨s, hs, hFs⟩ := hivt (show ε / 2 ∈ Set.uIcc (F s₁) (F s₂) by
    rw [hF1, Set.mem_uIcc]; left; constructor <;> linarith)
  obtain ⟨u, hu, hu'⟩ := hdir s (hsub' hs).1 (hsub' hs).2
  simp only [F, hu'] at hFs
  by_cases huu : u = u₁
  · rw [huu, dist_self] at hFs; linarith
  · have := hεle u hu huu; linarith

end DrawAux

/-- **D1.** The arc of an edge has a unique initial direction at each endpoint. -/
theorem exists_unique_initialDir (G : PeriodicPlaneGraph V) {v w : V} (h : G.graph.Adj v w) :
    ∃! u, IsInitialDir G v w u := by
  classical
  have harc : arc G v w = Set.range (G.embedding.edge h) := by simp only [arc, dif_pos h]
  set γ := G.embedding.edge h
  have hx₀ : G.embedding.pos v = G.pos v := by rw [G.embedding_pos]
  have hγ := G.embedding.edge_injective h
  obtain ⟨L, hL⟩ := G.embedding.edge_polygonal h
  -- existence
  have hex : ∃ u, IsInitialDir G v w u := by
    obtain ⟨r, hr, U, hU, hsub, hsup⟩ := DrawAux.poly_rays L (G.embedding.pos v)
    rw [← hL] at hsub hsup
    have hone := DrawAux.arc_one_dir γ hγ hr hU hsub hsup
    have hUne : U.Nonempty := by
      by_contra hU0
      rw [Finset.not_nonempty_iff_eq_empty] at hU0
      subst hU0
      obtain ⟨δ, hδ, hδb⟩ := Metric.continuous_iff.1 γ.continuous_extend 0 r hr
      set s := min δ 1 / 2
      have hs0 : 0 < s := by positivity
      have hsI : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs0.le, by simp only [s]; linarith [min_le_right δ 1]⟩
      have hsδ : |s| < δ := by
        rw [abs_of_pos hs0]; simp only [s]; linarith [min_le_left δ 1, min_le_right δ 1]
      have hb := hδb s (by rw [Real.dist_eq, sub_zero]; exact hsδ)
      rw [γ.extend_zero] at hb
      have hmem := hsub ⟨(γ.image_extend_of_subset le_rfl) ▸ ⟨s, hsI, rfl⟩, hb⟩
      rcases hmem with hmem | hmem
      · have he : γ.extend s = γ.extend 0 := by rw [γ.extend_zero]; exact hmem
        rw [Path.extend_apply γ hsI, Path.extend_apply γ ⟨le_rfl, zero_le_one⟩] at he
        have := congrArg Subtype.val (hγ he)
        simp only at this; linarith
      · simp at hmem
    obtain ⟨u, hu⟩ := hUne
    refine ⟨u, hU u hu, r, hr, ?_⟩
    rw [harc, ← hx₀]
    ext z
    constructor
    · intro hz
      rcases hsub hz with h | h
      · rw [h]; exact DrawAux.self_mem_ray _ _ hr
      · simp only [Set.mem_iUnion] at h
        obtain ⟨u', hu', hz'⟩ := h
        rw [hone u' hu' u hu] at hz'; exact hz'
    · intro hz
      exact ⟨hsup (Set.mem_biUnion hu hz), DrawAux.ray_subset_ball (hU u hu) r hz⟩
  -- uniqueness
  obtain ⟨u, hu⟩ := hex
  refine ⟨u, hu, fun u' hu' => ?_⟩
  obtain ⟨hn, r, hr, hur⟩ := hu
  obtain ⟨hn', r', hr', hur'⟩ := hu'
  set t := min r r' / 2
  have ht : 0 < t := by positivity
  have h1 : G.pos v + t • u' ∈ arc G v w ∩ Metric.ball (G.pos v) r' :=
    hur' ▸ ⟨t, ⟨ht.le, by simp only [t]; linarith [min_le_right r r']⟩, rfl⟩
  have h2 : G.pos v + t • u' ∈ arc G v w ∩ Metric.ball (G.pos v) r := by
    refine ⟨h1.1, ?_⟩
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, DrawAux.norm_smul_unit hn' ht.le]
    simp only [t]; linarith [min_le_left r r']
  rw [hur] at h2
  obtain ⟨t', ⟨ht'0, -⟩, ht'⟩ := h2
  have hnorm := congrArg (fun z => ‖z - G.pos v‖) ht'
  simp only [add_sub_cancel_left, DrawAux.norm_smul_unit hn ht'0,
    DrawAux.norm_smul_unit hn' ht.le] at hnorm
  rw [hnorm] at ht'
  have := add_left_cancel ht'
  exact (smul_right_injective _ ht.ne' this).symm

open Classical in
/-- The initial direction of the arc of `vw` at `v` (`0` if `v`, `w` are not adjacent). -/
def initDir (G : PeriodicPlaneGraph V) (v w : V) : Plane :=
  if h : ∃ u, IsInitialDir G v w u then Classical.choose h else 0

/-- **D1.** Distinct edges at a vertex have distinct initial directions (their arcs meet only at the
vertex). -/
theorem initDir_injOn (G : PeriodicPlaneGraph V) (v : V) :
    Set.InjOn (initDir G v) (G.graph.neighborSet v) := by
  intro w₁ hw₁ w₂ hw₂ heq
  simp only [SimpleGraph.mem_neighborSet] at hw₁ hw₂
  by_contra hne
  have hdir : ∀ {w}, G.graph.Adj v w → IsInitialDir G v w (initDir G v w) := fun {w} hw => by
    have hex : ∃ u, IsInitialDir G v w u := (exists_unique_initialDir G hw).exists
    simp only [initDir, dif_pos hex]; exact Classical.choose_spec hex
  obtain ⟨hn, r₁, hr₁, h₁⟩ := hdir hw₁
  obtain ⟨-, r₂, hr₂, h₂⟩ := hdir hw₂
  rw [heq] at h₁ hn
  set u := initDir G v w₂
  set r := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  have hmem : ∀ t, 0 < t → t < r → G.pos v + t • u ∈
      Set.range (G.embedding.edge hw₁) ∩ Set.range (G.embedding.edge hw₂) := by
    intro t ht htr
    have m₁ : G.pos v + t • u ∈ arc G v w₁ ∩ Metric.ball (G.pos v) r₁ :=
      h₁ ▸ ⟨t, ⟨ht.le, htr.trans_le (min_le_left _ _)⟩, rfl⟩
    have m₂ : G.pos v + t • u ∈ arc G v w₂ ∩ Metric.ball (G.pos v) r₂ :=
      h₂ ▸ ⟨t, ⟨ht.le, htr.trans_le (min_le_right _ _)⟩, rfl⟩
    simp only [arc, dif_pos hw₁, dif_pos hw₂] at m₁ m₂
    exact ⟨m₁.1, m₂.1⟩
  have hint := G.embedding.edge_inter hw₁ hw₂ (by
    rintro (⟨-, h⟩ | ⟨h, -⟩)
    · exact hne h
    · exact hw₂.ne h)
  have hpos : ∀ t, 0 < t → t < r → G.pos v + t • u = G.pos w₁ := by
    intro t ht htr
    have := (hint (hmem t ht htr)).1
    rw [G.embedding_pos] at this
    rcases this with h | h
    · exfalso
      have := congrArg (fun z => ‖z - G.pos v‖) h
      simp only [add_sub_cancel_left, sub_self, norm_zero, DrawAux.norm_smul_unit hn ht.le] at this
      linarith
    · exact h
  have e := (hpos (r / 3) (by positivity) (by linarith)).trans
    (hpos (r / 2) (by positivity) (by linarith)).symm
  have := congrArg (fun z => ‖z - G.pos v‖) e
  simp only [add_sub_cancel_left, DrawAux.norm_smul_unit hn (by positivity : (0:ℝ) ≤ r / 3),
    DrawAux.norm_smul_unit hn (by positivity : (0:ℝ) ≤ r / 2)] at this
  linarith

/-- The argument of a vector of the plane, in `(-π, π]`. -/
def angleArg (u : Plane) : ℝ := Complex.arg (⟨u 0, u 1⟩ : ℂ)

/-- The counterclockwise angle from `u` to `u'`, in `(0, 2π]` (it is `2π` when the arguments agree). -/
def ccwAngle (u u' : Plane) : ℝ := toIocMod Real.two_pi_pos 0 (angleArg u' - angleArg u)

namespace AngleAux

theorem cc_eq (u u' : Plane) : ∃ z : ℤ, angleArg u' - angleArg u =
    ccwAngle u u' + z • (2 * Real.pi) := by
  obtain ⟨-, z, hz⟩ := (toIocMod_eq_iff Real.two_pi_pos).1 (rfl : ccwAngle u u' = _)
  exact ⟨z, hz⟩

theorem cc_mem (u u' : Plane) : ccwAngle u u' ∈ Set.Ioc 0 (2 * Real.pi) := by
  have := toIocMod_mem_Ioc Real.two_pi_pos 0 (angleArg u' - angleArg u)
  rw [zero_add] at this; exact this

theorem arg_bounds (u : Plane) : -Real.pi < angleArg u ∧ angleArg u ≤ Real.pi :=
  ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩

theorem cc_self (u : Plane) : ccwAngle u u = 2 * Real.pi := by
  rw [ccwAngle, sub_self, toIocMod_eq_iff]
  refine ⟨by simp [Real.pi_pos], -1, by simp⟩

theorem cc_lt {u u' : Plane} (h : angleArg u ≠ angleArg u') : ccwAngle u u' < 2 * Real.pi := by
  obtain ⟨z, hz⟩ := cc_eq u u'
  have hm := cc_mem u u'
  have h1 := arg_bounds u
  have h2 := arg_bounds u'
  rcases lt_or_eq_of_le hm.2 with hlt | heq
  · exact hlt
  exfalso
  rw [heq] at hz
  have hpi := Real.pi_pos
  have hz1 : (z : ℝ) * (2 * Real.pi) = angleArg u' - angleArg u - 2 * Real.pi := by
    rw [hz, zsmul_eq_mul]; ring
  have hzlt : (z : ℝ) < 0 := by
    by_contra hge; push Not at hge; nlinarith
  have hzgt : (-2 : ℝ) < z := by
    by_contra hle; push Not at hle; nlinarith
  have hz' : z = -1 := by
    have h1 : z < 0 := by exact_mod_cast hzlt
    have h2 : -2 < z := by exact_mod_cast hzgt
    omega
  rw [hz'] at hz1
  push_cast at hz1
  exact h (by linarith)

/-- Additivity of the counterclockwise angle modulo `2π`. -/
theorem cc_add (u u' u'' : Plane) : ccwAngle u u'' = ccwAngle u u' + ccwAngle u' u'' ∨
    ccwAngle u u'' = ccwAngle u u' + ccwAngle u' u'' - 2 * Real.pi := by
  obtain ⟨z₁, h₁⟩ := cc_eq u u'
  obtain ⟨z₂, h₂⟩ := cc_eq u' u''
  obtain ⟨z₃, h₃⟩ := cc_eq u u''
  have m₁ := cc_mem u u'
  have m₂ := cc_mem u' u''
  have m₃ := cc_mem u u''
  have hpi := Real.pi_pos
  have hk : ccwAngle u u'' - (ccwAngle u u' + ccwAngle u' u'') =
      ((z₁ + z₂ - z₃ : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast; simp only [zsmul_eq_mul] at h₁ h₂ h₃; linarith
  have hlo : (-2 : ℝ) < ((z₁ + z₂ - z₃ : ℤ) : ℝ) := by
    by_contra hle; push Not at hle
    nlinarith [m₁.1, m₂.1, m₃.1, m₁.2, m₂.2, m₃.2]
  have hhi : ((z₁ + z₂ - z₃ : ℤ) : ℝ) < 1 := by
    by_contra hle; push Not at hle
    nlinarith [m₁.1, m₂.1, m₃.1, m₁.2, m₂.2, m₃.2]
  have hlo' : -2 < z₁ + z₂ - z₃ := by exact_mod_cast hlo
  have hhi' : z₁ + z₂ - z₃ < 1 := by exact_mod_cast hhi
  rcases (show z₁ + z₂ - z₃ = 0 ∨ z₁ + z₂ - z₃ = -1 by omega) with h | h
  · left; rw [h] at hk; push_cast at hk; linarith
  · right; rw [h] at hk; push_cast at hk; linarith

theorem cc_swap {u u' : Plane} (h : angleArg u ≠ angleArg u') :
    ccwAngle u u' + ccwAngle u' u = 2 * Real.pi := by
  rcases cc_add u u' u with h1 | h1
  · rw [cc_self] at h1; linarith
  · rw [cc_self] at h1
    have := cc_lt h
    have := (cc_mem u' u).2
    linarith

/-- The argument determines a unit vector (sup norm). -/
theorem eq_of_arg_eq {u u' : Plane} (hu : ‖u‖ = 1) (hu' : ‖u'‖ = 1)
    (h : angleArg u = angleArg u') : u = u' := by
  have hne : ∀ w : Plane, ‖w‖ = 1 → (⟨w 0, w 1⟩ : ℂ) ≠ 0 := by
    intro w hw h0
    have h00 : w 0 = 0 := congrArg Complex.re h0
    have h01 : w 1 = 0 := congrArg Complex.im h0
    have : w = 0 := by ext i; fin_cases i <;> simp [h00, h01]
    rw [this, norm_zero] at hw; exact zero_ne_one hw
  have := (Complex.arg_eq_arg_iff (hne u hu) (hne u' hu')).1 h
  set lam := ‖(⟨u' 0, u' 1⟩ : ℂ)‖ / ‖(⟨u 0, u 1⟩ : ℂ)‖
  have hlam : 0 ≤ lam := by positivity
  rw [← Complex.ofReal_div] at this
  have e0 : u' 0 = lam * u 0 := by
    have h' := congrArg Complex.re this
    rw [Complex.re_ofReal_mul] at h'; exact h'.symm
  have e1 : u' 1 = lam * u 1 := by
    have h' := congrArg Complex.im this
    rw [Complex.im_ofReal_mul] at h'; exact h'.symm
  have hsm : u' = lam • u := by ext i; fin_cases i <;> simp [e0, e1]
  have : ‖u'‖ = lam := by rw [hsm, norm_smul, hu, mul_one, Real.norm_of_nonneg hlam]
  rw [hu'] at this
  rw [hsm, ← this, one_smul]

/-- The counterclockwise angle from a fixed direction determines the argument. -/
theorem arg_eq_of_cc_eq {u y y' : Plane} (h : ccwAngle u y = ccwAngle u y') :
    angleArg y = angleArg y' := by
  obtain ⟨z₁, h₁⟩ := cc_eq u y
  obtain ⟨z₂, h₂⟩ := cc_eq u y'
  have b1 := arg_bounds y
  have b2 := arg_bounds y'
  have hpi := Real.pi_pos
  have hk : angleArg y - angleArg y' = ((z₁ - z₂ : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast; simp only [zsmul_eq_mul] at h₁ h₂; rw [h] at h₁; linarith
  have hlo : (-1 : ℝ) < ((z₁ - z₂ : ℤ) : ℝ) := by
    by_contra hle; push Not at hle; nlinarith
  have hhi : ((z₁ - z₂ : ℤ) : ℝ) < 1 := by
    by_contra hle; push Not at hle; nlinarith
  have : z₁ - z₂ = 0 := by
    have h1 : -1 < z₁ - z₂ := by exact_mod_cast hlo
    have h2 : z₁ - z₂ < 1 := by exact_mod_cast hhi
    omega
  rw [this] at hk; push_cast at hk; linarith

end AngleAux

open Classical in
/-- The successor of `w` at `v` in the rotation of the drawing: the neighbour whose initial
direction comes first counterclockwise after that of `w` (`w` itself if `v` has degree one). -/
def drawSucc (G : PeriodicPlaneGraph V) (v w : V) : V :=
  if h : (G.graph.neighborFinset v).Nonempty then
    Classical.choose ((G.graph.neighborFinset v).exists_min_image
      (fun w' => ccwAngle (initDir G v w) (initDir G v w')) h)
  else w

namespace RotAux

theorem initDir_spec (G : PeriodicPlaneGraph V) {v w : V} (hw : G.graph.Adj v w) :
    IsInitialDir G v w (initDir G v w) := by
  have hex : ∃ u, IsInitialDir G v w u := (exists_unique_initialDir G hw).exists
  simp only [initDir, dif_pos hex]; exact Classical.choose_spec hex

theorem arg_ne (G : PeriodicPlaneGraph V) {v y y' : V} (hy : G.graph.Adj v y)
    (hy' : G.graph.Adj v y') (hne : y ≠ y') :
    angleArg (initDir G v y) ≠ angleArg (initDir G v y') := fun h =>
  hne (initDir_injOn G v hy hy' (AngleAux.eq_of_arg_eq (initDir_spec G hy).1
    (initDir_spec G hy').1 h))

open Classical in
theorem drawSucc_spec' (G : PeriodicPlaneGraph V) {v w w₀ : V} (hw : G.graph.Adj v w₀) :
    G.graph.Adj v (drawSucc G v w) ∧ ∀ y, G.graph.Adj v y →
      ccwAngle (initDir G v w) (initDir G v (drawSucc G v w)) ≤
        ccwAngle (initDir G v w) (initDir G v y) := by
  have hne : (G.graph.neighborFinset v).Nonempty :=
    ⟨w₀, (SimpleGraph.mem_neighborFinset _ _ _).2 hw⟩
  have hspec := Classical.choose_spec ((G.graph.neighborFinset v).exists_min_image
    (fun w' => ccwAngle (initDir G v w) (initDir G v w')) hne)
  simp only [drawSucc, dif_pos hne]
  exact ⟨(SimpleGraph.mem_neighborFinset _ _ _).1 hspec.1,
    fun y hy => hspec.2 y ((SimpleGraph.mem_neighborFinset _ _ _).2 hy)⟩

theorem drawSucc_spec (G : PeriodicPlaneGraph V) {v w : V} (hw : G.graph.Adj v w) :
    G.graph.Adj v (drawSucc G v w) ∧ ∀ y, G.graph.Adj v y →
      ccwAngle (initDir G v w) (initDir G v (drawSucc G v w)) ≤
        ccwAngle (initDir G v w) (initDir G v y) := drawSucc_spec' G hw

/-- The successor is the unique neighbour of minimal counterclockwise angle. -/
theorem drawSucc_unique (G : PeriodicPlaneGraph V) {v w y : V}
    (hy : G.graph.Adj v y) (hmin : ∀ y', G.graph.Adj v y' →
      ccwAngle (initDir G v w) (initDir G v y) ≤ ccwAngle (initDir G v w) (initDir G v y')) :
    drawSucc G v w = y := by
  obtain ⟨hs, hsmin⟩ := drawSucc_spec' G (w := w) hy
  by_contra hne
  have h1 := hsmin y hy
  have h2 := hmin _ hs
  exact arg_ne G hs hy hne (AngleAux.arg_eq_of_cc_eq (le_antisymm h1 h2))

theorem shift_back' (G : PeriodicPlaneGraph V) (z : Pt 2) (w : V) :
    G.shift z (G.shift (-z) w) = w := by
  rw [← G.shift_add, add_neg_cancel, G.shift_zero]

theorem initDir_not_adj (G : PeriodicPlaneGraph V) {v w : V} (hw : ¬ G.graph.Adj v w) :
    initDir G v w = 0 := by
  have hno : ¬ ∃ u, IsInitialDir G v w u := by
    rintro ⟨u, -, r, hr, h⟩
    simp only [arc, dif_neg hw, Set.empty_inter] at h
    have : G.pos v ∈ (fun t : ℝ => G.pos v + t • u) '' Set.Ico 0 r := ⟨0, ⟨le_rfl, hr⟩, by simp⟩
    rw [← h] at this; exact this
  simp only [initDir, dif_neg hno]

/-- The initial directions are invariant under the translations. -/
theorem initDir_shift (G : PeriodicPlaneGraph V) (z : Pt 2) {v w : V} (hw : G.graph.Adj v w) :
    initDir G (G.shift z v) (G.shift z w) = initDir G v w := by
  have hw' : G.graph.Adj (G.shift z v) (G.shift z w) := (G.shift_adj z v w).2 hw
  set τ : Plane → Plane := fun p => p + G.period (fun i => (z i : ℝ))
  have harc : arc G (G.shift z v) (G.shift z w) = τ '' arc G v w := by
    simp only [arc, dif_pos hw, dif_pos hw']
    exact G.edge_shift z v w hw
  obtain ⟨hn, r, hr, hu⟩ := initDir_spec G hw
  have key : IsInitialDir G (G.shift z v) (G.shift z w) (initDir G v w) := by
    refine ⟨hn, r, hr, ?_⟩
    rw [harc, G.pos_shift]
    ext q
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hb⟩
      have hb' : p ∈ Metric.ball (G.pos v) r := by
        rw [Metric.mem_ball, dist_eq_norm] at hb ⊢
        simpa [τ, add_sub_add_right_eq_sub] using hb
      have hmem : p ∈ (fun t : ℝ => G.pos v + t • initDir G v w) '' Set.Ico 0 r := by
        rw [← hu]; exact ⟨hp, hb'⟩
      obtain ⟨t, ht, htp⟩ := hmem
      refine ⟨t, ht, ?_⟩
      simp only [τ, ← htp]; abel
    · rintro ⟨t, ht, rfl⟩
      have hm : G.pos v + t • initDir G v w ∈ arc G v w ∩ Metric.ball (G.pos v) r := by
        rw [hu]; exact ⟨t, ht, rfl⟩
      refine ⟨⟨_, hm.1, by simp only [τ]; abel⟩, ?_⟩
      have := hm.2
      rw [Metric.mem_ball, dist_eq_norm] at this ⊢
      simpa [add_sub_add_right_eq_sub, add_comm, add_left_comm, add_assoc] using this
  exact ((exists_unique_initialDir G hw').unique (initDir_spec G hw') key)

end RotAux

/-- **D1.** The rotation of the drawing. -/
def drawingRotation (G : PeriodicPlaneGraph V) : RotationSystem G.graph where
  succ := drawSucc G
  succ_adj := fun v w hw => (RotAux.drawSucc_spec G hw).1
  succ_injOn := by
    intro v w₁ hw₁ w₂ hw₂ heq
    simp only [SimpleGraph.mem_neighborSet] at hw₁ hw₂
    by_contra hne
    have h₁ := RotAux.drawSucc_spec G hw₁
    have h₂ := RotAux.drawSucc_spec G hw₂
    set s := drawSucc G v w₂
    rw [heq] at h₁
    have hlt := AngleAux.cc_lt (RotAux.arg_ne G hw₁ hw₂ hne)
    have hsw := AngleAux.cc_swap (RotAux.arg_ne G hw₁ hw₂ hne)
    have e1 := h₁.2 w₂ hw₂
    have e2 := h₂.2 w₁ hw₁
    have m1 := AngleAux.cc_mem (initDir G v w₁) (initDir G v s)
    have m2 := AngleAux.cc_mem (initDir G v w₂) (initDir G v s)
    have ma := AngleAux.cc_mem (initDir G v w₁) (initDir G v w₂)
    by_cases hs1 : s = w₁
    · rw [hs1, AngleAux.cc_self] at e1; linarith
    by_cases hs2 : s = w₂
    · rw [hs2, AngleAux.cc_self] at e2; linarith [ma.1]
    rcases AngleAux.cc_add (initDir G v w₁) (initDir G v w₂) (initDir G v s) with h | h
    · linarith [m2.1]
    · linarith [m1.1, m2.2]
  cycle := by
    classical
    intro v x y hx hy
    by_contra hno
    push Not at hno
    have hiter : ∀ k, G.graph.Adj v ((drawSucc G v)^[k] x) := by
      intro k
      induction k with
      | zero => exact hx
      | succ k ih => rw [Function.iterate_succ_apply']; exact (RotAux.drawSucc_spec G ih).1
    set O := (G.graph.neighborFinset v).filter fun o => ∃ k, (drawSucc G v)^[k] x = o
    have hO : O.Nonempty := ⟨x, Finset.mem_filter.2
      ⟨(SimpleGraph.mem_neighborFinset _ _ _).2 hx, 0, rfl⟩⟩
    obtain ⟨o, ho, hmin⟩ := O.exists_min_image
      (fun o => ccwAngle (initDir G v o) (initDir G v y)) hO
    obtain ⟨hoN, k, hk⟩ := Finset.mem_filter.1 ho
    have hoA : G.graph.Adj v o := (SimpleGraph.mem_neighborFinset _ _ _).1 hoN
    have hsA := (RotAux.drawSucc_spec G hoA).1
    have hsO : drawSucc G v o ∈ O := Finset.mem_filter.2
      ⟨(SimpleGraph.mem_neighborFinset _ _ _).2 hsA, k + 1, by
        rw [Function.iterate_succ_apply', hk]⟩
    have hyo : o ≠ y := fun h => hno k (hk.trans h)
    have hys : drawSucc G v o ≠ y := fun h => hno (k + 1) (by
      rw [Function.iterate_succ_apply', hk, h])
    have hlt := AngleAux.cc_lt (RotAux.arg_ne G hoA hy hyo)
    have hlt' := AngleAux.cc_lt (RotAux.arg_ne G hsA hy hys)
    have hsp := (RotAux.drawSucc_spec G hoA).2 y hy
    have hm := hmin _ hsO
    by_cases hso : drawSucc G v o = o
    · rw [hso, AngleAux.cc_self] at hsp; linarith
    have m1 := AngleAux.cc_mem (initDir G v o) (initDir G v (drawSucc G v o))
    rcases AngleAux.cc_add (initDir G v o) (initDir G v (drawSucc G v o)) (initDir G v y) with h | h
    · linarith [m1.1]
    · linarith

/-- **D1.** The rotation of the drawing commutes with the translations. -/
theorem drawSucc_shift (G : PeriodicPlaneGraph V) (z : Pt 2) (v w : V) :
    drawSucc G (G.shift z v) (G.shift z w) = G.shift z (drawSucc G v w) := by
  classical
  have hid : initDir G (G.shift z v) (G.shift z w) = initDir G v w := by
    by_cases hw : G.graph.Adj v w
    · exact RotAux.initDir_shift G z hw
    · rw [RotAux.initDir_not_adj G hw,
        RotAux.initDir_not_adj G fun h => hw ((G.shift_adj z v w).1 h)]
  by_cases hne : ∃ w₀, G.graph.Adj v w₀
  · obtain ⟨w₀, hw₀⟩ := hne
    obtain ⟨hs, hsmin⟩ := RotAux.drawSucc_spec' G (w := w) hw₀
    refine RotAux.drawSucc_unique G ((G.shift_adj z v _).2 hs) fun y' hy' => ?_
    have hy'' : G.graph.Adj v (G.shift (-z) y') := by
      rw [← G.shift_adj z, RotAux.shift_back']; exact hy'
    have := hsmin _ hy''
    rw [hid, RotAux.initDir_shift G z hs]
    rw [← RotAux.shift_back' G z y', RotAux.initDir_shift G z hy'']
    exact this
  · push Not at hne
    have hne' : ¬ (G.graph.neighborFinset (G.shift z v)).Nonempty := by
      rintro ⟨y, hy⟩
      rw [SimpleGraph.mem_neighborFinset] at hy
      apply hne (G.shift (-z) y)
      rw [← G.shift_adj z, RotAux.shift_back']; exact hy
    have hne'' : ¬ (G.graph.neighborFinset v).Nonempty := by
      rintro ⟨y, hy⟩; exact hne y ((SimpleGraph.mem_neighborFinset _ _ _).1 hy)
    simp only [drawSucc, dif_neg hne', dif_neg hne'']

namespace SecAux

open Metric Filter Topology

/-- The (Euclidean) unit vector of angle `φ`. -/
def dirv (φ : ℝ) : Plane := ![Real.cos φ, Real.sin φ]

/-- The open sector at `P` of the points at distance less than `r` whose direction lies strictly
between `u` and the angle `θ` counterclockwise from `u`. -/
def sec (P u : Plane) (θ r : ℝ) : Set Plane :=
  {x | dist x P < r ∧ x ≠ P ∧ ccwAngle u (x - P) < θ}

/-- The complex number of a vector of the plane. -/
def toC (v : Plane) : ℂ := ⟨v 0, v 1⟩

theorem toC_smul (c : ℝ) (v : Plane) : toC (c • v) = (c : ℂ) * toC v := by
  apply Complex.ext <;> simp [toC]

theorem toC_ne {v : Plane} (hv : v ≠ 0) : toC v ≠ 0 := by
  intro h
  apply hv
  have h0 : v 0 = 0 := congrArg Complex.re h
  have h1 : v 1 = 0 := congrArg Complex.im h
  ext i; fin_cases i <;> simp [h0, h1]

theorem arg_smul {c : ℝ} (hc : 0 < c) (v : Plane) : angleArg (c • v) = angleArg v := by
  show Complex.arg (toC (c • v)) = Complex.arg (toC v)
  rw [toC_smul, Complex.arg_real_mul _ hc]

theorem cc_smul (u : Plane) {c : ℝ} (hc : 0 < c) (v : Plane) :
    ccwAngle u (c • v) = ccwAngle u v := by
  simp only [ccwAngle, arg_smul hc]

theorem dirv_ne (φ : ℝ) : dirv φ ≠ 0 := by
  intro h
  have h0 : Real.cos φ = 0 := by simpa [dirv] using congrFun h 0
  have h1 : Real.sin φ = 0 := by simpa [dirv] using congrFun h 1
  have := Real.sin_sq_add_cos_sq φ
  rw [h0, h1] at this; norm_num at this

theorem arg_dirv (φ : ℝ) : ∃ k : ℤ, angleArg (dirv φ) = φ + k * (2 * Real.pi) := by
  have : toC (dirv φ) = Complex.cos φ + Complex.sin φ * Complex.I := by
    apply Complex.ext <;> simp [toC, dirv, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  refine ⟨⌊(Real.pi - φ) / (2 * Real.pi)⌋, ?_⟩
  have h := Complex.arg_cos_add_sin_mul_I_sub φ
  show Complex.arg (toC (dirv φ)) = _
  rw [this]; linarith

/-- The counterclockwise angle from `u` to the direction of angle `angleArg u + φ`. -/
theorem cc_dirv (u : Plane) {φ : ℝ} (hφ : φ ∈ Set.Ioc 0 (2 * Real.pi)) :
    ccwAngle u (dirv (angleArg u + φ)) = φ := by
  obtain ⟨k, hk⟩ := arg_dirv (angleArg u + φ)
  rw [ccwAngle, hk, show angleArg u + φ + k * (2 * Real.pi) - angleArg u =
    φ + k • (2 * Real.pi) by rw [zsmul_eq_mul]; ring, toIocMod_add_zsmul,
    toIocMod_eq_self]
  rw [zero_add]; exact hφ

/-- A nonzero vector is a positive multiple of the direction of its angle from `u`. -/
theorem eq_dirv (u : Plane) {v : Plane} (hv : v ≠ 0) :
    v = ‖toC v‖ • dirv (angleArg u + ccwAngle u v) := by
  obtain ⟨k, hk⟩ := AngleAux.cc_eq u v
  have hc : Real.cos (angleArg u + ccwAngle u v) = Real.cos (angleArg v) := by
    rw [show angleArg v = angleArg u + ccwAngle u v + k * (2 * Real.pi) by
      rw [zsmul_eq_mul] at hk; linarith, Real.cos_add_int_mul_two_pi]
  have hs : Real.sin (angleArg u + ccwAngle u v) = Real.sin (angleArg v) := by
    rw [show angleArg v = angleArg u + ccwAngle u v + k * (2 * Real.pi) by
      rw [zsmul_eq_mul] at hk; linarith, Real.sin_add_int_mul_two_pi]
  have hne := toC_ne hv
  have hn : ‖toC v‖ ≠ 0 := norm_ne_zero_iff.2 hne
  have e0 : Real.cos (angleArg v) = v 0 / ‖toC v‖ := Complex.cos_arg hne
  have e1 : Real.sin (angleArg v) = v 1 / ‖toC v‖ := by
    have := Complex.sin_arg (toC v); exact this
  ext i; fin_cases i
  · simp only [dirv, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Matrix.cons_val_zero]
    rw [hc, e0]; field_simp
  · simp only [dirv, Pi.smul_apply, smul_eq_mul, Fin.mk_one, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    rw [hs, e1]; field_simp

theorem norm_dirv_pos (φ : ℝ) : 0 < ‖dirv φ‖ := norm_pos_iff.2 (dirv_ne φ)

theorem continuous_dirv : Continuous dirv :=
  continuous_pi fun i => by fin_cases i <;> simp [dirv] <;> fun_prop

/-- **Sectors are connected.** -/
theorem sec_preconnected (P u : Plane) {θ r : ℝ} (hθ : θ ≤ 2 * Real.pi) (hr : 0 < r) :
    IsPreconnected (sec P u θ r) := by
  set α := angleArg u
  set F : ℝ × ℝ → Plane := fun p => P + (p.1 * r / ‖dirv (α + p.2)‖) • dirv (α + p.2)
  have hF : Continuous F := by
    have hd : Continuous fun p : ℝ × ℝ => dirv (α + p.2) :=
      continuous_dirv.comp (continuous_const.add continuous_snd)
    have hs : Continuous fun p : ℝ × ℝ => p.1 * r / ‖dirv (α + p.2)‖ :=
      (continuous_fst.mul continuous_const).div hd.norm fun p => (norm_dirv_pos _).ne'
    exact continuous_const.add (hs.smul hd)
  have heq : sec P u θ r = F '' (Set.Ioo 0 1 ×ˢ Set.Ioo 0 θ) := by
    ext x; constructor
    · rintro ⟨hd, hne, hlt⟩
      have hv : x - P ≠ 0 := sub_ne_zero.2 hne
      set φ := ccwAngle u (x - P)
      have hφ := AngleAux.cc_mem u (x - P)
      have he := eq_dirv u hv
      have hc : 0 < ‖toC (x - P)‖ := norm_pos_iff.2 (toC_ne hv)
      have hnorm : ‖x - P‖ = ‖toC (x - P)‖ * ‖dirv (α + φ)‖ := by
        conv_lhs => rw [he]
        rw [norm_smul, Real.norm_of_nonneg hc.le]
      refine ⟨(‖x - P‖ / r, φ), ⟨⟨?_, ?_⟩, hφ.1, hlt⟩, ?_⟩
      · exact div_pos (norm_pos_iff.2 hv) hr
      · rw [div_lt_one hr, ← dist_eq_norm]; exact hd
      · simp only [F]
        rw [div_mul_cancel₀ _ hr.ne', hnorm, mul_div_cancel_right₀ _ (norm_dirv_pos _).ne', ← he]
        abel
    · rintro ⟨⟨σ, φ⟩, ⟨⟨hσ0, hσ1⟩, hφ0, hφθ⟩, rfl⟩
      have hc : 0 < σ * r / ‖dirv (α + φ)‖ := by
        have := norm_dirv_pos (α + φ); positivity
      simp only [F]
      refine ⟨?_, ?_, ?_⟩
      · rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hc.le,
          div_mul_cancel₀ _ (norm_dirv_pos _).ne']
        nlinarith
      · intro h
        simp only [add_eq_left, smul_eq_zero] at h
        rcases h with h | h
        · exact hc.ne' h
        · exact dirv_ne _ h
      · rw [add_sub_cancel_left, cc_smul u hc, cc_dirv u ⟨hφ0, hφθ.le.trans hθ⟩]; exact hφθ
  rw [heq]
  exact (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ hF.continuousOn

/-- **A sector between consecutive directions misses the drawing.** -/
theorem sec_avoid {P u : Plane} {θ r : ℝ} {O : Set Plane} {U : Finset Plane}
    (hO : O ∩ ball P r ⊆ ⋃ u' ∈ U, DrawAux.ray P u' r)
    (hθ : ∀ u' ∈ U, θ ≤ ccwAngle u u') : Disjoint (sec P u θ r) O := by
  rw [Set.disjoint_left]
  rintro x ⟨hd, hne, hlt⟩ hxO
  have := hO ⟨hxO, hd⟩
  simp only [Set.mem_iUnion] at this
  obtain ⟨u', hu', t, ⟨ht0, -⟩, rfl⟩ := this
  have htpos : 0 < t := by
    rcases eq_or_lt_of_le ht0 with h | h
    · subst h; simp at hne
    · exact h
  rw [add_sub_cancel_left, cc_smul u htpos] at hlt
  exact absurd (hθ u' hu') (not_le.2 hlt)

theorem sec_mono {P u : Plane} {θ θ' r r' : ℝ} (hθ : θ ≤ θ') (hr : r ≤ r') :
    sec P u θ r ⊆ sec P u θ' r' := fun _ ⟨h1, h2, h3⟩ =>
  ⟨lt_of_lt_of_le h1 hr, h2, lt_of_lt_of_le h3 hθ⟩

/-- The rotation by a right angle, counterclockwise. -/
def rot90 (w : Plane) : Plane := ![-w 1, w 0]

theorem cc_congr_left {u u' : Plane} (h : angleArg u = angleArg u') (v : Plane) :
    ccwAngle u v = ccwAngle u' v := by simp only [ccwAngle, h]

theorem cc_congr_right (u : Plane) {v v' : Plane} (h : angleArg v = angleArg v') :
    ccwAngle u v = ccwAngle u v' := by simp only [ccwAngle, h]

theorem toC_rot (w : Plane) (c : ℝ) :
    toC (w + c • rot90 w) = toC w * (1 + (c : ℂ) * Complex.I) := by
  apply Complex.ext <;> simp [toC, rot90] <;> ring

theorem one_add_ne (c : ℝ) : (1 + (c : ℂ) * Complex.I) ≠ 0 := by
  intro h; have := congrArg Complex.re h; simp at this

theorem rot_ne {w : Plane} (hw : w ≠ 0) (c : ℝ) : w + c • rot90 w ≠ 0 := by
  intro h
  have := toC_rot w c
  rw [h] at this
  have h0 : toC 0 = 0 := by apply Complex.ext <;> simp [toC]
  rw [h0] at this
  exact mul_ne_zero (toC_ne hw) (one_add_ne c) this.symm

/-- The counterclockwise angle from `w` to `w + c • rot90 w` is the argument of `1 + c i`. -/
theorem cc_rot {w : Plane} (hw : w ≠ 0) (c : ℝ) : ccwAngle w (w + c • rot90 w) =
    toIocMod Real.two_pi_pos 0 (Complex.arg (1 + (c : ℂ) * Complex.I)) := by
  have h := Complex.arg_mul_coe_angle (toC_ne hw) (one_add_ne c)
  rw [← toC_rot] at h
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
    (show ((angleArg (w + c • rot90 w) - angleArg w : ℝ) : Real.Angle) =
      (Complex.arg (1 + (c : ℂ) * Complex.I) : Real.Angle) by
      rw [Real.Angle.coe_sub]; show _ - ((Complex.arg (toC w) : ℝ) : Real.Angle) = _
      rw [show angleArg (w + c • rot90 w) = Complex.arg (toC (w + c • rot90 w)) from rfl, h]
      abel)
  rw [ccwAngle, show angleArg (w + c • rot90 w) - angleArg w =
    Complex.arg (1 + (c : ℂ) * Complex.I) + k • (2 * Real.pi) by rw [zsmul_eq_mul]; linarith,
    toIocMod_add_zsmul]

theorem tendsto_arg_rot : Filter.Tendsto (fun c : ℝ => Complex.arg (1 + (c : ℂ) * Complex.I))
    (𝓝 0) (𝓝 0) := by
  have hc : Continuous (fun c : ℝ => 1 + (c : ℂ) * Complex.I) := by fun_prop
  have h1 : (1 + ((0 : ℝ) : ℂ) * Complex.I) ∈ Complex.slitPlane := by simp
  have := (ContinuousAt.comp (g := Complex.arg) (f := fun c : ℝ => 1 + (c : ℂ) * Complex.I)
    (x := 0) (Complex.continuousAt_arg h1) hc.continuousAt).tendsto
  simpa [Function.comp_def] using this

/-- Just counterclockwise of `w`. -/
theorem cc_left_ev {w : Plane} (hw : w ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ c in 𝓝[>] (0 : ℝ), ccwAngle w (w + c • rot90 w) < ε := by
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds
    (tendsto_arg_rot.eventually_lt_const hε), self_mem_nhdsWithin] with c hc hc0
  have hc0' : (0 : ℝ) < c := hc0
  have him : (1 + (c : ℂ) * Complex.I).im = c := by simp
  have hpos : 0 < Complex.arg (1 + (c : ℂ) * Complex.I) := by
    have h0 : 0 ≤ Complex.arg (1 + (c : ℂ) * Complex.I) :=
      Complex.arg_nonneg_iff.2 (by rw [him]; exact hc0'.le)
    rcases h0.lt_or_eq with h | h
    · exact h
    · exfalso; have := (Complex.arg_eq_zero_iff.1 h.symm).2; rw [him] at this
      exact hc0'.ne' this
  rw [cc_rot hw, (toIocMod_eq_self _).2 ⟨hpos, by
    linarith [Complex.arg_le_pi (1 + (c : ℂ) * Complex.I), Real.pi_pos]⟩]
  exact hc

/-- Just clockwise of `w`. -/
theorem cc_right_ev {w : Plane} (hw : w ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ c in 𝓝[>] (0 : ℝ), 2 * Real.pi - ε < ccwAngle w (w - c • rot90 w) ∧
      ccwAngle w (w - c • rot90 w) < 2 * Real.pi := by
  have ht : Filter.Tendsto (fun c : ℝ => Complex.arg (1 + ((-c : ℝ) : ℂ) * Complex.I))
      (𝓝 0) (𝓝 0) := by
    have := tendsto_arg_rot.comp (show Filter.Tendsto (fun c : ℝ => -c) (𝓝 0) (𝓝 0) by
      simpa using (continuous_neg (G := ℝ)).tendsto 0)
    exact this
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds
    (ht.eventually_const_lt (neg_lt_zero.2 hε)), self_mem_nhdsWithin] with c hc hc0
  have hc0' : (0 : ℝ) < c := hc0
  have hneg : Complex.arg (1 + ((-c : ℝ) : ℂ) * Complex.I) < 0 :=
    Complex.arg_neg_iff.2 (by simp; exact hc0')
  have hgt := Complex.neg_pi_lt_arg (1 + ((-c : ℝ) : ℂ) * Complex.I)
  have hv : w - c • rot90 w = w + (-c) • rot90 w := by rw [neg_smul, sub_eq_add_neg]
  have hmod : toIocMod Real.two_pi_pos 0 (Complex.arg (1 + ((-c : ℝ) : ℂ) * Complex.I)) =
      Complex.arg (1 + ((-c : ℝ) : ℂ) * Complex.I) + 2 * Real.pi := by
    rw [toIocMod_eq_iff]
    exact ⟨⟨by linarith, by linarith⟩, -1, by simp⟩
  rw [hv, cc_rot hw, hmod]
  constructor <;> linarith

/-- Points just counterclockwise of `w` at `P` lie in a sector starting at `w`. -/
theorem arrival_ev {P w : Plane} (hw : w ≠ 0) {θ : ℝ} (hθ : 0 < θ) :
    ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ s : ℝ, 0 < s → ∀ ρ : ℝ, s * ‖w + c • rot90 w‖ < ρ →
      P + s • (w + c • rot90 w) ∈ sec P w θ ρ := by
  filter_upwards [cc_left_ev hw hθ] with c hc
  intro s hs ρ hρ
  refine ⟨?_, ?_, ?_⟩
  · rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.le]; exact hρ
  · intro h; simp only [add_eq_left, smul_eq_zero] at h
    rcases h with h | h
    · exact hs.ne' h
    · exact rot_ne hw c h
  · rw [add_sub_cancel_left, cc_smul w hs]; exact hc

/-- Points just clockwise of `w` at `P` lie in a sector ending at `w`. -/
theorem departure_ev {P u w : Plane} (hw : w ≠ 0) {θ : ℝ} (hθ : 0 < θ)
    (huw : ccwAngle u w = θ) :
    ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ s : ℝ, 0 < s → ∀ ρ : ℝ, s * ‖w - c • rot90 w‖ < ρ →
      P + s • (w - c • rot90 w) ∈ sec P u θ ρ := by
  filter_upwards [cc_right_ev hw hθ] with c hc
  obtain ⟨hc1, hc2⟩ := hc
  intro s hs ρ hρ
  have hv : w - c • rot90 w ≠ 0 := by
    rw [show w - c • rot90 w = w + (-c) • rot90 w by rw [neg_smul, sub_eq_add_neg]]
    exact rot_ne hw _
  refine ⟨?_, ?_, ?_⟩
  · rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.le]; exact hρ
  · intro h; simp only [add_eq_left, smul_eq_zero] at h
    rcases h with h | h
    · exact hs.ne' h
    · exact hv h
  · rw [add_sub_cancel_left, cc_smul u hs]
    have hm := AngleAux.cc_mem u (w - c • rot90 w)
    rcases AngleAux.cc_add u w (w - c • rot90 w) with h | h
    · rw [h, huw] at hm; linarith [hm.2]
    · rw [h, huw]; linarith

theorem sub_comp {O S : Set Plane} {x x₀ : Plane} (hS : IsPreconnected S) (hSO : S ⊆ Oᶜ)
    (hx : x ∈ S) (hx₀ : x ∈ connectedComponentIn Oᶜ x₀) : S ⊆ connectedComponentIn Oᶜ x₀ := by
  rw [connectedComponentIn_eq hx₀]; exact hS.subset_connectedComponentIn hx hSO

theorem sec_congr {P u u' : Plane} (h : angleArg u = angleArg u') (θ ρ : ℝ) :
    sec P u θ ρ = sec P u' θ ρ := by
  ext x; simp only [sec, Set.mem_setOf_eq, cc_congr_left h]

theorem det_rot (e : Plane) : PolyAux.det e (rot90 e) = e 0 ^ 2 + e 1 ^ 2 := by
  simp [PolyAux.det, rot90]; ring

theorem det_rot_pos {e : Plane} (he : e ≠ 0) : 0 < PolyAux.det e (rot90 e) := by
  rw [det_rot]
  by_contra h; push Not at h
  apply he; funext i
  have h0 : e 0 = 0 := by nlinarith [sq_nonneg (e 0), sq_nonneg (e 1)]
  have h1 : e 1 = 0 := by nlinarith [sq_nonneg (e 0), sq_nonneg (e 1)]
  fin_cases i <;> simp [h0, h1]

theorem norm_rot_le (e : Plane) {c : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    ‖e + c • rot90 e‖ ≤ ‖e‖ + ‖rot90 e‖ ∧ ‖e - c • rot90 e‖ ≤ ‖e‖ + ‖rot90 e‖ := by
  have h : ‖c • rot90 e‖ ≤ ‖rot90 e‖ := by
    rw [norm_smul, Real.norm_of_nonneg hc.le]
    exact mul_le_of_le_one_left (norm_nonneg _) hc1.le
  exact ⟨(norm_add_le _ _).trans (by linarith), (norm_sub_le _ _).trans (by linarith)⟩

theorem rot90_neg (w : Plane) : rot90 (-w) = - rot90 w := by
  funext i; fin_cases i <;> simp [rot90]

/-- **Along one side of a segment.** If the obstacle `O` lies in `K ∪ [q, q']`, with `K` closed and
missing the open segment, and a sector at `q` ending at the direction of `q'` lies in a component
`F` of the complement of `O`, then every sector at `q'` starting at the direction of `q` meets `F`:
follow a translate of the middle of the segment, slightly to its right. -/
theorem side_step {O K : Set Plane} {x₀ q q' u u' : Plane} {θ θ' ρ ρ' : ℝ}
    (hqq : q ≠ q') (hK : IsClosed K) (hOK : O ⊆ K ∪ segment ℝ q q')
    (hKs : ∀ t ∈ Set.Ioo (0 : ℝ) 1, q + t • (q' - q) ∉ K)
    (hθ : 0 < θ) (huq : ccwAngle u (q' - q) = θ) (hρ : 0 < ρ)
    (hsec : sec q u θ ρ ⊆ connectedComponentIn Oᶜ x₀)
    (hu' : angleArg u' = angleArg (q - q')) (hθ' : 0 < θ') (hρ' : 0 < ρ') :
    ∃ y ∈ sec q' u' θ' ρ', y ∈ connectedComponentIn Oᶜ x₀ := by
  set e := q' - q with he_def
  have he : e ≠ 0 := sub_ne_zero.2 hqq.symm
  set N := ‖e‖ + ‖rot90 e‖ + 1
  have hN : 0 < N := by positivity
  set s := min (1 / 4 : ℝ) (min ρ ρ' / (2 * N))
  have hs : 0 < s := lt_min (by norm_num) (div_pos (lt_min hρ hρ') (by positivity))
  have hs4 : s ≤ 1 / 4 := min_le_left _ _
  have hsN : s * N < min ρ ρ' := by
    have : s ≤ min ρ ρ' / (2 * N) := min_le_right _ _
    have h2 : s * N ≤ min ρ ρ' / 2 := by
      calc s * N ≤ min ρ ρ' / (2 * N) * N := by gcongr
        _ = min ρ ρ' / 2 := by field_simp
    linarith [lt_min hρ hρ']
  -- the middle part of the segment, and a thickening of it missing `K`
  set M := segment ℝ (q + s • e) (q + (1 - s) • e) with hM_def
  have hMeq : ∀ τ : ℝ, q + s • e + τ • (q + (1 - s) • e - (q + s • e)) =
      q + (s + τ * (1 - 2 * s)) • e := fun τ => by
    funext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
  have hMK : M ⊆ Kᶜ := by
    rw [hM_def, segment_eq_image']
    rintro _ ⟨τ, ⟨h0, h1⟩, rfl⟩
    beta_reduce
    rw [hMeq]; exact hKs _ ⟨by nlinarith, by nlinarith⟩
  have hMc : IsCompact M := by rw [hM_def, segment_eq_image']; exact isCompact_Icc.image (by fun_prop)
  obtain ⟨δ, hδ, hδM⟩ := hMc.exists_thickening_subset_open hK.isOpen_compl hMK
  -- the shift to the right
  have hdep := departure_ev (P := q) he hθ huq
  have harr := arrival_ev (P := q') (neg_ne_zero.2 he) hθ'
  have hsmall : ∀ᶠ c in 𝓝[>] (0 : ℝ), c * (s * ‖rot90 e‖) < δ ∧ c < 1 := by
    have ht : Filter.Tendsto (fun c : ℝ => c * (s * ‖rot90 e‖)) (𝓝 0) (𝓝 0) := by
      have hc : Continuous (fun c : ℝ => c * (s * ‖rot90 e‖)) := by fun_prop
      simpa using hc.tendsto (0 : ℝ)
    exact eventually_nhdsWithin_of_eventually_nhds
      ((ht.eventually_lt_const hδ).and (Iio_mem_nhds zero_lt_one))
  obtain ⟨c, ⟨hc1, hc2⟩, hdc, hac, hc0⟩ :=
    (hsmall.and (hdep.and (harr.and self_mem_nhdsWithin))).exists
  have hc0' : (0 : ℝ) < c := hc0
  obtain ⟨hn1, hn2⟩ := norm_rot_le e hc0' hc2
  have hn3 : ‖-e + c • rot90 (-e)‖ ≤ ‖e‖ + ‖rot90 e‖ := by
    rw [rot90_neg, smul_neg, ← neg_add, norm_neg]; exact hn1
  set xd := q + s • (e - c • rot90 e)
  set xa := q' + s • (-e + c • rot90 (-e))
  have hxd : xd ∈ sec q u θ ρ :=
    hdc s hs ρ (by nlinarith [lt_min_iff.1 (lt_of_le_of_lt (le_refl _) hsN), min_le_left ρ ρ'])
  have hxa : xa ∈ sec q' (-e) θ' ρ' :=
    hac s hs ρ' (by nlinarith [min_le_right ρ ρ'])
  -- the translated middle segment misses the obstacle
  have hS : segment ℝ xd xa ⊆ Oᶜ := by
    rw [segment_eq_image']
    rintro _ ⟨τ, hτ, rfl⟩
    set m := q + s • e + τ • (q + (1 - s) • e - (q + s • e))
    have hm : m ∈ M := by rw [hM_def, segment_eq_image']; exact ⟨τ, hτ, rfl⟩
    have hmq : m - q = (s + τ * (1 - 2 * s)) • e := by
      show q + s • e + τ • (q + (1 - s) • e - (q + s • e)) - q = _
      rw [hMeq, add_sub_cancel_left]
    have hy : xd + τ • (xa - xd) = m + (-(s * c)) • rot90 e := by
      simp only [xd, xa, m, he_def, rot90_neg]
      funext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.neg_apply,
        smul_eq_mul]; ring
    beta_reduce
    rw [hy]
    intro hO
    rcases hOK hO with hk | hseg
    · refine hδM (Metric.mem_thickening_iff.2 ⟨m, hm, ?_⟩) hk
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_pos (mul_pos hs hc0')]
      nlinarith
    · have h1 := PolyAux.seg_det hseg
      rw [← he_def, show m + (-(s * c)) • rot90 e - q = (m - q) + (-(s * c)) • rot90 e by abel,
        PolyAux.det_add, PolyAux.det_smul, hmq, PolyAux.det_smul,
        PolyAux.det_self, mul_zero, zero_add] at h1
      have := det_rot_pos he
      have : 0 < s * c := mul_pos hs hc0'
      nlinarith
  have hsub := sub_comp (convex_segment xd xa).isPreconnected hS (left_mem_segment ℝ xd xa)
    (hsec hxd)
  refine ⟨xa, ?_, hsub (right_mem_segment ℝ xd xa)⟩
  rw [sec_congr (show angleArg u' = angleArg (-e) by rw [hu', he_def, neg_sub])]
  exact hxa

theorem arg_unit {v : Plane} (hv : v ≠ 0) : angleArg (DrawAux.unit v) = angleArg v :=
  arg_smul (inv_pos.2 (norm_pos_iff.2 hv)) v

/-- **At a bend point.** If `O ⊆ K ∪ [p, q] ∪ [q, q']` with `K` closed and `q ∉ K`, the sector at
`q` from the direction of `p` to that of `q'` misses `O` for small radii. -/
theorem bend_sec {O K : Set Plane} {p q q' : Plane} (hpq : p ≠ q) (hqq : q' ≠ q)
    (hK : IsClosed K) (hqK : q ∉ K) (hO : O ⊆ K ∪ segment ℝ p q ∪ segment ℝ q q') :
    ∃ ρ > 0, Disjoint (sec q (p - q) (ccwAngle (p - q) (q' - q)) ρ) O := by
  classical
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hK.isOpen_compl q hqK
  refine ⟨ρ, hρ, sec_avoid (U := {DrawAux.unit (p - q), DrawAux.unit (q' - q)}) ?_ ?_⟩
  · rintro x ⟨hxO, hxb⟩
    have hd : dist x q < ρ := hxb
    simp only [Finset.mem_insert, Finset.mem_singleton, Set.iUnion_iUnion_eq_or_left,
      Set.iUnion_iUnion_eq_left, Set.mem_union]
    rcases hO hxO with (hk | hs) | hs
    · exact absurd hk (hball hxb)
    · left; exact DrawAux.mem_ray_of_seg hpq (by rw [segment_symm]; exact hs) hd
    · right; exact DrawAux.mem_ray_of_seg hqq hs hd
  · intro u' hu'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu'
    rcases hu' with rfl | rfl
    · rw [cc_congr_right _ (arg_unit (sub_ne_zero.2 hpq)), AngleAux.cc_self]
      exact (AngleAux.cc_mem _ _).2
    · rw [cc_congr_right _ (arg_unit (sub_ne_zero.2 hqq))]

theorem inner_ne {q q' : Plane} (hqq : q ≠ q') {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) :
    q + τ • (q' - q) ≠ q ∧ q + τ • (q' - q) ≠ q' := by
  have hd : q' - q ≠ 0 := sub_ne_zero.2 hqq.symm
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have : τ • (q' - q) = 0 := by simpa using h
    rcases smul_eq_zero.1 this with h' | h'
    · exact hτ.1.ne' h'
    · exact hd h'
  · have : (1 - τ) • (q' - q) = 0 := by
      rw [sub_smul, one_smul, sub_eq_zero]
      calc q' - q = (q + τ • (q' - q)) - q := by rw [h]
        _ = τ • (q' - q) := by abel
    rcases smul_eq_zero.1 this with h' | h'
    · linarith [hτ.2]
    · exact hd h'

/-- **Along one side of a simple polygonal arc**, given as a chain of segments: from a sector at
its start ending at its first direction to any sector at its end starting at its last direction,
in the complement of an obstacle that meets the arc only at its ends. -/
theorem side_path {Γ : ℝ → Plane} (hΓ : Continuous Γ) (hinj : Set.InjOn Γ (Set.Icc 0 1))
    {m : ℕ} {t : ℕ → ℝ} (hm : 0 < m) (ht0 : t 0 = 0) (htm : t m = 1)
    (hmono : ∀ j < m, t j < t (j + 1))
    (hpiece : ∀ j < m, Γ '' Set.Icc (t j) (t (j + 1)) = segment ℝ (Γ (t j)) (Γ (t (j + 1))))
    {O R : Set Plane} (hR : IsClosed R) (hO : O ⊆ R ∪ Γ '' Set.Icc 0 1)
    (hRA : ∀ s ∈ Set.Ioo (0 : ℝ) 1, Γ s ∉ R)
    {x₀ u u' : Plane} {θ θ' ρ ρ' : ℝ} (hθ : 0 < θ) (hu : ccwAngle u (Γ (t 1) - Γ 0) = θ)
    (hρ : 0 < ρ) (hsec : sec (Γ 0) u θ ρ ⊆ connectedComponentIn Oᶜ x₀)
    (hu' : angleArg u' = angleArg (Γ (t (m - 1)) - Γ 1)) (hθ' : 0 < θ') (hρ' : 0 < ρ') :
    ∃ y ∈ sec (Γ 1) u' θ' ρ', y ∈ connectedComponentIn Oᶜ x₀ := by
  -- the parameters are increasing and in `[0, 1]`
  have hle : ∀ i j, i ≤ j → j ≤ m → t i ≤ t j := by
    intro i j hij hjm
    induction j with
    | zero => rw [Nat.le_zero.1 hij]
    | succ j ih =>
      rcases Nat.lt_or_eq_of_le hij with h | h
      · exact (ih (by omega) (by omega)).trans (hmono j (by omega)).le
      · rw [h]
  have hlt : ∀ i j, i < j → j ≤ m → t i < t j := fun i j hij hjm =>
    lt_of_lt_of_le (hmono i (by omega)) (hle (i + 1) j hij hjm)
  have hI : ∀ j ≤ m, t j ∈ Set.Icc (0 : ℝ) 1 := fun j hj =>
    ⟨ht0 ▸ hle 0 j (Nat.zero_le _) hj, htm ▸ hle j m hj le_rfl⟩
  have hne : ∀ i j, i ≤ m → j ≤ m → i ≠ j → Γ (t i) ≠ Γ (t j) := fun i j hi hj hij h => by
    have := hinj (hI i hi) (hI j hj) h
    rcases Nat.lt_or_gt_of_ne hij with h' | h'
    · exact (hlt i j h' hj).ne this
    · exact (hlt j i h' hi).ne this.symm
  -- the obstacle away from the pieces between the `i`-th and the `j`-th point
  set K : ℕ → ℕ → Set Plane := fun i j => R ∪ Γ '' Set.Icc 0 (t i) ∪ Γ '' Set.Icc (t j) 1
  have hKc : ∀ i j, IsClosed (K i j) := fun i j =>
    (hR.union (isCompact_Icc.image hΓ).isClosed).union (isCompact_Icc.image hΓ).isClosed
  have hOK : ∀ i j, O ⊆ K i j ∪ Γ '' Set.Icc (t i) (t j) := by
    intro i j x hx
    rcases hO hx with h | ⟨s, hs, rfl⟩
    · exact Or.inl (Or.inl (Or.inl h))
    · by_cases h1 : s ≤ t i
      · exact Or.inl (Or.inl (Or.inr ⟨s, ⟨hs.1, h1⟩, rfl⟩))
      by_cases h2 : t j ≤ s
      · exact Or.inl (Or.inr ⟨s, ⟨h2, hs.2⟩, rfl⟩)
      push Not at h1 h2
      exact Or.inr ⟨s, ⟨h1.le, h2.le⟩, rfl⟩
  have hKmiss : ∀ i j, i ≤ m → j ≤ m → ∀ s ∈ Set.Ioo (t i) (t j), Γ s ∉ K i j := by
    intro i j hi hj s hs hK
    have hs01 : s ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_lt (hI i hi).1 hs.1, lt_of_lt_of_le hs.2 (hI j hj).2⟩
    rcases hK with (hk | ⟨s', hs', he⟩) | ⟨s', hs', he⟩
    · exact hRA s hs01 hk
    · have := hinj ⟨hs'.1, hs'.2.trans (hI i hi).2⟩ (Set.Ioo_subset_Icc_self hs01) he
      linarith [hs'.2, hs.1]
    · have := hinj ⟨(hI j hj).1.trans hs'.1, hs'.2⟩ (Set.Ioo_subset_Icc_self hs01) he
      linarith [hs'.1, hs.2]
  -- one step along the `j`-th piece
  have hstep : ∀ j < m, ∀ {u₀ : Plane} {θ₀ ρ₀ : ℝ}, 0 < θ₀ →
      ccwAngle u₀ (Γ (t (j + 1)) - Γ (t j)) = θ₀ → 0 < ρ₀ →
      sec (Γ (t j)) u₀ θ₀ ρ₀ ⊆ connectedComponentIn Oᶜ x₀ →
      ∀ u'' θ'' ρ'', angleArg u'' = angleArg (Γ (t j) - Γ (t (j + 1))) → 0 < θ'' → 0 < ρ'' →
      ∃ y ∈ sec (Γ (t (j + 1))) u'' θ'' ρ'', y ∈ connectedComponentIn Oᶜ x₀ := by
    intro j hj u₀ θ₀ ρ₀ hθ₀ hu₀ hρ₀ hsec₀ u'' θ'' ρ'' hu'' hθ'' hρ''
    have hqq := hne j (j + 1) (by omega) (by omega) (by omega)
    refine side_step hqq (hKc j (j + 1)) ?_ ?_ hθ₀ hu₀ hρ₀ hsec₀ hu'' hθ'' hρ''
    · have := hOK j (j + 1); rwa [hpiece j hj] at this
    · intro τ hτ hK
      have hmem : Γ (t j) + τ • (Γ (t (j + 1)) - Γ (t j)) ∈ Γ '' Set.Icc (t j) (t (j + 1)) := by
        rw [hpiece j hj, segment_eq_image']; exact ⟨τ, Set.Ioo_subset_Icc_self hτ, rfl⟩
      obtain ⟨s, hs, hse⟩ := hmem
      obtain ⟨h1, h2⟩ := inner_ne hqq hτ
      have hs' : s ∈ Set.Ioo (t j) (t (j + 1)) := by
        refine ⟨lt_of_le_of_ne hs.1 ?_, lt_of_le_of_ne hs.2 ?_⟩
        · rintro rfl; exact h1 hse.symm
        · rintro rfl; exact h2 hse.symm
      exact hKmiss j (j + 1) (by omega) (by omega) s hs' (by rw [hse]; exact hK)
  -- by induction along the chain
  have hP : ∀ j, 1 ≤ j → j ≤ m → ∀ u'' θ'' ρ'',
      angleArg u'' = angleArg (Γ (t (j - 1)) - Γ (t j)) → 0 < θ'' → 0 < ρ'' →
      ∃ y ∈ sec (Γ (t j)) u'' θ'' ρ'', y ∈ connectedComponentIn Oᶜ x₀ := by
    intro j hj1 hjm
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · intro u'' θ'' ρ'' hu'' hθ'' hρ''
        exact hstep 0 hm hθ (by rw [ht0]; exact hu) hρ (by rw [ht0]; exact hsec) u'' θ'' ρ''
          (by simpa using hu'') hθ'' hρ''
      · have hjm' : j < m := by omega
        have hpq := hne (j - 1) j (by omega) (by omega) (by omega)
        have hqq' := hne (j + 1) j (by omega) (by omega) (by omega)
        have hqK : Γ (t j) ∉ K (j - 1) (j + 1) := hKmiss (j - 1) (j + 1) (by omega) (by omega) _
          ⟨hlt _ _ (by omega) (by omega), hlt _ _ (by omega) (by omega)⟩
        have hO3 : O ⊆ K (j - 1) (j + 1) ∪ segment ℝ (Γ (t (j - 1))) (Γ (t j)) ∪
            segment ℝ (Γ (t j)) (Γ (t (j + 1))) := by
          intro x hx
          rcases hOK (j - 1) (j + 1) hx with h | ⟨s, hs, rfl⟩
          · exact Or.inl (Or.inl h)
          · by_cases hsj : s ≤ t j
            · left; right
              have := hpiece (j - 1) (by omega)
              rw [show j - 1 + 1 = j by omega] at this
              rw [← this]; exact ⟨s, ⟨hs.1, hsj⟩, rfl⟩
            · right; push Not at hsj
              rw [← hpiece j hjm']; exact ⟨s, ⟨hsj.le, hs.2⟩, rfl⟩
        obtain ⟨ρj, hρj, hdisj⟩ := bend_sec hpq hqq' (hKc _ _) hqK hO3
        have hθj := AngleAux.cc_mem (Γ (t (j - 1)) - Γ (t j)) (Γ (t (j + 1)) - Γ (t j))
        obtain ⟨y, hy, hyF⟩ := ih (by omega) (by omega) _ _ ρj rfl hθj.1 hρj
        have hsub := sub_comp (sec_preconnected _ _ hθj.2 hρj)
          (fun z hz hzO => Set.disjoint_left.1 hdisj hz hzO) hy hyF
        intro u'' θ'' ρ'' hu'' hθ'' hρ''
        exact hstep j hjm' hθj.1 rfl hρj hsub u'' θ'' ρ'' (by simpa using hu'') hθ'' hρ''
  have := hP m hm le_rfl u' θ' ρ' (by rw [htm]; exact hu') hθ' hρ'
  rwa [htm] at this

theorem decomp_rot {e : Plane} (he : e ≠ 0) (d : Plane) :
    d = ((e 0 * d 0 + e 1 * d 1) / (e 0 ^ 2 + e 1 ^ 2)) • e +
      (PolyAux.det e d / (e 0 ^ 2 + e 1 ^ 2)) • rot90 e := by
  have hn : 0 < e 0 ^ 2 + e 1 ^ 2 := by have := det_rot_pos he; rwa [det_rot] at this
  funext i; fin_cases i <;> simp [rot90, PolyAux.det] <;> field_simp <;> ring

theorem tendsto_ratio {lam α β : ℝ} (hlam : 0 < lam) (hβ : 0 < β) :
    Tendsto (fun t => t * β / (lam + t * α)) (𝓝[>] 0) (𝓝[>] 0) := by
  have hc : ContinuousAt (fun t : ℝ => t * β / (lam + t * α)) 0 := by
    apply ContinuousAt.div (by fun_prop) (by fun_prop); simp; exact hlam.ne'
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, ?_⟩
  · have := hc.tendsto; simp only [zero_mul, zero_div] at this
    exact this.mono_left nhdsWithin_le_nhds
  · have hpos : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < lam + t * α :=
      (show ContinuousAt (fun t : ℝ => lam + t * α) 0 by fun_prop).eventually
        (lt_mem_nhds (by simpa using hlam))
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds hpos, self_mem_nhdsWithin]
      with t h1 h2
    exact div_pos (mul_pos h2 hβ) h1

theorem arr_comp {P e : Plane} (he : e ≠ 0) {θ ρ : ℝ} (hθ : 0 < θ) {f s : ℝ → ℝ}
    (hf : Tendsto f (𝓝[>] 0) (𝓝[>] 0)) (hs : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < s t) {x : ℝ → Plane}
    (hx : ∀ᶠ t in 𝓝[>] (0 : ℝ), x t = P + s t • (e + f t • rot90 e))
    (hρ : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖x t - P‖ < ρ) : ∀ᶠ t in 𝓝[>] (0 : ℝ), x t ∈ sec P e θ ρ := by
  filter_upwards [hf.eventually (arrival_ev (P := P) he hθ), hs, hx, hρ] with t h1 h2 h3 h4
  rw [h3] at h4 ⊢
  refine h1 (s t) h2 ρ ?_
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg h2.le] at h4; exact h4

theorem dep_comp {P e u : Plane} (he : e ≠ 0) {θ ρ : ℝ} (hθ : 0 < θ) (hu : ccwAngle u e = θ)
    {f s : ℝ → ℝ} (hf : Tendsto f (𝓝[>] 0) (𝓝[>] 0)) (hs : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < s t)
    {x : ℝ → Plane} (hx : ∀ᶠ t in 𝓝[>] (0 : ℝ), x t = P + s t • (e - f t • rot90 e))
    (hρ : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖x t - P‖ < ρ) : ∀ᶠ t in 𝓝[>] (0 : ℝ), x t ∈ sec P u θ ρ := by
  filter_upwards [hf.eventually (departure_ev (P := P) he hθ hu), hs, hx, hρ]
    with t h1 h2 h3 h4
  rw [h3] at h4 ⊢
  refine h1 (s t) h2 ρ ?_
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg h2.le] at h4; exact h4

theorem pos_ev {lam α : ℝ} (hlam : 0 < lam) : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < lam + t * α :=
  eventually_nhdsWithin_of_eventually_nhds
    ((show ContinuousAt (fun t : ℝ => lam + t * α) 0 by fun_prop).eventually
      (lt_mem_nhds (by simpa using hlam)))

/-- **The two sides of a segment at its start.** The points `P + λ e ± t d'`, for `d'` transverse
to `e`, lie in the sectors just counterclockwise and just clockwise of `e` at `P`, in some order. -/
theorem flip_points {P e d' u' : Plane} (he : e ≠ 0) (hd : PolyAux.det e d' ≠ 0)
    {θa θb ρ lam : ℝ} (hθa : 0 < θa) (hθb : 0 < θb) (hu' : ccwAngle u' e = θb) (hlam : 0 < lam)
    (hlamρ : lam * ‖e‖ < ρ / 2) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (P + lam • e + t • d' ∈ sec P e θa ρ ∧ P + lam • e - t • d' ∈ sec P u' θb ρ) ∨
      (P + lam • e + t • d' ∈ sec P u' θb ρ ∧ P + lam • e - t • d' ∈ sec P e θa ρ) := by
  set n := e 0 ^ 2 + e 1 ^ 2
  set α := (e 0 * d' 0 + e 1 * d' 1) / n
  set β := PolyAux.det e d' / n
  have hn : 0 < n := by have := det_rot_pos he; rwa [det_rot] at this
  have hdec : d' = α • e + β • rot90 e := decomp_rot he d'
  have hβ : β ≠ 0 := div_ne_zero hd hn.ne'
  -- the radius
  have hrad : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖lam • e + t • d'‖ < ρ ∧ ‖lam • e - t • d'‖ < ρ := by
    have ht : Tendsto (fun t : ℝ => t * ‖d'‖) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous (fun t : ℝ => t * ‖d'‖) := by fun_prop
      simpa using this.tendsto (0 : ℝ) |>.mono_left nhdsWithin_le_nhds
    filter_upwards [ht.eventually_lt_const (show (0 : ℝ) < ρ / 2 by
      linarith [mul_nonneg hlam.le (norm_nonneg e)]), self_mem_nhdsWithin] with t h1 h2
    have h2' : (0 : ℝ) < t := h2
    have e1 : ‖lam • e‖ = lam * ‖e‖ := by rw [norm_smul, Real.norm_of_nonneg hlam.le]
    have e2 : ‖t • d'‖ = t * ‖d'‖ := by rw [norm_smul, Real.norm_of_nonneg h2'.le]
    exact ⟨(norm_add_le _ _).trans_lt (by linarith), (norm_sub_le _ _).trans_lt (by linarith)⟩
  have hρa : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖P + lam • e + t • d' - P‖ < ρ := by
    filter_upwards [hrad] with t h; rw [add_assoc, add_sub_cancel_left]; exact h.1
  have hρb : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖P + lam • e - t • d' - P‖ < ρ := by
    filter_upwards [hrad] with t h; rw [add_sub_assoc, add_sub_cancel_left]; exact h.2
  have hs₁ := pos_ev (α := α) hlam
  have hs₂ := pos_ev (α := -α) hlam
  -- the two points, rescaled
  have idA : ∀ t c : ℝ, (lam + t * α) * c = t * β →
      P + lam • e + t • d' = P + (lam + t * α) • (e + c • rot90 e) := by
    intro t c hc; rw [hdec]; funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (-(rot90 e i)) * hc
  have idB : ∀ t c : ℝ, (lam + t * α) * c = -(t * β) →
      P + lam • e + t • d' = P + (lam + t * α) • (e - c • rot90 e) := by
    intro t c hc; rw [hdec]; funext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (rot90 e i) * hc
  have idC : ∀ t c : ℝ, (lam + t * -α) * c = t * β →
      P + lam • e - t • d' = P + (lam + t * -α) • (e - c • rot90 e) := by
    intro t c hc; rw [hdec]; funext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (rot90 e i) * hc
  have idD : ∀ t c : ℝ, (lam + t * -α) * c = -(t * β) →
      P + lam • e - t • d' = P + (lam + t * -α) • (e + c • rot90 e) := by
    intro t c hc; rw [hdec]; funext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (-(rot90 e i)) * hc
  rcases hβ.lt_or_gt with hneg | hpos
  · have hneg' : 0 < -β := neg_pos.2 hneg
    filter_upwards [dep_comp he hθb hu' (tendsto_ratio (α := α) hlam hneg') hs₁
        (hs₁.mono fun t ht => idB t _ (by rw [mul_div_cancel₀ _ ht.ne']; ring)) hρa,
      arr_comp he hθa (tendsto_ratio (α := -α) hlam hneg') hs₂
        (hs₂.mono fun t ht => idD t _ (by rw [mul_div_cancel₀ _ ht.ne']; ring)) hρb]
      with t h1 h2
    exact Or.inr ⟨h1, h2⟩
  · filter_upwards [arr_comp he hθa (tendsto_ratio (α := α) hlam hpos) hs₁
        (hs₁.mono fun t ht => idA t _ (by rw [mul_div_cancel₀ _ ht.ne'])) hρa,
      dep_comp he hθb hu' (tendsto_ratio (α := -α) hlam hpos) hs₂
        (hs₂.mono fun t ht => idC t _ (by rw [mul_div_cancel₀ _ ht.ne'])) hρb]
      with t h1 h2
    exact Or.inl ⟨h1, h2⟩

end SecAux

namespace TrAux

open Metric Filter Topology

/-- The union of the arcs of the edges of a subgraph `H`. -/
def trace (G : PeriodicPlaneGraph V) (H : SimpleGraph V) : Set Plane :=
  {p | ∃ a b, H.Adj a b ∧ p ∈ arc G a b}

theorem arc_symm (G : PeriodicPlaneGraph V) (a b : V) : arc G a b = arc G b a := by
  by_cases h : G.graph.Adj a b
  · simp only [arc, dif_pos h, dif_pos h.symm]; exact G.embedding.edge_symm h
  · have h' : ¬ G.graph.Adj b a := fun h' => h h'.symm
    simp only [arc, dif_neg h, dif_neg h']

theorem adj_of_mem_arc {G : PeriodicPlaneGraph V} {a b : V} {p : Plane} (hp : p ∈ arc G a b) :
    G.graph.Adj a b := by
  by_contra h; simp only [arc, dif_neg h] at hp; exact hp

theorem isCompact_arc (G : PeriodicPlaneGraph V) (a b : V) : IsCompact (arc G a b) := by
  by_cases h : G.graph.Adj a b
  · simp only [arc, dif_pos h]; exact isCompact_range (G.embedding.edge h).continuous
  · simp only [arc, dif_neg h]; exact isCompact_empty

theorem eq_of_pos_mem_arc {G : PeriodicPlaneGraph V} {a b x : V} (hx : G.pos x ∈ arc G a b) :
    x = a ∨ x = b := by
  have h := adj_of_mem_arc hx
  simp only [arc, dif_pos h] at hx
  rw [← G.embedding_pos] at hx
  exact G.embedding.vertex_on_edge h x hx

theorem pos_mem_arc (G : PeriodicPlaneGraph V) {a b : V} (h : G.graph.Adj a b) :
    G.pos a ∈ arc G a b ∧ G.pos b ∈ arc G a b := by
  simp only [arc, dif_pos h]
  refine ⟨⟨0, ?_⟩, ⟨1, ?_⟩⟩
  · rw [Path.source, G.embedding_pos]
  · rw [Path.target, G.embedding_pos]

open Classical in
/-- The initial directions at `x` of the edges of `H`. -/
def dirs (G : PeriodicPlaneGraph V) (H : SimpleGraph V) (x : V) : Finset Plane :=
  ((G.graph.neighborFinset x).filter (H.Adj x ·)).image (initDir G x)

theorem mem_dirs {G : PeriodicPlaneGraph V} {H : SimpleGraph V} {x : V} {u : Plane} :
    u ∈ dirs G H x ↔ ∃ y, G.graph.Adj x y ∧ H.Adj x y ∧ initDir G x y = u := by
  classical
  simp only [dirs, Finset.mem_image, Finset.mem_filter, SimpleGraph.mem_neighborFinset, and_assoc]

/-- **Near a vertex, the drawing of a subgraph is the union of the initial rays of its edges
there.** -/
theorem local_trace (G : PeriodicPlaneGraph V) (H : SimpleGraph V) (x : V) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), trace G H ∩ ball (G.pos x) r ⊆
      ⋃ u ∈ dirs G H x, DrawAux.ray (G.pos x) u r := by
  classical
  have hfin := G.proper_edges (‖G.pos x‖ + 1)
  set S0 := {a | ∃ b, ∃ h : G.graph.Adj a b, ∃ p ∈ Set.range (G.embedding.edge h),
    ∀ i, |p i| ≤ ‖G.pos x‖ + 1}
  set C := ⋃ a ∈ S0, ⋃ b ∈ {b | G.graph.Adj a b ∧ a ≠ x ∧ b ≠ x}, arc G a b
  have hC : IsClosed C := hfin.isClosed_biUnion fun a _ =>
    ((G.graph.neighborSet a).toFinite.subset fun b hb => hb.1).isClosed_biUnion fun b _ =>
      (isCompact_arc G a b).isClosed
  have hxC : G.pos x ∉ C := by
    simp only [C, Set.mem_iUnion]
    rintro ⟨a, -, b, ⟨-, hax, hbx⟩, hp⟩
    rcases eq_of_pos_mem_arc hp with h | h
    · exact hax h.symm
    · exact hbx h.symm
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.1 hC.isOpen_compl _ hxC
  have hev : ∀ y ∈ G.graph.neighborFinset x, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      arc G x y ∩ ball (G.pos x) r ⊆ DrawAux.ray (G.pos x) (initDir G x y) r := by
    intro y hy
    rw [SimpleGraph.mem_neighborFinset] at hy
    obtain ⟨hu, ry, hry, heq⟩ := RotAux.initDir_spec G hy
    filter_upwards [Ioo_mem_nhdsGT hry] with r hr
    rintro p ⟨hp, hpb⟩
    have : p ∈ arc G x y ∩ ball (G.pos x) ry := ⟨hp, ball_subset_ball hr.2.le hpb⟩
    rw [heq] at this
    exact DrawAux.mem_ray_of_dist hu this hpb
  filter_upwards [(Filter.eventually_all_finset _).2 hev, Ioo_mem_nhdsGT (lt_min hr₁ one_pos)]
    with r hr hr'
  rintro p ⟨⟨a, b, hab, hp⟩, hpb⟩
  have hGab := adj_of_mem_arc hp
  have hmem : ∀ y, G.graph.Adj x y → H.Adj x y → p ∈ arc G x y →
      p ∈ ⋃ u ∈ dirs G H x, DrawAux.ray (G.pos x) u r := by
    intro y hGy hHy hpy
    exact Set.mem_biUnion (mem_dirs.2 ⟨y, hGy, hHy, rfl⟩)
      (hr y ((SimpleGraph.mem_neighborFinset _ _ _).2 hGy) ⟨hpy, hpb⟩)
  by_cases hax : a = x
  · subst hax; exact hmem b hGab hab hp
  by_cases hbx : b = x
  · subst hbx; exact hmem a hGab.symm hab.symm (by rw [arc_symm]; exact hp)
  exfalso
  have hpC : p ∈ C := by
    simp only [C, Set.mem_iUnion]
    refine ⟨a, ⟨b, hGab, ?_⟩, b, ⟨hGab, hax, hbx⟩, hp⟩
    have hp' := hp
    simp only [arc, dif_pos hGab] at hp'
    refine ⟨p, hp', fun i => ?_⟩
    have h1 : |p i| ≤ ‖p‖ := by
      have := norm_le_pi_norm p i; rwa [Real.norm_eq_abs] at this
    have h2 : ‖p‖ ≤ ‖G.pos x‖ + ‖p - G.pos x‖ := norm_le_insert' _ _
    have h3 : ‖p - G.pos x‖ < 1 := by
      rw [← dist_eq_norm]; exact lt_of_lt_of_le hpb (hr'.2.le.trans (min_le_right _ _))
    linarith
  exact hball₁ (ball_subset_ball (hr'.2.le.trans (min_le_left _ _)) hpb) hpC

/-- **Unions of arcs are closed** (only finitely many arcs meet a bounded set). -/
theorem isClosed_arcs (G : PeriodicPlaneGraph V) (P : V → V → Prop) :
    IsClosed {p | ∃ a b, P a b ∧ p ∈ arc G a b} := by
  classical
  rw [← closure_subset_iff_isClosed]
  intro z hz
  have hfin := G.proper_edges (‖z‖ + 1)
  set S0 := {a | ∃ b, ∃ h : G.graph.Adj a b, ∃ p ∈ Set.range (G.embedding.edge h),
    ∀ i, |p i| ≤ ‖z‖ + 1}
  set C := ⋃ a ∈ S0, ⋃ b ∈ {b | G.graph.Adj a b ∧ P a b}, arc G a b
  have hC : IsClosed C := hfin.isClosed_biUnion fun a _ =>
    ((G.graph.neighborSet a).toFinite.subset fun b hb => hb.1).isClosed_biUnion fun b _ =>
      (isCompact_arc G a b).isClosed
  have hsub : ball z 1 ∩ {p | ∃ a b, P a b ∧ p ∈ arc G a b} ⊆ C := by
    rintro p ⟨hpb, a, b, hab, hp⟩
    have hGab := adj_of_mem_arc hp
    simp only [C, Set.mem_iUnion]
    refine ⟨a, ⟨b, hGab, ?_⟩, b, ⟨hGab, hab⟩, hp⟩
    have hp' := hp
    simp only [arc, dif_pos hGab] at hp'
    refine ⟨p, hp', fun i => ?_⟩
    have h1 : |p i| ≤ ‖p‖ := by
      have := norm_le_pi_norm p i; rwa [Real.norm_eq_abs] at this
    have h2 : ‖p‖ ≤ ‖z‖ + ‖p - z‖ := norm_le_insert' _ _
    have h3 : ‖p - z‖ < 1 := by rw [← dist_eq_norm]; exact hpb
    linarith
  have hzC : z ∈ C := hC.closure_subset (closure_mono hsub
    (isOpen_ball.inter_closure ⟨mem_ball_self one_pos, hz⟩))
  simp only [C, Set.mem_iUnion] at hzC
  obtain ⟨a, -, b, ⟨-, hab⟩, hzab⟩ := hzC
  exact ⟨a, b, hab, hzab⟩

/-- **The first segment of an arc points in its initial direction.** -/
theorem dir_of_seg (G : PeriodicPlaneGraph V) {x y : V} (h : G.graph.Adj x y) {Q : Plane}
    (hQ : Q ≠ G.pos x) (hseg : segment ℝ (G.pos x) Q ⊆ arc G x y) :
    angleArg (Q - G.pos x) = angleArg (initDir G x y) := by
  obtain ⟨hu, r, hr, heq⟩ := RotAux.initDir_spec G h
  set P := G.pos x
  have hn : 0 < ‖Q - P‖ := norm_pos_iff.2 (sub_ne_zero.2 hQ)
  set lam := min (1 / 2 : ℝ) (r / (2 * ‖Q - P‖))
  have hlam : 0 < lam := lt_min (by norm_num) (by positivity)
  have hlam1 : lam ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hz : P + lam • (Q - P) ∈ segment ℝ P Q := by
    rw [segment_eq_image']; exact ⟨lam, ⟨hlam.le, hlam1⟩, rfl⟩
  have hd : dist (P + lam • (Q - P)) P < r := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hlam.le]
    have : lam ≤ r / (2 * ‖Q - P‖) := min_le_right _ _
    calc lam * ‖Q - P‖ ≤ r / (2 * ‖Q - P‖) * ‖Q - P‖ := by gcongr
      _ = r / 2 := by field_simp
      _ < r := by linarith
  have hmem : P + lam • (Q - P) ∈ arc G x y ∩ Metric.ball (G.pos x) r := ⟨hseg hz, hd⟩
  rw [heq] at hmem
  obtain ⟨τ, ⟨hτ0, -⟩, hτ⟩ := hmem
  have hτ' : τ • initDir G x y = lam • (Q - P) := by
    have := hτ; simp only [P] at this ⊢; exact add_left_cancel this
  have hτpos : 0 < τ := by
    rcases eq_or_lt_of_le hτ0 with h0 | h0
    · exfalso; rw [← h0, zero_smul] at hτ'
      rcases smul_eq_zero.1 hτ'.symm with h1 | h1
      · exact hlam.ne' h1
      · exact hn.ne' (by rw [h1, norm_zero])
    · exact h0
  rw [← SecAux.arg_smul hlam, ← hτ', SecAux.arg_smul hτpos]

theorem chain_le {m : ℕ} {t : ℕ → ℝ} (hmono : ∀ j < m, t j < t (j + 1)) {i j : ℕ} (hij : i ≤ j)
    (hjm : j ≤ m) : t i ≤ t j := by
  induction j with
  | zero => rw [Nat.le_zero.1 hij]
  | succ j ih =>
    rcases Nat.lt_or_eq_of_le hij with h | h
    · exact (ih (by omega) (by omega)).trans (hmono j (by omega)).le
    · rw [h]

/-- **Along one side of an edge arc** of a subgraph `H`, in the complement of the drawing of `H`:
from a sector at `b` ending at the initial direction of `bc` to any sector at `c` starting at the
initial direction of `cb`. -/
theorem arc_side (G : PeriodicPlaneGraph V) (H : SimpleGraph V) {b c : V} (hH : H.Adj b c)
    (hG : G.graph.Adj b c) {x₀ u : Plane} {θ θ' ρ ρ' : ℝ} (hθ : 0 < θ)
    (hu : ccwAngle u (initDir G b c) = θ) (hρ : 0 < ρ)
    (hsec : SecAux.sec (G.pos b) u θ ρ ⊆ connectedComponentIn (trace G H)ᶜ x₀)
    (hθ' : 0 < θ') (hρ' : 0 < ρ') :
    ∃ y ∈ SecAux.sec (G.pos c) (initDir G c b) θ' ρ',
      y ∈ connectedComponentIn (trace G H)ᶜ x₀ := by
  classical
  set γ := G.embedding.edge hG
  set Γ := γ.extend
  have hΓ : Continuous Γ := γ.continuous_extend
  have hinj : Set.InjOn Γ (Set.Icc 0 1) := by
    intro s hs s' hs' h
    simp only [Γ] at h
    rw [Path.extend_apply γ hs, Path.extend_apply γ hs'] at h
    exact congrArg Subtype.val (G.embedding.edge_injective hG h)
  have hrange : Γ '' Set.Icc 0 1 = arc G b c := by
    simp only [arc, dif_pos hG]; exact γ.image_extend_of_subset le_rfl
  have hΓ0 : Γ 0 = G.pos b := by
    simp only [Γ, Path.extend_zero]; exact congrFun G.embedding_pos b
  have hΓ1 : Γ 1 = G.pos c := by
    simp only [Γ, Path.extend_one]; exact congrFun G.embedding_pos c
  obtain ⟨L, hL⟩ := G.embedding.edge_polygonal hG
  obtain ⟨m, t, hm, ht0, htm, hmono, hpiece⟩ := PolyAux.chain_exists hΓ hinj
    (by rw [γ.image_extend_of_subset le_rfl]; exact hL)
  have hI : ∀ j ≤ m, t j ∈ Set.Icc (0 : ℝ) 1 := fun j hj =>
    ⟨ht0 ▸ chain_le hmono (Nat.zero_le _) hj, htm ▸ chain_le hmono hj le_rfl⟩
  -- the other arcs
  set R := {p | ∃ a' b', (H.Adj a' b' ∧ ¬((a' = b ∧ b' = c) ∨ (a' = c ∧ b' = b))) ∧
    p ∈ arc G a' b'}
  have hR : IsClosed R := isClosed_arcs G _
  have hO : trace G H ⊆ R ∪ Γ '' Set.Icc 0 1 := by
    rintro p ⟨a', b', hab, hp⟩
    by_cases he : (a' = b ∧ b' = c) ∨ (a' = c ∧ b' = b)
    · right; rw [hrange]
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hp
      · rwa [arc_symm]
    · left; exact ⟨a', b', ⟨hab, he⟩, hp⟩
  have hRA : ∀ s ∈ Set.Ioo (0 : ℝ) 1, Γ s ∉ R := by
    rintro s hs ⟨a', b', ⟨-, he⟩, hp⟩
    have hk := adj_of_mem_arc hp
    have hsA : Γ s ∈ Set.range γ := by
      rw [← γ.image_extend_of_subset le_rfl]; exact ⟨s, Set.Ioo_subset_Icc_self hs, rfl⟩
    have hne' : ¬((b = a' ∧ c = b') ∨ (b = b' ∧ c = a')) := by
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact he (Or.inl ⟨h1.symm, h2.symm⟩)
      · exact he (Or.inr ⟨h2.symm, h1.symm⟩)
    have hp' := hp
    simp only [arc, dif_pos hk] at hp'
    have h3 := (G.embedding.edge_inter hG hk hne' ⟨hsA, hp'⟩).1
    rw [G.embedding_pos] at h3
    rcases h3 with h | h
    · have := hinj (Set.Ioo_subset_Icc_self hs) ⟨le_rfl, zero_le_one⟩ (h.trans hΓ0.symm)
      linarith [hs.1]
    · have := hinj (Set.Ioo_subset_Icc_self hs) ⟨zero_le_one, le_rfl⟩
        ((show Γ s = G.pos c from h).trans hΓ1.symm)
      linarith [hs.2]
  -- the directions at the ends
  have hstart : angleArg (Γ (t 1) - Γ 0) = angleArg (initDir G b c) := by
    rw [hΓ0]
    refine dir_of_seg G hG (fun h => ?_) ?_
    · have := hinj (hI 1 hm) ⟨le_rfl, zero_le_one⟩ (h.trans hΓ0.symm)
      linarith [hmono 0 hm]
    · rw [← hΓ0, ← ht0, ← hpiece 0 hm, ← hrange]
      exact Set.image_mono (Set.Icc_subset_Icc (hI 0 (Nat.zero_le _)).1 (hI 1 hm).2)
  have hend : angleArg (initDir G c b) = angleArg (Γ (t (m - 1)) - Γ 1) := by
    rw [hΓ1]; symm
    have hm1 : m - 1 + 1 = m := by omega
    refine dir_of_seg G hG.symm (fun h => ?_) ?_
    · have := hinj (hI (m - 1) (by omega)) ⟨zero_le_one, le_rfl⟩ (h.trans hΓ1.symm)
      have := hmono (m - 1) (by omega); rw [hm1, htm] at this; linarith
    · have hp := hpiece (m - 1) (by omega)
      rw [hm1, htm, hΓ1] at hp
      rw [arc_symm, segment_symm, ← hp, ← hrange]
      exact Set.image_mono (Set.Icc_subset_Icc (hI (m - 1) (by omega)).1 le_rfl)
  obtain ⟨y, hy, hyF⟩ := SecAux.side_path hΓ hinj hm ht0 htm hmono hpiece hR hO hRA hθ
    (by rw [SecAux.cc_congr_right u hstart]; exact hu) hρ (by rw [hΓ0]; exact hsec) hend hθ' hρ'
  exact ⟨y, by rw [← hΓ1]; exact hy, hyF⟩

end TrAux

namespace CornerAux

open Metric Filter Topology

/-- The corner of the dart `(a, b)` at `b`: the sector from the initial direction of `ba` to that
of the next edge counterclockwise. -/
def corner (G : PeriodicPlaneGraph V) (a b : V) (r : ℝ) : Set Plane :=
  SecAux.sec (G.pos b) (initDir G b a)
    (ccwAngle (initDir G b a) (initDir G b (drawSucc G b a))) r

theorem corner_avoid (G : PeriodicPlaneGraph V) (b : V) : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ a,
    G.graph.Adj b a → Disjoint (corner G a b r) (TrAux.trace G G.graph) := by
  filter_upwards [TrAux.local_trace G G.graph b] with r hr
  intro a ha
  refine SecAux.sec_avoid hr fun u' hu' => ?_
  obtain ⟨y, hy, -, rfl⟩ := TrAux.mem_dirs.1 hu'
  exact (RotAux.drawSucc_spec G ha).2 y hy

theorem corner_preconnected (G : PeriodicPlaneGraph V) (a b : V) {r : ℝ} (hr : 0 < r) :
    IsPreconnected (corner G a b r) :=
  SecAux.sec_preconnected _ _ (AngleAux.cc_mem _ _).2 hr

theorem corner_nonempty (G : PeriodicPlaneGraph V) {a b : V} (hab : G.graph.Adj b a) {r : ℝ}
    (hr : 0 < r) : (corner G a b r).Nonempty := by
  have hw : initDir G b a ≠ 0 := by
    intro h; have := (RotAux.initDir_spec G hab).1; rw [h, norm_zero] at this
    exact zero_ne_one this
  obtain ⟨c, hc⟩ := (SecAux.arrival_ev (P := G.pos b) hw (AngleAux.cc_mem (initDir G b a)
    (initDir G b (drawSucc G b a))).1).exists
  set n := ‖initDir G b a + c • SecAux.rot90 (initDir G b a)‖
  have hs : 0 < r / (2 * (n + 1)) := by positivity
  refine ⟨_, hc _ hs r ?_⟩
  have : r / (2 * (n + 1)) * n < r / (2 * (n + 1)) * (2 * (n + 1)) := by
    gcongr; linarith [norm_nonneg (initDir G b a + c • SecAux.rot90 (initDir G b a))]
  rwa [div_mul_cancel₀ _ (by positivity)] at this

/-- **Consecutive corners of a face lie in one face of the drawing.** -/
theorem corner_step (G : PeriodicPlaneGraph V) {a b : V} (hab : G.graph.Adj b a) {x₀ : Plane}
    {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (h1 : corner G a b r ⊆ connectedComponentIn (TrAux.trace G G.graph)ᶜ x₀)
    (h2 : Disjoint (corner G b (drawSucc G b a) r') (TrAux.trace G G.graph)) :
    corner G b (drawSucc G b a) r' ⊆ connectedComponentIn (TrAux.trace G G.graph)ᶜ x₀ := by
  have hbc : G.graph.Adj b (drawSucc G b a) := (RotAux.drawSucc_spec G hab).1
  obtain ⟨y, hy, hyF⟩ := TrAux.arc_side G G.graph hbc hbc (u := initDir G b a)
    (θ' := ccwAngle (initDir G (drawSucc G b a) b)
      (initDir G (drawSucc G b a) (drawSucc G (drawSucc G b a) b)))
    (AngleAux.cc_mem _ _).1 rfl hr h1 (AngleAux.cc_mem _ _).1 hr'
  exact SecAux.sub_comp (corner_preconnected G _ _ hr')
    (fun z hz hzO => Set.disjoint_left.1 h2 hz hzO) hy hyF

end CornerAux

namespace LenAux

theorem shift_neg_shift (G : PeriodicPlaneGraph V) (a : Pt 2) (y : V) :
    G.shift (-a) (G.shift a y) = y := by
  rw [← G.shift_add, neg_add_cancel, G.shift_zero]

theorem card_nbrs_shift (G : PeriodicPlaneGraph V) (a : Pt 2) (v : V) :
    (G.graph.neighborFinset (G.shift a v)).card = (G.graph.neighborFinset v).card := by
  classical
  have : G.graph.neighborFinset (G.shift a v) =
      (G.graph.neighborFinset v).image (G.shift a) := by
    ext y
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_image]
    constructor
    · intro h
      refine ⟨G.shift (-a) y, ?_, RotAux.shift_back' G a y⟩
      rw [← G.shift_adj a, RotAux.shift_back']; exact h
    · rintro ⟨y', hy', rfl⟩; exact (G.shift_adj a v y').2 hy'
  rw [this, Finset.card_image_of_injective _ fun y y' h => by
    rw [← shift_neg_shift G a y, h, shift_neg_shift]]

/-- The degrees are bounded (finitely many orbits). -/
theorem degree_bound (G : PeriodicPlaneGraph V) :
    ∃ Δ : ℕ, ∀ v, (G.graph.neighborFinset v).card ≤ Δ := by
  refine ⟨G.representatives.sup fun v => (G.graph.neighborFinset v).card, fun x => ?_⟩
  obtain ⟨v, hv, a, rfl⟩ := G.covers x
  rw [card_nbrs_shift]
  exact Finset.le_sup (f := fun v => (G.graph.neighborFinset v).card) hv

/-- Every vertex has a neighbour (the graph is connected, with a vertex and a distinct
translate). -/
theorem exists_adj (G : PeriodicPlaneGraph V) (x : V) : ∃ y, G.graph.Adj x y := by
  obtain ⟨x', hx'⟩ : ∃ x', x' = G.shift (Pi.single 0 1) x := ⟨_, rfl⟩
  have hne : x ≠ x' := by
    intro h
    have h1 := congrArg G.pos h
    rw [hx', G.pos_shift] at h1
    have h0 : G.period (fun i => ((Pi.single (0 : Fin 2) (1 : ℤ) : Pt 2) i : ℝ)) = 0 := by
      have := congrArg (· - G.pos x) h1; simpa using this.symm
    rw [LinearEquiv.map_eq_zero_iff] at h0
    have := congrFun h0 0
    simp at this
  obtain ⟨p⟩ := G.connected.preconnected x x'
  cases p with
  | nil => exact absurd rfl hne
  | cons h _ => exact ⟨_, h⟩

/-- The drawing is the union of the edge arcs. -/
theorem trace_eq (G : PeriodicPlaneGraph V) : G.embedding.trace = TrAux.trace G G.graph := by
  ext p; constructor
  · rintro (⟨x, rfl⟩ | ⟨x, y, h, hp⟩)
    · obtain ⟨y, hy⟩ := exists_adj G x
      refine ⟨x, y, hy, ?_⟩
      rw [show G.embedding.pos x = G.pos x from congrFun G.embedding_pos x]
      exact (TrAux.pos_mem_arc G hy).1
    · exact ⟨x, y, h, by simp only [arc, dif_pos h]; exact hp⟩
  · rintro ⟨a, b, h, hp⟩
    simp only [arc, dif_pos h] at hp
    exact Or.inr ⟨a, b, h, hp⟩

end LenAux

namespace RestrAux

open Metric Filter Topology

theorem cc_diff {w s z : Plane} (h : ccwAngle w s < ccwAngle w z) :
    ccwAngle s z = ccwAngle w z - ccwAngle w s := by
  have hm := AngleAux.cc_mem s z
  rcases AngleAux.cc_add w s z with h1 | h1
  · linarith
  · linarith [hm.2, (AngleAux.cc_mem w z).2, (AngleAux.cc_mem w s).1]

/-- **The successors go around counterclockwise**: the neighbours before the `k`-th successor are
the earlier successors. -/
theorem before_succ (G : PeriodicPlaneGraph V) {v w : V} (hw : G.graph.Adj v w) :
    ∀ k, 0 < k → ∀ y, G.graph.Adj v y →
      ccwAngle (initDir G v w) (initDir G v y) <
        ccwAngle (initDir G v w) (initDir G v ((drawSucc G v)^[k] w)) →
      ∃ i, 0 < i ∧ i < k ∧ (drawSucc G v)^[i] w = y := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    intro y hy hlt
    have hs : G.graph.Adj v ((drawSucc G v)^[k] w) :=
      RotationSystem.RestrictAux.iterate_adj (drawingRotation G) hw k
    rw [Function.iterate_succ_apply'] at hlt
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · exact absurd ((RotAux.drawSucc_spec G hw).2 y hy) (not_le.2 hlt)
    · rcases lt_trichotomy (ccwAngle (initDir G v w) (initDir G v y))
        (ccwAngle (initDir G v w) (initDir G v ((drawSucc G v)^[k] w))) with h | h | h
      · obtain ⟨i, hi, hik, hie⟩ := ih hkpos y hy h
        exact ⟨i, hi, by omega, hie⟩
      · refine ⟨k, hkpos, by omega, ?_⟩
        by_contra hne
        exact RotAux.arg_ne G hs hy hne (AngleAux.arg_eq_of_cc_eq h).symm
      · exfalso
        have h1 := cc_diff h
        have h2 := cc_diff (h.trans hlt)
        have h3 := (RotAux.drawSucc_spec G hs).2 y hy
        rw [h1, h2] at h3
        linarith

/-- **The induced rotation of a subgraph takes the first neighbour in the subgraph
counterclockwise.** -/
theorem restrict_min (G : PeriodicPlaneGraph V) {H : SimpleGraph V} (hH : H ≤ G.graph) {v w : V}
    (hw : G.graph.Adj v w) (y : V) (hy : H.Adj v y) :
    ccwAngle (initDir G v w) (initDir G v ((drawingRotation G).restrictSucc H v w)) ≤
      ccwAngle (initDir G v w) (initDir G v y) := by
  have hex := RotationSystem.DeleteAux.exists_next' (drawingRotation G) hH hw hy
  obtain ⟨m, hm, -, hmin, heq⟩ := RotationSystem.DeleteAux.restrictSucc_spec' (drawingRotation G) hex
  rw [heq]
  by_contra hlt; push Not at hlt
  obtain ⟨i, hi, him, hie⟩ := before_succ G hw m hm y (hH hy) hlt
  exact hmin i hi him (by rw [show (drawingRotation G).succ v = drawSucc G v from rfl, hie]; exact hy)

theorem restrict_adj (G : PeriodicPlaneGraph V) {H : SimpleGraph V} (hH : H ≤ G.graph) {v w : V}
    (hw : H.Adj v w) : H.Adj v ((drawingRotation G).restrictSucc H v w) := by
  have hex := RotationSystem.DeleteAux.exists_next' (drawingRotation G) hH (hH hw) hw
  obtain ⟨m, -, hadj, -, heq⟩ := RotationSystem.DeleteAux.restrictSucc_spec' (drawingRotation G) hex
  rw [heq]; exact hadj

/-- The corner of a dart `(a, b)` of a subgraph `H`, for the induced rotation. -/
def cornerH (G : PeriodicPlaneGraph V) (H : SimpleGraph V) (a b : V) (r : ℝ) : Set Plane :=
  SecAux.sec (G.pos b) (initDir G b a)
    (ccwAngle (initDir G b a) (initDir G b ((drawingRotation G).restrictSucc H b a))) r

theorem cornerH_avoid (G : PeriodicPlaneGraph V) {H : SimpleGraph V} (hH : H ≤ G.graph) (b : V) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ a, G.graph.Adj b a →
      Disjoint (cornerH G H a b r) (TrAux.trace G H) := by
  filter_upwards [TrAux.local_trace G H b] with r hr
  intro a ha
  refine SecAux.sec_avoid hr fun u' hu' => ?_
  obtain ⟨y, -, hy, rfl⟩ := TrAux.mem_dirs.1 hu'
  exact restrict_min G hH ha y hy

theorem cornerH_step (G : PeriodicPlaneGraph V) {H : SimpleGraph V} (hH : H ≤ G.graph) {a b : V}
    (hab : H.Adj b a) {x₀ : Plane} {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (h1 : cornerH G H a b r ⊆ connectedComponentIn (TrAux.trace G H)ᶜ x₀)
    (h2 : Disjoint (cornerH G H b ((drawingRotation G).restrictSucc H b a) r')
      (TrAux.trace G H)) :
    cornerH G H b ((drawingRotation G).restrictSucc H b a) r' ⊆
      connectedComponentIn (TrAux.trace G H)ᶜ x₀ := by
  have hbc := restrict_adj G hH hab
  set c := (drawingRotation G).restrictSucc H b a
  obtain ⟨y, hy, hyF⟩ := TrAux.arc_side G H hbc (hH hbc) (u := initDir G b a)
    (θ' := ccwAngle (initDir G c b) (initDir G c ((drawingRotation G).restrictSucc H c b)))
    (AngleAux.cc_mem _ _).1 rfl hr h1 (AngleAux.cc_mem _ _).1 hr'
  exact SecAux.sub_comp (SecAux.sec_preconnected _ _ (AngleAux.cc_mem _ _).2 hr')
    (fun z hz hzO => Set.disjoint_left.1 h2 hz hzO) hy hyF

theorem cornerH_nonempty (G : PeriodicPlaneGraph V) (H : SimpleGraph V) {a b : V}
    (hab : G.graph.Adj b a) {r : ℝ} (hr : 0 < r) : (cornerH G H a b r).Nonempty := by
  have hw : initDir G b a ≠ 0 := by
    intro h; have := (RotAux.initDir_spec G hab).1; rw [h, norm_zero] at this
    exact zero_ne_one this
  obtain ⟨c, hc⟩ := (SecAux.arrival_ev (P := G.pos b) hw (AngleAux.cc_mem (initDir G b a)
    (initDir G b ((drawingRotation G).restrictSucc H b a))).1).exists
  set n := ‖initDir G b a + c • SecAux.rot90 (initDir G b a)‖
  have hs : 0 < r / (2 * (n + 1)) := by positivity
  refine ⟨_, hc _ hs r ?_⟩
  have : r / (2 * (n + 1)) * n < r / (2 * (n + 1)) * (2 * (n + 1)) := by
    gcongr; linarith [norm_nonneg (initDir G b a + c • SecAux.rot90 (initDir G b a))]
  rwa [div_mul_cancel₀ _ (by positivity)] at this

end RestrAux

namespace CycAux

open Classical in
/-- The arc of `xy`, as a function on `ℝ`. -/
def arcFun (G : PeriodicPlaneGraph V) (x y : V) : ℝ → Plane :=
  if h : G.graph.Adj x y then (G.embedding.edge h).extend else fun _ => G.pos x

theorem arcFun_eq (G : PeriodicPlaneGraph V) {x y : V} (h : G.graph.Adj x y) :
    arcFun G x y = (G.embedding.edge h).extend := by simp only [arcFun, dif_pos h]

theorem arcFun_spec (G : PeriodicPlaneGraph V) {x y : V} (h : G.graph.Adj x y) :
    Continuous (arcFun G x y) ∧ Set.InjOn (arcFun G x y) (Set.Icc 0 1) ∧
      arcFun G x y '' Set.Icc 0 1 = arc G x y ∧ arcFun G x y 0 = G.pos x ∧
      arcFun G x y 1 = G.pos y := by
  rw [arcFun_eq G h]
  set γ := G.embedding.edge h
  refine ⟨γ.continuous_extend, fun s hs s' hs' he => ?_, ?_, ?_, ?_⟩
  · rw [Path.extend_apply γ hs, Path.extend_apply γ hs'] at he
    exact congrArg Subtype.val (G.embedding.edge_injective h he)
  · simp only [arc, dif_pos h]; exact γ.image_extend_of_subset le_rfl
  · rw [Path.extend_zero]; exact congrFun G.embedding_pos x
  · rw [Path.extend_one]; exact congrFun G.embedding_pos y

theorem arc_chain (G : PeriodicPlaneGraph V) {x y : V} (h : G.graph.Adj x y) :
    ∃ m : ℕ, ∃ t : ℕ → ℝ, 0 < m ∧ t 0 = 0 ∧ t m = 1 ∧ (∀ j < m, t j < t (j + 1)) ∧
      ∀ j < m, arcFun G x y '' Set.Icc (t j) (t (j + 1)) =
        segment ℝ (arcFun G x y (t j)) (arcFun G x y (t (j + 1))) := by
  obtain ⟨hc, hi, him, -, -⟩ := arcFun_spec G h
  obtain ⟨L, hL⟩ := G.embedding.edge_polygonal h
  refine PolyAux.chain_exists (L := L) hc hi ?_
  rw [him]; simp only [arc, dif_pos h]; exact hL

open Classical in
/-- The number of segments of the chain of the arc of `xy`. -/
def chM (G : PeriodicPlaneGraph V) (x y : V) : ℕ :=
  if h : G.graph.Adj x y then Classical.choose (arc_chain G h) else 0

open Classical in
/-- The break parameters of the chain of the arc of `xy`. -/
def chT (G : PeriodicPlaneGraph V) (x y : V) : ℕ → ℝ :=
  if h : G.graph.Adj x y then Classical.choose (Classical.choose_spec (arc_chain G h))
  else fun _ => 0

theorem ch_spec (G : PeriodicPlaneGraph V) {x y : V} (h : G.graph.Adj x y) :
    0 < chM G x y ∧ chT G x y 0 = 0 ∧ chT G x y (chM G x y) = 1 ∧
      (∀ j < chM G x y, chT G x y j < chT G x y (j + 1)) ∧
      ∀ j < chM G x y, arcFun G x y '' Set.Icc (chT G x y j) (chT G x y (j + 1)) =
        segment ℝ (arcFun G x y (chT G x y j)) (arcFun G x y (chT G x y (j + 1))) := by
  simp only [chM, chT, dif_pos h]
  exact Classical.choose_spec (Classical.choose_spec (arc_chain G h))

/-- The chain of segments of the arc of `xy`, from `x` to `y`. -/
def pieces (G : PeriodicPlaneGraph V) (x y : V) : List (Plane × Plane) :=
  (List.range (chM G x y)).map fun j =>
    (arcFun G x y (chT G x y j), arcFun G x y (chT G x y (j + 1)))

theorem sum_chain (f : Plane → ZMod 2) (g : ℕ → Plane) (m : ℕ) :
    (((List.range m).map fun j => (g j, g (j + 1))).map fun P => f P.1 + f P.2).sum =
      f (g 0) + f (g m) := by
  induction m with
  | zero => simp [Parity.add_self_zmod_two]
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.map_append, List.sum_append, ih]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [show f (g 0) + f (g m) + (f (g m) + f (g (m + 1))) =
      f (g 0) + f (g (m + 1)) + (f (g m) + f (g m)) by ring, Parity.add_self_zmod_two, add_zero]

/-- The chain of an arc has boundary its two ends, modulo two. -/
theorem pieces_boundary (G : PeriodicPlaneGraph V) {x y : V} (h : G.graph.Adj x y)
    (f : Plane → ZMod 2) :
    ((pieces G x y).map fun P => f P.1 + f P.2).sum = f (G.pos x) + f (G.pos y) := by
  obtain ⟨-, ht0, htm, -, -⟩ := ch_spec G h
  obtain ⟨-, -, -, h0, h1⟩ := arcFun_spec G h
  rw [pieces, sum_chain f (fun j => arcFun G x y (chT G x y j)), ht0, htm, h0, h1]

theorem iUnion_Icc_chain {m : ℕ} {t : ℕ → ℝ} (hm : 0 < m) (hmono : ∀ j < m, t j < t (j + 1)) :
    (⋃ j ∈ Finset.range m, Set.Icc (t j) (t (j + 1))) = Set.Icc (t 0) (t m) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm'
    · simp
    · rw [Finset.range_add_one, Finset.set_biUnion_insert, ih hm' (fun j hj => hmono j (by omega)),
        Set.union_comm]
      exact Set.Icc_union_Icc_eq_Icc (TrAux.chain_le hmono (Nat.zero_le m) (by omega))
        (hmono m (by omega)).le

theorem poly_pieces (G : PeriodicPlaneGraph V) {x y : V} (h : G.graph.Adj x y) :
    PolyAux.poly (pieces G x y) = arc G x y := by
  obtain ⟨hm, ht0, htm, hmono, hpiece⟩ := ch_spec G h
  obtain ⟨-, -, him, -, -⟩ := arcFun_spec G h
  have hI : Set.Icc (0 : ℝ) 1 = Set.Icc (chT G x y 0) (chT G x y (chM G x y)) := by
    rw [ht0, htm]
  rw [← him, hI, ← iUnion_Icc_chain hm hmono, Set.image_iUnion₂]
  ext z
  simp only [PolyAux.poly, pieces, List.mem_map, List.mem_range, Set.mem_iUnion, Finset.mem_range,
    exists_prop]
  constructor
  · rintro ⟨_, ⟨j, hj, rfl⟩, hz⟩; exact ⟨j, hj, by rw [hpiece j hj]; exact hz⟩
  · rintro ⟨j, hj, hz⟩; exact ⟨_, ⟨j, hj, rfl⟩, by rw [hpiece j hj] at hz; exact hz⟩

theorem chT_mem (G : PeriodicPlaneGraph V) {x y : V} (h : G.graph.Adj x y) {i : ℕ}
    (hi : i ≤ chM G x y) : chT G x y i ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨-, ht0, htm, hmono, -⟩ := ch_spec G h
  exact ⟨ht0 ▸ TrAux.chain_le hmono (Nat.zero_le _) hi, htm ▸ TrAux.chain_le hmono hi le_rfl⟩

theorem pieces_nondeg (G : PeriodicPlaneGraph V) {x y : V} (h : G.graph.Adj x y) :
    ∀ P ∈ pieces G x y, P.1 ≠ P.2 := by
  obtain ⟨-, -, -, hmono, -⟩ := ch_spec G h
  obtain ⟨-, hi, -, -, -⟩ := arcFun_spec G h
  intro P hP
  simp only [pieces, List.mem_map, List.mem_range] at hP
  obtain ⟨j, hj, rfl⟩ := hP
  intro he
  exact (hmono j hj).ne (hi (chT_mem G h hj.le) (chT_mem G h hj) he)

/-- The chain of an arc starts with a segment at `x`; the others lie beyond it on the arc. -/
theorem pieces_first (G : PeriodicPlaneGraph V) {x y : V} (h : G.graph.Adj x y) :
    ∃ rest, pieces G x y = (G.pos x, arcFun G x y (chT G x y 1)) :: rest ∧
      PolyAux.poly rest ⊆ arcFun G x y '' Set.Icc (chT G x y 1) 1 := by
  obtain ⟨hm, ht0, htm, hmono, hpiece⟩ := ch_spec G h
  obtain ⟨-, -, -, h0, -⟩ := arcFun_spec G h
  obtain ⟨n, hn⟩ : ∃ n, chM G x y = n + 1 := ⟨chM G x y - 1, by omega⟩
  refine ⟨(List.range n).map fun j =>
    (arcFun G x y (chT G x y (j + 1)), arcFun G x y (chT G x y (j + 1 + 1))), ?_, ?_⟩
  · rw [pieces, hn, List.range_succ_eq_map, List.map_cons, List.map_map, ht0, h0]; rfl
  · intro z hz
    simp only [PolyAux.poly, List.mem_map, List.mem_range, Set.mem_iUnion, exists_prop] at hz
    obtain ⟨_, ⟨j, hj, rfl⟩, hz⟩ := hz
    rw [← hpiece (j + 1) (by omega)] at hz
    obtain ⟨s, hs, rfl⟩ := hz
    exact ⟨s, ⟨(TrAux.chain_le hmono (by omega) (by omega)).trans hs.1,
      hs.2.trans (htm ▸ TrAux.chain_le hmono (by omega) le_rfl)⟩, rfl⟩

/-- The chain of segments of a walk. -/
def wpieces (G : PeriodicPlaneGraph V) {K : SimpleGraph V} {a b : V} (W : K.Walk a b) :
    List (Plane × Plane) :=
  W.darts.flatMap fun d => pieces G d.fst d.snd

theorem wpieces_boundary (G : PeriodicPlaneGraph V) {K : SimpleGraph V} (hK : K ≤ G.graph)
    {a b : V} (W : K.Walk a b) (f : Plane → ZMod 2) :
    ((wpieces G W).map fun P => f P.1 + f P.2).sum = f (G.pos a) + f (G.pos b) := by
  induction W with
  | nil => simp [wpieces, Parity.add_self_zmod_two]
  | @cons x y z h W ih =>
    simp only [wpieces] at ih ⊢
    rw [SimpleGraph.Walk.darts_cons, List.flatMap_cons, List.map_append, List.sum_append, ih,
      pieces_boundary G (hK h)]
    rw [show f (G.pos x) + f (G.pos y) + (f (G.pos y) + f (G.pos z)) =
      f (G.pos x) + f (G.pos z) + (f (G.pos y) + f (G.pos y)) by ring,
      Parity.add_self_zmod_two, add_zero]

theorem mem_poly_flatMap {α : Type} (l : List α) (g : α → List (Plane × Plane)) (z : Plane) :
    z ∈ PolyAux.poly (l.flatMap g) ↔ ∃ x ∈ l, z ∈ PolyAux.poly (g x) := by
  simp only [PolyAux.poly, List.mem_flatMap, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨P, ⟨x, hx, hP⟩, hz⟩; exact ⟨x, hx, P, hP, hz⟩
  · rintro ⟨x, hx, P, hP, hz⟩; exact ⟨P, ⟨x, hx, hP⟩, hz⟩

theorem mem_poly_wpieces (G : PeriodicPlaneGraph V) {K : SimpleGraph V} (hK : K ≤ G.graph)
    {a b : V} (W : K.Walk a b) (z : Plane) :
    z ∈ PolyAux.poly (wpieces G W) ↔ ∃ d ∈ W.darts, z ∈ arc G d.fst d.snd := by
  rw [wpieces, mem_poly_flatMap]
  constructor
  · rintro ⟨d, hd, hz⟩; exact ⟨d, hd, by rwa [poly_pieces G (hK d.adj)] at hz⟩
  · rintro ⟨d, hd, hz⟩; exact ⟨d, hd, by rwa [poly_pieces G (hK d.adj)]⟩

theorem wpieces_nondeg (G : PeriodicPlaneGraph V) {K : SimpleGraph V} (hK : K ≤ G.graph)
    {a b : V} (W : K.Walk a b) : ∀ P ∈ wpieces G W, P.1 ≠ P.2 := by
  intro P hP
  simp only [wpieces, List.mem_flatMap] at hP
  obtain ⟨d, -, hP⟩ := hP
  exact pieces_nondeg G (hK d.adj) P hP

theorem mem_poly_append {l₁ l₂ : List (Plane × Plane)} {z : Plane} :
    z ∈ PolyAux.poly (l₁ ++ l₂) ↔ z ∈ PolyAux.poly l₁ ∨ z ∈ PolyAux.poly l₂ := by
  simp only [PolyAux.poly, Set.mem_iUnion, List.mem_append, exists_prop]
  constructor
  · rintro ⟨P, hP | hP, hz⟩
    · exact Or.inl ⟨P, hP, hz⟩
    · exact Or.inr ⟨P, hP, hz⟩
  · rintro (⟨P, hP, hz⟩ | ⟨P, hP, hz⟩)
    · exact ⟨P, Or.inl hP, hz⟩
    · exact ⟨P, Or.inr hP, hz⟩

theorem det_toE (dir : Parity.Plane) (a b : Plane) :
    PolyAux.det (b - a) (PAux.toE.symm dir) =
      -(Parity.hgt dir (PAux.toE b) - Parity.hgt dir (PAux.toE a)) := by
  simp [PolyAux.det, Parity.hgt, Parity.Plane.det]; ring

/-- A predecessor in the induced rotation. -/
theorem exists_pred (G : PeriodicPlaneGraph V) {H : SimpleGraph V} (hH : H ≤ G.graph) {v u : V}
    (hvu : H.Adj v u) : ∃ p, H.Adj v p ∧ (drawingRotation G).restrictSucc H v p = u := by
  obtain ⟨R', hR'⟩ := (drawingRotation G).restrictSucc_spec hH
  have h1 : H.Adj v (R'.succ v u) := R'.succ_adj hvu
  obtain ⟨k, hk⟩ := R'.cycle h1 hvu
  refine ⟨(R'.succ v)^[k] u, RotationSystem.RestrictAux.iterate_adj R' hvu k, ?_⟩
  rw [← hR', ← Function.iterate_succ_apply' (R'.succ v), Function.iterate_succ_apply]
  exact hk

end CycAux

/-- **D2.** The rotation of the drawing separates cycles. -/
theorem drawingRotation_separatesCycles (G : PeriodicPlaneGraph V) :
    (drawingRotation G).SeparatesCycles := by
  classical
  intro H hH _hfin u v huv hreach k
  set O := TrAux.trace G H
  -- radii of the corners
  have hrad : ∀ b, ∃ r > 0, ∀ a, G.graph.Adj b a →
      Disjoint (RestrAux.cornerH G H a b r) O := fun b =>
    ((RestrAux.cornerH_avoid G hH b).and self_mem_nhdsWithin).exists.imp fun r h => ⟨h.2, h.1⟩
  choose rad hrad0 hradO using hrad
  -- the polygon of a cycle through `uv`
  obtain ⟨W⟩ := hreach
  have hW : H.deleteEdges {s(u, v)} ≤ G.graph := (H.deleteEdges_le _).trans hH
  have hvu : G.graph.Adj v u := hH huv.symm
  set L := CycAux.pieces G v u ++ CycAux.wpieces G W
  have hclosed : PAux.Closed L := fun f => by
    rw [List.map_append, List.sum_append, CycAux.pieces_boundary G hvu,
      CycAux.wpieces_boundary G hW,
      show f (G.pos v) + f (G.pos u) + (f (G.pos u) + f (G.pos v)) =
        (f (G.pos v) + f (G.pos v)) + (f (G.pos u) + f (G.pos u)) by ring,
      Parity.add_self_zmod_two, Parity.add_self_zmod_two, add_zero]
  have hnd : ∀ P ∈ L, P.1 ≠ P.2 := by
    intro P hP; rcases List.mem_append.1 hP with h | h
    · exact CycAux.pieces_nondeg G hvu P h
    · exact CycAux.wpieces_nondeg G hW W P h
  have hLO : PolyAux.poly L ⊆ O := by
    intro z hz
    rcases CycAux.mem_poly_append.1 hz with h | h
    · rw [CycAux.poly_pieces G hvu] at h; exact ⟨v, u, huv.symm, h⟩
    · obtain ⟨d, -, hd⟩ := (CycAux.mem_poly_wpieces G hW W z).1 h
      exact ⟨d.fst, d.snd, (SimpleGraph.deleteEdges_adj.1 d.adj).1, hd⟩
  obtain ⟨dir, hdir, hdirL⟩ := PAux.exists_dir L hnd
  set par := PAux.par dir L
  have hconst : ∀ {S : Set Plane}, IsPreconnected S → Disjoint S O → ∀ x ∈ S, ∀ y ∈ S,
      par x = par y := fun hS hSO x hx y hy =>
    PAux.par_const hdir hdirL hclosed hS
      (fun z hz hzL => Set.disjoint_left.1 hSO hz (hLO hzL)) hx hy
  have hcornerC : ∀ a b, G.graph.Adj b a → IsPreconnected (RestrAux.cornerH G H a b (rad b)) :=
    fun a b _ => SecAux.sec_preconnected _ _ (AngleAux.cc_mem _ _).2 (hrad0 b)
  -- the face step preserves the parity of the corners
  have hstep : ∀ a b, H.Adj b a → ∀ x ∈ RestrAux.cornerH G H a b (rad b),
      ∀ y ∈ RestrAux.cornerH G H b ((drawingRotation G).restrictSucc H b a)
        (rad ((drawingRotation G).restrictSucc H b a)), par y = par x := by
    intro a b hab x hx y hy
    have hxO : x ∉ O := Set.disjoint_left.1 (hradO b a (hH hab)) hx
    have h1 := SecAux.sub_comp (hcornerC a b (hH hab))
      (fun z hz hzO => Set.disjoint_left.1 (hradO b a (hH hab)) hz hzO) hx
      (mem_connectedComponentIn hxO)
    have h2 := RestrAux.cornerH_step G hH hab (hrad0 b) (hrad0 _) h1
      (hradO _ b (hH (RestrAux.restrict_adj G hH hab)).symm)
    exact hconst isPreconnected_connectedComponentIn
      (Set.disjoint_left.2 fun z hz => connectedComponentIn_subset _ _ hz) y (h2 hy) x
      (mem_connectedComponentIn hxO)
  -- the parity is constant on the corners of the face of `(u, v)`
  obtain ⟨x₀, hx₀⟩ := RestrAux.cornerH_nonempty G H hvu (hrad0 v)
  set fs := fun e : V × V => (e.2, (drawingRotation G).restrictSucc H e.2 e.1)
  have hinv : ∀ j, H.Adj (fs^[j] (u, v)).1 (fs^[j] (u, v)).2 ∧
      ∀ y ∈ RestrAux.cornerH G H (fs^[j] (u, v)).1 (fs^[j] (u, v)).2 (rad (fs^[j] (u, v)).2),
        par y = par x₀ := by
    intro j
    induction j with
    | zero => exact ⟨huv, fun y hy => hconst (hcornerC u v hvu) (hradO v u hvu) y hy x₀ hx₀⟩
    | succ j ih =>
      obtain ⟨hadj, hpar⟩ := ih
      rw [Function.iterate_succ_apply']
      refine ⟨(RestrAux.restrict_adj G hH hadj.symm), fun y hy => ?_⟩
      obtain ⟨x, hx⟩ := RestrAux.cornerH_nonempty G H (hH hadj.symm) (hrad0 _)
      rw [hstep _ _ hadj.symm x hx y hy, hpar x hx]
  -- the predecessor `p` of `u` at `v`: the face step takes `(p, v)` to `(v, u)`
  obtain ⟨p, hpv, hpu⟩ := CycAux.exists_pred G hH huv.symm
  -- the first segment of the arc `vu`
  obtain ⟨rest, hrest, hrestA⟩ := CycAux.pieces_first G hvu
  obtain ⟨-, hΓi, hΓim, hΓ0, hΓ1⟩ := CycAux.arcFun_spec G hvu
  obtain ⟨hm, ht0, -, hmono, hpiece⟩ := CycAux.ch_spec G hvu
  set Γ := CycAux.arcFun G v u
  set t₁ := CycAux.chT G v u 1
  set q₁ := Γ t₁
  set e := q₁ - G.pos v
  have ht₁ : t₁ ∈ Set.Icc (0 : ℝ) 1 := CycAux.chT_mem G hvu hm
  have ht₁pos : 0 < t₁ := by have := hmono 0 hm; rwa [ht0] at this
  have hq₁ : q₁ ≠ G.pos v := fun h => by
    have := hΓi ht₁ ⟨le_rfl, zero_le_one⟩ (h.trans hΓ0.symm); linarith
  have he : e ≠ 0 := sub_ne_zero.2 hq₁
  have hseg : segment ℝ (G.pos v) q₁ = Γ '' Set.Icc 0 t₁ := by
    have := hpiece 0 hm; rw [ht0, hΓ0] at this; exact this.symm
  have hLeq : L = [] ++ (G.pos v, q₁) :: (rest ++ CycAux.wpieces G W) := by
    simp only [L, hrest, List.nil_append, List.cons_append]
  have hdirL' := hdirL; rw [hLeq] at hdirL'
  have hdet : PolyAux.det e (PAux.toE.symm dir) ≠ 0 := by
    rw [CycAux.det_toE]
    have := hdirL (PAux.toE (G.pos v), PAux.toE q₁)
      (List.mem_map.2 ⟨(G.pos v, q₁), by rw [hLeq]; simp, rfl⟩)
    intro h; exact this (by linarith [neg_eq_zero.1 h])
  have hdirv : angleArg e = angleArg (initDir G v u) :=
    TrAux.dir_of_seg G hvu hq₁ (by
      rw [hseg, ← hΓim]; exact Set.image_mono (Set.Icc_subset_Icc le_rfl ht₁.2))
  -- a point of the first segment near `v`, on no other segment
  set ρ := rad v
  have hρ : 0 < ρ := hrad0 v
  set lam := min (1 / 2 : ℝ) (ρ / (4 * (‖e‖ + 1)))
  have hlam : 0 < lam := lt_min (by norm_num) (by positivity)
  have hlam1 : lam < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hlamρ : lam * ‖e‖ < ρ / 2 := by
    have h1 : lam ≤ ρ / (4 * (‖e‖ + 1)) := min_le_right _ _
    calc lam * ‖e‖ ≤ ρ / (4 * (‖e‖ + 1)) * ‖e‖ := by gcongr
      _ ≤ ρ / (4 * (‖e‖ + 1)) * (‖e‖ + 1) := by gcongr; linarith
      _ = ρ / 4 := by field_simp
      _ < ρ / 2 := by linarith
  set p₀ := G.pos v + lam • e
  have hp₀seg : p₀ ∈ openSegment ℝ (G.pos v) q₁ := by
    rw [openSegment_eq_image']; exact ⟨lam, ⟨hlam, hlam1⟩, rfl⟩
  obtain ⟨s₀, hs₀, hs₀e⟩ : p₀ ∈ Γ '' Set.Icc 0 t₁ := by
    rw [← hseg]; exact openSegment_subset_segment _ _ _ hp₀seg
  obtain ⟨hne1, hne2⟩ := SecAux.inner_ne hq₁.symm ⟨hlam, hlam1⟩
  have hs₀' : s₀ ∈ Set.Ioo 0 t₁ := by
    refine ⟨lt_of_le_of_ne hs₀.1 ?_, lt_of_le_of_ne hs₀.2 ?_⟩
    · rintro rfl; exact hne1 (hs₀e.symm.trans hΓ0)
    · rintro rfl; exact hne2 hs₀e.symm
  have hs₀I : s₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨hs₀.1, hs₀.2.trans ht₁.2⟩
  have hp₀rest : p₀ ∉ PolyAux.poly (rest ++ CycAux.wpieces G W) := by
    intro h
    rcases CycAux.mem_poly_append.1 h with h | h
    · obtain ⟨s', hs', he'⟩ := hrestA h
      have := hΓi ⟨ht₁.1.trans hs'.1, hs'.2⟩ hs₀I (he'.trans hs₀e.symm)
      linarith [hs'.1, hs₀'.2]
    · obtain ⟨d, -, hzd⟩ := (CycAux.mem_poly_wpieces G hW W p₀).1 h
      have hdadj := SimpleGraph.deleteEdges_adj.1 d.adj
      have hk := hH hdadj.1
      have hne' : ¬((v = d.fst ∧ u = d.snd) ∨ (v = d.snd ∧ u = d.fst)) := by
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> apply hdadj.2
        · rw [← h1, ← h2, Set.mem_singleton_iff, Sym2.eq_swap]
        · rw [← h1, ← h2, Set.mem_singleton_iff]
      have hA : p₀ ∈ Set.range (G.embedding.edge hvu) := by
        have : p₀ ∈ arc G v u := by rw [← hΓim]; exact ⟨s₀, hs₀I, hs₀e⟩
        simpa only [arc, dif_pos hvu] using this
      have hB : p₀ ∈ Set.range (G.embedding.edge hk) := by
        simpa only [arc, dif_pos hk] using hzd
      have h3 := (G.embedding.edge_inter hvu hk hne' ⟨hA, hB⟩).1
      rw [G.embedding_pos] at h3
      rcases h3 with h3 | h3
      · exact hne1 h3
      · have := hΓi hs₀I ⟨zero_le_one, le_rfl⟩ (hs₀e.trans ((show p₀ = G.pos u from h3).trans
          hΓ1.symm))
        linarith [hs₀'.2, ht₁.2]
  obtain ⟨δ, hδ, hflip⟩ := PAux.par_flip hdir hdirL' hp₀seg (by simp [PolyAux.poly]) hp₀rest
  -- the two flip points lie in the corners of `(u, v)` and of `(p, v)`
  have hθa := (AngleAux.cc_mem (initDir G v u)
    (initDir G v ((drawingRotation G).restrictSucc H v u))).1
  have hθb := (AngleAux.cc_mem (initDir G v p)
    (initDir G v ((drawingRotation G).restrictSucc H v p))).1
  have hu' : ccwAngle (initDir G v p) e =
      ccwAngle (initDir G v p) (initDir G v ((drawingRotation G).restrictSucc H v p)) := by
    rw [hpu]; exact SecAux.cc_congr_right _ hdirv
  have hev := SecAux.flip_points (P := G.pos v) (u' := initDir G v p) he hdet hθa hθb hu' hlam
    hlamρ
  obtain ⟨t, ht, htδ⟩ := (hev.and (Ioo_mem_nhdsGT hδ)).exists
  obtain ⟨-, -, k3⟩ := hflip t htδ.1 htδ.2
  rw [← hLeq] at k3
  have hcuv : SecAux.sec (G.pos v) e (ccwAngle (initDir G v u)
      (initDir G v ((drawingRotation G).restrictSucc H v u))) ρ = RestrAux.cornerH G H u v ρ := by
    rw [RestrAux.cornerH, SecAux.sec_congr hdirv]
  -- the parity on the corner of `(p, v)` is that on the corner of `(v, u)`
  obtain ⟨y, hy⟩ := RestrAux.cornerH_nonempty G H (hH huv) (hrad0 u)
  have hpv' : ∀ x ∈ RestrAux.cornerH G H p v ρ, par y = par x := by
    intro x hx
    have := hstep p v hpv x hx
    rw [hpu] at this
    exact this y hy
  -- if the face of `(u, v)` contained `(v, u)`, both corners would have the parity of `x₀`
  intro hk
  have hy0 : par y = par x₀ := by
    have := (hinv k).2
    rw [hk] at this
    exact this y hy
  have hx0 := (hinv 0).2
  simp only [Function.iterate_zero, id] at hx0
  have key : ∀ a : ZMod 2, a ≠ a + 1 := by decide
  have k3' : par (G.pos v + lam • e - t • PAux.toE.symm dir) =
      par (G.pos v + lam • e + t • PAux.toE.symm dir) + 1 := k3
  rcases ht with ⟨hA, hB⟩ | ⟨hA, hB⟩
  · rw [hcuv] at hA
    have e1 := hx0 _ hA
    have e2 := hpv' _ hB
    rw [← e2, hy0, e1] at k3'
    exact key _ k3'
  · rw [hcuv] at hB
    have e1 := hx0 _ hB
    have e2 := hpv' _ hA
    rw [e1, ← e2, hy0] at k3'
    exact key _ k3'

/-- **D3.** The faces of the rotation of the drawing have bounded length. -/
theorem drawingRotation_faceLength (G : PeriodicPlaneGraph V) :
    ∃ ℓ : ℕ, (drawingRotation G).FaceLengthLE ℓ := by
  classical
  obtain ⟨L, hL⟩ := G.bounded_faces
  obtain ⟨Δ, hΔ⟩ := LenAux.degree_bound G
  refine ⟨L * Δ, fun u₀ v₀ h₀ => ?_⟩
  set O := TrAux.trace G G.graph
  set R := drawingRotation G
  -- a radius for the corners at each vertex
  have hrad : ∀ b, ∃ r > 0, ∀ a, G.graph.Adj b a → Disjoint (CornerAux.corner G a b r) O :=
    fun b => ((CornerAux.corner_avoid G b).and self_mem_nhdsWithin).exists.imp
      fun r h => ⟨h.2, h.1⟩
  choose rad hrad0 hradO using hrad
  set d := fun k : ℕ => R.faceSucc^[k] (u₀, v₀)
  have hd : ∀ k, G.graph.Adj (d k).1 (d k).2 := fun k =>
    (RotationSystem.FaceAux.faceSucc_mapsTo R).iterate k h₀
  -- the corners of the face lie in one face `F` of the drawing
  obtain ⟨x₀, hx₀⟩ := CornerAux.corner_nonempty G h₀.symm (hrad0 v₀)
  have hx₀O : x₀ ∉ O := Set.disjoint_left.1 (hradO v₀ u₀ h₀.symm) hx₀
  set F := connectedComponentIn Oᶜ x₀
  have hcorner : ∀ k, CornerAux.corner G (d k).1 (d k).2 (rad (d k).2) ⊆ F := by
    intro k
    induction k with
    | zero =>
      exact SecAux.sub_comp (CornerAux.corner_preconnected G _ _ (hrad0 _))
        (fun z hz hzO => Set.disjoint_left.1 (hradO v₀ u₀ h₀.symm) hz hzO) hx₀
        (mem_connectedComponentIn hx₀O)
    | succ k ih =>
      have heq : d (k + 1) = ((d k).2, drawSucc G (d k).2 (d k).1) := by
        simp only [d, Function.iterate_succ_apply']; rfl
      rw [heq]
      exact CornerAux.corner_step G (hd k).symm (hrad0 _) (hrad0 _) ih
        (hradO _ _ (RotAux.drawSucc_spec G (hd k).symm).1.symm)
  have hface : G.embedding.IsFace F := ⟨x₀, by rw [LenAux.trace_eq]; exact hx₀O,
    by rw [LenAux.trace_eq]⟩
  have hinc : ∀ k, G.embedding.Incident F (d k).2 := by
    intro k
    have hcl : G.pos (d k).2 ∈ closure F := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨y, hy⟩ := CornerAux.corner_nonempty G (hd k).symm (lt_min hε (hrad0 (d k).2))
      refine ⟨y, hcorner k (SecAux.sec_mono le_rfl (min_le_right _ _) hy), ?_⟩
      rw [dist_comm]; exact lt_of_lt_of_le hy.1 (min_le_left _ _)
    have hnF : G.pos (d k).2 ∉ F := fun h => (connectedComponentIn_subset _ _ h)
      ⟨_, _, hd k, (TrAux.pos_mem_arc G (hd k)).2⟩
    show G.embedding.pos (d k).2 ∈ frontier F
    rw [show G.embedding.pos (d k).2 = G.pos (d k).2 from congrFun G.embedding_pos _,
      frontier, Set.mem_sdiff]
    exact ⟨hcl, fun h => hnF (interior_subset h)⟩
  -- so the face visits at most `L Δ` darts
  obtain ⟨hIfin, hIcard⟩ := hL F hface
  set I := hIfin.toFinset
  set D := I.biUnion fun b => (G.graph.neighborFinset b).image fun a => (a, b)
  have hDcard : D.card ≤ L * Δ := by
    calc D.card ≤ ∑ b ∈ I, ((G.graph.neighborFinset b).image fun a => (a, b)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _b ∈ I, Δ := Finset.sum_le_sum fun b _ => Finset.card_image_le.trans (hΔ b)
      _ = I.card * Δ := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ L * Δ := by
        gcongr; rw [← Set.ncard_eq_toFinset_card _ hIfin]; exact hIcard
  have hmaps : ∀ k ∈ Finset.range (L * Δ + 1), d k ∈ D := by
    intro k _
    simp only [D, Finset.mem_biUnion, Finset.mem_image, SimpleGraph.mem_neighborFinset]
    exact ⟨(d k).2, by simp only [I, Set.Finite.mem_toFinset]; exact hinc k, (d k).1,
      (hd k).symm, rfl⟩
  obtain ⟨i, hi, j, hj, hij, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (by rw [Finset.card_range]; omega) hmaps
  simp only [Finset.mem_range] at hi hj
  have key : ∀ i j, i < j → d i = d j → R.faceSucc^[j - i] (u₀, v₀) = (u₀, v₀) := by
    intro i j hlt h
    have h' : R.faceSucc^[i] (R.faceSucc^[j - i] (u₀, v₀)) = R.faceSucc^[i] (u₀, v₀) := by
      rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hlt.le]; exact h.symm
    exact (RotationSystem.FaceAux.faceSucc_injOn R).iterate (RotationSystem.FaceAux.faceSucc_mapsTo R) i
      ((RotationSystem.FaceAux.faceSucc_mapsTo R).iterate _ h₀) h₀ h'
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · exact ⟨j - i, by omega, by omega, key i j h heq⟩
  · exact ⟨i - j, by omega, by omega, key j i h heq.symm⟩

end StationaryHarmonic.Lattice.PlanarPeriodic
