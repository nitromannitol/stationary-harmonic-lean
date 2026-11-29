import StationaryHarmonic.Lattice.PlanarPeriodic.Drawing

/-!
# Helpers of `CoreParity`: the crossing parity at the corners of a vertex

For neighbours `a ≠ b` of `x` and a walk `M` from `a` to `b` avoiding `x`, the polygon of the
closed walk `x a M b x` has a crossing parity (`Drawing.lean`, `drawingRotation_separatesCycles`). It is constant on each corner
at `x` (the corner of `(w, x)`, between `w` and its successor `σ w`), and from the corner of `w`
to that of `σ w` it changes exactly when `σ w ∈ {a, b}` (`corner_parity`), as in the proof of
`drawingRotation_separatesCycles`. The parity is also constant on the corners of a face
(`face_par`) and along walks whose arcs avoid the polygon (`walk_par`).
-/

noncomputable section

open Finset Metric Filter Topology

namespace StationaryHarmonic.Lattice.PlanarPeriodic.CoreAux.CoreParityAux

variable {V : Type} {G : PeriodicPlaneGraph V}

theorem isClosed_poly (L : List (Plane × Plane)) : IsClosed (PolyAux.poly L) :=
  L.finite_toSet.isClosed_biUnion fun _ _ => PolyAux.isClosed_seg _ _

theorem mem_arc_iff {x w : V} (h : G.graph.Adj x w) {p : Plane} :
    p ∈ arc G x w ↔ p ∈ Set.range (G.embedding.edge h) := by
  simp only [arc, dif_pos h]

/-- Two arcs of distinct edges meet only at common ends. -/
theorem arc_inter {x w y z : V} {p : Plane} (hp : p ∈ arc G x w) (hq : p ∈ arc G y z)
    (hne : ¬((x = y ∧ w = z) ∨ (x = z ∧ w = y))) :
    (p = G.pos x ∨ p = G.pos w) ∧ (p = G.pos y ∨ p = G.pos z) := by
  have h := TrAux.adj_of_mem_arc hp
  have k := TrAux.adj_of_mem_arc hq
  have := G.embedding.edge_inter h k hne ⟨(mem_arc_iff h).1 hp, (mem_arc_iff k).1 hq⟩
  rw [G.embedding_pos] at this
  simpa only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff] using this

/-- A point of the arc of `xw` other than its ends lies on no other arc. -/
theorem not_mem_arc {x w y z : V} {p : Plane} (hp : p ∈ arc G x w) (hpx : p ≠ G.pos x)
    (hpw : p ≠ G.pos w) (hne : ¬((x = y ∧ w = z) ∨ (x = z ∧ w = y))) : p ∉ arc G y z := by
  intro hq
  rcases (arc_inter hp hq hne).1 with h | h
  · exact hpx h
  · exact hpw h

/-- Arcs of edges without common ends are disjoint. -/
theorem arc_disj {x w y z : V} (hxy : x ≠ y) (hxz : x ≠ z) (hwy : w ≠ y) (hwz : w ≠ z)
    {p : Plane} (hp : p ∈ arc G x w) : p ∉ arc G y z := by
  intro hq
  have hinj := G.pos_injective
  obtain ⟨h1 | h1, h2 | h2⟩ := arc_inter hp hq (by tauto) <;> rw [h1] at h2
  · exact hxy (hinj h2)
  · exact hxz (hinj h2)
  · exact hwy (hinj h2)
  · exact hwz (hinj h2)

/-- Two arcs at `x` meet only at `x`. -/
theorem arc_inter_at {x w a : V} (hwa : w ≠ a) {p : Plane} (hp : p ∈ arc G x w)
    (hpa : p ∈ arc G x a) : p = G.pos x := by
  have hxa : x ≠ a := (TrAux.adj_of_mem_arc hpa).ne
  obtain ⟨h1 | h1, h2 | h2⟩ := arc_inter hp hpa (by tauto)
  · exact h1
  · exact h1
  · exact h2
  · exact absurd (G.pos_injective (h1.symm.trans h2)) hwa

/-- The first segment of the arc of `xw`. -/
theorem first_open {x w : V} (h : G.graph.Adj x w) : ∃ q₁ : Plane, ∃ rest,
    CycAux.pieces G x w = (G.pos x, q₁) :: rest ∧ q₁ ≠ G.pos x ∧
    angleArg (q₁ - G.pos x) = angleArg (initDir G x w) ∧
    ∀ p ∈ openSegment ℝ (G.pos x) q₁, p ∈ arc G x w ∧ p ≠ G.pos x ∧ p ≠ G.pos w ∧
      p ∉ PolyAux.poly rest := by
  obtain ⟨rest, hrest, hrestA⟩ := CycAux.pieces_first G h
  obtain ⟨-, hΓi, hΓim, hΓ0, hΓ1⟩ := CycAux.arcFun_spec G h
  obtain ⟨hm, ht0, -, hmono, hpiece⟩ := CycAux.ch_spec G h
  set Γ := CycAux.arcFun G x w
  set t₁ := CycAux.chT G x w 1
  have ht₁ : t₁ ∈ Set.Icc (0 : ℝ) 1 := CycAux.chT_mem G h hm
  have ht₁pos : 0 < t₁ := by have := hmono 0 hm; rwa [ht0] at this
  have hq₁ : Γ t₁ ≠ G.pos x := fun h' => by
    have := hΓi ht₁ ⟨le_rfl, zero_le_one⟩ (h'.trans hΓ0.symm); linarith
  have hseg : segment ℝ (G.pos x) (Γ t₁) = Γ '' Set.Icc 0 t₁ := by
    have := hpiece 0 hm; rw [ht0, hΓ0] at this; exact this.symm
  have hsub : Γ '' Set.Icc 0 t₁ ⊆ arc G x w := by
    rw [← hΓim]; exact Set.image_mono (Set.Icc_subset_Icc le_rfl ht₁.2)
  refine ⟨Γ t₁, rest, hrest, hq₁, TrAux.dir_of_seg G h hq₁ (hseg ▸ hsub), fun p hp => ?_⟩
  have hpx : p ≠ G.pos x := fun e => hq₁ (left_mem_openSegment_iff.1 (e ▸ hp)).symm
  have hpq : p ≠ Γ t₁ := fun e => hq₁ (right_mem_openSegment_iff.1
    (e ▸ hp : Γ t₁ ∈ openSegment ℝ (G.pos x) (Γ t₁))).symm
  obtain ⟨s₀, hs₀, rfl⟩ : p ∈ Γ '' Set.Icc 0 t₁ := hseg ▸ openSegment_subset_segment _ _ _ hp
  have hs₀I : s₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨hs₀.1, hs₀.2.trans ht₁.2⟩
  have hs₀' : s₀ < t₁ := lt_of_le_of_ne hs₀.2 fun e => hpq (by rw [e])
  refine ⟨hsub ⟨s₀, hs₀, rfl⟩, hpx, fun e => ?_, fun hr => ?_⟩
  · have := hΓi hs₀I ⟨zero_le_one, le_rfl⟩ (e.trans hΓ1.symm); linarith [ht₁.2]
  · obtain ⟨s', hs', he'⟩ := hrestA hr
    have := hΓi ⟨ht₁.1.trans hs'.1, hs'.2⟩ hs₀I he'
    linarith [hs'.1]

theorem exists_lam {e : Plane} {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧ lam * ‖e‖ < ρ / 2 := by
  refine ⟨min (1 / 2 : ℝ) (ρ / (4 * (‖e‖ + 1))), lt_min (by norm_num) (by positivity),
    lt_of_le_of_lt (min_le_left _ _) (by norm_num), ?_⟩
  have h1 : min (1 / 2 : ℝ) (ρ / (4 * (‖e‖ + 1))) ≤ ρ / (4 * (‖e‖ + 1)) := min_le_right _ _
  calc min (1 / 2 : ℝ) (ρ / (4 * (‖e‖ + 1))) * ‖e‖ ≤ ρ / (4 * (‖e‖ + 1)) * ‖e‖ := by gcongr
    _ ≤ ρ / (4 * (‖e‖ + 1)) * (‖e‖ + 1) := by gcongr; linarith
    _ = ρ / 4 := by field_simp
    _ < ρ / 2 := by linarith

/-- The two sides of the first segment of the arc of `x σw'` near `x` are the corners of `σ w'`
and of `w'`. -/
theorem corner_pts {x w' : V} {e d' : Plane} (he : e ≠ 0)
    (hdir : angleArg e = angleArg (initDir G x (drawSucc G x w')))
    (hd : PolyAux.det e d' ≠ 0) {ρ lam : ℝ} (hlam : 0 < lam) (hlamρ : lam * ‖e‖ < ρ / 2) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (G.pos x + lam • e + t • d' ∈ CornerAux.corner G (drawSucc G x w') x ρ ∧
        G.pos x + lam • e - t • d' ∈ CornerAux.corner G w' x ρ) ∨
      (G.pos x + lam • e + t • d' ∈ CornerAux.corner G w' x ρ ∧
        G.pos x + lam • e - t • d' ∈ CornerAux.corner G (drawSucc G x w') x ρ) := by
  have hθa := (AngleAux.cc_mem (initDir G x (drawSucc G x w'))
    (initDir G x (drawSucc G x (drawSucc G x w')))).1
  have hθb := (AngleAux.cc_mem (initDir G x w') (initDir G x (drawSucc G x w'))).1
  have hu' : ccwAngle (initDir G x w') e =
      ccwAngle (initDir G x w') (initDir G x (drawSucc G x w')) :=
    SecAux.cc_congr_right _ hdir
  have hev := SecAux.flip_points (P := G.pos x) (u' := initDir G x w') he hd hθa hθb hu' hlam
    hlamρ
  have hc : SecAux.sec (G.pos x) e (ccwAngle (initDir G x (drawSucc G x w'))
      (initDir G x (drawSucc G x (drawSucc G x w')))) ρ =
        CornerAux.corner G (drawSucc G x w') x ρ := by
    rw [CornerAux.corner, SecAux.sec_congr hdir]
  rw [hc] at hev
  exact hev

/-- The parity is constant on a corner missing the polygon. -/
theorem corner_const {L : List (Plane × Plane)} {d : Parity.Plane}
    (hd : Parity.Plane.IsDirection d)
    (hdL : ∀ P ∈ PAux.eL L, Parity.hgt d P.1 ≠ Parity.hgt d P.2) (hC : PAux.Closed L)
    {a b : V} {r : ℝ} (hr : 0 < r) (h : Disjoint (CornerAux.corner G a b r) (PolyAux.poly L)) :
    ∀ y ∈ CornerAux.corner G a b r, ∀ z ∈ CornerAux.corner G a b r,
      PAux.par d L y = PAux.par d L z := fun _ hy _ hz =>
  PAux.par_const hd hdL hC (CornerAux.corner_preconnected G a b hr)
    (fun _ hw hwL => Set.disjoint_left.1 h hw hwL) hy hz

/-- **The parity flips** between the corners of `w'` and `σ w'` when the first segment of the
arc of `x σw'` is a segment of the polygon. -/
theorem flip_step {x w' : V} {q₁ : Plane} (hq₁ : q₁ ≠ G.pos x)
    (hdir : angleArg (q₁ - G.pos x) = angleArg (initDir G x (drawSucc G x w')))
    {L L₁ L₂ : List (Plane × Plane)} (hL : L = L₁ ++ (G.pos x, q₁) :: L₂)
    (hoff : ∀ p ∈ openSegment ℝ (G.pos x) q₁, p ∉ PolyAux.poly L₁ ∧ p ∉ PolyAux.poly L₂)
    {d : Parity.Plane} (hd : Parity.Plane.IsDirection d)
    (hdL : ∀ P ∈ PAux.eL L, Parity.hgt d P.1 ≠ Parity.hgt d P.2)
    (hC : PAux.Closed L) {r : ℝ} (hr : 0 < r)
    (h1 : Disjoint (CornerAux.corner G (drawSucc G x w') x r) (PolyAux.poly L))
    (h2 : Disjoint (CornerAux.corner G w' x r) (PolyAux.poly L)) :
    ∀ y₁ ∈ CornerAux.corner G (drawSucc G x w') x r, ∀ y₂ ∈ CornerAux.corner G w' x r,
      PAux.par d L y₁ = PAux.par d L y₂ + 1 := by
  subst hL
  set L := L₁ ++ (G.pos x, q₁) :: L₂
  set e := q₁ - G.pos x
  have he : e ≠ 0 := sub_ne_zero.2 hq₁
  have hdet : PolyAux.det e (PAux.toE.symm d) ≠ 0 := by
    rw [CycAux.det_toE]
    have := hdL (PAux.toE (G.pos x), PAux.toE q₁)
      (List.mem_map.2 ⟨(G.pos x, q₁), by simp [L], rfl⟩)
    intro h; exact this (by linarith [neg_eq_zero.1 h])
  obtain ⟨lam, hlam, hlam1, hlamρ⟩ := exists_lam (e := e) hr
  have hp₀seg : G.pos x + lam • e ∈ openSegment ℝ (G.pos x) q₁ := by
    rw [openSegment_eq_image']; exact ⟨lam, ⟨hlam, hlam1⟩, rfl⟩
  obtain ⟨h1', h2'⟩ := hoff _ hp₀seg
  obtain ⟨δ, hδ, hflip⟩ := PAux.par_flip hd hdL hp₀seg h1' h2'
  have hev := corner_pts he hdir hdet (ρ := r) hlam hlamρ
  obtain ⟨t, ht, htδ⟩ := (hev.and (Ioo_mem_nhdsGT hδ)).exists
  obtain ⟨-, -, k3⟩ := hflip t htδ.1 htδ.2
  intro y₁ hy₁ y₂ hy₂
  have hc1 := corner_const hd hdL hC hr h1
  have hc2 := corner_const hd hdL hC hr h2
  have key : ∀ a b : ZMod 2, b = a + 1 → a = b + 1 := by decide
  rcases ht with ⟨hA, hB⟩ | ⟨hA, hB⟩
  · rw [hc1 _ hA y₁ hy₁, hc2 _ hB y₂ hy₂] at k3; exact key _ _ k3
  · rw [hc2 _ hA y₂ hy₂, hc1 _ hB y₁ hy₁] at k3; exact k3

/-- **The parity does not change** between the corners of `w'` and `σ w'` when the arc of
`x σw'` meets the polygon only at `x`; it is also the parity of a point of that arc. -/
theorem noflip_step {x w' : V} (hw' : G.graph.Adj x w') {L : List (Plane × Plane)}
    {d : Parity.Plane} (hd : Parity.Plane.IsDirection d)
    (hdL : ∀ P ∈ PAux.eL L, Parity.hgt d P.1 ≠ Parity.hgt d P.2) (hC : PAux.Closed L)
    (hoff : ∀ p ∈ arc G x (drawSucc G x w'), p ≠ G.pos x → p ≠ G.pos (drawSucc G x w') →
      p ∉ PolyAux.poly L)
    {r : ℝ} (hr : 0 < r)
    (h1 : Disjoint (CornerAux.corner G (drawSucc G x w') x r) (PolyAux.poly L))
    (h2 : Disjoint (CornerAux.corner G w' x r) (PolyAux.poly L)) :
    ∃ p ∈ arc G x (drawSucc G x w'), p ≠ G.pos x ∧
      (∀ y₁ ∈ CornerAux.corner G (drawSucc G x w') x r, PAux.par d L y₁ = PAux.par d L p) ∧
      ∀ y₂ ∈ CornerAux.corner G w' x r, PAux.par d L y₂ = PAux.par d L p := by
  obtain ⟨q₁, _, -, hq₁, hdir, hopen⟩ := first_open (RotAux.drawSucc_spec G hw').1
  set e := q₁ - G.pos x
  have he : e ≠ 0 := sub_ne_zero.2 hq₁
  obtain ⟨lam, hlam, hlam1, hlamρ⟩ := exists_lam (e := e) hr
  have hp₀seg : G.pos x + lam • e ∈ openSegment ℝ (G.pos x) q₁ := by
    rw [openSegment_eq_image']; exact ⟨lam, ⟨hlam, hlam1⟩, rfl⟩
  set p₀ := G.pos x + lam • e
  obtain ⟨hp₀A, hp₀x, hp₀w, -⟩ := hopen p₀ hp₀seg
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (isClosed_poly L).isOpen_compl p₀
    (hoff p₀ hp₀A hp₀x hp₀w)
  set d' := SecAux.rot90 e
  have hd' : PolyAux.det e d' ≠ 0 := (SecAux.det_rot_pos he).ne'
  have hev := corner_pts he hdir hd' (ρ := r) hlam hlamρ
  have hδ' : 0 < δ / (‖d'‖ + 1) := by positivity
  obtain ⟨t, ht, ht0, htδ⟩ := (hev.and (Ioo_mem_nhdsGT hδ')).exists
  have hmem : ∀ s : ℝ, |s| ≤ t → p₀ + s • d' ∈ ball p₀ δ := fun s hs => by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    calc |s| * ‖d'‖ ≤ t * ‖d'‖ := by gcongr
      _ ≤ t * (‖d'‖ + 1) := by gcongr; linarith
      _ < δ / (‖d'‖ + 1) * (‖d'‖ + 1) := by gcongr
      _ = δ := div_mul_cancel₀ _ (by positivity)
  have hpb : ∀ z ∈ ball p₀ δ, PAux.par d L z = PAux.par d L p₀ := fun z hz =>
    PAux.par_const hd hdL hC (convex_ball p₀ δ).isPreconnected (fun w hw => hball hw) hz
      (mem_ball_self hδ)
  have hplus : PAux.par d L (p₀ + t • d') = PAux.par d L p₀ :=
    hpb _ (hmem t (by rw [abs_of_pos ht0]))
  have hminus : PAux.par d L (p₀ - t • d') = PAux.par d L p₀ := by
    rw [sub_eq_add_neg, ← neg_smul]
    exact hpb _ (hmem (-t) (by rw [abs_neg, abs_of_pos ht0]))
  have hc1 := corner_const hd hdL hC hr h1
  have hc2 := corner_const hd hdL hC hr h2
  refine ⟨p₀, hp₀A, hp₀x, fun y₁ hy₁ => ?_, fun y₂ hy₂ => ?_⟩
  · rcases ht with ⟨hA, -⟩ | ⟨-, hB⟩
    · rw [hc1 y₁ hy₁ _ hA, hplus]
    · rw [hc1 y₁ hy₁ _ hB, hminus]
  · rcases ht with ⟨-, hB⟩ | ⟨hA, -⟩
    · rw [hc2 y₂ hy₂ _ hB, hminus]
    · rw [hc2 y₂ hy₂ _ hA, hplus]

/-- A predecessor in the rotation at `x`. -/
theorem exists_pred {x w : V} (hw : G.graph.Adj x w) :
    ∃ w', G.graph.Adj x w' ∧ drawSucc G x w' = w := by
  have hit : ∀ k, G.graph.Adj x ((drawSucc G x)^[k] w) := by
    intro k
    induction k with
    | zero => exact hw
    | succ k ih => rw [Function.iterate_succ_apply']; exact (RotAux.drawSucc_spec G ih).1
  obtain ⟨k, hk⟩ := (drawingRotation G).cycle (RotAux.drawSucc_spec G hw).1 hw
  refine ⟨(drawSucc G x)^[k] w, hit k, ?_⟩
  rw [← Function.iterate_succ_apply' (drawSucc G x), Function.iterate_succ_apply]
  exact hk

/-- The polygon of the closed walk `x a M b x`, as a set. -/
def polyQ (G : PeriodicPlaneGraph V) (x a b : V) (M : G.graph.Walk a b) : Set Plane :=
  arc G x a ∪ arc G x b ∪ {z | ∃ d ∈ M.darts, z ∈ arc G d.fst d.snd}

theorem polyQ_subset_trace {x a b : V} (M : G.graph.Walk a b) :
    polyQ G x a b M ⊆ TrAux.trace G G.graph := by
  rintro z ((hz | hz) | ⟨d, -, hz⟩)
  · exact ⟨_, _, TrAux.adj_of_mem_arc hz, hz⟩
  · exact ⟨_, _, TrAux.adj_of_mem_arc hz, hz⟩
  · exact ⟨_, _, TrAux.adj_of_mem_arc hz, hz⟩

/-- An arc whose ends are off the polygon misses it. -/
theorem polyQ_disj {x a b y z : V} (M : G.graph.Walk a b) (hyx : y ≠ x) (hyM : y ∉ M.support)
    (hzx : z ≠ x) (hzM : z ∉ M.support) : Disjoint (arc G y z) (polyQ G x a b M) := by
  have ha := M.start_mem_support
  have hb := M.end_mem_support
  refine Set.disjoint_left.2 fun p hp hq => ?_
  rcases hq with (hq | hq) | ⟨d, hd, hq⟩
  · exact arc_disj hyx (ne_of_mem_of_not_mem ha hyM).symm hzx (ne_of_mem_of_not_mem ha hzM).symm
      hp hq
  · exact arc_disj hyx (ne_of_mem_of_not_mem hb hyM).symm hzx (ne_of_mem_of_not_mem hb hzM).symm
      hp hq
  · have h1 := M.dart_fst_mem_support_of_mem_darts hd
    have h2 := M.dart_snd_mem_support_of_mem_darts hd
    exact arc_disj (ne_of_mem_of_not_mem h1 hyM).symm (ne_of_mem_of_not_mem h2 hyM).symm
      (ne_of_mem_of_not_mem h1 hzM).symm (ne_of_mem_of_not_mem h2 hzM).symm hp hq

/-- The arc of `xu` without `x` misses the polygon when `u` is off it. -/
theorem polyQ_disj_at {x a b u : V} (M : G.graph.Walk a b) (huM : u ∉ M.support)
    (hxM : x ∉ M.support) {S : Set Plane} (hS : S ⊆ arc G x u) (hSx : G.pos x ∉ S) :
    Disjoint S (polyQ G x a b M) := by
  have ha := M.start_mem_support
  have hb := M.end_mem_support
  refine Set.disjoint_left.2 fun p hp hq => ?_
  have hpA := hS hp
  rcases hq with (hq | hq) | ⟨d, hd, hq⟩
  · exact hSx (arc_inter_at (ne_of_mem_of_not_mem ha huM).symm hpA hq ▸ hp)
  · exact hSx (arc_inter_at (ne_of_mem_of_not_mem hb huM).symm hpA hq ▸ hp)
  · have h1 := M.dart_fst_mem_support_of_mem_darts hd
    have h2 := M.dart_snd_mem_support_of_mem_darts hd
    exact arc_disj (ne_of_mem_of_not_mem h1 hxM).symm (ne_of_mem_of_not_mem h2 hxM).symm
      (ne_of_mem_of_not_mem h1 huM).symm (ne_of_mem_of_not_mem h2 huM).symm hpA hq

open Classical in
/-- **The corner parities at `x`** for the polygon of `x a M b x`. -/
theorem corner_parity {x a b : V} (ha : G.graph.Adj x a) (hb : G.graph.Adj x b) (hab : a ≠ b)
    (M : G.graph.Walk a b) (hM : x ∉ M.support) :
    ∃ par : Plane → ZMod 2, ∃ c : V → ZMod 2, ∃ r > 0,
      (∀ S : Set Plane, IsPreconnected S → Disjoint S (polyQ G x a b M) →
        ∀ y ∈ S, ∀ y' ∈ S, par y = par y') ∧
      (∀ w, G.graph.Adj x w → ∀ z ∈ CornerAux.corner G w x r, par z = c w) ∧
      (∀ w, G.graph.Adj x w → c (drawSucc G x w) =
        c w + if drawSucc G x w = a ∨ drawSucc G x w = b then 1 else 0) ∧
      (∀ w, G.graph.Adj x w → w ≠ a → w ≠ b →
        ∃ p ∈ arc G x w, p ≠ G.pos x ∧ par p = c w) := by
  classical
  set L := CycAux.pieces G x a ++ CycAux.pieces G x b ++ CycAux.wpieces G M
  have hclosed : PAux.Closed L := fun f => by
    rw [List.map_append, List.map_append, List.sum_append, List.sum_append,
      CycAux.pieces_boundary G ha, CycAux.pieces_boundary G hb,
      CycAux.wpieces_boundary G le_rfl M]
    have key : ∀ p q r : ZMod 2, p + q + (p + r) + (q + r) = 0 := by decide
    exact key _ _ _
  have hnd : ∀ P ∈ L, P.1 ≠ P.2 := by
    intro P hP
    rcases List.mem_append.1 hP with h | h
    · rcases List.mem_append.1 h with h | h
      · exact CycAux.pieces_nondeg G ha P h
      · exact CycAux.pieces_nondeg G hb P h
    · exact CycAux.wpieces_nondeg G le_rfl M P h
  have hpolyL : ∀ z, z ∈ PolyAux.poly L ↔ z ∈ polyQ G x a b M := by
    intro z
    rw [CycAux.mem_poly_append, CycAux.mem_poly_append, CycAux.poly_pieces G ha,
      CycAux.poly_pieces G hb, CycAux.mem_poly_wpieces G le_rfl M]
    rfl
  obtain ⟨dir, hdir, hdirL⟩ := PAux.exists_dir L hnd
  obtain ⟨r, hrO, hr⟩ := ((CornerAux.corner_avoid G x).and self_mem_nhdsWithin).exists
  have hr : (0 : ℝ) < r := hr
  have hrL : ∀ w, G.graph.Adj x w → Disjoint (CornerAux.corner G w x r) (PolyAux.poly L) :=
    fun w hw => (hrO w hw).mono_right fun z hz => polyQ_subset_trace M ((hpolyL z).1 hz)
  set par := PAux.par dir L
  let c : V → ZMod 2 := fun w =>
    if h : G.graph.Adj x w then par (CornerAux.corner_nonempty G h hr).some else 0
  have hc : ∀ w, G.graph.Adj x w → ∀ z ∈ CornerAux.corner G w x r, par z = c w := by
    intro w hw z hz
    simp only [c, dif_pos hw]
    exact corner_const hdir hdirL hclosed hr (hrL w hw) z hz _ (Set.Nonempty.some_mem _)
  have hxd : ∀ d ∈ M.darts, x ≠ d.fst ∧ x ≠ d.snd := fun d hd =>
    ⟨fun h => hM (h ▸ M.dart_fst_mem_support_of_mem_darts hd),
      fun h => hM (h ▸ M.dart_snd_mem_support_of_mem_darts hd)⟩
  -- a point of an arc at `x`, near `x`, is on no arc of `M`
  have hoffM : ∀ w, ∀ p ∈ arc G x w, p ≠ G.pos x → p ≠ G.pos w →
      p ∉ PolyAux.poly (CycAux.wpieces G M) := by
    intro w p hp hpx hpw hpM
    obtain ⟨d, hd, hpd⟩ := (CycAux.mem_poly_wpieces G le_rfl M p).1 hpM
    exact not_mem_arc hp hpx hpw (by have := hxd d hd; tauto) hpd
  have hno : ∀ w', G.graph.Adj x w' → drawSucc G x w' ≠ a → drawSucc G x w' ≠ b →
      ∃ p ∈ arc G x (drawSucc G x w'), p ≠ G.pos x ∧
        (∀ y₁ ∈ CornerAux.corner G (drawSucc G x w') x r, par y₁ = par p) ∧
        ∀ y₂ ∈ CornerAux.corner G w' x r, par y₂ = par p := by
    intro w' hw' hwa hwb
    refine noflip_step hw' hdir hdirL hclosed (fun p hp hpx hpw hpL => ?_) hr
      (hrL _ (RotAux.drawSucc_spec G hw').1) (hrL w' hw')
    rcases CycAux.mem_poly_append.1 hpL with h | h
    · rcases CycAux.mem_poly_append.1 h with h | h
      · rw [CycAux.poly_pieces G ha] at h; exact hpx (arc_inter_at hwa hp h)
      · rw [CycAux.poly_pieces G hb] at h; exact hpx (arc_inter_at hwb hp h)
    · exact hoffM _ p hp hpx hpw h
  refine ⟨par, c, r, hr, fun S hS hSQ y hy y' hy' => PAux.par_const hdir hdirL hclosed hS
    (fun z hz hzL => Set.disjoint_left.1 hSQ hz ((hpolyL z).1 hzL)) hy hy', hc, ?_, ?_⟩
  · intro w hw
    have hw₁ := (RotAux.drawSucc_spec G hw).1
    obtain ⟨y₁, hy₁⟩ := CornerAux.corner_nonempty G hw₁ hr
    obtain ⟨y₂, hy₂⟩ := CornerAux.corner_nonempty G hw hr
    rw [← hc _ hw₁ y₁ hy₁, ← hc w hw y₂ hy₂]
    by_cases hwa : drawSucc G x w = a
    · rw [if_pos (Or.inl hwa)]
      obtain ⟨q₁, rest, hrest, hq₁, hdir₁, hopen⟩ := first_open ha
      refine flip_step hq₁ (by rw [hwa]; exact hdir₁) (L₁ := [])
        (L₂ := rest ++ CycAux.pieces G x b ++ CycAux.wpieces G M) (by simp [L, hrest])
        (fun p hp => ?_) hdir hdirL hclosed hr (hrL _ hw₁) (hrL w hw) y₁ hy₁ y₂ hy₂
      obtain ⟨hpA, hpx, hpa, hpr⟩ := hopen p hp
      refine ⟨by simp [PolyAux.poly], fun hpL => ?_⟩
      rcases CycAux.mem_poly_append.1 hpL with h | h
      · rcases CycAux.mem_poly_append.1 h with h | h
        · exact hpr h
        · rw [CycAux.poly_pieces G hb] at h; exact hpx (arc_inter_at hab hpA h)
      · exact hoffM _ p hpA hpx hpa h
    by_cases hwb : drawSucc G x w = b
    · rw [if_pos (Or.inr hwb)]
      obtain ⟨q₁, rest, hrest, hq₁, hdir₁, hopen⟩ := first_open hb
      refine flip_step hq₁ (by rw [hwb]; exact hdir₁) (L₁ := CycAux.pieces G x a)
        (L₂ := rest ++ CycAux.wpieces G M) (by simp [L, hrest])
        (fun p hp => ?_) hdir hdirL hclosed hr (hrL _ hw₁) (hrL w hw) y₁ hy₁ y₂ hy₂
      obtain ⟨hpA, hpx, hpb, hpr⟩ := hopen p hp
      refine ⟨fun h => ?_, fun hpL => ?_⟩
      · rw [CycAux.poly_pieces G ha] at h; exact hpx (arc_inter_at (Ne.symm hab) hpA h)
      · rcases CycAux.mem_poly_append.1 hpL with h | h
        · exact hpr h
        · exact hoffM _ p hpA hpx hpb h
    · rw [if_neg (by tauto), add_zero]
      obtain ⟨p, -, -, hp1, hp2⟩ := hno w hw hwa hwb
      rw [hp1 y₁ hy₁, hp2 y₂ hy₂]
  · intro w hw hwa hwb
    obtain ⟨w', hw', rfl⟩ := exists_pred hw
    obtain ⟨p, hpA, hpx, hp1, -⟩ := hno w' hw' hwa hwb
    obtain ⟨y₁, hy₁⟩ := CornerAux.corner_nonempty G hw hr
    exact ⟨p, hpA, hpx, by rw [← hp1 y₁ hy₁, hc _ hw y₁ hy₁]⟩

/-- **The parity is constant on the corners of a face.** -/
theorem face_par {par : Plane → ZMod 2}
    (hconst : ∀ S : Set Plane, IsPreconnected S → Disjoint S (TrAux.trace G G.graph) →
      ∀ y ∈ S, ∀ y' ∈ S, par y = par y')
    {x p₁ p₂ : V} (h₁ : G.graph.Adj x p₁)
    (hface : (p₂, x) ∈ (drawingRotation G).face (p₁, x)) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ y₁ ∈ CornerAux.corner G p₁ x ρ, ∃ y₂ ∈ CornerAux.corner G p₂ x ρ, par y₁ = par y₂ := by
  classical
  set O := TrAux.trace G G.graph
  have hrad : ∀ b, ∃ r > 0, r ≤ ρ ∧ ∀ a, G.graph.Adj b a →
      Disjoint (CornerAux.corner G a b r) O := fun b =>
    ((CornerAux.corner_avoid G b).and (Ioc_mem_nhdsGT hρ)).exists.imp fun r h =>
      ⟨h.2.1, h.2.2, h.1⟩
  choose rad hrad0 hradρ hradO using hrad
  obtain ⟨x₀, hx₀⟩ := CornerAux.corner_nonempty G h₁ (hrad0 x)
  set fs := (drawingRotation G).faceSucc
  have hinv : ∀ j, G.graph.Adj (fs^[j] (p₁, x)).2 (fs^[j] (p₁, x)).1 ∧
      ∀ y ∈ CornerAux.corner G (fs^[j] (p₁, x)).1 (fs^[j] (p₁, x)).2 (rad (fs^[j] (p₁, x)).2),
        par y = par x₀ := by
    intro j
    induction j with
    | zero =>
      exact ⟨h₁, fun y hy => hconst _ (CornerAux.corner_preconnected G _ _ (hrad0 x))
        (hradO x p₁ h₁) y hy x₀ hx₀⟩
    | succ j ih =>
      obtain ⟨hadj, hpar⟩ := ih
      set a := (fs^[j] (p₁, x)).1
      set b := (fs^[j] (p₁, x)).2
      have he : fs^[j + 1] (p₁, x) = (b, drawSucc G b a) := by
        rw [Function.iterate_succ_apply']; rfl
      rw [he]
      have hbc : G.graph.Adj b (drawSucc G b a) := (RotAux.drawSucc_spec G hadj).1
      refine ⟨hbc.symm, fun y hy => ?_⟩
      obtain ⟨z, hz⟩ := CornerAux.corner_nonempty G hadj (hrad0 b)
      have hzO : z ∉ O := Set.disjoint_left.1 (hradO b a hadj) hz
      have h1 := SecAux.sub_comp (CornerAux.corner_preconnected G a b (hrad0 b))
        (fun w hw hwO => Set.disjoint_left.1 (hradO b a hadj) hw hwO) hz
        (mem_connectedComponentIn hzO)
      have h2 := CornerAux.corner_step G hadj (hrad0 b) (hrad0 _) h1 (hradO _ b hbc.symm)
      rw [hconst _ isPreconnected_connectedComponentIn
        (Set.disjoint_left.2 fun w hw => connectedComponentIn_subset _ _ hw) y (h2 hy) z
        (mem_connectedComponentIn hzO), hpar z hz]
  obtain ⟨k, hk⟩ := hface
  have hk' : fs^[k] (p₁, x) = (p₂, x) := hk
  obtain ⟨hadj, hpar⟩ := hinv k
  rw [hk'] at hadj hpar
  obtain ⟨y₂, hy₂⟩ := CornerAux.corner_nonempty G hadj (hrad0 x)
  exact ⟨x₀, SecAux.sec_mono le_rfl (hradρ x) hx₀, y₂, SecAux.sec_mono le_rfl (hradρ x) hy₂,
    (hpar y₂ hy₂).symm⟩

/-- **The parity is constant along a walk** whose arcs avoid `Q`. -/
theorem walk_par {par : Plane → ZMod 2} {Q : Set Plane}
    (hconst : ∀ S : Set Plane, IsPreconnected S → Disjoint S Q →
      ∀ y ∈ S, ∀ y' ∈ S, par y = par y')
    {u v : V} (P : G.graph.Walk u v) (hP : ∀ d ∈ P.darts, Disjoint (arc G d.fst d.snd) Q) :
    par (G.pos u) = par (G.pos v) := by
  induction P with
  | nil => rfl
  | @cons u w v h P ih =>
    refine Eq.trans ?_ (ih fun d hd => hP d (by simp [hd]))
    obtain ⟨hc, -, him, -, -⟩ := CycAux.arcFun_spec G h
    have hS : IsPreconnected (arc G u w) := him ▸ isPreconnected_Icc.image _ hc.continuousOn
    exact hconst _ hS (hP ⟨(u, w), h⟩ (by simp)) _ (TrAux.pos_mem_arc G h).1 _
      (TrAux.pos_mem_arc G h).2

/-- The part of the arc of `xu` from a point `p ≠ x` to `u`. -/
theorem arc_tail {x u : V} (h : G.graph.Adj x u) {p : Plane} (hp : p ∈ arc G x u)
    (hpx : p ≠ G.pos x) : ∃ S : Set Plane, IsPreconnected S ∧ p ∈ S ∧ G.pos u ∈ S ∧
      S ⊆ arc G x u ∧ G.pos x ∉ S := by
  obtain ⟨hc, hi, him, h0, h1⟩ := CycAux.arcFun_spec G h
  rw [← him] at hp
  obtain ⟨s, hs, rfl⟩ := hp
  have hsub : Set.Icc s 1 ⊆ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc hs.1 le_rfl
  refine ⟨CycAux.arcFun G x u '' Set.Icc s 1, isPreconnected_Icc.image _ hc.continuousOn,
    ⟨s, ⟨le_rfl, hs.2⟩, rfl⟩, ⟨1, ⟨hs.2, le_rfl⟩, h1⟩, ?_, ?_⟩
  · rw [← him]; exact Set.image_mono hsub
  · rintro ⟨t, ht, hte⟩
    have ht0 : t = 0 := hi (hsub ht) ⟨le_rfl, zero_le_one⟩ (hte.trans h0.symm)
    have hs0 : s = 0 := le_antisymm (ht0 ▸ ht.1) hs.1
    exact hpx (by rw [hs0, h0])

end StationaryHarmonic.Lattice.PlanarPeriodic.CoreAux.CoreParityAux
