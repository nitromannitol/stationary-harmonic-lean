import StationaryHarmonic.Lattice.PlanarReduction.Basic
import StationaryHarmonic.Lattice.PlanarReduction.Chains

/-!
# The equivariant polygonal redrawing (helpers for `Lattice/PlanarReduction.lean`)

A plane embedding on which `ℤ²` acts by translations is redrawn with polygonal arcs, with the same
vertex positions and the same action. Around each vertex `u` take a small disk `B(u, r)`; the arc of
an edge `xy` is replaced by the radial segment from `x` to the last exit point of the old arc from
`B̄(x, r)`, a chain inside a thin neighbourhood of the middle piece of the old arc, and the radial
segment from the first entrance into `B̄(y, r)` to `y`. A chain of minimal length in this union is a simple
polygonal arc (`Lattice/PlanarReduction/Chains.lean`). The thin neighbourhoods and radial segments of
distinct edges are disjoint away from common endpoints. The new arc is chosen on one representative
of each orbit of arcs under `ℤ²` and translated.
-/

noncomputable section

open Set Metric

namespace StationaryHarmonic.Lattice.PlanarReductionAux

/-- A finite family of positive numbers has a positive lower bound. -/
theorem exists_pos_forall_le {α : Type*} {s : Set α} (hs : s.Finite) {f : α → ℝ}
    (hf : ∀ a ∈ s, 0 < f a) : ∃ δ > 0, ∀ a ∈ s, δ ≤ f a := by
  classical
  suffices h : ∀ t : Finset α, (∀ a ∈ t, 0 < f a) → ∃ δ > 0, ∀ a ∈ t, δ ≤ f a by
    obtain ⟨δ, hδ, h⟩ := h hs.toFinset (fun a ha => hf a (hs.mem_toFinset.mp ha))
    exact ⟨δ, hδ, fun a ha => h a (hs.mem_toFinset.mpr ha)⟩
  intro t
  induction t using Finset.induction_on with
  | empty => exact fun _ => ⟨1, one_pos, by simp⟩
  | insert a t _ ih =>
    intro ht
    obtain ⟨δ, hδ, h⟩ := ih fun b hb => ht b (Finset.mem_insert_of_mem hb)
    refine ⟨min (f a) δ, lt_min (ht a (Finset.mem_insert_self a t)) hδ, fun b hb => ?_⟩
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (h b hb)

/-- The translate of a set by `z ∈ ℤ²`. -/
abbrev tr (z : Pt 2) (S : Set Plane) : Set Plane := (· + zv z) '' S

theorem mem_tr {z : Pt 2} {S : Set Plane} {p : Plane} : p ∈ tr z S ↔ p - zv z ∈ S := by
  constructor
  · rintro ⟨q, hq, rfl⟩; simpa using hq
  · intro h; exact ⟨p - zv z, h, by simp⟩

theorem tr_tr (z z' : Pt 2) (S : Set Plane) : tr z (tr z' S) = tr (z + z') S := by
  ext p; simp only [mem_tr, zv_add, sub_sub]

theorem tr_zero (S : Set Plane) : tr 0 S = S := by ext p; simp

theorem tr_neg_tr (z : Pt 2) (S : Set Plane) : tr (-z) (tr z S) = S := by
  rw [tr_tr, neg_add_cancel, tr_zero]

theorem tr_injective (z : Pt 2) : Function.Injective (tr z) := fun S S' h => by
  rw [← tr_neg_tr z S, h, tr_neg_tr]

/-- The thickening of a preconnected set is preconnected. -/
theorem isPreconnected_thickening {M : Set Plane} (hM : IsPreconnected M) (ε : ℝ) :
    IsPreconnected (thickening ε M) := by
  by_cases hε : ε ≤ 0
  · rw [thickening_of_nonpos hε]; exact isPreconnected_empty
  push Not at hε
  rcases M.eq_empty_or_nonempty with rfl | ⟨m₀, hm₀⟩
  · rw [thickening_empty]; exact isPreconnected_empty
  refine isPreconnected_of_forall m₀ fun y hy => ?_
  obtain ⟨m, hm, hym⟩ := mem_thickening_iff.mp hy
  exact ⟨M ∪ ball m ε, union_subset (self_subset_thickening hε M) (ball_subset_thickening hm ε),
    Or.inl hm₀, Or.inr (mem_ball.mpr hym),
    hM.union m hm (mem_ball_self hε) (convex_ball m ε).isPreconnected⟩

/-- **One arc.** An arc from `a` to `b` is replaced by a
simple polygonal arc made of the radial segment from `a` to the last exit point `qa` of the old arc
from the closed disk of radius `r` about `a`, a chain in the `ε`-neighbourhood of the part of the
old arc outside both open disks, and the radial segment from the first entrance point `qb` into the
disk about `b`. -/
theorem exists_arc_near {a b : Plane} (γ : Path a b) {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε)
    (hab : 2 * r < dist a b) :
    ∃ qa qb : Plane, qa ∈ range γ ∧ dist qa a = r ∧ qb ∈ range γ ∧ dist qb b = r ∧
      ∃ γ' : Path a b, Function.Injective γ' ∧ IsPolygonal (range γ') ∧
        range γ' ⊆ segment ℝ a qa ∪ thickening ε {p ∈ range γ | r ≤ dist p a ∧ r ≤ dist p b} ∪
          segment ℝ qb b := by
  set f := γ.extend
  have hf : Continuous f := γ.continuous_extend
  have hf0 : f 0 = a := γ.extend_zero
  have hf1 : f 1 = b := γ.extend_one
  have hfr : ∀ s, f s ∈ range γ := fun s => by rw [← γ.extend_range]; exact mem_range_self s
  -- the last exit from the disk about `a`
  let A := {s ∈ Icc (0 : ℝ) 1 | dist (f s) a ≤ r}
  have hAc : IsCompact A :=
    isCompact_Icc.inter_right (isClosed_le (hf.dist continuous_const) continuous_const)
  have hA0 : (0 : ℝ) ∈ A := ⟨⟨le_rfl, zero_le_one⟩, by rw [hf0, dist_self]; exact hr.le⟩
  set t₁ := sSup A
  have ht₁A : t₁ ∈ A := hAc.sSup_mem ⟨0, hA0⟩
  have hgt₁ : ∀ s ∈ Icc (0 : ℝ) 1, t₁ < s → r < dist (f s) a := fun s hs hlt => by
    by_contra h; push Not at h
    exact absurd (le_csSup hAc.bddAbove ⟨hs, h⟩) (not_le.mpr hlt)
  have ht₁1 : t₁ < 1 := by
    rcases ht₁A.1.2.lt_or_eq with h | h
    · exact h
    · exfalso; have := ht₁A.2; rw [h, hf1, dist_comm] at this; linarith
  have hqa : dist (f t₁) a = r := by
    refine le_antisymm ht₁A.2 ?_
    by_contra h; push Not at h
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hf.continuousAt
      (r - dist (f t₁) a) (by linarith)
    have hs1 : t₁ < min (t₁ + δ / 2) 1 := lt_min (by linarith) ht₁1
    have hds : dist (min (t₁ + δ / 2) 1) t₁ < δ := by
      rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith [min_le_left (t₁ + δ / 2) 1]
    have h1 := hball hds
    have h2 := dist_triangle (f (min (t₁ + δ / 2) 1)) (f t₁) a
    have h3 := hgt₁ _ ⟨by linarith [ht₁A.1.1], min_le_right _ _⟩ hs1
    linarith
  -- the first entrance into the disk about `b` after `t₁`
  let B := {s ∈ Icc t₁ 1 | dist (f s) b ≤ r}
  have hBc : IsCompact B :=
    isCompact_Icc.inter_right (isClosed_le (hf.dist continuous_const) continuous_const)
  have hB1 : (1 : ℝ) ∈ B := ⟨⟨ht₁1.le, le_rfl⟩, by rw [hf1, dist_self]; exact hr.le⟩
  set t₂ := sInf B
  have ht₂B : t₂ ∈ B := hBc.sInf_mem ⟨1, hB1⟩
  have hlt₂ : ∀ s ∈ Icc t₁ 1, s < t₂ → r < dist (f s) b := fun s hs hlt => by
    by_contra h; push Not at h
    exact absurd (csInf_le hBc.bddBelow ⟨hs, h⟩) (not_le.mpr hlt)
  have hfb : r < dist (f t₁) b := by
    have := dist_triangle a (f t₁) b
    rw [dist_comm a (f t₁), hqa] at this
    linarith
  have ht₁₂ : t₁ < t₂ := by
    rcases ht₂B.1.1.lt_or_eq with h | h
    · exact h
    · exfalso; have := ht₂B.2; rw [← h] at this; linarith
  have hqb : dist (f t₂) b = r := by
    refine le_antisymm ht₂B.2 ?_
    by_contra h; push Not at h
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hf.continuousAt
      (r - dist (f t₂) b) (by linarith)
    have hs1 : max (t₂ - δ / 2) t₁ < t₂ := max_lt (by linarith) ht₁₂
    have hds : dist (max (t₂ - δ / 2) t₁) t₂ < δ := by
      rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith [le_max_left (t₂ - δ / 2) t₁]
    have h1 := hball hds
    have h2 := dist_triangle (f (max (t₂ - δ / 2) t₁)) (f t₂) b
    have h3 := hlt₂ _ ⟨le_max_right _ _, by linarith [ht₂B.1.2]⟩ hs1
    linarith
  -- the middle piece and the new arc
  let Mset := f '' Icc t₁ t₂
  have hMsub : Mset ⊆ {p ∈ range γ | r ≤ dist p a ∧ r ≤ dist p b} := by
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨hfr s, ?_, ?_⟩
    · rcases hs.1.lt_or_eq with h | h
      · exact (hgt₁ s ⟨by linarith [ht₁A.1.1], by linarith [ht₂B.1.2, hs.2]⟩ h).le
      · rw [← h, hqa]
    · rcases hs.2.lt_or_eq with h | h
      · exact (hlt₂ s ⟨hs.1, by linarith [ht₂B.1.2]⟩ h).le
      · rw [h, hqb]
  have hMconn : IsPreconnected Mset := isPreconnected_Icc.image f hf.continuousOn
  have hqaU : f t₁ ∈ thickening ε Mset :=
    self_subset_thickening hε _ ⟨t₁, ⟨le_rfl, ht₁₂.le⟩, rfl⟩
  have hqbU : f t₂ ∈ thickening ε Mset :=
    self_subset_thickening hε _ ⟨t₂, ⟨ht₁₂.le, le_rfl⟩, rfl⟩
  obtain ⟨l₀, hl₀U, hl₀last⟩ := exists_chain_of_isOpen isOpen_thickening
    (isPreconnected_thickening hMconn ε) hqaU hqbU
  have hab' : a ≠ b := by intro h; rw [h, dist_self] at hab; linarith
  have hchain : ∃ l, cset a l ⊆ segment ℝ a (f t₁) ∪ thickening ε Mset ∪ segment ℝ (f t₂) b ∧
      clast a l = b := by
    refine ⟨f t₁ :: (l₀ ++ [b]), ?_, clast_append _ _ _⟩
    show segment ℝ a (f t₁) ∪ cset (f t₁) (l₀ ++ [b]) ⊆ _
    rw [cset_append, hl₀last]
    exact union_subset (subset_union_left.trans subset_union_left)
      (union_subset (hl₀U.trans (subset_union_right.trans subset_union_left)) subset_union_right)
  obtain ⟨γ', hinj, hW, hpoly⟩ := exists_simple_polygonal_path hab' hchain
  exact ⟨f t₁, f t₂, hfr _, hqa, hfr _, hqb, γ', hinj, hpoly, hW.trans
    (union_subset_union (union_subset_union_right _ (thickening_subset_of_subset ε hMsub))
      subset_rfl)⟩

section Arcs

variable {V : Type*} {G : SimpleGraph V} {τ : Pt 2 → V → V}

/-- The arcs of a plane embedding, as sets. -/
def arcs (E : PlaneEmbedding G) : Set (Set Plane) :=
  {S | ∃ x y, ∃ h : G.Adj x y, S = range (E.edge h)}

theorem arcs_tr (hτ : PAct G τ) (E : StdEmb G τ) (z : Pt 2) {S : Set Plane}
    (hS : S ∈ arcs E.toPlaneEmbedding) : tr z S ∈ arcs E.toPlaneEmbedding := by
  obtain ⟨x, y, h, rfl⟩ := hS
  exact ⟨τ z x, τ z y, (hτ.adj z x y).mpr h, (E.edge_shift z x y h _).symm⟩

theorem arc_compact (E : PlaneEmbedding G) {S : Set Plane} (hS : S ∈ arcs E) : IsCompact S := by
  obtain ⟨x, y, h, rfl⟩ := hS
  exact isCompact_range (E.edge h).continuous

/-- Distinct arcs meet only at vertices. -/
theorem arcs_inter (E : PlaneEmbedding G) {S S' : Set Plane} (hS : S ∈ arcs E)
    (hS' : S' ∈ arcs E) (hne : S ≠ S') : S ∩ S' ⊆ range E.pos := by
  obtain ⟨x, y, h, rfl⟩ := hS
  obtain ⟨u, v, k, rfl⟩ := hS'
  by_cases hsame : (x = u ∧ y = v) ∨ (x = v ∧ y = u)
  · exfalso; apply hne
    rcases hsame with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact E.edge_symm h
  · intro p hp
    obtain ⟨hp1, -⟩ := E.edge_inter h k hsame hp
    rcases hp1 with rfl | hp1
    · exact ⟨x, rfl⟩
    · exact ⟨y, (Set.mem_singleton_iff.mp hp1).symm⟩

/-- Bounded sets meet finitely many arcs. -/
theorem finite_arcs_meeting [G.LocallyFinite] (hτ : PAct G τ) (E : StdEmb G τ) (c : Plane)
    (R : ℝ) : {S ∈ arcs E.toPlaneEmbedding | (S ∩ closedBall c R).Nonempty}.Finite := by
  classical
  let F : V × V → Set Plane := fun p => if h : G.Adj p.1 p.2 then range (E.edge h) else ∅
  refine ((E.finite_arcs hτ c R).image F).subset ?_
  rintro S ⟨⟨x, y, h, rfl⟩, hne⟩
  exact ⟨(x, y), ⟨h, hne⟩, by simp [F, h]⟩

/-- A union of closed subsets of arcs is closed. -/
theorem isClosed_biUnion_arcs [G.LocallyFinite] (hτ : PAct G τ) (E : StdEmb G τ)
    {𝒜 : Set (Set Plane)} (h𝒜 : 𝒜 ⊆ arcs E.toPlaneEmbedding) {g : Set Plane → Set Plane}
    (hg : ∀ S ∈ 𝒜, g S ⊆ S) (hgc : ∀ S ∈ 𝒜, IsClosed (g S)) : IsClosed (⋃ S ∈ 𝒜, g S) := by
  rw [biUnion_eq_iUnion]
  refine LocallyFinite.isClosed_iUnion (fun p => ⟨closedBall p 1, closedBall_mem_nhds p one_pos,
    ?_⟩) (fun S => hgc S S.2)
  refine ((finite_arcs_meeting hτ E p 1).preimage Subtype.val_injective.injOn).subset ?_
  rintro ⟨S, hS⟩ ⟨q, hq1, hq2⟩
  exact ⟨h𝒜 hS, q, hg S hS hq1, hq2⟩

/-- The vertex positions other than one are a closed set. -/
theorem isClosed_pos_ne (hτ : PAct G τ) (E : StdEmb G τ) (f : V) :
    IsClosed {p | ∃ v, v ≠ f ∧ p = E.pos v} := by
  have : {p | ∃ v, v ≠ f ∧ p = E.pos v} = ⋃ v : {v // v ≠ f}, {E.pos v} := by
    ext p; simp [eq_comm]
  rw [this]
  refine LocallyFinite.isClosed_iUnion (fun p => ⟨closedBall p 1, closedBall_mem_nhds p one_pos,
    ?_⟩) (fun _ => isClosed_singleton)
  refine ((E.finite_pos hτ p 1).preimage Subtype.val_injective.injOn).subset ?_
  rintro ⟨v, hv⟩ ⟨q, hq1, hq2⟩
  rw [Set.mem_singleton_iff] at hq1
  subst hq1
  exact hq2

/-! ### Disks, middle pieces, radial segments -/

/-- The part of a set outside the open disks of radius `r` about the vertices. -/
def Mid (E : PlaneEmbedding G) (r : ℝ) (S : Set Plane) : Set Plane :=
  {p ∈ S | ∀ u, r ≤ dist p (E.pos u)}

/-- The radial segments from the vertex `u` to the points of `S` at distance `r`. -/
def Cone (E : PlaneEmbedding G) (r : ℝ) (u : V) (S : Set Plane) : Set Plane :=
  {p | ∃ q ∈ S, dist q (E.pos u) = r ∧ ∃ t ∈ Icc (0 : ℝ) 1, p = E.pos u + t • (q - E.pos u)}

/-- The region allowed for the new arc of `S`. -/
def Good (E : PlaneEmbedding G) (r ε : ℝ) (S : Set Plane) : Set Plane :=
  thickening ε (Mid E r S) ∪ {p | ∃ u, E.pos u ∈ S ∧ p ∈ Cone E r u S}

/-- The constants of the redrawing: disks of radius `r` about the vertices, pairwise far apart and
met only by the arcs through their centres; thin neighbourhoods of width `ε` of middle pieces. -/
structure Consts (E : PlaneEmbedding G) (r ε : ℝ) : Prop where
  r_pos : 0 < r
  ε_pos : 0 < ε
  ε_lt : ε < r
  sep : ∀ u v, u ≠ v → 4 * r ≤ dist (E.pos u) (E.pos v)
  away : ∀ u, ∀ S ∈ arcs E, E.pos u ∉ S → ∀ p ∈ S, 2 * r < dist p (E.pos u)
  mid : ∀ S ∈ arcs E, ∀ S' ∈ arcs E, S ≠ S' → ∀ m ∈ Mid E r S, ∀ m' ∈ Mid E r S',
    2 * ε < dist m m'

theorem isClosed_mid (E : PlaneEmbedding G) (r : ℝ) {S : Set Plane} (hS : IsClosed S) :
    IsClosed (Mid E r S) := by
  have : Mid E r S = S ∩ ⋂ u, {p | r ≤ dist p (E.pos u)} := by
    ext p; simp [Mid]
  rw [this]
  exact hS.inter (isClosed_iInter fun u => isClosed_le continuous_const
    (continuous_id.dist continuous_const))

theorem mid_tr (E : StdEmb G τ) (r : ℝ) (z : Pt 2) (S : Set Plane) :
    tr z (Mid E.toPlaneEmbedding r S) ⊆ Mid E.toPlaneEmbedding r (tr z S) := by
  rintro _ ⟨m, ⟨hmS, hm⟩, rfl⟩
  refine ⟨⟨m, hmS, rfl⟩, fun u => ?_⟩
  have h' := hm (τ (-z) u)
  rw [E.pos_shift, zv_neg, dist_eq_norm] at h'
  have e : (m + zv z) - E.pos u = m - (E.pos u + -zv z) := by abel
  show r ≤ dist (m + zv z) (E.pos u)
  rw [dist_eq_norm, e]
  exact h' 

/-- Every arc is a translate of an arc through one of the representatives. -/
theorem exists_rep_arc (hτ : PAct G τ) (E : StdEmb G τ) {F : Finset V}
    (hF : ∀ v, ∃ z, ∃ f ∈ F, v = τ z f) {S : Set Plane} (hS : S ∈ arcs E.toPlaneEmbedding) :
    ∃ z, tr (-z) S ∈ arcs E.toPlaneEmbedding ∧ ∃ f ∈ F, E.pos f ∈ tr (-z) S := by
  obtain ⟨x, y, h, rfl⟩ := hS
  obtain ⟨z, f, hf, rfl⟩ := hF x
  refine ⟨z, arcs_tr hτ E _ ⟨_, _, h, rfl⟩, f, hf, ?_⟩
  rw [mem_tr, zv_neg, sub_neg_eq_add, ← E.pos_shift]
  exact ⟨0, (E.edge h).source⟩

theorem dist_tr (p q : Plane) (z : Pt 2) : dist (p + zv z) (q + zv z) = dist p q := by
  rw [dist_eq_norm, dist_eq_norm, add_sub_add_right_eq_sub]

/-- The constants of the redrawing exist. -/
theorem exists_consts [G.LocallyFinite] (hτ : PAct G τ) (E : StdEmb G τ) :
    ∃ r ε, Consts E.toPlaneEmbedding r ε := by
  classical
  obtain ⟨F, hF⟩ := hτ.finite_orbits
  -- distinct vertices are uniformly far apart
  have hδf : ∀ f ∈ (F : Set V), ∃ δ > 0, ∀ v, v ≠ f → δ ≤ dist (E.pos v) (E.pos f) := by
    intro f _
    have hnot : E.pos f ∉ {p | ∃ v, v ≠ f ∧ p = E.pos v} := by
      rintro ⟨v, hv, h⟩; exact hv (E.pos_injective h.symm)
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (isClosed_pos_ne hτ E f).isOpen_compl _ hnot
    refine ⟨δ, hδ, fun v hv => ?_⟩
    by_contra hlt; push Not at hlt
    exact hball (mem_ball.mpr hlt) ⟨v, hv, rfl⟩
  choose! δf hδf_pos hδf using hδf
  obtain ⟨δ, hδ, hδle⟩ := exists_pos_forall_le F.finite_toSet hδf_pos
  have hsep : ∀ u v, u ≠ v → δ ≤ dist (E.pos u) (E.pos v) := by
    intro u v huv
    obtain ⟨z, f, hf, rfl⟩ := hF u
    have hv : τ (-z) v ≠ f := fun h => huv (by rw [← h, hτ.cancel_neg])
    have := (hδle f hf).trans (hδf f hf (τ (-z) v) hv)
    rwa [E.pos_shift, ← dist_tr _ _ z, zv_neg, neg_add_cancel_right, ← E.pos_shift,
      dist_comm] at this
  -- a disk about a vertex meets only the arcs through it
  have hρf : ∀ f ∈ (F : Set V), ∃ ρ > 0, ∀ S ∈ arcs E.toPlaneEmbedding, E.pos f ∉ S →
      ∀ p ∈ S, ρ ≤ dist p (E.pos f) := by
    intro f _
    let 𝒜 := {S ∈ arcs E.toPlaneEmbedding | E.pos f ∉ S}
    have hc : IsClosed (⋃ S ∈ 𝒜, id S) := isClosed_biUnion_arcs hτ E (fun S hS => hS.1)
      (fun _ _ => subset_rfl) (fun S hS => (arc_compact _ hS.1).isClosed)
    have hnot : E.pos f ∉ ⋃ S ∈ 𝒜, id S := by
      simp only [mem_iUnion, id]; rintro ⟨S, hS, h⟩; exact hS.2 h
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hc.isOpen_compl _ hnot
    refine ⟨ρ, hρ, fun S hS hfS p hp => ?_⟩
    by_contra hlt; push Not at hlt
    exact hball (mem_ball.mpr hlt) (mem_biUnion (x := S) ⟨hS, hfS⟩ hp)
  choose! ρf hρf_pos hρf using hρf
  obtain ⟨ρ, hρ, hρle⟩ := exists_pos_forall_le F.finite_toSet hρf_pos
  have haway : ∀ u, ∀ S ∈ arcs E.toPlaneEmbedding, E.pos u ∉ S →
      ∀ p ∈ S, ρ ≤ dist p (E.pos u) := by
    intro u S hS huS p hp
    obtain ⟨z, f, hf, rfl⟩ := hF u
    have hfS : E.pos f ∉ tr (-z) S := by
      rw [mem_tr, zv_neg, sub_neg_eq_add, ← E.pos_shift]; exact huS
    have := (hρle f hf).trans
      (hρf f hf _ (arcs_tr hτ E (-z) hS) hfS (p + zv (-z)) ⟨p, hp, rfl⟩)
    rwa [← dist_tr _ _ z, zv_neg, neg_add_cancel_right, ← E.pos_shift] at this
  set r := min (δ / 4) (ρ / 3) with hrdef
  have hr : 0 < r := lt_min (by linarith) (by linarith)
  -- the middle pieces of distinct arcs are uniformly far apart
  let Rset := {S ∈ arcs E.toPlaneEmbedding | ∃ f ∈ F, E.pos f ∈ S}
  have hRfin : Rset.Finite := by
    refine (finite_arcs_meeting hτ E 0 (∑ f ∈ F, ‖E.pos f‖)).subset ?_
    rintro S ⟨hS, f, hf, hfS⟩
    refine ⟨hS, E.pos f, hfS, ?_⟩
    rw [mem_closedBall, dist_zero_right]
    exact Finset.single_le_sum (f := fun f => ‖E.pos f‖) (fun _ _ => norm_nonneg _) hf
  have hηR : ∀ R ∈ Rset, ∃ η > 0, ∀ S' ∈ arcs E.toPlaneEmbedding, S' ≠ R →
      ∀ m ∈ Mid E.toPlaneEmbedding r R, ∀ m' ∈ Mid E.toPlaneEmbedding r S', η ≤ dist m m' := by
    intro R hR
    let 𝒜 := {S' ∈ arcs E.toPlaneEmbedding | S' ≠ R}
    have hc : IsClosed (⋃ S ∈ 𝒜, Mid E.toPlaneEmbedding r S) :=
      isClosed_biUnion_arcs hτ E (fun S hS => hS.1) (fun S _ => fun p hp => hp.1)
        (fun S hS => isClosed_mid _ _ (arc_compact _ hS.1).isClosed)
    have hK : IsCompact (Mid E.toPlaneEmbedding r R) :=
      (arc_compact _ hR.1).of_isClosed_subset (isClosed_mid _ _ (arc_compact _ hR.1).isClosed)
        (fun p hp => hp.1)
    have hdisj : Mid E.toPlaneEmbedding r R ⊆ (⋃ S ∈ 𝒜, Mid E.toPlaneEmbedding r S)ᶜ := by
      intro m hm hm'
      simp only [mem_iUnion] at hm'
      obtain ⟨S', ⟨hS', hne⟩, hmS'⟩ := hm'
      obtain ⟨v, hv⟩ := arcs_inter _ hR.1 hS' (Ne.symm hne) ⟨hm.1, hmS'.1⟩
      have := hm.2 v
      rw [← hv, dist_self] at this
      linarith
    obtain ⟨η, hη, hthick⟩ := hK.exists_thickening_subset_open hc.isOpen_compl hdisj
    refine ⟨η, hη, fun S' hS' hne m hm m' hm' => ?_⟩
    by_contra hlt; push Not at hlt
    exact hthick (mem_thickening_iff.mpr ⟨m, hm, by rwa [dist_comm]⟩)
      (mem_biUnion (x := S') ⟨hS', hne⟩ hm')
  choose! ηf hηf_pos hηf using hηR
  obtain ⟨η, hη, hηle⟩ := exists_pos_forall_le hRfin hηf_pos
  refine ⟨r, min (r / 2) (η / 3), ⟨hr, lt_min (by linarith) (by linarith),
    (min_le_left _ _).trans_lt (by linarith), fun u v huv => ?_, fun u S hS huS p hp => ?_,
    fun S hS S' hS' hne m hm m' hm' => ?_⟩⟩
  · have := hsep u v huv
    have : r ≤ δ / 4 := min_le_left _ _
    linarith
  · have := haway u S hS huS p hp
    have : r ≤ ρ / 3 := min_le_right _ _
    linarith
  · obtain ⟨z, hRz, f, hf, hfR⟩ := exists_rep_arc hτ E hF hS
    have hne' : tr (-z) S' ≠ tr (-z) S := fun h => hne (tr_injective _ h).symm
    have := hηf _ ⟨hRz, f, hf, hfR⟩ _ (arcs_tr hτ E (-z) hS') hne' _
      (mid_tr E r (-z) S ⟨m, hm, rfl⟩) _ (mid_tr E r (-z) S' ⟨m', hm', rfl⟩)
    rw [dist_tr] at this
    have h1 := hηle _ ⟨hRz, f, hf, hfR⟩
    have h2 : min (r / 2) (η / 3) ≤ η / 3 := min_le_right _ _
    linarith

theorem cone_dist {E : PlaneEmbedding G} {r : ℝ} {u : V} {S : Set Plane} {p : Plane}
    (hp : p ∈ Cone E r u S) : ∃ q ∈ S, dist q (E.pos u) = r ∧ ∃ t ∈ Icc (0 : ℝ) 1,
      dist p (E.pos u) = t * r ∧ dist p q = (1 - t) * r ∧ p = E.pos u + t • (q - E.pos u) := by
  obtain ⟨q, hq, hqr, t, ht, rfl⟩ := hp
  refine ⟨q, hq, hqr, t, ht, ?_, ?_, rfl⟩
  · rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1,
      ← dist_eq_norm, hqr]
  · have e : E.pos u + t • (q - E.pos u) - q = (1 - t) • (E.pos u - q) := by
      rw [sub_smul, one_smul, smul_sub, smul_sub]; abel
    rw [dist_eq_norm, e, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [ht.2]),
      ← dist_eq_norm, dist_comm, hqr]

theorem thick_cone_disjoint {E : PlaneEmbedding G} {r ε : ℝ} (hC : Consts E r ε)
    {S S' : Set Plane} (hS : S ∈ arcs E) (hS' : S' ∈ arcs E) (hne : S ≠ S') {u : V}
    {p : Plane} (hp1 : p ∈ thickening ε (Mid E r S)) (hp2 : p ∈ Cone E r u S') : False := by
  obtain ⟨m, hm, hpm⟩ := mem_thickening_iff.mp hp1
  obtain ⟨q, hqS', hqr, t, ht, hpu, hpq, -⟩ := cone_dist hp2
  have hr := hC.r_pos
  have hmu : dist m (E.pos u) < ε + t * r := by
    have := dist_triangle m p (E.pos u)
    rw [dist_comm m p, hpu] at this
    linarith
  by_cases huS : E.pos u ∈ S
  · have h1 := hm.2 u
    have hqmid : q ∈ Mid E r S' := by
      refine ⟨hqS', fun w => ?_⟩
      by_cases hw : w = u
      · rw [hw, hqr]
      · have h4 := hC.sep u w (Ne.symm hw)
        have := dist_triangle (E.pos u) q (E.pos w)
        rw [dist_comm (E.pos u) q, hqr] at this
        linarith
    have h2 := hC.mid S hS S' hS' hne m hm q hqmid
    have h3 := dist_triangle m p q
    rw [dist_comm m p, hpq] at h3
    nlinarith [ht.1, ht.2]
  · have := hC.away u S hS huS m hm.1
    nlinarith [ht.1, ht.2, hC.ε_lt]

/-- The regions of distinct arcs meet only at common endpoints. -/
theorem good_inter {E : PlaneEmbedding G} {r ε : ℝ} (hC : Consts E r ε) {S S' : Set Plane}
    (hS : S ∈ arcs E) (hS' : S' ∈ arcs E) (hne : S ≠ S') :
    Good E r ε S ∩ Good E r ε S' ⊆ {p | ∃ u, p = E.pos u ∧ E.pos u ∈ S ∧ E.pos u ∈ S'} := by
  have hr := hC.r_pos
  rintro p ⟨h1 | ⟨u, huS, hpu⟩, h2 | ⟨u', huS', hpu'⟩⟩
  · exfalso
    obtain ⟨m, hm, hpm⟩ := mem_thickening_iff.mp h1
    obtain ⟨m', hm', hpm'⟩ := mem_thickening_iff.mp h2
    have := hC.mid S hS S' hS' hne m hm m' hm'
    have := dist_triangle m p m'
    rw [dist_comm m p] at this
    linarith
  · exact (thick_cone_disjoint hC hS hS' hne h1 hpu').elim
  · exact (thick_cone_disjoint hC hS' hS (Ne.symm hne) h2 hpu).elim
  · obtain ⟨q, hqS, hqr, t, ht, hpu1, -, hpe⟩ := cone_dist hpu
    obtain ⟨q', hqS', hqr', t', ht', hpu1', -, hpe'⟩ := cone_dist hpu'
    by_cases huu : u = u'
    · subst huu
      have htt : t = t' := by
        have := hpu1.symm.trans hpu1'
        exact mul_right_cancel₀ hr.ne' this
      subst htt
      by_cases ht0 : t = 0
      · refine ⟨u, ?_, huS, huS'⟩
        rw [ht0, zero_mul, dist_eq_zero] at hpu1
        exact hpu1
      · exfalso
        have hqq : q = q' := by
          have h := hpe.symm.trans hpe'
          rw [add_right_inj] at h
          exact sub_left_injective (smul_right_injective Plane ht0 h)
        subst hqq
        obtain ⟨w, hw⟩ := arcs_inter E hS hS' hne ⟨hqS, hqS'⟩
        rw [← hw] at hqr
        by_cases hwu : w = u
        · rw [hwu, dist_self] at hqr; linarith
        · have := hC.sep w u hwu; linarith
    · exfalso
      have := hC.sep u u' huu
      have := dist_triangle (E.pos u) p (E.pos u')
      rw [dist_comm (E.pos u) p] at this
      nlinarith [ht.2, ht'.2]

/-- The only vertices in the region of an arc are its endpoints. -/
theorem good_pos {E : PlaneEmbedding G} {r ε : ℝ} (hC : Consts E r ε) {S : Set Plane} {w : V}
    (hw : E.pos w ∈ Good E r ε S) : E.pos w ∈ S := by
  rcases hw with h | ⟨u, huS, hc⟩
  · exfalso
    obtain ⟨m, hm, hpm⟩ := mem_thickening_iff.mp h
    have := hm.2 w
    rw [dist_comm] at this
    linarith [hC.ε_lt]
  · obtain ⟨q, -, -, t, ht, hwu, -, -⟩ := cone_dist hc
    by_cases h : w = u
    · rw [h]; exact huS
    · exfalso
      have := hC.sep w u h
      nlinarith [ht.2, hC.r_pos]

/-- The regions are equivariant. -/
theorem good_tr (E : StdEmb G τ) (r ε : ℝ) (z : Pt 2) (S : Set Plane) :
    tr z (Good E.toPlaneEmbedding r ε S) ⊆ Good E.toPlaneEmbedding r ε (tr z S) := by
  rintro _ ⟨p, hp | ⟨u, huS, hc⟩, rfl⟩
  · left
    obtain ⟨m, hm, hpm⟩ := mem_thickening_iff.mp hp
    exact mem_thickening_iff.mpr ⟨m + zv z, mid_tr E r z S ⟨m, hm, rfl⟩, by
      rw [dist_tr]; exact hpm⟩
  · right
    obtain ⟨q, hq, hqr, t, ht, rfl⟩ := hc
    refine ⟨τ z u, ?_, q + zv z, ⟨q, hq, rfl⟩, ?_, t, ht, ?_⟩
    · rw [E.pos_shift]; exact ⟨_, huS, rfl⟩
    · rw [E.pos_shift, dist_tr]; exact hqr
    · rw [E.pos_shift, add_sub_add_right_eq_sub]
      show E.pos u + t • (q - E.pos u) + zv z = _
      abel

theorem tr_segment (z : Pt 2) (a b : Plane) :
    tr z (segment ℝ a b) = segment ℝ (a + zv z) (b + zv z) := by
  have : (· + zv z) = (zv z + ·) := funext fun x => add_comm x (zv z)
  rw [tr, this, segment_translate_image, add_comm (zv z) a, add_comm (zv z) b]

theorem isPolygonal_tr {T : Set Plane} (hT : IsPolygonal T) (z : Pt 2) :
    IsPolygonal (tr z T) := by
  obtain ⟨L, rfl⟩ := hT
  refine ⟨L.map fun p => (p.1 + zv z, p.2 + zv z), ?_⟩
  rw [tr, image_iUnion₂]
  ext q
  simp only [mem_iUnion, List.mem_map, exists_prop]
  constructor
  · rintro ⟨p, hp, hq⟩
    exact ⟨_, ⟨p, hp, rfl⟩, by rw [← tr_segment]; exact hq⟩
  · rintro ⟨_, ⟨p, hp, rfl⟩, hq⟩
    exact ⟨p, hp, by rw [← tr_segment] at hq; exact hq⟩

/-- `T` is an admissible new arc for the old arc `S`: polygonal, inside the region of `S`, and
the range of an injective path between the endpoints of `S`, in either direction. -/
def GoodArc (E : PlaneEmbedding G) (r ε : ℝ) (S T : Set Plane) : Prop :=
  IsPolygonal T ∧ T ⊆ Good E r ε S ∧
    ∀ x y (h : G.Adj x y), range (E.edge h) = S →
      ∃ γ : Path (E.pos x) (E.pos y), Function.Injective γ ∧ range γ = T

theorem symm_injective {X : Type*} [TopologicalSpace X] {a b : X} {γ : Path a b}
    (h : Function.Injective γ) : Function.Injective γ.symm := fun s t hst => by
  simpa using congrArg unitInterval.symm (h hst)

/-- Every arc has an admissible new arc. -/
theorem exists_goodArc {E : PlaneEmbedding G} {r ε : ℝ} (hC : Consts E r ε) {S : Set Plane}
    (hS : S ∈ arcs E) : ∃ T, GoodArc E r ε S T := by
  obtain ⟨x, y, h, rfl⟩ := hS
  have hr := hC.r_pos
  have hab : 2 * r < dist (E.pos x) (E.pos y) := by
    have := hC.sep x y h.ne; linarith
  obtain ⟨qa, qb, hqa, hqar, hqb, hqbr, γ', hinj, hpoly, hsub⟩ :=
    exists_arc_near (E.edge h) hr hC.ε_pos hab
  have hxS : E.pos x ∈ range (E.edge h) := ⟨0, (E.edge h).source⟩
  have hyS : E.pos y ∈ range (E.edge h) := ⟨1, (E.edge h).target⟩
  have hseg : ∀ u, E.pos u ∈ range (E.edge h) → ∀ q ∈ range (E.edge h), dist q (E.pos u) = r →
      segment ℝ (E.pos u) q ⊆ Good E r ε (range (E.edge h)) := by
    intro u hu q hq hqr p hp
    rw [segment_eq_image'] at hp
    obtain ⟨t, ht, rfl⟩ := hp
    exact Or.inr ⟨u, hu, q, hq, hqr, t, ht, rfl⟩
  refine ⟨range γ', hpoly, hsub.trans (union_subset (union_subset ?_ ?_) ?_), ?_⟩
  · exact hseg x hxS qa hqa hqar
  · have hsubMid : {p ∈ range (E.edge h) | r ≤ dist p (E.pos x) ∧ r ≤ dist p (E.pos y)} ⊆
        Mid E r (range (E.edge h)) := by
      intro p hp
      refine ⟨hp.1, fun u => ?_⟩
      by_cases hu : E.pos u ∈ range (E.edge h)
      · rcases E.vertex_on_edge h u hu with rfl | rfl
        · exact hp.2.1
        · exact hp.2.2
      · have := hC.away u _ ⟨x, y, h, rfl⟩ hu p hp.1
        linarith
    exact (thickening_subset_of_subset ε hsubMid).trans subset_union_left
  · rw [segment_symm]; exact hseg y hyS qb hqb hqbr
  · intro x' y' h' hrange
    have hx' := E.vertex_on_edge h x' (hrange ▸ ⟨0, (E.edge h').source⟩)
    have hy' := E.vertex_on_edge h y' (hrange ▸ ⟨1, (E.edge h').target⟩)
    rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
    · exact absurd rfl h'.ne
    · exact ⟨γ', hinj, rfl⟩
    · exact ⟨γ'.symm, symm_injective hinj, γ'.symm_range⟩
    · exact absurd rfl h'.ne

/-- Admissible arcs are equivariant. -/
theorem goodArc_tr (hτ : PAct G τ) (E : StdEmb G τ) {r ε : ℝ} (z : Pt 2) {S T : Set Plane}
    (h : GoodArc E.toPlaneEmbedding r ε S T) :
    GoodArc E.toPlaneEmbedding r ε (tr z S) (tr z T) := by
  refine ⟨isPolygonal_tr h.1 z, (image_mono h.2.1).trans (good_tr E r ε z S), ?_⟩
  intro x' y' h' hrange
  have h0 : G.Adj (τ (-z) x') (τ (-z) y') := (hτ.adj (-z) x' y').mpr h'
  have hS : range (E.edge h0) = S := by
    rw [E.edge_shift (-z) x' y' h' h0, hrange]
    exact tr_neg_tr z S
  obtain ⟨γ, hinj, hγ⟩ := h.2.2 _ _ h0 hS
  have hx : E.pos x' = E.pos (τ (-z) x') + zv z := by
    rw [← E.pos_shift, hτ.cancel_neg]
  have hy : E.pos y' = E.pos (τ (-z) y') + zv z := by
    rw [← E.pos_shift, hτ.cancel_neg]
  refine ⟨(γ.map (continuous_add_const (zv z))).cast hx hy, ?_, ?_⟩
  · intro s t hst
    exact hinj (add_right_cancel hst)
  · change range ((· + zv z) ∘ γ) = _
    rw [range_comp, hγ]

end Arcs

/-! ### Orbits of sets under the lattice -/

/-- Two sets are equivalent when one is a translate of the other by `ℤ²`. -/
def trSetoid : Setoid (Set Plane) where
  r S S' := ∃ z, S' = tr z S
  iseqv := ⟨fun S => ⟨0, (tr_zero S).symm⟩, fun ⟨z, h⟩ => ⟨-z, by rw [h, tr_neg_tr]⟩,
    fun ⟨z, h⟩ ⟨z', h'⟩ => ⟨z' + z, by rw [h', h, tr_tr]⟩⟩

/-- A chosen representative of the orbit of a set. -/
def rep (S : Set Plane) : Set Plane := (Quotient.mk trSetoid S).out

theorem rep_spec (S : Set Plane) : ∃ z, S = tr z (rep S) :=
  Quotient.mk_out (s := trSetoid) S

theorem rep_tr (z : Pt 2) (S : Set Plane) : rep (tr z S) = rep S := by
  unfold rep
  rw [Quotient.sound (s := trSetoid) (show trSetoid S (tr z S) from ⟨z, rfl⟩)]

/-- A nonempty compact set determines its translations. -/
theorem tr_inj_of_compact {K : Set Plane} (hK : IsCompact K) (hne : K.Nonempty) {z z' : Pt 2}
    (h : tr z K = tr z' K) : z = z' := by
  have key : ∀ z z' : Pt 2, tr z K = tr z' K → ∀ i, zv z i ≤ zv z' i := by
    intro z z' h i
    obtain ⟨p₀, hp₀, hmax⟩ := hK.exists_isMaxOn hne (continuous_apply i).continuousOn
    have : p₀ + zv z ∈ tr z' K := h ▸ ⟨p₀, hp₀, rfl⟩
    rw [mem_tr] at this
    have h2 := hmax this
    simp only [Pi.sub_apply, Pi.add_apply, mem_setOf_eq] at h2
    linarith
  exact zv_injective (funext fun i => le_antisymm (key z z' h i) (key z' z h.symm i))

/-- **The equivariant polygonal redrawing.** -/
theorem exists_polygonal_redraw {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {τ : Pt 2 → V → V} (hτ : PAct G τ) (E : StdEmb G τ) :
    ∃ E' : StdEmb G τ, E'.pos = E.pos ∧
      ∀ x y (h : G.Adj x y), IsPolygonal (Set.range (E'.edge h)) := by
  classical
  obtain ⟨r, ε, hC⟩ := exists_consts hτ E
  set E₀ := E.toPlaneEmbedding
  have hex : ∀ S ∈ arcs E₀, ∃ T, GoodArc E₀ r ε S T := fun S hS => exists_goodArc hC hS
  -- the new arc on the representative of each orbit, translated
  let Tc : Set Plane → Set Plane := fun R => if h : R ∈ arcs E₀ then (hex R h).choose else ∅
  let zS : Set Plane → Pt 2 := fun S => (rep_spec S).choose
  have hzS : ∀ S, S = tr (zS S) (rep S) := fun S => (rep_spec S).choose_spec
  let T : Set Plane → Set Plane := fun S => tr (zS S) (Tc (rep S))
  have hrep : ∀ S ∈ arcs E₀, rep S ∈ arcs E₀ := fun S hS => by
    rw [← tr_neg_tr (zS S) (rep S), ← hzS S]; exact arcs_tr hτ E _ hS
  have hT : ∀ S ∈ arcs E₀, GoodArc E₀ r ε S (T S) := by
    intro S hS
    have h := goodArc_tr hτ E (zS S) (S := rep S) (T := Tc (rep S)) (by
      simp only [Tc, dif_pos (hrep S hS)]; exact (hex _ (hrep S hS)).choose_spec)
    rwa [← hzS S] at h
  have hTtr : ∀ S ∈ arcs E₀, ∀ z, T (tr z S) = tr z (T S) := by
    intro S hS z
    have hR := hrep S hS
    obtain ⟨x, y, h, hxy⟩ := hR
    have hne : (rep S).Nonempty := ⟨E.pos x, hxy ▸ ⟨0, (E.edge h).source⟩⟩
    have hz : zS (tr z S) = z + zS S := by
      apply tr_inj_of_compact (arc_compact _ (hrep S hS)) hne
      have h1 := hzS (tr z S)
      rw [rep_tr] at h1
      rw [← h1, ← tr_tr, ← hzS S]
    simp only [T, rep_tr, hz, tr_tr]
  -- the new embedding
  have hpath : ∀ x y (h : G.Adj x y), ∃ γ : Path (E.pos x) (E.pos y),
      Function.Injective γ ∧ range γ = T (range (E.edge h)) :=
    fun x y h => (hT _ ⟨x, y, h, rfl⟩).2.2 x y h rfl
  choose γ hγinj hγrange using hpath
  refine ⟨{ pos := E.pos
            pos_injective := E.pos_injective
            edge := fun {x y} h => γ x y h
            edge_injective := fun {x y} h => hγinj x y h
            edge_symm := fun {x y} h => by
              rw [hγrange, hγrange, E.edge_symm h]
            vertex_on_edge := fun {x y} h w hw => by
              rw [hγrange] at hw
              exact E.vertex_on_edge h w (good_pos hC ((hT _ ⟨x, y, h, rfl⟩).2.1 hw))
            edge_inter := fun {x y u v} h k hne => by
              rw [hγrange, hγrange]
              have hS : range (E.edge h) ≠ range (E.edge k) := by
                intro heq
                have hx := E.vertex_on_edge k x (heq ▸ ⟨0, (E.edge h).source⟩)
                have hy := E.vertex_on_edge k y (heq ▸ ⟨1, (E.edge h).target⟩)
                rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
                · exact h.ne rfl
                · exact hne (Or.inl ⟨rfl, rfl⟩)
                · exact hne (Or.inr ⟨rfl, rfl⟩)
                · exact h.ne rfl
              intro p hp
              obtain ⟨w, rfl, hw1, hw2⟩ := good_inter hC ⟨x, y, h, rfl⟩ ⟨u, v, k, rfl⟩ hS
                ⟨(hT _ ⟨x, y, h, rfl⟩).2.1 hp.1, (hT _ ⟨u, v, k, rfl⟩).2.1 hp.2⟩
              exact E.edge_inter h k hne ⟨hw1, hw2⟩
            pos_shift := E.pos_shift
            edge_shift := fun z x y h h' => by
              rw [hγrange, hγrange, E.edge_shift z x y h h']
              exact hTtr _ ⟨x, y, h, rfl⟩ z }, rfl, fun x y h => ?_⟩
  simp only
  rw [hγrange]
  exact (hT _ ⟨x, y, h, rfl⟩).1

end StationaryHarmonic.Lattice.PlanarReductionAux
