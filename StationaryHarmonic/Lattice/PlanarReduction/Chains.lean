import StationaryHarmonic.Lattice.Defs

/-!
# Polygonal chains in the plane (helpers for `Lattice/PlanarReduction.lean`)

A chain `a, l₁, …, lₙ` of points of the plane, its union of segments `cset a l` and its last point
`clast a l`. A chain of minimal length inside any set `W` is simple (`csimple`), and a simple chain
is the range of an injective path. Open connected sets are polygonally connected. These give the
simple polygonal arcs of the redrawing in `Lattice/PlanarReduction/Redraw.lean`.
-/

noncomputable section

open Set

namespace StationaryHarmonic.Lattice.PlanarReductionAux

/-- The union of the segments of the chain `a, l₁, l₂, …` (the point `a` if `l = []`). -/
def cset (a : Plane) : List Plane → Set Plane
  | [] => {a}
  | b :: l => segment ℝ a b ∪ cset b l

/-- The last point of the chain `a, l₁, l₂, …`. -/
def clast (a : Plane) : List Plane → Plane
  | [] => a
  | b :: l => clast b l

/-- The chain `a, l₁, l₂, …` is simple: consecutive points differ, and each segment meets the rest
of the chain only at its end. -/
def csimple (a : Plane) : List Plane → Prop
  | [] => True
  | b :: l => a ≠ b ∧ segment ℝ a b ∩ cset b l ⊆ {b} ∧ csimple b l

/-- The path along the chain `a, l₁, l₂, …`. -/
def cpath (a : Plane) : (l : List Plane) → Path a (clast a l)
  | [] => Path.refl a
  | [b] => Path.segment a b
  | b :: c :: l => (Path.segment a b).trans (cpath b (c :: l))

theorem mem_cset_self (a : Plane) : ∀ l, a ∈ cset a l
  | [] => rfl
  | b :: _ => Or.inl (left_mem_segment ℝ a b)

theorem clast_mem_cset (a : Plane) : ∀ l, clast a l ∈ cset a l
  | [] => rfl
  | b :: l => Or.inr (clast_mem_cset b l)

theorem cset_single (a b : Plane) : cset a [b] = segment ℝ a b :=
  union_eq_left.mpr (singleton_subset_iff.mpr (right_mem_segment ℝ a b))

theorem range_cpath (a : Plane) : ∀ l, range (cpath a l) = cset a l
  | [] => Path.refl_range
  | [b] => by rw [cset_single]; exact Path.range_segment a b
  | b :: c :: l => by
    have h := Path.trans_range (Path.segment a b) (cpath b (c :: l))
    rw [Path.range_segment, range_cpath b (c :: l)] at h
    exact h

theorem isPolygonal_cset (a : Plane) : ∀ l, IsPolygonal (cset a l)
  | [] => ⟨[(a, a)], by simp [cset, segment_same]⟩
  | b :: l => by
    obtain ⟨L, hL⟩ := isPolygonal_cset b l
    exact ⟨(a, b) :: L, by simp [cset, hL]⟩

theorem cset_append (a p : Plane) : ∀ l, cset a (l ++ [p]) = cset a l ∪ segment ℝ (clast a l) p
  | [] => by
    simp only [List.nil_append, cset_single, clast]
    exact (union_eq_right.mpr (singleton_subset_iff.mpr (left_mem_segment ℝ a p))).symm
  | b :: l => by
    simp only [List.cons_append, cset, clast, cset_append b p l, union_assoc]

theorem clast_append (a p : Plane) : ∀ l, clast a (l ++ [p]) = p
  | [] => rfl
  | b :: l => clast_append b p l

/-- The concatenation of two paths that are injective and meet only at the common endpoint is
injective. -/
theorem trans_injective {X : Type*} [TopologicalSpace X] {x y z : X} {γ₁ : Path x y}
    {γ₂ : Path y z} (h₁ : Function.Injective γ₁) (h₂ : Function.Injective γ₂)
    (h : range γ₁ ∩ range γ₂ ⊆ {y}) : Function.Injective (γ₁.trans γ₂) := by
  have key : ∀ s t : unitInterval, (s : ℝ) ≤ 1 / 2 → ¬ (t : ℝ) ≤ 1 / 2 →
      (γ₁.trans γ₂) s ≠ (γ₁.trans γ₂) t := by
    intro s t hs ht hst
    rw [Path.trans_apply, Path.trans_apply, dif_pos hs, dif_neg ht] at hst
    have hy : γ₁ ⟨2 * s, _⟩ = y := h ⟨mem_range_self _, by rw [hst]; exact mem_range_self _⟩
    have h2 : γ₂ ⟨2 * t - 1, _⟩ = y := hst ▸ hy
    have h2' : γ₂ ⟨2 * t - 1, _⟩ = γ₂ 0 := h2.trans γ₂.source.symm
    have := congrArg Subtype.val (h₂ h2')
    simp only [Set.Icc.coe_zero] at this
    exact ht (by linarith)
  intro s t hst
  by_cases hs : (s : ℝ) ≤ 1 / 2 <;> by_cases ht : (t : ℝ) ≤ 1 / 2
  · rw [Path.trans_apply, Path.trans_apply, dif_pos hs, dif_pos ht] at hst
    have := congrArg Subtype.val (h₁ hst)
    exact Subtype.ext (by simp only at this; linarith)
  · exact absurd hst (key s t hs ht)
  · exact absurd hst.symm (key t s ht hs)
  · rw [Path.trans_apply, Path.trans_apply, dif_neg hs, dif_neg ht] at hst
    have := congrArg Subtype.val (h₂ hst)
    exact Subtype.ext (by simp only at this; linarith)

theorem segment_path_injective {a b : Plane} (hab : a ≠ b) :
    Function.Injective (Path.segment a b) := by
  intro s t hst
  simp only [Path.segment_apply, AffineMap.lineMap_apply_module'] at hst
  have h : (s : ℝ) • (b - a) = (t : ℝ) • (b - a) := add_right_cancel hst
  exact Subtype.ext (smul_left_injective ℝ (sub_ne_zero.mpr hab.symm) h)

theorem cpath_injective (a : Plane) : ∀ l, l ≠ [] → csimple a l → Function.Injective (cpath a l)
  | [], h, _ => absurd rfl h
  | [b], _, hs => segment_path_injective hs.1
  | b :: c :: l, _, hs => by
    have h := hs.2.1
    rw [← range_cpath b (c :: l), ← Path.range_segment a b] at h
    exact trans_injective (segment_path_injective hs.1)
      (cpath_injective b (c :: l) (List.cons_ne_nil _ _) hs.2.2) h

/-- A point of a chain starts a chain with the same end, inside the first one and not longer. -/
theorem cset_shortcut {c : Plane} : ∀ {p : Plane} {l : List Plane}, c ∈ cset p l →
    ∃ l', cset c l' ⊆ cset p l ∧ clast c l' = clast p l ∧ l'.length ≤ l.length
  | p, [], h => by
    rw [cset, mem_singleton_iff] at h
    subst h
    exact ⟨[], subset_rfl, rfl, le_rfl⟩
  | p, q :: l, h => by
    rcases h with h | h
    · exact ⟨q :: l, union_subset_union_left _
        ((convex_segment p q).segment_subset h (right_mem_segment ℝ p q)), rfl, le_rfl⟩
    · obtain ⟨l', h1, h2, h3⟩ := cset_shortcut h
      exact ⟨l', h1.trans subset_union_right, h2, by simp only [List.length_cons]; omega⟩

/-- Two segments `[a, b]`, `[b, p]` meeting at a point `c ≠ b` are collinear and overlap. -/
theorem collinear_case {a b p c : Plane} (hcb : c ≠ b) (h1 : c ∈ segment ℝ a b)
    (h2 : c ∈ segment ℝ b p) : p ∈ segment ℝ a b ∨ a ∈ segment ℝ b p := by
  rw [segment_symm] at h1
  rw [segment_eq_image'] at h1 h2
  obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := h1
  obtain ⟨t, ⟨ht0, ht1⟩, hst⟩ := h2
  have hs : s ≠ 0 := by rintro rfl; simp at hcb
  have ht : t ≠ 0 := by
    rintro rfl
    simp only [zero_smul, add_zero] at hst
    exact hcb hst.symm
  have key : t • (p - b) = s • (a - b) := add_left_cancel hst
  rcases le_total s t with h | h
  · left
    rw [segment_symm, segment_eq_image']
    refine ⟨s / t, ⟨div_nonneg hs0 ht0,
      (div_le_one (lt_of_le_of_ne ht0 (Ne.symm ht))).mpr h⟩, ?_⟩
    have : p - b = (s / t) • (a - b) := by
      rw [div_eq_inv_mul, mul_smul, ← key, smul_smul, inv_mul_cancel₀ ht, one_smul]
    show b + (s / t) • (a - b) = p
    rw [← this]; abel
  · right
    rw [segment_eq_image']
    refine ⟨t / s, ⟨div_nonneg ht0 hs0,
      (div_le_one (lt_of_le_of_ne hs0 (Ne.symm hs))).mpr h⟩, ?_⟩
    have : a - b = (t / s) • (p - b) := by
      rw [div_eq_inv_mul, mul_smul, key, smul_smul, inv_mul_cancel₀ hs, one_smul]
    show b + (t / s) • (p - b) = a
    rw [← this]; abel

/-- A chain of minimal length inside `W` with given ends is simple. -/
theorem csimple_of_min {W : Set Plane} {y : Plane} : ∀ (l : List Plane) (a : Plane),
    cset a l ⊆ W → clast a l = y →
    (∀ l', cset a l' ⊆ W → clast a l' = y → l.length ≤ l'.length) → csimple a l
  | [], _, _, _, _ => trivial
  | b :: l, a, hW, hy, hmin => by
    have hab : segment ℝ a b ⊆ W := fun x hx => hW (Or.inl hx)
    have hbW : cset b l ⊆ W := fun x hx => hW (Or.inr hx)
    refine ⟨?_, ?_, csimple_of_min l b hbW hy fun l' h1 h2 => ?_⟩
    · rintro rfl
      have := hmin l hbW hy
      simp at this
    · rintro c ⟨hc1, hc2⟩
      by_contra hcb
      cases l with
      | nil => exact hcb hc2
      | cons p l =>
        rcases hc2 with hc2 | hc2
        · have hpW : cset p l ⊆ W := fun x hx => hbW (Or.inr hx)
          have : segment ℝ a p ⊆ W := by
            rcases collinear_case hcb hc1 hc2 with h | h
            · exact ((convex_segment a b).segment_subset (left_mem_segment ℝ a b) h).trans hab
            · exact ((convex_segment b p).segment_subset h (right_mem_segment ℝ b p)).trans
                fun x hx => hbW (Or.inl hx)
          have := hmin (p :: l) (union_subset this hpW) hy
          simp at this
        · obtain ⟨l', h1, h2, h3⟩ := cset_shortcut hc2
          have hsub : cset a (c :: l') ⊆ W := union_subset
            (((convex_segment a b).segment_subset (left_mem_segment ℝ a b) hc1).trans hab)
            (h1.trans fun x hx => hbW (Or.inr hx))
          have := hmin (c :: l') hsub (h2.trans hy)
          simp only [List.length_cons] at this
          omega
    · have := hmin (b :: l') (union_subset hab h1) h2
      simpa using this

/-- Open connected sets of the plane are connected by chains. -/
theorem exists_chain_of_isOpen {U : Set Plane} (hU : IsOpen U) (hc : IsPreconnected U)
    {a y : Plane} (ha : a ∈ U) (hy : y ∈ U) : ∃ l, cset a l ⊆ U ∧ clast a l = y := by
  let A := {p | ∃ l, cset a l ⊆ U ∧ clast a l = p}
  have key : ∀ p q, p ∈ A → segment ℝ p q ⊆ U → q ∈ A := by
    rintro p q ⟨l, hl, rfl⟩ hs
    exact ⟨l ++ [q], by rw [cset_append]; exact union_subset hl hs, clast_append _ _ _⟩
  have hA : IsOpen (A ∩ U) := by
    rw [Metric.isOpen_iff]
    rintro p ⟨hpA, hpU⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU p hpU
    refine ⟨δ, hδ, fun q hq => ⟨key p q hpA ?_, hball hq⟩⟩
    exact ((convex_ball p δ).segment_subset (Metric.mem_ball_self hδ) hq).trans hball
  have hB : IsOpen (U \ A) := by
    rw [Metric.isOpen_iff]
    rintro p ⟨hpU, hpA⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU p hpU
    refine ⟨δ, hδ, fun q hq => ⟨hball hq, fun hqA => hpA (key q p hqA ?_)⟩⟩
    exact ((convex_ball p δ).segment_subset hq (Metric.mem_ball_self hδ)).trans hball
  by_contra hyA
  obtain ⟨z, -, hzA, hzB⟩ := hc (A ∩ U) (U \ A) hA hB
    (fun x hx => by by_cases h : x ∈ A <;> simp [h, hx])
    ⟨a, ha, ⟨[], by simpa [cset] using ha, rfl⟩, ha⟩ ⟨y, hy, hy, hyA⟩
  exact hzB.2 hzA.1

/-- A chain inside `W` between distinct points gives an injective path inside `W` with polygonal
range. -/
theorem exists_simple_polygonal_path {W : Set Plane} {a y : Plane} (hay : a ≠ y)
    (h : ∃ l, cset a l ⊆ W ∧ clast a l = y) :
    ∃ γ : Path a y, Function.Injective γ ∧ range γ ⊆ W ∧ IsPolygonal (range γ) := by
  classical
  have hex : ∃ n, ∃ l : List Plane, l.length = n ∧ cset a l ⊆ W ∧ clast a l = y := by
    obtain ⟨l, hl⟩ := h
    exact ⟨l.length, l, rfl, hl⟩
  obtain ⟨l, hlen, hW, hy⟩ := Nat.find_spec hex
  have hmin : ∀ l', cset a l' ⊆ W → clast a l' = y → l.length ≤ l'.length := by
    intro l' h1 h2
    rw [hlen]
    exact Nat.find_min' hex ⟨l', rfl, h1, h2⟩
  have hne : l ≠ [] := by
    rintro rfl
    exact hay hy
  refine ⟨(cpath a l).cast rfl hy.symm, ?_, ?_, ?_⟩
  · exact cpath_injective a l hne (csimple_of_min l a hW hy hmin)
  · change range (cpath a l) ⊆ W
    rw [range_cpath]; exact hW
  · change IsPolygonal (range (cpath a l))
    rw [range_cpath]; exact isPolygonal_cset a l

end StationaryHarmonic.Lattice.PlanarReductionAux
