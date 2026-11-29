import StationaryHarmonic.Lattice.PlanarPeriodic.CoreGraph
import StationaryHarmonic.Lattice.PlanarPeriodic.CoreParity
import StationaryHarmonic.Lattice.PlanarPeriodic.CoreRot.Cyclic

/-!
# The 3-connected core: its rotation system

At a core vertex `x`, the live neighbours (those leading to a core vertex) are ordered by the
first live successor `σL x` (the rotation of the drawing restricted to the live edges).

1. **Intervals** (`interval`, from `cross`): the neighbours leading to one core vertex `y` form an
   interval of `σL x`: exactly one of them, `last x y`, is followed by a neighbour leading
   elsewhere (and exactly one is preceded by one).
2. **The rotation of the core**: `rotSucc x y` is the core vertex to which `σL x (last x y)` leads.
3. **Face projection** (`face_projection`, from `face_corners`): with `beta z x` the dart of `G`
   leaving `x` just after `last x z`, the face of `G` through `beta z x` contains
   `beta x (rotSucc x z)`. So each face of the core lies over a face of `G`, of length at most
   that of `drawingRotation_faceLength` (`coreRot_faceLength`).
4. **Genus 0** (`coreRot_separatesCycles`): a finite subgraph of the core lifts to a finite
   subgraph of `G` (each edge through a path in a component), whose induced rotation is that of the
   core at the core vertices (by 1); `drawingRotation_separatesCycles` for the lift gives `SeparatesCycles` for the core.
5. **Equivariance** (`coreRot_shift`, for `CoreAdj G x y`; the statement fails
   for non-adjacent pairs).

Generic facts (the cyclic order at a vertex, components, faces of the drawing) are in
`CoreRot/Cyclic.lean`.
-/

noncomputable section

open Finset

namespace StationaryHarmonic.Lattice.PlanarPeriodic.CoreAux

variable {V : Type} (G : PeriodicPlaneGraph V)

/-- The live edges: an edge at a core vertex is live if its other end leads to a core vertex. -/
def liveGraph : SimpleGraph V where
  Adj a b := G.graph.Adj a b ∧ (IsCore G a → Live G a b) ∧ (IsCore G b → Live G b a)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => G.graph.loopless.irrefl _ h.1⟩

/-- The first live successor at `x`. -/
def σL (x w : V) : V := (drawingRotation G).restrictSucc (liveGraph G) x w

/-- The last neighbour of `x` leading to `y`. -/
def last (x y : V) : V :=
  @Classical.epsilon V ⟨x⟩ fun w => Leads G x y w ∧ ¬ Leads G x y (σL G x w)

/-- The rotation of the core: the core vertex after `y` at `x`. -/
def rotSucc (x y : V) : V := @Classical.epsilon V ⟨x⟩ fun y' => Leads G x y' (σL G x (last G x y))

/-- The dart of `G` leaving `x` just after the last neighbour leading to `z`. -/
def beta (z x : V) : V × V := (x, drawSucc G x (last G x z))

variable {G}

namespace CoreRotAux

/-! ### The live graph and its rotation `σL` -/

theorem liveGraph_le : liveGraph G ≤ G.graph := fun _ _ h => h.1

theorem liveAdj_iff {x w : V} (hx : IsCore G x) :
    (liveGraph G).Adj x w ↔ G.graph.Adj x w ∧ Live G x w := by
  refine ⟨fun h => ⟨h.1, h.2.1 hx⟩, fun h => ⟨h.1, fun _ => h.2, fun _ => ?_⟩⟩
  exact ⟨x, h.1.symm, hx, h.1.ne, Or.inl rfl⟩

theorem leads_liveAdj {x y w : V} (hx : IsCore G x) (h : Leads G x y w) : (liveGraph G).Adj x w :=
  (liveAdj_iff hx).2 ⟨h.1, y, h⟩

theorem σL_rot : ∃ R : RotationSystem (liveGraph G), R.succ = σL G :=
  (drawingRotation G).restrictSucc_spec liveGraph_le

theorem σL_adj {x w : V} (h : (liveGraph G).Adj x w) : (liveGraph G).Adj x (σL G x w) := by
  obtain ⟨R, hR⟩ := σL_rot (G := G)
  exact hR ▸ R.succ_adj h

theorem σL_injOn (x : V) : Set.InjOn (σL G x) ((liveGraph G).neighborSet x) := by
  obtain ⟨R, hR⟩ := σL_rot (G := G)
  exact hR ▸ R.succ_injOn x

theorem σL_cycle {x w w' : V} (h : (liveGraph G).Adj x w) (h' : (liveGraph G).Adj x w') :
    ∃ k, (σL G x)^[k] w = w' := by
  obtain ⟨R, hR⟩ := σL_rot (G := G)
  exact hR ▸ R.cycle h h'

theorem σL_iter_adj {x w : V} (h : (liveGraph G).Adj x w) (k : ℕ) :
    (liveGraph G).Adj x ((σL G x)^[k] w) := by
  induction k with
  | zero => exact h
  | succ k ih => rw [Function.iterate_succ_apply']; exact σL_adj ih

/-- `σL x w` is the first live neighbour after `w`. -/
theorem σL_eq {x w : V} (h : (liveGraph G).Adj x w) :
    0 < idx G x w (σL G x w) ∧ (drawSucc G x)^[idx G x w (σL G x w)] w = σL G x w ∧
      ∀ j, 0 < j → j < idx G x w (σL G x w) → ¬ (liveGraph G).Adj x ((drawSucc G x)^[j] w) := by
  obtain ⟨m, hm, hadj, hmin, heq⟩ := RotationSystem.DeleteAux.restrictSucc_spec'
    (drawingRotation G) (RotationSystem.RestrictAux.exists_next (drawingRotation G) liveGraph_le h)
  have heq' : σL G x w = (drawSucc G x)^[m] w := heq
  have hi : idx G x w (σL G x w) = m := by
    have hle := idx_le (G := G) hm heq'.symm
    obtain ⟨h0, hs⟩ := idx_spec (liveGraph_le h) (liveGraph_le (σL_adj h))
    by_contra hne
    have h1 : (liveGraph G).Adj x ((drawSucc G x)^[idx G x w (σL G x w)] w) := by
      rw [hs]; exact σL_adj h
    exact hmin _ h0 (lt_of_le_of_ne hle hne) h1
  rw [hi]
  exact ⟨hm, heq'.symm, hmin⟩

/-- Two live neighbours of a core vertex are joined avoiding it. -/
theorem live_join {x u v : V} (hx : IsCore G x) (hu : Live G x u) (hv : Live G x v) :
    ∃ P : G.graph.Walk u v, ∀ z ∈ P.support, z ≠ x := by
  obtain ⟨y₁, h₁⟩ := hu
  obtain ⟨y₂, h₂⟩ := hv
  obtain ⟨p, hp⟩ := leads_walk hx h₁
  obtain ⟨q, hq⟩ := leads_walk hx h₂
  obtain ⟨r, hr⟩ := core_reach (X := {x}) (by simp) h₁.2.1 h₂.2.1
    (by simpa using h₁.2.2.1) (by simpa using h₂.2.2.1)
  refine ⟨p.append (r.append q.reverse), fun z hz => ?_⟩
  rw [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.mem_support_append_iff,
    SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz
  rcases hz with hz | hz | hz
  · rcases hp z hz with rfl | ⟨hz', -⟩
    · exact h₁.2.2.1
    · rintro rfl; exact hz' hx
  · simpa using hr z hz
  · rcases hq z hz with rfl | ⟨hz', -⟩
    · exact h₂.2.2.1
    · rintro rfl; exact hz' hx

/-- The components of neighbours leading to different core vertices are disjoint. -/
theorem comp_disjoint {x y y' w u z : V} (hx : IsCore G x) (hw : Leads G x y w)
    (hu : Leads G x y' u) (hy : y' ≠ y) (hz : z ∈ comp G u) : z ∉ comp G w := by
  intro hzw
  have hu' : ¬ IsCore G u := fun h => by rw [comp_core h] at hz; exact hz
  have hw' : ¬ IsCore G w := fun h => by rw [comp_core h] at hzw; exact hzw
  have huw : u ∈ comp G w := by
    rw [← comp_eq hzw, comp_eq hz]; exact mem_comp_self hu'
  have := (mem_att_of_leads hx hu hu').2
  rw [att_eq huw] at this
  rcases att_pair hx hw hw' y' this with h | h
  · exact hu.2.2.1 h
  · exact hy h

/-- The cycle through `x`, two neighbours leading to `y`, their components and `y`. -/
theorem cycle_of_leads {x y w₁ w₂ : V} (hx : IsCore G x) (h₁ : Leads G x y w₁)
    (h₂ : Leads G x y w₂) (hne : w₁ ≠ w₂) :
    ∃ C : G.graph.Walk x x, C.IsCycle ∧ C.snd = w₁ ∧ C.penultimate = w₂ ∧
      ∀ z ∈ C.support, z = x ∨ z = y ∨ (¬ IsCore G z ∧ (z ∈ comp G w₁ ∨ z ∈ comp G w₂)) := by
  classical
  obtain ⟨p₁, hp₁⟩ := leads_walk hx h₁
  obtain ⟨p₂, hp₂⟩ := leads_walk hx h₂
  set Q := (p₁.append p₂.reverse).bypass
  have hQ : ∀ z ∈ Q.support, z = y ∨ (¬ IsCore G z ∧ (z ∈ comp G w₁ ∨ z ∈ comp G w₂)) := by
    intro z hz
    have hz := SimpleGraph.Walk.support_bypass_subset_support _ hz
    rw [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.support_reverse,
      List.mem_reverse] at hz
    rcases hz with hz | hz
    · rcases hp₁ z hz with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h.1, Or.inl h.2⟩
    · rcases hp₂ z hz with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h.1, Or.inr h.2⟩
  have hxQ : x ∉ Q.support := by
    intro hxQ
    rcases hQ x hxQ with h | h
    · exact h₁.2.2.1 h.symm
    · exact h.1 hx
  have hQp : Q.IsPath := SimpleGraph.Walk.bypass_isPath _
  set C := SimpleGraph.Walk.cons h₁.1 (Q.concat h₂.1.symm)
  refine ⟨C, ?_, SimpleGraph.Walk.snd_cons _ _, ?_, ?_⟩
  · rw [SimpleGraph.Walk.cons_isCycle_iff]
    refine ⟨hQp.concat hxQ _, ?_⟩
    rw [SimpleGraph.Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton]
    rintro (h | h)
    · exact hxQ (Q.fst_mem_support_of_mem_edges h)
    · rcases Sym2.eq_iff.1 h with ⟨h', -⟩ | ⟨-, h'⟩
      · exact h₂.1.ne h'
      · exact hne h'
  · rw [SimpleGraph.Walk.penultimate_cons_of_not_nil _ _
      (SimpleGraph.Walk.not_nil_of_ne h₁.1.ne.symm),
      SimpleGraph.Walk.penultimate_concat]
  · intro z hz
    rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_concat, List.mem_cons,
      List.mem_append, List.mem_singleton] at hz
    rcases hz with h | h | h
    · exact Or.inl h
    · exact Or.inr (hQ z h)
    · exact Or.inl h

/-- **The neighbours leading to `y` are not separated** by two neighbours leading elsewhere
(`cross`). -/
theorem interval_sep {x y y₁ y₂ w₁ w₂ u v : V} (hx : IsCore G x) (h₁ : Leads G x y w₁)
    (h₂ : Leads G x y w₂) (hne : w₁ ≠ w₂) (hu : Leads G x y₁ u) (hv : Leads G x y₂ v)
    (hy₁ : y₁ ≠ y) (hy₂ : y₂ ≠ y)
    (hsep : idx G x w₁ u < idx G x w₁ w₂ ∧ idx G x w₁ w₂ < idx G x w₁ v) : False := by
  classical
  obtain ⟨C, hC, hsnd, hpen, hCs⟩ := cycle_of_leads hx h₁ h₂ hne
  have notC : ∀ {y' t : V}, Leads G x y' t → y' ≠ y →
      ∀ z, (z = y' ∨ (¬ IsCore G z ∧ z ∈ comp G t)) → z ∉ C.support := by
    intro y' t ht hy' z hz hzC
    rcases hCs z hzC with h | h | ⟨hzc, h | h⟩
    · rcases hz with rfl | ⟨hz', -⟩
      · exact ht.2.2.1 h
      · exact hz' (h ▸ hx)
    · rcases hz with rfl | ⟨hz', -⟩
      · exact hy' h
      · exact hz' (h ▸ h₁.2.1)
    · rcases hz with rfl | ⟨-, hz'⟩
      · exact hzc ht.2.1
      · exact comp_disjoint hx h₁ ht hy' hz' h
    · rcases hz with rfl | ⟨-, hz'⟩
      · exact hzc ht.2.1
      · exact comp_disjoint hx h₂ ht hy' hz' h
  have self : ∀ {y' t : V}, Leads G x y' t → (t = y' ∨ (¬ IsCore G t ∧ t ∈ comp G t)) := by
    intro y' t ht
    rcases ht.2.2.2 with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h.1, mem_comp_self h.1⟩
  obtain ⟨pu, hpu⟩ := leads_walk hx hu
  obtain ⟨pv, hpv⟩ := leads_walk hx hv
  obtain ⟨r, hr⟩ := core_reach (X := {x, y}) ((Finset.card_insert_le _ _).trans (by simp))
    hu.2.1 hv.2.1 (by simp [hu.2.2.1, hy₁]) (by simp [hv.2.2.1, hy₂])
  have hrC : ∀ z ∈ r.support, z ∉ C.support := by
    intro z hz hzC
    have hzxy := hr z hz
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hzxy
    have hcomp : ∀ {w : V}, Leads G x y w → z ∉ comp G w := by
      intro w hw hzw
      have hw' : ¬ IsCore G w := fun h => by rw [comp_core h] at hzw; exact hzw
      refine walk_avoid_comp r (not_core_of_mem_comp · hu.2.1) (fun t ht hta => ?_) z hz hzw
      have := hr t ht
      rcases att_pair hx hw hw' t hta with rfl | rfl <;> simp at this
    rcases hCs z hzC with h | h | ⟨-, h | h⟩
    · exact hzxy.1 h
    · exact hzxy.2 h
    · exact hcomp h₁ h
    · exact hcomp h₂ h
  refine cross C hC hu.1 hv.1 (notC hu hy₁ u (self hu)) (notC hv hy₂ v (self hv))
    (by rw [hsnd, hpen]; exact hsep) (pu.append (r.append pv.reverse)) fun z hz => ?_
  rw [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.mem_support_append_iff,
    SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz
  rcases hz with hz | hz | hz
  · exact notC hu hy₁ z (hpu z hz)
  · exact hrC z hz
  · exact notC hv hy₂ z (hpv z hz)

/-- The successors of two live neighbours separate them. -/
theorem sep_last {x w₁ w₂ : V} (hw₁ : (liveGraph G).Adj x w₁) (hw₂ : (liveGraph G).Adj x w₂)
    (hne : w₁ ≠ w₂) (h₁ : σL G x w₁ ≠ w₂) (h₂ : σL G x w₂ ≠ w₁) :
    idx G x w₁ (σL G x w₁) < idx G x w₁ w₂ ∧ idx G x w₁ w₂ < idx G x w₁ (σL G x w₂) := by
  have a₁ := liveGraph_le hw₁
  have a₂ := liveGraph_le hw₂
  obtain ⟨hi0, hi⟩ := idx_spec a₁ a₂
  have hiP := idx_lt_self a₁ a₂ hne.symm
  obtain ⟨-, hP⟩ := idx_spec a₁ a₁
  obtain ⟨hm₁0, hm₁, hmin₁⟩ := σL_eq hw₁
  obtain ⟨hm₂0, hm₂, hmin₂⟩ := σL_eq hw₂
  set P := idx G x w₁ w₁
  set i := idx G x w₁ w₂
  set m₁ := idx G x w₁ (σL G x w₁)
  set m₂ := idx G x w₂ (σL G x w₂)
  refine ⟨?_, ?_⟩
  · have hle : m₁ ≤ i := by
      by_contra hlt
      exact hmin₁ i hi0 (by omega) (hi ▸ hw₂)
    refine lt_of_le_of_ne hle fun heq => h₁ ?_
    rw [← hm₁, ← hi, heq]
  · -- `σ^(P - i) w₂ = w₁`
    have hback : (drawSucc G x)^[P - i] w₂ = w₁ := by
      rw [← hi, ← Function.iterate_add_apply, Nat.sub_add_cancel hiP.le, hP]
    have hle : m₂ ≤ P - i := by
      by_contra hlt
      exact hmin₂ (P - i) (by omega) (by omega) (hback ▸ hw₁)
    have hne' : m₂ ≠ P - i := fun heq => h₂ (by rw [← hm₂, heq, hback])
    have hsum : (drawSucc G x)^[m₂ + i] w₁ = σL G x w₂ := by
      rw [Function.iterate_add_apply, hi, hm₂]
    obtain ⟨hj0, hj⟩ := idx_spec a₁ (liveGraph_le (σL_adj hw₂))
    by_contra hji
    exact iter_ne a₁ (i := idx G x w₁ (σL G x w₂)) (j := m₂ + i) (by omega) (by omega)
      (hj.trans hsum.symm)

theorem σL_ne_self {x w w' : V} (hw : (liveGraph G).Adj x w) (hw' : (liveGraph G).Adj x w')
    (hne : w' ≠ w) : σL G x w ≠ w :=
  RotationSystem.DeleteAux.restrictSucc_ne (drawingRotation G) liveGraph_le hw hw' hne

/-- The predecessors of two live neighbours separate them. -/
theorem sep_first {x l₁ l₂ : V} (hl₁ : (liveGraph G).Adj x l₁) (hl₂ : (liveGraph G).Adj x l₂)
    (hne : σL G x l₁ ≠ σL G x l₂) (h₁ : l₂ ≠ σL G x l₁) (h₂ : l₁ ≠ σL G x l₂) :
    idx G x (σL G x l₁) l₂ < idx G x (σL G x l₁) (σL G x l₂) ∧
      idx G x (σL G x l₁) (σL G x l₂) < idx G x (σL G x l₁) l₁ := by
  have hf₁ := σL_adj hl₁
  have hf₂ := σL_adj hl₂
  have a₁ := liveGraph_le hf₁
  obtain ⟨hi0, hi⟩ := idx_spec a₁ (liveGraph_le hf₂)
  have hiP := idx_lt_self a₁ (liveGraph_le hf₂) hne.symm
  obtain ⟨-, hP⟩ := idx_spec a₁ a₁
  obtain ⟨ha0, ha⟩ := idx_spec a₁ (liveGraph_le hl₂)
  have haP := idx_lt_self a₁ (liveGraph_le hl₂) h₁
  obtain ⟨hm0, hm, hmin⟩ := σL_eq hl₂
  obtain ⟨hc0, hc⟩ := idx_spec a₁ (liveGraph_le hl₁)
  obtain ⟨hn0, hn, hnmin⟩ := σL_eq hl₁
  have hl₂f : σL G x l₂ ≠ l₂ := σL_ne_self hl₂ hf₁ h₁.symm
  set f₁ := σL G x l₁
  set f₂ := σL G x l₂
  set P := idx G x f₁ f₁
  set i := idx G x f₁ f₂
  refine ⟨?_, ?_⟩
  · set a := idx G x f₁ l₂
    set m := idx G x l₂ f₂
    have hback : (drawSucc G x)^[P - a] l₂ = f₁ := by
      rw [← ha, ← Function.iterate_add_apply, Nat.sub_add_cancel haP.le, hP]
    have hle : m ≤ P - a := by
      by_contra hlt
      exact hmin (P - a) (by omega) (by omega) (hback ▸ hf₁)
    have hne' : m ≠ P - a := fun heq => hne (by rw [← hm, heq, hback])
    have hsum : (drawSucc G x)^[m + a] f₁ = f₂ := by rw [Function.iterate_add_apply, ha, hm]
    have hai : a ≠ i := fun heq => hl₂f (by rw [← hi, ← heq, ha])
    by_contra hia
    exact iter_ne a₁ (i := i) (j := m + a) (by omega) (by omega) (hi.trans hsum.symm)
  · set c := idx G x f₁ l₁
    set m := idx G x l₁ f₁
    have hci : c ≠ i := fun heq => h₂ (by rw [← hc, heq, hi])
    by_contra hic
    have hc' : c < i := by omega
    have hfwd : (drawSucc G x)^[i - c] l₁ = f₂ := by
      rw [← hc, ← Function.iterate_add_apply, Nat.sub_add_cancel hc'.le, hi]
    have hle : m ≤ i - c := by
      by_contra hlt
      exact hnmin (i - c) (by omega) (by omega) (hfwd ▸ hf₂)
    have hsum : (drawSucc G x)^[m + c] f₁ = f₁ := by rw [Function.iterate_add_apply, hc, hn]
    exact iter_ne a₁ (i := 0) (j := m + c) (by omega) (by omega) hsum.symm

end CoreRotAux

open CoreRotAux

/-- **Intervals.** -/
theorem interval {x y : V} (hxy : CoreAdj G x y) :
    ∃! w, Leads G x y w ∧ ¬ Leads G x y (σL G x w) := by
  classical
  obtain ⟨hx, w₀, hw₀⟩ := hxy
  have live_other : ∀ {w}, Leads G x y w → ∃ y₁, Leads G x y₁ (σL G x w) := fun hw =>
    ((liveAdj_iff hx).1 (σL_adj (leads_liveAdj hx hw))).2
  refine existsUnique_of_exists_of_unique ?_ ?_
  · obtain ⟨y', ⟨-, w', hw'⟩, hy'⟩ := exists_other_coreAdj ⟨hx, w₀, hw₀⟩
    obtain ⟨k, hk⟩ := σL_cycle (leads_liveAdj hx hw₀) (leads_liveAdj hx hw')
    have hex : ∃ n, ¬ Leads G x y ((σL G x)^[n] w₀) :=
      ⟨k, fun h => hy' (leads_unique hx (hk ▸ hw') h)⟩
    have hn0 : Nat.find hex ≠ 0 := fun h => by
      have := Nat.find_spec hex; rw [h] at this; exact this hw₀
    refine ⟨(σL G x)^[Nat.find hex - 1] w₀, not_not.1 (Nat.find_min hex (by omega)), ?_⟩
    have := Nat.find_spec hex
    rwa [← Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hn0), Function.iterate_succ_apply'] at this
  · rintro w w' ⟨hw, hw'⟩ ⟨hv, hv'⟩
    by_contra hne
    obtain ⟨y₁, h₁⟩ := live_other hw
    obtain ⟨y₂, h₂⟩ := live_other hv
    have hy₁ : y₁ ≠ y := fun h => hw' (h ▸ h₁)
    have hy₂ : y₂ ≠ y := fun h => hv' (h ▸ h₂)
    exact interval_sep hx hw hv hne h₁ h₂ hy₁ hy₂ (sep_last (leads_liveAdj hx hw)
      (leads_liveAdj hx hv) hne (fun h => hw' (h ▸ hv)) (fun h => hv' (h ▸ hw)))

theorem rotSucc_spec {x y : V} (hxy : CoreAdj G x y) :
    Leads G x y (last G x y) ∧ ¬ Leads G x y (σL G x (last G x y)) ∧
      Leads G x (rotSucc G x y) (σL G x (last G x y)) := by
  have hl : Leads G x y (last G x y) ∧ ¬ Leads G x y (σL G x (last G x y)) :=
    Classical.epsilon_spec (interval hxy).exists
  refine ⟨hl.1, hl.2, ?_⟩
  have hex : ∃ y', Leads G x y' (σL G x (last G x y)) :=
    ((liveAdj_iff hxy.1).1 (σL_adj (leads_liveAdj hxy.1 hl.1))).2
  exact Classical.epsilon_spec hex

namespace CoreRotAux

theorem last_unique {x y w : V} (hxy : CoreAdj G x y) (h : Leads G x y w)
    (h' : ¬ Leads G x y (σL G x w)) : w = last G x y :=
  (interval hxy).unique ⟨h, h'⟩ ⟨(rotSucc_spec hxy).1, (rotSucc_spec hxy).2.1⟩

theorem rotSucc_ne {x y : V} (hxy : CoreAdj G x y) : rotSucc G x y ≠ y := by
  intro h
  have := (rotSucc_spec hxy).2.2
  rw [h] at this
  exact (rotSucc_spec hxy).2.1 this

theorem coreAdj_rotSucc {x y : V} (hxy : CoreAdj G x y) : CoreAdj G x (rotSucc G x y) :=
  ⟨hxy.1, σL G x (last G x y), (rotSucc_spec hxy).2.2⟩

theorem rotSucc_injOn {x y₁ y₂ : V} (h₁ : CoreAdj G x y₁) (h₂ : CoreAdj G x y₂)
    (h : rotSucc G x y₁ = rotSucc G x y₂) : y₁ = y₂ := by
  by_contra hne
  have hx := h₁.1
  obtain ⟨hl₁, -, hf₁⟩ := rotSucc_spec h₁
  obtain ⟨hl₂, -, hf₂⟩ := rotSucc_spec h₂
  rw [h] at hf₁
  have hy₁ : y₁ ≠ rotSucc G x y₂ := h ▸ (rotSucc_ne h₁).symm
  have hy₂ : y₂ ≠ rotSucc G x y₂ := (rotSucc_ne h₂).symm
  have hll : last G x y₁ ≠ last G x y₂ := fun e => hne (leads_unique hx hl₁ (e ▸ hl₂))
  have hff : σL G x (last G x y₁) ≠ σL G x (last G x y₂) := fun e =>
    hll (σL_injOn x (leads_liveAdj hx hl₁) (leads_liveAdj hx hl₂) e)
  exact interval_sep hx hf₁ hf₂ hff hl₂ hl₁ hy₂ hy₁
    (sep_first (leads_liveAdj hx hl₁) (leads_liveAdj hx hl₂) hff
      (fun e => hy₂ (leads_unique hx hl₂ (e ▸ hf₁)))
      (fun e => hy₁ (leads_unique hx hl₁ (e ▸ hf₂))))

theorem rotSucc_cycle {x y y' : V} (h : CoreAdj G x y) (h' : CoreAdj G x y') :
    ∃ k, (rotSucc G x)^[k] y = y' := by
  have hx := h.1
  have claim : ∀ k, ∃ j, CoreAdj G x ((rotSucc G x)^[j] y) ∧
      Leads G x ((rotSucc G x)^[j] y) ((σL G x)^[k] (last G x y)) := by
    intro k
    induction k with
    | zero => exact ⟨0, h, (rotSucc_spec h).1⟩
    | succ k ih =>
      obtain ⟨j, hj, hl⟩ := ih
      rw [Function.iterate_succ_apply']
      by_cases hs : Leads G x ((rotSucc G x)^[j] y) (σL G x ((σL G x)^[k] (last G x y)))
      · exact ⟨j, hj, hs⟩
      · refine ⟨j + 1, ?_, ?_⟩
        · rw [Function.iterate_succ_apply']; exact coreAdj_rotSucc hj
        · rw [Function.iterate_succ_apply', last_unique hj hl hs]
          exact (rotSucc_spec hj).2.2
  obtain ⟨w', hw'⟩ := h'.2
  obtain ⟨k, hk⟩ := σL_cycle (leads_liveAdj hx (rotSucc_spec h).1) (leads_liveAdj hx hw')
  obtain ⟨j, -, hj⟩ := claim k
  rw [hk] at hj
  exact ⟨j, leads_unique hx hj hw'⟩

/-! ### The face projection -/

/-- The vertex `x` with its dead components (attached at `x` only). -/
def deadSet (G : PeriodicPlaneGraph V) (x : V) : Set V := {u | u = x ∨ (¬ IsCore G u ∧ ∀ t ∈ att G u, t = x)}

/-- **Claim A**: the arrivals at `x` of the face of `(p, x)` lie in the gap after `p`. -/
theorem arrival {x p w : V} (hx : IsCore G x) (hp : (liveGraph G).Adj x p) (hw : G.graph.Adj x w)
    (h : (w, x) ∈ (drawingRotation G).face (p, x)) :
    w = p ∨ idx G x p w < idx G x p (σL G x p) := by
  by_contra hc
  push Not at hc
  obtain ⟨P, hP⟩ := live_join hx ((liveAdj_iff hx).1 (σL_adj hp)).2 ((liveAdj_iff hx).1 hp).2
  exact face_corners (liveGraph_le hp) hw hc.1.symm h (liveGraph_le (σL_adj hp)) (liveGraph_le hp)
    hc.2 (idx_lt_self (liveGraph_le hp) hw hc.1) P hP

theorem arrival_live {x p w : V} (hx : IsCore G x) (hp : (liveGraph G).Adj x p)
    (hw : (liveGraph G).Adj x w) (h : (w, x) ∈ (drawingRotation G).face (p, x)) : w = p := by
  rcases arrival hx hp (liveGraph_le hw) h with h | h
  · exact h
  · obtain ⟨hi0, hi⟩ := idx_spec (liveGraph_le hp) (liveGraph_le hw)
    have hw' : (liveGraph G).Adj x ((drawSucc G x)^[idx G x p w] p) := by rw [hi]; exact hw
    exact absurd hw' ((σL_eq hp).2.2 _ hi0 h)

theorem live_of_not_dead {x u : V} (hx : IsCore G x) (hu : G.graph.Adj x u)
    (hd : u ∉ deadSet G x) : (liveGraph G).Adj x u := by
  refine (liveAdj_iff hx).2 ⟨hu, ?_⟩
  simp only [deadSet, Set.mem_setOf_eq, not_or, not_and, not_forall] at hd
  by_cases hc : IsCore G u
  · exact ⟨u, hu, hc, hu.ne.symm, Or.inl rfl⟩
  · obtain ⟨t, ht, htx⟩ := hd.2 hc
    exact ⟨t, hu, ht.1, htx, Or.inr ⟨hc, ht⟩⟩

theorem not_dead_of_live {x u : V} (hu : (liveGraph G).Adj x u) (hx : IsCore G x) :
    u ∉ deadSet G x := by
  obtain ⟨-, y, hy⟩ := (liveAdj_iff hx).1 hu
  rintro (h | ⟨hc, hatt⟩)
  · exact (liveGraph_le hu).ne h.symm
  · rcases hy.2.2.2 with h | h
    · exact hc (h ▸ hy.2.1)
    · exact hy.2.2.1 (hatt y h.2)

/-- **Claim B**: from `(p, x)` the face reaches `(x, σL x p)` inside `x` and its dead components. -/
theorem reach_succ {x p : V} (hx : IsCore G x) (hp : (liveGraph G).Adj x p) :
    ∃ k, (drawingRotation G).faceSucc^[k] (p, x) = (x, σL G x p) ∧
      ∀ j < k, ((drawingRotation G).faceSucc^[j] (p, x)).2 ∈ deadSet G x := by
  classical
  set F := (drawingRotation G).faceSucc with hF
  have hd : G.graph.Adj (p, x).1 (p, x).2 := (liveGraph_le hp).symm
  have hex : ∃ j, (F^[j] (p, x)).2 ∉ deadSet G x := by
    obtain ⟨n, hn, hper⟩ := face_return hd
    refine ⟨n - 1, ?_⟩
    have h1 : F (F^[n - 1] (p, x)) = (p, x) := by
      rw [← Function.iterate_succ_apply' F, show (n - 1).succ = n by omega]; exact hper
    have h2 : (F^[n - 1] (p, x)).2 = p := congrArg Prod.fst h1
    rw [h2]; exact not_dead_of_live hp hx
  have hk0 : Nat.find hex ≠ 0 := by
    intro h0; have := Nat.find_spec hex; rw [h0] at this; exact this (Or.inl rfl)
  refine ⟨Nat.find hex, ?_, fun j hj => not_not.1 (Nat.find_min hex hj)⟩
  have hj' : Nat.find hex = (Nat.find hex - 1) + 1 := by omega
  set j := Nat.find hex - 1
  have hb : (F^[j] (p, x)).2 ∈ deadSet G x := not_not.1 (Nat.find_min hex (by omega))
  have hnot := Nat.find_spec hex
  set a := (F^[j] (p, x)).1
  set b := (F^[j] (p, x)).2
  have he : F^[Nat.find hex] (p, x) = (b, drawSucc G b a) := by
    rw [hj', Function.iterate_succ_apply']; rfl
  rw [he] at hnot ⊢
  have hab : G.graph.Adj a b := faceSucc_iter_adj hd j
  have hσ : G.graph.Adj b (drawSucc G b a) := (drawingRotation G).succ_adj hab.symm
  rcases hb with hbx | ⟨hbc, hbatt⟩
  swap
  · exfalso
    rcases adj_comp (mem_comp_self hbc) hσ with h | h
    · exact hnot (Or.inr ⟨not_core_of_mem_comp h, by rw [att_eq h]; exact hbatt⟩)
    · exact hnot (Or.inl (hbatt _ h))
  rw [hbx] at hnot hσ hab ⊢
  have hmem : (a, x) ∈ (drawingRotation G).face (p, x) := ⟨j, Prod.ext rfl hbx⟩
  have hlive := live_of_not_dead hx hσ hnot
  obtain ⟨hm0, hm, hmin⟩ := σL_eq hp
  obtain ⟨i, hi, hai⟩ : ∃ i, i < idx G x p (σL G x p) ∧ (drawSucc G x)^[i] p = a := by
    rcases arrival hx hp hab.symm hmem with h | h
    · exact ⟨0, hm0, h.symm⟩
    · exact ⟨_, h, (idx_spec (liveGraph_le hp) hab.symm).2⟩
  have hsucc : drawSucc G x a = (drawSucc G x)^[i + 1] p := by
    rw [Function.iterate_succ_apply', hai]
  rw [hsucc] at hlive ⊢
  have : i + 1 = idx G x p (σL G x p) := by
    by_contra hne
    exact hmin (i + 1) (by omega) (by omega) hlive
  rw [this, hm]

/-- **Claim C**: from `(x, f)` with `f` leading to `y`, the face reaches `x` or `y` from the
component of `f`. -/
theorem reach_end {x y f : V} (hx : IsCore G x) (h : Leads G x y f) :
    ∃ k v, (((drawingRotation G).faceSucc^[k] (x, f) = (v, x) ∧ Leads G x y v) ∨
        ((drawingRotation G).faceSucc^[k] (x, f) = (v, y) ∧ Leads G y x v)) ∧
      ∀ j < k, ((drawingRotation G).faceSucc^[j] (x, f)).2 ∈ comp G f := by
  classical
  set F := (drawingRotation G).faceSucc with hF
  rcases h.2.2.2 with hfy | ⟨hfc, hyf⟩
  · refine ⟨0, x, Or.inr ⟨by show (x, f) = (x, y); rw [hfy], ?_⟩, fun j hj => absurd hj (by omega)⟩
    exact ⟨(hfy ▸ h.1).symm, hx, h.2.2.1.symm, Or.inl rfl⟩
  have hd : G.graph.Adj (x, f).1 (x, f).2 := h.1
  have hex : ∃ j, (F^[j] (x, f)).2 ∉ comp G f := by
    obtain ⟨n, hn, hper⟩ := face_return hd
    refine ⟨n - 1, ?_⟩
    have h1 : F (F^[n - 1] (x, f)) = (x, f) := by
      rw [← Function.iterate_succ_apply' F, show (n - 1).succ = n by omega]; exact hper
    have h2 : (F^[n - 1] (x, f)).2 = x := congrArg Prod.fst h1
    rw [h2]; exact fun hm => not_core_of_mem_comp hm hx
  have hk0 : Nat.find hex ≠ 0 := by
    intro h0; have := Nat.find_spec hex; rw [h0] at this; exact this (mem_comp_self hfc)
  have hj' : Nat.find hex = (Nat.find hex - 1) + 1 := by omega
  set j := Nat.find hex - 1
  have hb : (F^[j] (x, f)).2 ∈ comp G f := not_not.1 (Nat.find_min hex (by omega))
  have hnot := Nat.find_spec hex
  set a := (F^[j] (x, f)).1
  set b := (F^[j] (x, f)).2
  have he : F^[Nat.find hex] (x, f) = (b, drawSucc G b a) := by
    rw [hj', Function.iterate_succ_apply']; rfl
  refine ⟨Nat.find hex, b, ?_, fun j hj => not_not.1 (Nat.find_min hex hj)⟩
  rw [he] at hnot ⊢
  have hab : G.graph.Adj a b := faceSucc_iter_adj hd j
  have hσ : G.graph.Adj b (drawSucc G b a) := (drawingRotation G).succ_adj hab.symm
  have hbc := not_core_of_mem_comp hb
  rcases adj_comp hb hσ with h1 | h1
  · exact absurd h1 hnot
  rcases att_pair hx h hfc _ h1 with ht | ht
  · refine Or.inl ⟨by rw [ht], ?_⟩
    exact ⟨(ht ▸ hσ).symm, h.2.1, h.2.2.1, Or.inr ⟨hbc, by rw [att_eq hb]; exact hyf⟩⟩
  · refine Or.inr ⟨by rw [ht], ?_⟩
    exact ⟨(ht ▸ hσ).symm, hx, h.2.2.1.symm,
      Or.inr ⟨hbc, by rw [att_eq hb]; exact (mem_att_of_leads hx h hfc).1⟩⟩

end CoreRotAux

/-- **Face projection.** -/
theorem face_projection {x z : V} (hxz : CoreAdj G x z) :
    beta G x (rotSucc G x z) ∈ (drawingRotation G).face (beta G z x) := by
  set F := (drawingRotation G).faceSucc with hF
  have hx := hxz.1
  obtain ⟨hb, -, hf⟩ := rotSucc_spec hxz
  have hyz : rotSucc G x z ≠ z := rotSucc_ne hxz
  set b := last G x z
  set y := rotSucc G x z
  have hbl := leads_liveAdj hx hb
  -- the face `O` of `(b, x)`, which contains `beta z x = F (b, x)`
  have hO : ∀ {d}, d ∈ (drawingRotation G).face (b, x) → d ∈ (drawingRotation G).face (beta G z x) :=
    fun hd => face_trans (face_symm (d := (b, x)) hb.1.symm ⟨1, rfl⟩) hd
  -- Claims B, C at `x`: the face reaches `(x, f)`, then `(w₁, y)`
  obtain ⟨k₁, hk₁, -⟩ := reach_succ hx hbl
  have hxf : (x, σL G x b) ∈ (drawingRotation G).face (b, x) := ⟨k₁, hk₁⟩
  -- a live arrival at `x` other than `b` is excluded (Claim A)
  have noX : ∀ {v}, Leads G x y v → (v, x) ∈ (drawingRotation G).face (b, x) → False :=
    fun hv hm => hyz (leads_unique hx hv (arrival_live hx hbl (leads_liveAdj hx hv) hm ▸ hb))
  obtain ⟨k₂, w₁, hcase, -⟩ := reach_end hx hf
  have hmem₂ := face_trans hxf (iter_mem_face (x, σL G x b) k₂)
  obtain ⟨he₂, hw₁⟩ : F^[k₂] (x, σL G x b) = (w₁, y) ∧ Leads G y x w₁ := by
    rcases hcase with ⟨he, hv⟩ | h
    · exact absurd (he ▸ hmem₂) (fun hm => noX hv hm)
    · exact h
  rw [he₂] at hmem₂
  have hy : IsCore G y := hf.2.1
  have hw₁l := leads_liveAdj hy hw₁
  -- Claim E: the gap after `w₁` at `y` does not lead back to `x`
  have hE : ¬ Leads G y x (σL G y w₁) := by
    intro hf'
    obtain ⟨k₃, hk₃, hk₃d⟩ := reach_succ hy hw₁l
    obtain ⟨k₄, v, hcase', hk₄c⟩ := reach_end hy hf'
    have hmem₃ : F^[k₄] (y, σL G y w₁) ∈ (drawingRotation G).face (b, x) :=
      face_trans (face_trans hmem₂ ⟨k₃, hk₃⟩) (iter_mem_face _ k₄)
    rcases hcase' with ⟨he, hv⟩ | ⟨he, hv⟩
    · have hvw := arrival_live hy hw₁l (leads_liveAdj hy hv)
        (face_trans ⟨k₃, hk₃⟩ (he ▸ iter_mem_face (y, σL G y w₁) k₄))
      rw [hvw] at he
      have hper : Function.IsPeriodicPt F (k₄ + k₃) (w₁, y) := by
        show F^[k₄ + k₃] (w₁, y) = (w₁, y)
        rw [Function.iterate_add_apply, hk₃, he]
      have hk₃0 : 0 < k₃ := by
        rcases Nat.eq_zero_or_pos k₃ with h0 | h0
        · rw [h0] at hk₃
          have := congrArg Prod.snd hk₃
          simp only [Function.iterate_zero, id] at this
          exact absurd this (liveGraph_le (σL_adj hw₁l)).ne
        · exact h0
      obtain ⟨s, hs⟩ := face_symm (d := (b, x)) hb.1.symm hmem₂
      replace hs : F^[s] (w₁, y) = (b, x) := hs
      rw [← hper.iterate_mod_apply] at hs
      have hlt : s % (k₄ + k₃) < k₄ + k₃ := Nat.mod_lt _ (by omega)
      have hx2 := congrArg Prod.snd hs
      by_cases h3 : s % (k₄ + k₃) < k₃
      · rcases hk₃d _ h3 with h | ⟨h, -⟩
        · exact hf.2.2.1 (hx2 ▸ h).symm
        · exact h (hx2 ▸ hx)
      · have e : s % (k₄ + k₃) = (s % (k₄ + k₃) - k₃) + k₃ := by omega
        rw [e, Function.iterate_add_apply, hk₃] at hx2
        exact not_core_of_mem_comp (hx2 ▸ hk₄c _ (by omega)) hx
    · exact noX hv (he ▸ hmem₃)
  have hlast : w₁ = last G y x := last_unique ⟨hy, w₁, hw₁⟩ hw₁ hE
  apply hO
  refine face_trans hmem₂ ⟨1, ?_⟩
  show (y, drawSucc G y w₁) = (y, drawSucc G y (last G y x))
  rw [hlast]

namespace CoreRotAux

variable (G) in
open Classical in
/-- The successor of `coreRot`. -/
def coreSucc (x y : {v : V // IsCore G v}) : {v : V // IsCore G v} :=
  if h : CoreAdj G x.1 y.1 then ⟨rotSucc G x.1 y.1, (rotSucc_spec h).2.2.2.1⟩ else y

theorem coreSucc_val {x y : {v : V // IsCore G v}} (h : CoreAdj G x.1 y.1) :
    (coreSucc G x y).1 = rotSucc G x.1 y.1 := by
  unfold coreSucc; rw [dif_pos h]

theorem coreSucc_iter_val {x y : {v : V // IsCore G v}} (h : CoreAdj G x.1 y.1) (k : ℕ) :
    ((coreSucc G x)^[k] y).1 = (rotSucc G x.1)^[k] y.1 := by
  have : ∀ k, CoreAdj G x.1 ((coreSucc G x)^[k] y).1 ∧
      ((coreSucc G x)^[k] y).1 = (rotSucc G x.1)^[k] y.1 := by
    intro k
    induction k with
    | zero => exact ⟨h, rfl⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', coreSucc_val ih.1, ih.2]
      exact ⟨ih.2 ▸ coreAdj_rotSucc ih.1, rfl⟩
  exact (this k).2

theorem coreSucc_adj : ∀ ⦃v w : {v : V // IsCore G v}⦄, (coreGraph G).Adj v w →
    (coreGraph G).Adj v (coreSucc G v w) := by
  intro v w h
  show CoreAdj G v.1 (coreSucc G v w).1
  rw [coreSucc_val h]; exact coreAdj_rotSucc h

theorem coreSucc_injOn (v : {v : V // IsCore G v}) :
    Set.InjOn (coreSucc G v) ((coreGraph G).neighborSet v) := by
  intro w₁ h₁ w₂ h₂ he
  rw [SimpleGraph.mem_neighborSet] at h₁ h₂
  exact Subtype.ext (rotSucc_injOn h₁ h₂ (by rw [← coreSucc_val h₁, ← coreSucc_val h₂, he]))

theorem coreSucc_cycle : ∀ ⦃v w w' : {v : V // IsCore G v}⦄, (coreGraph G).Adj v w →
    (coreGraph G).Adj v w' → ∃ k : ℕ, (coreSucc G v)^[k] w = w' := by
  intro v w w' h h'
  obtain ⟨k, hk⟩ := rotSucc_cycle h h'
  exact ⟨k, Subtype.ext ((coreSucc_iter_val h k).trans hk)⟩

end CoreRotAux

variable (G)

open Classical in
/-- The rotation system of the core graph. -/
def coreRot : RotationSystem (coreGraph G) where
  succ x y := if h : CoreAdj G x.1 y.1 then ⟨rotSucc G x.1 y.1, (rotSucc_spec h).2.2.2.1⟩ else y
  succ_adj := CoreRotAux.coreSucc_adj
  succ_injOn := CoreRotAux.coreSucc_injOn
  cycle := CoreRotAux.coreSucc_cycle

variable {G}

namespace CoreRotAux

theorem live_shift (a : Pt 2) (x w : V) : Live G (G.shift a x) (G.shift a w) ↔ Live G x w := by
  constructor
  · rintro ⟨y, hy⟩
    rw [← CorrAux.shift_shift_neg G a y, leads_shift] at hy
    exact ⟨_, hy⟩
  · rintro ⟨y, hy⟩
    exact ⟨G.shift a y, (leads_shift a x y w).2 hy⟩

theorem liveAdj_shift (a : Pt 2) (x w : V) :
    (liveGraph G).Adj (G.shift a x) (G.shift a w) ↔ (liveGraph G).Adj x w := by
  show (G.graph.Adj _ _ ∧ (IsCore G _ → Live G _ _) ∧ (IsCore G _ → Live G _ _)) ↔
    (G.graph.Adj _ _ ∧ (IsCore G _ → Live G _ _) ∧ (IsCore G _ → Live G _ _))
  rw [G.shift_adj, isCore_shift, isCore_shift, live_shift, live_shift]

theorem drawSucc_iter_shift (a : Pt 2) (x w : V) (k : ℕ) :
    (drawSucc G (G.shift a x))^[k] (G.shift a w) = G.shift a ((drawSucc G x)^[k] w) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, drawSucc_shift]

open Classical in
theorem σL_shift (a : Pt 2) (x w : V) : σL G (G.shift a x) (G.shift a w) = G.shift a (σL G x w) := by
  have hiff : ∀ k, (liveGraph G).Adj (G.shift a x) ((drawSucc G (G.shift a x))^[k] (G.shift a w)) ↔
      (liveGraph G).Adj x ((drawSucc G x)^[k] w) := fun k => by
    rw [drawSucc_iter_shift, liveAdj_shift]
  by_cases h : ∃ k, 0 < k ∧ (liveGraph G).Adj x ((drawSucc G x)^[k] w)
  · obtain ⟨m, hm, hadj, hmin, heq⟩ :=
      RotationSystem.DeleteAux.restrictSucc_spec' (drawingRotation G) h
    have heq' : σL G x w = (drawSucc G x)^[m] w := heq
    rw [heq', ← drawSucc_iter_shift]
    exact RotationSystem.DeleteAux.restrictSucc_eq_of (drawingRotation G) hm ((hiff m).2 hadj)
      fun j hj hjm hadj' => hmin j hj hjm ((hiff j).1 hadj')
  · have h' : ¬ ∃ k, 0 < k ∧
        (liveGraph G).Adj (G.shift a x) ((drawSucc G (G.shift a x))^[k] (G.shift a w)) := by
      rintro ⟨k, hk, hk'⟩; exact h ⟨k, hk, (hiff k).1 hk'⟩
    show (drawingRotation G).restrictSucc (liveGraph G) _ _ =
      G.shift a ((drawingRotation G).restrictSucc (liveGraph G) x w)
    rw [RotationSystem.restrictSucc, RotationSystem.restrictSucc]
    split_ifs with h1 h2 h2
    · exact absurd h1 h'
    · exact absurd h1 h'
    · exact absurd h2 h
    · rfl

/-- `coreRot_shift` under the hypothesis `CoreAdj G x y` (without it the statement fails). -/
theorem coreRot_shift_of_adj (a : Pt 2) {x y : V} (hxy : CoreAdj G x y) :
    rotSucc G (G.shift a x) (G.shift a y) = G.shift a (rotSucc G x y) := by
  obtain ⟨hl, hl', hr⟩ := rotSucc_spec hxy
  have hx' : IsCore G (G.shift a x) := (isCore_shift a x).2 hxy.1
  have hxy' : CoreAdj G (G.shift a x) (G.shift a y) :=
    ⟨hx', G.shift a (last G x y), (leads_shift a x y _).2 hl⟩
  have hlast : G.shift a (last G x y) = last G (G.shift a x) (G.shift a y) :=
    last_unique hxy' ((leads_shift a x y _).2 hl) (by rw [σL_shift, leads_shift]; exact hl')
  obtain ⟨-, -, hr'⟩ := rotSucc_spec hxy'
  rw [← hlast, σL_shift] at hr'
  exact leads_unique hx' hr' ((leads_shift a x _ _).2 hr)

theorem coreRot_succ_val {x y : {v : V // IsCore G v}} (h : CoreAdj G x.1 y.1) :
    ((coreRot G).succ x y).1 = rotSucc G x.1 y.1 :=
  coreSucc_val h

/-- `beta` is injective on the darts of the core. -/
theorem beta_inj {x z x' z' : V} (h : CoreAdj G x z) (h' : CoreAdj G x' z')
    (he : beta G z x = beta G z' x') : x = x' ∧ z = z' := by
  have hx : x = x' := congrArg Prod.fst he
  subst hx
  have h2 : drawSucc G x (last G x z) = drawSucc G x (last G x z') := congrArg Prod.snd he
  have hl := (drawingRotation G).succ_injOn x (rotSucc_spec h).1.1 (rotSucc_spec h').1.1 h2
  exact ⟨rfl, leads_unique h.1 (rotSucc_spec h).1 (hl ▸ (rotSucc_spec h').1)⟩

/-- The darts of a face of the core lie over one face of `G`. -/
theorem beta_iter_mem {u v : {v : V // IsCore G v}} (huv : CoreAdj G u.1 v.1) (k : ℕ) :
    beta G ((coreRot G).faceSucc^[k] (u, v)).1.1 ((coreRot G).faceSucc^[k] (u, v)).2.1 ∈
      (drawingRotation G).face (beta G u.1 v.1) := by
  have : ∀ k, CoreAdj G ((coreRot G).faceSucc^[k] (u, v)).2.1 ((coreRot G).faceSucc^[k] (u, v)).1.1 ∧
      beta G ((coreRot G).faceSucc^[k] (u, v)).1.1 ((coreRot G).faceSucc^[k] (u, v)).2.1 ∈
        (drawingRotation G).face (beta G u.1 v.1) := by
    intro k
    induction k with
    | zero => exact ⟨coreAdj_symm huv, ⟨0, rfl⟩⟩
    | succ k ih =>
      obtain ⟨hadj, hmem⟩ := ih
      rw [Function.iterate_succ_apply']
      set d := (coreRot G).faceSucc^[k] (u, v)
      have hv : ((coreRot G).succ d.2 d.1).1 = rotSucc G d.2.1 d.1.1 := coreRot_succ_val hadj
      refine ⟨?_, ?_⟩
      · show CoreAdj G ((coreRot G).succ d.2 d.1).1 d.2.1
        rw [hv]; exact coreAdj_symm (coreAdj_rotSucc hadj)
      · show beta G d.2.1 ((coreRot G).succ d.2 d.1).1 ∈ _
        rw [hv]; exact face_trans hmem (face_projection hadj)
  exact (this k).2

end CoreRotAux

theorem coreRot_shift (a : Pt 2) (x y : V) (hxy : CoreAdj G x y) :
    rotSucc G (G.shift a x) (G.shift a y) = G.shift a (rotSucc G x y) :=
  CoreRotAux.coreRot_shift_of_adj a hxy

theorem coreRot_faceLength : ∃ ℓ : ℕ, (coreRot G).FaceLengthLE ℓ := by
  classical
  obtain ⟨ℓ, hℓ⟩ := drawingRotation_faceLength G
  refine ⟨ℓ, fun u v huv => ?_⟩
  set F' := (coreRot G).faceSucc with hF'
  have huv' : CoreAdj G u.1 v.1 := huv
  have hβadj : G.graph.Adj (beta G u.1 v.1).1 (beta G u.1 v.1).2 :=
    (drawingRotation G).succ_adj (rotSucc_spec (coreAdj_symm huv')).1.1
  obtain ⟨n, hn, hnℓ, hper⟩ := hℓ hβadj
  have hperP : Function.IsPeriodicPt (drawingRotation G).faceSucc n (beta G u.1 v.1) := hper
  have hidx : ∀ i, ∃ s, s < n ∧ (drawingRotation G).faceSucc^[s] (beta G u.1 v.1) =
      beta G (F'^[i] (u, v)).1.1 (F'^[i] (u, v)).2.1 := by
    intro i
    obtain ⟨s, hs⟩ := beta_iter_mem huv' i
    exact ⟨s % n, Nat.mod_lt _ hn, (hperP.iterate_mod_apply s).trans hs⟩
  choose φ hφn hφ using hidx
  have hadj : ∀ k, (coreGraph G).Adj (F'^[k] (u, v)).1 (F'^[k] (u, v)).2 := fun k =>
    (Set.MapsTo.iterate (RotationSystem.FaceAux.faceSucc_mapsTo (coreRot G)) k) huv
  have key : ∀ i j, i < j → j ≤ n → φ i = φ j →
      ∃ k, 0 < k ∧ k ≤ ℓ ∧ F'^[k] (u, v) = (u, v) := by
    intro i j hij hjn he
    have hβ := (hφ i).symm.trans (he ▸ hφ j)
    obtain ⟨h1, h2⟩ := beta_inj (coreAdj_symm (hadj i)) (coreAdj_symm (hadj j)) hβ
    have hd : F'^[i] (u, v) = F'^[j] (u, v) := Prod.ext (Subtype.ext h2) (Subtype.ext h1)
    refine ⟨j - i, by omega, by omega, ?_⟩
    refine Set.InjOn.iterate (RotationSystem.FaceAux.faceSucc_injOn (coreRot G))
      (RotationSystem.FaceAux.faceSucc_mapsTo (coreRot G)) i (hadj (j - i)) huv ?_
    rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hij.le]; exact hd.symm
  obtain ⟨i, hi, j, hj, hij, hφij⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (n + 1)) (t := Finset.range n) (by simp) (f := φ)
    (fun i _ => Finset.mem_range.2 (hφn i))
  rw [Finset.mem_range] at hi hj
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i j h (by omega) hφij
  · exact key j i h (by omega) hφij.symm

namespace CoreRotAux

/-! ### Genus 0: the order of the intervals at a core vertex -/

/-- From a neighbour leading to `y`, `σL` runs inside the interval of `y` up to its last element. -/
theorem seg {x y w : V} (hxy : CoreAdj G x y) (hw : Leads G x y w) :
    ∃ c, (σL G x)^[c] w = last G x y ∧ ∀ i ≤ c, Leads G x y ((σL G x)^[i] w) := by
  classical
  have hx := hxy.1
  obtain ⟨y', ⟨-, w', hw'⟩, hy'⟩ := exists_other_coreAdj hxy
  obtain ⟨k, hk⟩ := σL_cycle (leads_liveAdj hx hw) (leads_liveAdj hx hw')
  have hex : ∃ n, ¬ Leads G x y ((σL G x)^[n] w) :=
    ⟨k, fun h => hy' (leads_unique hx (hk ▸ hw') h)⟩
  have hn0 : Nat.find hex ≠ 0 := fun h => by
    have := Nat.find_spec hex; rw [h] at this; exact this hw
  refine ⟨Nat.find hex - 1, ?_, fun i hi => not_not.1 (Nat.find_min hex (by omega))⟩
  have h1 := not_not.1 (Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega))
  have h2 := Nat.find_spec hex
  rw [← Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hn0), Function.iterate_succ_apply'] at h2
  exact last_unique hxy h1 h2

/-- `σL` does not return to a neighbour while staying in its interval. -/
theorem iter_ne_self {x y w : V} (hxy : CoreAdj G x y) (hw : Leads G x y w) {i : ℕ} (hi : 0 < i)
    (hall : ∀ i' < i, Leads G x y ((σL G x)^[i'] w)) : (σL G x)^[i] w ≠ w := by
  intro he
  have hx := hxy.1
  obtain ⟨y', ⟨-, w', hw'⟩, hy'⟩ := exists_other_coreAdj hxy
  obtain ⟨k, hk⟩ := σL_cycle (leads_liveAdj hx hw) (leads_liveAdj hx hw')
  have hper : Function.IsPeriodicPt (σL G x) i w := he
  have := hall (k % i) (Nat.mod_lt _ hi)
  rw [hper.iterate_mod_apply, hk] at this
  exact hy' (leads_unique hx hw' this)

/-- Entering the interval of `rotSucc x y₀` after `last x y₀`, `σL` covers the whole interval. -/
theorem cover {x y₀ t : V} (h₀ : CoreAdj G x y₀) (ht : Leads G x (rotSucc G x y₀) t) :
    ∃ i, (σL G x)^[i] (σL G x (last G x y₀)) = t ∧
      ∀ i' ≤ i, Leads G x (rotSucc G x y₀) ((σL G x)^[i'] (σL G x (last G x y₀))) := by
  have hx := h₀.1
  obtain ⟨hl, -, he⟩ := rotSucc_spec h₀
  have hy := coreAdj_rotSucc h₀
  set e := σL G x (last G x y₀)
  set y := rotSucc G x y₀
  obtain ⟨a, ha, hae⟩ := seg hy he
  obtain ⟨c, hc, hct⟩ := seg hy ht
  have hinj := Set.InjOn.iterate (σL_injOn (G := G) x) (fun w hw => σL_adj hw)
  rcases le_or_gt c a with hca | hac
  · refine ⟨a - c, hinj c (σL_iter_adj (leads_liveAdj hx he) _) (leads_liveAdj hx ht) ?_,
      fun i' hi' => hae i' (by omega)⟩
    rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hca, ha, hc]
  · exfalso
    have h1 : (σL G x)^[c - a] t = e := hinj a (σL_iter_adj (leads_liveAdj hx ht) _)
      (leads_liveAdj hx he) (by rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hac.le, hc, ha])
    have h2 : σL G x ((σL G x)^[c - a - 1] t) = σL G x (last G x y₀) := by
      rw [← Function.iterate_succ_apply' (σL G x), show (c - a - 1).succ = c - a by omega]
      exact h1
    have h3 := σL_injOn x (σL_iter_adj (leads_liveAdj hx ht) _) (leads_liveAdj hx hl) h2
    have h4 := hct (c - a - 1) (by omega)
    rw [h3] at h4
    exact rotSucc_ne h₀ (leads_unique hx h4 hl)

/-- The successor induced on a subgraph `L` of the live graph is the first neighbour in `L` along
`σL`. -/
theorem rs_eq_iter {L : SimpleGraph V} (hL : L ≤ liveGraph G) {x : V} (n : ℕ) :
    ∀ {a : V}, (liveGraph G).Adj x a → 0 < n → L.Adj x ((σL G x)^[n] a) →
      (∀ i, 0 < i → i < n → ¬ L.Adj x ((σL G x)^[i] a)) →
      (drawingRotation G).restrictSucc L x a = (σL G x)^[n] a := by
  induction n with
  | zero => intro a _ hn; exact absurd hn (lt_irrefl 0)
  | succ n ih =>
    intro a ha _ hn hmin
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · exact RotationSystem.DeleteAux.restrictSucc_of_le (drawingRotation G) liveGraph_le hL
        (liveGraph_le ha) hn
    · have h1 : ¬ L.Adj x (σL G x a) := hmin 1 one_pos (by omega)
      rw [RotationSystem.DeleteAux.restrictSucc_of_not (drawingRotation G) liveGraph_le hL
        (liveGraph_le ha) hn h1]
      rw [Function.iterate_succ_apply] at hn ⊢
      exact ih (σL_adj ha) hpos hn fun i hi hin => by
        have := hmin (i + 1) (by omega) (by omega); rwa [Function.iterate_succ_apply] at this

theorem rotSucc_iter_coreAdj {x p : V} (hp : CoreAdj G x p) (j : ℕ) :
    CoreAdj G x ((rotSucc G x)^[j] p) := by
  induction j with
  | zero => exact hp
  | succ j ih => rw [Function.iterate_succ_apply']; exact coreAdj_rotSucc ih

/-- **The order of the lifted edges at a core vertex** is the rotation of the core. -/
theorem lift_order {H : SimpleGraph {v : V // IsCore G v}} (hH : H ≤ coreGraph G)
    {L : SimpleGraph V} (hL : L ≤ liveGraph G) (xc : {v : V // IsCore G v})
    (t : {v : V // IsCore G v} → V)
    (hA : ∀ w, L.Adj xc.1 w → ∃ y, H.Adj xc y ∧ w = t y)
    (ht : ∀ y, H.Adj xc y → Leads G xc.1 y.1 (t y) ∧ L.Adj xc.1 (t y))
    {p : {v : V // IsCore G v}} (hp : H.Adj xc p) :
    (drawingRotation G).restrictSucc L xc.1 (t p) = t ((coreRot G).restrictSucc H xc p) := by
  classical
  have hx : IsCore G xc.1 := xc.2
  have hAI : ∀ {y w : V}, Leads G xc.1 y w → L.Adj xc.1 w →
      ∃ hy : IsCore G y, H.Adj xc ⟨y, hy⟩ ∧ w = t ⟨y, hy⟩ := by
    intro y w hw hLw
    obtain ⟨y', hy', rfl⟩ := hA w hLw
    obtain rfl : y = y'.1 := leads_unique hx hw (ht y' hy').1
    exact ⟨y'.2, hy', rfl⟩
  obtain ⟨m, hm, hmadj, hmmin, hmeq⟩ := RotationSystem.DeleteAux.restrictSucc_spec' (coreRot G)
    (RotationSystem.RestrictAux.exists_next (coreRot G) hH hp)
  have hpc : CoreAdj G xc.1 p.1 := hH hp
  have hval : ∀ j, ((coreSucc G xc)^[j] p).1 = (rotSucc G xc.1)^[j] p.1 := coreSucc_iter_val hpc
  have hY := rotSucc_iter_coreAdj hpc
  have hgap : ∀ j, 0 < j → j < m → ∀ w, Leads G xc.1 ((rotSucc G xc.1)^[j] p.1) w →
      ¬ L.Adj xc.1 w := by
    intro j hj hjm w hw hLw
    obtain ⟨hy, hH', -⟩ := hAI hw hLw
    have e : (⟨(rotSucc G xc.1)^[j] p.1, hy⟩ : {v : V // IsCore G v}) = (coreSucc G xc)^[j] p :=
      Subtype.ext (hval j).symm
    exact hmmin j hj hjm (e ▸ hH')
  have h0 := ht p hp
  have claim : ∀ j, j + 1 ≤ m → ∃ n, 0 < n ∧
      (σL G xc.1)^[n] (t p) = σL G xc.1 (last G xc.1 ((rotSucc G xc.1)^[j] p.1)) ∧
      ∀ i, 0 < i → i < n → ¬ L.Adj xc.1 ((σL G xc.1)^[i] (t p)) := by
    intro j
    induction j with
    | zero =>
      intro _
      obtain ⟨c, hc, hcI⟩ := seg (hY 0) h0.1
      refine ⟨c + 1, by omega, by rw [Function.iterate_succ_apply', hc], fun i hi hic hLi => ?_⟩
      obtain ⟨hy, -, he⟩ := hAI (hcI i (by omega)) hLi
      exact iter_ne_self (hY 0) h0.1 hi (fun i' hi' => hcI i' (by omega)) he
    | succ j ih =>
      intro hjm
      obtain ⟨n, hn, hne, hmin⟩ := ih (by omega)
      have he : Leads G xc.1 ((rotSucc G xc.1)^[j + 1] p.1) ((σL G xc.1)^[n] (t p)) := by
        rw [hne, Function.iterate_succ_apply']; exact (rotSucc_spec (hY j)).2.2
      obtain ⟨c, hc, hcI⟩ := seg (hY (j + 1)) he
      refine ⟨c + n + 1, by omega, ?_, fun i hi hin hLi => ?_⟩
      · rw [Function.iterate_succ_apply', Function.iterate_add_apply, hc]
      · rcases lt_or_ge i n with h | h
        · exact hmin i hi h hLi
        · have e : (σL G xc.1)^[i] (t p) = (σL G xc.1)^[i - n] ((σL G xc.1)^[n] (t p)) := by
            rw [← Function.iterate_add_apply, Nat.sub_add_cancel h]
          rw [e] at hLi
          exact hgap (j + 1) (by omega) (by omega) _ (hcI (i - n) (by omega)) hLi
  obtain ⟨n, hn, hne, hmin⟩ := claim (m - 1) (by omega)
  obtain ⟨p', hp'def⟩ : ∃ p', p' = (coreSucc G xc)^[m] p := ⟨_, rfl⟩
  have hp' : H.Adj xc p' := by rw [hp'def]; exact hmadj
  have hm1 : rotSucc G xc.1 ((rotSucc G xc.1)^[m - 1] p.1) = p'.1 := by
    rw [hp'def, hval m, ← Function.iterate_succ_apply' (rotSucc G xc.1),
      show (m - 1).succ = m by omega]
  have htp' : Leads G xc.1 (rotSucc G xc.1 ((rotSucc G xc.1)^[m - 1] p.1)) (t p') := by
    rw [hm1]; exact (ht p' hp').1
  obtain ⟨i, hi, hiI⟩ := cover (hY (m - 1)) htp'
  have hexi : ∃ i, (σL G xc.1)^[i]
      (σL G xc.1 (last G xc.1 ((rotSucc G xc.1)^[m - 1] p.1))) = t p' := ⟨i, hi⟩
  have hfin : (drawingRotation G).restrictSucc L xc.1 (t p) =
      (σL G xc.1)^[Nat.find hexi + n] (t p) := by
    refine rs_eq_iter hL _ (leads_liveAdj hx h0.1) (by omega) ?_ ?_
    · rw [Function.iterate_add_apply, hne, Nat.find_spec hexi]; exact (ht p' hp').2
    · intro i' hi' hi'n hLi'
      rcases lt_or_ge i' n with h | h
      · exact hmin i' hi' h hLi'
      · have e : (σL G xc.1)^[i'] (t p) = (σL G xc.1)^[i' - n] ((σL G xc.1)^[n] (t p)) := by
          rw [← Function.iterate_add_apply, Nat.sub_add_cancel h]
        rw [e, hne] at hLi'
        have hlt : i' - n < Nat.find hexi := by omega
        have hle := Nat.find_min' hexi hi
        obtain ⟨hy, -, he⟩ := hAI (hiI (i' - n) (by omega)) hLi'
        exact Nat.find_min hexi hlt (he.trans (by congr 1; exact Subtype.ext hm1))
  rw [hfin, Function.iterate_add_apply, hne, Nat.find_spec hexi]
  exact congrArg t (hp'def.trans hmeq.symm)

/-! ### Genus 0: the lift of a finite subgraph of the core -/

theorem isCore_of_coreAdj {p q : V} (h : CoreAdj G p q) : IsCore G q := by
  obtain ⟨-, w, hw⟩ := h; exact hw.2.1

theorem mem_att_two {z p q r : V} (hp : p ∈ att G z) (hq : q ∈ att G z) (hpq : p ≠ q)
    (hr : r ∈ att G z) : r = p ∨ r = q := by
  by_contra hne
  push Not at hne
  have h3 : ({p, q, r} : Set V).ncard = 3 :=
    Set.ncard_eq_three.2 ⟨p, q, r, hpq, hne.1.symm, hne.2.symm, rfl⟩
  have hsub : ({p, q, r} : Set V) ⊆ att G z := by
    intro u hu
    rcases hu with rfl | rfl | rfl
    · exact hp
    · exact hq
    · exact hr
  have := Set.ncard_le_ncard hsub (att_finite z)
  have := att_ncard_le (G := G) z
  omega

theorem exists_lift {p q : V} (h : CoreAdj G p q) :
    ∃ P : G.graph.Walk p q, P.IsPath ∧
      ∀ z ∈ P.support, z = p ∨ z = q ∨ (¬ IsCore G z ∧ p ∈ att G z ∧ q ∈ att G z) := by
  classical
  obtain ⟨hp, w, hw⟩ := h
  obtain ⟨W, hW⟩ := leads_walk hp hw
  refine ⟨(SimpleGraph.Walk.cons hw.1 W).bypass, SimpleGraph.Walk.bypass_isPath _, fun z hz => ?_⟩
  have hz := SimpleGraph.Walk.support_bypass_subset_support _ hz
  rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
  rcases hz with hz | hz
  · exact Or.inl hz
  rcases hW z hz with hz' | ⟨hzc, hzw⟩
  · exact Or.inr (Or.inl hz')
  · have hwc : ¬ IsCore G w := fun h => by rw [comp_core h] at hzw; exact hzw
    have := mem_att_of_leads hp hw hwc
    rw [← att_eq hzw] at this
    exact Or.inr (Or.inr ⟨hzc, this⟩)

variable (G) in
open Classical in
/-- A path of `G` over the core edge `p q`. -/
def liftPath0 (p q : V) : G.graph.Walk p q :=
  if h : CoreAdj G p q then Classical.choose (exists_lift h) else (G.connected.preconnected p q).some

variable (G) in
open Classical in
/-- The lift of the core edge `p q`, chosen for the unordered pair. -/
def liftPath (p q : V) : G.graph.Walk p q :=
  if WellOrderingRel p q then liftPath0 G p q else (liftPath0 G q p).reverse

theorem liftPath0_spec {p q : V} (h : CoreAdj G p q) :
    (liftPath0 G p q).IsPath ∧ ∀ z ∈ (liftPath0 G p q).support,
      z = p ∨ z = q ∨ (¬ IsCore G z ∧ p ∈ att G z ∧ q ∈ att G z) := by
  unfold liftPath0; rw [dif_pos h]; exact Classical.choose_spec (exists_lift h)

theorem liftPath_spec {p q : V} (h : CoreAdj G p q) :
    (liftPath G p q).IsPath ∧ ∀ z ∈ (liftPath G p q).support,
      z = p ∨ z = q ∨ (¬ IsCore G z ∧ p ∈ att G z ∧ q ∈ att G z) := by
  unfold liftPath
  split_ifs
  · exact liftPath0_spec h
  · obtain ⟨h1, h2⟩ := liftPath0_spec (coreAdj_symm h)
    refine ⟨h1.reverse, fun z hz => ?_⟩
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz
    rcases h2 z hz with h | h | ⟨h3, h4, h5⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨h3, h5, h4⟩)

theorem liftPath_symm {p q : V} (hpq : p ≠ q) : liftPath G q p = (liftPath G p q).reverse := by
  unfold liftPath
  by_cases hr : WellOrderingRel p q
  · rw [if_pos hr, if_neg (asymm hr)]
  · have hr' : WellOrderingRel q p :=
      ((trichotomous_of WellOrderingRel p q).resolve_left hr).resolve_left hpq
    rw [if_neg hr, if_pos hr', SimpleGraph.Walk.reverse_reverse]

theorem liftPath_snd_leads {p q : V} (h : CoreAdj G p q) : Leads G p q (liftPath G p q).snd := by
  have hnil : ¬ (liftPath G p q).Nil := SimpleGraph.Walk.not_nil_of_ne (coreAdj_ne h)
  have hadj := (liftPath G p q).adj_snd hnil
  have hmem := (liftPath G p q).snd_mem_support_of_mem_edges (K33Aux.snd_mem_edges hnil)
  have hq := isCore_of_coreAdj h
  refine ⟨hadj, hq, (coreAdj_ne h).symm, ?_⟩
  rcases (liftPath_spec h).2 _ hmem with h1 | h1 | ⟨h1, -, h2⟩
  · exact absurd h1 hadj.ne.symm
  · exact Or.inl h1
  · exact Or.inr ⟨h1, h2⟩

variable (G) in
/-- The lift of a subgraph `H` of the core: the union of the lifted paths of its edges. -/
def liftGraph (H : SimpleGraph {v : V // IsCore G v}) : SimpleGraph V where
  Adj a b := ∃ p q : {v : V // IsCore G v}, H.Adj p q ∧ s(a, b) ∈ (liftPath G p.1 q.1).edges
  symm := ⟨fun _ _ ⟨p, q, h, he⟩ => ⟨p, q, h, by rw [Sym2.eq_swap]; exact he⟩⟩
  loopless := ⟨fun a ⟨p, q, _, he⟩ =>
    G.graph.loopless.irrefl a ((liftPath G p.1 q.1).adj_of_mem_edges he)⟩

variable {H : SimpleGraph {v : V // IsCore G v}}

theorem liftGraph_le : liftGraph G H ≤ G.graph := fun _ _ ⟨p, q, _, he⟩ =>
  (liftPath G p.1 q.1).adj_of_mem_edges he

theorem liftGraph_finite (hfin : H.edgeSet.Finite) : (liftGraph G H).edgeSet.Finite := by
  refine ((RotationSystem.FaceAux.darts_finite hfin).biUnion
    fun d _ => (liftPath G d.1.1 d.2.1).edges.finite_toSet).subset ?_
  intro e he
  induction e using Sym2.ind with
  | h a b =>
    obtain ⟨p, q, hpq, hab⟩ := (SimpleGraph.mem_edgeSet _).1 he
    exact Set.mem_biUnion (x := (p, q)) hpq hab

theorem liftGraph_adj_of_mem {p q : {v : V // IsCore G v}} (hpq : H.Adj p q) {a b : V}
    (h : s(a, b) ∈ (liftPath G p.1 q.1).edges) : (liftGraph G H).Adj a b := ⟨p, q, hpq, h⟩

/-- A lifted edge at a core vertex is the first edge of the lift of an edge of `H` there. -/
theorem lift_adj_core (hH : H ≤ coreGraph G) (xc : {v : V // IsCore G v}) {w : V}
    (h : (liftGraph G H).Adj xc.1 w) : ∃ y, H.Adj xc y ∧ w = (liftPath G xc.1 y.1).snd := by
  obtain ⟨p, q, hpq, he⟩ := h
  have hpq' : CoreAdj G p.1 q.1 := hH hpq
  have hne : p.1 ≠ q.1 := coreAdj_ne hpq'
  have hmem := (liftPath G p.1 q.1).fst_mem_support_of_mem_edges he
  rcases (liftPath_spec hpq').2 _ hmem with h1 | h1 | ⟨h1, -⟩
  · obtain rfl : xc = p := Subtype.ext h1
    exact ⟨q, hpq, K33Aux.eq_snd_of_mem_edges (liftPath_spec hpq').1 he⟩
  · obtain rfl : xc = q := Subtype.ext h1
    rw [liftPath_symm hne.symm, SimpleGraph.Walk.edges_reverse, List.mem_reverse] at he
    exact ⟨p, hpq.symm, K33Aux.eq_snd_of_mem_edges (liftPath_spec (coreAdj_symm hpq')).1 he⟩
  · exact absurd xc.2 h1

theorem liftGraph_le_live (hH : H ≤ coreGraph G) : liftGraph G H ≤ liveGraph G := by
  intro a b hab
  refine ⟨liftGraph_le hab, fun ha => ?_, fun hb => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := lift_adj_core hH ⟨a, ha⟩ hab
    exact ⟨y.1, liftPath_snd_leads (hH hy)⟩
  · obtain ⟨y, hy, rfl⟩ := lift_adj_core hH ⟨b, hb⟩ hab.symm
    exact ⟨y.1, liftPath_snd_leads (hH hy)⟩

/-- The lifted edges at an inner vertex of a lifted path are edges of that path. -/
theorem lift_internal (hH : H ≤ coreGraph G) {p q : {v : V // IsCore G v}} (hpq : H.Adj p q)
    {z : V} (hz : z ∈ (liftPath G p.1 q.1).support) (hzp : z ≠ p.1) (hzq : z ≠ q.1) {w : V}
    (hzw : (liftGraph G H).Adj z w) : s(z, w) ∈ (liftPath G p.1 q.1).edges := by
  have hpq' := hH hpq
  have hne : p.1 ≠ q.1 := coreAdj_ne hpq'
  rcases (liftPath_spec hpq').2 z hz with h | h | ⟨hzc, hpa, hqa⟩
  · exact absurd h hzp
  · exact absurd h hzq
  obtain ⟨p', q', hpq'', he⟩ := hzw
  have hne' : p'.1 ≠ q'.1 := coreAdj_ne (hH hpq'')
  rcases (liftPath_spec (hH hpq'')).2 z ((liftPath G _ _).fst_mem_support_of_mem_edges he) with
    h | h | ⟨-, hpa', hqa'⟩
  · exact absurd (h ▸ p'.2) hzc
  · exact absurd (h ▸ q'.2) hzc
  rcases mem_att_two hpa hqa hne hpa' with h1 | h1 <;>
    rcases mem_att_two hpa hqa hne hqa' with h2 | h2
  · exact absurd (h1.trans h2.symm) hne'
  · obtain rfl : p' = p := Subtype.ext h1
    obtain rfl : q' = q := Subtype.ext h2
    exact he
  · obtain rfl : p' = q := Subtype.ext h1
    obtain rfl : q' = p := Subtype.ext h2
    rwa [liftPath_symm hne, SimpleGraph.Walk.edges_reverse, List.mem_reverse] at he
  · exact absurd (h1.trans h2.symm) hne'

theorem reach_of_walk {K : SimpleGraph V} {a c : V} (W : G.graph.Walk a c)
    (hW : ∀ x y, s(x, y) ∈ W.edges → K.Adj x y) : K.Reachable a c := by
  induction W with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons a b c h W ih =>
    refine (SimpleGraph.Adj.reachable (hW a b ?_)).trans (ih fun x y hxy => hW x y ?_)
    · rw [SimpleGraph.Walk.edges_cons]; exact List.mem_cons_self
    · rw [SimpleGraph.Walk.edges_cons]; exact List.mem_cons_of_mem _ hxy

/-- The first lifted edge of `u v` lies on no other lifted path. -/
theorem lift_edge_ne (hH : H ≤ coreGraph G) {u v p q : {v : V // IsCore G v}} (huv : H.Adj u v)
    (hpq : H.Adj p q) (hne : s(p, q) ≠ s(u, v)) :
    s(u.1, (liftPath G u.1 v.1).snd) ∉ (liftPath G p.1 q.1).edges := by
  intro he
  have hpq' := hH hpq
  have hpqne : p.1 ≠ q.1 := coreAdj_ne hpq'
  have huvne : u.1 ≠ v.1 := coreAdj_ne (hH huv)
  have hb := (liftPath G p.1 q.1).snd_mem_support_of_mem_edges he
  have hu : u.1 = p.1 ∨ u.1 = q.1 := by
    rcases (liftPath_spec hpq').2 _ ((liftPath G _ _).fst_mem_support_of_mem_edges he) with
      h | h | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd u.2 h
  have hv : v.1 = p.1 ∨ v.1 = q.1 := by
    rcases (liftPath_snd_leads (hH huv)).2.2.2 with h | ⟨hbc, hva⟩
    · rcases (liftPath_spec hpq').2 _ hb with h' | h' | ⟨h', -⟩
      · exact Or.inl (h.symm.trans h')
      · exact Or.inr (h.symm.trans h')
      · rw [h] at h'; exact absurd v.2 h'
    · rcases (liftPath_spec hpq').2 _ hb with h' | h' | ⟨-, hpa, hqa⟩
      · exact absurd (h' ▸ p.2) hbc
      · exact absurd (h' ▸ q.2) hbc
      · exact mem_att_two hpa hqa hpqne hva
  apply hne
  rcases hu with hu | hu <;> rcases hv with hv | hv
  · exact absurd (hu.trans hv.symm) huvne
  · rw [Subtype.ext hu, Subtype.ext hv]
  · rw [Subtype.ext hu, Subtype.ext hv, Sym2.eq_swap]
  · exact absurd (hu.trans hv.symm) huvne

/-- An edge of `H` on a cycle lifts to an edge of the lift on a cycle. -/
theorem lift_reach (hH : H ≤ coreGraph G) {u v : {v : V // IsCore G v}} (huv : H.Adj u v)
    (hreach : (H.deleteEdges {s(u, v)}).Reachable u v) :
    ((liftGraph G H).deleteEdges {s(u.1, (liftPath G u.1 v.1).snd)}).Reachable u.1
      (liftPath G u.1 v.1).snd := by
  set b := (liftPath G u.1 v.1).snd
  have hedge : ∀ {p q : {v : V // IsCore G v}}, H.Adj p q → s(p, q) ≠ s(u, v) →
      ((liftGraph G H).deleteEdges {s(u.1, b)}).Reachable p.1 q.1 := by
    intro p q hpq hne
    refine reach_of_walk (liftPath G p.1 q.1) fun x y hxy => ?_
    rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
    exact ⟨liftGraph_adj_of_mem hpq hxy, fun h => lift_edge_ne hH huv hpq hne (h ▸ hxy)⟩
  have hwalk : ∀ {a c : {v : V // IsCore G v}} (W : (H.deleteEdges {s(u, v)}).Walk a c),
      ((liftGraph G H).deleteEdges {s(u.1, b)}).Reachable a.1 c.1 := by
    intro a c W
    induction W with
    | nil => exact SimpleGraph.Reachable.refl _
    | cons h W ih =>
      rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at h
      exact (hedge h.1 h.2).trans ih
  have h1 := hreach.elim fun W => hwalk W
  have hnil : ¬ (liftPath G u.1 v.1).Nil := SimpleGraph.Walk.not_nil_of_ne (coreAdj_ne (hH huv))
  have heq := (liftPath G u.1 v.1).cons_tail_eq hnil
  have hpath := (liftPath_spec (hH huv)).1
  rw [← heq, SimpleGraph.Walk.cons_isPath_iff] at hpath
  have h2 : ((liftGraph G H).deleteEdges {s(u.1, b)}).Reachable b v.1 := by
    refine reach_of_walk (liftPath G u.1 v.1).tail fun x y hxy => ?_
    rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
    refine ⟨liftGraph_adj_of_mem huv ?_, fun h => hpath.2 ?_⟩
    · rw [← heq, SimpleGraph.Walk.edges_cons]; exact List.mem_cons_of_mem _ hxy
    · exact (liftPath G u.1 v.1).tail.fst_mem_support_of_mem_edges (h ▸ hxy)
  exact h1.trans h2.symm

theorem liftPath_not_nil (hH : H ≤ coreGraph G) {p q : {v : V // IsCore G v}} (hpq : H.Adj p q) :
    ¬ (liftPath G p.1 q.1).Nil :=
  SimpleGraph.Walk.not_nil_of_ne (coreAdj_ne (hH hpq))

/-- At a core vertex, the lift turns as the core rotation restricted to `H` (`lift_order`). -/
theorem lift_turn (hH : H ≤ coreGraph G) {q p : {v : V // IsCore G v}} (hqp : H.Adj q p) :
    (drawingRotation G).restrictSucc (liftGraph G H) q.1 (liftPath G q.1 p.1).snd =
      (liftPath G q.1 ((coreRot G).restrictSucc H q p).1).snd :=
  lift_order hH (liftGraph_le_live hH) q (fun y => (liftPath G q.1 y.1).snd)
    (fun _ hw => lift_adj_core hH q hw)
    (fun _ hy => ⟨liftPath_snd_leads (hH hy),
      liftGraph_adj_of_mem hy (K33Aux.snd_mem_edges (liftPath_not_nil hH hy))⟩) hqp

/-- **The lifted face walk follows the face walk of the core.** -/
theorem lift_step (hH : H ≤ coreGraph G) {d : {v : V // IsCore G v} × {v : V // IsCore G v}}
    (hd : H.Adj d.1 d.2) :
    ∃ M, 0 < M ∧ (RotationSystem.DeleteAux.fs (drawingRotation G) (liftGraph G H))^[M]
        (d.1.1, (liftPath G d.1.1 d.2.1).snd) =
      ((RotationSystem.DeleteAux.fs (coreRot G) H d).1.1,
        (liftPath G (RotationSystem.DeleteAux.fs (coreRot G) H d).1.1
          (RotationSystem.DeleteAux.fs (coreRot G) H d).2.1).snd) := by
  have hpath := (liftPath_spec (hH hd)).1
  have hnil := liftPath_not_nil hH hd
  have hne : d.1.1 ≠ d.2.1 := coreAdj_ne (hH hd)
  obtain ⟨⟨z, hz, hfol⟩, -⟩ := K33Aux.follow_path (drawingRotation G) liftGraph_le
    (liftPath G d.1.1 d.2.1) hpath hnil
    (fun e he => by
      induction e using Sym2.ind with
      | h a b => exact liftGraph_adj_of_mem hd he)
    (fun z hz hz1 hz2 w hzw => lift_internal hH hd hz hz1 hz2 hzw)
  have hz' : z = (liftPath G d.2.1 d.1.1).snd := by
    rw [liftPath_symm hne, SimpleGraph.Walk.snd_reverse]
    exact K33Aux.eq_penultimate_of_mem_edges hpath (by rw [Sym2.eq_swap]; exact hz)
  refine ⟨_, SimpleGraph.Walk.not_nil_iff_lt_length.1 hnil, ?_⟩
  rw [hfol, hz', lift_turn hH hd.symm]
  rfl

end CoreRotAux

theorem coreRot_separatesCycles : (coreRot G).SeparatesCycles := by
  intro H hH hfin u v huv hreach k hk
  set L := CoreRotAux.liftGraph G H
  set fsL := RotationSystem.DeleteAux.fs (drawingRotation G) L
  set fsH := RotationSystem.DeleteAux.fs (coreRot G) H
  have hLG : L ≤ G.graph := CoreRotAux.liftGraph_le
  have hmaps := RotationSystem.DeleteAux.fs_mapsTo (coreRot G) hH
  have iter : ∀ j, ∃ M, fsL^[M] (u.1, (CoreRotAux.liftPath G u.1 v.1).snd) =
      ((fsH^[j] (u, v)).1.1,
        (CoreRotAux.liftPath G (fsH^[j] (u, v)).1.1 (fsH^[j] (u, v)).2.1).snd) := by
    intro j
    induction j with
    | zero => exact ⟨0, rfl⟩
    | succ j ih =>
      obtain ⟨M, hM⟩ := ih
      obtain ⟨M', -, hM'⟩ := CoreRotAux.lift_step hH
        ((hmaps.iterate j) (show (u, v) ∈ RotationSystem.FaceAux.darts H from huv))
      refine ⟨M' + M, ?_⟩
      rw [Function.iterate_add_apply, hM, hM', Function.iterate_succ_apply']
  obtain ⟨M, hM⟩ := iter k
  have hk' : fsH^[k] (u, v) = (v, u) := hk
  rw [hk'] at hM
  obtain ⟨M', hM'0, hM'⟩ := CoreRotAux.lift_step hH (d := (v, u)) huv.symm
  set b := (CoreRotAux.liftPath G u.1 v.1).snd
  have huL : L.Adj u.1 b := CoreRotAux.liftGraph_adj_of_mem huv
    (K33Aux.snd_mem_edges (CoreRotAux.liftPath_not_nil hH huv))
  have hlast : fsL (b, u.1) = fsL^[M' + M] (u.1, b) := by
    rw [Function.iterate_add_apply, hM, hM']
    show (u.1, (drawingRotation G).restrictSucc L u.1 b) = _
    rw [CoreRotAux.lift_turn hH huv]
    rfl
  rw [show M' + M = (M' + M - 1) + 1 by omega, Function.iterate_succ_apply'] at hlast
  have hdarts := RotationSystem.DeleteAux.fs_mapsTo (drawingRotation G) hLG
  have := RotationSystem.DeleteAux.fs_injOn (drawingRotation G) hLG
    ((hdarts.iterate (M' + M - 1)) (show (u.1, b) ∈ RotationSystem.FaceAux.darts L from huL))
    (show (b, u.1) ∈ RotationSystem.FaceAux.darts L from huL.symm) hlast.symm
  exact drawingRotation_separatesCycles G L hLG (CoreRotAux.liftGraph_finite hfin) huL
    (CoreRotAux.lift_reach hH huv hreach) (M' + M - 1) this

end StationaryHarmonic.Lattice.PlanarPeriodic.CoreAux
