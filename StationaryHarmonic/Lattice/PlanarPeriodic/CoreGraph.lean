import StationaryHarmonic.Lattice.PlanarPeriodic.CoreBasic

/-!
# The 3-connected core: the core graph

A neighbour `w` of a core vertex `x` *leads* to the core vertex `y ≠ x` if `w = y`, or `w` is not in
the core and `y` is an attachment of its component. Two core vertices are adjacent in the core
graph `G'` if a neighbour of one leads to the other. `G'` is locally finite, connected, infinite
and 3-connected (by `core_reach` and the compression of a walk to its core vertices).
-/

noncomputable section

open Finset

namespace StationaryHarmonic.Lattice.PlanarPeriodic.CoreAux

open CorrAux

variable {V : Type} (G : PeriodicPlaneGraph V)

/-- The neighbour `w` of `x` leads to the core vertex `y ≠ x`. -/
def Leads (x y w : V) : Prop :=
  G.graph.Adj x w ∧ IsCore G y ∧ y ≠ x ∧ (w = y ∨ (¬ IsCore G w ∧ y ∈ att G w))

/-- The neighbour `w` of `x` is live: it leads to a core vertex. -/
def Live (x w : V) : Prop := ∃ y, Leads G x y w

/-- Adjacency in the core graph. -/
def CoreAdj (x y : V) : Prop := IsCore G x ∧ ∃ w, Leads G x y w

variable {G}

theorem att_of_adj {x w : V} (hx : IsCore G x) (hw : ¬ IsCore G w) (h : G.graph.Adj x w) :
    x ∈ att G w := ⟨hx, w, mem_comp_self hw, h.symm⟩

theorem coreAdj_symm {x y : V} (h : CoreAdj G x y) : CoreAdj G y x := by
  obtain ⟨hx, w, hxw, hy, hyx, hw⟩ := h
  refine ⟨hy, ?_⟩
  rcases hw with rfl | ⟨hw, -, v, hv, hvy⟩
  · exact ⟨x, hxw.symm, hx, hyx.symm, Or.inl rfl⟩
  · refine ⟨v, hvy.symm, hx, hyx.symm, Or.inr ⟨not_core_of_mem_comp hv, ?_⟩⟩
    rw [att_eq hv]; exact att_of_adj hx hw hxw

theorem coreAdj_ne {x y : V} (h : CoreAdj G x y) : x ≠ y := by
  obtain ⟨-, w, -, -, hyx, -⟩ := h
  exact hyx.symm

/-- A neighbour of a core vertex leads to at most one core vertex. -/
theorem leads_unique {x y y' w : V} (hx : IsCore G x) (h : Leads G x y w) (h' : Leads G x y' w) :
    y = y' := by
  classical
  obtain ⟨hxw, hy, hyx, hw⟩ := h
  obtain ⟨-, hy', hyx', hw'⟩ := h'
  rcases hw with rfl | ⟨hwc, hya⟩
  · rcases hw' with rfl | ⟨hwc', -⟩
    · rfl
    · exact absurd hy hwc'
  · rcases hw' with rfl | ⟨-, hya'⟩
    · exact absurd hy' hwc
    · by_contra hne
      obtain ⟨S, C, hP, hwC, hS⟩ := noncore_piece hwc
      have hsub := att_sub hP hwC hS
      have hxa := att_of_adj hx hwc hxw
      have : ({x, y, y'} : Finset V) ⊆ S := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact hsub hxa
        · exact hsub hya
        · exact hsub hya'
      have h3 : ({x, y, y'} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hne]
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hyx.symm, hyx'.symm⟩
      have := (Finset.card_le_card this).trans hP.card_le
      omega

theorem leads_shift (a : Pt 2) (x y w : V) :
    Leads G (G.shift a x) (G.shift a y) (G.shift a w) ↔ Leads G x y w := by
  simp only [Leads, G.shift_adj, isCore_shift, (shift_injective a).ne_iff,
    (shift_injective a).eq_iff, att_shift, (shift_injective a).mem_set_image]

/-- A neighbour leading to `y` is joined to `y` through its component, avoiding `x`. -/
theorem leads_walk {x y w : V} (_hx : IsCore G x) (h : Leads G x y w) :
    ∃ p : G.graph.Walk w y, ∀ z ∈ p.support, z = y ∨ (¬ IsCore G z ∧ z ∈ comp G w) := by
  classical
  obtain ⟨-, -, -, hw⟩ := h
  rcases hw with rfl | ⟨-, -, v, ⟨p, hp⟩, hvy⟩
  · refine ⟨SimpleGraph.Walk.nil, fun z hz => Or.inl ?_⟩
    rwa [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
  · refine ⟨p.concat hvy, fun z hz => ?_⟩
    rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hz
    rcases hz with hz | hz
    · exact Or.inr ⟨hp z hz, p.takeUntil z hz, fun u hu =>
        hp u (p.support_takeUntil_subset_support hz hu)⟩
    · exact Or.inl hz

theorem coreAdj_shift (a : Pt 2) (x y : V) :
    CoreAdj G (G.shift a x) (G.shift a y) ↔ CoreAdj G x y := by
  constructor
  · rintro ⟨hx, w, hw⟩
    refine ⟨(isCore_shift a x).1 hx, G.shift (-a) w, ?_⟩
    rw [← leads_shift a, shift_shift_neg]; exact hw
  · rintro ⟨hx, w, hw⟩
    exact ⟨(isCore_shift a x).2 hx, G.shift a w, (leads_shift a x y w).2 hw⟩

variable (G)

/-- The core graph on the core vertices. -/
def coreGraph : SimpleGraph {v : V // IsCore G v} where
  Adj x y := CoreAdj G x.1 y.1
  symm := ⟨fun _ _ h => coreAdj_symm h⟩
  loopless := ⟨fun _ h => coreAdj_ne h rfl⟩

variable {G}

theorem att_finite (w : V) : (att G w).Finite := by
  by_cases hw : IsCore G w
  · refine Set.finite_empty.subset fun x hx => ?_
    obtain ⟨-, v, ⟨p, hp⟩, -⟩ := hx
    exact absurd hw (hp w p.start_mem_support)
  · obtain ⟨S, C, hP, hwC, hS⟩ := noncore_piece hw
    exact S.finite_toSet.subset (att_sub hP hwC hS)

theorem coreGraph_nbrs_finite (x : {v : V // IsCore G v}) : ((coreGraph G).neighborSet x).Finite := by
  have hF : (⋃ w ∈ (G.graph.neighborFinset x.1 : Set V), ({w} ∪ att G w)).Finite :=
    (G.graph.neighborFinset x.1).finite_toSet.biUnion fun w _ =>
      (Set.finite_singleton w).union (att_finite w)
  refine (hF.preimage Subtype.val_injective.injOn).subset fun y hy => ?_
  obtain ⟨-, w, hxw, -, -, hw⟩ := (hy : CoreAdj G x.1 y.1)
  simp only [Set.mem_preimage, Set.mem_iUnion, Finset.mem_coe, SimpleGraph.mem_neighborFinset]
  refine ⟨w, hxw, ?_⟩
  rcases hw with h | ⟨-, h⟩
  · exact Or.inl h.symm
  · exact Or.inr h

instance (G : PeriodicPlaneGraph V) : (coreGraph G).LocallyFinite :=
  fun x => (coreGraph_nbrs_finite x).fintype

/-- **Compression**: a walk of `G` between core vertices outside `X` gives a walk of the core
graph outside `X`. -/
theorem compress_aux {X : Set V} {v : V} (hv : IsCore G v) {a : V} (q : G.graph.Walk a v) :
    (∀ z ∈ q.support, z ∉ X) → ∀ (u : V) (hu : IsCore G u), u ∉ X →
      (a = u ∨ (¬ IsCore G a ∧ u ∈ att G a)) →
      ∃ r : (coreGraph G).Walk ⟨u, hu⟩ ⟨v, hv⟩, ∀ z ∈ r.support, z.1 ∉ X := by
  revert hv
  induction q with
  | nil =>
    intro hv _ u hu huX hyp
    rcases hyp with rfl | ⟨ha, -⟩
    · refine ⟨SimpleGraph.Walk.nil, fun z hz => ?_⟩
      rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
      rw [hz]; exact huX
    · exact absurd hv ha
  | @cons a b c hab q' ih =>
    intro hv hq u hu huX hyp
    have hbX : b ∉ X := hq b (by simp)
    have hq' : ∀ z ∈ q'.support, z ∉ X := fun z hz => hq z (by simp [hz])
    have cons_of : ∀ (hb : IsCore G b), CoreAdj G u b →
        (∃ r : (coreGraph G).Walk ⟨b, hb⟩ ⟨c, hv⟩, ∀ z ∈ r.support, z.1 ∉ X) →
        ∃ r : (coreGraph G).Walk ⟨u, hu⟩ ⟨c, hv⟩, ∀ z ∈ r.support, z.1 ∉ X := by
      rintro hb hub ⟨r, hr⟩
      refine ⟨SimpleGraph.Walk.cons (show (coreGraph G).Adj ⟨u, hu⟩ ⟨b, hb⟩ from hub) r,
        fun z hz => ?_⟩
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact huX
      · exact hr z hz
    by_cases hb : IsCore G b
    · rcases hyp with rfl | ⟨ha, hua⟩
      · exact cons_of hb ⟨hu, b, hab, hb, hab.ne.symm, Or.inl rfl⟩ (ih hv hq' b hb hbX (Or.inl rfl))
      · have hba : b ∈ att G a := ⟨hb, a, mem_comp_self ha, hab⟩
        by_cases hbu : b = u
        · subst hbu; exact ih hv hq' b hu huX (Or.inl rfl)
        · obtain ⟨-, w, hw, hwu⟩ := hua
          refine cons_of hb ⟨hu, w, hwu.symm, hb, hbu, Or.inr ⟨not_core_of_mem_comp hw, ?_⟩⟩
            (ih hv hq' b hb hbX (Or.inl rfl))
          rw [att_eq hw]; exact hba
    · rcases hyp with rfl | ⟨ha, hua⟩
      · exact ih hv hq' a hu huX (Or.inr ⟨hb, att_of_adj hu hb hab⟩)
      · have hbc : b ∈ comp G a := mem_comp_of_adj (mem_comp_self ha) hab hb
        exact ih hv hq' u hu huX (Or.inr ⟨hb, by rw [att_eq hbc]; exact hua⟩)

theorem core_walk_of_walk {X : Set V} {u v : V} (hu : IsCore G u) (hv : IsCore G v)
    (p : G.graph.Walk u v) (hp : ∀ z ∈ p.support, z ∉ X) :
    ∃ q : (coreGraph G).Walk ⟨u, hu⟩ ⟨v, hv⟩, ∀ z ∈ q.support, z.1 ∉ X :=
  compress_aux hv p hp u hu (hp u p.start_mem_support) (Or.inl rfl)

theorem coreGraph_connected : (coreGraph G).Connected := by
  obtain ⟨v₀, hv₀⟩ := core_exists G
  haveI : Nonempty {v : V // IsCore G v} := ⟨⟨v₀, hv₀⟩⟩
  refine (SimpleGraph.connected_iff _).2 ⟨fun u v => ?_, inferInstance⟩
  obtain ⟨p, hp⟩ := core_reach (X := ∅) (by simp) u.2 v.2 (Finset.notMem_empty _)
    (Finset.notMem_empty _)
  obtain ⟨q, -⟩ := core_walk_of_walk (X := (∅ : Set V)) u.2 v.2 p (fun z _ => Set.notMem_empty z)
  exact ⟨q⟩

theorem coreGraph_threeConnected (X : Finset {v : V // IsCore G v}) (hX : X.card ≤ 2)
    (u v : {v : V // IsCore G v}) (hu : u ∉ X) (hv : v ∉ X) :
    ∃ p : (coreGraph G).Walk u v, ∀ x ∈ p.support, x ∉ X := by
  classical
  set X' := X.map (Function.Embedding.subtype _)
  have hmem : ∀ z : {v : V // IsCore G v}, z.1 ∈ X' ↔ z ∈ X := fun z => by
    simp only [X', Finset.mem_map, Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨z', hz', h⟩; rwa [Subtype.ext h] at hz'
    · intro h; exact ⟨z, h, rfl⟩
  obtain ⟨p, hp⟩ := core_reach (X := X') (by rw [Finset.card_map]; exact hX) u.2 v.2
    (fun h => hu ((hmem u).1 h)) (fun h => hv ((hmem v).1 h))
  obtain ⟨q, hq⟩ := core_walk_of_walk (X := (X' : Set V)) u.2 v.2 p (fun z hz h => hp z hz h)
  exact ⟨q, fun z hz h => hq z hz ((hmem z).2 h)⟩

theorem core_infinite : Infinite {v : V // IsCore G v} := by
  obtain ⟨v, hv⟩ := core_exists G
  exact Infinite.of_injective (fun z : Pt 2 => (⟨G.shift z v, (isCore_shift z v).2 hv⟩ :
    {v : V // IsCore G v})) fun z z' h => shift_inj G (congrArg Subtype.val h)

/-- Every vertex of the core has a second neighbour in the core graph. -/
theorem exists_other_coreAdj {x y : V} (h : CoreAdj G x y) : ∃ y', CoreAdj G x y' ∧ y' ≠ y := by
  classical
  have hx : IsCore G x := h.1
  have hy : IsCore G y := by obtain ⟨-, w, -, hy, -⟩ := h; exact hy
  have hinf : {v : V | IsCore G v}.Infinite := by
    have := (core_infinite (G := G))
    exact Set.infinite_coe_iff.1 this
  obtain ⟨t, ht, htxy⟩ := (hinf.sdiff (Set.toFinite {x, y})).nonempty
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at htxy
  obtain ⟨p, hp⟩ := core_reach (X := {y}) (by simp) hx ht
    (by simpa using (coreAdj_ne h)) (by simpa using htxy.2)
  obtain ⟨q, hq⟩ := core_walk_of_walk (X := ({y} : Set V)) hx ht p
    (fun z hz h' => hp z hz (by simpa using h'))
  have hnil : ¬ q.Nil := fun hn => htxy.1 (congrArg Subtype.val (hn.eq)).symm
  refine ⟨q.snd.1, q.adj_snd hnil, fun h' => hq q.snd (q.getVert_mem_support 1) ?_⟩
  simpa using h'

end StationaryHarmonic.Lattice.PlanarPeriodic.CoreAux
