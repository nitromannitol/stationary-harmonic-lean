import StationaryHarmonic.Lattice.PlanarPeriodic.CoreGraph
import StationaryHarmonic.Lattice.PlanarPeriodic.CoreParity

/-!
# Helpers for `CoreRot`: the cyclic order at a vertex, components, faces

Generic facts used by `CoreRot.lean`:

* the step count `idx G x a w` of `CoreParity` (`idx_spec`, `idx_le`, `idx_lt_self`, `iter_ne`);
* the components `comp` and attachments `att` of non-core vertices (`att_finite`, `att_pair`,
  `walk_avoid_comp`);
* the faces of the rotation of the drawing are finite orbits (`face_trans`, `face_symm`, from `drawingRotation_faceLength`).
-/

noncomputable section

open Finset

namespace StationaryHarmonic.Lattice.PlanarPeriodic.CoreAux.CoreRotAux

variable {V : Type} {G : PeriodicPlaneGraph V}

/-! ### The cyclic order at a vertex -/

theorem iter_adj {x a : V} (ha : G.graph.Adj x a) (k : ℕ) :
    G.graph.Adj x ((drawSucc G x)^[k] a) :=
  RotationSystem.RestrictAux.iterate_adj (drawingRotation G) ha k

theorem idx_spec {x a w : V} (ha : G.graph.Adj x a) (hw : G.graph.Adj x w) :
    0 < idx G x a w ∧ (drawSucc G x)^[idx G x a w] a = w := by
  obtain ⟨k, hk⟩ := (drawingRotation G).cycle ha hw
  have hper := RotationSystem.RestrictAux.mem_periodicPts (drawingRotation G) ha
  set p := Function.minimalPeriod (drawSucc G x) a
  have hp : 0 < p := Function.minimalPeriod_pos_of_mem_periodicPts hper
  have hne : {k | 0 < k ∧ (drawSucc G x)^[k] a = w}.Nonempty := by
    refine ⟨k + p, by omega, ?_⟩
    show (drawSucc G x)^[k + p] a = w
    rw [Function.iterate_add_apply, Function.iterate_minimalPeriod]; exact hk
  exact Nat.sInf_mem hne

theorem idx_le {x a w : V} {k : ℕ} (hk : 0 < k) (h : (drawSucc G x)^[k] a = w) :
    idx G x a w ≤ k :=
  Nat.sInf_le ⟨hk, h⟩

theorem iter_inj {x b c : V} (hb : G.graph.Adj x b) (hc : G.graph.Adj x c) (i : ℕ)
    (h : (drawSucc G x)^[i] b = (drawSucc G x)^[i] c) : b = c := by
  induction i generalizing b c with
  | zero => exact h
  | succ i ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply] at h
    exact (drawingRotation G).succ_injOn x hb hc
      (ih ((drawingRotation G).succ_adj hb) ((drawingRotation G).succ_adj hc) h)

/-- Two iterates less than a full turn apart are distinct. -/
theorem iter_ne {x a : V} (ha : G.graph.Adj x a) {i j : ℕ} (hij : i < j)
    (hj : j < i + idx G x a a) : (drawSucc G x)^[i] a ≠ (drawSucc G x)^[j] a := by
  intro h
  have e : (drawSucc G x)^[j] a = (drawSucc G x)^[i] ((drawSucc G x)^[j - i] a) := by
    rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hij.le]
  rw [e] at h
  have := iter_inj ha (iter_adj ha _) i h
  have := idx_le (G := G) (x := x) (a := a) (w := a) (by omega) this.symm
  omega

theorem idx_lt_self {x a w : V} (ha : G.graph.Adj x a) (hw : G.graph.Adj x w) (hne : w ≠ a) :
    idx G x a w < idx G x a a := by
  obtain ⟨h0, hi⟩ := idx_spec ha hw
  obtain ⟨hP0, hP⟩ := idx_spec ha ha
  by_contra hlt
  rcases Nat.eq_or_lt_of_le (not_lt.1 hlt) with heq | hgt
  · rw [← heq, hP] at hi; exact hne hi.symm
  · have e : (drawSucc G x)^[idx G x a w - idx G x a a] a = w := by
      have e' := Function.iterate_add_apply (drawSucc G x) (idx G x a w - idx G x a a)
        (idx G x a a) a
      rw [Nat.sub_add_cancel hgt.le, hP, hi] at e'
      exact e'.symm
    have := idx_le (by omega) e
    omega

/-! ### Components and attachments -/

theorem comp_core {w : V} (hw : IsCore G w) : comp G w = ∅ := by
  ext v; simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨p, hp⟩; exact hp w p.start_mem_support hw

theorem att_finite (w : V) : (att G w).Finite := by
  by_cases hw : IsCore G w
  · have : att G w = ∅ := by
      ext x; simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨-, v, hv, -⟩; rw [comp_core hw] at hv; exact hv
    rw [this]; exact Set.finite_empty
  · obtain ⟨S, C, h, hwC, hS⟩ := noncore_piece hw
    exact S.finite_toSet.subset (att_sub h hwC hS)

theorem adj_comp {w v t : V} (hv : v ∈ comp G w) (ht : G.graph.Adj v t) :
    t ∈ comp G w ∨ t ∈ att G w := by
  by_cases htc : IsCore G t
  · exact Or.inr ⟨htc, v, hv, ht⟩
  · exact Or.inl (mem_comp_of_adj hv ht htc)

theorem mem_att_of_leads {x y w : V} (hx : IsCore G x) (h : Leads G x y w) (hw : ¬ IsCore G w) :
    x ∈ att G w ∧ y ∈ att G w := by
  refine ⟨⟨hx, w, mem_comp_self hw, h.1.symm⟩, ?_⟩
  rcases h.2.2.2 with h' | h'
  · exact absurd (h' ▸ h.2.1) hw
  · exact h'.2

/-- The component of a neighbour `w` of the core vertex `x` leading to `y` is attached at
`{x, y}` only. -/
theorem att_pair {x y w : V} (hx : IsCore G x) (h : Leads G x y w) (hw : ¬ IsCore G w) :
    ∀ t ∈ att G w, t = x ∨ t = y := by
  intro t ht
  by_contra hne
  push Not at hne
  obtain ⟨hxa, hya⟩ := mem_att_of_leads hx h hw
  have h3 : ({x, y, t} : Set V).ncard = 3 :=
    Set.ncard_eq_three.2 ⟨x, y, t, h.2.2.1.symm, hne.1.symm, hne.2.symm, rfl⟩
  have hsub : ({x, y, t} : Set V) ⊆ att G w := by
    intro u hu
    rcases hu with rfl | rfl | rfl
    · exact hxa
    · exact hya
    · exact ht
  have := Set.ncard_le_ncard hsub (att_finite w)
  have := att_ncard_le (G := G) w
  omega

/-- A walk avoiding the attachments of a component and starting outside it stays outside. -/
theorem walk_avoid_comp {w a b : V} (p : G.graph.Walk a b) (ha : a ∉ comp G w)
    (hp : ∀ z ∈ p.support, z ∉ att G w) : ∀ z ∈ p.support, z ∉ comp G w := by
  induction p with
  | nil => intro z hz; rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz; rw [hz]; exact ha
  | @cons a' b' c' hab q ih =>
    intro z hz
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
    have hb : b' ∉ comp G w := by
      intro hb
      rcases adj_comp hb hab.symm with h1 | h1
      · exact ha h1
      · exact hp a' (SimpleGraph.Walk.start_mem_support _) h1
    rcases hz with rfl | hz
    · exact ha
    · exact ih hb (fun z hz => hp z (List.mem_cons_of_mem _ hz)) z hz

/-! ### Faces of the drawing -/

theorem face_trans {d d' d'' : V × V} (h : d' ∈ (drawingRotation G).face d)
    (h' : d'' ∈ (drawingRotation G).face d') : d'' ∈ (drawingRotation G).face d := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨k', rfl⟩ := h'
  exact ⟨k' + k, Function.iterate_add_apply _ _ _ _⟩

theorem iter_mem_face (d : V × V) (k : ℕ) :
    (drawingRotation G).faceSucc^[k] d ∈ (drawingRotation G).face d := ⟨k, rfl⟩

theorem faceSucc_iter_adj {d : V × V} (hd : G.graph.Adj d.1 d.2) (k : ℕ) :
    G.graph.Adj ((drawingRotation G).faceSucc^[k] d).1 ((drawingRotation G).faceSucc^[k] d).2 := by
  induction k with
  | zero => exact hd
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact RotationSystem.FaceAux.faceSucc_mem (drawingRotation G) (d := _) ih

/-- A dart returns to itself, by `drawingRotation_faceLength`. -/
theorem face_return {d : V × V} (hd : G.graph.Adj d.1 d.2) :
    ∃ k, 0 < k ∧ (drawingRotation G).faceSucc^[k] d = d := by
  obtain ⟨ℓ, hℓ⟩ := drawingRotation_faceLength G
  obtain ⟨k, hk, -, h⟩ := hℓ hd
  exact ⟨k, hk, h⟩

theorem face_symm {d d' : V × V} (hd : G.graph.Adj d.1 d.2) (h : d' ∈ (drawingRotation G).face d) :
    d ∈ (drawingRotation G).face d' := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨n, hn, hper⟩ := face_return hd
  have hp : Function.IsPeriodicPt (drawingRotation G).faceSucc (n * k) d :=
    Function.IsPeriodicPt.mul_const hper k
  refine ⟨(n - 1) * k, ?_⟩
  show (drawingRotation G).faceSucc^[(n - 1) * k] ((drawingRotation G).faceSucc^[k] d) = d
  rw [← Function.iterate_add_apply]
  have : (n - 1) * k + k = n * k := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hn
    simp only [Nat.zero_add, Nat.add_sub_cancel]; ring
  rw [this]; exact hp

end StationaryHarmonic.Lattice.PlanarPeriodic.CoreAux.CoreRotAux
