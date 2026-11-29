import StationaryHarmonic.Planarity.Defs

/-!
# Components and paths in `ℤ²` (helpers for Lemma 5.1)

Helpers for `Planarity/LevelSets.lean` (Lemma 5.1, Steps 1–3): elementary facts about components
`Lattice.compOf` and connected sets `Homogenization.ZConnected`, lattice paths, and the "path until it first reaches a
site where …" of Step 3. Nothing here is a statement of the paper.
-/

noncomputable section

open Finset

namespace StationaryHarmonic.Planarity.LevelSetsAux

open StationaryHarmonic.Homogenization StationaryHarmonic.Lattice

/-- Nearest-neighbour steps inside `A`. -/
abbrev RA (A : Set (Pt 2)) (a b : Pt 2) : Prop := a ∈ A ∧ b ∈ A ∧ ZAdj a b

theorem zadj_symm {x y : Pt 2} (h : ZAdj x y) : ZAdj y x := by
  obtain ⟨j, hj | hj⟩ := h
  · exact ⟨j, Or.inr (by rw [hj]; abel)⟩
  · exact ⟨j, Or.inl (by rw [hj]; abel)⟩

theorem rtg_symm (A : Set (Pt 2)) {a b : Pt 2} (h : Relation.ReflTransGen (RA A) a b) :
    Relation.ReflTransGen (RA A) b a := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head ⟨hbc.2.1, hbc.1, zadj_symm hbc.2.2⟩ ih

theorem rtg_mono {A B : Set (Pt 2)} (hAB : A ⊆ B) {x y : Pt 2}
    (h : Relation.ReflTransGen (RA A) x y) : Relation.ReflTransGen (RA B) x y := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact ih.tail ⟨hAB hbc.1, hAB hbc.2.1, hbc.2.2⟩

theorem mem_compOf_self (A : Set (Pt 2)) (x : Pt 2) : x ∈ compOf A x := Relation.ReflTransGen.refl

theorem compOf_subset {A : Set (Pt 2)} {x : Pt 2} (hx : x ∈ A) : compOf A x ⊆ A := by
  intro y hy
  have hy' : Relation.ReflTransGen (RA A) x y := hy
  induction hy' with
  | refl => exact hx
  | tail _ h _ => exact h.2.1

theorem compOf_trans {A : Set (Pt 2)} {x y z : Pt 2} (hy : y ∈ compOf A x)
    (hz : z ∈ compOf A y) : z ∈ compOf A x :=
  Relation.ReflTransGen.trans (r := RA A) hy hz

theorem compOf_symm {A : Set (Pt 2)} {x y : Pt 2} (hy : y ∈ compOf A x) : x ∈ compOf A y :=
  rtg_symm A hy

theorem compOf_eq {A : Set (Pt 2)} {x y : Pt 2} (hy : y ∈ compOf A x) :
    compOf A y = compOf A x := by
  ext z
  exact ⟨fun hz => compOf_trans hy hz, fun hz => compOf_trans (compOf_symm hy) hz⟩

theorem compOf_mono {A B : Set (Pt 2)} (hAB : A ⊆ B) (x : Pt 2) : compOf A x ⊆ compOf B x :=
  fun _ hy => rtg_mono hAB hy

theorem compOf_step {A : Set (Pt 2)} {x y z : Pt 2} (hx : x ∈ A) (hy : y ∈ compOf A x)
    (hyz : ZAdj y z) (hz : z ∈ A) : z ∈ compOf A x :=
  Relation.ReflTransGen.tail (r := RA A) hy ⟨compOf_subset hx hy, hz, hyz⟩

/-- A set in which every site is joined to a hub `p` is connected. -/
theorem zconnected_of_hub {A : Set (Pt 2)} {p : Pt 2}
    (hp : ∀ u ∈ A, Relation.ReflTransGen (RA A) u p) : ZConnected A :=
  fun u hu v hv => (hp u hu).trans (rtg_symm A (hp v hv))

theorem zconnected_compOf (A : Set (Pt 2)) (x : Pt 2) : ZConnected (compOf A x) := by
  have key : ∀ v, Relation.ReflTransGen (RA A) x v →
      Relation.ReflTransGen (RA (compOf A x)) x v := by
    intro v h
    induction h with
    | refl => exact .refl
    | @tail b c hxb hbc ih => exact ih.tail ⟨hxb, Relation.ReflTransGen.tail hxb hbc, hbc.2.2⟩
  exact zconnected_of_hub (p := x) fun u hu => rtg_symm _ (key u hu)

/-- A set closed under steps into `A` contains the components of `A` of its sites. -/
theorem compOf_subset_of_closed {A S : Set (Pt 2)} {x : Pt 2} (hx : x ∈ S)
    (hS : ∀ u ∈ S, ∀ v, ZAdj u v → v ∈ A → v ∈ S) : compOf A x ⊆ S := by
  intro y hy
  have hy' : Relation.ReflTransGen (RA A) x y := hy
  clear hy
  induction hy' with
  | refl => exact hx
  | tail _ hbc ih => exact hS _ ih _ hbc.2.2 hbc.2.1

theorem zconnected_singleton (x : Pt 2) : ZConnected ({x} : Set (Pt 2)) := by
  intro u hu v hv
  rw [Set.mem_singleton_iff] at hu hv
  subst hu hv
  exact .refl

theorem zconnected_union {A B : Set (Pt 2)} (hA : ZConnected A) (hB : ZConnected B) {p : Pt 2}
    (hpA : p ∈ A) (hpB : p ∈ B) : ZConnected (A ∪ B) := by
  refine zconnected_of_hub (p := p) ?_
  rintro u (hu | hu)
  · exact rtg_mono Set.subset_union_left (hA u hu p hpA)
  · exact rtg_mono Set.subset_union_right (hB u hu p hpB)

theorem zconnected_insert {A : Set (Pt 2)} (hA : ZConnected A) {p q : Pt 2} (hp : p ∈ A)
    (hpq : ZAdj p q) : ZConnected (insert q A) := by
  refine zconnected_of_hub (p := p) ?_
  rintro u (rfl | hu)
  · exact Relation.ReflTransGen.single ⟨Set.mem_insert _ _, Set.mem_insert_of_mem _ hp,
      zadj_symm hpq⟩
  · exact rtg_mono (Set.subset_insert _ _) (hA u hu p hp)

/-- A path inside `A` gives a finite connected subset of `A` containing its ends. -/
theorem exists_finset_path {A : Set (Pt 2)} {x y : Pt 2} (hx : x ∈ A)
    (h : Relation.ReflTransGen (RA A) x y) :
    ∃ P : Finset (Pt 2), x ∈ P ∧ y ∈ P ∧ (P : Set (Pt 2)) ⊆ A ∧ ZConnected (P : Set (Pt 2)) := by
  classical
  induction h with
  | refl =>
    exact ⟨{x}, mem_singleton_self _, mem_singleton_self _, by simpa using hx, by
      simpa using zconnected_singleton x⟩
  | @tail b c _ hbc ih =>
    obtain ⟨P, hxP, hbP, hPA, hPc⟩ := ih
    refine ⟨insert c P, mem_insert_of_mem hxP, mem_insert_self _ _, ?_, ?_⟩
    · rw [coe_insert]; exact Set.insert_subset hbc.2.1 hPA
    · rw [coe_insert]; exact zconnected_insert hPc hbP hbc.2.2

/-- Any two sites of `ℤ²` are joined by a lattice path. -/
theorem rtg_line (x : Pt 2) (j : Fin 2) (n : ℤ) :
    Relation.ReflTransGen (RA Set.univ) x (x + n • unitVec j) := by
  induction n using Int.induction_on with
  | zero => simpa using Relation.ReflTransGen.refl
  | succ n ih =>
    exact ih.tail ⟨trivial, trivial, ⟨j, Or.inl (by rw [add_smul, one_smul, add_assoc])⟩⟩
  | pred n ih =>
    exact ih.tail ⟨trivial, trivial, ⟨j, Or.inr (by rw [sub_smul, one_smul, add_sub_assoc])⟩⟩

theorem lattice_rtg (x y : Pt 2) : Relation.ReflTransGen (RA Set.univ) x y := by
  have hy : x + (y 0 - x 0) • unitVec 0 + (y 1 - x 1) • unitVec 1 = y := by
    funext i; fin_cases i <;> simp [unitVec]
  rw [← hy]
  exact (rtg_line x 0 _).trans (rtg_line _ 1 _)

/-- Step 3: follow a path from `x` inside the component of `x` in `A` until it first reaches a site
where `Q` fails. -/
theorem exit_path (A : Set (Pt 2)) (Q : Pt 2 → Prop) {x z : Pt 2} (hQx : Q x)
    (hz : z ∈ compOf A x) (hQz : ¬ Q z) :
    ∃ P : Finset (Pt 2), x ∈ P ∧ ZConnected (P : Set (Pt 2)) ∧ (∀ p ∈ P, Q p ∧ p ∈ compOf A x) ∧
      ∃ y ∈ compOf A x, ¬ Q y ∧ ∃ p ∈ P, ZAdj p y := by
  classical
  have key : ∀ b, Relation.ReflTransGen (RA A) x b →
      (∃ P : Finset (Pt 2), x ∈ P ∧ b ∈ P ∧ ZConnected (P : Set (Pt 2)) ∧
        ∀ p ∈ P, Q p ∧ p ∈ compOf A x) ∨
      (∃ P : Finset (Pt 2), x ∈ P ∧ ZConnected (P : Set (Pt 2)) ∧
        (∀ p ∈ P, Q p ∧ p ∈ compOf A x) ∧ ∃ y ∈ compOf A x, ¬ Q y ∧ ∃ p ∈ P, ZAdj p y) := by
    intro b h
    induction h with
    | refl =>
      refine Or.inl ⟨{x}, mem_singleton_self _, mem_singleton_self _, by
        simpa using zconnected_singleton x, ?_⟩
      intro p hp
      rw [mem_singleton] at hp
      subst hp
      exact ⟨hQx, mem_compOf_self A _⟩
    | @tail b c hxb hbc ih =>
      rcases ih with ⟨P, hxP, hbP, hPc, hPQ⟩ | h2
      · by_cases hQc : Q c
        · refine Or.inl ⟨insert c P, mem_insert_of_mem hxP, mem_insert_self _ _, ?_, ?_⟩
          · rw [coe_insert]; exact zconnected_insert hPc hbP hbc.2.2
          · intro p hp
            rcases mem_insert.1 hp with rfl | hp
            · exact ⟨hQc, Relation.ReflTransGen.tail hxb hbc⟩
            · exact hPQ p hp
        · exact Or.inr ⟨P, hxP, hPc, hPQ, c, Relation.ReflTransGen.tail hxb hbc, hQc, b, hbP,
            hbc.2.2⟩
      · exact Or.inr h2
  rcases key z hz with ⟨P, _, hzP, _, hPQ⟩ | h2
  · exact absurd (hPQ z hzP).1 hQz
  · exact h2

end StationaryHarmonic.Planarity.LevelSetsAux
