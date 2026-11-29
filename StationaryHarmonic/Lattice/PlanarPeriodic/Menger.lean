import StationaryHarmonic.Lattice.PlanarPeriodic.Basic

/-!
# Formalization, first extension: Menger's theorem

Menger's theorem for vertex-disjoint paths between two vertex sets of a graph with finitely many
edges, by Göring's induction on the number of edges (see, for example, Diestel, *Graph Theory*,
Theorem 3.3.1, third proof). Used for `menger_three` in `Rotation.lean`, where the graph is reduced
to a finite subgraph first.

| Lean | Meaning |
| --- | --- |
| `MengerAux.Fam H S T k` | `k` vertex-disjoint walks from `S` to `T` in `H` |
| `MengerAux.Conn H S T k` | no set of fewer than `k` vertices separates `S` from `T` in `H` |
| `MengerAux.menger_fin` | Menger's theorem for graphs with finitely many edges and finite `S` |
-/

noncomputable section

namespace StationaryHarmonic.Lattice.PlanarPeriodic.MengerAux

open SimpleGraph

variable {V : Type}

/-- `k` vertex-disjoint walks from `S` to `T` in `H`. -/
def Fam (H : SimpleGraph V) (S T : Set V) (k : ℕ) : Prop :=
  ∃ (a b : Fin k → V) (p : ∀ i, H.Walk (a i) (b i)), (∀ i, a i ∈ S) ∧ (∀ i, b i ∈ T) ∧
    ∀ i j, i ≠ j → ∀ x ∈ (p i).support, x ∉ (p j).support

/-- No set of fewer than `k` vertices separates `S` from `T` in `H`. -/
def Conn (H : SimpleGraph V) (S T : Set V) (k : ℕ) : Prop :=
  ∀ X : Finset V, X.card < k → ∃ s ∈ S, ∃ t ∈ T, ∃ p : H.Walk s t, ∀ x ∈ p.support, x ∉ X

theorem Fam.mono {H H' : SimpleGraph V} (hle : H ≤ H') {S T : Set V} {k : ℕ} (h : Fam H S T k) :
    Fam H' S T k := by
  obtain ⟨a, b, p, ha, hb, hd⟩ := h
  refine ⟨a, b, fun i => (p i).mapLe hle, ha, hb, fun i j hij x hx hx' => ?_⟩
  rw [Walk.support_mapLe_eq_support] at hx hx'
  exact hd i j hij x hx hx'

/-- The walks of a family can be taken to be paths. -/
theorem Fam.paths {H : SimpleGraph V} {S T : Set V} {k : ℕ} (h : Fam H S T k) :
    ∃ (a b : Fin k → V) (p : ∀ i, H.Walk (a i) (b i)), (∀ i, a i ∈ S) ∧ (∀ i, b i ∈ T) ∧
      (∀ i, (p i).IsPath) ∧ ∀ i j, i ≠ j → ∀ x ∈ (p i).support, x ∉ (p j).support := by
  classical
  obtain ⟨a, b, p, ha, hb, hd⟩ := h
  refine ⟨a, b, fun i => (p i).bypass, ha, hb, fun i => Walk.bypass_isPath _,
    fun i j hij x hx hx' => ?_⟩
  exact hd i j hij x (Walk.support_bypass_subset_support _ hx)
    (Walk.support_bypass_subset_support _ hx')

/-- The ends of the walks of a family are distinct. -/
theorem fam_end_injective {H : SimpleGraph V} {k : ℕ} {a b : Fin k → V}
    {p : ∀ i, H.Walk (a i) (b i)}
    (hd : ∀ i j, i ≠ j → ∀ x ∈ (p i).support, x ∉ (p j).support) : Function.Injective b := by
  intro i j hij
  by_contra hne
  exact hd i j hne (b i) (p i).end_mem_support (by rw [hij]; exact (p j).end_mem_support)

/-- The starts of the walks of a family are distinct. -/
theorem fam_start_injective {H : SimpleGraph V} {k : ℕ} {a b : Fin k → V}
    {p : ∀ i, H.Walk (a i) (b i)}
    (hd : ∀ i j, i ≠ j → ∀ x ∈ (p i).support, x ∉ (p j).support) : Function.Injective a := by
  intro i j hij
  by_contra hne
  exact hd i j hne (a i) (p i).start_mem_support (by rw [hij]; exact (p j).start_mem_support)

/-- A walk in a graph without edges is trivial. -/
theorem eq_of_walk_of_edgeSet_empty {H : SimpleGraph V} (hE : H.edgeSet = ∅) {u v : V}
    (p : H.Walk u v) : u = v := by
  cases p with
  | nil => rfl
  | cons h _ =>
    have : s(u, _) ∈ H.edgeSet := h
    rw [hE] at this
    exact absurd this (Set.notMem_empty _)

/-- **Base case**: without edges, `Conn H S T k` gives `k` points of `S ∩ T`. -/
theorem fam_of_edgeSet_empty {H : SimpleGraph V} (hE : H.edgeSet = ∅) {S T : Set V}
    (hS : S.Finite) {k : ℕ} (h : Conn H S T k) : Fam H S T k := by
  classical
  set F : Finset V := hS.toFinset.filter (· ∈ T) with hF
  have hk : k ≤ F.card := by
    by_contra hlt
    obtain ⟨s, hs, t, ht, p, hp⟩ := h F (by omega)
    have hst := eq_of_walk_of_edgeSet_empty hE p
    subst hst
    exact hp s p.start_mem_support (by simp [hF, hs, ht])
  let e : Fin k → V := fun i => (F.equivFin.symm (Fin.castLE hk i)).1
  have he : ∀ i, e i ∈ F := fun i => (F.equivFin.symm (Fin.castLE hk i)).2
  refine ⟨e, e, fun i => Walk.nil, fun i => ?_, fun i => ?_, fun i j hij x hx hx' => ?_⟩
  · have := he i; simp only [hF, Finset.mem_filter, Set.Finite.mem_toFinset] at this
    exact this.1
  · have := he i; simp only [hF, Finset.mem_filter, Set.Finite.mem_toFinset] at this
    exact this.2
  · simp only [Walk.support_nil, List.mem_singleton] at hx hx'
    apply hij
    have : F.equivFin.symm (Fin.castLE hk i) = F.equivFin.symm (Fin.castLE hk j) :=
      Subtype.ext (hx.symm.trans hx')
    exact Fin.castLE_injective hk (F.equivFin.symm.injective this)

/-- `v` is reached from `A` in `H` by a walk avoiding `X`. -/
def Reach (H : SimpleGraph V) (X : Finset V) (A : Set V) (v : V) : Prop :=
  ∃ a ∈ A, ∃ p : H.Walk a v, ∀ z ∈ p.support, z ∉ X

theorem reach_concat {H : SimpleGraph V} {X : Finset V} {A : Set V} {u w : V}
    (hu : Reach H X A u) (h : H.Adj u w) (hw : w ∉ X) : Reach H X A w := by
  obtain ⟨a, ha, q, hq⟩ := hu
  refine ⟨a, ha, q.concat h, fun z hz => ?_⟩
  rw [Walk.support_concat, List.mem_append] at hz
  rcases hz with hz | hz
  · exact hq z hz
  · rw [List.mem_singleton] at hz; exact hz ▸ hw

/-- If the edge `e = xy` does not lead from the reached set to its complement, walks of `H`
avoiding `X` stay in the reached set. -/
theorem reach_closure {H : SimpleGraph V} {e : Sym2 V} {X : Finset V} {A : Set V} {x y : V}
    (he : e = s(x, y))
    (hxy : Reach (H.deleteEdges {e}) X A x ↔ Reach (H.deleteEdges {e}) X A y) :
    ∀ {u v} (p : H.Walk u v), Reach (H.deleteEdges {e}) X A u → (∀ z ∈ p.support, z ∉ X) →
      Reach (H.deleteEdges {e}) X A v := by
  intro u v p
  induction p with
  | nil => exact fun h _ => h
  | @cons u w v h p ih =>
    intro hu hX
    have hwX : w ∉ X := hX w (by simp)
    apply ih _ (fun z hz => hX z (by simp [hz]))
    by_cases hE : s(u, w) = e
    · rw [he, Sym2.eq_iff] at hE
      rcases hE with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hxy.1 hu
      · exact hxy.2 hu
    · exact reach_concat hu (deleteEdges_adj.2 ⟨h, by simpa using hE⟩) hwX

/-- In a graph where `X` separates `S` from `T`, nothing is reached from both. -/
theorem not_reach_both {H : SimpleGraph V} {X : Finset V} {S T : Set V}
    (hX : ¬ ∃ s ∈ S, ∃ t ∈ T, ∃ p : H.Walk s t, ∀ x ∈ p.support, x ∉ X) (v : V) :
    ¬ (Reach H X S v ∧ Reach H X T v) := by
  rintro ⟨⟨s, hs, p, hp⟩, ⟨t, ht, q, hq⟩⟩
  refine hX ⟨s, hs, t, ht, p.append q.reverse, fun z hz => ?_⟩
  rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hz
  rcases hz with hz | hz
  · exact hp z hz
  · exact hq z hz

/-- **Orientation of the deleted edge**: if `X` separates `S` from `T` in `H - e` but not in
`H`, one end of `e` is reached from `S` only and the other from `T` only. -/
theorem orient {H : SimpleGraph V} {e : Sym2 V} {x₀ y₀ : V} (he : e = s(x₀, y₀))
    {X : Finset V} {S T : Set V}
    (hsep : ∀ v, ¬ (Reach (H.deleteEdges {e}) X S v ∧ Reach (H.deleteEdges {e}) X T v))
    (hH : ∃ s ∈ S, ∃ t ∈ T, ∃ p : H.Walk s t, ∀ x ∈ p.support, x ∉ X) :
    ∃ x y, e = s(x, y) ∧ Reach (H.deleteEdges {e}) X S x ∧ Reach (H.deleteEdges {e}) X T y ∧
      ¬ Reach (H.deleteEdges {e}) X S y ∧ ¬ Reach (H.deleteEdges {e}) X T x := by
  obtain ⟨s, hs, t, ht, p, hp⟩ := hH
  have hsX : s ∉ X := hp s p.start_mem_support
  have htX : t ∉ X := hp t p.end_mem_support
  have hS : ¬ (Reach (H.deleteEdges {e}) X S x₀ ↔ Reach (H.deleteEdges {e}) X S y₀) := by
    intro hiff
    exact hsep t ⟨reach_closure he hiff p ⟨s, hs, Walk.nil, by simpa using hsX⟩ hp,
      ⟨t, ht, Walk.nil, by simpa using htX⟩⟩
  have hT : ¬ (Reach (H.deleteEdges {e}) X T x₀ ↔ Reach (H.deleteEdges {e}) X T y₀) := by
    intro hiff
    refine hsep s ⟨⟨s, hs, Walk.nil, by simpa using hsX⟩, reach_closure he hiff p.reverse
      ⟨t, ht, Walk.nil, by simpa using htX⟩ ?_⟩
    intro z hz; rw [Walk.support_reverse, List.mem_reverse] at hz; exact hp z hz
  by_cases hx : Reach (H.deleteEdges {e}) X S x₀
  · have hy : ¬ Reach (H.deleteEdges {e}) X S y₀ := fun hy => hS ⟨fun _ => hy, fun _ => hx⟩
    have hxT : ¬ Reach (H.deleteEdges {e}) X T x₀ := fun h => hsep x₀ ⟨hx, h⟩
    have hyT : Reach (H.deleteEdges {e}) X T y₀ := by
      by_contra h; exact hT ⟨fun h' => absurd h' hxT, fun h' => absurd h' h⟩
    exact ⟨x₀, y₀, he, hx, hyT, hy, hxT⟩
  · have hy : Reach (H.deleteEdges {e}) X S y₀ := by
      by_contra h; exact hS ⟨fun h' => absurd h' hx, fun h' => absurd h' h⟩
    have hyT : ¬ Reach (H.deleteEdges {e}) X T y₀ := fun h => hsep y₀ ⟨hy, h⟩
    have hxT : Reach (H.deleteEdges {e}) X T x₀ := by
      by_contra h; exact hT ⟨fun h' => absurd h' h, fun h' => absurd h' hyT⟩
    exact ⟨y₀, x₀, he.trans (Sym2.eq_swap), hy, hxT, hx, hyT⟩

open Classical in
/-- A walk of `H` from the reached side to `T` gives a walk of `H - e` from `S` to `insert x X`
(the first vertex of `insert x X` on it), when the other end `y` of `e` is not reached from `S`. -/
theorem walk_to_set {H : SimpleGraph V} {e : Sym2 V} {X Y : Finset V} {S T : Set V} {x y : V}
    (he : e = s(x, y)) (hy : ¬ Reach (H.deleteEdges {e}) X S y)
    (hsep : ∀ v, ¬ (Reach (H.deleteEdges {e}) X S v ∧ Reach (H.deleteEdges {e}) X T v)) :
    ∀ {u t} (W : H.Walk u t), t ∈ T → (∀ z ∈ W.support, z ∉ Y) →
      (∃ s ∈ S, ∃ q : (H.deleteEdges {e}).Walk s u, ∀ z ∈ q.support, z ∉ Y ∧ z ∉ insert x X) →
      ∃ s ∈ S, ∃ a ∈ insert x X, ∃ q : (H.deleteEdges {e}).Walk s a, ∀ z ∈ q.support, z ∉ Y := by
  classical
  intro u t W
  induction W with
  | nil =>
    rintro ht - ⟨s, hs, q, hq⟩
    refine absurd ⟨⟨s, hs, q, fun z hz => fun hzX => (hq z hz).2 (Finset.mem_insert_of_mem hzX)⟩,
      ⟨_, ht, Walk.nil, ?_⟩⟩ (hsep _)
    simp only [Walk.support_nil, List.mem_singleton, forall_eq]
    exact fun h => (hq _ q.end_mem_support).2 (Finset.mem_insert_of_mem h)
  | @cons u w t h W ih =>
    rintro ht hY ⟨s, hs, q, hq⟩
    have hwY : w ∉ Y := hY w (by simp)
    have hu := hq u q.end_mem_support
    by_cases hE : s(u, w) = e
    · rw [he, Sym2.eq_iff] at hE
      rcases hE with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd (Finset.mem_insert_self _ _) hu.2
      · exact absurd ⟨s, hs, q, fun z hz hzX => (hq z hz).2 (Finset.mem_insert_of_mem hzX)⟩ hy
    have hadj : (H.deleteEdges {e}).Adj u w := deleteEdges_adj.2 ⟨h, by simpa using hE⟩
    by_cases hw : w ∈ insert x X
    · refine ⟨s, hs, w, hw, q.concat hadj, fun z hz => ?_⟩
      rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hz
      rcases hz with hz | rfl
      · exact (hq z hz).1
      · exact hwY
    · refine ih ht (fun z hz => hY z (by simp [hz])) ⟨s, hs, q.concat hadj, fun z hz => ?_⟩
      rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hz
      rcases hz with hz | rfl
      · exact hq z hz
      · exact ⟨hwY, hw⟩

open Classical in
/-- No set of fewer than `k` vertices separates `S` from `insert x X` in `H - e`. -/
theorem conn_left {H : SimpleGraph V} {e : Sym2 V} {X : Finset V} {S T : Set V} {x y : V} {k : ℕ}
    (he : e = s(x, y)) (hy : ¬ Reach (H.deleteEdges {e}) X S y)
    (hsep : ∀ v, ¬ (Reach (H.deleteEdges {e}) X S v ∧ Reach (H.deleteEdges {e}) X T v))
    (hH : Conn H S T k) : Conn (H.deleteEdges {e}) S ↑(insert x X) k := by
  classical
  intro Y hY
  obtain ⟨s, hs, t, ht, W, hW⟩ := hH Y hY
  by_cases hsx : s ∈ insert x X
  · exact ⟨s, hs, s, hsx, Walk.nil, by simpa using hW s W.start_mem_support⟩
  obtain ⟨s', hs', a, ha, q, hq⟩ := walk_to_set he hy hsep W ht hW
    ⟨s, hs, Walk.nil, by
      simp only [Walk.support_nil, List.mem_singleton, forall_eq]; exact ⟨hW s W.start_mem_support, hsx⟩⟩
  exact ⟨s', hs', a, ha, q, hq⟩

open Classical in
/-- No set of fewer than `k` vertices separates `insert y X` from `T` in `H - e`. -/
theorem conn_right {H : SimpleGraph V} {e : Sym2 V} {X : Finset V} {S T : Set V} {x y : V}
    {k : ℕ} (he : e = s(x, y)) (hx : ¬ Reach (H.deleteEdges {e}) X T x)
    (hsep : ∀ v, ¬ (Reach (H.deleteEdges {e}) X S v ∧ Reach (H.deleteEdges {e}) X T v))
    (hH : Conn H S T k) : Conn (H.deleteEdges {e}) ↑(insert y X) T k := by
  classical
  intro Y hY
  obtain ⟨s, hs, t, ht, W, hW⟩ := hH Y hY
  have hW' : ∀ z ∈ W.reverse.support, z ∉ Y := by
    intro z hz; rw [Walk.support_reverse, List.mem_reverse] at hz; exact hW z hz
  have hsep' : ∀ v, ¬ (Reach (H.deleteEdges {e}) X T v ∧ Reach (H.deleteEdges {e}) X S v) :=
    fun v h => hsep v ⟨h.2, h.1⟩
  by_cases hty : t ∈ insert y X
  · exact ⟨t, hty, t, ht, Walk.nil, by simpa using hW t W.end_mem_support⟩
  obtain ⟨t', ht', a, ha, q, hq⟩ := walk_to_set (he.trans Sym2.eq_swap) hx hsep' W.reverse hs hW'
    ⟨t, ht, Walk.nil, by
      simp only [Walk.support_nil, List.mem_singleton, forall_eq]; exact ⟨hW t W.end_mem_support, hty⟩⟩
  refine ⟨a, ha, t', ht', q.reverse, fun z hz => ?_⟩
  rw [Walk.support_reverse, List.mem_reverse] at hz; exact hq z hz

/-- A path meeting `X` at most at its end has, up to any vertex `z ∉ X` of it, a walk avoiding `X`. -/
theorem prefix_avoid {H : SimpleGraph V} {X : Finset V} {u v : V} (p : H.Walk u v) (hp : p.IsPath)
    (hX : ∀ w ∈ p.support, w ∈ X → w = v) {z : V} (hz : z ∈ p.support) (hzX : z ∉ X) :
    ∃ q : H.Walk u z, ∀ w ∈ q.support, w ∉ X := by
  classical
  by_cases hzv : z = v
  · subst hzv
    exact ⟨p, fun w hw hwX => hzX (hX w hw hwX ▸ hwX)⟩
  · refine ⟨p.takeUntil z hz, fun w hw hwX => ?_⟩
    have hwv := hX w (p.support_takeUntil_subset_support hz hw) hwX
    subst hwv
    exact Walk.endpoint_notMem_support_takeUntil hp hz (Ne.symm hzv) hw

/-- The ends of `k` disjoint walks into a set of at most `k` vertices cover it. -/
theorem end_surj {H : SimpleGraph V} {k : ℕ} {a b : Fin k → V} {p : ∀ i, H.Walk (a i) (b i)}
    (hd : ∀ i j, i ≠ j → ∀ x ∈ (p i).support, x ∉ (p j).support) {A : Finset V}
    (hb : ∀ i, b i ∈ A) (hA : A.card ≤ k) : ∀ w ∈ A, ∃ i, b i = w := by
  classical
  have hsub : Finset.univ.image b ⊆ A := by
    intro w hw; obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hw; exact hb i
  have hc : (Finset.univ.image b).card = k := by
    rw [Finset.card_image_of_injective _ (fam_end_injective hd), Finset.card_univ,
      Fintype.card_fin]
  have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
  intro w hw
  rw [← heq] at hw
  obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hw
  exact ⟨i, hi⟩

/-- The starts of `k` disjoint walks from a set of at most `k` vertices cover it. -/
theorem start_surj {H : SimpleGraph V} {k : ℕ} {a b : Fin k → V} {p : ∀ i, H.Walk (a i) (b i)}
    (hd : ∀ i j, i ≠ j → ∀ x ∈ (p i).support, x ∉ (p j).support) {A : Finset V}
    (ha : ∀ i, a i ∈ A) (hA : A.card ≤ k) : ∀ w ∈ A, ∃ i, a i = w := by
  have hd' : ∀ i j, i ≠ j → ∀ x ∈ (p i).reverse.support, x ∉ (p j).reverse.support := by
    intro i j hij x hx hx'
    rw [Walk.support_reverse, List.mem_reverse] at hx hx'
    exact hd i j hij x hx hx'
  exact end_surj (p := fun i => (p i).reverse) hd' ha hA

open Classical in
/-- The walks from `S` to `insert x X` and those from `insert y X` to `T` meet only in `X`, at
their ends. -/
theorem cross {H : SimpleGraph V} {X : Finset V} {S T : Set V} {x y : V} {k : ℕ}
    (hsep : ∀ v, ¬ (Reach H X S v ∧ Reach H X T v))
    {a b c d : Fin k → V} {P : ∀ i, H.Walk (a i) (b i)} {Q : ∀ j, H.Walk (c j) (d j)}
    (ha : ∀ i, a i ∈ S) (hd : ∀ j, d j ∈ T) (hPp : ∀ i, (P i).IsPath) (hQp : ∀ j, (Q j).IsPath)
    (hPX : ∀ i, ∀ w ∈ (P i).support, w ∈ insert x X → w = b i)
    (hQX : ∀ j, ∀ w ∈ (Q j).support, w ∈ insert y X → w = c j)
    {i j : Fin k} {z : V} (hz : z ∈ (P i).support) (hz' : z ∈ (Q j).support) :
    z ∈ X ∧ z = b i ∧ z = c j := by
  have hzX : z ∈ X := by
    by_contra hzX
    obtain ⟨q, hq⟩ := prefix_avoid (P i) (hPp i)
      (fun w hw hwX => hPX i w hw (Finset.mem_insert_of_mem hwX)) hz hzX
    have hQr : ∀ w ∈ (Q j).reverse.support, w ∈ X → w = c j := by
      intro w hw hwX
      rw [Walk.support_reverse, List.mem_reverse] at hw
      exact hQX j w hw (Finset.mem_insert_of_mem hwX)
    obtain ⟨q', hq'⟩ := prefix_avoid (Q j).reverse (hQp j).reverse hQr
      (by rw [Walk.support_reverse, List.mem_reverse]; exact hz') hzX
    exact hsep z ⟨⟨a i, ha i, q, hq⟩, ⟨d j, hd j, q', hq'⟩⟩
  exact ⟨hzX, hPX i z hz (Finset.mem_insert_of_mem hzX), hQX j z hz' (Finset.mem_insert_of_mem hzX)⟩

open Classical in
/-- **Gluing**: `k` disjoint walks of `H - e` from `S` to `insert x X` and from `insert y X` to
`T`, joined at `X` and through the edge `xy`, give `k` disjoint walks from `S` to `T` in `H`. -/
theorem glue {H : SimpleGraph V} {e : Sym2 V} {X : Finset V} {S T : Set V} {x y : V} {k : ℕ}
    (hadj : H.Adj x y) (hxX : x ∉ X) (hyX : y ∉ X) (hk : X.card < k)
    (hsep : ∀ v, ¬ (Reach (H.deleteEdges {e}) X S v ∧ Reach (H.deleteEdges {e}) X T v))
    (hP : Fam (H.deleteEdges {e}) S ↑(insert x X) k)
    (hQ : Fam (H.deleteEdges {e}) ↑(insert y X) T k) : Fam H S T k := by
  obtain ⟨a, b, P, ha, hb, hPp, hPd⟩ := hP.paths
  obtain ⟨c, d, Q, hc, hd, hQp, hQd⟩ := hQ.paths
  have hle : H.deleteEdges {e} ≤ H := deleteEdges_le _
  have hb' : ∀ i, b i ∈ insert x X := fun i => Finset.mem_coe.1 (hb i)
  have hc' : ∀ j, c j ∈ insert y X := fun j => Finset.mem_coe.1 (hc j)
  have hbs := end_surj hPd hb' (by rw [Finset.card_insert_of_notMem hxX]; omega)
  have hcs := start_surj hQd hc' (by rw [Finset.card_insert_of_notMem hyX]; omega)
  have hPX : ∀ i, ∀ w ∈ (P i).support, w ∈ insert x X → w = b i := by
    intro i w hw hwA
    obtain ⟨i', rfl⟩ := hbs w hwA
    by_contra hne
    exact hPd i' i (fun h => hne (h ▸ rfl)) _ (P i').end_mem_support hw
  have hQX : ∀ j, ∀ w ∈ (Q j).support, w ∈ insert y X → w = c j := by
    intro j w hw hwA
    obtain ⟨j', rfl⟩ := hcs w hwA
    by_contra hne
    exact hQd j' j (fun h => hne (h ▸ rfl)) _ (Q j').start_mem_support hw
  set τ : V → V := fun w => if w = x then y else w with hτdef
  have hbX : ∀ i, b i ≠ x → b i ∈ X := fun i h => (Finset.mem_insert.1 (hb' i)).resolve_left h
  have hτ : ∀ i, τ (b i) ∈ insert y X := by
    intro i
    by_cases h : b i = x
    · simp [hτdef, h]
    · simp only [hτdef, if_neg h]; exact Finset.mem_insert_of_mem (hbX i h)
  have hτinj : ∀ i i', τ (b i) = τ (b i') → i = i' := by
    intro i i' h
    apply fam_end_injective hPd
    by_cases h1 : b i = x <;> by_cases h2 : b i' = x <;>
      simp only [hτdef, if_pos, h1, h2] at h
    · rw [h1, h2]
    · exact absurd (h ▸ hbX i' h2) hyX
    · exact absurd (h ▸ hbX i h1) hyX
    · exact h
  choose σ hσ using fun i => hcs _ (hτ i)
  have hσinj : Function.Injective σ := fun i i' h => hτinj i i' ((hσ i).symm.trans (h ▸ hσ i'))
  have hWex : ∀ i, ∃ W : H.Walk (a i) (d (σ i)),
      ∀ z ∈ W.support, z ∈ (P i).support ∨ z ∈ (Q (σ i)).support := by
    intro i
    by_cases hbx : b i = x
    · have hcy : c (σ i) = y := by rw [hσ i]; simp [hτdef, hbx]
      have hadj' : H.Adj (b i) (c (σ i)) := by rw [hbx, hcy]; exact hadj
      refine ⟨((P i).mapLe hle).append (Walk.cons hadj' ((Q (σ i)).mapLe hle)), fun z hz => ?_⟩
      rw [Walk.mem_support_append_iff, Walk.support_cons, List.mem_cons,
        Walk.support_mapLe_eq_support, Walk.support_mapLe_eq_support] at hz
      rcases hz with hz | hz | hz
      · exact Or.inl hz
      · exact Or.inl (hz ▸ (P i).end_mem_support)
      · exact Or.inr hz
    · have hcb : c (σ i) = b i := by rw [hσ i]; simp [hτdef, hbx]
      refine ⟨((P i).mapLe hle).append (((Q (σ i)).mapLe hle).copy hcb rfl), fun z hz => ?_⟩
      rw [Walk.mem_support_append_iff, Walk.support_copy, Walk.support_mapLe_eq_support,
        Walk.support_mapLe_eq_support] at hz
      exact hz
  choose W hW using hWex
  refine ⟨a, fun i => d (σ i), W, ha, fun i => hd _, fun i i' hii' z hz hz' => ?_⟩
  have hss : σ i ≠ σ i' := fun h => hii' (hσinj h)
  have hτX : ∀ i, b i ∈ X → τ (b i) = b i := fun i h => by
    simp only [hτdef]; exact if_neg (fun (h' : b i = x) => hxX (h' ▸ h))
  rcases hW i z hz with h1 | h1 <;> rcases hW i' z hz' with h2 | h2
  · exact hPd i i' hii' z h1 h2
  · obtain ⟨hzX, hzb, hzc⟩ := cross hsep ha hd hPp hQp hPX hQX h1 h2
    exact hii' (hτinj i i' ((hτX i (hzb ▸ hzX)).trans (hzb.symm.trans (hzc.trans (hσ i')))))
  · obtain ⟨hzX, hzb, hzc⟩ := cross hsep ha hd hPp hQp hPX hQX h2 h1
    exact hii' (hτinj i i' ((hσ i).symm.trans (hzc.symm.trans (hzb.trans
      (hτX i' (hzb ▸ hzX)).symm))))
  · exact hQd (σ i) (σ i') hss z h1 h2

/-- **Menger's theorem** (Göring's proof by induction on the number of edges): in a graph with
finitely many edges, if no set of fewer than `k` vertices separates the finite set `S` from `T`,
there are `k` vertex-disjoint walks from `S` to `T`. -/
theorem menger_fin (k : ℕ) : ∀ (n : ℕ) (H : SimpleGraph V), H.edgeSet.Finite →
    H.edgeSet.ncard = n → ∀ S T : Set V, S.Finite → Conn H S T k → Fam H S T k := by
  classical
  intro n
  induction n with
  | zero =>
    intro H hfin hn S T hS h
    exact fam_of_edgeSet_empty ((Set.ncard_eq_zero hfin).1 hn) hS h
  | succ n ih =>
    intro H hfin hn S T hS h
    obtain ⟨e, he⟩ : H.edgeSet.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
    induction e using Sym2.ind with
    | _ x₀ y₀ =>
    have hfin' : (H.deleteEdges {s(x₀, y₀)}).edgeSet.Finite := by
      rw [edgeSet_deleteEdges]; exact hfin.sdiff
    have hn' : (H.deleteEdges {s(x₀, y₀)}).edgeSet.ncard = n := by
      rw [edgeSet_deleteEdges, Set.ncard_sdiff_singleton_of_mem he]; omega
    by_cases hc : Conn (H.deleteEdges {s(x₀, y₀)}) S T k
    · exact (ih _ hfin' hn' S T hS hc).mono (deleteEdges_le _)
    unfold Conn at hc
    rw [not_forall] at hc
    obtain ⟨X, hX⟩ := hc
    rw [Classical.not_imp] at hX
    obtain ⟨hXk, hX⟩ := hX
    have hsep := not_reach_both hX
    obtain ⟨x, y, hxy, hSx, hTy, hSy, hTx⟩ := orient rfl hsep (h X hXk)
    have hxX : x ∉ X := by obtain ⟨_, _, q, hq⟩ := hSx; exact hq x q.end_mem_support
    have hyX : y ∉ X := by obtain ⟨_, _, q, hq⟩ := hTy; exact hq y q.end_mem_support
    have hadj : H.Adj x y := by rw [← mem_edgeSet, ← hxy]; exact he
    exact glue hadj hxX hyX hXk hsep (ih _ hfin' hn' S _ hS (conn_left hxy hSy hsep h))
      (ih _ hfin' hn' _ T (Finset.finite_toSet _) (conn_right hxy hTx hsep h))

/-- **Reduction to a finite subgraph**: if no set of at most two vertices separates `S` from `T`
in `G`, the same holds in a subgraph with finitely many edges (the union of the walks for `∅`, for
the vertices `x₁` of the first walk, and for the pairs `x₁`, `x₂` with `x₂` on the walk for `x₁`). -/
theorem exists_finite_conn (G : SimpleGraph V) (S T : Set V)
    (hsep : ∀ X : Finset V, X.card ≤ 2 → ∃ u ∈ S, ∃ t ∈ T, ∃ p : G.Walk u t,
      ∀ x ∈ p.support, x ∉ X) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.edgeSet.Finite ∧ Conn H S T 3 := by
  classical
  have hw : ∀ X : Finset V, ∃ (u t : V) (p : G.Walk u t),
      X.card ≤ 2 → u ∈ S ∧ t ∈ T ∧ ∀ x ∈ p.support, x ∉ X := by
    intro X
    by_cases hX : X.card ≤ 2
    · obtain ⟨u, hu, t, ht, p, hp⟩ := hsep X hX; exact ⟨u, t, p, fun _ => ⟨hu, ht, hp⟩⟩
    · obtain ⟨u, -, t, -, p, -⟩ := hsep ∅ (by simp); exact ⟨u, t, p, fun h => absurd h hX⟩
  choose u t p hp using hw
  set E : Finset (Sym2 V) := (p ∅).edges.toFinset ∪ (p ∅).support.toFinset.biUnion
    (fun x₁ => (p {x₁}).edges.toFinset ∪ (p {x₁}).support.toFinset.biUnion
      (fun x₂ => (p {x₁, x₂}).edges.toFinset)) with hE
  have hEG : ∀ e ∈ E, e ∈ G.edgeSet := by
    intro e he
    simp only [hE, Finset.mem_union, Finset.mem_biUnion, List.mem_toFinset] at he
    rcases he with h | ⟨x₁, -, h | ⟨x₂, -, h⟩⟩ <;> exact (p _).edges_subset_edgeSet h
  refine ⟨SimpleGraph.fromEdgeSet ↑E, fun v w h => ?_, ?_, ?_⟩
  · rw [fromEdgeSet_adj] at h; exact (mem_edgeSet G).1 (hEG _ h.1)
  · rw [edgeSet_fromEdgeSet]; exact E.finite_toSet.sdiff
  have use : ∀ X Y : Finset V, Y.card ≤ 2 → (∀ e ∈ (p Y).edges, e ∈ E) →
      (∀ x ∈ X, x ∉ (p Y).support) → ∃ s ∈ S, ∃ t' ∈ T,
        ∃ q : (SimpleGraph.fromEdgeSet (↑E : Set (Sym2 V))).Walk s t', ∀ x ∈ q.support, x ∉ X := by
    intro X Y hY hEY hXY
    refine ⟨u Y, (hp Y hY).1, t Y, (hp Y hY).2.1, (p Y).transfer _ (fun e he => ?_),
      fun x hx hxX => hXY x hxX (by rwa [Walk.support_transfer] at hx)⟩
    rw [edgeSet_fromEdgeSet]
    exact ⟨hEY e he, G.not_isDiag_of_mem_edgeSet ((p Y).edges_subset_edgeSet he)⟩
  intro X hX
  by_cases h0 : ∀ x ∈ X, x ∉ (p ∅).support
  · exact use X ∅ (by simp) (fun e he => Finset.mem_union_left _ (List.mem_toFinset.2 he)) h0
  push Not at h0
  obtain ⟨x₁, hx₁X, hx₁⟩ := h0
  by_cases h1 : ∀ x ∈ X, x ∉ (p {x₁}).support
  · exact use X {x₁} (by simp) (fun e he => Finset.mem_union_right _ (Finset.mem_biUnion.2
      ⟨x₁, List.mem_toFinset.2 hx₁, Finset.mem_union_left _ (List.mem_toFinset.2 he)⟩)) h1
  push Not at h1
  obtain ⟨x₂, hx₂X, hx₂⟩ := h1
  have hne : x₂ ≠ x₁ := fun h => (hp {x₁} (by simp)).2.2 x₂ hx₂ (by simp [h])
  have hsub : ({x₁, x₂} : Finset V) ⊆ X := by
    intro x hx
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hcard : ({x₁, x₂} : Finset V).card = 2 := Finset.card_pair (Ne.symm hne)
  have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
  refine use X {x₁, x₂} Finset.card_le_two (fun e he => Finset.mem_union_right _
    (Finset.mem_biUnion.2 ⟨x₁, List.mem_toFinset.2 hx₁, Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨x₂, List.mem_toFinset.2 hx₂, List.mem_toFinset.2 he⟩)⟩))
    (fun x hx hxp => (hp {x₁, x₂} Finset.card_le_two).2.2 x hxp (heq ▸ hx))

end StationaryHarmonic.Lattice.PlanarPeriodic.MengerAux
