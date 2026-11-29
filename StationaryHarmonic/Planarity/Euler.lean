import StationaryHarmonic.Planarity.Jordan
import StationaryHarmonic.Planarity.Euler.Boundary

/-!
# Section 5.1: the Euler bound for the contracted bipartite graph (Lemma 5.1, Step 2)

Paper, in the numbering of `Planarity/Defs.lean`: Section 5.1, proof of Lemma 5.1, Step 2: "Contract each
chosen subset, and each component of the restrictions of `{h > M}` and `{h < -M}` to the large
square, to a vertex, and join a chosen subset to a component when they are adjacent. This gives a
simple planar bipartite graph … A simple planar bipartite graph with `v ≥ 3` vertices has at most
`2v - 4` edges, by Euler's formula."

Mathlib has no planarity. The cited fact is stated in the instance used: the graph obtained by
contracting pairwise disjoint, nonempty, finite, connected sets `A i` of sites of `ℤ²` to vertices `i`,
with an edge from `i ∈ W` to `j ∉ W` when `A i` and `A j` are adjacent (`contractEdges A W`; it is
simple, bipartite and planar). The proof goes through
`ℤ²`: realize the contracted graph by spanning trees of the `A i` and one
lattice edge per contracted edge; count faces as components of the dual graph of unit squares in a
large box; adding an edge between two sites already joined splits a face (`jordan_faces`), so
`F ≥ 1 + E - V + C`; the boundary of a face is an even subgraph, which contains at least four
contracted edges unless there is only one face.

| Lean | Paper |
| --- | --- |
| `planar_bipartite_bound` | "a simple planar bipartite graph with `v ≥ 3` vertices has at most `2v - 4` edges, by Euler's formula" (for the contracted graph) |
-/

noncomputable section

open Finset

namespace StationaryHarmonic.Planarity

open StationaryHarmonic.Homogenization StationaryHarmonic.Lattice

namespace EulerAux

open scoped Classical

open StationaryHarmonic.Homogenization.FaceGraph

/-! ### Step 1: realization of the contracted graph in `ℤ²` -/

/-- A spanning tree of a finite connected set `A` with root `r`: parents of smaller rank. -/
lemma tree_exists (A : Finset (Pt 2)) (hA : ZConnected (A : Set (Pt 2))) {r : Pt 2} (hr : r ∈ A) :
    ∃ (rk : Pt 2 → ℕ) (par : Pt 2 → Pt 2),
      ∀ x ∈ A, x ≠ r → par x ∈ A ∧ ZAdj x (par x) ∧ rk (par x) < rk x := by
  let G : SimpleGraph (Pt 2) := SimpleGraph.fromRel fun x y => x ∈ A ∧ y ∈ A ∧ ZAdj x y
  have hstep : ∀ x ∈ A, x ≠ r → ∃ y, y ∈ A ∧ ZAdj x y ∧ G.dist r y < G.dist r x := by
    intro x hx hxr
    have key : ∀ y, Relation.ReflTransGen
        (fun a b => a ∈ (A : Set (Pt 2)) ∧ b ∈ (A : Set (Pt 2)) ∧ ZAdj a b) r y →
        G.Reachable r y := by
      intro y h
      induction h with
      | refl => rfl
      | tail _ hbc ih =>
        refine ih.trans (SimpleGraph.Adj.reachable ?_)
        rw [SimpleGraph.fromRel_adj]
        exact ⟨gridGraph.ne_of_adj hbc.2.2, Or.inl hbc⟩
    have hreach : G.Reachable r x := key x (hA r hr x hx)
    obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
    obtain ⟨y, hxy, q, hq⟩ := p.reverse.exists_eq_cons_of_ne hxr
    have hlen : p.length = q.length + 1 := by
      rw [← SimpleGraph.Walk.length_reverse, hq, SimpleGraph.Walk.length_cons]
    have hd : G.dist r y < G.dist r x := by
      have := SimpleGraph.dist_le q.reverse
      rw [SimpleGraph.Walk.length_reverse] at this
      omega
    rw [SimpleGraph.fromRel_adj] at hxy
    obtain ⟨-, h | h⟩ := hxy
    · exact ⟨y, h.2.1, h.2.2, hd⟩
    · exact ⟨y, h.1, zadj_symm h.2.2, hd⟩
  refine ⟨G.dist r, fun x => if h : x ∈ A ∧ x ≠ r then (hstep x h.1 h.2).choose else x, ?_⟩
  intro x hx hxr
  simp only [dif_pos (And.intro hx hxr)]
  exact (hstep x hx hxr).choose_spec

/-- The tree has `|A| - 1` edges. -/
lemma tree_card (A : Finset (Pt 2)) (r : Pt 2) (rk : Pt 2 → ℕ) (par : Pt 2 → Pt 2)
    (hpar : ∀ x ∈ A, x ≠ r → par x ∈ A ∧ ZAdj x (par x) ∧ rk (par x) < rk x) :
    ((A.erase r).image fun x => s(x, par x)).card = (A.erase r).card := by
  refine card_image_of_injOn fun x hx y hy hxy => ?_
  have hx' := hpar x (mem_of_mem_erase hx) (ne_of_mem_erase hx)
  have hy' := hpar y (mem_of_mem_erase hy) (ne_of_mem_erase hy)
  rcases Sym2.eq_iff.1 hxy with ⟨h, -⟩ | ⟨h1, h2⟩
  · exact h
  · exfalso
    have hx3 := hx'.2.2
    have hy3 := hy'.2.2
    rw [h2] at hx3
    rw [← h1] at hy3
    omega

/-- The sites `⋃ A i`. -/
def sites {ι : Type*} [Fintype ι] (A : ι → Finset (Pt 2)) : Finset (Pt 2) := univ.biUnion A

/-- A realization of the contracted graph: a spanning tree of each `A i` (root `r i`, parents
`par i` of smaller rank `rk i`) and, for each contracted edge `p`, a lattice edge from `ea p ∈ A p.1`
to `eb p ∈ A p.2`. -/
structure Realization {ι : Type*} [Fintype ι] (A : ι → Finset (Pt 2)) (W : Set ι) where
  r : ι → Pt 2
  rk : ι → Pt 2 → ℕ
  par : ι → Pt 2 → Pt 2
  ea : ι × ι → Pt 2
  eb : ι × ι → Pt 2
  hr : ∀ i, r i ∈ A i
  hpar : ∀ i, ∀ x ∈ A i, x ≠ r i → par i x ∈ A i ∧ ZAdj x (par i x) ∧ rk i (par i x) < rk i x
  hab : ∀ p ∈ contractEdges A W, ea p ∈ A p.1 ∧ eb p ∈ A p.2 ∧ ZAdj (ea p) (eb p)

lemma exists_realization {ι : Type*} [Fintype ι] (A : ι → Finset (Pt 2)) (W : Set ι)
    (hne : ∀ i, (A i).Nonempty) (hconn : ∀ i, ZConnected (A i : Set (Pt 2))) :
    Nonempty (Realization A W) := by
  choose r hr using hne
  choose rk par hpar using fun i => tree_exists (A i) (hconn i) (hr i)
  have he : ∀ p : ι × ι, ∃ ab : Pt 2 × Pt 2,
      p ∈ contractEdges A W → ab.1 ∈ A p.1 ∧ ab.2 ∈ A p.2 ∧ ZAdj ab.1 ab.2 := by
    intro p
    by_cases hp : p ∈ contractEdges A W
    · rw [contractEdges, mem_filter] at hp
      obtain ⟨-, -, -, a, ha, b, hb, hab⟩ := hp
      exact ⟨(a, b), fun _ => ⟨ha, hb, hab⟩⟩
    · exact ⟨(0, 0), fun h => absurd h hp⟩
  choose ab hab using he
  exact ⟨⟨r, rk, par, fun p => (ab p).1, fun p => (ab p).2, hr, hpar, hab⟩⟩

lemma mem_contractEdges {ι : Type*} [Fintype ι] {A : ι → Finset (Pt 2)} {W : Set ι} {p : ι × ι}
    (hp : p ∈ contractEdges A W) :
    p.1 ∈ W ∧ p.2 ∉ W ∧ ∃ a ∈ A p.1, ∃ b ∈ A p.2, ZAdj a b := by
  rw [contractEdges, mem_filter] at hp
  exact hp.2

/-- A box containing the four squares at every site of `V`. -/
lemma exists_margin (V : Finset (Pt 2)) :
    ∃ N, ∀ x ∈ V, ∀ y, leftFace x y ∈ box N ∧ rightFace x y ∈ box N := by
  refine ⟨V.sup (fun x => (x 0).natAbs + (x 1).natAbs) + 1, fun x hx y => ?_⟩
  have hle : (x 0).natAbs + (x 1).natAbs ≤ V.sup (fun x => (x 0).natAbs + (x 1).natAbs) :=
    le_sup (f := fun x => (x 0).natAbs + (x 1).natAbs) hx
  have hnear : ∀ z : Pt 2, (z = x ∨ z = x - e₁ ∨ z = x - e₂ ∨ z = x - e₁ - e₂) →
      z ∈ box (V.sup (fun x => (x 0).natAbs + (x 1).natAbs) + 1) := by
    intro z hz
    simp only [box, Fintype.mem_piFinset, mem_Icc]
    intro i
    rcases hz with rfl | rfl | rfl | rfl <;> fin_cases i <;> simp [unitVec] <;> omega
  exact ⟨hnear _ (faces_near x y).1, hnear _ (faces_near x y).2⟩

lemma zero_mem_box (N : ℕ) : (0 : Pt 2) ∈ box N := by
  simp [box, Fintype.mem_piFinset]

lemma one_le_numComps {ι : Type*} [Fintype ι] (A : ι → Finset (Pt 2)) (hne : ∀ i, (A i).Nonempty)
    (hv : 3 ≤ Fintype.card ι) (K : Finset (Sym2 (Pt 2))) : 1 ≤ numComps (sites A) K := by
  obtain ⟨i⟩ : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨x, hx⟩ := hne i
  exact card_pos.2 ⟨_, mem_image_of_mem _ (mem_biUnion.2 ⟨i, mem_univ _, hx⟩)⟩

lemma card_filter_mem_pair (U : Finset (Pt 2)) {a b : Pt 2} (hab : a ≠ b) :
    (U.filter (· ∈ s(a, b))).card = (if a ∈ U then 1 else 0) + (if b ∈ U then 1 else 0) := by
  rw [card_filter]
  have : ∀ q, (if q ∈ s(a, b) then 1 else 0) =
      (if a = q then 1 else 0) + (if b = q then 1 else 0) := by
    intro q
    by_cases h1 : a = q
    · subst h1; simp [hab.symm]
    · by_cases h2 : b = q
      · subst h2; simp [h1]
      · simp [Sym2.mem_iff, h1, h2, Ne.symm h1, Ne.symm h2]
  simp_rw [this, sum_add_distrib, sum_ite_eq]

namespace Realization

variable {ι : Type*} [Fintype ι] {A : ι → Finset (Pt 2)} {W : Set ι} (R : Realization A W)

/-- The tree of `A i`. -/
def T (i : ι) : Finset (Sym2 (Pt 2)) := ((A i).erase (R.r i)).image fun x => s(x, R.par i x)

/-- The lattice edge realizing the contracted edge `p`. -/
def ε (p : ι × ι) : Sym2 (Pt 2) := s(R.ea p, R.eb p)

/-- The realization `K = ⋃ T_i ∪ {ε_p}`. -/
def K : Finset (Sym2 (Pt 2)) := univ.biUnion R.T ∪ (contractEdges A W).image R.ε

lemma mem_T {i : ι} {e : Sym2 (Pt 2)} (he : e ∈ R.T i) :
    ∃ x ∈ A i, R.par i x ∈ A i ∧ ZAdj x (R.par i x) ∧ e = s(x, R.par i x) := by
  obtain ⟨x, hx, rfl⟩ := mem_image.1 he
  have h := R.hpar i x (mem_of_mem_erase hx) (ne_of_mem_erase hx)
  exact ⟨x, mem_of_mem_erase hx, h.1, h.2.1, rfl⟩

lemma mem_K {e : Sym2 (Pt 2)} (he : e ∈ R.K) :
    (∃ i, e ∈ R.T i) ∨ ∃ p ∈ contractEdges A W, e = R.ε p := by
  rcases mem_union.1 he with h | h
  · obtain ⟨i, -, hi⟩ := mem_biUnion.1 h; exact Or.inl ⟨i, hi⟩
  · obtain ⟨p, hp, rfl⟩ := mem_image.1 h; exact Or.inr ⟨p, hp, rfl⟩

lemma K_grid : ∀ e ∈ R.K, e ∈ gridGraph.edgeSet := by
  intro e he
  rcases R.mem_K he with ⟨i, hi⟩ | ⟨p, hp, rfl⟩
  · obtain ⟨x, -, -, hx, rfl⟩ := R.mem_T hi; exact hx
  · exact (R.hab p hp).2.2

lemma mem_sites {i : ι} {x : Pt 2} (hx : x ∈ A i) : x ∈ sites A :=
  mem_biUnion.2 ⟨i, mem_univ _, hx⟩

lemma K_sites : ∀ e ∈ R.K, ∀ q ∈ e, q ∈ sites A := by
  intro e he q hq
  rcases R.mem_K he with ⟨i, hi⟩ | ⟨p, hp, rfl⟩
  · obtain ⟨x, hx, hpx, -, rfl⟩ := R.mem_T hi
    rcases Sym2.mem_iff.1 hq with rfl | rfl
    exacts [mem_sites hx, mem_sites hpx]
  · rcases Sym2.mem_iff.1 hq with rfl | rfl
    exacts [mem_sites (R.hab p hp).1, mem_sites (R.hab p hp).2.1]

omit [Fintype ι] in
lemma idx_eq (hdisj : Pairwise fun i j => Disjoint (A i) (A j)) {x : Pt 2} {i j : ι}
    (hi : x ∈ A i) (hj : x ∈ A j) : i = j := by
  by_contra h; exact disjoint_left.1 (hdisj h) hi hj

lemma ε_injOn (hdisj : Pairwise fun i j => Disjoint (A i) (A j)) :
    Set.InjOn R.ε (contractEdges A W) := by
  intro p hp p' hp' h
  have h1 := R.hab p hp
  have h2 := R.hab p' hp'
  have hW := mem_contractEdges hp
  have hW' := mem_contractEdges hp'
  rcases Sym2.eq_iff.1 h with ⟨ha, hb⟩ | ⟨ha, -⟩
  · rw [ha] at h1; rw [hb] at h1
    exact Prod.ext (idx_eq hdisj h1.1 h2.1) (idx_eq hdisj h1.2.1 h2.2.1)
  · rw [ha] at h1
    exact absurd (idx_eq hdisj h1.1 h2.2.1 ▸ hW.1) hW'.2.1

lemma card_K (hdisj : Pairwise fun i j => Disjoint (A i) (A j)) :
    R.K.card + Fintype.card ι = (sites A).card + (contractEdges A W).card := by
  have hT : ((univ : Finset ι) : Set ι).PairwiseDisjoint R.T := by
    intro i _ j _ hij
    refine disjoint_left.2 fun e hi hj => hij ?_
    obtain ⟨x, hx, -, -, rfl⟩ := R.mem_T hi
    obtain ⟨y, hy, hpy, -, he⟩ := R.mem_T hj
    have : x ∈ A j := by
      rcases Sym2.mem_iff.1 (he ▸ Sym2.mem_mk_left x (R.par i x)) with rfl | rfl
      exacts [hy, hpy]
    exact idx_eq hdisj hx this
  have hTE : Disjoint (univ.biUnion R.T) ((contractEdges A W).image R.ε) := by
    refine disjoint_left.2 fun e h1 h2 => ?_
    obtain ⟨i, -, hi⟩ := mem_biUnion.1 h1
    obtain ⟨p, hp, rfl⟩ := mem_image.1 h2
    obtain ⟨x, hx, hpx, -, he⟩ := R.mem_T hi
    have hin : ∀ q ∈ R.ε p, q ∈ A i := by
      intro q hq; rw [he] at hq
      rcases Sym2.mem_iff.1 hq with rfl | rfl
      exacts [hx, hpx]
    have h1 := idx_eq hdisj (R.hab p hp).1 (hin _ (Sym2.mem_mk_left _ _))
    have h2 := idx_eq hdisj (R.hab p hp).2.1 (hin _ (Sym2.mem_mk_right _ _))
    have hW := mem_contractEdges hp
    exact hW.2.1 (h2 ▸ h1.symm ▸ hW.1)
  have hA : ((univ : Finset ι) : Set ι).PairwiseDisjoint A := fun i _ j _ hij => hdisj hij
  rw [K, card_union_of_disjoint hTE, card_biUnion hT, card_image_of_injOn (R.ε_injOn hdisj),
    sites, card_biUnion hA, Fintype.card, card_eq_sum_ones univ]
  have : ∀ i, (R.T i).card + 1 = (A i).card := fun i => by
    rw [T, tree_card _ _ _ _ (R.hpar i), card_erase_add_one (R.hr i)]
  simp only [← this, sum_add_distrib]
  omega

/-- Step 4: a face has at least four contracted edges on its boundary, if there are two faces. -/
lemma face_four (hdisj : Pairwise fun i j => Disjoint (A i) (A j)) {N : ℕ}
    (hN : ∀ x ∈ sites A, ∀ y, leftFace x y ∈ box N ∧ rightFace x y ∈ box N)
    (h2 : 2 ≤ numFaces (box N) R.K) {z : Pt 2} (hz : z ∈ box N) :
    4 ≤ ((contractEdges A W).filter fun p =>
      Sep (faceSet (box N) R.K ((dualGraph (box N) R.K).connectedComponentMk z)) (R.ε p)).card := by
  set G := dualGraph (box N) R.K
  set X := faceSet (box N) R.K (G.connectedComponentMk z)
  let S := R.K.filter (Sep X)
  obtain ⟨z₁, hz₁, hne⟩ : ∃ z₁ ∈ box N, G.connectedComponentMk z ≠ G.connectedComponentMk z₁ := by
    by_contra h
    push Not at h
    have hsub : (box N).image G.connectedComponentMk ⊆ {G.connectedComponentMk z} := by
      intro c hc
      obtain ⟨w, hw, rfl⟩ := mem_image.1 hc
      rw [mem_singleton, h w hw]
    have := card_le_card hsub
    rw [card_singleton] at this
    have h2' : 2 ≤ ((box N).image G.connectedComponentMk).card := h2
    omega
  have hev : ∀ q ∈ sites A, Even (deg S q) := fun q hq => vertex_even R.K_grid (hN q hq) _
  obtain ⟨e₀, he₀K, he₀⟩ := bd_nonempty N R.K hz hz₁ hne
  have he₀S : e₀ ∈ S := mem_filter.2 ⟨he₀K, he₀⟩
  refine bip_four W _ (fun p hp => ?_) ?_ fun i => ?_
  · have := mem_contractEdges (mem_filter.1 hp).1; exact ⟨this.1, this.2.1⟩
  · by_contra hPe
    have hST : ∀ e ∈ S, ∃ i, e ∈ R.T i := by
      intro e he
      rcases R.mem_K (mem_filter.1 he).1 with h | ⟨p, hp, rfl⟩
      · exact h
      · exact absurd ⟨p, mem_filter.2 ⟨hp, (mem_filter.1 he).2⟩⟩ hPe
    obtain ⟨i, hi⟩ := hST e₀ he₀S
    have hSi := forest_even (A i) (R.r i) (R.rk i) (R.par i) (R.hpar i) (S.filter (· ∈ R.T i))
      (fun e he => (mem_filter.1 he).2) (fun q hq => ?_)
    · have : e₀ ∈ S.filter (· ∈ R.T i) := mem_filter.2 ⟨he₀S, hi⟩
      rw [hSi] at this; exact absurd this (notMem_empty _)
    · have : (S.filter (· ∈ R.T i)).filter (q ∈ ·) = S.filter (q ∈ ·) := by
        ext e
        simp only [mem_filter]
        refine ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, ?_⟩, h.2⟩⟩
        obtain ⟨j, hj⟩ := hST e h.1
        obtain ⟨x, hx, hpx, -, rfl⟩ := R.mem_T hj
        have : q ∈ A j := by rcases Sym2.mem_iff.1 h.2 with rfl | rfl <;> assumption
        rwa [idx_eq hdisj hq this]
      rw [deg, this]; exact hev q (mem_sites hq)
  · have hcut := cut_parity (A i) S
    have hsum : (∑ q ∈ A i, deg S q) % 2 = 0 := by
      rw [sum_nat_mod, sum_eq_zero fun q hq => Nat.even_iff.1 (hev q (mem_sites hq)),
        Nat.zero_mod]
    have hset : S.filter (fun e => ((A i).filter (· ∈ e)).card = 1) =
        (((contractEdges A W).filter fun p => Sep X (R.ε p)).filter
          fun p => p.1 = i ∨ p.2 = i).image R.ε := by
      ext e
      simp only [S, mem_filter, mem_image]
      constructor
      · rintro ⟨⟨heK, heX⟩, hc⟩
        rcases R.mem_K heK with ⟨j, hj⟩ | ⟨p, hp, rfl⟩
        · exfalso
          obtain ⟨x, hx, hpx, hadj, rfl⟩ := R.mem_T hj
          rw [card_filter_mem_pair _ (gridGraph.ne_of_adj hadj)] at hc
          by_cases hij : i = j
          · subst hij; simp [hx, hpx] at hc
          · have h1 : x ∉ A i := fun h => hij (idx_eq hdisj h hx)
            have h2 : R.par j x ∉ A i := fun h => hij (idx_eq hdisj h hpx)
            simp [h1, h2] at hc
        · refine ⟨p, ⟨⟨hp, heX⟩, ?_⟩, rfl⟩
          have h := R.hab p hp
          rw [ε, card_filter_mem_pair _ (gridGraph.ne_of_adj h.2.2)] at hc
          by_cases h1 : R.ea p ∈ A i
          · exact Or.inl (idx_eq hdisj h.1 h1)
          · by_cases h2 : R.eb p ∈ A i
            · exact Or.inr (idx_eq hdisj h.2.1 h2)
            · simp [h1, h2] at hc
      · rintro ⟨p, ⟨⟨hp, heX⟩, hpi⟩, rfl⟩
        refine ⟨⟨mem_union_right _ (mem_image_of_mem _ hp), heX⟩, ?_⟩
        have h := R.hab p hp
        have hW := mem_contractEdges hp
        have hne : p.1 ≠ p.2 := fun h' => hW.2.1 (h' ▸ hW.1)
        rw [ε, card_filter_mem_pair _ (gridGraph.ne_of_adj h.2.2)]
        rcases hpi with rfl | rfl
        · have : R.eb p ∉ A p.1 := fun h' => hne (idx_eq hdisj h' h.2.1)
          simp [h.1, this]
        · have : R.ea p ∉ A p.2 := fun h' => hne (idx_eq hdisj h.1 h')
          simp [h.2.1, this]
    rw [hset, card_image_of_injOn ((R.ε_injOn hdisj).mono
      (coe_subset.2 fun p hp => (mem_filter.1 (mem_filter.1 hp).1).1))] at hcut
    exact Nat.even_iff.2 (by omega)

/-- Step 4: `4F ≤ 2e` if there are two faces. -/
lemma faces_le (hdisj : Pairwise fun i j => Disjoint (A i) (A j)) {N : ℕ}
    (hN : ∀ x ∈ sites A, ∀ y, leftFace x y ∈ box N ∧ rightFace x y ∈ box N)
    (h2 : 2 ≤ numFaces (box N) R.K) :
    2 * numFaces (box N) R.K ≤ (contractEdges A W).card := by
  set G := dualGraph (box N) R.K
  have h4 : ∀ c ∈ (box N).image G.connectedComponentMk,
      4 ≤ ((contractEdges A W).filter fun p => Sep (faceSet (box N) R.K c) (R.ε p)).card := by
    intro c hc
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hc
    exact R.face_four hdisj hN h2 hz
  have hsum : ∑ c ∈ (box N).image G.connectedComponentMk,
      ((contractEdges A W).filter fun p => Sep (faceSet (box N) R.K c) (R.ε p)).card ≤
      2 * (contractEdges A W).card := by
    simp only [card_filter]
    rw [sum_comm, mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun p hp => ?_
    rw [← card_filter]
    exact sep_count_le_two _ _ (R.hab p hp).2.2
  have := sum_le_sum h4
  rw [sum_const, smul_eq_mul] at this
  have hF : numFaces (box N) R.K = ((box N).image G.connectedComponentMk).card := rfl
  omega

end Realization

end EulerAux

/-- **Euler's bound for planar bipartite graphs**, for the contracted graph of Lemma 5.1, Step 2:
if `A i` (`i ∈ ι`, at least three of them) are pairwise disjoint, nonempty, finite, connected sets of
sites of `ℤ²`, then the bipartite graph with an edge from `i ∈ W` to `j ∉ W` when `A i` and `A j` are
adjacent has at most `2v - 4` edges, `v = |ι|`. -/
theorem planar_bipartite_bound {ι : Type*} [Fintype ι] (A : ι → Finset (Pt 2))
    (hne : ∀ i, (A i).Nonempty) (hconn : ∀ i, ZConnected (A i : Set (Pt 2)))
    (hdisj : Pairwise fun i j => Disjoint (A i) (A j)) (W : Set ι)
    (hv : 3 ≤ Fintype.card ι) :
    (contractEdges A W).card + 4 ≤ 2 * Fintype.card ι := by
  classical
  obtain ⟨R⟩ := EulerAux.exists_realization A W hne hconn
  obtain ⟨N, hN⟩ := EulerAux.exists_margin (EulerAux.sites A)
  have hE := EulerAux.euler_ineq (B := EulerAux.box N) ⟨0, EulerAux.zero_mem_box N⟩ R.K
    R.K_grid R.K_sites hN
  have hC := EulerAux.one_le_numComps A hne hv R.K
  have hcard := R.card_K hdisj
  by_cases h2 : 2 ≤ EulerAux.numFaces (EulerAux.box N) R.K
  · have := R.faces_le hdisj hN h2
    omega
  · omega

end StationaryHarmonic.Planarity
