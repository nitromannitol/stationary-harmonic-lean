import StationaryHarmonic.Lattice.Coercive.Cycles

/-!
# Forests and closed walks in `G/ℤ^d` (helpers for `Lattice/Coercive.lean`)

Helpers for the matrix-tree proof of Lemma 4.1:

* `exists_forest`: "every cycle `C` of `G/ℤ^d` is the only cycle of a cycle-rooted spanning forest
  `F`, obtained by adding edges that join the other vertices to `C` without creating cycles". Since
  `G` is connected, every vertex of `G/ℤ^d` reaches `C`; out of each vertex off `C` we choose an edge
  that decreases the distance to `C`, so the vertices off `C` are not on cycles.
* `QWalk`, `exists_walk`, `closed_walk_split`: "a path in `G` from `(0,1)` to `(e_j,1)` projects to a
  closed walk in `G/ℤ^d`, which splits into cycles whose displacements add up to `e_j`" (split at a
  repeated vertex; a backtrack `e, qRev e` has displacement `0`).
-/

noncomputable section

open Finset Function

namespace StationaryHarmonic.Lattice.CoerciveAux

variable {d : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ### A spanning forest towards a set of vertices -/

/-- `i` reaches `T` in at most `n` steps of `G/ℤ^d`. -/
def nearT (G : Network d ι) (T : Finset ι) : ℕ → ι → Prop
  | 0, i => i ∈ T
  | n + 1, i => nearT G T n i ∨ ∃ e ∈ qEdges G, e.1 = i ∧ nearT G T n e.2.2

variable {G : Network d ι}

omit [DecidableEq ι] in
/-- An edge of `G` projects to a directed edge of `G/ℤ^d`. -/
theorem edge_of_adj {u v : Pt d × ι} (h : G.Adj u v) : (u.2, v.1 - u.1, v.2) ∈ qEdges G :=
  (mem_qEdges G).2 h

omit [DecidableEq ι] in
/-- Since `G` is connected, every vertex of `G/ℤ^d` reaches `T` (nonempty). -/
theorem nearT_exists (hG : G.Connected) {T : Finset ι} {k : ι} (hk : k ∈ T) (i : ι) :
    ∃ n, nearT G T n i := by
  have key : ∀ u v : Pt d × ι, Relation.ReflTransGen G.Adj u v → v.2 ∈ T →
      ∃ n, nearT G T n u.2 := by
    intro u v huv hv
    induction huv using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨0, hv⟩
    | head hac _ ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, Or.inr ⟨_, edge_of_adj hac, rfl, hn⟩⟩
  exact key (0, i) (0, k) (hG _ _) hk

/-- A choice of one edge out of every vertex, given by `f` on `T`, under which the vertices off `T`
are not periodic (they flow into `T`). -/
theorem exists_forest (hG : G.Connected) {T : Finset ι} (hT : T.Nonempty)
    (f : ι → ι × Pt d × ι) (hf : ∀ i ∈ T, f i ∈ qEdges G ∧ (f i).1 = i ∧ (f i).2.2 ∈ T) :
    ∃ σ ∈ crsfChoices G, (∀ i ∈ T, σ i = f i) ∧ ∀ j ∉ T, j ∉ periodicPts (crsfSucc σ) := by
  classical
  obtain ⟨k, hk⟩ := hT
  have hex := nearT_exists hG hk
  set dist : ι → ℕ := fun i => Nat.find (hex i) with hdist
  have hstep : ∀ i ∉ T, ∃ e ∈ qEdges G, e.1 = i ∧ dist e.2.2 < dist i := by
    intro i hi
    have hs := Nat.find_spec (hex i)
    obtain ⟨n, hn⟩ : ∃ n, Nat.find (hex i) = n + 1 := by
      refine Nat.exists_eq_succ_of_ne_zero fun h0 => hi ?_
      rw [h0] at hs
      exact hs
    have hmin := Nat.find_min (hex i) (show n < Nat.find (hex i) by omega)
    rw [hn] at hs
    rcases hs with hs | ⟨e, he, he1, hen⟩
    · exact absurd hs hmin
    · refine ⟨e, he, he1, ?_⟩
      simp only [hdist]
      exact lt_of_le_of_lt (Nat.find_min' (hex _) hen) (by omega)
  set σ : ι → ι × Pt d × ι := fun i => if hi : i ∈ T then f i else (hstep i hi).choose with hσdef
  have hσT : ∀ i ∈ T, σ i = f i := fun i hi => by simp only [hσdef, dif_pos hi]
  have hσN : ∀ i (hi : i ∉ T), σ i = (hstep i hi).choose := fun i hi => by
    simp only [hσdef, dif_neg hi]
  refine ⟨σ, ?_, hσT, ?_⟩
  · rw [mem_crsfChoices]
    intro i
    by_cases hi : i ∈ T
    · rw [hσT i hi]; exact ⟨(hf i hi).1, (hf i hi).2.1⟩
    · rw [hσN i hi]
      exact ⟨(hstep i hi).choose_spec.1, (hstep i hi).choose_spec.2.1⟩
  · set s := crsfSucc σ
    have hsT : ∀ i ∈ T, s i ∈ T := fun i hi => by
      simp only [s, crsfSucc, hσT i hi]; exact (hf i hi).2.2
    have hsN : ∀ i ∉ T, dist (s i) < dist i := fun i hi => by
      simp only [s, crsfSucc, hσN i hi]; exact (hstep i hi).choose_spec.2.2
    intro j hj hper
    have key : ∀ m, s^[m] j ∉ T → dist (s^[m] j) + m ≤ dist j := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        have hm' : s^[m] j ∉ T := by
          intro h
          apply hm
          rw [iterate_succ_apply']
          exact hsT _ h
        have h1 := ih hm'
        have h2 := hsN _ hm'
        rw [iterate_succ_apply']
        omega
    obtain ⟨n, hn, hjn⟩ := mem_periodicPts.1 hper
    have hjm : s^[n * (dist j + 1)] j = j := hjn.mul_const (dist j + 1)
    have h1 := key (n * (dist j + 1)) (by rw [hjm]; exact hj)
    rw [hjm] at h1
    have : 0 < n * (dist j + 1) := Nat.mul_pos hn (Nat.succ_pos _)
    omega

/-! ### Walks in `G/ℤ^d` -/

/-- A walk in `G/ℤ^d` from `i` to `k` along the directed edges of the list. -/
inductive QWalk (G : Network d ι) : ι → List (ι × Pt d × ι) → ι → Prop
  | nil (i : ι) : QWalk G i [] i
  | cons {i k : ι} {e : ι × Pt d × ι} {W : List (ι × Pt d × ι)} :
      e ∈ qEdges G → e.1 = i → QWalk G e.2.2 W k → QWalk G i (e :: W) k

omit [DecidableEq ι] in
theorem qWalk_append {i k : ι} {L M : List (ι × Pt d × ι)} :
    QWalk G i (L ++ M) k ↔ ∃ m, QWalk G i L m ∧ QWalk G m M k := by
  induction L generalizing i with
  | nil =>
    simp only [List.nil_append]
    constructor
    · intro h; exact ⟨i, .nil i, h⟩
    · rintro ⟨m, hm, h⟩
      cases hm
      exact h
  | cons e L ih =>
    constructor
    · intro h
      cases h with
      | cons he he1 hW =>
        obtain ⟨m, h1, h2⟩ := ih.1 hW
        exact ⟨m, .cons he he1 h1, h2⟩
    · rintro ⟨m, h1, h2⟩
      cases h1 with
      | cons he he1 hW => exact .cons he he1 (ih.2 ⟨m, hW, h2⟩)

omit [DecidableEq ι] in
theorem QWalk.mem {i k : ι} {W : List (ι × Pt d × ι)} (h : QWalk G i W k) :
    ∀ e ∈ W, e ∈ qEdges G := by
  induction h with
  | nil => simp
  | cons he _ _ ih =>
    intro e' he'
    rcases List.mem_cons.1 he' with rfl | h'
    · exact he
    · exact ih e' h'

omit [DecidableEq ι] in
theorem QWalk.isChain {i k : ι} {W : List (ι × Pt d × ι)} (h : QWalk G i W k) :
    List.IsChain (fun e e' : ι × Pt d × ι => e.2.2 = e'.1) W := by
  induction h with
  | nil => exact List.IsChain.nil
  | cons _ _ hW ih =>
    cases hW with
    | nil => exact List.IsChain.singleton _
    | cons _ he1' _ => exact List.IsChain.cons_cons he1'.symm ih

omit [DecidableEq ι] in
theorem QWalk.head_fst {i k : ι} {W : List (ι × Pt d × ι)} (h : QWalk G i W k) (hW : W ≠ []) :
    (W.head hW).1 = i := by
  cases h with
  | nil => exact absurd rfl hW
  | cons _ he1 _ => exact he1

omit [DecidableEq ι] in
theorem QWalk.getLast_snd {i k : ι} {W : List (ι × Pt d × ι)} (h : QWalk G i W k)
    (hW : W ≠ []) : (W.getLast hW).2.2 = k := by
  induction h with
  | nil => exact absurd rfl hW
  | cons _ _ hW' ih =>
    cases hW' with
    | nil => rfl
    | cons he' he1' hW'' => rw [List.getLast_cons (List.cons_ne_nil _ _)]; exact ih _

omit [Fintype ι] [DecidableEq ι] in
theorem qDisp_append (L M : List (ι × Pt d × ι)) : qDisp (L ++ M) = qDisp L + qDisp M := by
  simp [qDisp, List.map_append, List.sum_append]

omit [DecidableEq ι] in
/-- A path in `G` projects to a walk in `G/ℤ^d` with the same displacement. -/
theorem exists_walk {u v : Pt d × ι} (h : Relation.ReflTransGen G.Adj u v) :
    ∃ W, QWalk G u.2 W v.2 ∧ qDisp W = v.1 - u.1 := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[], .nil _, by simp [qDisp]⟩
  | head hac _ ih =>
    obtain ⟨W, hW, hd⟩ := ih
    refine ⟨_ :: W, .cons (edge_of_adj hac) rfl hW, ?_⟩
    simp only [qDisp, List.map_cons, List.sum_cons] at hd ⊢
    rw [hd]
    abel

/-- A list whose image is not `Nodup` has two entries with the same image. -/
theorem exists_split {α β : Type*} (f : α → β) :
    ∀ W : List α, ¬(W.map f).Nodup →
      ∃ L1 x L2 y L3, W = L1 ++ x :: L2 ++ y :: L3 ∧ f x = f y
  | [], h => absurd List.nodup_nil h
  | e :: W, h => by
    rw [List.map_cons, List.nodup_cons, not_and_or, not_not] at h
    rcases h with h | h
    · obtain ⟨y, hy, hfy⟩ := List.mem_map.1 h
      obtain ⟨L2, L3, rfl⟩ := List.mem_iff_append.1 hy
      exact ⟨[], e, L2, y, L3, by simp, hfy.symm⟩
    · obtain ⟨L1, x, L2, y, L3, rfl, hxy⟩ := exists_split f W h
      exact ⟨e :: L1, x, L2, y, L3, by simp, hxy⟩

/-- A closed walk in `G/ℤ^d` splits into cycles whose displacements add up to its displacement. -/
theorem closed_walk_split (n : ℕ) :
    ∀ (i : ι) (W : List (ι × Pt d × ι)), W.length ≤ n → QWalk G i W i →
      ∃ cs : List (List (ι × Pt d × ι)), (∀ w ∈ cs, IsQCycle G w) ∧
        (cs.map qDisp).sum = qDisp W := by
  induction n with
  | zero =>
    intro i W hn _
    obtain rfl : W = [] := List.length_eq_zero_iff.1 (by omega)
    exact ⟨[], by simp, by simp [qDisp]⟩
  | succ n ih =>
    intro i W hn hW
    by_cases hnil : W = []
    · subst hnil
      exact ⟨[], by simp, by simp [qDisp]⟩
    by_cases hnd : (W.map Prod.fst).Nodup
    · by_cases hback : ∃ e e', W = [e, e'] ∧ e' = qRev e
      · obtain ⟨e, e', rfl, rfl⟩ := hback
        exact ⟨[], by simp, by simp [qDisp, qRev]⟩
      · refine ⟨[W], ?_, by simp⟩
        intro w hw
        rw [List.mem_singleton] at hw
        subst hw
        exact { ne_nil := hnil
                mem := hW.mem
                chain := hW.isChain
                close := by rw [hW.getLast_snd hnil, hW.head_fst hnil]
                nodup := hnd
                not_back := fun e e' h h' => hback ⟨e, e', h, h'⟩ }
    · obtain ⟨L1, x, L2, y, L3, rfl, hxy⟩ := exists_split Prod.fst W hnd
      obtain ⟨b, h12, h3⟩ := qWalk_append.1 hW
      obtain ⟨a, h1, h2⟩ := qWalk_append.1 h12
      have ha : x.1 = a := h2.head_fst (List.cons_ne_nil _ _)
      have hb : y.1 = b := h3.head_fst (List.cons_ne_nil _ _)
      have h2' : QWalk G x.1 (x :: L2) x.1 := by
        rw [ha]; rw [← hb, ← hxy, ha] at h2; exact h2
      have h13 : QWalk G i (L1 ++ y :: L3) i := by
        refine qWalk_append.2 ⟨a, h1, ?_⟩
        rw [← ha, hxy, hb]; exact h3
      simp only [List.length_append, List.length_cons] at hn
      obtain ⟨cs1, hc1, hs1⟩ := ih x.1 (x :: L2) (by simp; omega) h2'
      obtain ⟨cs2, hc2, hs2⟩ := ih i (L1 ++ y :: L3) (by simp; omega) h13
      refine ⟨cs1 ++ cs2, fun w hw => ?_, ?_⟩
      · rcases List.mem_append.1 hw with hw | hw
        · exact hc1 w hw
        · exact hc2 w hw
      · rw [List.map_append, List.sum_append, hs1, hs2, qDisp_append, qDisp_append,
          qDisp_append]
        abel

end StationaryHarmonic.Lattice.CoerciveAux
