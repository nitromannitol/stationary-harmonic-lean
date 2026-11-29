import StationaryHarmonic.Lattice.PlanarPeriodic.CoreParity.Corner

/-!
# The 3-connected core: two planarity lemmas

Both are proved as `drawingRotation_separatesCycles` is: the crossing parity with respect to
the polygon of a closed walk is constant on the corners of a face, and, going around a vertex `x`
from corner to corner, it changes exactly when the edge crossed belongs to the closed walk.

* `cross`: two neighbours of `x` separated at `x` by the two edges of a cycle through `x` are not
  joined by a walk avoiding the cycle.
* `face_corners`: if a face of the rotation of the drawing passes through `x` at the corners of
  `(p₁, x)` and `(p₂, x)`, then `x` separates the neighbours of `x` strictly after `p₁` up to `p₂`
  from those after `p₂` up to `p₁`.

`idx x a w` is the number of steps from `a` to `w` in the rotation at `x` (positive, so
`idx x a a` is the degree of `x`).
-/

noncomputable section

open Finset

namespace StationaryHarmonic.Lattice.PlanarPeriodic.CoreAux

variable {V : Type} (G : PeriodicPlaneGraph V)

/-- The number of steps (at least one) from `a` to `w` in the rotation at `x`. -/
def idx (x a w : V) : ℕ := sInf {k | 0 < k ∧ (drawSucc G x)^[k] a = w}

variable {G}

namespace CoreParityAux

theorem iter_adj {x a : V} (ha : G.graph.Adj x a) (k : ℕ) :
    G.graph.Adj x ((drawSucc G x)^[k] a) := by
  induction k with
  | zero => exact ha
  | succ k ih => rw [Function.iterate_succ_apply']; exact (RotAux.drawSucc_spec G ih).1

theorem idx_spec {x a w : V} (ha : G.graph.Adj x a) (hw : G.graph.Adj x w) :
    0 < idx G x a w ∧ (drawSucc G x)^[idx G x a w] a = w := by
  obtain ⟨k, hk⟩ := (drawingRotation G).cycle (RotAux.drawSucc_spec G ha).1 hw
  have hne : {k | 0 < k ∧ (drawSucc G x)^[k] a = w}.Nonempty :=
    ⟨k + 1, Nat.succ_pos k, by rw [Function.iterate_succ_apply]; exact hk⟩
  exact Nat.sInf_mem hne

theorem idx_le {x a w : V} {k : ℕ} (hk : 0 < k) (h : (drawSucc G x)^[k] a = w) :
    idx G x a w ≤ k :=
  Nat.sInf_le ⟨hk, h⟩

private theorem iter_inj {x p q : V} (hp : G.graph.Adj x p) (hq : G.graph.Adj x q) (i : ℕ)
    (h : (drawSucc G x)^[i] p = (drawSucc G x)^[i] q) : p = q := by
  induction i with
  | zero => exact h
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
    exact ih ((drawingRotation G).succ_injOn x (iter_adj hp i) (iter_adj hq i) h)

/-- The rotation at `x` takes distinct values from `a` up to `w ≠ a`. -/
theorem iter_ne {x a w : V} (ha : G.graph.Adj x a) (hw : G.graph.Adj x w) (hwa : w ≠ a)
    {i j : ℕ} (hij : i < j) (hj : j ≤ idx G x a w) :
    (drawSucc G x)^[i] a ≠ (drawSucc G x)^[j] a := by
  intro h
  have hs : (drawSucc G x)^[j - i] a = a := by
    refine (iter_inj (iter_adj ha _) ha i ?_)
    rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hij.le]; exact h.symm
  obtain ⟨hn, hnw⟩ := idx_spec ha hw
  set n := idx G x a w
  have hns : (drawSucc G x)^[n - (j - i)] a = w := by
    conv_lhs => rw [← hs, ← Function.iterate_add_apply]
    rw [Nat.sub_add_cancel (by omega)]; exact hnw
  by_cases hsn : j - i = n
  · rw [hsn] at hs; exact hwa (hnw.symm.trans hs)
  · have := idx_le (by omega) hns; omega

open Classical in
/-- **Counting the flips** of the corner parity from `a` up to `w`, when only `s` flips. -/
theorem count {x a w s t : V} (ha : G.graph.Adj x a) (hw : G.graph.Adj x w)
    (hs : G.graph.Adj x s) (hwa : w ≠ a) {c : V → ZMod 2}
    (hstep : ∀ y, G.graph.Adj x y → c (drawSucc G x y) =
      c y + if drawSucc G x y = s ∨ drawSucc G x y = t then 1 else 0)
    (ht : ∀ m, 0 < m → m ≤ idx G x a w → (drawSucc G x)^[m] a ≠ t) :
    ∀ m ≤ idx G x a w, c ((drawSucc G x)^[m] a) = c a + if idx G x a s ≤ m then 1 else 0 := by
  obtain ⟨hs0, hss⟩ := idx_spec ha hs
  intro m
  induction m with
  | zero => intro _; rw [if_neg (by omega), add_zero]; rfl
  | succ m ih =>
    intro hm
    have hiff : (drawSucc G x)^[m + 1] a = s ↔ idx G x a s = m + 1 := by
      constructor
      · intro h
        have hle := idx_le (Nat.succ_pos m) h
        by_contra hne
        exact iter_ne ha hw hwa (i := idx G x a s) (j := m + 1) (by omega) hm (hss.trans h.symm)
      · intro h; rw [← h]; exact hss
    have e : (drawSucc G x)^[m + 1] a = drawSucc G x ((drawSucc G x)^[m] a) :=
      Function.iterate_succ_apply' _ _ _
    have hnt := ht (m + 1) (Nat.succ_pos m) hm
    have hcond : (drawSucc G x ((drawSucc G x)^[m] a) = s ∨
        drawSucc G x ((drawSucc G x)^[m] a) = t) ↔ idx G x a s = m + 1 := by
      rw [← e]; exact ⟨fun h => h.elim hiff.1 fun h' => absurd h' hnt, fun h => Or.inl (hiff.2 h)⟩
    rw [e, hstep _ (iter_adj ha m), ih (by omega)]
    simp only [hcond]
    split_ifs <;> first | omega | simp

end CoreParityAux

open CoreParityAux

/-- **A cycle through `x` separates its two sides at `x`.** -/
theorem cross {x : V} (C : G.graph.Walk x x) (hC : C.IsCycle) {u v : V} (hu : G.graph.Adj x u)
    (hv : G.graph.Adj x v) (huC : u ∉ C.support) (hvC : v ∉ C.support)
    (hsep : idx G x C.snd u < idx G x C.snd C.penultimate ∧
      idx G x C.snd C.penultimate < idx G x C.snd v)
    (P : G.graph.Walk u v) (hP : ∀ z ∈ P.support, z ∉ C.support) : False := by
  classical
  -- the walk `M` of `C` from `a = C.snd` to `b = C.penultimate`, avoiding `x`
  obtain ⟨ha, hb, haC, hbC, M, hMC, hxM⟩ : G.graph.Adj x C.snd ∧ G.graph.Adj x C.penultimate ∧
      C.snd ∈ C.support ∧ C.penultimate ∈ C.support ∧
      ∃ M : G.graph.Walk C.snd C.penultimate, (∀ z ∈ M.support, z ∈ C.support) ∧
        x ∉ M.support := by
    cases C with
    | nil => exact absurd rfl hC.ne_nil
    | cons h p =>
      have hpn : ¬ p.Nil := by intro hn; cases hn; exact h.ne rfl
      have hpP := ((SimpleGraph.Walk.cons_isCycle_iff p h).1 hC).1
      rw [SimpleGraph.Walk.snd_cons, SimpleGraph.Walk.penultimate_cons_of_not_nil _ _ hpn]
      refine ⟨h, (p.adj_penultimate hpn).symm, by simp, ?_, p.dropLast, ?_, ?_⟩
      · rw [SimpleGraph.Walk.support_cons]
        exact List.mem_cons_of_mem _ (List.dropLast_subset _ (p.penultimate_mem_dropLast_support hpn))
      · intro z hz
        rw [SimpleGraph.Walk.support_dropLast hpn] at hz
        rw [SimpleGraph.Walk.support_cons]
        exact List.mem_cons_of_mem _ (List.dropLast_subset _ hz)
      · rw [SimpleGraph.Walk.support_dropLast hpn]
        intro hx
        have hnd := hpP.support_nodup
        rw [← p.dropLast_support_concat] at hnd
        exact (List.nodup_append.1 hnd).2.2 x hx x (List.mem_singleton_self x) rfl
  obtain ⟨par, c, r, hr, hconst, -, hstep, harc⟩ :=
    corner_parity ha hb hC.snd_ne_penultimate M hxM
  have hua : u ≠ C.snd := fun h => huC (h ▸ haC)
  have hva : v ≠ C.snd := fun h => hvC (h ▸ haC)
  obtain ⟨pu, hpu, hpux, hpuc⟩ := harc u hu hua (fun h => huC (h ▸ hbC))
  obtain ⟨pv, hpv, hpvx, hpvc⟩ := harc v hv hva (fun h => hvC (h ▸ hbC))
  obtain ⟨Su, hSu, hpuS, huS, hSuA, hxSu⟩ := arc_tail hu hpu hpux
  obtain ⟨Sv, hSv, hpvS, hvS, hSvA, hxSv⟩ := arc_tail hv hpv hpvx
  have huM : u ∉ M.support := fun h => huC (hMC u h)
  have hvM : v ∉ M.support := fun h => hvC (hMC v h)
  have h1 := hconst Su hSu (polyQ_disj_at M huM hxM hSuA hxSu) pu hpuS _ huS
  have h3 := hconst Sv hSv (polyQ_disj_at M hvM hxM hSvA hxSv) pv hpvS _ hvS
  have hxC : x ∈ C.support := C.start_mem_support
  have h2 : par (G.pos u) = par (G.pos v) := walk_par hconst P fun d hd => by
    have h1 := hP _ (P.dart_fst_mem_support_of_mem_darts hd)
    have h2 := hP _ (P.dart_snd_mem_support_of_mem_darts hd)
    exact polyQ_disj M (fun h => h1 (h ▸ hxC)) (fun h => h1 (hMC _ h))
      (fun h => h2 (h ▸ hxC)) (fun h => h2 (hMC _ h))
  have hstep' : ∀ y, G.graph.Adj x y → c (drawSucc G x y) = c y +
      if drawSucc G x y = C.penultimate ∨ drawSucc G x y = C.snd then 1 else 0 := fun y hy => by
    rw [hstep y hy]; exact congrArg _ (if_congr or_comm rfl rfl)
  have ht : ∀ w, G.graph.Adj x w → w ≠ C.snd → ∀ m, 0 < m → m ≤ idx G x C.snd w →
      (drawSucc G x)^[m] C.snd ≠ C.snd := fun w hw hwa m hm hmw =>
    (iter_ne ha hw hwa hm hmw).symm
  have hcu := count ha hu hb hua hstep' (ht u hu hua) _ le_rfl
  have hcv := count ha hv hb hva hstep' (ht v hv hva) _ le_rfl
  rw [(idx_spec ha hu).2, if_neg (not_le.2 hsep.1)] at hcu
  rw [(idx_spec ha hv).2, if_pos hsep.2.le] at hcv
  have key : ∀ z : ZMod 2, z + 0 ≠ z + 1 := by decide
  exact key (c C.snd) (by rw [← hcu, ← hcv, ← hpuc, ← hpvc, h1, h2, h3])

/-- **A face through `x` at two corners separates the two arcs between them.** -/
theorem face_corners {x p₁ p₂ : V} (h₁ : G.graph.Adj x p₁) (h₂ : G.graph.Adj x p₂)
    (hne : p₁ ≠ p₂) (hface : (p₂, x) ∈ (drawingRotation G).face (p₁, x)) {u v : V}
    (hu : G.graph.Adj x u) (hv : G.graph.Adj x v)
    (hu₁ : idx G x p₁ u ≤ idx G x p₁ p₂) (hv₁ : idx G x p₁ p₂ < idx G x p₁ v)
    (P : G.graph.Walk u v) (hP : ∀ z ∈ P.support, z ≠ x) : False := by
  classical
  have huv : u ≠ v := by rintro rfl; omega
  obtain ⟨par, c, r, hr, hconst, hc, hstep, -⟩ :=
    corner_parity hu hv huv P fun h => hP x h rfl
  obtain ⟨y₁, hy₁, y₂, hy₂, hy⟩ := face_par (fun S hS hd => hconst S hS
    (hd.mono_right (polyQ_subset_trace P))) h₁ hface hr
  have hc12 : c p₁ = c p₂ := by rw [← hc p₁ h₁ y₁ hy₁, ← hc p₂ h₂ y₂ hy₂, hy]
  have hcnt := count h₁ h₂ hu hne.symm hstep (fun m hm hmk hmv => by
    have := idx_le hm hmv; omega) _ le_rfl
  rw [(idx_spec h₁ h₂).2, if_pos hu₁] at hcnt
  have key : ∀ z : ZMod 2, z ≠ z + 1 := by decide
  exact key (c p₁) (hc12.trans hcnt)

end StationaryHarmonic.Lattice.PlanarPeriodic.CoreAux
