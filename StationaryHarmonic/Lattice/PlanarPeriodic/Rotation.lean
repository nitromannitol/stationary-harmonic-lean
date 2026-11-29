import StationaryHarmonic.Lattice.PlanarPeriodic.Menger

/-!
# Formalization, first extension: rotation systems

Combinatorial maps: a rotation system on a locally finite simple graph is a cyclic order of the
neighbours at each vertex; the faces are the orbits of the face successor
`(u, v) ↦ (v, succ_v(u))` on the darts. Everything planar that the proof uses is derived from one
property of the rotation system of the drawing: for every finite subgraph, the two
darts of an edge that lies on a cycle lie in different faces (`SeparatesCycles`). From it:
Euler's formula for finite connected subgraphs (`Genus0`), the nonplanarity of `K₃,₃`, and the
crossing arguments. Menger's theorem for three paths is stated here as well.

| Lean | Step |
| --- | --- |
| `RotationSystem`, `faceSucc`, `face` | C1: rotation system, face successor, faces |
| `restrictSucc`, `restrictSucc_spec` | C1: the rotation induced on a subgraph |
| `faceCount`, `Genus0`, `SeparatesCycles` | C1: Euler's formula for finite connected subgraphs; the topological input |
| `genus0_of_separatesCycles` | C2: Euler's formula from `SeparatesCycles` (edge deletion) |
| `no_K33_subdivision`, `no_K33_face` | C3: no subdivision of `K₃,₃`; no `K₃,₃` through a face |
| `menger_three` | C4: Menger's theorem for three paths |
-/

noncomputable section

open Finset

namespace StationaryHarmonic.Lattice.PlanarPeriodic

variable {V : Type}

/-- `A` is connected in `H`: any two of its vertices are joined by a walk inside `A`. -/
def GConnected {W : Type} (H : SimpleGraph W) (A : Set W) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∃ p : H.Walk x y, ∀ z ∈ p.support, z ∈ A

/-- A rotation system on `G`: at each vertex `v`, a successor `succ v` on the neighbours of `v`,
injective and forming a single cycle (the cyclic order of the edges at `v`). -/
structure RotationSystem (G : SimpleGraph V) where
  /-- The successor of the neighbour `w` in the cyclic order at `v`. -/
  succ : V → V → V
  succ_adj : ∀ ⦃v w⦄, G.Adj v w → G.Adj v (succ v w)
  succ_injOn : ∀ v, Set.InjOn (succ v) (G.neighborSet v)
  cycle : ∀ ⦃v w w'⦄, G.Adj v w → G.Adj v w' → ∃ k : ℕ, (succ v)^[k] w = w'

namespace RotationSystem

variable {G : SimpleGraph V}

/-- The face successor of the dart `(u, v)`: the dart `(v, succ_v(u))`. -/
def faceSucc (R : RotationSystem G) (d : V × V) : V × V := (d.2, R.succ d.2 d.1)

/-- The face of a dart: its orbit under the face successor. -/
def face (R : RotationSystem G) (d : V × V) : Set (V × V) :=
  Set.range fun k : ℕ => R.faceSucc^[k] d

/-- The faces have length at most `ℓ`: every dart returns to itself within `ℓ` steps. -/
def FaceLengthLE (R : RotationSystem G) (ℓ : ℕ) : Prop :=
  ∀ ⦃u v⦄, G.Adj u v → ∃ k, 0 < k ∧ k ≤ ℓ ∧ R.faceSucc^[k] (u, v) = (u, v)

open Classical in
/-- The rotation induced on a subgraph `H`: the first successor of `w` at `v` that is a neighbour
of `v` in `H` (or `w` itself if there is none). -/
def restrictSucc (R : RotationSystem G) (H : SimpleGraph V) (v w : V) : V :=
  if h : ∃ k, 0 < k ∧ H.Adj v ((R.succ v)^[k] w) then (R.succ v)^[Nat.find h] w else w

namespace RestrictAux

variable (R : RotationSystem G) {H : SimpleGraph V}

theorem iterate_adj {v w : V} (h : G.Adj v w) (i : ℕ) : G.Adj v ((R.succ v)^[i] w) := by
  induction i with
  | zero => exact h
  | succ i ih => rw [Function.iterate_succ_apply']; exact R.succ_adj ih

theorem mem_periodicPts {v w : V} (h : G.Adj v w) : w ∈ Function.periodicPts (R.succ v) := by
  obtain ⟨k, hk⟩ := R.cycle (R.succ_adj h) h
  exact ⟨k + 1, Nat.succ_pos k, by
    show (R.succ v)^[k + 1] w = w
    rw [Function.iterate_succ_apply]; exact hk⟩

theorem exists_next (hH : H ≤ G) {v w : V} (h : H.Adj v w) :
    ∃ k, 0 < k ∧ H.Adj v ((R.succ v)^[k] w) := by
  refine ⟨Function.minimalPeriod (R.succ v) w,
    Function.minimalPeriod_pos_of_mem_periodicPts (mem_periodicPts R (hH h)), ?_⟩
  rw [Function.iterate_minimalPeriod]; exact h

open Classical in
theorem restrictSucc_eq (hH : H ≤ G) {v w : V} (h : H.Adj v w) :
    R.restrictSucc H v w = (R.succ v)^[Nat.find (exists_next R hH h)] w := by
  simp only [restrictSucc, dif_pos (exists_next R hH h)]

end RestrictAux

open RestrictAux in
/-- The induced rotation is a rotation system of the subgraph. -/
theorem restrictSucc_spec (R : RotationSystem G) {H : SimpleGraph V} (hH : H ≤ G) :
    ∃ R' : RotationSystem H, R'.succ = R.restrictSucc H := by
  classical
  -- the successor in `H` is reached along the rotation in `G`, before any other neighbour in `H`
  have hnext : ∀ {v w}, H.Adj v w → ∃ m, 0 < m ∧ H.Adj v ((R.succ v)^[m] w) ∧
      R.restrictSucc H v w = (R.succ v)^[m] w ∧
      ∀ j, 0 < j → H.Adj v ((R.succ v)^[j] w) → m ≤ j := by
    intro v w h
    refine ⟨Nat.find (exists_next R hH h), (Nat.find_spec (exists_next R hH h)).1,
      (Nat.find_spec (exists_next R hH h)).2, restrictSucc_eq R hH h, fun j hj hjH => ?_⟩
    exact Nat.find_min' (exists_next R hH h) ⟨hj, hjH⟩
  -- every neighbour in `H` along the rotation is reached by iterating the induced successor
  have hreach : ∀ t, ∀ {v w}, H.Adj v w → H.Adj v ((R.succ v)^[t] w) →
      ∃ k, (R.restrictSucc H v)^[k] w = (R.succ v)^[t] w := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro v w h ht
      rcases Nat.eq_zero_or_pos t with rfl | htpos
      · exact ⟨0, rfl⟩
      obtain ⟨m, hm, hmH, hmeq, hmin⟩ := hnext h
      have hmt : m ≤ t := hmin t htpos ht
      have e : (R.succ v)^[t] w = (R.succ v)^[t - m] ((R.succ v)^[m] w) := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hmt]
      obtain ⟨k, hk⟩ := ih (t - m) (by omega) hmH (e ▸ ht)
      refine ⟨k + 1, ?_⟩
      rw [Function.iterate_succ_apply, hmeq, hk, e]
  refine ⟨⟨R.restrictSucc H, fun v w h => ?_, fun v w₁ h₁ w₂ h₂ he => ?_, fun v w w' h h' => ?_⟩, rfl⟩
  · obtain ⟨m, -, hmH, hmeq, -⟩ := hnext h
    rw [hmeq]; exact hmH
  · -- injectivity
    simp only [SimpleGraph.mem_neighborSet] at h₁ h₂
    set p := Function.minimalPeriod (R.succ v) w₁ with hp
    have hper := mem_periodicPts R (hH h₁)
    have hppos : 0 < p := Function.minimalPeriod_pos_of_mem_periodicPts hper
    obtain ⟨t₀, ht₀⟩ := R.cycle (hH h₁) (hH h₂)
    set t := t₀ % p with ht
    have htp : t < p := Nat.mod_lt _ hppos
    have hw₂ : (R.succ v)^[t] w₁ = w₂ := by rw [ht, Function.iterate_mod_minimalPeriod_eq, ht₀]
    rcases Nat.eq_zero_or_pos t with h0 | htpos
    · rw [h0] at hw₂; exact hw₂
    exfalso
    obtain ⟨m₁, hm₁, -, hm₁eq, hm₁min⟩ := hnext h₁
    obtain ⟨m₂, hm₂, -, hm₂eq, hm₂min⟩ := hnext h₂
    have hm₁t : m₁ ≤ t := hm₁min t htpos (hw₂ ▸ h₂)
    have hm₂le : m₂ ≤ p - t := by
      refine hm₂min (p - t) (by omega) ?_
      rw [← hw₂, ← Function.iterate_add_apply, Nat.sub_add_cancel htp.le,
        Function.iterate_minimalPeriod]
      exact h₁
    rw [hm₁eq, hm₂eq, ← hw₂, ← Function.iterate_add_apply] at he
    -- `succ^[m₁] w₁ = succ^[m₂ + t] w₁` with `m₁ < m₂ + t`
    have hlt : m₁ < m₂ + t := by omega
    have hdvd : p ∣ m₂ + t - m₁ := by
      have hpt : Function.IsPeriodicPt (R.succ v) (m₂ + t - m₁) ((R.succ v)^[m₁] w₁) := by
        show (R.succ v)^[m₂ + t - m₁] ((R.succ v)^[m₁] w₁) = (R.succ v)^[m₁] w₁
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le]
        exact he.symm
      have := hpt.minimalPeriod_dvd
      rwa [Function.minimalPeriod_apply_iterate hper] at this
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  · -- a single cycle
    obtain ⟨t, ht⟩ := R.cycle (hH h) (hH h')
    obtain ⟨k, hk⟩ := hreach t h (ht ▸ h')
    exact ⟨k, hk.trans ht⟩

/-- The number of faces of a finite subgraph `H`, for the induced rotation: the number of distinct
orbits of the darts of `H`. -/
def faceCount (R : RotationSystem G) (H : SimpleGraph V) : ℕ :=
  ((fun d : V × V => {d' : V × V | ∃ k : ℕ,
    (fun e : V × V => (e.2, R.restrictSucc H e.2 e.1))^[k] d = d'}) ''
    {d : V × V | H.Adj d.1 d.2}).ncard

/-- The vertices of a subgraph that lie on an edge. -/
def support' (H : SimpleGraph V) : Set V := {v | ∃ w, H.Adj v w}

/-- **Euler's formula** for the finite connected subgraphs of `G`: `V - E + F = 2`. -/
def Genus0 (R : RotationSystem G) : Prop :=
  ∀ H : SimpleGraph V, H ≤ G → H.edgeSet.Finite → (support' H).Nonempty →
    (∀ u ∈ support' H, ∀ v ∈ support' H, H.Reachable u v) →
    ((support' H).ncard : ℤ) - H.edgeSet.ncard + R.faceCount H = 2

/-- The topological input: in every finite subgraph `H`, the two darts of an edge that lies on a
cycle of `H` (an edge whose deletion keeps its ends connected) lie in different faces. -/
def SeparatesCycles (R : RotationSystem G) : Prop :=
  ∀ H : SimpleGraph V, H ≤ G → H.edgeSet.Finite → ∀ ⦃u v⦄, H.Adj u v →
    (H.deleteEdges {s(u, v)}).Reachable u v →
    ∀ k : ℕ, (fun e : V × V => (e.2, R.restrictSucc H e.2 e.1))^[k] (u, v) ≠ (v, u)

namespace FaceAux

variable {W : Type} {K : SimpleGraph W}

/-- The darts of a graph. -/
def darts (K : SimpleGraph W) : Set (W × W) := {d | K.Adj d.1 d.2}

theorem faceSucc_mem (R : RotationSystem K) {d : W × W} (hd : d ∈ darts K) :
    R.faceSucc d ∈ darts K := R.succ_adj (SimpleGraph.Adj.symm hd)

theorem faceSucc_mapsTo (R : RotationSystem K) : Set.MapsTo R.faceSucc (darts K) (darts K) :=
  fun _ hd => faceSucc_mem R hd

theorem faceSucc_injOn (R : RotationSystem K) : Set.InjOn R.faceSucc (darts K) := by
  rintro ⟨a, b⟩ hab ⟨a', b'⟩ hab' h
  simp only [faceSucc, Prod.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  have : a = a' := R.succ_injOn b (SimpleGraph.Adj.symm hab) (SimpleGraph.Adj.symm hab') h
  rw [this]

theorem darts_finite (hE : K.edgeSet.Finite) : (darts K).Finite := by
  have : darts K = (fun d : W × W => s(d.1, d.2)) ⁻¹' K.edgeSet := rfl
  rw [this]
  refine hE.preimage' fun e _ => ?_
  induction e using Sym2.ind with
  | _ x y =>
    refine (Set.toFinite ({(x, y), (y, x)} : Set (W × W))).subset fun d hd => ?_
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Sym2.eq_iff] at hd
    rcases hd with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; exact Prod.ext h1 h2
    · right; exact Prod.ext h1 h2

/-- With finitely many edges, every dart returns to itself under the face successor. -/
theorem periodic (R : RotationSystem K) (hE : K.edgeSet.Finite) {d : W × W}
    (hd : d ∈ darts K) : ∃ n, 0 < n ∧ R.faceSucc^[n] d = d := by
  obtain ⟨i, -, j, -, hij, heq⟩ := Set.infinite_univ.exists_ne_map_eq_of_mapsTo
    (f := fun k : ℕ => R.faceSucc^[k] d) (fun k _ => (faceSucc_mapsTo R).iterate k hd)
    (darts_finite hE)
  have key : ∀ i j, i < j → R.faceSucc^[i] d = R.faceSucc^[j] d → R.faceSucc^[j - i] d = d := by
    intro i j hlt h
    have h' : R.faceSucc^[i] (R.faceSucc^[j - i] d) = R.faceSucc^[i] d := by
      rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hlt.le, h]
    exact (faceSucc_injOn R).iterate (faceSucc_mapsTo R) i
      ((faceSucc_mapsTo R).iterate _ hd) hd h'
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · exact ⟨j - i, by omega, key i j h heq⟩
  · exact ⟨i - j, by omega, key j i h heq.symm⟩

/-- The orbit of a dart. -/
def orb (f : W × W → W × W) (d : W × W) : Set (W × W) := {d' | ∃ k : ℕ, f^[k] d = d'}

theorem mem_orb_self (f : W × W → W × W) (d : W × W) : d ∈ orb f d := ⟨0, rfl⟩

theorem orb_subset {f : W × W → W × W} {d d' : W × W} (h : d' ∈ orb f d) : orb f d' ⊆ orb f d := by
  obtain ⟨k, rfl⟩ := h
  rintro _ ⟨j, rfl⟩
  exact ⟨j + k, by rw [Function.iterate_add_apply]⟩

/-- For a periodic point, the orbits of its points are its orbit. -/
theorem orb_eq {f : W × W → W × W} {d d' : W × W} (hp : ∃ n, 0 < n ∧ f^[n] d = d)
    (h : d' ∈ orb f d) : orb f d' = orb f d := by
  refine (orb_subset h).antisymm ?_
  obtain ⟨n, hn, hnd⟩ := hp
  obtain ⟨k, rfl⟩ := h
  have hd : d ∈ orb f (f^[k] d) := by
    refine ⟨n * k - k, ?_⟩
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel (Nat.le_mul_of_pos_left k hn)]
    exact Function.IsPeriodicPt.mul_const hnd k
  exact orb_subset hd

/-- **Counting orbits after a local change.** Suppose the orbits of `f'` on `D' ⊆ D` agree with
those of `f` outside a set `B` that is a union of `f`-orbits, and all darts of `D'` in `B` have the
same `f'`-orbit `O' ⊆ B`. Then the number of orbits changes by `1 -` the number of `f`-orbits
in `B`. -/
theorem count {f f' : W × W → W × W} {D D' B O' : Set (W × W)} (hD : D.Finite) (hDD' : D' ⊆ D)
    (h1 : ∀ d ∈ D', d ∉ B → orb f' d = orb f d) (h2 : ∀ d ∈ D, d ∉ B → d ∈ D')
    (h3 : ∀ d ∈ D', d ∈ B → orb f' d = O') (h3' : ∃ d ∈ D', d ∈ B) (hO' : O' ⊆ B)
    (h5 : ∀ d ∈ D, d ∈ B → orb f d ⊆ B) :
    (orb f' '' D').ncard + (orb f '' D ∩ {O | O ⊆ B}).ncard = (orb f '' D).ncard + 1 := by
  have hCfin : (orb f '' D).Finite := hD.image _
  set C := orb f '' D
  set C₀ := C ∩ {O | ¬ O ⊆ B}
  have hC' : orb f' '' D' = insert O' C₀ := by
    ext O
    simp only [Set.mem_image, Set.mem_insert_iff, C₀, Set.mem_inter_iff, C, Set.mem_setOf_eq]
    constructor
    · rintro ⟨d, hd, rfl⟩
      by_cases hdB : d ∈ B
      · exact Or.inl (h3 d hd hdB)
      · refine Or.inr ⟨⟨d, hDD' hd, (h1 d hd hdB).symm⟩, fun hsub => hdB (hsub ?_)⟩
        rw [h1 d hd hdB]; exact mem_orb_self f d
    · rintro (rfl | ⟨⟨d, hd, rfl⟩, hnot⟩)
      · obtain ⟨d, hd, hdB⟩ := h3'; exact ⟨d, hd, h3 d hd hdB⟩
      · have hdB : d ∉ B := fun hdB => hnot (h5 d hd hdB)
        exact ⟨d, h2 d hd hdB, h1 d (h2 d hd hdB) hdB⟩
  have hO'C₀ : O' ∉ C₀ := fun h => h.2 hO'
  rw [hC', Set.ncard_insert_of_notMem hO'C₀ (hCfin.subset Set.inter_subset_left)]
  have := Set.ncard_inter_add_ncard_sdiff_eq_ncard C {O | O ⊆ B} hCfin
  have hdiff : C \ {O | O ⊆ B} = C₀ := rfl
  rw [hdiff] at this
  omega

/-- Two maps agreeing off `E` have the same iterates while the orbit avoids `E`. -/
theorem iter_agree {f f' : W × W → W × W} {D E : Set (W × W)} (hmap : Set.MapsTo f D D)
    (hff' : ∀ d ∈ D, d ∉ E → f d ∉ E → f' d = f d) {a : W × W} (ha : a ∈ D) {j : ℕ}
    (hj : ∀ i ≤ j, f^[i] a ∉ E) : f'^[j] a = f^[j] a := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      ih (fun i hi => hj i (by omega))]
    refine hff' _ (hmap.iterate j ha) (hj j (by omega)) ?_
    rw [← Function.iterate_succ_apply' f]; exact hj (j + 1) le_rfl

/-- Outside a union `B ⊇ E` of periodic orbits, the orbits of two maps agreeing off `E` agree. -/
theorem orbit_agree {f f' : W × W → W × W} {D E B : Set (W × W)} (hmap : Set.MapsTo f D D)
    (hper : ∀ d ∈ D, ∃ n, 0 < n ∧ f^[n] d = d) (h5 : ∀ d ∈ D, d ∈ B → orb f d ⊆ B)
    (hEB : E ⊆ B) (hff' : ∀ d ∈ D, d ∉ E → f d ∉ E → f' d = f d) {d : W × W} (hd : d ∈ D)
    (hdB : d ∉ B) : orb f' d = orb f d := by
  have hk : ∀ k, f^[k] d ∉ B := by
    intro k hk
    have h1 := h5 _ (hmap.iterate k hd) hk
    rw [orb_eq (hper d hd) ⟨k, rfl⟩] at h1
    exact hdB (h1 (mem_orb_self f d))
  have hagree : ∀ k, f'^[k] d = f^[k] d := fun k => iter_agree hmap hff' hd fun i _ h => hk i (hEB h)
  ext d'
  simp only [orb, Set.mem_setOf_eq, hagree]

end FaceAux

/-- The rotation induced on a subgraph (`restrictSucc_spec`). -/
def induced (R : RotationSystem G) {H : SimpleGraph V} (hH : H ≤ G) : RotationSystem H :=
  Classical.choose (R.restrictSucc_spec hH)

theorem induced_succ (R : RotationSystem G) {H : SimpleGraph V} (hH : H ≤ G) :
    (R.induced hH).succ = R.restrictSucc H :=
  Classical.choose_spec (R.restrictSucc_spec hH)

namespace DeleteAux

variable (R : RotationSystem G) {H H' : SimpleGraph V}

/-- Some neighbour in `H` is reached along the rotation from any neighbour in `G`. -/
theorem exists_next' (hH : H ≤ G) {b a c : V} (ha : G.Adj b a) (hc : H.Adj b c) :
    ∃ k, 0 < k ∧ H.Adj b ((R.succ b)^[k] a) := by
  obtain ⟨t, ht⟩ := R.cycle ha (hH hc)
  obtain ⟨k, hk, hkc⟩ := RestrictAux.exists_next R hH hc
  exact ⟨k + t, by omega, by rw [Function.iterate_add_apply, ht]; exact hkc⟩

open Classical in
/-- The characterization of the induced successor: the first neighbour in `H` along the rotation. -/
theorem restrictSucc_eq_of {b a : V} {m : ℕ} (hm : 0 < m) (hadj : H.Adj b ((R.succ b)^[m] a))
    (hmin : ∀ j, 0 < j → j < m → ¬ H.Adj b ((R.succ b)^[j] a)) :
    R.restrictSucc H b a = (R.succ b)^[m] a := by
  have h : ∃ k, 0 < k ∧ H.Adj b ((R.succ b)^[k] a) := ⟨m, hm, hadj⟩
  simp only [restrictSucc, dif_pos h]
  congr 1
  rw [Nat.find_eq_iff]
  exact ⟨⟨hm, hadj⟩, fun n hn ⟨hn0, hnadj⟩ => hmin n hn0 hn hnadj⟩

open Classical in
theorem restrictSucc_spec' {b a : V} (h : ∃ k, 0 < k ∧ H.Adj b ((R.succ b)^[k] a)) :
    ∃ m, 0 < m ∧ H.Adj b ((R.succ b)^[m] a) ∧
      (∀ j, 0 < j → j < m → ¬ H.Adj b ((R.succ b)^[j] a)) ∧
      R.restrictSucc H b a = (R.succ b)^[m] a := by
  refine ⟨Nat.find h, (Nat.find_spec h).1, (Nat.find_spec h).2, fun j hj hjm hjadj =>
    Nat.find_min h hjm ⟨hj, hjadj⟩, ?_⟩
  simp only [restrictSucc, dif_pos h]

/-- If the successor in `H` is a neighbour in `H' ≤ H`, it is also the successor in `H'`. -/
theorem restrictSucc_of_le (hH : H ≤ G) (hH' : H' ≤ H) {b a : V} (ha : G.Adj b a)
    (h : H'.Adj b (R.restrictSucc H b a)) :
    R.restrictSucc H' b a = R.restrictSucc H b a := by
  have hex : ∃ k, 0 < k ∧ H.Adj b ((R.succ b)^[k] a) := exists_next' R hH ha (hH' h)
  obtain ⟨m, hm, hadj, hmin, heq⟩ := restrictSucc_spec' R hex
  rw [heq] at h ⊢
  exact restrictSucc_eq_of R hm h fun j hj hjm hj' => hmin j hj hjm (hH' hj')

/-- If the successor in `H` is not a neighbour in `H' ≤ H`, the successor in `H'` is that of it. -/
theorem restrictSucc_of_not (hH : H ≤ G) (hH' : H' ≤ H) {b a c₀ : V} (ha : G.Adj b a)
    (hc₀ : H'.Adj b c₀) (h : ¬ H'.Adj b (R.restrictSucc H b a)) :
    R.restrictSucc H' b a = R.restrictSucc H' b (R.restrictSucc H b a) := by
  have hex : ∃ k, 0 < k ∧ H.Adj b ((R.succ b)^[k] a) := exists_next' R hH ha (hH' hc₀)
  obtain ⟨m, hm, hadj, hmin, heq⟩ := restrictSucc_spec' R hex
  rw [heq] at h ⊢
  have hex' := exists_next' R (hH'.trans hH) (hH hadj) hc₀
  obtain ⟨m', hm', hadj', hmin', heq'⟩ := restrictSucc_spec' R hex'
  rw [heq', ← Function.iterate_add_apply]
  refine restrictSucc_eq_of R (by omega) (by rwa [Function.iterate_add_apply]) fun j hj hjm => ?_
  rcases lt_trichotomy j m with hjm' | rfl | hjm'
  · exact fun hj' => hmin j hj hjm' (hH' hj')
  · exact h
  · have : (R.succ b)^[j] a = (R.succ b)^[j - m] ((R.succ b)^[m] a) := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hjm'.le]
    rw [this]
    exact hmin' (j - m) (by omega) (by omega)

/-- With a second neighbour, the induced successor has no fixed point. -/
theorem restrictSucc_ne (hH : H ≤ G) {v u a : V} (hu : H.Adj v u) (ha : H.Adj v a) (hau : a ≠ u) :
    R.restrictSucc H v u ≠ u := by
  intro hfix
  obtain ⟨k, hk⟩ := (R.induced hH).cycle hu ha
  rw [induced_succ] at hk
  rw [Function.iterate_fixed hfix] at hk
  exact hau hk.symm

/-- The face successor of the rotation induced on `H`. -/
def fs (H : SimpleGraph V) (d : V × V) : V × V := (d.2, R.restrictSucc H d.2 d.1)

theorem fs_eq (hH : H ≤ G) : fs R H = (R.induced hH).faceSucc := by
  funext d; simp only [fs, RotationSystem.faceSucc, induced_succ]

theorem adj_delete {u v x y : V} :
    (H.deleteEdges {s(u, v)}).Adj x y ↔ H.Adj x y ∧ s(x, y) ≠ s(u, v) := by
  rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]

/-- At an end of a deleted edge `uv`, the new successor of a dart arriving at `v` from `a` is the old
successor of the dart `(u, v)`, when the old successor was `(v, u)`. -/
theorem restrictSucc_delete (hH : H ≤ G) {e : Sym2 V} {u v a : V} (he : e = s(u, v))
    (huv : H.Adj u v) (hav : (H.deleteEdges {e}).Adj v a) (hc : R.restrictSucc H v a = u) :
    R.restrictSucc (H.deleteEdges {e}) v a = R.restrictSucc H v u := by
  subst he
  have hH' : H.deleteEdges {s(u, v)} ≤ H := SimpleGraph.deleteEdges_le _
  rw [restrictSucc_of_not R hH hH' (hH (hH' hav)) hav (by
    rw [hc, adj_delete]; exact fun h => h.2 Sym2.eq_swap), hc]
  have hau : a ≠ u := fun h => (adj_delete.1 hav).2 (by rw [h]; exact Sym2.eq_swap)
  refine restrictSucc_of_le R hH hH' (hH huv.symm) (adj_delete.2 ⟨?_, ?_⟩)
  · rw [← induced_succ R hH]; exact (R.induced hH).succ_adj huv.symm
  · intro h
    have h' : R.restrictSucc H v u = u := Sym2.congr_right.1 (h.trans Sym2.eq_swap)
    exact restrictSucc_ne R hH huv.symm (adj_delete.1 hav).1 hau h'

open Classical in
/-- **The face successor after deleting an edge** `uv`: a dart whose old successor was `(v, u)`
(resp. `(u, v)`) now goes to the old successor of `(u, v)` (resp. `(v, u)`). -/
theorem fs_delete (hH : H ≤ G) {u v : V} (huv : H.Adj u v) {a b : V}
    (hab : (H.deleteEdges {s(u, v)}).Adj a b) :
    fs R (H.deleteEdges {s(u, v)}) (a, b) =
      if fs R H (a, b) = (v, u) then fs R H (u, v)
      else if fs R H (a, b) = (u, v) then fs R H (v, u) else fs R H (a, b) := by
  have hH' : H.deleteEdges {s(u, v)} ≤ H := SimpleGraph.deleteEdges_le _
  have habH : H.Adj a b := hH' hab
  have hc : H.Adj b (R.restrictSucc H b a) := by
    rw [← induced_succ R hH]; exact (R.induced hH).succ_adj habH.symm
  simp only [fs]
  by_cases hE : s(b, R.restrictSucc H b a) = s(u, v)
  · rw [Sym2.eq_iff] at hE
    rcases hE with ⟨rfl, hcv⟩ | ⟨rfl, hcu⟩
    · have h1 : ¬ ((b, R.restrictSucc H b a) = (v, b)) := by
        simp only [Prod.mk.injEq, not_and]; exact fun h => absurd h huv.ne
      rw [if_neg h1, if_pos (show (b, R.restrictSucc H b a) = (b, v) by rw [hcv])]
      congr 1
      exact restrictSucc_delete R hH Sym2.eq_swap huv.symm hab.symm hcv
    · rw [if_pos (show (b, R.restrictSucc H b a) = (b, u) by rw [hcu])]
      congr 1
      exact restrictSucc_delete R hH rfl huv hab.symm hcu
  · have hadj : (H.deleteEdges {s(u, v)}).Adj b (R.restrictSucc H b a) := adj_delete.2 ⟨hc, hE⟩
    have h1 : ¬ ((b, R.restrictSucc H b a) = (v, u)) := by
      rintro h; simp only [Prod.mk.injEq] at h; obtain ⟨h1, h2⟩ := h; rw [h2, h1] at hE
      exact hE Sym2.eq_swap
    have h2 : ¬ ((b, R.restrictSucc H b a) = (u, v)) := by
      rintro h; simp only [Prod.mk.injEq] at h; obtain ⟨h1, h2⟩ := h; rw [h2, h1] at hE
      exact hE rfl
    rw [if_neg h1, if_neg h2, restrictSucc_of_le R hH hH' (hH habH.symm) hadj]

theorem fs_mapsTo (hH : H ≤ G) : Set.MapsTo (fs R H) (FaceAux.darts H) (FaceAux.darts H) := by
  rw [fs_eq R hH]; exact FaceAux.faceSucc_mapsTo _

theorem fs_injOn (hH : H ≤ G) : Set.InjOn (fs R H) (FaceAux.darts H) := by
  rw [fs_eq R hH]; exact FaceAux.faceSucc_injOn _

theorem fs_periodic (hH : H ≤ G) (hfin : H.edgeSet.Finite) :
    ∀ d ∈ FaceAux.darts H, ∃ n, 0 < n ∧ (fs R H)^[n] d = d := by
  rw [fs_eq R hH]; exact fun d hd => FaceAux.periodic _ hfin hd

theorem faceCount_eq (H : SimpleGraph V) :
    R.faceCount H = (FaceAux.orb (fs R H) '' FaceAux.darts H).ncard := rfl

theorem mem_darts_delete {u v : V} {d : V × V} :
    d ∈ FaceAux.darts (H.deleteEdges {s(u, v)}) ↔
      d ∈ FaceAux.darts H ∧ d ≠ (u, v) ∧ d ≠ (v, u) := by
  obtain ⟨a, b⟩ := d
  simp only [FaceAux.darts, Set.mem_setOf_eq, adj_delete, ne_eq, Sym2.eq_iff, Prod.mk.injEq]
  tauto

theorem fs_delete_off (hH : H ≤ G) {u v : V} (huv : H.Adj u v) {d : V × V}
    (hd : d ∈ FaceAux.darts (H.deleteEdges {s(u, v)})) (h1 : fs R H d ≠ (u, v))
    (h2 : fs R H d ≠ (v, u)) : fs R (H.deleteEdges {s(u, v)}) d = fs R H d := by
  classical
  obtain ⟨a, b⟩ := d
  rw [fs_delete R hH huv hd, if_neg h2, if_neg h1]

theorem fs_ne_self (hH : H ≤ G) {d : V × V} (hd : d ∈ FaceAux.darts H) : fs R H d ≠ d := by
  obtain ⟨a, b⟩ := d
  simp only [fs, ne_eq, Prod.mk.injEq, not_and]
  intro h; exact absurd h.symm (G.ne_of_adj (hH hd))

theorem fs_delete_at_x (hH : H ≤ G) {u v : V} (huv : H.Adj u v) {d : V × V}
    (hd : d ∈ FaceAux.darts (H.deleteEdges {s(u, v)})) (h : fs R H d = (u, v)) :
    fs R (H.deleteEdges {s(u, v)}) d = fs R H (v, u) := by
  classical
  obtain ⟨a, b⟩ := d
  have h' : fs R H (a, b) ≠ (v, u) := by
    rw [h]; simp only [ne_eq, Prod.mk.injEq, not_and]; exact fun h => absurd h huv.ne
  rw [fs_delete R hH huv hd, if_neg h', if_pos h]

theorem fs_delete_at_y (hH : H ≤ G) {u v : V} (huv : H.Adj u v) {d : V × V}
    (hd : d ∈ FaceAux.darts (H.deleteEdges {s(u, v)})) (h : fs R H d = (v, u)) :
    fs R (H.deleteEdges {s(u, v)}) d = fs R H (u, v) := by
  classical
  obtain ⟨a, b⟩ := d
  rw [fs_delete R hH huv hd, if_pos h]

theorem mem_orb_succ {f : V × V → V × V} {s d : V × V} (h : d ∈ FaceAux.orb f s) :
    f d ∈ FaceAux.orb f s := by
  obtain ⟨k, rfl⟩ := h; exact ⟨k + 1, Function.iterate_succ_apply' f k s⟩

/-- The first passage from `f s` to a dart `d' ≠ s` of the orbit of `s` avoids `s` and `t`, so
`f'` follows it when `f'` agrees with `f` off `{s, t}`. -/
theorem reach_of_first {f f' : V × V → V × V} {D : Set (V × V)} (hmap : Set.MapsTo f D D)
    {s t : V × V} (hff' : ∀ d ∈ D, d ∉ ({s, t} : Set (V × V)) → f d ∉ ({s, t} : Set (V × V)) →
      f' d = f d) (hs : s ∈ D) (hts : t ∉ FaceAux.orb f s) {d' : V × V}
    (hd' : d' ∈ FaceAux.orb f s) (hne : d' ≠ s) : d' ∈ FaceAux.orb f' (f s) := by
  classical
  obtain ⟨k, hk⟩ := hd'
  have hk0 : k ≠ 0 := by rintro rfl; exact hne hk.symm
  have hex : ∃ j, f^[j] (f s) = d' :=
    ⟨k - 1, by rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one,
      Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hk0)]; exact hk⟩
  obtain ⟨j, hj, hjmin⟩ : ∃ j, f^[j] (f s) = d' ∧ ∀ i < j, f^[i] (f s) ≠ d' :=
    ⟨Nat.find hex, Nat.find_spec hex, fun i hi => Nat.find_min hex hi⟩
  refine ⟨j, ?_⟩
  rw [FaceAux.iter_agree hmap hff' (hmap hs) (fun i hi hiE => ?_)]
  · exact hj
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hiE
  rcases hiE with hi' | hi'
  · rcases lt_or_eq_of_le hi with hlt | rfl
    · apply hjmin (j - i - 1) (by omega)
      rw [← hj]
      have : f^[j] (f s) = f^[j - i - 1] (f^[i + 1] (f s)) := by
        rw [← Function.iterate_add_apply]; congr 1; omega
      rw [this, Function.iterate_succ_apply', hi']
    · exact hne (hj ▸ hi')
  · exact hts ⟨i + 1, by rw [Function.iterate_succ_apply]; exact hi'⟩

/-- The variant of `reach_of_first` where `t` precedes `s` on the orbit (`f t = s`). -/
theorem reach_of_first' {f f' : V × V → V × V} {D : Set (V × V)} (hmap : Set.MapsTo f D D)
    {s t : V × V} (hff' : ∀ d ∈ D, d ∉ ({s, t} : Set (V × V)) → f d ∉ ({s, t} : Set (V × V)) →
      f' d = f d) (hs : s ∈ D) (hts : f t = s) {d' : V × V}
    (hd' : d' ∈ FaceAux.orb f s) (hne : d' ≠ s) (hne' : d' ≠ t) :
    d' ∈ FaceAux.orb f' (f s) := by
  classical
  obtain ⟨k, hk⟩ := hd'
  have hk0 : k ≠ 0 := by rintro rfl; exact hne hk.symm
  have hex : ∃ j, f^[j] (f s) = d' :=
    ⟨k - 1, by rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one,
      Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hk0)]; exact hk⟩
  obtain ⟨j, hj, hjmin⟩ : ∃ j, f^[j] (f s) = d' ∧ ∀ i < j, f^[i] (f s) ≠ d' :=
    ⟨Nat.find hex, Nat.find_spec hex, fun i hi => Nat.find_min hex hi⟩
  refine ⟨j, ?_⟩
  rw [FaceAux.iter_agree hmap hff' (hmap hs) (fun i hi hiE => ?_)]
  · exact hj
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hiE
  have hs_case : ∀ i, i < j → f^[i] (f s) = s → False := by
    intro i hlt hi'
    apply hjmin (j - i - 1) (by omega)
    rw [← hj]
    have : f^[j] (f s) = f^[j - i - 1] (f^[i + 1] (f s)) := by
      rw [← Function.iterate_add_apply]; congr 1; omega
    rw [this, Function.iterate_succ_apply', hi']
  rcases hiE with hi' | hi'
  · rcases lt_or_eq_of_le hi with hlt | rfl
    · exact hs_case i hlt hi'
    · exact hne (hj ▸ hi')
  · rcases lt_or_eq_of_le hi with hlt | rfl
    · have h1 : f^[i + 1] (f s) = s := by rw [Function.iterate_succ_apply', hi', hts]
      rcases lt_or_eq_of_le (Nat.succ_le_of_lt hlt) with hlt' | heq
      · exact hs_case (i + 1) hlt' h1
      · exact hne (by rw [← hj, ← heq]; exact h1)
    · exact hne' (hj ▸ hi')

/-- **Deleting an edge whose two darts lie in different faces merges the two faces.** -/
theorem faceCount_delete_merge (hH : H ≤ G) (hfin : H.edgeSet.Finite) {u v : V}
    (huv : H.Adj u v) (hsep : ∀ k, (fs R H)^[k] (u, v) ≠ (v, u)) :
    R.faceCount (H.deleteEdges {s(u, v)}) + 1 = R.faceCount H := by
  classical
  have hH'G : H.deleteEdges {s(u, v)} ≤ G := (SimpleGraph.deleteEdges_le _).trans hH
  have hfin' : (H.deleteEdges {s(u, v)}).edgeSet.Finite := by
    rw [SimpleGraph.edgeSet_deleteEdges]; exact hfin.sdiff
  set f := fs R H with hf
  set f' := fs R (H.deleteEdges {s(u, v)}) with hf'
  have hx : (u, v) ∈ FaceAux.darts H := huv
  have hy : (v, u) ∈ FaceAux.darts H := huv.symm
  have hmap := fs_mapsTo R hH
  have hmap' := fs_mapsTo R hH'G
  have hper := fs_periodic R hH hfin
  have hper' := fs_periodic R hH'G hfin'
  have hyx : (v, u) ∉ FaceAux.orb f (u, v) := fun ⟨k, hk⟩ => hsep k hk
  have hxy : (u, v) ∉ FaceAux.orb f (v, u) := fun h => hyx (by
    rw [FaceAux.orb_eq (hper _ hy) h]; exact FaceAux.mem_orb_self f _)
  set B := FaceAux.orb f (u, v) ∪ FaceAux.orb f (v, u) with hB
  set O' := B \ {(u, v), (v, u)} with hO'
  have hff' : ∀ d ∈ FaceAux.darts H, d ∉ ({(u, v), (v, u)} : Set (V × V)) →
      f d ∉ ({(u, v), (v, u)} : Set (V × V)) → f' d = f d := by
    intro d hd hdE hfdE
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hdE hfdE
    exact fs_delete_off R hH huv (mem_darts_delete.2 ⟨hd, hdE.1, hdE.2⟩) hfdE.1 hfdE.2
  have hff'' : ∀ d ∈ FaceAux.darts H, d ∉ ({(v, u), (u, v)} : Set (V × V)) →
      f d ∉ ({(v, u), (u, v)} : Set (V × V)) → f' d = f d := by
    rw [Set.pair_comm]; exact hff'
  have h5 : ∀ d ∈ FaceAux.darts H, d ∈ B → FaceAux.orb f d ⊆ B := by
    rintro d - (h | h)
    · exact (FaceAux.orb_subset h).trans Set.subset_union_left
    · exact (FaceAux.orb_subset h).trans Set.subset_union_right
  have hEB : ({(u, v), (v, u)} : Set (V × V)) ⊆ B := by
    intro d hd
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hd
    rcases hd with rfl | rfl
    · exact Or.inl (FaceAux.mem_orb_self f _)
    · exact Or.inr (FaceAux.mem_orb_self f _)
  have hBdarts : ∀ d ∈ B, d ∈ FaceAux.darts H := by
    rintro d (⟨k, rfl⟩ | ⟨k, rfl⟩)
    · exact hmap.iterate k hx
    · exact hmap.iterate k hy
  -- `f'` maps `O'` into itself
  have hf'O : ∀ d ∈ O', f' d ∈ O' := by
    rintro d ⟨hdB, hdE⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hdE
    have hd' : d ∈ FaceAux.darts (H.deleteEdges {s(u, v)}) :=
      mem_darts_delete.2 ⟨hBdarts d hdB, hdE.1, hdE.2⟩
    have hf'd := mem_darts_delete.1 (hmap' hd')
    refine ⟨?_, by simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
                   exact ⟨hf'd.2.1, hf'd.2.2⟩⟩
    by_cases h1 : f d = (u, v)
    · rw [hf', fs_delete_at_x R hH huv hd' h1]; exact Or.inr ⟨1, rfl⟩
    by_cases h2 : f d = (v, u)
    · rw [hf', fs_delete_at_y R hH huv hd' h2]; exact Or.inl ⟨1, rfl⟩
    rw [hf', fs_delete_off R hH huv hd' h1 h2]
    rcases hdB with h | h
    · exact Or.inl (mem_orb_succ h)
    · exact Or.inr (mem_orb_succ h)
  have hfx' : f (u, v) ∈ FaceAux.darts (H.deleteEdges {s(u, v)}) :=
    mem_darts_delete.2 ⟨hmap hx, fs_ne_self R hH hx, fun h => hsep 1 h⟩
  -- the predecessor of `(u, v)`
  obtain ⟨n, hn, hnx⟩ := hper _ hx
  have hpred : f (f^[n - 1] (u, v)) = (u, v) := by
    rw [← Function.iterate_succ_apply' f, Nat.succ_eq_add_one, Nat.sub_add_cancel hn]; exact hnx
  have hpx : f^[n - 1] (u, v) ≠ (u, v) := fun h => fs_ne_self R hH hx (by rw [h] at hpred; exact hpred)
  have hpO : f^[n - 1] (u, v) ∈ FaceAux.orb f (u, v) := ⟨n - 1, rfl⟩
  have hpr := reach_of_first hmap hff' hx hyx hpO hpx
  have hpd : f^[n - 1] (u, v) ∈ FaceAux.darts (H.deleteEdges {s(u, v)}) :=
    mem_darts_delete.2 ⟨hmap.iterate _ hx, hpx, fun h => hyx (h ▸ hpO)⟩
  have hfy : f (v, u) ∈ FaceAux.orb f' (f (u, v)) := by
    have := mem_orb_succ hpr
    rwa [hf', fs_delete_at_x R hH huv hpd hpred] at this
  have hO'eq : FaceAux.orb f' (f (u, v)) = O' := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨k, rfl⟩
      induction k with
      | zero => exact ⟨Or.inl ⟨1, rfl⟩, by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
          exact ⟨(mem_darts_delete.1 hfx').2.1, (mem_darts_delete.1 hfx').2.2⟩⟩
      | succ k ih => rw [Function.iterate_succ_apply']; exact hf'O _ ih
    · rintro d' ⟨hd'B, hd'E⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hd'E
      rcases hd'B with h | h
      · exact reach_of_first hmap hff' hx hyx h hd'E.1
      · exact FaceAux.orb_subset hfy (reach_of_first hmap hff'' hy hxy h hd'E.2)
  have hcount := FaceAux.count (f := f) (f' := f') (D := FaceAux.darts H)
    (D' := FaceAux.darts (H.deleteEdges {s(u, v)})) (B := B) (O' := O')
    (FaceAux.darts_finite hfin) (fun d hd => (mem_darts_delete.1 hd).1)
    (fun d hd hdB => FaceAux.orbit_agree hmap hper h5 hEB hff' (mem_darts_delete.1 hd).1 hdB)
    (fun d hd hdB => mem_darts_delete.2 ⟨hd, fun h => hdB (h ▸ hEB (by simp)),
      fun h => hdB (h ▸ hEB (by simp))⟩)
    (fun d hd hdB => by
      have hdO : d ∈ O' := ⟨hdB, by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨(mem_darts_delete.1 hd).2.1, (mem_darts_delete.1 hd).2.2⟩⟩
      rw [← hO'eq] at hdO
      rw [FaceAux.orb_eq (hper' _ hfx') hdO, hO'eq])
    ⟨f (u, v), hfx', Or.inl ⟨1, rfl⟩⟩ Set.sdiff_subset h5
  have hpair : FaceAux.orb f '' FaceAux.darts H ∩ {O | O ⊆ B} =
      {FaceAux.orb f (u, v), FaceAux.orb f (v, u)} := by
    ext O
    simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_setOf_eq, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨d, hd, rfl⟩, hsub⟩
      rcases hsub (FaceAux.mem_orb_self f d) with h | h
      · exact Or.inl (FaceAux.orb_eq (hper _ hx) h)
      · exact Or.inr (FaceAux.orb_eq (hper _ hy) h)
    · rintro (rfl | rfl)
      · exact ⟨⟨_, hx, rfl⟩, Set.subset_union_left⟩
      · exact ⟨⟨_, hy, rfl⟩, Set.subset_union_right⟩
  have hne : FaceAux.orb f (u, v) ≠ FaceAux.orb f (v, u) := fun h =>
    hyx (h ▸ FaceAux.mem_orb_self f _)
  rw [hpair, Set.ncard_pair hne] at hcount
  show (FaceAux.orb f' '' FaceAux.darts (H.deleteEdges {s(u, v)})).ncard + 1 =
    (FaceAux.orb f '' FaceAux.darts H).ncard
  omega

/-- **Deleting a pendant edge** `ul` (with `l` of degree one and `u` of degree at least two) does
not change the number of faces. -/
theorem faceCount_delete_pendant (hH : H ≤ G) (hfin : H.edgeSet.Finite) {u l : V}
    (hul : H.Adj u l) (hl : ∀ w, H.Adj l w → w = u) {w₀ : V} (hw₀ : H.Adj u w₀) (hw₀l : w₀ ≠ l) :
    R.faceCount (H.deleteEdges {s(u, l)}) = R.faceCount H := by
  classical
  have hH'G : H.deleteEdges {s(u, l)} ≤ G := (SimpleGraph.deleteEdges_le _).trans hH
  have hfin' : (H.deleteEdges {s(u, l)}).edgeSet.Finite := by
    rw [SimpleGraph.edgeSet_deleteEdges]; exact hfin.sdiff
  set f := fs R H with hf
  set f' := fs R (H.deleteEdges {s(u, l)}) with hf'
  have hx : (u, l) ∈ FaceAux.darts H := hul
  have hy : (l, u) ∈ FaceAux.darts H := hul.symm
  have hmap := fs_mapsTo R hH
  have hmap' := fs_mapsTo R hH'G
  have hper := fs_periodic R hH hfin
  have hper' := fs_periodic R hH'G hfin'
  have hfx : f (u, l) = (l, u) := by
    simp only [hf, fs]; congr 1
    apply hl; rw [← induced_succ R hH]; exact (R.induced hH).succ_adj hul.symm
  have hfyx : f (l, u) ≠ (u, l) := by
    simp only [hf, fs, ne_eq, Prod.mk.injEq, true_and]
    exact restrictSucc_ne R hH hul hw₀ hw₀l
  have hfy' : f (l, u) ∈ FaceAux.darts (H.deleteEdges {s(u, l)}) :=
    mem_darts_delete.2 ⟨hmap hy, hfyx, fs_ne_self R hH hy⟩
  set B := FaceAux.orb f (u, l) with hB
  have hyB : (l, u) ∈ B := ⟨1, hfx⟩
  have hBeq : FaceAux.orb f (l, u) = B := FaceAux.orb_eq (hper _ hx) hyB
  set O' := B \ {(u, l), (l, u)} with hO'
  have hff' : ∀ d ∈ FaceAux.darts H, d ∉ ({(u, l), (l, u)} : Set (V × V)) →
      f d ∉ ({(u, l), (l, u)} : Set (V × V)) → f' d = f d := by
    intro d hd hdE hfdE
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hdE hfdE
    exact fs_delete_off R hH hul (mem_darts_delete.2 ⟨hd, hdE.1, hdE.2⟩) hfdE.1 hfdE.2
  have hff'' : ∀ d ∈ FaceAux.darts H, d ∉ ({(l, u), (u, l)} : Set (V × V)) →
      f d ∉ ({(l, u), (u, l)} : Set (V × V)) → f' d = f d := by
    rw [Set.pair_comm]; exact hff'
  have h5 : ∀ d ∈ FaceAux.darts H, d ∈ B → FaceAux.orb f d ⊆ B :=
    fun d _ h => FaceAux.orb_subset h
  have hEB : ({(u, l), (l, u)} : Set (V × V)) ⊆ B := by
    intro d hd
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hd
    rcases hd with rfl | rfl
    · exact FaceAux.mem_orb_self f _
    · exact hyB
  have hf'O : ∀ d ∈ O', f' d ∈ O' := by
    rintro d ⟨hdB, hdE⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hdE
    have hd' : d ∈ FaceAux.darts (H.deleteEdges {s(u, l)}) := by
      obtain ⟨k, rfl⟩ := hdB
      exact mem_darts_delete.2 ⟨hmap.iterate k hx, hdE.1, hdE.2⟩
    have hf'd := mem_darts_delete.1 (hmap' hd')
    refine ⟨?_, by simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
                   exact ⟨hf'd.2.1, hf'd.2.2⟩⟩
    by_cases h1 : f d = (u, l)
    · rw [hf', fs_delete_at_x R hH hul hd' h1]; exact mem_orb_succ hyB
    by_cases h2 : f d = (l, u)
    · rw [hf', fs_delete_at_y R hH hul hd' h2]; exact mem_orb_succ (FaceAux.mem_orb_self f _)
    rw [hf', fs_delete_off R hH hul hd' h1 h2]
    exact mem_orb_succ hdB
  have hO'eq : FaceAux.orb f' (f (l, u)) = O' := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨k, rfl⟩
      induction k with
      | zero => exact ⟨mem_orb_succ hyB, by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
          exact ⟨(mem_darts_delete.1 hfy').2.1, (mem_darts_delete.1 hfy').2.2⟩⟩
      | succ k ih => rw [Function.iterate_succ_apply']; exact hf'O _ ih
    · rintro d' ⟨hd'B, hd'E⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hd'E
      rw [← hBeq] at hd'B
      exact reach_of_first' hmap hff'' hy hfx hd'B hd'E.2 hd'E.1
  have hcount := FaceAux.count (f := f) (f' := f') (D := FaceAux.darts H)
    (D' := FaceAux.darts (H.deleteEdges {s(u, l)})) (B := B) (O' := O')
    (FaceAux.darts_finite hfin) (fun d hd => (mem_darts_delete.1 hd).1)
    (fun d hd hdB => FaceAux.orbit_agree hmap hper h5 hEB hff' (mem_darts_delete.1 hd).1 hdB)
    (fun d hd hdB => mem_darts_delete.2 ⟨hd, fun h => hdB (h ▸ hEB (by simp)),
      fun h => hdB (h ▸ hEB (by simp))⟩)
    (fun d hd hdB => by
      have hdO : d ∈ O' := ⟨hdB, by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨(mem_darts_delete.1 hd).2.1, (mem_darts_delete.1 hd).2.2⟩⟩
      rw [← hO'eq] at hdO
      rw [FaceAux.orb_eq (hper' _ hfy') hdO, hO'eq])
    ⟨f (l, u), hfy', mem_orb_succ hyB⟩ Set.sdiff_subset h5
  have hsing : FaceAux.orb f '' FaceAux.darts H ∩ {O | O ⊆ B} = {B} := by
    ext O
    simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨d, hd, rfl⟩, hsub⟩
      exact FaceAux.orb_eq (hper _ hx) (hsub (FaceAux.mem_orb_self f d))
    · rintro rfl
      exact ⟨⟨_, hx, rfl⟩, le_rfl⟩
  rw [hsing, Set.ncard_singleton] at hcount
  show (FaceAux.orb f' '' FaceAux.darts (H.deleteEdges {s(u, l)})).ncard =
    (FaceAux.orb f '' FaceAux.darts H).ncard
  omega

end DeleteAux

namespace EulerAux

open SimpleGraph

variable {H : SimpleGraph V}

theorem path_length_le (hfin : H.edgeSet.Finite) {a b : V} {p : H.Walk a b} (hp : p.IsPath) :
    p.length ≤ H.edgeSet.ncard := by
  classical
  have hnd : p.edges.Nodup := hp.isTrail.edges_nodup
  rw [← p.length_edges, ← List.toFinset_card_of_nodup hnd, Set.ncard_eq_toFinset_card _ hfin]
  apply Finset.card_le_card
  intro e he
  rw [List.mem_toFinset] at he
  rw [Set.Finite.mem_toFinset]
  exact p.edges_subset_edgeSet he

/-- A finite graph with an edge has a vertex `v` with a neighbour `z` such that either another
edge `vw` lies on a cycle, or `z` is the only neighbour of `v` (the first vertex of a longest
path). -/
theorem exists_cycle_or_pendant (hfin : H.edgeSet.Finite) {v₀ w₀ : V} (h₀ : H.Adj v₀ w₀) :
    ∃ v z, H.Adj v z ∧ ((∃ w, H.Adj v w ∧ w ≠ z ∧ (H.deleteEdges {s(v, w)}).Reachable v w) ∨
      ∀ w, H.Adj v w → w = z) := by
  classical
  set N := H.edgeSet.ncard
  let P : ℕ → Prop := fun m => ∃ (a b : V) (p : H.Walk a b), p.IsPath ∧ p.length = m
  have hp₀ : (Walk.cons h₀ Walk.nil).IsPath := by simp [h₀.ne]
  have hP1 : P 1 := ⟨v₀, w₀, Walk.cons h₀ Walk.nil, hp₀, rfl⟩
  have hN : 1 ≤ N := by simpa using path_length_le hfin hp₀
  obtain ⟨v, b, q, hq, hqm⟩ := Nat.findGreatest_spec hN hP1
  have hm1 : 1 ≤ Nat.findGreatest P N := Nat.le_findGreatest hN hP1
  have hmax : ∀ w, H.Adj w v → w ∈ q.support := by
    intro w hw
    by_contra hwq
    have hpath : (Walk.cons hw q).IsPath := (Walk.cons_isPath_iff hw q).2 ⟨hq, hwq⟩
    have hle := path_length_le hfin hpath
    simp only [Walk.length_cons] at hle
    exact (Nat.findGreatest_is_greatest (P := P) (n := N) (k := Nat.findGreatest P N + 1)
      (by omega) (by omega)) ⟨w, b, Walk.cons hw q, hpath, by simp [hqm]⟩
  cases q with
  | nil => simp at hqm; omega
  | @cons _ z _ h q' =>
    refine ⟨v, z, h, ?_⟩
    by_cases hall : ∀ w, H.Adj v w → w = z
    · exact Or.inr hall
    push Not at hall
    obtain ⟨w, hvw, hwz⟩ := hall
    left
    have hvq' : v ∉ q'.support := ((Walk.cons_isPath_iff h q').1 hq).2
    have hwq : w ∈ q'.support := by
      have := hmax w hvw.symm
      rw [Walk.support_cons, List.mem_cons] at this
      exact this.resolve_left hvw.ne'
    refine ⟨w, hvw, hwz, ⟨(Walk.cons h (q'.takeUntil w hwq)).toDeleteEdges {s(v, w)} ?_⟩⟩
    intro e he
    rw [Walk.edges_cons, List.mem_cons] at he
    rw [Set.mem_singleton_iff]
    rcases he with rfl | he
    · intro h'; exact hwz (Sym2.congr_right.1 h').symm
    · intro h'; subst h'
      exact hvq' (q'.support_takeUntil_subset_support hwq
        ((q'.takeUntil w hwq).fst_mem_support_of_mem_edges he))

theorem support_finite (hfin : H.edgeSet.Finite) : (support' H).Finite := by
  have : support' H = Prod.fst '' FaceAux.darts H := by
    ext x; simp only [support', FaceAux.darts, Set.mem_setOf_eq, Set.mem_image, Prod.exists,
      exists_and_right, exists_eq_right]
  rw [this]; exact (FaceAux.darts_finite hfin).image _

theorem edge_count (hfin : H.edgeSet.Finite) {u v : V} (huv : H.Adj u v) :
    (H.deleteEdges {s(u, v)}).edgeSet.ncard + 1 = H.edgeSet.ncard := by
  rw [edgeSet_deleteEdges]; exact Set.ncard_sdiff_singleton_add_one huv hfin

/-- Deleting an edge on a cycle keeps the reachability. -/
theorem reach_delete_of_cycle {u v : V} (hcyc : (H.deleteEdges {s(u, v)}).Reachable u v)
    {x y : V} (hxy : H.Reachable x y) : (H.deleteEdges {s(u, v)}).Reachable x y := by
  obtain ⟨p⟩ := hxy
  induction p with
  | nil => rfl
  | @cons a b c h p ih =>
    refine Reachable.trans ?_ ih
    by_cases hE : s(a, b) = s(u, v)
    · rw [Sym2.eq_iff] at hE
      rcases hE with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hcyc
      · exact hcyc.symm
    · exact Adj.reachable (DeleteAux.adj_delete.2 ⟨h, hE⟩)

theorem support_delete_of_cycle {u v : V} (huv : H.Adj u v)
    (hcyc : (H.deleteEdges {s(u, v)}).Reachable u v) :
    support' (H.deleteEdges {s(u, v)}) = support' H := by
  have hu : ∀ {a b : V}, a ≠ b → (H.deleteEdges {s(u, v)}).Reachable a b →
      ∃ w, (H.deleteEdges {s(u, v)}).Adj a w := by
    intro a b hab ⟨p⟩
    cases p with
    | nil => exact absurd rfl hab
    | cons h _ => exact ⟨_, h⟩
  ext x
  simp only [support', Set.mem_setOf_eq]
  constructor
  · rintro ⟨y, hy⟩; exact ⟨y, (DeleteAux.adj_delete.1 hy).1⟩
  · rintro ⟨y, hy⟩
    by_cases hE : s(x, y) = s(u, v)
    · rw [Sym2.eq_iff] at hE
      rcases hE with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hu huv.ne hcyc
      · exact hu huv.ne' hcyc.symm
    · exact ⟨y, DeleteAux.adj_delete.2 ⟨hy, hE⟩⟩

theorem support_delete_pendant {u l : V} (hul : H.Adj u l) (hl : ∀ w, H.Adj l w → w = u)
    {w₀ : V} (hw₀ : H.Adj u w₀) (hw₀l : w₀ ≠ l) :
    support' (H.deleteEdges {s(u, l)}) = support' H \ {l} := by
  ext x
  simp only [support', Set.mem_sdiff, Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨hy', hE⟩ := DeleteAux.adj_delete.1 hy
    refine ⟨⟨y, hy'⟩, ?_⟩
    rintro rfl
    exact hE (by rw [hl y hy']; exact Sym2.eq_swap)
  · rintro ⟨⟨y, hy⟩, hxl⟩
    by_cases hE : s(x, y) = s(u, l)
    · rw [Sym2.eq_iff] at hE
      rcases hE with ⟨rfl, rfl⟩ | ⟨rfl, -⟩
      · refine ⟨w₀, DeleteAux.adj_delete.2 ⟨hw₀, fun h => hw₀l (Sym2.congr_right.1 h)⟩⟩
      · exact absurd rfl hxl
    · exact ⟨y, DeleteAux.adj_delete.2 ⟨hy, hE⟩⟩

/-- Deleting a pendant edge keeps the reachability between the other vertices. -/
theorem reach_delete_pendant {u l : V} (hl : ∀ w, H.Adj l w → w = u) {y : V} (hyl : y ≠ l) :
    ∀ n, ∀ x (p : H.Walk x y), p.length ≤ n → x ≠ l →
      (H.deleteEdges {s(u, l)}).Reachable x y := by
  intro n
  induction n with
  | zero =>
    intro x p hp _
    cases p with
    | nil => rfl
    | cons _ _ => simp at hp
  | succ n ih =>
    intro x p hp hxl
    cases p with
    | nil => rfl
    | @cons _ x₁ _ h p =>
      simp only [Walk.length_cons] at hp
      by_cases hx₁ : x₁ = l
      · subst hx₁
        cases p with
        | nil => exact absurd rfl hyl
        | @cons _ x₂ _ h' p' =>
          have hx : x = u := hl x h.symm
          have hx₂ : x₂ = u := hl x₂ h'
          simp only [Walk.length_cons] at hp
          have key := ih x₂ p' (by omega) (by rw [hx₂]; intro h; exact hxl (hx.trans h))
          rw [show x = x₂ from hx.trans hx₂.symm]; exact key
      · refine Reachable.trans (Adj.reachable (DeleteAux.adj_delete.2 ⟨h, ?_⟩))
          (ih x₁ p (by omega) hx₁)
        intro hE
        rw [Sym2.eq_iff] at hE
        rcases hE with ⟨-, h2⟩ | ⟨h1, -⟩
        · exact hx₁ h2
        · exact hxl h1

theorem adj_of_single {e : Sym2 V} (hE : H.edgeSet = {e}) {a b : V} (he : e = s(a, b))
    {x y : V} : H.Adj x y ↔ s(x, y) = s(a, b) := by
  rw [← mem_edgeSet, hE, he, Set.mem_singleton_iff]

/-- **Euler's formula for one edge**: two vertices and one face. -/
theorem base (R : RotationSystem G) (hH : H ≤ G) (hfin : H.edgeSet.Finite)
    (h1 : H.edgeSet.ncard = 1) :
    (support' H).ncard = 2 ∧ R.faceCount H = 1 := by
  obtain ⟨e, hE⟩ := Set.ncard_eq_one.1 h1
  induction e using Sym2.ind with
  | _ a b =>
  have hab : H.Adj a b := by rw [← mem_edgeSet, hE]; rfl
  have hadj := fun {x y : V} => adj_of_single (H := H) hE (rfl : s(a, b) = s(a, b)) (x := x) (y := y)
  have hsupp : support' H = {a, b} := by
    ext x
    simp only [support', Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff, hadj]
    constructor
    · rintro ⟨y, hy⟩; rw [Sym2.eq_iff] at hy; rcases hy with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
    · rintro (rfl | rfl)
      · exact ⟨b, rfl⟩
      · exact ⟨a, Sym2.eq_swap⟩
  refine ⟨by rw [hsupp]; exact Set.ncard_pair hab.ne, ?_⟩
  have hfab : DeleteAux.fs R H (a, b) = (b, a) := by
    simp only [DeleteAux.fs]; congr 1
    have hc : H.Adj b (R.restrictSucc H b a) := by
      rw [← induced_succ R hH]; exact (R.induced hH).succ_adj hab.symm
    rw [hadj, Sym2.eq_iff] at hc
    rcases hc with ⟨h, -⟩ | ⟨-, h⟩
    · exact absurd h hab.ne'
    · exact h
  have hper := DeleteAux.fs_periodic R hH hfin
  have hdarts : FaceAux.darts H = {(a, b), (b, a)} := by
    ext ⟨x, y⟩
    simp only [FaceAux.darts, Set.mem_setOf_eq, hadj, Sym2.eq_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff, Prod.mk.injEq]
  have hba : FaceAux.orb (DeleteAux.fs R H) (b, a) = FaceAux.orb (DeleteAux.fs R H) (a, b) :=
    FaceAux.orb_eq (hper _ hab) ⟨1, hfab⟩
  rw [DeleteAux.faceCount_eq, hdarts, Set.image_pair, hba, Set.pair_eq_singleton,
    Set.ncard_singleton]

/-- If two adjacent vertices have no other neighbours, there is no other edge in a connected graph. -/
theorem single_of_isolated {v z : V} (hvz : H.Adj v z) (hv : ∀ w, H.Adj v w → w = z)
    (hz : ∀ w, H.Adj z w → w = v)
    (hconn : ∀ u ∈ support' H, ∀ w ∈ support' H, H.Reachable u w) (hfin : H.edgeSet.Finite) :
    H.edgeSet.ncard = 1 := by
  have hstay : ∀ x (p : H.Walk v x), x = v ∨ x = z := by
    have : ∀ a x (p : H.Walk a x), (a = v ∨ a = z) → x = v ∨ x = z := by
      intro a x p
      induction p with
      | nil => exact id
      | @cons a b c h p ih =>
        intro ha
        apply ih
        rcases ha with rfl | rfl
        · exact Or.inr (hv b h)
        · exact Or.inl (hz b h)
    exact fun x p => this v x p (Or.inl rfl)
  have hsub : H.edgeSet ⊆ {s(v, z)} := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
    have hab : H.Adj a b := he
    obtain ⟨p⟩ := hconn v ⟨z, hvz⟩ a ⟨b, hab⟩
    obtain ⟨q⟩ := hconn v ⟨z, hvz⟩ b ⟨a, hab.symm⟩
    rw [Set.mem_singleton_iff, Sym2.eq_iff]
    rcases hstay a p with rfl | rfl <;> rcases hstay b q with rfl | rfl
    · exact absurd rfl hab.ne
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact absurd rfl hab.ne
  have hle := Set.ncard_le_ncard hsub
  rw [Set.ncard_singleton] at hle
  have hpos : 0 < H.edgeSet.ncard := Set.ncard_pos hfin |>.2 ⟨s(v, z), hvz⟩
  omega

end EulerAux

/-- **C2.** Euler's formula follows from `SeparatesCycles`, by deleting the edges of cycles one at
a time (each merges two faces) down to a spanning tree (one face). -/
theorem genus0_of_separatesCycles (R : RotationSystem G) (hR : R.SeparatesCycles) : R.Genus0 := by
  intro H hH hfin hne hconn
  suffices key : ∀ n, ∀ H : SimpleGraph V, H ≤ G → H.edgeSet.Finite → H.edgeSet.ncard = n →
      (support' H).Nonempty → (∀ u ∈ support' H, ∀ v ∈ support' H, H.Reachable u v) →
      ((support' H).ncard : ℤ) - H.edgeSet.ncard + R.faceCount H = 2 from
    key _ H hH hfin rfl hne hconn
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro H hH hfin hn hne hconn
  obtain ⟨v₀, w₀, h₀⟩ := hne
  have hdel : ∀ {u v : V}, (H.deleteEdges {s(u, v)}) ≤ G ∧
      (H.deleteEdges {s(u, v)}).edgeSet.Finite := fun {u v} =>
    ⟨(SimpleGraph.deleteEdges_le _).trans hH, by
      rw [SimpleGraph.edgeSet_deleteEdges]; exact hfin.sdiff⟩
  obtain ⟨v, z, hvz, hcase⟩ := EulerAux.exists_cycle_or_pendant hfin h₀
  rcases hcase with ⟨w, hvw, -, hcyc⟩ | hpend
  · -- an edge on a cycle: the two faces at it merge
    have hE := RotationSystem.EulerAux.edge_count hfin hvw
    have hsupp := EulerAux.support_delete_of_cycle hvw hcyc
    have hF := DeleteAux.faceCount_delete_merge R hH hfin hvw (hR H hH hfin hvw hcyc)
    have ih' := ih _ (by omega) (H.deleteEdges {s(v, w)}) hdel.1 hdel.2 rfl
      (by rw [hsupp]; exact ⟨v₀, w₀, h₀⟩)
      (by rw [hsupp]; exact fun a ha b hb => EulerAux.reach_delete_of_cycle hcyc (hconn a ha b hb))
    rw [hsupp] at ih'
    push_cast [← hE, ← hF] at ih' ⊢
    linarith
  by_cases hE1 : H.edgeSet.ncard = 1
  · obtain ⟨h2, hF1⟩ := EulerAux.base R hH hfin hE1
    rw [h2, hE1, hF1]; norm_num
  -- a pendant edge `zv`; `z` has another neighbour
  obtain ⟨w₁, hzw₁, hw₁v⟩ : ∃ w₁, H.Adj z w₁ ∧ w₁ ≠ v := by
    by_contra hno
    push Not at hno
    exact hE1 (EulerAux.single_of_isolated hvz hpend hno hconn hfin)
  have hzv := hvz.symm
  have hE := RotationSystem.EulerAux.edge_count hfin hzv
  have hsupp := EulerAux.support_delete_pendant hzv hpend hzw₁ hw₁v
  have hF := DeleteAux.faceCount_delete_pendant R hH hfin hzv hpend hzw₁ hw₁v
  have hvS : v ∈ support' H := ⟨z, hvz⟩
  have hS := Set.ncard_sdiff_singleton_add_one hvS (EulerAux.support_finite hfin)
  have ih' := ih _ (by omega) (H.deleteEdges {s(z, v)}) hdel.1 hdel.2 rfl
    (by rw [hsupp]; exact ⟨z, ⟨v, hzv⟩, hvz.ne'⟩)
    (by
      rw [hsupp]
      rintro a ⟨ha, hav⟩ b ⟨hb, hbv⟩
      obtain ⟨p⟩ := hconn a ha b hb
      exact EulerAux.reach_delete_pendant hpend hbv _ a p le_rfl hav)
  rw [hsupp, hF] at ih'
  push_cast [← hE, ← hS] at ih' ⊢
  linarith

end RotationSystem

/-- A subdivision of `K₃,₃` in `G`: six distinct branch vertices `a i`, `b j` and nine paths
`p i j` from `a i` to `b j`, whose interiors avoid the branch vertices and each other. -/
structure K33Subdivision (G : SimpleGraph V) where
  a : Fin 3 → V
  b : Fin 3 → V
  path : ∀ i j, G.Walk (a i) (b j)
  isPath : ∀ i j, (path i j).IsPath
  a_inj : Function.Injective a
  b_inj : Function.Injective b
  a_ne_b : ∀ i j, a i ≠ b j
  internal : ∀ i j, ∀ x ∈ (path i j).support, x ∈ Set.range a ∪ Set.range b → x = a i ∨ x = b j
  disjoint : ∀ i j i' j', (i, j) ≠ (i', j') → ∀ x ∈ (path i j).support, x ∈ (path i' j').support →
    x ∈ Set.range a ∪ Set.range b

namespace K33Aux

open SimpleGraph

variable {W : Type} {G : SimpleGraph W}

/-- An edge at the start of a path is its first edge. -/
theorem eq_snd_of_mem_edges {u v w : W} {p : G.Walk u v} (hp : p.IsPath)
    (he : s(u, w) ∈ p.edges) : w = p.snd := by
  cases p with
  | nil => simp at he
  | @cons _ y _ h q =>
    rw [Walk.snd_cons]
    rw [Walk.edges_cons, List.mem_cons] at he
    rcases he with he | he
    · exact Sym2.congr_right.1 he
    · exact absurd (q.fst_mem_support_of_mem_edges he) ((Walk.cons_isPath_iff h q).1 hp).2

/-- An edge at the end of a path is its last edge. -/
theorem eq_penultimate_of_mem_edges {u v w : W} {p : G.Walk u v} (hp : p.IsPath)
    (he : s(v, w) ∈ p.edges) : w = p.penultimate := by
  rw [← Walk.snd_reverse]
  exact eq_snd_of_mem_edges hp.reverse (by rw [Walk.edges_reverse, List.mem_reverse]; exact he)

/-- **Following a path through vertices of degree two.** If the vertices of `prev :: q` other than
the end have no neighbours in `H` but their neighbours on the walk, the face successor follows the
walk to its end and turns there. -/
theorem follow (R : RotationSystem G) {H : SimpleGraph W} (hH : H ≤ G) :
    ∀ {x v : W} (q : G.Walk x v) (prev : W) (hprev : G.Adj prev x), H.Adj prev x →
      (∀ e ∈ q.edges, e ∈ H.edgeSet) → (prev :: q.support).Nodup →
      (∀ z ∈ q.support, z ≠ v → ∀ w, H.Adj z w → s(z, w) ∈ (Walk.cons hprev q).edges) →
      (∃ z, s(z, v) ∈ (Walk.cons hprev q).edges ∧
        (RotationSystem.DeleteAux.fs R H)^[q.length + 1] (prev, x) =
          (v, R.restrictSucc H v z)) ∧
      ∀ d ∈ (Walk.cons hprev q).darts,
        d.toProd ∈ RotationSystem.FaceAux.orb (RotationSystem.DeleteAux.fs R H) (prev, x) := by
  intro x v q
  induction q with
  | nil =>
    intro prev hprev hH' _ _ _
    refine ⟨⟨prev, by simp, rfl⟩, fun d hd => ?_⟩
    simp only [Walk.darts_cons, Walk.darts_nil, List.mem_singleton] at hd
    subst hd; exact ⟨0, rfl⟩
  | @cons x y v h q' ih =>
    intro prev hprev hH' hedges hnd hglob
    have hnd' := List.nodup_cons.1 hnd
    have hnd'' := List.nodup_cons.1 (by simpa using hnd'.2)
    have hxy : H.Adj x y := hedges s(x, y) (by simp)
    have hyprev : y ≠ prev := fun h' => hnd'.1 (by
      rw [Walk.support_cons, ← h']; exact List.mem_cons_of_mem _ q'.start_mem_support)
    -- at `x` the face successor goes on to `y`
    have hstep : RotationSystem.DeleteAux.fs R H (prev, x) = (x, y) := by
      simp only [RotationSystem.DeleteAux.fs]
      congr 1
      have hc : H.Adj x (R.restrictSucc H x prev) := by
        rw [← RotationSystem.induced_succ R hH]
        exact (R.induced hH).succ_adj hH'.symm
      have hcne := RotationSystem.DeleteAux.restrictSucc_ne R hH hH'.symm hxy hyprev
      have hxv : x ≠ v := fun h' => hnd''.1 (h' ▸ q'.end_mem_support)
      have hmem := hglob x (by simp) hxv _ hc
      rw [Walk.edges_cons, Walk.edges_cons, List.mem_cons, List.mem_cons] at hmem
      rcases hmem with h1 | h1 | h1
      · rw [Sym2.eq_iff] at h1
        rcases h1 with ⟨h2, -⟩ | ⟨-, h2⟩
        · exact absurd h2 (hH'.ne.symm)
        · exact absurd h2 hcne
      · exact Sym2.congr_right.1 h1
      · exact absurd (q'.fst_mem_support_of_mem_edges h1) hnd''.1
    have hglob' : ∀ z ∈ q'.support, z ≠ v → ∀ w, H.Adj z w → s(z, w) ∈ (Walk.cons h q').edges := by
      intro z hz hzv w hzw
      have hmem := hglob z (by simp [hz]) hzv w hzw
      rw [Walk.edges_cons, List.mem_cons] at hmem
      rcases hmem with h1 | h1
      · rw [Sym2.eq_iff] at h1
        rcases h1 with ⟨rfl, -⟩ | ⟨rfl, -⟩
        · exact absurd (by simp [hz]) hnd'.1
        · exact absurd hz hnd''.1
      · exact h1
    obtain ⟨⟨z, hz, hfz⟩, hdarts⟩ := ih x h hxy (fun e he => hedges e (by simp [he]))
      (by simpa using hnd'.2) hglob'
    refine ⟨⟨z, by rw [Walk.edges_cons]; exact List.mem_cons_of_mem _ hz, ?_⟩, fun d hd => ?_⟩
    · rw [Walk.length_cons, Function.iterate_succ_apply, hstep]; exact hfz
    · rw [Walk.darts_cons, List.mem_cons] at hd
      rcases hd with rfl | hd
      · exact ⟨0, rfl⟩
      · exact RotationSystem.FaceAux.orb_subset ⟨1, by rw [Function.iterate_one]; exact hstep⟩
          (hdarts d hd)

theorem snd_mem_edges {u v : W} {p : G.Walk u v} (hp : ¬ p.Nil) : s(u, p.snd) ∈ p.edges := by
  have := List.mem_cons_self (a := s(u, p.snd)) (l := p.tail.edges)
  rw [← Walk.edges_cons (p.adj_snd hp) p.tail, p.cons_tail_eq hp] at this
  exact this

theorem penultimate_mem_edges {u v : W} {p : G.Walk u v} (hp : ¬ p.Nil) :
    s(p.penultimate, v) ∈ p.edges := by
  have := snd_mem_edges (p := p.reverse) (by simpa using hp)
  rw [Walk.snd_reverse, Walk.edges_reverse, List.mem_reverse, Sym2.eq_swap] at this
  exact this

/-- `follow` for a whole path, from its first dart. -/
theorem follow_path (R : RotationSystem G) {H : SimpleGraph W} (hH : H ≤ G) {c c' : W}
    (q : G.Walk c c') (hq : q.IsPath) (hnil : ¬ q.Nil) (hedges : ∀ e ∈ q.edges, e ∈ H.edgeSet)
    (hglob : ∀ z ∈ q.support, z ≠ c → z ≠ c' → ∀ w, H.Adj z w → s(z, w) ∈ q.edges) :
    (∃ z, s(z, c') ∈ q.edges ∧
      (RotationSystem.DeleteAux.fs R H)^[q.length] (c, q.snd) = (c', R.restrictSucc H c' z)) ∧
      ∀ d ∈ q.darts,
        d.toProd ∈ RotationSystem.FaceAux.orb (RotationSystem.DeleteAux.fs R H) (c, q.snd) := by
  have heq := q.cons_tail_eq hnil
  have hnd : (c :: q.tail.support).Nodup := by
    have := hq.support_nodup; rw [← heq, Walk.support_cons] at this; exact this
  obtain ⟨h1, h2⟩ := follow R hH q.tail c (q.adj_snd hnil) (hedges _ (snd_mem_edges hnil))
    (fun e he => hedges e (by rw [← heq, Walk.edges_cons]; exact List.mem_cons_of_mem _ he)) hnd
    (fun z hz hzc' w hzw => by
      rw [heq]
      exact hglob z (by rw [← heq, Walk.support_cons]; exact List.mem_cons_of_mem _ hz)
        (fun h => (List.nodup_cons.1 hnd).1 (h ▸ hz)) hzc' w hzw)
  rw [heq] at h1 h2
  rw [← Walk.length_tail_add_one hnil]
  exact ⟨h1, h2⟩

variable (K : K33Subdivision G)

/-- The graph of a subdivision: the edges of its paths. -/
def graph : SimpleGraph W := SimpleGraph.fromEdgeSet {e | ∃ i j, e ∈ (K.path i j).edges}

theorem graph_adj {x y : W} : (graph K).Adj x y ↔ ∃ i j, s(x, y) ∈ (K.path i j).edges := by
  rw [graph, fromEdgeSet_adj, Set.mem_setOf_eq]
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  obtain ⟨i, j, he⟩ := h
  exact G.ne_of_adj ((K.path i j).edges_subset_edgeSet he)

theorem graph_le : graph K ≤ G := fun x y h => by
  obtain ⟨i, j, he⟩ := (graph_adj K).1 h
  exact (K.path i j).edges_subset_edgeSet he

theorem edge_mem {i j : Fin 3} {e : Sym2 W} (he : e ∈ (K.path i j).edges) :
    e ∈ (graph K).edgeSet := by
  induction e using Sym2.ind with
  | _ x y => exact (graph_adj K).2 ⟨i, j, he⟩

theorem graph_finite : (graph K).edgeSet.Finite := by
  refine (Set.finite_iUnion fun i => Set.finite_iUnion fun j =>
    (K.path i j).edges.finite_toSet).subset fun e he => ?_
  induction e using Sym2.ind with
  | _ x y =>
    obtain ⟨i, j, h⟩ := (graph_adj K).1 he
    exact Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨j, h⟩⟩

theorem not_nil (i j : Fin 3) : ¬ (K.path i j).Nil := Walk.not_nil_of_ne (K.a_ne_b i j)

/-- The neighbours of `a i` are the second vertices of its three paths. -/
theorem adj_a {i : Fin 3} {w : W} (h : (graph K).Adj (K.a i) w) : ∃ j, w = (K.path i j).snd := by
  obtain ⟨i', j, he⟩ := (graph_adj K).1 h
  have hmem := (K.path i' j).fst_mem_support_of_mem_edges he
  rcases K.internal i' j _ hmem (Or.inl ⟨i, rfl⟩) with h1 | h1
  · obtain rfl := K.a_inj h1
    exact ⟨j, eq_snd_of_mem_edges (K.isPath _ j) he⟩
  · exact absurd h1 (K.a_ne_b i j)

/-- The neighbours of `b j` are the penultimate vertices of its three paths. -/
theorem adj_b {j : Fin 3} {w : W} (h : (graph K).Adj (K.b j) w) :
    ∃ i, w = (K.path i j).penultimate := by
  obtain ⟨i, j', he⟩ := (graph_adj K).1 h
  have hmem := (K.path i j').fst_mem_support_of_mem_edges he
  rcases K.internal i j' _ hmem (Or.inr ⟨j, rfl⟩) with h1 | h1
  · exact absurd h1.symm (K.a_ne_b i j)
  · obtain rfl := K.b_inj h1
    exact ⟨i, eq_penultimate_of_mem_edges (K.isPath i _) he⟩

/-- A vertex of a path that is not one of its ends is not a branch vertex. -/
theorem not_branch {i j : Fin 3} {z : W} (hz : z ∈ (K.path i j).support) (ha : z ≠ K.a i)
    (hb : z ≠ K.b j) : z ∉ Set.range K.a ∪ Set.range K.b := fun h =>
  (K.internal i j z hz h).elim ha hb

theorem snd_injective (i : Fin 3) : Function.Injective fun j => (K.path i j).snd := by
  intro j j' h
  simp only at h
  by_contra hne
  have hz : (K.path i j).snd ∈ (K.path i j).support := (K.path i j).getVert_mem_support 1
  have hz' : (K.path i j).snd ∈ (K.path i j').support := h ▸ (K.path i j').getVert_mem_support 1
  have hbr := K.disjoint i j i j' (by simp [hne]) _ hz hz'
  have hne_a : (K.path i j).snd ≠ K.a i :=
    ((K.path i j).adj_snd (not_nil K i j)).ne.symm
  have hne_a' : (K.path i j').snd ≠ K.a i :=
    ((K.path i j').adj_snd (not_nil K i j')).ne.symm
  rcases K.internal i j _ hz hbr with h1 | h1
  · exact hne_a h1
  rcases K.internal i j' _ hz' hbr with h2 | h2
  · exact hne_a (h2)
  exact hne (K.b_inj (h1.symm.trans h2))

theorem penultimate_injective (j : Fin 3) :
    Function.Injective fun i => (K.path i j).penultimate := by
  intro i i' h
  simp only at h
  by_contra hne
  have hmem : ∀ i, (K.path i j).penultimate ∈ (K.path i j).support := fun i =>
    (K.path i j).getVert_mem_support _
  have hz' : (K.path i j).penultimate ∈ (K.path i' j).support := h ▸ hmem i'
  have hbr := K.disjoint i j i' j (by simp [hne]) _ (hmem i) hz'
  have hne_b : ∀ i, (K.path i j).penultimate ≠ K.b j := fun i =>
    ((K.path i j).adj_penultimate (not_nil K i j)).ne
  rcases K.internal i j _ (hmem i) hbr with h1 | h1
  · rcases K.internal i' j _ hz' hbr with h2 | h2
    · exact hne (K.a_inj (h1.symm.trans h2))
    · exact hne_b i h2
  · exact hne_b i h1

/-- The edges of the subdivision at an interior vertex of a path are edges of that path. -/
theorem hglob {i j : Fin 3} {z : W} (hz : z ∈ (K.path i j).support) (ha : z ≠ K.a i)
    (hb : z ≠ K.b j) {w : W} (hzw : (graph K).Adj z w) : s(z, w) ∈ (K.path i j).edges := by
  obtain ⟨i', j', he⟩ := (graph_adj K).1 hzw
  by_cases hij : (i, j) = (i', j')
  · simp only [Prod.mk.injEq] at hij; obtain ⟨rfl, rfl⟩ := hij; exact he
  · exact absurd (K.disjoint i j i' j' hij z hz ((K.path i' j').fst_mem_support_of_mem_edges he))
      (not_branch K hz ha hb)

/-- The branch dart leaving `a i` along the path to `b j`. -/
def bp (i j : Fin 3) : W × W := (K.a i, (K.path i j).snd)

/-- The branch dart leaving `b j` along the path to `a i`. -/
def bm (i j : Fin 3) : W × W := (K.b j, (K.path i j).penultimate)

theorem adj_snd_graph (i j : Fin 3) : (graph K).Adj (K.a i) (K.path i j).snd :=
  (graph_adj K).2 ⟨i, j, snd_mem_edges (not_nil K i j)⟩

theorem adj_penultimate_graph (i j : Fin 3) : (graph K).Adj (K.b j) (K.path i j).penultimate :=
  ((graph_adj K).2 ⟨i, j, penultimate_mem_edges (not_nil K i j)⟩).symm

theorem exists_ne (i : Fin 3) : ∃ i', i' ≠ i := ⟨i + 1, by fin_cases i <;> decide⟩

/-- From the dart leaving `a i` towards `b j`, the face reaches a dart leaving `b j` along another
path; all darts of the path lie on this face. -/
theorem next_plus (R : RotationSystem G) (i j : Fin 3) :
    (∃ i', i' ≠ i ∧ bm K i' j ∈
      RotationSystem.FaceAux.orb (RotationSystem.DeleteAux.fs R (graph K)) (bp K i j)) ∧
    ∀ d ∈ (K.path i j).darts,
      d.toProd ∈ RotationSystem.FaceAux.orb (RotationSystem.DeleteAux.fs R (graph K)) (bp K i j) := by
  obtain ⟨⟨z, hz, hf⟩, hd⟩ := follow_path R (graph_le K) (K.path i j) (K.isPath i j)
    (not_nil K i j) (fun e he => edge_mem K he) (fun z hz ha hb w hzw => hglob K hz ha hb hzw)
  refine ⟨?_, hd⟩
  have hz' : z = (K.path i j).penultimate :=
    eq_penultimate_of_mem_edges (K.isPath i j) (by rw [Sym2.eq_swap]; exact hz)
  subst hz'
  have hc : (graph K).Adj (K.b j) (R.restrictSucc (graph K) (K.b j) (K.path i j).penultimate) := by
    rw [← RotationSystem.induced_succ R (graph_le K)]
    exact (R.induced (graph_le K)).succ_adj (adj_penultimate_graph K i j)
  obtain ⟨i', hi'⟩ := adj_b K hc
  refine ⟨i', fun h => ?_, (K.path i j).length, by simp only [bp, bm]; rw [hf, hi']⟩
  subst h
  obtain ⟨i'', hi''⟩ := exists_ne i'
  exact RotationSystem.DeleteAux.restrictSucc_ne R (graph_le K) (adj_penultimate_graph K i' j)
    (adj_penultimate_graph K i'' j) (fun h => hi'' (penultimate_injective K j h)) hi'

/-- From the dart leaving `b j` towards `a i`, the face reaches a dart leaving `a i` along another
path; all darts of the reversed path lie on this face. -/
theorem next_minus (R : RotationSystem G) (i j : Fin 3) :
    (∃ j', j' ≠ j ∧ bp K i j' ∈
      RotationSystem.FaceAux.orb (RotationSystem.DeleteAux.fs R (graph K)) (bm K i j)) ∧
    ∀ d ∈ (K.path i j).reverse.darts,
      d.toProd ∈ RotationSystem.FaceAux.orb (RotationSystem.DeleteAux.fs R (graph K)) (bm K i j) := by
  have hb : bm K i j = (K.b j, (K.path i j).reverse.snd) := by rw [bm, Walk.snd_reverse]
  rw [hb]
  obtain ⟨⟨z, hz, hf⟩, hd⟩ := follow_path R (graph_le K) (K.path i j).reverse (K.isPath i j).reverse
    (by simpa using not_nil K i j)
    (fun e he => edge_mem K (by rw [Walk.edges_reverse, List.mem_reverse] at he; exact he))
    (fun z hz hb ha w hzw => by
      rw [Walk.support_reverse, List.mem_reverse] at hz
      rw [Walk.edges_reverse, List.mem_reverse]; exact hglob K hz ha hb hzw)
  refine ⟨?_, hd⟩
  have hz' : z = (K.path i j).snd := eq_snd_of_mem_edges (K.isPath i j) (by
    rw [Walk.edges_reverse, List.mem_reverse, Sym2.eq_swap] at hz; exact hz)
  subst hz'
  have hc : (graph K).Adj (K.a i) (R.restrictSucc (graph K) (K.a i) (K.path i j).snd) := by
    rw [← RotationSystem.induced_succ R (graph_le K)]
    exact (R.induced (graph_le K)).succ_adj (adj_snd_graph K i j)
  obtain ⟨j', hj'⟩ := adj_a K hc
  refine ⟨j', fun h => ?_, (K.path i j).reverse.length, by simp only [bp]; rw [hf, hj']⟩
  subst h
  obtain ⟨j'', hj''⟩ := exists_ne j'
  exact RotationSystem.DeleteAux.restrictSucc_ne R (graph_le K) (adj_snd_graph K i j')
    (adj_snd_graph K i j'') (fun h => hj'' (snd_injective K i h)) hj'

/-- Every face of the subdivision is the face of a dart leaving some `a i`. -/
theorem face_eq_bp (R : RotationSystem G) {d : W × W}
    (hd : d ∈ RotationSystem.FaceAux.darts (graph K)) : ∃ i j,
      RotationSystem.FaceAux.orb (RotationSystem.DeleteAux.fs R (graph K)) d =
      RotationSystem.FaceAux.orb (RotationSystem.DeleteAux.fs R (graph K)) (bp K i j) := by
  have hper := RotationSystem.DeleteAux.fs_periodic R (graph_le K) (graph_finite K)
  obtain ⟨x, y⟩ := d
  obtain ⟨i, j, he⟩ := (graph_adj K).1 hd
  obtain ⟨e, he, hee⟩ := List.mem_map.1 he
  rw [Dart.edge, Sym2.eq_iff] at hee
  rcases hee with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hmem := (next_plus K R i j).2 e he
    rw [show e.toProd = (x, y) from Prod.ext h1 h2] at hmem
    exact ⟨i, j, RotationSystem.FaceAux.orb_eq (hper _ (adj_snd_graph K i j)) hmem⟩
  · have hmem := (next_minus K R i j).2 e.symm (by
      rw [Walk.darts_reverse, List.mem_reverse, List.mem_map]; exact ⟨e, he, rfl⟩)
    rw [show e.symm.toProd = (x, y) from Prod.ext h2 h1] at hmem
    obtain ⟨j', -, hj'⟩ := (next_minus K R i j).1
    refine ⟨i, j', ?_⟩
    rw [RotationSystem.FaceAux.orb_eq (hper _ (adj_penultimate_graph K i j)) hmem,
      RotationSystem.FaceAux.orb_eq (hper _ (adj_penultimate_graph K i j)) hj']

/-- **The faces of a subdivision of `K₃,₃`**: every face contains four of the eighteen branch
darts (consecutive branch vertices alternate between the sides and change at each step), so
there are at most four faces, for any rotation system. -/
theorem faceCount_le (R : RotationSystem G) : R.faceCount (graph K) ≤ 4 := by
  classical
  set f := RotationSystem.DeleteAux.fs R (graph K) with hf
  have hper := RotationSystem.DeleteAux.fs_periodic R (graph_le K) (graph_finite K)
  set Cf : Finset (Set (W × W)) :=
    Finset.univ.image (fun ij : Fin 3 × Fin 3 => RotationSystem.FaceAux.orb f (bp K ij.1 ij.2))
  set BD : Finset (W × W) := Finset.univ.image (fun ij : Fin 3 × Fin 3 => bp K ij.1 ij.2) ∪
    Finset.univ.image (fun ij : Fin 3 × Fin 3 => bm K ij.1 ij.2)
  have hBD : BD.card ≤ 18 := by
    refine (Finset.card_union_le _ _).trans ?_
    have h1 := Finset.card_image_le (s := (Finset.univ : Finset (Fin 3 × Fin 3)))
      (f := fun ij => bp K ij.1 ij.2)
    have h2 := Finset.card_image_le (s := (Finset.univ : Finset (Fin 3 × Fin 3)))
      (f := fun ij => bm K ij.1 ij.2)
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at h1 h2
    omega
  have hsub : RotationSystem.FaceAux.orb f '' RotationSystem.FaceAux.darts (graph K) ⊆ ↑Cf := by
    rintro _ ⟨d, hd, rfl⟩
    obtain ⟨i, j, h⟩ := face_eq_bp K R hd
    rw [h]; exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨(i, j), Finset.mem_univ _, rfl⟩)
  have hfour : ∀ O ∈ Cf, 4 ≤ (BD.filter (· ∈ O)).card := by
    intro O hO
    obtain ⟨⟨i, j⟩, -, rfl⟩ := Finset.mem_image.1 hO
    obtain ⟨i₁, hi₁, h₁⟩ := (next_plus K R i j).1
    obtain ⟨j₁, hj₁, h₂⟩ := (next_minus K R i₁ j).1
    obtain ⟨i₂, -, h₃⟩ := (next_plus K R i₁ j₁).1
    have h₂' := RotationSystem.FaceAux.orb_subset h₁ h₂
    have h₃' := RotationSystem.FaceAux.orb_subset h₂' h₃
    have hnd : [bp K i j, bm K i₁ j, bp K i₁ j₁, bm K i₂ j₁].Nodup := by
      have hab : ∀ i j, K.a i ≠ K.b j := K.a_ne_b
      simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil,
        not_false_eq_true, List.nodup_nil, and_true]
      refine ⟨⟨fun h => hab i j (congrArg Prod.fst h),
        fun h => hi₁ (K.a_inj (congrArg Prod.fst h)).symm,
        fun h => hab i j₁ (congrArg Prod.fst h)⟩,
        ⟨fun h => hab i₁ j (congrArg Prod.fst h).symm,
        fun h => hj₁ (K.b_inj (congrArg Prod.fst h)).symm⟩,
        fun h => hab i₁ j₁ (congrArg Prod.fst h)⟩
    have h4 : [bp K i j, bm K i₁ j, bp K i₁ j₁, bm K i₂ j₁].toFinset.card = 4 := by
      rw [List.toFinset_card_of_nodup hnd]; rfl
    rw [← h4]
    refine Finset.card_le_card fun d hd => ?_
    rw [List.mem_toFinset, List.mem_cons, List.mem_cons, List.mem_cons, List.mem_singleton] at hd
    rw [Finset.mem_filter]
    rcases hd with rfl | rfl | rfl | rfl
    · exact ⟨Finset.mem_union_left _ (Finset.mem_image.2 ⟨(i, j), Finset.mem_univ _, rfl⟩),
        RotationSystem.FaceAux.mem_orb_self f _⟩
    · exact ⟨Finset.mem_union_right _ (Finset.mem_image.2 ⟨(i₁, j), Finset.mem_univ _, rfl⟩), h₁⟩
    · exact ⟨Finset.mem_union_left _ (Finset.mem_image.2 ⟨(i₁, j₁), Finset.mem_univ _, rfl⟩), h₂'⟩
    · exact ⟨Finset.mem_union_right _ (Finset.mem_image.2 ⟨(i₂, j₁), Finset.mem_univ _, rfl⟩), h₃'⟩
  have hdisj : (↑Cf : Set (Set (W × W))).PairwiseDisjoint (fun O => BD.filter (· ∈ O)) := by
    intro O hO O' hO' hne
    rw [Function.onFun, Finset.disjoint_left]
    intro d hd hd'
    rw [Finset.mem_filter] at hd hd'
    obtain ⟨⟨i, j⟩, -, rfl⟩ := Finset.mem_image.1 hO
    obtain ⟨⟨i', j'⟩, -, rfl⟩ := Finset.mem_image.1 hO'
    exact hne ((RotationSystem.FaceAux.orb_eq (hper _ (adj_snd_graph K i j)) hd.2).symm.trans
      (RotationSystem.FaceAux.orb_eq (hper _ (adj_snd_graph K i' j')) hd'.2))
  have hsum := Finset.card_biUnion hdisj
  have hle : (Cf.biUnion fun O => BD.filter (· ∈ O)).card ≤ BD.card :=
    Finset.card_le_card (Finset.biUnion_subset.2 fun O _ => Finset.filter_subset _ _)
  have hnsmul := Finset.card_nsmul_le_sum Cf (fun O => (BD.filter (· ∈ O)).card) 4 hfour
  simp only [smul_eq_mul] at hnsmul
  have hC : Cf.card ≤ 4 := by omega
  rw [RotationSystem.DeleteAux.faceCount_eq]
  calc _ ≤ (↑Cf : Set (Set (W × W))).ncard := Set.ncard_le_ncard hsub Cf.finite_toSet
    _ = Cf.card := Set.ncard_coe_finset _
    _ ≤ 4 := hC

theorem exists_edge_of_mem_support {u v : W} {p : G.Walk u v} (hp : ¬ p.Nil) {x : W}
    (hx : x ∈ p.support) : ∃ y, s(x, y) ∈ p.edges := by
  induction p with
  | nil => exact absurd Walk.Nil.nil hp
  | @cons a b c h q ih =>
    rw [Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨b, by simp⟩
    · by_cases hq : q.Nil
      · have hbc := hq.eq; subst hbc
        rw [Walk.eq_nil_iff_nil.2 hq] at hx
        simp only [Walk.support_nil, List.mem_singleton] at hx
        subst hx; exact ⟨a, by simp [Sym2.eq_swap]⟩
      · obtain ⟨y, hy⟩ := ih hq hx
        exact ⟨y, by rw [Walk.edges_cons]; exact List.mem_cons_of_mem _ hy⟩

/-- Distinct paths of the subdivision have no common edge. -/
theorem edge_disj {i j i' j' : Fin 3} (hne : (i, j) ≠ (i', j')) {e : Sym2 W}
    (he : e ∈ (K.path i j).edges) (he' : e ∈ (K.path i' j').edges) : False := by
  induction e using Sym2.ind with
  | _ x y =>
  have hxy : x ≠ y := G.ne_of_adj ((K.path i j).edges_subset_edgeSet he)
  have hbx : x ∈ Set.range K.a ∪ Set.range K.b := K.disjoint i j i' j' hne x
    ((K.path i j).fst_mem_support_of_mem_edges he) ((K.path i' j').fst_mem_support_of_mem_edges he')
  have hby : y ∈ Set.range K.a ∪ Set.range K.b := K.disjoint i j i' j' hne y
    ((K.path i j).snd_mem_support_of_mem_edges he) ((K.path i' j').snd_mem_support_of_mem_edges he')
  have hx := K.internal i j x ((K.path i j).fst_mem_support_of_mem_edges he) hbx
  have hy := K.internal i j y ((K.path i j).snd_mem_support_of_mem_edges he) hby
  have hx' := K.internal i' j' x ((K.path i' j').fst_mem_support_of_mem_edges he') hbx
  have hy' := K.internal i' j' y ((K.path i' j').snd_mem_support_of_mem_edges he') hby
  have key : ∀ z, (z = x ∨ z = y) → (z = K.a i' ∨ z = K.b j') := by
    rintro z (rfl | rfl); exacts [hx', hy']
  have ha : K.a i = x ∨ K.a i = y := by
    rcases hx with h | h
    · exact Or.inl h.symm
    · rcases hy with h' | h'
      · exact Or.inr h'.symm
      · exact absurd (h.trans h'.symm) hxy
  have hb : K.b j = x ∨ K.b j = y := by
    rcases hx with h | h
    · rcases hy with h' | h'
      · exact absurd (h.trans h'.symm) hxy
      · exact Or.inr h'.symm
    · exact Or.inl h.symm
  apply hne
  rcases key _ ha with h1 | h1
  · rcases key _ hb with h2 | h2
    · exact absurd h2.symm (K.a_ne_b _ _)
    · rw [K.a_inj h1, K.b_inj h2]
  · exact absurd h1 (K.a_ne_b _ _)

/-- **`V - E = -3`** for a subdivision of `K₃,₃`: six branch vertices, and each path of length `ℓ`
has `ℓ - 1` interior vertices. -/
theorem euler_char :
    ((RotationSystem.support' (graph K)).ncard : ℤ) - (graph K).edgeSet.ncard = -3 := by
  classical
  set Br : Finset W := Finset.univ.image K.a ∪ Finset.univ.image K.b with hBr
  set I : Fin 3 × Fin 3 → Finset W := fun ij => (K.path ij.1 ij.2).support.toFinset \ Br with hI
  set Ef : Fin 3 × Fin 3 → Finset (Sym2 W) := fun ij => (K.path ij.1 ij.2).edges.toFinset
  have hmemBr : ∀ x, x ∈ Br ↔ x ∈ Set.range K.a ∪ Set.range K.b := by
    intro x; simp [hBr]
  -- the vertices
  have hsupp : RotationSystem.support' (graph K) = ↑(Br ∪ Finset.univ.biUnion I) := by
    ext x
    simp only [RotationSystem.support', Set.mem_setOf_eq, Finset.coe_union, Finset.coe_biUnion,
      Finset.coe_univ, Set.mem_univ, Set.iUnion_true, Set.mem_union, Finset.mem_coe,
      Set.mem_iUnion, hI, Finset.mem_sdiff, List.mem_toFinset, Prod.exists]
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨i, j, he⟩ := (graph_adj K).1 hy
      by_cases hx : x ∈ Br
      · exact Or.inl hx
      · exact Or.inr ⟨i, j, (K.path i j).fst_mem_support_of_mem_edges he, hx⟩
    · rintro (hx | ⟨i, j, hx, -⟩)
      · rw [hmemBr] at hx
        rcases hx with ⟨i, rfl⟩ | ⟨j, rfl⟩
        · exact ⟨_, adj_snd_graph K i 0⟩
        · exact ⟨_, adj_penultimate_graph K 0 j⟩
      · obtain ⟨y, hy⟩ := exists_edge_of_mem_support (not_nil K i j) hx
        exact ⟨y, (graph_adj K).2 ⟨i, j, hy⟩⟩
  have hBrc : Br.card = 6 := by
    rw [hBr, Finset.card_union_of_disjoint, Finset.card_image_of_injective _ K.a_inj,
      Finset.card_image_of_injective _ K.b_inj]
    · simp
    · rw [Finset.disjoint_left]
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      rintro _ ⟨i, rfl⟩ j h; exact K.a_ne_b i j h.symm
  have hIc : ∀ ij, (I ij).card + 1 = (K.path ij.1 ij.2).length := by
    rintro ⟨i, j⟩
    have hinter : Br ∩ (K.path i j).support.toFinset = {K.a i, K.b j} := by
      ext x
      simp only [Finset.mem_inter, List.mem_toFinset, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hx, hx'⟩; exact K.internal i j x hx' ((hmemBr x).1 hx)
      · rintro (rfl | rfl)
        · exact ⟨(hmemBr _).2 (Or.inl ⟨i, rfl⟩), (K.path i j).start_mem_support⟩
        · exact ⟨(hmemBr _).2 (Or.inr ⟨j, rfl⟩), (K.path i j).end_mem_support⟩
    have hT : (K.path i j).support.toFinset.card = (K.path i j).length + 1 := by
      rw [List.toFinset_card_of_nodup (K.isPath i j).support_nodup, Walk.length_support]
    have := Finset.card_sdiff (s := Br) (t := (K.path i j).support.toFinset)
    rw [hinter, Finset.card_pair (K.a_ne_b i j), hT] at this
    have hlen : 1 ≤ (K.path i j).length := by
      have := not_nil K i j; rw [← Walk.length_eq_zero_iff] at this; omega
    simp only [hI]; omega
  have hIdisj : (↑(Finset.univ : Finset (Fin 3 × Fin 3)) : Set (Fin 3 × Fin 3)).PairwiseDisjoint I := by
    rintro ⟨i, j⟩ - ⟨i', j'⟩ - hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx hx'
    simp only [hI, Finset.mem_sdiff, List.mem_toFinset] at hx hx'
    exact hx.2 ((hmemBr x).2 (K.disjoint i j i' j' hne x hx.1 hx'.1))
  have hVc : (Br ∪ Finset.univ.biUnion I).card = 6 + ∑ ij, (I ij).card := by
    rw [Finset.card_union_of_disjoint, hBrc, Finset.card_biUnion hIdisj]
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨ij, -, hij⟩ := Finset.mem_biUnion.1 hx'
    exact (Finset.mem_sdiff.1 hij).2 hx
  -- the edges
  have hedge : (graph K).edgeSet = ↑(Finset.univ.biUnion Ef) := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [mem_edgeSet, graph_adj, Finset.coe_biUnion, Finset.coe_univ, Set.mem_univ,
        Set.iUnion_true, Set.mem_iUnion, Finset.mem_coe, List.mem_toFinset, Prod.exists, Ef]
  have hEdisj : (↑(Finset.univ : Finset (Fin 3 × Fin 3)) : Set (Fin 3 × Fin 3)).PairwiseDisjoint
      Ef := by
    rintro ⟨i, j⟩ - ⟨i', j'⟩ - hne
    rw [Function.onFun, Finset.disjoint_left]
    intro e he he'
    simp only [Ef, List.mem_toFinset] at he he'
    induction e using Sym2.ind with
    | _ x y =>
    exact edge_disj K hne he he'
  have hEc : (Finset.univ.biUnion Ef).card = ∑ ij : Fin 3 × Fin 3, (K.path ij.1 ij.2).length := by
    rw [Finset.card_biUnion hEdisj]
    refine Finset.sum_congr rfl fun ij _ => ?_
    simp only [Ef]
    rw [List.toFinset_card_of_nodup (K.isPath _ _).isTrail.edges_nodup, Walk.length_edges]
  rw [hsupp, hedge, Set.ncard_coe_finset, Set.ncard_coe_finset, hVc, hEc]
  have hsum : ∑ ij : Fin 3 × Fin 3, (K.path ij.1 ij.2).length =
      ∑ ij : Fin 3 × Fin 3, ((I ij).card + 1) :=
    Finset.sum_congr rfl fun ij _ => (hIc ij).symm
  rw [hsum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ]
  simp only [Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
  push_cast; ring

theorem reach_a {i j : Fin 3} {z : W} (hz : z ∈ (K.path i j).support) :
    (graph K).Reachable (K.a i) z := by
  classical
  exact ⟨((K.path i j).takeUntil z hz).transfer (graph K) fun e he =>
    edge_mem K ((K.path i j).edges_takeUntil_subset_edges hz he)⟩

theorem reach_a0 {u : W} (hu : u ∈ RotationSystem.support' (graph K)) :
    (graph K).Reachable (K.a 0) u := by
  obtain ⟨y, hy⟩ := hu
  obtain ⟨i, j, he⟩ := (graph_adj K).1 hy
  have h1 : (graph K).Reachable (K.a i) (K.b 0) := reach_a K (K.path i 0).end_mem_support
  have h2 : (graph K).Reachable (K.a 0) (K.b 0) := reach_a K (K.path 0 0).end_mem_support
  exact (h2.trans h1.symm).trans (reach_a K ((K.path i j).fst_mem_support_of_mem_edges he))

theorem connected : ∀ u ∈ RotationSystem.support' (graph K),
    ∀ v ∈ RotationSystem.support' (graph K), (graph K).Reachable u v :=
  fun _ hu _ hv => (reach_a0 K hu).symm.trans (reach_a0 K hv)

end K33Aux

/-- **C3.** A graph with a genus-0 rotation system contains no subdivision of `K₃,₃`: the rotation
induced on the subdivision would have `V - E + F = 2`, while its faces have length at least `4`
after suppressing the vertices of degree `2`, so `2E ≥ 4F` with `V = 6`, `E = 9`. -/
theorem no_K33_subdivision {G : SimpleGraph V} (R : RotationSystem G) (hR : R.Genus0) :
    IsEmpty (K33Subdivision G) := by
  refine ⟨fun K => ?_⟩
  have h := hR (K33Aux.graph K) (K33Aux.graph_le K) (K33Aux.graph_finite K)
    ⟨K.a 0, _, K33Aux.adj_snd_graph K 0 0⟩ (K33Aux.connected K)
  have h1 := K33Aux.euler_char K
  have h2 := K33Aux.faceCount_le K R
  omega

namespace FaceK33Aux

open SimpleGraph

variable {G : SimpleGraph V}

/-- The first vertex of a walk in a set it reaches. -/
theorem first_hit {u x : V} (Q : G.Walk u x) (S : Set V) (hx : x ∈ S) :
    ∃ z ∈ S, ∃ Q' : G.Walk u z, (∀ y ∈ Q'.support, y ∈ Q.support) ∧
      ∀ y ∈ Q'.support, y ∈ S → y = z := by
  classical
  induction Q with
  | nil => exact ⟨_, hx, Walk.nil, fun y hy => hy, fun y hy _ => by simpa using hy⟩
  | @cons a b c h Q ih =>
    by_cases ha : a ∈ S
    · exact ⟨a, ha, Walk.nil, fun y hy => by simp at hy; simp [hy],
        fun y hy _ => by simpa using hy⟩
    obtain ⟨z, hz, Q', hsub, hfirst⟩ := ih hx
    refine ⟨z, hz, Walk.cons h Q', fun y hy => ?_, fun y hy hyS => ?_⟩
    · rw [Walk.support_cons, List.mem_cons] at hy ⊢
      rcases hy with rfl | hy
      · exact Or.inl rfl
      · exact Or.inr (hsub y hy)
    · rw [Walk.support_cons, List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact absurd hyS ha
      · exact hfirst y hy hyS

open Classical in
/-- The two parts of a path split at a vertex meet only there. -/
theorem take_drop_inter {u v x z : V} {P : G.Walk u v} (hP : P.IsPath) (hz : z ∈ P.support)
    (h1 : x ∈ (P.takeUntil z hz).support) (h2 : x ∈ (P.dropUntil z hz).support) : x = z := by
  classical
  have hnd := hP.support_nodup
  rw [← P.take_spec hz, Walk.support_append] at hnd
  have hd := ((P.dropUntil z hz).cons_tail_support).symm
  rw [hd, List.mem_cons] at h2
  rcases h2 with h2 | h2
  · exact h2
  · rw [hd, List.tail_cons] at hnd
    exact absurd h2 (List.disjoint_of_nodup_append hnd h1)

open Classical in
/-- **A tripod in a connected set**: three paths in `A` from one vertex to three given vertices,
meeting only at the common start. -/
theorem tripod {A : Set V} (hA : GConnected G A) (a : Fin 3 → V) (ha : ∀ i, a i ∈ A) :
    ∃ α ∈ A, ∃ t : ∀ i, G.Walk α (a i), (∀ i, (t i).IsPath) ∧
      (∀ i, ∀ x ∈ (t i).support, x ∈ A) ∧
      ∀ i j, i ≠ j → ∀ x ∈ (t i).support, x ∈ (t j).support → x = α := by
  obtain ⟨P₀, hP₀⟩ := hA (a 0) (ha 0) (a 1) (ha 1)
  have hP : P₀.bypass.IsPath := Walk.bypass_isPath _
  have hPA : ∀ x ∈ P₀.bypass.support, x ∈ A := fun x hx =>
    hP₀ x (Walk.support_bypass_subset_support _ hx)
  obtain ⟨Q₀, hQ₀⟩ := hA (a 2) (ha 2) (a 0) (ha 0)
  obtain ⟨α, hαP, Q', hQ'sub, hQ'first⟩ :=
    first_hit Q₀ {x | x ∈ P₀.bypass.support} P₀.bypass.start_mem_support
  have hαP' : α ∈ P₀.bypass.support := hαP
  set T₀ := (P₀.bypass.takeUntil α hαP').reverse
  set T₁ := P₀.bypass.dropUntil α hαP'
  set T₂ := Q'.bypass.reverse
  have hT₀ : T₀.IsPath := (hP.takeUntil hαP').reverse
  have hT₁ : T₁.IsPath := hP.dropUntil hαP'
  have hT₂ : T₂.IsPath := (Walk.bypass_isPath _).reverse
  have hT₀P : ∀ x ∈ T₀.support, x ∈ P₀.bypass.support := fun x hx => by
    rw [Walk.support_reverse, List.mem_reverse] at hx
    exact P₀.bypass.support_takeUntil_subset_support hαP' hx
  have hT₁P : ∀ x ∈ T₁.support, x ∈ P₀.bypass.support := fun x hx =>
    P₀.bypass.support_dropUntil_subset_support hαP' hx
  have hT₂Q : ∀ x ∈ T₂.support, x ∈ Q'.support := fun x hx => by
    rw [Walk.support_reverse, List.mem_reverse] at hx
    exact Walk.support_bypass_subset_support _ hx
  have h01 : ∀ x ∈ T₀.support, x ∈ T₁.support → x = α := by
    intro x hx hx'
    rw [Walk.support_reverse, List.mem_reverse] at hx
    exact take_drop_inter hP hαP' hx hx'
  have h02 : ∀ x ∈ T₀.support, x ∈ T₂.support → x = α := fun x hx hx' =>
    hQ'first x (hT₂Q x hx') (hT₀P x hx)
  have h12 : ∀ x ∈ T₁.support, x ∈ T₂.support → x = α := fun x hx hx' =>
    hQ'first x (hT₂Q x hx') (hT₁P x hx)
  let t : ∀ i, G.Walk α (a i) := fun i =>
    if h0 : i = 0 then T₀.copy rfl (by rw [h0]) else
    if h1 : i = 1 then T₁.copy rfl (by rw [h1]) else
    T₂.copy rfl (by have : i = 2 := by fin_cases i <;> simp_all
                    rw [this])
  have ht0 : (t 0).support = T₀.support := by simp [t]
  have ht1 : (t 1).support = T₁.support := by simp [t]
  have ht2 : (t 2).support = T₂.support := by simp [t]
  refine ⟨α, hPA α hαP', t, fun i => ?_, fun i x hx => ?_, fun i j hij x hx hx' => ?_⟩
  · fin_cases i <;> simp [t, hT₀, hT₁, hT₂]
  · fin_cases i
    · exact hPA x (hT₀P x (by rw [← ht0]; exact hx))
    · exact hPA x (hT₁P x (by rw [← ht1]; exact hx))
    · exact hQ₀ x (hQ'sub x (hT₂Q x (by rw [← ht2]; exact hx)))
  · fin_cases i <;> fin_cases j <;> simp only [ne_eq, not_true_eq_false] at hij
    · exact h01 x (by rw [← ht0]; exact hx) (by rw [← ht1]; exact hx')
    · exact h02 x (by rw [← ht0]; exact hx) (by rw [← ht2]; exact hx')
    · exact h01 x (by rw [← ht0]; exact hx') (by rw [← ht1]; exact hx)
    · exact h12 x (by rw [← ht1]; exact hx) (by rw [← ht2]; exact hx')
    · exact h02 x (by rw [← ht0]; exact hx') (by rw [← ht2]; exact hx)
    · exact h12 x (by rw [← ht1]; exact hx') (by rw [← ht2]; exact hx)

/-- Adjacency in the graph with a new vertex `none` joined to `c 0`, `c 1`, `c 2`. -/
def plusAdj (G : SimpleGraph V) (c : Fin 3 → V) : Option V → Option V → Prop
  | some x, some y => G.Adj x y
  | none, some y => y ∈ Set.range c
  | some x, none => x ∈ Set.range c
  | none, none => False

/-- The graph `G` with a new vertex `none` joined to `c 0`, `c 1`, `c 2`. -/
def plusGraph (G : SimpleGraph V) (c : Fin 3 → V) : SimpleGraph (Option V) where
  Adj := plusAdj G c
  symm := ⟨fun x y h => by
    cases x <;> cases y <;> simp only [plusAdj] at h ⊢
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨fun x h => by
    cases x <;> simp only [plusAdj] at h
    exact G.loopless.irrefl _ h⟩

@[simp] theorem plus_adj_ss {G : SimpleGraph V} {c : Fin 3 → V} {x y : V} :
    (plusGraph G c).Adj (some x) (some y) ↔ G.Adj x y := Iff.rfl

@[simp] theorem plus_adj_ns {G : SimpleGraph V} {c : Fin 3 → V} {y : V} :
    (plusGraph G c).Adj none (some y) ↔ y ∈ Set.range c := Iff.rfl

@[simp] theorem plus_adj_sn {G : SimpleGraph V} {c : Fin 3 → V} {x : V} :
    (plusGraph G c).Adj (some x) none ↔ x ∈ Set.range c := Iff.rfl

@[simp] theorem plus_adj_nn {G : SimpleGraph V} {c : Fin 3 → V} :
    ¬ (plusGraph G c).Adj none none := id

open Classical in
/-- The rotation with `none` inserted after `e i` at `c i`, and the cyclic order
`c i ↦ c (i - 1)` at `none`. -/
def succPlus (R : RotationSystem G) (c e : Fin 3 → V) : Option V → Option V → Option V
  | some x, some z => if ∃ i, c i = x ∧ e i = z then none else some (R.succ x z)
  | some x, none => if h : ∃ i, c i = x then some (R.succ x (e h.choose)) else none
  | none, some z => if h : ∃ i, c i = z then some (c (h.choose - 1)) else none
  | none, none => none

section succPlus

variable (R : RotationSystem G) {c e : Fin 3 → V}

theorem choose_eq (hc : Function.Injective c) {j : Fin 3} (h : ∃ i, c i = c j) : h.choose = j :=
  hc h.choose_spec

theorem succPlus_e (i : Fin 3) : succPlus R c e (some (c i)) (some (e i)) = none := by
  simp only [succPlus]; rw [if_pos ⟨i, rfl, rfl⟩]

theorem succPlus_ss {x z : V} (h : ¬ ∃ i, c i = x ∧ e i = z) :
    succPlus R c e (some x) (some z) = some (R.succ x z) := by
  simp only [succPlus]; rw [if_neg h]

theorem succPlus_sn (hc : Function.Injective c) (i : Fin 3) : succPlus R c e (some (c i)) none = some (R.succ (c i) (e i)) := by
  have h : ∃ j, c j = c i := ⟨i, rfl⟩
  simp only [succPlus]; rw [dif_pos h, choose_eq hc h]

theorem succPlus_ns (hc : Function.Injective c) (i : Fin 3) : succPlus R c e none (some (c i)) = some (c (i - 1)) := by
  have h : ∃ j, c j = c i := ⟨i, rfl⟩
  simp only [succPlus]; rw [dif_pos h, choose_eq hc h]

theorem succPlus_off {x z : V} (hx : x ∉ Set.range c) :
    succPlus R c e (some x) (some z) = some (R.succ x z) :=
  succPlus_ss R (fun ⟨i, h, _⟩ => hx ⟨i, h⟩)

theorem succPlus_ne (hc : Function.Injective c) {i : Fin 3} {z : V} (hz : z ≠ e i) :
    succPlus R c e (some (c i)) (some z) = some (R.succ (c i) z) :=
  succPlus_ss R fun ⟨j, hj, hj'⟩ => hz (by rw [← hj', hc hj])

/-- Away from the insertion point, the iterates at `c i` are those of `G`. -/
theorem lift (hc : Function.Injective c) (i : Fin 3) {z : V} :
    ∀ t, (∀ s < t, (R.succ (c i))^[s] z ≠ e i) →
      (succPlus R c e (some (c i)))^[t] (some z) = some ((R.succ (c i))^[t] z) := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro h
    rw [Function.iterate_succ_apply', ih (fun s hs => h s (by omega)),
      succPlus_ne R hc (h t (by omega)), Function.iterate_succ_apply']

theorem reach_none (hc : Function.Injective c) (i j : Fin 3) :
    ∃ k, (succPlus R c e none)^[k] (some (c i)) = some (c j) := by
  have h1 : ∀ i, (succPlus R c e none)^[1] (some (c i)) = some (c (i - 1)) :=
    fun i => succPlus_ns (e := e) R hc i
  have h2 : ∀ i, (succPlus R c e none)^[2] (some (c i)) = some (c (i - 1 - 1)) := fun i => by
    rw [Function.iterate_succ_apply', h1, succPlus_ns (e := e) R hc]
  fin_cases i <;> fin_cases j
  all_goals first
    | exact ⟨0, rfl⟩
    | exact ⟨1, by rw [h1]; rfl⟩
    | exact ⟨2, by rw [h2]; rfl⟩

theorem plus_succ_adj (hc : Function.Injective c) (hce : ∀ i, G.Adj (c i) (e i)) :
    ∀ ⦃x z : Option V⦄, (plusGraph G c).Adj x z → (plusGraph G c).Adj x (succPlus R c e x z) := by
  intro x z h
  rcases x with _ | x <;> rcases z with _ | z
  · exact absurd h plus_adj_nn
  · obtain ⟨i, rfl⟩ := plus_adj_ns.1 h
    rw [succPlus_ns R hc]; exact plus_adj_ns.2 ⟨_, rfl⟩
  · obtain ⟨i, rfl⟩ := plus_adj_sn.1 h
    rw [succPlus_sn R hc]; exact plus_adj_ss.2 (R.succ_adj (hce i))
  · by_cases hh : ∃ i, c i = x ∧ e i = z
    · obtain ⟨i, rfl, rfl⟩ := hh
      rw [succPlus_e]; exact plus_adj_sn.2 ⟨i, rfl⟩
    · rw [succPlus_ss R hh]; exact plus_adj_ss.2 (R.succ_adj (plus_adj_ss.1 h))

theorem plus_succ_injOn (hc : Function.Injective c) (hce : ∀ i, G.Adj (c i) (e i)) (x : Option V) :
    Set.InjOn (succPlus R c e x) ((plusGraph G c).neighborSet x) := by
  intro z₁ h₁ z₂ h₂ heq
  simp only [SimpleGraph.mem_neighborSet] at h₁ h₂
  rcases x with _ | x
  · rcases z₁ with _ | z₁
    · exact absurd h₁ plus_adj_nn
    rcases z₂ with _ | z₂
    · exact absurd h₂ plus_adj_nn
    obtain ⟨i, rfl⟩ := plus_adj_ns.1 h₁
    obtain ⟨j, rfl⟩ := plus_adj_ns.1 h₂
    rw [succPlus_ns R hc, succPlus_ns R hc, Option.some_inj] at heq
    rw [sub_left_inj.1 (hc heq)]
  have key : ∀ z, G.Adj x z → ∀ i, c i = x →
      succPlus R c e (some x) none = succPlus R c e (some x) (some z) → False := by
    intro z hz i hi h
    subst hi
    by_cases hze : z = e i
    · subst hze; rw [succPlus_e, succPlus_sn R hc] at h; exact Option.some_ne_none _ h
    · rw [succPlus_sn R hc, succPlus_ne R hc hze, Option.some_inj] at h
      exact hze (R.succ_injOn (c i) (hce i) hz h).symm
  rcases z₁ with _ | z₁ <;> rcases z₂ with _ | z₂
  · rfl
  · obtain ⟨i, hi⟩ := plus_adj_sn.1 h₁
    exact (key z₂ (plus_adj_ss.1 h₂) i hi heq).elim
  · obtain ⟨i, hi⟩ := plus_adj_sn.1 h₂
    exact (key z₁ (plus_adj_ss.1 h₁) i hi heq.symm).elim
  · by_cases ha : ∃ i, c i = x ∧ e i = z₁ <;> by_cases hb : ∃ i, c i = x ∧ e i = z₂
    · obtain ⟨i, hi, rfl⟩ := ha
      obtain ⟨j, hj, rfl⟩ := hb
      rw [hc (hi.trans hj.symm)]
    · obtain ⟨i, rfl, rfl⟩ := ha
      rw [succPlus_e, succPlus_ss R hb] at heq; exact absurd heq.symm (Option.some_ne_none _)
    · obtain ⟨i, rfl, rfl⟩ := hb
      rw [succPlus_e, succPlus_ss R ha] at heq; exact absurd heq (Option.some_ne_none _)
    · rw [succPlus_ss R ha, succPlus_ss R hb, Option.some_inj] at heq
      rw [R.succ_injOn x (plus_adj_ss.1 h₁) (plus_adj_ss.1 h₂) heq]

theorem plus_cycle (hc : Function.Injective c) (hce : ∀ i, G.Adj (c i) (e i)) :
    ∀ ⦃x z z' : Option V⦄, (plusGraph G c).Adj x z → (plusGraph G c).Adj x z' →
      ∃ k : ℕ, (succPlus R c e x)^[k] z = z' := by
  classical
  intro x z z' h h'
  rcases x with _ | x
  · rcases z with _ | z
    · exact absurd h plus_adj_nn
    rcases z' with _ | z'
    · exact absurd h' plus_adj_nn
    obtain ⟨i, rfl⟩ := plus_adj_ns.1 h
    obtain ⟨j, rfl⟩ := plus_adj_ns.1 h'
    exact reach_none R hc i j
  by_cases hx : x ∈ Set.range c
  · obtain ⟨i, rfl⟩ := hx
    have to_none : ∀ z, (plusGraph G c).Adj (some (c i)) z →
        ∃ k : ℕ, (succPlus R c e (some (c i)))^[k] z = none := by
      intro z hz
      rcases z with _ | a
      · exact ⟨0, rfl⟩
      have hex : ∃ t, (R.succ (c i))^[t] a = e i := R.cycle (plus_adj_ss.1 hz) (hce i)
      refine ⟨Nat.find hex + 1, ?_⟩
      rw [Function.iterate_succ_apply', lift R hc i _ (fun s hs => Nat.find_min hex hs),
        Nat.find_spec hex, succPlus_e]
    have from_none : ∀ z', (plusGraph G c).Adj (some (c i)) z' →
        ∃ k : ℕ, (succPlus R c e (some (c i)))^[k] none = z' := by
      intro z' hz'
      rcases z' with _ | b
      · exact ⟨0, rfl⟩
      have hz₁ : G.Adj (c i) (R.succ (c i) (e i)) := R.succ_adj (hce i)
      have hex : ∃ t, (R.succ (c i))^[t] (R.succ (c i) (e i)) = b :=
        R.cycle hz₁ (plus_adj_ss.1 hz')
      have hno : ∀ s < Nat.find hex, (R.succ (c i))^[s] (R.succ (c i) (e i)) ≠ e i := by
        intro s hs heq
        have hper : Function.IsPeriodicPt (R.succ (c i)) (s + 1) (R.succ (c i) (e i)) := by
          show (R.succ (c i))^[s + 1] _ = _
          rw [Function.iterate_succ_apply', heq]
        have hmod := hper.iterate_mod_apply (Nat.find hex)
        have hlt : Nat.find hex % (s + 1) < Nat.find hex :=
          lt_of_lt_of_le (Nat.mod_lt _ (Nat.succ_pos s)) (by omega)
        exact Nat.find_min hex hlt (by rw [hmod]; exact Nat.find_spec hex)
      refine ⟨Nat.find hex + 1, ?_⟩
      rw [Function.iterate_succ_apply, succPlus_sn R hc, lift R hc i _ hno, Nat.find_spec hex]
    obtain ⟨k₁, hk₁⟩ := to_none z h
    obtain ⟨k₂, hk₂⟩ := from_none z' h'
    exact ⟨k₂ + k₁, by rw [Function.iterate_add_apply, hk₁, hk₂]⟩
  · rcases z with _ | a
    · exact absurd (plus_adj_sn.1 h) hx
    rcases z' with _ | b
    · exact absurd (plus_adj_sn.1 h') hx
    have hit : ∀ k, (succPlus R c e (some x))^[k] (some a) = some ((R.succ x)^[k] a) := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', ih, succPlus_off R hx,
          Function.iterate_succ_apply']
    obtain ⟨k, hk⟩ := R.cycle (plus_adj_ss.1 h) (plus_adj_ss.1 h')
    exact ⟨k, by rw [hit, hk]⟩

/-- The rotation system of `G` with the vertex `none` added at the corners `(c i, e i)`. -/
def rotPlus (hc : Function.Injective c) (hce : ∀ i, G.Adj (c i) (e i)) :
    RotationSystem (plusGraph G c) where
  succ := succPlus R c e
  succ_adj := plus_succ_adj R hc hce
  succ_injOn := plus_succ_injOn R hc hce
  cycle := plus_cycle R hc hce

end succPlus

/-- Adjacency of a graph on `V` seen on `Option V`. -/
def liftAdj (H : SimpleGraph V) : Option V → Option V → Prop
  | some a, some b => H.Adj a b
  | _, _ => False

/-- A graph on `V` seen on `Option V`. -/
def liftG (H : SimpleGraph V) : SimpleGraph (Option V) where
  Adj := liftAdj H
  symm := ⟨fun x y h => by
    cases x <;> cases y <;> simp only [liftAdj] at h ⊢
    exact h.symm⟩
  loopless := ⟨fun x h => by
    cases x <;> simp only [liftAdj] at h
    exact H.loopless.irrefl _ h⟩

@[simp] theorem lift_adj_ss {H : SimpleGraph V} {a b : V} :
    (liftG H).Adj (some a) (some b) ↔ H.Adj a b := Iff.rfl

@[simp] theorem lift_adj_n {H : SimpleGraph V} {x : Option V} : ¬ (liftG H).Adj none x := by
  cases x <;> exact id

@[simp] theorem lift_adj_n' {H : SimpleGraph V} {x : Option V} : ¬ (liftG H).Adj x none := by
  cases x <;> exact id

theorem liftG_le {H : SimpleGraph V} (hH : H ≤ G) (c : Fin 3 → V) : liftG H ≤ plusGraph G c := by
  intro x y h
  rcases x with _ | a
  · exact absurd h lift_adj_n
  rcases y with _ | b
  · exact absurd h lift_adj_n'
  exact plus_adj_ss.2 (hH (lift_adj_ss.1 h))

section lift

variable (R : RotationSystem G) {c e : Fin 3 → V} (hc : Function.Injective c)
  (hce : ∀ i, G.Adj (c i) (e i)) {H : SimpleGraph V}

/-- **The added vertex does not change the rotation induced on a subgraph of `G`.** -/
theorem restrictSucc_lift (hH : H ≤ G) {a b : V} (hba : H.Adj b a) :
    (rotPlus R hc hce).restrictSucc (liftG H) (some b) (some a) =
      some (R.restrictSucc H b a) := by
  classical
  obtain ⟨m, hm, hmadj, hmmin, hmeq⟩ := RotationSystem.DeleteAux.restrictSucc_spec' R
    (RotationSystem.RestrictAux.exists_next R hH hba)
  rw [hmeq]
  have hsucc : (rotPlus R hc hce).succ = succPlus R c e := rfl
  by_cases hb : b ∈ Set.range c
  swap
  · have hit : ∀ k, (succPlus R c e (some b))^[k] (some a) = some ((R.succ b)^[k] a) := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', ih, succPlus_off R hb,
          Function.iterate_succ_apply']
    rw [← hit m]
    exact RotationSystem.DeleteAux.restrictSucc_eq_of (rotPlus R hc hce) hm
      (by rw [hsucc, hit]; exact hmadj) fun j hj hjm => by rw [hsucc, hit]; exact hmmin j hj hjm
  obtain ⟨i, rfl⟩ := hb
  set f := succPlus R c e (some (c i)) with hf
  by_cases hno : ∀ s < m, (R.succ (c i))^[s] a ≠ e i
  · have hit : ∀ k ≤ m, f^[k] (some a) = some ((R.succ (c i))^[k] a) := fun k hk =>
      lift R hc i k (fun s hs => hno s (by omega))
    rw [← hit m le_rfl]
    exact RotationSystem.DeleteAux.restrictSucc_eq_of (rotPlus R hc hce) hm
      (by rw [hsucc, hit m le_rfl]; exact hmadj)
      fun j hj hjm => by rw [hsucc, hit j hjm.le]; exact hmmin j hj hjm
  push Not at hno
  have hex : ∃ s, s < m ∧ (R.succ (c i))^[s] a = e i := hno
  obtain ⟨s₀, ⟨hs₀m, hs₀⟩, hmin₀⟩ : ∃ s₀, (s₀ < m ∧ (R.succ (c i))^[s₀] a = e i) ∧
      ∀ s < s₀, ¬ (s < m ∧ (R.succ (c i))^[s] a = e i) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun s hs => Nat.find_min hex hs⟩
  have hbefore : ∀ s < s₀, (R.succ (c i))^[s] a ≠ e i := fun s hs heq =>
    hmin₀ s hs ⟨by omega, heq⟩
  have hper := RotationSystem.RestrictAux.mem_periodicPts R (hH hba)
  have hmp : m ≤ Function.minimalPeriod (R.succ (c i)) a := by
    by_contra hlt
    exact hmmin _ (Function.minimalPeriod_pos_of_mem_periodicPts hper) (by omega)
      (by rw [Function.iterate_minimalPeriod]; exact hba)
  have hlater : ∀ s, s₀ < s → s < m → (R.succ (c i))^[s] a ≠ e i := by
    intro s h1 h2 heq
    have hpt : Function.IsPeriodicPt (R.succ (c i)) (s - s₀) ((R.succ (c i))^[s₀] a) := by
      show (R.succ (c i))^[s - s₀] _ = _
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel h1.le, heq, hs₀]
    have hdvd := hpt.minimalPeriod_dvd
    rw [Function.minimalPeriod_apply_iterate hper] at hdvd
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  have h1 : f^[s₀] (some a) = some (e i) := by rw [lift R hc i s₀ hbefore, hs₀]
  have h2 : f^[s₀ + 1] (some a) = none := by
    rw [Function.iterate_succ_apply', h1, hf, succPlus_e]
  have h3 : ∀ r, 1 ≤ r → s₀ + r ≤ m →
      f^[s₀ + 1 + r] (some a) = some ((R.succ (c i))^[s₀ + r] a) := by
    intro r hr hrm
    have hr' : r = (r - 1) + 1 := by omega
    rw [Nat.add_comm (s₀ + 1) r, Function.iterate_add_apply, h2, hr', Function.iterate_succ_apply,
      hf, succPlus_sn R hc, lift R hc i (r - 1)]
    · rw [← hs₀, ← Function.iterate_succ_apply' (R.succ (c i)), ← Function.iterate_add_apply,
        show r - 1 + s₀.succ = s₀ + (r - 1 + 1) by omega]
    · intro s' hs' heq
      refine hlater (s₀ + 1 + s') (by omega) (by omega) ?_
      rw [← heq, ← hs₀, ← Function.iterate_succ_apply' (R.succ (c i)),
        ← Function.iterate_add_apply]
      exact congrArg (fun n => (R.succ (c i))^[n] a) (by omega)
  have hM : f^[m + 1] (some a) = some ((R.succ (c i))^[m] a) := by
    have := h3 (m - s₀) (by omega) (by omega)
    rwa [show s₀ + 1 + (m - s₀) = m + 1 by omega, show s₀ + (m - s₀) = m by omega] at this
  rw [← hM]
  refine RotationSystem.DeleteAux.restrictSucc_eq_of (rotPlus R hc hce) (by omega)
    (by rw [hsucc, hM]; exact hmadj) fun j hj hjm => ?_
  rw [hsucc]
  rcases lt_trichotomy j (s₀ + 1) with hjs | hjs | hjs
  · rw [lift R hc i j (fun s hs => hbefore s (by omega))]
    exact hmmin j hj (by omega)
  · rw [hjs, h2]; exact lift_adj_n'
  · have := h3 (j - s₀ - 1) (by omega) (by omega)
    rw [show s₀ + 1 + (j - s₀ - 1) = j by omega] at this
    rw [this]
    exact hmmin _ (by omega) (by omega)

/-- **The faces of a subgraph of `G` are unchanged by the added vertex.** -/
theorem faceCount_lift (hH : H ≤ G) :
    (rotPlus R hc hce).faceCount (liftG H) = R.faceCount H := by
  set ι2 : V × V → Option V × Option V := fun d => (some d.1, some d.2) with hι2
  have hι : Function.Injective ι2 := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    simp only [hι2, Prod.mk.injEq, Option.some_inj] at h
    rw [h.1, h.2]
  have hdarts : RotationSystem.FaceAux.darts (liftG H) = ι2 '' RotationSystem.FaceAux.darts H := by
    ext ⟨x, y⟩
    rcases x with _ | a
    · simp [RotationSystem.FaceAux.darts, hι2]
    rcases y with _ | b
    · simp [RotationSystem.FaceAux.darts, hι2]
    simp [RotationSystem.FaceAux.darts, hι2]
  have hfs : ∀ d ∈ RotationSystem.FaceAux.darts H,
      RotationSystem.DeleteAux.fs (rotPlus R hc hce) (liftG H) (ι2 d) =
        ι2 (RotationSystem.DeleteAux.fs R H d) := by
    rintro ⟨a, b⟩ hab
    simp only [RotationSystem.DeleteAux.fs, hι2]
    rw [restrictSucc_lift R hc hce hH (SimpleGraph.Adj.symm hab)]
  have hit : ∀ d ∈ RotationSystem.FaceAux.darts H, ∀ k,
      (RotationSystem.DeleteAux.fs (rotPlus R hc hce) (liftG H))^[k] (ι2 d) =
        ι2 ((RotationSystem.DeleteAux.fs R H)^[k] d) := by
    intro d hd k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, hfs _ ((RotationSystem.DeleteAux.fs_mapsTo R hH).iterate
        k hd), Function.iterate_succ_apply']
  have horb : ∀ d ∈ RotationSystem.FaceAux.darts H,
      RotationSystem.FaceAux.orb (RotationSystem.DeleteAux.fs (rotPlus R hc hce) (liftG H)) (ι2 d) =
        ι2 '' RotationSystem.FaceAux.orb (RotationSystem.DeleteAux.fs R H) d := by
    intro d hd
    ext x
    simp only [RotationSystem.FaceAux.orb, Set.mem_setOf_eq, Set.mem_image, hit d hd]
    constructor
    · rintro ⟨k, rfl⟩; exact ⟨_, ⟨k, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨k, rfl⟩, rfl⟩; exact ⟨k, rfl⟩
  have himg : RotationSystem.FaceAux.orb (RotationSystem.DeleteAux.fs (rotPlus R hc hce) (liftG H)) ''
      RotationSystem.FaceAux.darts (liftG H) =
      Set.image ι2 '' (RotationSystem.FaceAux.orb (RotationSystem.DeleteAux.fs R H) ''
        RotationSystem.FaceAux.darts H) := by
    rw [hdarts, Set.image_image, Set.image_image]
    exact Set.image_congr fun d hd => horb d hd
  rw [RotationSystem.DeleteAux.faceCount_eq, RotationSystem.DeleteAux.faceCount_eq, himg,
    Set.ncard_image_of_injective _ (Set.image_injective.2 hι)]

end lift

/-- The successor in a subgraph is the successor in `G` when that is a neighbour in the
subgraph. -/
theorem restrict1 {W : Type} {G' : SimpleGraph W} (R : RotationSystem G') {S : SimpleGraph W}
    {x z : W} (h : S.Adj x (R.succ x z)) : R.restrictSucc S x z = R.succ x z :=
  RotationSystem.DeleteAux.restrictSucc_eq_of R (m := 1) Nat.one_pos h fun j hj hj1 => by omega

theorem orbit3 {W : Type} {f : W × W → W × W} {d₁ d₂ d₃ : W × W} (h₁ : f d₁ = d₂)
    (h₂ : f d₂ = d₃) (h₃ : f d₃ = d₁) : ∀ k, f^[k] d₁ = d₁ ∨ f^[k] d₁ = d₂ ∨ f^[k] d₁ = d₃ := by
  intro k
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h | h | h <;> rw [h]
    · exact Or.inr (Or.inl h₁)
    · exact Or.inr (Or.inr h₂)
    · exact Or.inl h₃

/-- Deleting an edge whose ends have other neighbours keeps the vertices. -/
theorem support_delete_of_other {W : Type} {S : SimpleGraph W} {x y x' y' : W}
    (hxy : S.Adj x y) (hx : S.Adj x x') (hx' : x' ≠ y) (hy : S.Adj y y') (hy' : y' ≠ x) :
    RotationSystem.support' (S.deleteEdges {s(x, y)}) = RotationSystem.support' S := by
  ext z
  simp only [RotationSystem.support', Set.mem_setOf_eq]
  constructor
  · rintro ⟨t, ht⟩; exact ⟨t, (RotationSystem.DeleteAux.adj_delete.1 ht).1⟩
  · rintro ⟨t, ht⟩
    by_cases hE : s(z, t) = s(x, y)
    · rw [Sym2.eq_iff] at hE
      rcases hE with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact ⟨x', RotationSystem.DeleteAux.adj_delete.2 ⟨hx, fun h => hx' (Sym2.congr_right.1 h)⟩⟩
      · exact ⟨y', RotationSystem.DeleteAux.adj_delete.2 ⟨hy, fun h => hy' (by
          rw [Sym2.eq_swap] at h; exact Sym2.congr_left.1 h)⟩⟩
    · exact ⟨t, RotationSystem.DeleteAux.adj_delete.2 ⟨ht, hE⟩⟩

theorem lift_edge_ncard (H : SimpleGraph V) :
    (liftG H).edgeSet.ncard = H.edgeSet.ncard := by
  have : (liftG H).edgeSet = Sym2.map some '' H.edgeSet := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      rcases x with _ | a
      · simp only [mem_edgeSet, lift_adj_n, false_iff, Set.mem_image, not_exists, not_and]
        intro e he h
        induction e using Sym2.ind with
        | _ a b => simp [Sym2.map_mk] at h
      rcases y with _ | b
      · simp only [mem_edgeSet, lift_adj_n', false_iff, Set.mem_image, not_exists, not_and]
        intro e he h
        induction e using Sym2.ind with
        | _ a' b' => simp [Sym2.map_mk] at h
      simp only [mem_edgeSet, lift_adj_ss, Set.mem_image]
      constructor
      · intro h; exact ⟨s(a, b), h, rfl⟩
      · rintro ⟨e, he, h⟩
        induction e using Sym2.ind with
        | _ a' b' =>
          simp only [Sym2.map_mk, Sym2.eq_iff, Option.some_inj] at h
          rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact he
          · exact he.symm
  rw [this, Set.ncard_image_of_injective _ (Sym2.map.injective (Option.some_injective V))]

theorem lift_support (H : SimpleGraph V) :
    RotationSystem.support' (liftG H) = some '' RotationSystem.support' H := by
  ext z
  rcases z with _ | a
  · simp [RotationSystem.support']
  · simp only [RotationSystem.support', Set.mem_setOf_eq, Set.mem_image, Option.some_inj,
      exists_eq_right]
    constructor
    · rintro ⟨t, ht⟩
      rcases t with _ | b
      · exact absurd ht lift_adj_n'
      · exact ⟨b, ht⟩
    · rintro ⟨b, hb⟩; exact ⟨some b, hb⟩

theorem lift_reach {H : SimpleGraph V} {a b : V} (h : (liftG H).Reachable (some a) (some b)) :
    H.Reachable a b := by
  obtain ⟨p⟩ := h
  have key : ∀ x y (p : (liftG H).Walk x y) (a b : V), x = some a → y = some b → H.Reachable a b := by
    intro x y p
    induction p with
    | nil => intro a b ha hb; rw [ha, Option.some_inj] at hb; rw [hb]
    | @cons x z y h p ih =>
      intro a b ha hb
      subst ha
      rcases z with _ | c
      · exact absurd h lift_adj_n'
      · exact (Adj.reachable (lift_adj_ss.1 h)).trans (ih c b rfl hb)
  exact key _ _ p a b rfl rfl

/-- The graph `KG` with the two edges `vw`, `vw'` of the corner added. -/
def plusH (R : RotationSystem G) (v w : V) (KG : SimpleGraph (Option V)) : SimpleGraph (Option V) :=
  KG ⊔ SimpleGraph.fromEdgeSet {s(some v, some w), s(some v, some (R.succ v w))}

theorem plusH_adj (R : RotationSystem G) {v w : V} {KG : SimpleGraph (Option V)} {a b : Option V} :
    (plusH R v w KG).Adj a b ↔
      KG.Adj a b ∨ ((s(a, b) = s(some v, some w) ∨ s(a, b) = s(some v, some (R.succ v w))) ∧
        a ≠ b) := by
  simp only [plusH, sup_adj, fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff]

theorem fs_step {W : Type} {G' : SimpleGraph W} (R'' : RotationSystem G') {S : SimpleGraph W}
    {a b c' : W} (hsucc : R''.succ b a = c') (hadj : S.Adj b c') :
    RotationSystem.DeleteAux.fs R'' S (a, b) = (b, c') := by
  simp only [RotationSystem.DeleteAux.fs]
  rw [restrict1 R'' (hsucc ▸ hadj), hsucc]

theorem sep3 {W : Type} {f : W × W → W × W} {d₁ d₂ d₃ t : W × W} (h₁ : f d₁ = d₂)
    (h₂ : f d₂ = d₃) (h₃ : f d₃ = d₁) (n₁ : d₁ ≠ t) (n₂ : d₂ ≠ t) (n₃ : d₃ ≠ t) :
    ∀ k, f^[k] d₁ ≠ t := by
  intro k
  rcases orbit3 h₁ h₂ h₃ k with h | h | h <;> rw [h] <;> assumption

section corner

variable (R : RotationSystem G) {v w x : V}
  (hc : Function.Injective ![w, v, R.succ v w])
  (hce : ∀ i, G.Adj (![w, v, R.succ v w] i) (![x, w, v] i))

theorem corner_S1 : (rotPlus R hc hce).succ (some v) (some w) = none :=
  succPlus_e (c := ![w, v, R.succ v w]) (e := ![x, w, v]) R 1

theorem corner_S2 : (rotPlus R hc hce).succ (some v) none = some (R.succ v w) :=
  succPlus_sn (c := ![w, v, R.succ v w]) (e := ![x, w, v]) R hc 1

theorem corner_S3 (hx : R.succ w x = v) : (rotPlus R hc hce).succ (some w) none = some v := by
  have := succPlus_sn (c := ![w, v, R.succ v w]) (e := ![x, w, v]) R hc 0
  simp only [Matrix.cons_val_zero] at this
  rw [hx] at this; exact this

theorem corner_S4 : (rotPlus R hc hce).succ (some (R.succ v w)) (some v) = none :=
  succPlus_e (c := ![w, v, R.succ v w]) (e := ![x, w, v]) R 2

theorem corner_S5 : (rotPlus R hc hce).succ none (some (R.succ v w)) = some v :=
  succPlus_ns (c := ![w, v, R.succ v w]) (e := ![x, w, v]) R hc 2

theorem corner_S6 : (rotPlus R hc hce).succ none (some v) = some w :=
  succPlus_ns (c := ![w, v, R.succ v w]) (e := ![x, w, v]) R hc 1

/-- **Three triangles at the corner**: after adding the vertex in the face of the corner, the
faces of `KG` and of `KG` with the edges `vw`, `vw'` and without the added vertex are related by
merging faces. -/
theorem corner_faces (hvw : G.Adj v w) (hx : R.succ w x = v) {KG : SimpleGraph (Option V)}
    (hKG : KG ≤ plusGraph G ![w, v, R.succ v w]) (hfin : KG.edgeSet.Finite)
    (hl0 : KG.Adj none (some w)) (hl1 : KG.Adj none (some v))
    (hl2 : KG.Adj none (some (R.succ v w)))
    (hn1 : ¬ KG.Adj (some v) (some w)) (hn2 : ¬ KG.Adj (some v) (some (R.succ v w))) :
    (rotPlus R hc hce).faceCount KG =
      (rotPlus R hc hce).faceCount (((plusH R v w KG).deleteEdges {s(some (R.succ v w), none)}
        |>.deleteEdges {s(some v, none)}).deleteEdges {s(some w, none)}) := by
  have hvw' : v ≠ R.succ v w := (R.succ_adj hvw).ne
  have hww' : w ≠ R.succ v w := fun h => hc.ne (by decide : (0 : Fin 3) ≠ 2) (by simpa using h)
  have hp : ∀ {a b}, KG.Adj a b → (plusH R v w KG).Adj a b := fun h => (plusH_adj R).2 (Or.inl h)
  have hpe1 : (plusH R v w KG).Adj (some v) (some w) :=
    (plusH_adj R).2 (Or.inr ⟨Or.inl rfl, by simp [hvw.ne]⟩)
  have hpe2 : (plusH R v w KG).Adj (some v) (some (R.succ v w)) :=
    (plusH_adj R).2 (Or.inr ⟨Or.inr rfl, by simp [hvw']⟩)
  have hHp : plusH R v w KG ≤ plusGraph G ![w, v, R.succ v w] := by
    intro a b h
    rcases (plusH_adj R).1 h with h | ⟨h | h, -⟩
    · exact hKG h
    · rw [Sym2.eq_iff] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact plus_adj_ss.2 hvw
      · exact plus_adj_ss.2 hvw.symm
    · rw [Sym2.eq_iff] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact plus_adj_ss.2 (R.succ_adj hvw)
      · exact plus_adj_ss.2 (R.succ_adj hvw).symm
  have hpfin : (plusH R v w KG).edgeSet.Finite := by
    simp only [plusH, edgeSet_sup, edgeSet_fromEdgeSet]
    exact hfin.union ((Set.toFinite _).sdiff)
  have hdel : ∀ {S : SimpleGraph (Option V)} (e : Sym2 (Option V)), S ≤ plusGraph G ![w, v, R.succ v w] →
      S.edgeSet.Finite → S.deleteEdges {e} ≤ plusGraph G ![w, v, R.succ v w] ∧
        (S.deleteEdges {e}).edgeSet.Finite := fun e h1 h2 =>
    ⟨(SimpleGraph.deleteEdges_le _).trans h1, by rw [edgeSet_deleteEdges]; exact h2.sdiff⟩
  have n1 : v ≠ w := hvw.ne
  have ad := @RotationSystem.DeleteAux.adj_delete (Option V)
  -- `KG` from the graph with the two edges of the corner, by two merges
  have m3 := RotationSystem.DeleteAux.faceCount_delete_merge (rotPlus R hc hce) hHp hpfin hpe1.symm
    (sep3 (fs_step _ (corner_S1 R hc hce) (hp hl1).symm) (fs_step _ (corner_S6 R hc hce) (hp hl0))
      (fs_step _ (corner_S3 R hc hce hx) hpe1.symm) (by simp [n1.symm]) (by simp) (by simp))
  obtain ⟨hS3, hS3fin⟩ := hdel s(some w, some v) hHp hpfin
  have m4 := RotationSystem.DeleteAux.faceCount_delete_merge (rotPlus R hc hce) hS3 hS3fin
    (u := some v) (v := some (R.succ v w))
    (ad.2 ⟨hpe2, by simp [n1, hww'.symm]⟩)
    (sep3 (fs_step _ (corner_S4 R hc hce) (ad.2 ⟨(hp hl2).symm, by simp⟩))
      (fs_step _ (corner_S5 R hc hce) (ad.2 ⟨hp hl1, by simp⟩))
      (fs_step _ (corner_S2 R hc hce) (ad.2 ⟨hpe2, by simp [n1, hww'.symm]⟩))
      (by simp [hvw']) (by simp) (by simp))
  have hKGeq : ((plusH R v w KG).deleteEdges {s(some w, some v)}).deleteEdges
      {s(some v, some (R.succ v w))} = KG := by
    ext a b
    rw [ad, ad, plusH_adj]
    constructor
    · rintro ⟨⟨h | ⟨h | h, -⟩, h1⟩, h2⟩
      · exact h
      · exact absurd (h.trans Sym2.eq_swap) h1
      · exact absurd h h2
    · intro h
      refine ⟨⟨Or.inl h, fun he => ?_⟩, fun he => ?_⟩
      · rw [Sym2.eq_iff] at he
        rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hn1 h.symm
        · exact hn1 h
      · rw [Sym2.eq_iff] at he
        rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hn2 h
        · exact hn2 h.symm
  rw [hKGeq] at m4
  -- the target from the graph with the two edges of the corner, by two merges and a pendant edge
  have m1 := RotationSystem.DeleteAux.faceCount_delete_merge (rotPlus R hc hce) hHp hpfin
    (u := some (R.succ v w)) (v := none) (hp hl2).symm
    (sep3 (fs_step _ (corner_S5 R hc hce) (hp hl1)) (fs_step _ (corner_S2 R hc hce) hpe2)
      (fs_step _ (corner_S4 R hc hce) (hp hl2).symm) (by simp) (by simp [hvw']) (by simp))
  obtain ⟨hS1, hS1fin⟩ := hdel s(some (R.succ v w), none) hHp hpfin
  have m2 := RotationSystem.DeleteAux.faceCount_delete_merge (rotPlus R hc hce) hS1 hS1fin
    (u := some v) (v := none) (ad.2 ⟨(hp hl1).symm, by simp [hvw']⟩)
    (sep3 (fs_step _ (corner_S6 R hc hce) (ad.2 ⟨hp hl0, by simp [hww']⟩))
      (fs_step _ (corner_S3 R hc hce hx) (ad.2 ⟨hpe1.symm, by simp⟩))
      (fs_step _ (corner_S1 R hc hce) (ad.2 ⟨(hp hl1).symm, by simp [hvw']⟩))
      (by simp) (by simp [n1.symm]) (by simp))
  obtain ⟨hS2, hS2fin⟩ := hdel s(some v, none) hS1 hS1fin
  have hS2n : ∀ z, ((plusH R v w KG).deleteEdges {s(some (R.succ v w), none)}).deleteEdges
      {s(some v, none)} |>.Adj none z → z = some w := by
    intro z hz
    rw [ad, ad] at hz
    obtain ⟨⟨hz, hz1⟩, hz2⟩ := hz
    have hz' := hHp hz
    rcases z with _ | z
    · exact absurd hz' plus_adj_nn
    obtain ⟨i, rfl⟩ := plus_adj_ns.1 hz'
    fin_cases i
    · rfl
    · exact absurd (Sym2.eq_swap) hz2
    · exact absurd (Sym2.eq_swap) hz1
  have pd := RotationSystem.DeleteAux.faceCount_delete_pendant (rotPlus R hc hce) hS2 hS2fin
    (u := some w) (l := none) (ad.2 ⟨ad.2 ⟨(hp hl0).symm, by simp [hww']⟩, by simp [n1.symm]⟩)
    hS2n (w₀ := some v) (ad.2 ⟨ad.2 ⟨hpe1.symm, by simp⟩, by simp⟩) (by simp)
  omega


/-- **Euler's formula for `KG`**, from that of the subgraph of `G` obtained by removing the added
vertex and adding the two edges of the corner. -/
theorem corner_euler (hR : R.Genus0) (hvw : G.Adj v w) (hx : R.succ w x = v)
    {KG : SimpleGraph (Option V)} (hKG : KG ≤ plusGraph G ![w, v, R.succ v w])
    (hfin : KG.edgeSet.Finite)
    (hconn : ∀ a ∈ RotationSystem.support' KG, ∀ b ∈ RotationSystem.support' KG, KG.Reachable a b)
    (hl0 : KG.Adj none (some w)) (hl1 : KG.Adj none (some v))
    (hl2 : KG.Adj none (some (R.succ v w)))
    (hn1 : ¬ KG.Adj (some v) (some w)) (hn2 : ¬ KG.Adj (some v) (some (R.succ v w))) :
    ((RotationSystem.support' KG).ncard : ℤ) - KG.edgeSet.ncard +
      (rotPlus R hc hce).faceCount KG = 2 := by
  have hF := corner_faces R hc hce hvw hx hKG hfin hl0 hl1 hl2 hn1 hn2
  have hvw' : v ≠ R.succ v w := (R.succ_adj hvw).ne
  have hww' : w ≠ R.succ v w := fun h => hc.ne (by decide : (0 : Fin 3) ≠ 2) (by simpa using h)
  have n1 : v ≠ w := hvw.ne
  have ad := @RotationSystem.DeleteAux.adj_delete (Option V)
  have hp : ∀ {a b}, KG.Adj a b → (plusH R v w KG).Adj a b := fun h => (plusH_adj R).2 (Or.inl h)
  have hpe1 : (plusH R v w KG).Adj (some v) (some w) :=
    (plusH_adj R).2 (Or.inr ⟨Or.inl rfl, by simp [hvw.ne]⟩)
  have hpe2 : (plusH R v w KG).Adj (some v) (some (R.succ v w)) :=
    (plusH_adj R).2 (Or.inr ⟨Or.inr rfl, by simp [hvw']⟩)
  have hHp : plusH R v w KG ≤ plusGraph G ![w, v, R.succ v w] := by
    intro a b h
    rcases (plusH_adj R).1 h with h | ⟨h | h, -⟩
    · exact hKG h
    · rw [Sym2.eq_iff] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact plus_adj_ss.2 hvw
      · exact plus_adj_ss.2 hvw.symm
    · rw [Sym2.eq_iff] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact plus_adj_ss.2 (R.succ_adj hvw)
      · exact plus_adj_ss.2 (R.succ_adj hvw).symm
  have hpfin : (plusH R v w KG).edgeSet.Finite := by
    simp only [plusH, edgeSet_sup, edgeSet_fromEdgeSet]
    exact hfin.union ((Set.toFinite _).sdiff)
  have hdfin : ∀ {S : SimpleGraph (Option V)} (e : Sym2 (Option V)), S.edgeSet.Finite →
      (S.deleteEdges {e}).edgeSet.Finite := fun e h2 => by
    rw [edgeSet_deleteEdges]; exact h2.sdiff
  have hKGeq : ((plusH R v w KG).deleteEdges {s(some w, some v)}).deleteEdges
      {s(some v, some (R.succ v w))} = KG := by
    ext a b
    rw [ad, ad, plusH_adj]
    constructor
    · rintro ⟨⟨h | ⟨h | h, -⟩, h1⟩, h2⟩
      · exact h
      · exact absurd (h.trans Sym2.eq_swap) h1
      · exact absurd h h2
    · intro h
      refine ⟨⟨Or.inl h, fun he => ?_⟩, fun he => ?_⟩
      · rw [Sym2.eq_iff] at he
        rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hn1 h.symm
        · exact hn1 h
      · rw [Sym2.eq_iff] at he
        rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hn2 h
        · exact hn2 h.symm
  -- the edges
  have a3 : ((plusH R v w KG).deleteEdges {s(some w, some v)}).Adj (some v) (some (R.succ v w)) :=
    ad.2 ⟨hpe2, by simp [n1, hww'.symm]⟩
  have e3 := RotationSystem.EulerAux.edge_count hpfin hpe1.symm
  have e4 := RotationSystem.EulerAux.edge_count (hdfin _ hpfin) a3
  rw [hKGeq] at e4
  have a1 : ((plusH R v w KG).deleteEdges {s(some (R.succ v w), none)}).Adj (some v) none :=
    ad.2 ⟨(hp hl1).symm, by simp [hvw']⟩
  have e1 := RotationSystem.EulerAux.edge_count hpfin (hp hl2).symm
  have e2 := RotationSystem.EulerAux.edge_count (hdfin _ hpfin) a1
  have a2 : (((plusH R v w KG).deleteEdges {s(some (R.succ v w), none)}).deleteEdges
      {s(some v, none)}).Adj (some w) none :=
    ad.2 ⟨ad.2 ⟨(hp hl0).symm, by simp [hww']⟩, by simp [n1.symm]⟩
  have e5 := RotationSystem.EulerAux.edge_count (hdfin _ (hdfin _ hpfin)) a2
  set S1 := (plusH R v w KG).deleteEdges {s(some (R.succ v w), none)} with hS1
  set S2 := S1.deleteEdges {s(some v, none)} with hS2
  set T := S2.deleteEdges {s(some w, none)} with hT
  have hS2n : ∀ z, S2.Adj none z → z = some w := by
    intro z hz
    rw [hS2, hS1, ad, ad] at hz
    obtain ⟨⟨hz, hz1⟩, hz2⟩ := hz
    have hz' := hHp hz
    rcases z with _ | z
    · exact absurd hz' plus_adj_nn
    obtain ⟨i, rfl⟩ := plus_adj_ns.1 hz'
    fin_cases i
    · rfl
    · exact absurd (Sym2.eq_swap) hz2
    · exact absurd (Sym2.eq_swap) hz1
  have b1 : S1.Adj (some (R.succ v w)) (some v) := ad.2 ⟨hpe2.symm, by simp⟩
  have b2 : S1.Adj none (some w) := ad.2 ⟨hp hl0, by simp [hww']⟩
  have b3 : S1.Adj (some w) (some v) := ad.2 ⟨hpe1.symm, by simp⟩
  have b4 : S2.Adj (some w) (some v) := ad.2 ⟨b3, by simp⟩
  -- the vertices
  have v3 := support_delete_of_other hpe1.symm (hp hl0).symm (by simp) (hp hl1).symm (by simp)
  have v4 := support_delete_of_other a3 (ad.2 ⟨(hp hl1).symm, by simp⟩) (by simp)
    (ad.2 ⟨(hp hl2).symm, by simp⟩) (by simp)
  rw [hKGeq, v3] at v4
  have v1 := support_delete_of_other (hp hl2).symm hpe2.symm (by simp) (hp hl1) (by simp [hvw'])
  have v2 := support_delete_of_other a1 b3.symm (by simp) b2 (by simp [n1.symm])
  have v5 := RotationSystem.EulerAux.support_delete_pendant a2 hS2n b4 (by simp)
  rw [v1] at v2
  rw [v2] at v5
  have hnS : none ∈ RotationSystem.support' (plusH R v w KG) := ⟨_, hp hl0⟩
  have hVc := Set.ncard_sdiff_singleton_add_one hnS
    (RotationSystem.EulerAux.support_finite hpfin)
  rw [← v5] at hVc
  have hVc' : (RotationSystem.support' T).ncard + 1 =
      (RotationSystem.support' (plusH R v w KG)).ncard := hVc
  -- the subgraph of `G`
  set HG : SimpleGraph V := T.comap some with hHGdef
  have hlift : liftG HG = T := by
    ext a b
    rcases a with _ | a
    · simp only [lift_adj_n, false_iff]
      intro h
      obtain ⟨h1, h2⟩ := ad.1 h
      rw [hS2n b h1] at h2; exact h2 Sym2.eq_swap
    rcases b with _ | b
    · simp only [lift_adj_n', false_iff]
      intro h
      obtain ⟨h1, h2⟩ := ad.1 h
      rw [hS2n _ h1.symm] at h2; exact h2 rfl
    · simp only [lift_adj_ss, hHGdef, SimpleGraph.comap_adj]
  have hHG : HG ≤ G := fun a b h => plus_adj_ss.1 (hHp ((ad.1 ((ad.1 ((ad.1 h).1)).1)).1))
  have hTfin : T.edgeSet.Finite := hdfin _ (hdfin _ (hdfin _ hpfin))
  have hHGfin : HG.edgeSet.Finite := by
    refine (hTfin.preimage (Sym2.map.injective (Option.some_injective V)).injOn).subset ?_
    intro e he
    induction e using Sym2.ind with
    | _ a b => exact he
  have hFlift := faceCount_lift R hc hce hHG
  rw [hlift] at hFlift
  have hElift := lift_edge_ncard HG
  rw [hlift] at hElift
  have hVlift : (RotationSystem.support' T).ncard = (RotationSystem.support' HG).ncard := by
    rw [← hlift, lift_support, Set.ncard_image_of_injective _ (Option.some_injective V)]
  -- connectivity
  have hconnHp : ∀ a ∈ RotationSystem.support' (plusH R v w KG),
      ∀ b ∈ RotationSystem.support' (plusH R v w KG), (plusH R v w KG).Reachable a b := by
    rw [← v4]; exact fun a ha b hb => (hconn a ha b hb).mono fun _ _ h => hp h
  have hcyc1 : S1.Reachable (some (R.succ v w)) none := (Adj.reachable b1).trans (Adj.reachable a1)
  have hcyc2 : S2.Reachable (some v) none := (Adj.reachable b4.symm).trans (Adj.reachable a2)
  have hconnT : ∀ a ∈ RotationSystem.support' T, ∀ b ∈ RotationSystem.support' T,
      T.Reachable a b := by
    intro a ha b hb
    rw [v5] at ha hb
    obtain ⟨p⟩ := RotationSystem.EulerAux.reach_delete_of_cycle hcyc2
      (RotationSystem.EulerAux.reach_delete_of_cycle hcyc1 (hconnHp a ha.1 b hb.1))
    exact RotationSystem.EulerAux.reach_delete_pendant hS2n hb.2 _ a p le_rfl ha.2
  have hconnHG : ∀ a ∈ RotationSystem.support' HG, ∀ b ∈ RotationSystem.support' HG,
      HG.Reachable a b := by
    intro a ha b hb
    have ha' : some a ∈ RotationSystem.support' T := by
      rw [← hlift, lift_support]; exact ⟨a, ha, rfl⟩
    have hb' : some b ∈ RotationSystem.support' T := by
      rw [← hlift, lift_support]; exact ⟨b, hb, rfl⟩
    have := hconnT _ ha' _ hb'
    rw [← hlift] at this
    exact lift_reach this
  have hneHG : (RotationSystem.support' HG).Nonempty :=
    ⟨w, v, show T.Adj (some w) (some v) from ad.2 ⟨b4, by simp⟩⟩
  have hE := hR HG hHG hHGfin hneHG hconnHG
  rw [hF, hFlift, v4]
  omega

end corner

/-- The inclusion of `G` in the graph with the added vertex. -/
def incl (G : SimpleGraph V) (c : Fin 3 → V) : G →g plusGraph G c where
  toFun := some
  map_rel' := fun h => h

@[simp] theorem incl_apply {c : Fin 3 → V} (z : V) : incl G c z = some z := rfl

open Classical in
/-- **The subdivision of `K₃,₃` through the face**: the added vertex with the three disjoint paths
from the corner, and the two tripods, joined to the ends `y i` of the paths. -/
theorem exists_K33 {c : Fin 3 → V} {y : Fin 3 → V} (q : ∀ i, G.Walk (c i) (y i))
    (hq : ∀ i, (q i).IsPath) (hqd : ∀ i j, i ≠ j → ∀ x ∈ (q i).support, x ∉ (q j).support)
    {A B : Set V} (hAB : Disjoint A B) (hqA : ∀ i, ∀ x ∈ (q i).support, x ∉ A)
    (hqB : ∀ i, ∀ x ∈ (q i).support, x ∉ B) {α β : V} (hα : α ∈ A) (hβ : β ∈ B)
    {a' b' : Fin 3 → V} (t : ∀ i, G.Walk α (a' i)) (ht : ∀ i, (t i).IsPath)
    (htA : ∀ i, ∀ x ∈ (t i).support, x ∈ A)
    (htt : ∀ i j, i ≠ j → ∀ x ∈ (t i).support, x ∈ (t j).support → x = α)
    (hay : ∀ i, G.Adj (a' i) (y i))
    (u : ∀ i, G.Walk β (b' i)) (hu : ∀ i, (u i).IsPath)
    (huB : ∀ i, ∀ x ∈ (u i).support, x ∈ B)
    (huu : ∀ i j, i ≠ j → ∀ x ∈ (u i).support, x ∈ (u j).support → x = β)
    (hby : ∀ i, G.Adj (b' i) (y i)) :
    ∃ K : K33Subdivision (plusGraph G c), (∀ i, (K33Aux.graph K).Adj none (some (c i))) ∧
      ∀ i j, i ≠ j → ¬ (K33Aux.graph K).Adj (some (c i)) (some (c j)) := by
  have hyq : ∀ k, y k ∈ (q k).support := fun k => (q k).end_mem_support
  have hyA : ∀ k, y k ∉ A := fun k => hqA k _ (hyq k)
  have hyB : ∀ k, y k ∉ B := fun k => hqB k _ (hyq k)
  have hqy : ∀ j k, y k ∈ (q j).support → k = j := fun j k h => by
    by_contra hne; exact hqd k j hne _ (hyq k) h
  have hαβ : α ≠ β := fun h => Set.disjoint_left.1 hAB hα (h ▸ hβ)
  set P0 : ∀ j, (plusGraph G c).Walk none (some (y j)) := fun j =>
    Walk.cons (plus_adj_ns.2 ⟨j, rfl⟩ : (plusGraph G c).Adj none (some (c j)))
      (((q j).map (incl G c)).copy (incl_apply _) (incl_apply _)) with hP0
  set P1 : ∀ j, (plusGraph G c).Walk (some α) (some (y j)) := fun j =>
    (((t j).concat (hay j)).map (incl G c)).copy (incl_apply _) (incl_apply _) with hP1
  set P2 : ∀ j, (plusGraph G c).Walk (some β) (some (y j)) := fun j =>
    (((u j).concat (hby j)).map (incl G c)).copy (incl_apply _) (incl_apply _) with hP2
  have hinj : Function.Injective (incl G c) := Option.some_injective V
  have mem0 : ∀ j x, x ∈ (P0 j).support ↔ x = none ∨ ∃ z ∈ (q j).support, some z = x := by
    intro j x
    rw [hP0]
    dsimp only
    rw [Walk.support_cons, Walk.support_copy, Walk.support_map, List.mem_cons, List.mem_map]
    simp only [incl_apply]
  have mem1 : ∀ j x, x ∈ (P1 j).support ↔ ∃ z, (z ∈ (t j).support ∨ z = y j) ∧ some z = x := by
    intro j x
    rw [hP1]
    dsimp only
    rw [Walk.support_copy, Walk.support_map, List.mem_map]
    simp only [Walk.support_concat, List.mem_append, List.mem_singleton, incl_apply]
  have mem2 : ∀ j x, x ∈ (P2 j).support ↔ ∃ z, (z ∈ (u j).support ∨ z = y j) ∧ some z = x := by
    intro j x
    rw [hP2]
    dsimp only
    rw [Walk.support_copy, Walk.support_map, List.mem_map]
    simp only [Walk.support_concat, List.mem_append, List.mem_singleton, incl_apply]
  have ip0 : ∀ j, (P0 j).IsPath := by
    intro j
    rw [hP0, Walk.cons_isPath_iff, Walk.isPath_copy, Walk.support_copy]
    refine ⟨(hq j).map hinj, ?_⟩
    rw [Walk.support_map]; simp
  have ip1 : ∀ j, (P1 j).IsPath := fun j => by
    rw [hP1]; dsimp only; rw [Walk.isPath_copy]
    exact ((ht j).concat (fun h => hyA j (htA j _ h)) (hay j)).map hinj
  have ip2 : ∀ j, (P2 j).IsPath := fun j => by
    rw [hP2]; dsimp only; rw [Walk.isPath_copy]
    exact ((hu j).concat (fun h => hyB j (huB j _ h)) (hby j)).map hinj
  -- the subdivision
  set aa : Fin 3 → Option V := ![none, some α, some β] with haa
  let path : ∀ i j, (plusGraph G c).Walk (aa i) (some (y j)) := fun i j =>
    if h0 : i = 0 then (P0 j).copy (by rw [h0]; rfl) rfl else
    if h1 : i = 1 then (P1 j).copy (by rw [h1]; rfl) rfl else
    (P2 j).copy (by rw [show i = 2 by fin_cases i <;> simp_all]; rfl) rfl
  have hs0 : ∀ j, (path 0 j).support = (P0 j).support := fun j => by simp [path]
  have hs1 : ∀ j, (path 1 j).support = (P1 j).support := fun j => by simp [path]
  have hs2 : ∀ j, (path 2 j).support = (P2 j).support := fun j => by simp [path]
  have hmem : ∀ i j x, x ∈ (path i j).support ↔
      (i = 0 ∧ (x = none ∨ ∃ z ∈ (q j).support, some z = x)) ∨
      (i = 1 ∧ ∃ z, (z ∈ (t j).support ∨ z = y j) ∧ some z = x) ∨
      (i = 2 ∧ ∃ z, (z ∈ (u j).support ∨ z = y j) ∧ some z = x) := by
    intro i j x
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, true_and, Fin.reduceEq, false_and, or_false]
      rw [hs0, mem0]
    · simp only [Fin.mk_one, Fin.isValue, Fin.reduceEq, false_and, true_and, false_or, or_false]
      rw [hs1, mem1]
    · simp only [Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, false_and, true_and, false_or]
      rw [hs2, mem2]
  have hpath : ∀ i j, (path i j).IsPath := by
    intro i j
    fin_cases i
    · simp only [path, Fin.zero_eta, dite_true, Walk.isPath_copy]; exact ip0 j
    · simp only [path, Fin.mk_one, Fin.isValue, Fin.reduceEq, dite_false, dite_true,
        Walk.isPath_copy]; exact ip1 j
    · simp only [path, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, dite_false,
        Walk.isPath_copy]; exact ip2 j
  have hcq : ∀ k, c k ∈ (q k).support := fun k => (q k).start_mem_support
  -- the vertices `z ∉ y` of the paths, by rows
  have row : ∀ i j z, some z ∈ (path i j).support → (∀ k, z ≠ y k) →
      (i = 0 ∧ z ∈ (q j).support) ∨ (i = 1 ∧ z ∈ (t j).support) ∨
        (i = 2 ∧ z ∈ (u j).support) := by
    intro i j z hz hy
    rw [hmem] at hz
    rcases hz with ⟨h, hz⟩ | ⟨h, z', hz', hzz⟩ | ⟨h, z', hz', hzz⟩
    · rcases hz with hz | ⟨z', hz', hzz⟩
      · exact absurd hz (Option.some_ne_none _)
      · rw [Option.some_inj] at hzz; subst hzz; exact Or.inl ⟨h, hz'⟩
    · rw [Option.some_inj] at hzz; subst hzz
      rcases hz' with hz' | hz'
      · exact Or.inr (Or.inl ⟨h, hz'⟩)
      · exact absurd hz' (hy j)
    · rw [Option.some_inj] at hzz; subst hzz
      rcases hz' with hz' | hz'
      · exact Or.inr (Or.inr ⟨h, hz'⟩)
      · exact absurd hz' (hy j)
  -- the starts `c k` of the paths of zeros lie only on the paths ending at `y k`
  have hck : ∀ i j k, some (c k) ∈ (path i j).support → j = k := by
    intro i j k h
    rw [hmem] at h
    rcases h with ⟨-, h | ⟨z, hz, hzz⟩⟩ | ⟨-, z, hz, hzz⟩ | ⟨-, z, hz, hzz⟩
    · exact absurd h (Option.some_ne_none _)
    · rw [Option.some_inj] at hzz; subst hzz
      by_contra hne; exact hqd k j (Ne.symm hne) _ (hcq k) hz
    · rw [Option.some_inj] at hzz; subst hzz
      rcases hz with hz | hz
      · exact absurd (htA j _ hz) (hqA k _ (hcq k))
      · have : y j ∈ (q k).support := by rw [← hz]; exact hcq k
        exact hqy k j this
    · rw [Option.some_inj] at hzz; subst hzz
      rcases hz with hz | hz
      · exact absurd (huB j _ hz) (hqB k _ (hcq k))
      · have : y j ∈ (q k).support := by rw [← hz]; exact hcq k
        exact hqy k j this
  have hbr : ∀ x, x ∈ Set.range aa ∪ Set.range (fun j => some (y j)) ↔
      x = none ∨ x = some α ∨ x = some β ∨ ∃ k, x = some (y k) := by
    intro x
    simp only [Set.mem_union, Set.mem_range]
    constructor
    · rintro (⟨i, rfl⟩ | ⟨k, rfl⟩)
      · fin_cases i <;> simp [haa]
      · exact Or.inr (Or.inr (Or.inr ⟨k, rfl⟩))
    · rintro (rfl | rfl | rfl | ⟨k, rfl⟩)
      · exact Or.inl ⟨0, rfl⟩
      · exact Or.inl ⟨1, rfl⟩
      · exact Or.inl ⟨2, rfl⟩
      · exact Or.inr ⟨k, rfl⟩
  have hyinj : Function.Injective y := fun i j h => by
    by_contra hne; exact hqd i j hne _ (hyq i) (by rw [h]; exact hyq j)
  let K : K33Subdivision (plusGraph G c) :=
    { a := aa, b := fun j => some (y j), path := path, isPath := hpath
      a_inj := by
        intro i j h
        fin_cases i <;> fin_cases j <;> simp [haa] at h ⊢ <;> first
          | exact hαβ h | exact hαβ h.symm
      b_inj := fun i j h => hyinj (Option.some_inj.1 h)
      a_ne_b := by
        intro i j h
        fin_cases i <;> simp [haa] at h
        · exact hyA j (h ▸ hα)
        · exact hyB j (h ▸ hβ)
      internal := by
        intro i j x hx hb
        rw [hbr] at hb
        rw [hmem] at hx
        rcases hx with ⟨rfl, hx | ⟨z, hz, rfl⟩⟩ | ⟨rfl, z, hz, rfl⟩ | ⟨rfl, z, hz, rfl⟩
        · exact Or.inl hx
        · rcases hb with h | h | h | ⟨k, h⟩ <;> simp only [Option.some_inj, reduceCtorEq] at h
          · exact absurd (h ▸ hα) (hqA j z hz)
          · exact absurd (h ▸ hβ) (hqB j z hz)
          · subst h; rw [hqy j k hz]; exact Or.inr rfl
        · rcases hz with hz | rfl
          · rcases hb with h | h | h | ⟨k, h⟩ <;> simp only [Option.some_inj, reduceCtorEq] at h
            · exact Or.inl (by rw [h]; rfl)
            · exact absurd hβ (Set.disjoint_left.1 hAB (h ▸ htA j z hz))
            · exact absurd (h ▸ htA j z hz) (hyA k)
          · exact Or.inr rfl
        · rcases hz with hz | rfl
          · rcases hb with h | h | h | ⟨k, h⟩ <;> simp only [Option.some_inj, reduceCtorEq] at h
            · exact absurd (h ▸ huB j z hz) (Set.disjoint_left.1 hAB hα)
            · exact Or.inl (by rw [h]; rfl)
            · exact absurd (h ▸ huB j z hz) (hyB k)
          · exact Or.inr rfl
      disjoint := by
        intro i j i' j' hne x hx hx'
        rw [hbr]
        rcases x with _ | z
        · exact Or.inl rfl
        by_cases hy : ∃ k, z = y k
        · obtain ⟨k, rfl⟩ := hy; exact Or.inr (Or.inr (Or.inr ⟨k, rfl⟩))
        push Not at hy
        have r := row i j z hx hy
        have r' := row i' j' z hx' hy
        rcases r with ⟨rfl, hz⟩ | ⟨rfl, hz⟩ | ⟨rfl, hz⟩ <;>
          rcases r' with ⟨rfl, hz'⟩ | ⟨rfl, hz'⟩ | ⟨rfl, hz'⟩
        · by_cases hjj : j = j'
          · exact absurd (by rw [hjj]) hne
          · exact absurd hz' (hqd j j' hjj z hz)
        · exact absurd (htA j' z hz') (hqA j z hz)
        · exact absurd (huB j' z hz') (hqB j z hz)
        · exact absurd (htA j z hz) (hqA j' z hz')
        · by_cases hjj : j = j'
          · exact absurd (by rw [hjj]) hne
          · exact Or.inr (Or.inl (by rw [htt j j' hjj z hz hz']))
        · exact absurd (huB j' z hz') (Set.disjoint_left.1 hAB (htA j z hz))
        · exact absurd (huB j z hz) (hqB j' z hz')
        · exact absurd (huB j z hz) (Set.disjoint_left.1 hAB (htA j' z hz'))
        · by_cases hjj : j = j'
          · exact absurd (by rw [hjj]) hne
          · exact Or.inr (Or.inr (Or.inl (by rw [huu j j' hjj z hz hz']))) }
  refine ⟨K, fun i => (K33Aux.graph_adj K).2 ⟨0, i, ?_⟩, fun i j hij h => ?_⟩
  · show s(none, some (c i)) ∈ (path 0 i).edges
    simp [path, hP0]
  · obtain ⟨i', j', he⟩ := (K33Aux.graph_adj K).1 h
    have h1 := hck i' j' i ((K.path i' j').fst_mem_support_of_mem_edges he)
    have h2 := hck i' j' j ((K.path i' j').snd_mem_support_of_mem_edges he)
    exact hij (h1.symm.trans h2)

end FaceK33Aux

/-- **C3, through a face.** In a graph with a genus-0 rotation system there are no corner
`(v; w, succ_v w)`, three vertex-disjoint walks from `w`, `v`, `succ_v w` to `y₀`, `y₁`, `y₂`, and two
disjoint connected sets `A`, `B`, disjoint from the walks, each containing a neighbour of each `y_i`:
with a vertex added in the face of the corner and joined to `w`, `v`, `succ_v w`, this would be a
`K₃,₃` minor. -/
theorem no_K33_face {G : SimpleGraph V} [G.LocallyFinite] (R : RotationSystem G) (hR : R.Genus0)
    {v w : V} (hvw : G.Adj v w) (hne : R.succ v w ≠ w) (y : Fin 3 → V)
    (p : ∀ i, G.Walk (![w, v, R.succ v w] i) (y i))
    (hdisj : ∀ i j, i ≠ j → ∀ x ∈ (p i).support, x ∉ (p j).support)
    (A B : Set V) (hA : GConnected G A) (hB : GConnected G B) (hAB : Disjoint A B)
    (hAp : ∀ i, ∀ x ∈ (p i).support, x ∉ A) (hBp : ∀ i, ∀ x ∈ (p i).support, x ∉ B)
    (hAy : ∀ i, ∃ a ∈ A, G.Adj (y i) a) (hBy : ∀ i, ∃ b ∈ B, G.Adj (y i) b) : False := by
  classical
  -- the predecessor of `v` at `w`
  obtain ⟨x, hwx, hx⟩ : ∃ x, G.Adj w x ∧ R.succ w x = v := by
    obtain ⟨k, hk⟩ := R.cycle (R.succ_adj hvw.symm) hvw.symm
    refine ⟨(R.succ w)^[k] v, ?_, ?_⟩
    · clear hk
      induction k with
      | zero => exact hvw.symm
      | succ k ih => rw [Function.iterate_succ_apply']; exact R.succ_adj ih
    · rw [← Function.iterate_succ_apply' (R.succ w), Function.iterate_succ_apply]; exact hk
  have hvw' : v ≠ R.succ v w := (R.succ_adj hvw).ne
  have hc : Function.Injective ![w, v, R.succ v w] := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> first
      | exact hvw.ne' h | exact hvw.ne h | exact hvw' h | exact hvw' h.symm
      | exact hne h.symm | exact hne h
  have hce : ∀ i, G.Adj (![w, v, R.succ v w] i) (![x, w, v] i) := by
    intro i; fin_cases i
    exacts [hwx, hvw, (R.succ_adj hvw).symm]
  -- the paths of the statement as paths
  have hq : ∀ i, ((p i).bypass).IsPath := fun i => SimpleGraph.Walk.bypass_isPath _
  have hqs : ∀ i, ∀ z ∈ ((p i).bypass).support, z ∈ (p i).support := fun i z hz =>
    SimpleGraph.Walk.support_bypass_subset_support _ hz
  -- the tripods
  choose a' ha'A ha'y using hAy
  choose b' hb'B hb'y using hBy
  obtain ⟨α, hα, t, ht, htA, htt⟩ := FaceK33Aux.tripod hA a' ha'A
  obtain ⟨β, hβ, u, hu, huB, huu⟩ := FaceK33Aux.tripod hB b' hb'B
  obtain ⟨K, hlegs, hnon⟩ := FaceK33Aux.exists_K33 (fun i => (p i).bypass) hq
    (fun i j hij z hz hz' => hdisj i j hij z (hqs i z hz) (hqs j z hz')) hAB
    (fun i z hz => hAp i z (hqs i z hz)) (fun i z hz => hBp i z (hqs i z hz)) hα hβ t ht htA htt
    (fun i => (ha'y i).symm) u hu huB huu (fun i => (hb'y i).symm)
  have hE := FaceK33Aux.corner_euler R hc hce hR hvw hx (K33Aux.graph_le K) (K33Aux.graph_finite K)
    (K33Aux.connected K) (hlegs 0) (hlegs 1) (hlegs 2) (hnon 1 0 (by decide)) (hnon 1 2 (by decide))
  have h1 := K33Aux.euler_char K
  have h2 := K33Aux.faceCount_le K (FaceK33Aux.rotPlus R hc hce)
  omega

/-- **C4.** Menger's theorem for three paths in a locally finite graph: if no set of at most two
vertices separates the three sources from the set `T` (every path from a source outside `X` to
`T` meets `X`), there are three vertex-disjoint paths from the three sources to `T`. -/
theorem menger_three (G : SimpleGraph V) [G.LocallyFinite] (s : Fin 3 → V)
    (hs : Function.Injective s) (T : Set V)
    (hsep : ∀ X : Finset V, X.card ≤ 2 → ∃ i, s i ∉ X ∧ ∃ t ∈ T, ∃ p : G.Walk (s i) t,
      ∀ x ∈ p.support, x ∉ X) :
    ∃ (t : Fin 3 → V) (p : ∀ i, G.Walk (s i) (t i)), (∀ i, t i ∈ T) ∧ (∀ i, (p i).IsPath) ∧
      ∀ i j, i ≠ j → ∀ x ∈ (p i).support, x ∉ (p j).support := by
  classical
  have hsep' : ∀ X : Finset V, X.card ≤ 2 → ∃ u ∈ Set.range s, ∃ t ∈ T, ∃ p : G.Walk u t,
      ∀ x ∈ p.support, x ∉ X := by
    intro X hX
    obtain ⟨i, -, t, ht, p, hp⟩ := hsep X hX
    exact ⟨s i, ⟨i, rfl⟩, t, ht, p, hp⟩
  obtain ⟨H, hHG, hfin, hconn⟩ := MengerAux.exists_finite_conn G _ T hsep'
  obtain ⟨a, b, P, ha, hb, hPp, hd⟩ :=
    ((MengerAux.menger_fin 3 _ H hfin rfl _ T (Set.finite_range s) hconn).mono hHG).paths
  have ha' : ∀ i, a i ∈ Finset.univ.image s := fun i => by
    obtain ⟨j, hj⟩ := ha i; exact Finset.mem_image.2 ⟨j, Finset.mem_univ _, hj⟩
  have hsurj := MengerAux.start_surj hd ha' (by rw [Finset.card_image_of_injective _ hs]; simp)
  choose π hπ using fun i => hsurj (s i) (Finset.mem_image_of_mem s (Finset.mem_univ i))
  have hπinj : Function.Injective π := fun i j h => hs ((hπ i).symm.trans ((congrArg a h).trans (hπ j)))
  refine ⟨fun i => b (π i), fun i => (P (π i)).copy (hπ i) rfl, fun i => hb _, fun i => ?_,
    fun i j hij x hx hx' => ?_⟩
  · rw [SimpleGraph.Walk.isPath_copy]; exact hPp _
  · rw [SimpleGraph.Walk.support_copy] at hx hx'
    exact hd (π i) (π j) (fun h => hij (hπinj h)) x hx hx'

end StationaryHarmonic.Lattice.PlanarPeriodic
