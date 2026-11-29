import StationaryHarmonic.Elliptic.Defs
import StationaryHarmonic.Planarity.LevelSets

/-!
# Lemma 5.1: the components of the restrictions to the large square

Helpers for `Elliptic.lemma_5_1_step_1` (`Elliptic/Planar.lean`): if every component of `{h > t}` and
`{h < -t}` is infinite, each component `rcomp` (`Planarity/LevelSets/Count.lean`) of their restrictions to
`Q_n` contains a site with a neighbour outside `Q_n`, so there are at most `8n` of them; and the
Euler count `m ≤ 16n` for `m` disjoint families in `Q_n` (`Planarity.planar_bipartite_bound`).
-/

noncomputable section

open Finset

namespace StationaryHarmonic.Elliptic.PlanarAux

open StationaryHarmonic.Homogenization StationaryHarmonic.Lattice StationaryHarmonic.Planarity
  StationaryHarmonic.Planarity.LevelSetsAux

/-- Every component of the restriction of `{h > t}` or `{h < -t}` to `B` reaches the boundary of
`B`, since the component of `{h > t}` or `{h < -t}` containing it is infinite. -/
theorem rcomp_boundary_inf {h : Pt 2 → ℝ} {t : ℝ} (hinf : CompsInfinite h t)
    {B : Finset (Pt 2)} {x : Pt 2} (hx : x ∈ B) (hxt : t < |h x|) :
    ∃ b ∈ rcomp h t B x, ∃ v, ZAdj b v ∧ v ∉ B := by
  classical
  by_contra hne
  push Not at hne
  -- otherwise the component of `x` in `{h > t}` or `{h < -t}` would lie in the finite set
  have hsub : compOf (sideM h t x) x ⊆ (rcomp h t B x : Set (Pt 2)) := by
    refine compOf_subset_of_closed (mem_rcomp_self hx) fun u hu v huv hv => ?_
    have hvB := hne u hu v huv
    rw [coe_rcomp hx hxt] at hu ⊢
    exact compOf_step ⟨mem_sideM hxt, hx⟩ hu huv ⟨hv, hvB⟩
  have hfin : (compOf (sideM h t x) x).Finite := (rcomp h t B x).finite_toSet.subset hsub
  unfold sideM at hfin
  split_ifs at hfin with h1
  · exact (hinf x).1 h1 hfin
  · have h2 : h x < -t := by
      rcases lt_abs.1 hxt with h' | h'
      · exact absurd h' h1
      · linarith
    exact (hinf x).2 h2 hfin

/-- The component of the restriction of `{h < -t}` lies in `{h < -t}`. -/
theorem lt_of_mem_rcomp_neg {h : Pt 2 → ℝ} {t : ℝ} (ht : 0 ≤ t) {B : Finset (Pt 2)} {x z : Pt 2}
    (hx : h x < -t) (hz : z ∈ rcomp h t B x) : h z < -t := by
  have hz' := rcomp_subset_extComp (B := B) hz
  unfold extComp at hz'
  rw [if_neg (by linarith)] at hz'
  exact compOf_subset (A := {y | h y < -t}) hx hz'

/-- The component of the restriction of `{h > t}` lies in `{h > t}`. -/
theorem lt_of_mem_rcomp_pos {h : Pt 2 → ℝ} {t : ℝ} {B : Finset (Pt 2)} {x z : Pt 2}
    (hx : t < h x) (hz : z ∈ rcomp h t B x) : t < h z := by
  have hz' := rcomp_subset_extComp (B := B) hz
  unfold extComp at hz'
  rw [if_pos hx] at hz'
  exact compOf_subset (A := {y | t < h y}) hx hz'

open Classical in
/-- The boundary of `Q_n` has at most `8n` sites: it lies in `Q_n ∖ Q_{n-1}`. -/
theorem cube_boundary_card (n : ℕ) (hn : 1 ≤ n) :
    ((cube 2 n).filter fun b => ∃ v, ZAdj b v ∧ v ∉ cube 2 n).card ≤ 8 * n := by
  classical
  have hcard : ∀ m : ℕ, (cube 2 m).card = (2 * m + 1) ^ 2 := fun m => by
    have : ((m : ℤ) + 1 + (m : ℤ)).toNat = 2 * m + 1 := by omega
    simp [cube, Fintype.card_piFinset, sq, this]
  have hsub1 : cube 2 (n - 1) ⊆ cube 2 n := fun x hx => by
    simp only [cube, Fintype.mem_piFinset, Finset.mem_Icc] at hx ⊢
    intro i
    have := hx i
    omega
  have hsub : ((cube 2 n).filter fun b => ∃ v, ZAdj b v ∧ v ∉ cube 2 n) ⊆
      cube 2 n \ cube 2 (n - 1) := by
    intro b hb
    rw [mem_filter] at hb
    obtain ⟨hbB, v, hbv, hvB⟩ := hb
    rw [mem_sdiff]
    refine ⟨hbB, fun hb' => hvB ?_⟩
    simp only [cube, Fintype.mem_piFinset, Finset.mem_Icc] at hb' ⊢
    intro i
    have h1 := hb' i
    have h2 := zadj_coord hbv i
    omega
  calc _ ≤ (cube 2 n \ cube 2 (n - 1)).card := card_le_card hsub
    _ = (cube 2 n).card - (cube 2 (n - 1)).card := card_sdiff_of_subset hsub1
    _ = 8 * n := by
      rw [hcard, hcard]
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      have : (2 * (m + 1) + 1) ^ 2 = (2 * m + 1) ^ 2 + 8 * (m + 1) := by ring
      omega

open Classical in
/-- At most `8n` components of the restrictions to `Q_n`. -/
theorem rcomps_card_inf {h : Pt 2 → ℝ} {t : ℝ} (hinf : CompsInfinite h t) (ht : 0 ≤ t) (n : ℕ)
    (hn : 1 ≤ n) :
    (((cube 2 n).filter fun x => t < |h x|).image (rcomp h t (cube 2 n))).card ≤ 8 * n := by
  set B := cube 2 n
  set Bd := B.filter fun b => ∃ v, ZAdj b v ∧ v ∉ B
  have hsub : (B.filter fun x => t < |h x|).image (rcomp h t B) ⊆
      (Bd.filter fun x => t < |h x|).image (rcomp h t B) := by
    intro C hC
    rw [mem_image] at hC ⊢
    obtain ⟨x, hx, rfl⟩ := hC
    rw [mem_filter] at hx
    obtain ⟨b, hb, v, hbv, hvB⟩ := rcomp_boundary_inf hinf hx.1 hx.2
    exact ⟨b, mem_filter.2 ⟨mem_filter.2 ⟨rcomp_subset hb, v, hbv, hvB⟩,
      abs_of_mem_rcomp hx.2 hb⟩, rcomp_eq_of_mem ht hx.1 hx.2 hb⟩
  exact (card_le_card hsub).trans (card_image_le.trans ((card_filter_le _ _).trans
    (cube_boundary_card n hn)))

/-- The count of Step 1 of the proof of Lemma 5.1: if every component of `{h > t}` and `{h < -t}`
is infinite, then `m` disjoint families in `Q_n` satisfy `9m ≤ 2(4m + 8n)`, that is, `m ≤ 16n`
(Euler's formula for the planar bipartite graph of the contracted sets,
`Planarity.planar_bipartite_bound`). -/
theorem card_families_le (h : Pt 2 → ℝ) (t : ℝ) (ht : 0 < t) (hinf : CompsInfinite h t) (n : ℕ)
    (hn : 1 ≤ n) {ι : Type*} [Fintype ι] (K : ι → Finset (Pt 2)) (U : ι → Fin 3 → Finset (Pt 2))
    (hF : ∀ a, FamilyIn h t (cube 2 n) (K a) (U a))
    (hdisj0 : Pairwise fun a b => Disjoint (familySet (K a) (U a)) (familySet (K b) (U b))) :
    Fintype.card ι ≤ 16 * n := by
  classical
  have ht0 : 0 ≤ t := ht.le
  set B := cube 2 n
  -- the components of the restrictions of `{h > t}` and `{h < -t}` to `B`: at most `8n`
  set R := (B.filter fun x => t < |h x|).image (rcomp h t B) with hR
  have hRcard : R.card ≤ 8 * n := rcomps_card_inf hinf ht0 n hn
  have hRmem : ∀ C ∈ R, ∃ x ∈ B, t < |h x| ∧ rcomp h t B x = C := by
    intro C hC
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hC
    exact ⟨x, (mem_filter.1 hx).1, (mem_filter.1 hx).2, rfl⟩
  have hFa : ∀ a, (K a ⊆ B) ∧ ZConnected (K a : Set (Pt 2)) ∧ (∀ x ∈ K a, |h x| ≤ t) ∧
      Pairwise (fun i j => Disjoint (U a i) (U a j)) ∧
      ∀ i, U a i ⊆ B ∧ ZConnected (U a i : Set (Pt 2)) ∧ (∀ x ∈ U a i, |h x| ≤ t ∧ x ∉ K a) ∧
      (∃ u ∈ U a i, ∃ y ∈ K a, ZAdj u y) ∧
      (∃ u ∈ U a i, ∃ y ∈ B, t < h y ∧ ZAdj u y) ∧
      (∃ u ∈ U a i, ∃ y ∈ B, h y < -t ∧ ZAdj u y) := hF
  have hKB : ∀ a, K a ⊆ B := fun a => (hFa a).1
  have hKc : ∀ a, ZConnected (K a : Set (Pt 2)) := fun a => (hFa a).2.1
  have hKt : ∀ a, ∀ x ∈ K a, |h x| ≤ t := fun a => (hFa a).2.2.1
  have hUd : ∀ a, Pairwise (fun i j => Disjoint (U a i) (U a j)) := fun a => (hFa a).2.2.2.1
  have hU : ∀ a i, U a i ⊆ B ∧ ZConnected (U a i : Set (Pt 2)) ∧
      (∀ x ∈ U a i, |h x| ≤ t ∧ x ∉ K a) ∧
      (∃ u ∈ U a i, ∃ y ∈ K a, ZAdj u y) ∧
      (∃ u ∈ U a i, ∃ y ∈ B, t < h y ∧ ZAdj u y) ∧
      (∃ u ∈ U a i, ∃ y ∈ B, h y < -t ∧ ZAdj u y) := fun a i => (hFa a).2.2.2.2 i
  have hyp : ∀ a i, ∃ y ∈ B, t < h y ∧ ∃ u ∈ U a i, ZAdj u y := fun a i => by
    obtain ⟨u, hu, y, hy, hyt, huy⟩ := (hU a i).2.2.2.2.1
    exact ⟨y, hy, hyt, u, hu, huy⟩
  have hym : ∀ a i, ∃ y ∈ B, h y < -t ∧ ∃ u ∈ U a i, ZAdj u y := fun a i => by
    obtain ⟨u, hu, y, hy, hyt, huy⟩ := (hU a i).2.2.2.2.2
    exact ⟨y, hy, hyt, u, hu, huy⟩
  choose yp hypB hypt hypu using hyp
  choose ym hymB hymt hymu using hym
  have hpR : ∀ a i, rcomp h t B (yp a i) ∈ R := fun a i =>
    mem_image.2 ⟨yp a i, mem_filter.2 ⟨hypB a i, lt_of_lt_of_le (hypt a i) (le_abs_self _)⟩, rfl⟩
  have hmR : ∀ a i, rcomp h t B (ym a i) ∈ R := fun a i =>
    mem_image.2 ⟨ym a i, mem_filter.2 ⟨hymB a i, by
      have := neg_abs_le (h (ym a i)); linarith [hymt a i]⟩, rfl⟩
  have hpm : ∀ a i, rcomp h t B (yp a i) ≠ rcomp h t B (ym a i) := fun a i he => by
    have hmem : yp a i ∈ rcomp h t B (ym a i) := he ▸ mem_rcomp_self (hypB a i)
    have := lt_of_mem_rcomp_neg ht0 (hymt a i) hmem
    linarith [hypt a i]
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with hw | hw
  · rw [hw]; exact Nat.zero_le _
  -- the contracted bipartite graph: the `4m` chosen sets and the components; `W` = the `U a i`
  set A : (ι × Option (Fin 3)) ⊕ {C // C ∈ R} → Finset (Pt 2) :=
    Sum.elim (fun p => p.2.elim (K p.1) (U p.1)) (fun C => C.1) with hA
  set W : Set ((ι × Option (Fin 3)) ⊕ {C // C ∈ R}) :=
    {x | ∃ a i, x = Sum.inl (a, some i)} with hW
  have hAF : ∀ a o, A (Sum.inl (a, o)) ⊆ familySet (K a) (U a) := by
    rintro a (_ | i) x hx
    · exact mem_union_left _ hx
    · refine mem_union_right _ ?_
      fin_cases i <;> simp_all [A]
  have hAt : ∀ a o, ∀ x ∈ A (Sum.inl (a, o)), |h x| ≤ t := by
    rintro a (_ | i) x hx
    · exact hKt a x hx
    · exact ((hU a i).2.2.1 x hx).1
  have hne : ∀ i, (A i).Nonempty := by
    rintro (⟨a, _ | i⟩ | ⟨C, hC⟩)
    · obtain ⟨u, -, y, hy, -⟩ := (hU a 0).2.2.2.1
      exact ⟨y, hy⟩
    · obtain ⟨u, hu, -⟩ := (hU a i).2.2.2.1
      exact ⟨u, hu⟩
    · obtain ⟨x, hxB, -, rfl⟩ := hRmem C hC
      exact ⟨x, mem_rcomp_self hxB⟩
  have hconn : ∀ i, ZConnected (A i : Set (Pt 2)) := by
    rintro (⟨a, _ | i⟩ | ⟨C, hC⟩)
    · exact hKc a
    · exact (hU a i).2.1
    · obtain ⟨x, hxB, hxM, rfl⟩ := hRmem C hC
      exact rcomp_connected hxB hxM
  have hSR : ∀ a o (C : {C // C ∈ R}), Disjoint (A (Sum.inl (a, o))) C.1 := by
    rintro a o ⟨C, hC⟩
    obtain ⟨x, hxB, hxM, rfl⟩ := hRmem C hC
    rw [Finset.disjoint_left]
    intro p hpS hpC
    have := hAt a o p hpS
    have := abs_of_mem_rcomp hxM hpC
    linarith
  have hsame : ∀ a (o o' : Option (Fin 3)), o ≠ o' →
      Disjoint (A (Sum.inl (a, o))) (A (Sum.inl (a, o'))) := by
    rintro a (_ | i) (_ | j) hoo
    · exact absurd rfl hoo
    · exact Finset.disjoint_right.2 fun x hx => ((hU a j).2.2.1 x hx).2
    · exact Finset.disjoint_left.2 fun x hx => ((hU a i).2.2.1 x hx).2
    · exact hUd a fun hij => hoo (congrArg some hij)
  have hdisj : Pairwise fun i j => Disjoint (A i) (A j) := by
    rintro (⟨a, o⟩ | C) (⟨b, o'⟩ | C') hab
    · by_cases hab' : a = b
      · subst hab'
        exact hsame a o o' fun hoo => hab (by rw [hoo])
      · exact (hdisj0 hab').mono (hAF a o) (hAF b o')
    · exact hSR a o C'
    · exact (hSR b o' C).symm
    · obtain ⟨C, hC⟩ := C
      obtain ⟨C', hC'⟩ := C'
      obtain ⟨x, hxB, hxM, rfl⟩ := hRmem C hC
      obtain ⟨x', hxB', hxM', rfl⟩ := hRmem C' hC'
      rw [Finset.disjoint_left]
      intro p hp hp'
      exact hab (congrArg Sum.inr (Subtype.ext ((rcomp_eq_of_mem ht0 hxB hxM hp).symm.trans
        (rcomp_eq_of_mem ht0 hxB' hxM' hp'))))
  have hcardι : Fintype.card ((ι × Option (Fin 3)) ⊕ {C // C ∈ R}) =
      Fintype.card ι * 4 + R.card := by
    simp [Fintype.card_sum, Fintype.card_prod, Fintype.card_option]
  -- each `U a i` is adjacent to `K a`, to a component of `{h > t} ∩ B` and to one of `{h < -t} ∩ B`
  set tgt : ι → Fin 3 → Fin 3 → (ι × Option (Fin 3)) ⊕ {C // C ∈ R} :=
    fun a i => ![Sum.inl (a, none), Sum.inr ⟨_, hpR a i⟩, Sum.inr ⟨_, hmR a i⟩] with htgt
  have htinj : ∀ a i, Function.Injective (tgt a i) := by
    intro a i m m' hmm
    fin_cases m <;> fin_cases m' <;> simp [tgt, hpm a i, (hpm a i).symm] at hmm ⊢
  have hlow : Fintype.card ι * 9 ≤ (contractEdges A W).card := by
    have := card_le_card_of_injOn (s := (univ : Finset (ι × Fin 3 × Fin 3)))
      (t := contractEdges A W)
      (fun p => (Sum.inl (p.1, some p.2.1), tgt p.1 p.2.1 p.2.2))
      (fun p _ => by
        obtain ⟨a, i, m⟩ := p
        unfold contractEdges
        rw [coe_filter]
        refine ⟨mem_univ _, ⟨a, i, rfl⟩, ?_, ?_⟩
        · fin_cases m <;> simp [tgt, W]
        · fin_cases m
          · obtain ⟨u, hu, y, hy, huy⟩ := (hU a i).2.2.2.1
            exact ⟨u, hu, y, hy, huy⟩
          · obtain ⟨u, hu, huy⟩ := hypu a i
            exact ⟨u, hu, yp a i, mem_rcomp_self (hypB a i), huy⟩
          · obtain ⟨u, hu, huy⟩ := hymu a i
            exact ⟨u, hu, ym a i, mem_rcomp_self (hymB a i), huy⟩)
      (by
        rintro ⟨a, i, m⟩ - ⟨b, j, m'⟩ - hab
        simp only [Prod.mk.injEq, Sum.inl.injEq, Option.some.injEq] at hab
        obtain ⟨⟨rfl, rfl⟩, hm⟩ := hab
        rw [htinj a i hm])
    simpa [Fintype.card_prod] using this
  -- Euler's formula
  have hplanar := planar_bipartite_bound A hne hconn hdisj W (by rw [hcardι]; omega)
  rw [hcardι] at hplanar
  omega

end StationaryHarmonic.Elliptic.PlanarAux
