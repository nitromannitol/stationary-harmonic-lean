import StationaryHarmonic.Planarity.Euler
import StationaryHarmonic.Homogenization.SquareLattice
import StationaryHarmonic.Planarity.LevelSets.Prob

/-!
# Section 5.1: Lemma 5.1 (the level sets are connected)

Paper, in the numbering of `Planarity/Defs.lean`: Section 5.1: the standing assumptions (`h` and `a` as in
Theorem 1.5, `h` almost surely nonconstant), Lemma 5.1 and its proof (Steps 1–3).

Here `h : Ω → ℤ² → ℝ` is a random function on `(Ω, P)`, stationary (`hstat`), almost surely
`c`-harmonic for conductances `c` with `λ⁻¹ ≤ c ≤ λ` (`hch`), and almost surely nonconstant (`hnc`).
Components of a set of sites are `Lattice.compOf`; "connected" is `Homogenization.ZConnected`.

| Lean | Paper |
| --- | --- |
| `liouville_subharmonic` | "every `a`-subharmonic function on `ℤ²` that is bounded above is constant" (Lyons–Peres, Section 2.5 and Exercise 2.44; from the recurrence of the walk with conductances `a ≤ λ`) |
| `lemma_5_1_step_1` | Step 1: `h` is unbounded above on every component of `{h > t}` and below on every component of `{h < t}` |
| `lemma_5_1_step_2_count` | Step 2: `3w ≤ 2(w + 4kℓ)`, that is, `w ≤ 8kℓ` (Euler's formula, `planar_bipartite_bound`) |
| `lemma_5_1_step_2_prob` | Step 2: "by stationarity … this probability is at most `8ℓ/k`" |
| `lemma_5_1_step_2` | Step 2: almost surely, for every integer `M ≥ 1`, no finite connected subset of `{|h| ≤ M}` has neighbours in three distinct components of `{h > M}` and `{h < -M}` |
| `lemma_5_1_step_3` | Step 3: the conclusion |
| `lemma_5_1` | **Lemma 5.1** |
-/

noncomputable section

open Finset MeasureTheory

namespace StationaryHarmonic.Planarity

open StationaryHarmonic.Homogenization StationaryHarmonic.Lattice LevelSetsAux

namespace LevelSetsAux

/-- A maximum of a `c`-subharmonic function and a constant is `c`-subharmonic (`c > 0`). -/
theorem condLap_max_nonneg (c : Pt 2 → Fin 2 → ℝ) (hc : ∀ x j, 0 < c x j) (f : Pt 2 → ℝ)
    (hsub : ∀ x, 0 ≤ condLap c f x) (s : ℝ) (x : Pt 2) :
    0 ≤ condLap c (fun y => max (f y) s) x := by
  rcases le_or_gt s (f x) with hfx | hfx
  · refine (hsub x).trans (SqLat.Half.condLap_mono c hc f _ x (max_eq_left hfx).symm fun j => ?_)
    exact ⟨le_max_left _ _, le_max_left _ _⟩
  · have h0 : condLap c (fun _ => s) x = 0 := by unfold condLap; simp
    rw [← h0]
    refine SqLat.Half.condLap_mono c hc _ _ x (max_eq_right hfx.le).symm fun j => ?_
    exact ⟨le_max_right _ _, le_max_right _ _⟩

end LevelSetsAux

/-- The cited fact of Step 1 (Lyons–Peres, Section 2.5 and Exercise 2.44), in the instance used:
since `a ≤ λ` and simple random walk on `ℤ²` is recurrent, the random walk with conductances `a` is
recurrent, so every `a`-subharmonic function on `ℤ²` that is bounded above is constant. -/
theorem liouville_subharmonic {Λ : ℝ} (hΛ : 1 ≤ Λ) (c : Pt 2 → Fin 2 → ℝ) (hc : CondBounds Λ c)
    (f : Pt 2 → ℝ) (hsub : ∀ x, 0 ≤ condLap c f x) (hbdd : BddAbove (Set.range f)) :
    ∀ x, f x = f 0 := by
  have hc0 : ∀ x j, 0 < c x j := fun x j =>
    lt_of_lt_of_le (inv_pos.2 (by linarith)) (hc x j).1
  by_contra hne
  obtain ⟨x, hx⟩ := not_forall.1 hne
  obtain ⟨U, hU⟩ := hbdd
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (f x + f 0) / 2 := ⟨_, rfl⟩
  have hg := recurrence_liouville hΛ c hc (fun y => max (f y) s)
    ⟨|U| + |s|, fun y => by
      have h1 : f y ≤ U := hU ⟨y, rfl⟩
      show |max (f y) s| ≤ |U| + |s|
      have := abs_nonneg U; have := abs_nonneg s; have := le_abs_self U; have := le_abs_self s
      have := neg_abs_le s; have := le_max_right (f y) s
      rw [abs_le]
      exact ⟨by linarith, max_le (by linarith) (by linarith)⟩⟩
    (condLap_max_nonneg c hc0 f hsub s) x
  have hg' : max (f x) s = max (f 0) s := hg
  rcases lt_or_gt_of_ne hx with hlt | hlt
  · rw [max_eq_right (by linarith), max_eq_left (by linarith)] at hg'
    linarith
  · rw [max_eq_left (by linarith), max_eq_right (by linarith)] at hg'
    linarith

namespace LevelSetsAux

/-- Step 1: "in particular, `h` is unbounded above". -/
theorem not_bddAbove_of_nonconst {Λ : ℝ} (hΛ : 1 ≤ Λ) (c : Pt 2 → Fin 2 → ℝ)
    (hc : CondBounds Λ c) (h : Pt 2 → ℝ) (hh : CHarmonic c h) (hnc : ∃ x, h x ≠ h 0) :
    ¬ BddAbove (Set.range h) := by
  intro hb
  obtain ⟨x, hx⟩ := hnc
  exact hx (liouville_subharmonic hΛ c hc h (fun x => (hh x).ge) hb x)

/-- Step 1: `(h - t) 1_D` is `c`-subharmonic for a component `D` of `{h > t}`. -/
theorem condLap_indicator_nonneg (c : Pt 2 → Fin 2 → ℝ) (hc : ∀ x j, 0 < c x j)
    (h : Pt 2 → ℝ) (hh : CHarmonic c h) (t : ℝ) (x : Pt 2) (hx : t < h x) (y : Pt 2) :
    0 ≤ condLap c (Set.indicator (compOf {u | t < h u} x) fun u => h u - t) y := by
  set D := compOf {u | t < h u} x
  have hDA : D ⊆ {u | t < h u} := compOf_subset hx
  by_cases hy : y ∈ D
  · have hnb : ∀ z, ZAdj y z → h z - t ≤ D.indicator (fun u => h u - t) z := by
      intro z hyz
      by_cases hz : z ∈ D
      · rw [Set.indicator_of_mem hz]
      · rw [Set.indicator_of_notMem hz]
        by_contra hlt
        exact hz (compOf_step hx hy hyz (show t < h z by linarith))
    have h1 := SqLat.Half.condLap_mono c hc (fun u => h u - t) (D.indicator fun u => h u - t) y
      (Set.indicator_of_mem hy (fun u => h u - t)).symm fun j => ⟨hnb _ ⟨j, Or.inl rfl⟩, hnb _ ⟨j, Or.inr rfl⟩⟩
    rw [SqLat.Half.condLap_sub_const, hh y] at h1
    exact h1
  · have hnn : ∀ z, (0 : ℝ) ≤ D.indicator (fun u => h u - t) z := by
      intro z
      by_cases hz : z ∈ D
      · rw [Set.indicator_of_mem hz]; have := hDA hz; simp only [Set.mem_setOf_eq] at this
        linarith
      · rw [Set.indicator_of_notMem hz]
    have h1 := SqLat.Half.condLap_mono c hc (fun _ => 0) (D.indicator fun u => h u - t) y
      (Set.indicator_of_notMem hy (fun u => h u - t)).symm fun j => ⟨hnn _, hnn _⟩
    rwa [SqLat.Half.condLap_zero] at h1

/-- Step 1 for `{h > t}`. -/
theorem step1_above {Λ : ℝ} (hΛ : 1 ≤ Λ) (c : Pt 2 → Fin 2 → ℝ) (hc : CondBounds Λ c)
    (h : Pt 2 → ℝ) (hh : CHarmonic c h) (hnc : ∃ x, h x ≠ h 0) (t : ℝ) (x : Pt 2)
    (hx : t < h x) : ¬ BddAbove (h '' compOf {y | t < h y} x) := by
  have hc0 : ∀ x j, 0 < c x j := fun x j =>
    lt_of_lt_of_le (inv_pos.2 (by linarith)) (hc x j).1
  set D := compOf {u | t < h u} x
  have hDA : D ⊆ {u | t < h u} := compOf_subset hx
  rintro ⟨U, hU⟩
  have hf : ∀ y, D.indicator (fun u => h u - t) y = D.indicator (fun u => h u - t) 0 :=
    liouville_subharmonic hΛ c hc _ (condLap_indicator_nonneg c hc0 h hh t x hx)
    ⟨max (U - t) 0, by
      rintro _ ⟨u, rfl⟩
      by_cases hu : u ∈ D
      · rw [Set.indicator_of_mem hu]
        have := hU ⟨u, hu, rfl⟩; exact le_max_of_le_left (by linarith)
      · rw [Set.indicator_of_notMem hu]; exact le_max_right _ _⟩
  -- a site where `h < t`, since `-h` is unbounded above
  have hneg : CHarmonic c fun u => -h u := fun y => by
    have := hh y; unfold condLap at this ⊢; simp only [Fin.sum_univ_two] at this ⊢; linarith
  have hnc' : ∃ x, -h x ≠ -h 0 := by
    obtain ⟨x, hx⟩ := hnc; exact ⟨x, fun h' => hx (neg_inj.1 h')⟩
  obtain ⟨_, ⟨u, rfl⟩, hu⟩ := not_bddAbove_iff.1 (not_bddAbove_of_nonconst hΛ c hc _ hneg hnc') (-t)
  have huD : u ∉ D := fun h' => by have := hDA h'; simp only [Set.mem_setOf_eq] at this; linarith
  have h1 := hf x
  have h2 := hf u
  rw [Set.indicator_of_notMem huD] at h2
  rw [Set.indicator_of_mem (mem_compOf_self _ x)] at h1
  linarith

end LevelSetsAux

/-- **Lemma 5.1, Step 1.** For every `t ∈ ℝ`, a nonconstant `a`-harmonic `h` is unbounded above on
every component of `{h > t}`, and unbounded below on every component of `{h < t}`. -/
theorem lemma_5_1_step_1 {Λ : ℝ} (hΛ : 1 ≤ Λ) (c : Pt 2 → Fin 2 → ℝ) (hc : CondBounds Λ c)
    (h : Pt 2 → ℝ) (hh : CHarmonic c h) (hnc : ∃ x, h x ≠ h 0) : UnbddOnComps h := by
  refine ⟨fun t x hx => step1_above hΛ c hc h hh hnc t x hx, fun t x hx => ?_⟩
  -- replace `h` by `-h`
  have hneg : CHarmonic c fun u => -h u := fun y => by
    have := hh y; unfold condLap at this ⊢; simp only [Fin.sum_univ_two] at this ⊢; linarith
  have hnc' : ∃ x, -h x ≠ -h 0 := by
    obtain ⟨x, hx⟩ := hnc; exact ⟨x, fun h' => hx (neg_inj.1 h')⟩
  have key := step1_above hΛ c hc _ hneg hnc' (-t) x (by simpa using hx)
  have hset : {y | -t < -h y} = {y | h y < t} := by ext y; simp
  rw [hset] at key
  rintro ⟨L, hL⟩
  refine key ⟨-L, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  have := hL ⟨u, hu, rfl⟩
  simp only; linarith

/-- **Lemma 5.1, Step 2, the count.** If the conclusion of Step 1 holds, then for integers
`M, k, ℓ ≥ 1`, the number `w` of the `k²` squares of side `ℓ` dividing `{1, …, kℓ}²` that contain a
finite connected subset of `{|h| ≤ M}` together with three of its neighbours in distinct components
of `{h > M}` and `{h < -M}` satisfies `3w ≤ 2(w + 4kℓ)`, that is, `w ≤ 8kℓ`. -/
theorem lemma_5_1_step_2_count (h : Pt 2 → ℝ) (hunb : UnbddOnComps h) (M k ℓ : ℕ) (hM : 1 ≤ M)
    (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) : countW h M k ℓ ≤ 8 * k * ℓ := by
  -- `k, ℓ ≥ 1` are not needed for the count (`w = 0` when `k = 0` or `ℓ = 0`)
  have _ := hk
  have _ := hℓ
  classical
  have hM0 : (0 : ℝ) ≤ M := by positivity
  obtain ⟨n, hn⟩ : ∃ n, n = k * ℓ := ⟨_, rfl⟩
  have h8 : 8 * k * ℓ = 8 * n := by rw [hn]; ring
  rw [h8]
  set B := sqBox 0 n
  set Wf := (Fintype.piFinset fun _ : Fin 2 => Finset.range k).filter fun a =>
    SqEvent h M ℓ fun i => (ℓ : ℤ) * (a i : ℤ) with hWf
  have hcount : countW h M k ℓ = Wf.card := rfl
  rw [hcount]
  -- the components of the restrictions of `{h > M}` and `{h < -M}` to `B`: at most `4kℓ`
  set R := (B.filter fun x => (M : ℝ) < |h x|).image (rcomp h M B) with hR
  have hRcard : R.card ≤ 4 * n := rcomps_card hunb hM0 n
  have hRmem : ∀ C ∈ R, ∃ x ∈ B, (M : ℝ) < |h x| ∧ rcomp h M B x = C := by
    intro C hC
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hC
    exact ⟨x, (mem_filter.1 hx).1, (mem_filter.1 hx).2, rfl⟩
  -- the chosen subsets
  have hch : ∀ a : {a // a ∈ Wf}, ∃ (S : Finset (Pt 2)) (y : Fin 3 → Pt 2),
      S ⊆ sqBox (fun i => (ℓ : ℤ) * (a.1 i : ℤ)) ℓ ∧
        (∀ i, y i ∈ sqBox (fun i => (ℓ : ℤ) * (a.1 i : ℤ)) ℓ) ∧ ThreeComps h M S y :=
    fun a => (mem_filter.1 a.2).2
  choose S y hSsq hysq h3 using hch
  have hyB : ∀ a i, y a i ∈ B := fun a i => by
    have := sqBox_subset_big k ℓ a.1 (mem_filter.1 a.2).1 (hysq a i)
    rwa [← hn] at this
  have hyM : ∀ a i, (M : ℝ) < |h (y a i)| := fun a i => ((h3 a).2.2.1 i).1
  have hyR : ∀ a i, rcomp h M B (y a i) ∈ R := fun a i =>
    mem_image.2 ⟨y a i, mem_filter.2 ⟨hyB a i, hyM a i⟩, rfl⟩
  -- the three components adjacent to a chosen subset are distinct
  have hinj : ∀ a, Function.Injective fun i => rcomp h M B (y a i) := by
    intro a i j hij
    by_contra hne
    apply (h3 a).2.2.2 hne
    have hmem : y a i ∈ rcomp h M B (y a j) := by
      simp only at hij; rw [← hij]; exact mem_rcomp_self (hyB a i)
    exact extComp_eq_of_mem hM0 (hyM a j) (rcomp_subset_extComp (mem_coe.2 hmem))
  rcases Nat.eq_zero_or_pos Wf.card with hw | hw
  · rw [hw]; exact Nat.zero_le _
  obtain ⟨a0, ha0⟩ := card_pos.1 hw
  -- the contracted bipartite graph
  set A : {a // a ∈ Wf} ⊕ {C // C ∈ R} → Finset (Pt 2) :=
    Sum.elim (fun a => S a) (fun C => C.1) with hA
  set W : Set ({a // a ∈ Wf} ⊕ {C // C ∈ R}) := Set.range Sum.inl with hW
  have hne : ∀ i, (A i).Nonempty := by
    rintro (a | ⟨C, hC⟩)
    · obtain ⟨p, hp, -⟩ := ((h3 a).2.2.1 0).2
      exact ⟨p, hp⟩
    · obtain ⟨x, hxB, -, rfl⟩ := hRmem C hC
      exact ⟨x, mem_rcomp_self hxB⟩
  have hconn : ∀ i, ZConnected (A i : Set (Pt 2)) := by
    rintro (a | ⟨C, hC⟩)
    · exact (h3 a).1
    · obtain ⟨x, hxB, hxM, rfl⟩ := hRmem C hC
      exact rcomp_connected hxB hxM
  have hSR : ∀ (a : {a // a ∈ Wf}) (C : {C // C ∈ R}), Disjoint (S a) C.1 := by
    rintro a ⟨C, hC⟩
    obtain ⟨x, hxB, hxM, rfl⟩ := hRmem C hC
    rw [Finset.disjoint_left]
    intro p hpS hpC
    have := (h3 a).2.1 p hpS
    have := abs_of_mem_rcomp hxM hpC
    linarith
  have hdisj : Pairwise fun i j => Disjoint (A i) (A j) := by
    rintro (a | C) (b | C') hab
    · exact (sqBox_disjoint ℓ fun h' => hab (congrArg Sum.inl (Subtype.ext h'))).mono
        (hSsq a) (hSsq b)
    · exact hSR a C'
    · exact (hSR b C).symm
    · obtain ⟨C, hC⟩ := C
      obtain ⟨C', hC'⟩ := C'
      obtain ⟨x, hxB, hxM, rfl⟩ := hRmem C hC
      obtain ⟨x', hxB', hxM', rfl⟩ := hRmem C' hC'
      rw [Finset.disjoint_left]
      intro p hp hp'
      exact hab (congrArg Sum.inr (Subtype.ext ((rcomp_eq_of_mem hM0 hxB hxM hp).symm.trans
        (rcomp_eq_of_mem hM0 hxB' hxM' hp'))))
  have hcardι : Fintype.card ({a // a ∈ Wf} ⊕ {C // C ∈ R}) = Wf.card + R.card := by
    simp [Fintype.card_sum]
  have hR3 : 3 ≤ R.card := by
    have := card_le_card_of_injOn (s := (univ : Finset (Fin 3))) (t := R)
      (fun i => rcomp h M B (y ⟨a0, ha0⟩ i)) (fun i _ => hyR _ i)
      (fun i _ j _ hij => hinj _ hij)
    simpa using this
  -- every chosen subset has degree at least three
  have hlow : Wf.card * 3 ≤ (contractEdges A W).card := by
    have := card_le_card_of_injOn (s := (univ : Finset ({a // a ∈ Wf} × Fin 3)))
      (t := contractEdges A W)
      (fun p => (Sum.inl p.1, Sum.inr ⟨rcomp h M B (y p.1 p.2), hyR p.1 p.2⟩))
      (fun p _ => by
        unfold contractEdges
        rw [coe_filter]
        refine ⟨mem_univ _, ⟨p.1, rfl⟩, fun ⟨b, hb⟩ => Sum.inl_ne_inr hb, ?_⟩
        obtain ⟨s, hs, hsy⟩ := ((h3 p.1).2.2.1 p.2).2
        exact ⟨s, hs, y p.1 p.2, mem_rcomp_self (hyB _ _), hsy⟩)
      (by
        rintro ⟨a, i⟩ - ⟨b, j⟩ - hab
        simp only [Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq, Subtype.mk.injEq] at hab
        obtain ⟨rfl, hij⟩ := hab
        exact Prod.ext rfl (hinj a hij))
    simpa [Fintype.card_prod] using this
  -- Euler's formula
  have hplanar := planar_bipartite_bound A hne hconn hdisj W (by omega)
  rw [hcardι] at hplanar
  omega

/-- **Lemma 5.1, Step 2, the probability.** By stationarity, `E w` is `k²` times the probability
that `{1, …, ℓ}²` contains such a subset with such neighbours, so this probability is at most
`8ℓ/k`. -/
theorem lemma_5_1_step_2_prob {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (h : Ω → Pt 2 → ℝ) (hmeas : ∀ x, Measurable fun ω => h ω x)
    (hstat : ∀ y : Pt 2, P.map (fun ω x => h ω (x + y)) = P.map h)
    (hunb : ∀ᵐ ω ∂P, UnbddOnComps (h ω)) (M k ℓ : ℕ) (hM : 1 ≤ M) (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) :
    P {ω | SqEvent (h ω) M ℓ 0} ≤ ENNReal.ofReal (8 * ℓ / k) := by
  classical
  set T := Fintype.piFinset fun _ : Fin 2 => Finset.range k
  set E : (Fin 2 → ℕ) → Set Ω := fun a => {ω | SqEvent (h ω) M ℓ fun i => (ℓ : ℤ) * (a i : ℤ)}
  set p := P {ω | SqEvent (h ω) M ℓ 0}
  have hEm : ∀ a, MeasurableSet (E a) := fun a => measurableSet_sqEvent_omega h hmeas M ℓ _
  -- by stationarity, each of the `k²` squares has the same probability
  have hEp : ∀ a, P (E a) = p := fun a => prob_sqEvent_shift P h hmeas hstat M ℓ _
  have hcount : ∀ ω, (countW (h ω) M k ℓ : ENNReal) = ∑ a ∈ T, (E a).indicator 1 ω := by
    intro ω
    unfold countW
    rw [card_filter, Nat.cast_sum]
    refine sum_congr rfl fun a _ => ?_
    simp only [Set.indicator_apply, E, Set.mem_setOf_eq, Pi.one_apply]
    split_ifs <;> simp
  -- `E w = k² p`
  have hsum : ∑ a ∈ T, P (E a) = ∫⁻ ω, (countW (h ω) M k ℓ : ENNReal) ∂P := by
    simp_rw [hcount]
    rw [lintegral_finsetSum _ fun a _ => measurable_one.indicator (hEm a)]
    exact sum_congr rfl fun a _ => (lintegral_indicator_one (hEm a)).symm
  -- `w ≤ 8kℓ`
  have hle : ∫⁻ ω, (countW (h ω) M k ℓ : ENNReal) ∂P ≤ ((8 * k * ℓ : ℕ) : ENNReal) := by
    calc _ ≤ ∫⁻ _, ((8 * k * ℓ : ℕ) : ENNReal) ∂P := lintegral_mono_ae (by
          filter_upwards [hunb] with ω hω
          exact_mod_cast lemma_5_1_step_2_count (h ω) hω M k ℓ hM hk hℓ)
      _ = _ := by simp
  have hT : T.card = k * k := by simp [T, sq]
  rw [sum_congr rfl fun a _ => hEp a, sum_const, hT, nsmul_eq_mul] at hsum
  have hk0 : (k : ENNReal) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hkt : (k : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top k
  have key : (k : ENNReal) * (k * p) ≤ k * (8 * ℓ) := by
    have := hsum ▸ hle
    push_cast at this
    calc (k : ENNReal) * (k * p) = (k * k) * p := by ring
      _ ≤ 8 * k * ℓ := this
      _ = k * (8 * ℓ) := by ring
  have key2 : (k : ENNReal) * p ≤ 8 * ℓ := (ENNReal.mul_le_mul_iff_right hk0 hkt).1 key
  have hof : ENNReal.ofReal (8 * ℓ / k) = 8 * ℓ / k := by
    rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast (show 0 < k by omega)),
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
      ENNReal.ofReal_ofNat]
  rw [hof, ENNReal.le_div_iff_mul_le (Or.inl hk0) (Or.inl hkt), mul_comm]
  exact key2

namespace LevelSetsAux

/-- Every finite configuration lies in some square `z + {1, …, ℓ}²`. -/
theorem exists_sqBox (S : Finset (Pt 2)) (y : Fin 3 → Pt 2) :
    ∃ (z : Pt 2) (ℓ : ℕ), 1 ≤ ℓ ∧ S ⊆ sqBox z ℓ ∧ ∀ i, y i ∈ sqBox z ℓ := by
  set B : Pt 2 → ℕ := fun p => (p 0).natAbs + (p 1).natAbs
  set N := S.sup B + univ.sup fun i => B (y i)
  have hbox : ∀ p : Pt 2, B p ≤ N → p ∈ sqBox (fun _ => -(N : ℤ) - 1) (2 * N + 1) := by
    intro p hp
    simp only [sqBox, Fintype.mem_piFinset, Finset.mem_Icc]
    intro i
    simp only [B] at hp
    fin_cases i <;> simp <;> omega
  refine ⟨fun _ => -(N : ℤ) - 1, 2 * N + 1, by omega, fun p hp => hbox p ?_, fun i => hbox _ ?_⟩
  · exact (le_sup (f := B) hp).trans (Nat.le_add_right _ _)
  · exact (le_sup (f := fun i => B (y i)) (mem_univ i)).trans (Nat.le_add_left _ _)

/-- "Letting `k → ∞`". -/
theorem eq_zero_of_le_div (p : ENNReal) (hp : p ≠ ⊤) (ℓ : ℕ)
    (h : ∀ k : ℕ, 1 ≤ k → p ≤ ENNReal.ofReal (8 * ℓ / k)) : p = 0 := by
  have hle : p.toReal ≤ 0 :=
    ge_of_tendsto (tendsto_const_div_atTop_nhds_zero_nat (8 * ℓ : ℝ))
      (Filter.eventually_atTop.2 ⟨1, fun k hk =>
        ENNReal.toReal_le_of_le_ofReal (by positivity) (h k hk)⟩)
  rcases (ENNReal.toReal_eq_zero_iff p).1 (le_antisymm hle ENNReal.toReal_nonneg) with h0 | h0
  · exact h0
  · exact absurd h0 hp

end LevelSetsAux

/-- **Lemma 5.1, Step 2.** Almost surely, for every integer `M ≥ 1`, no finite connected subset of
`{|h| ≤ M}` has neighbours in three distinct components of the sets `{h > M}` and `{h < -M}`
("letting `k → ∞`, and taking the union over `M`, `ℓ` and translations"). -/
theorem lemma_5_1_step_2 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (h : Ω → Pt 2 → ℝ) (hmeas : ∀ x, Measurable fun ω => h ω x)
    (hstat : ∀ y : Pt 2, P.map (fun ω x => h ω (x + y)) = P.map h)
    (hunb : ∀ᵐ ω ∂P, UnbddOnComps (h ω)) :
    ∀ᵐ ω ∂P, ∀ M : ℕ, 1 ≤ M → ∀ (S : Finset (Pt 2)) (y : Fin 3 → Pt 2),
      ¬ ThreeComps (h ω) M S y := by
  -- for every `M`, `ℓ` and translation `z`, the event has probability zero (`k → ∞`)
  have hzero : ∀ (M ℓ : ℕ) (z : Pt 2), 1 ≤ M → 1 ≤ ℓ → P {ω | SqEvent (h ω) M ℓ z} = 0 := by
    intro M ℓ z hM hℓ
    rw [prob_sqEvent_shift P h hmeas hstat M ℓ z]
    exact eq_zero_of_le_div _ (measure_ne_top P _) ℓ fun k hk =>
      lemma_5_1_step_2_prob P h hmeas hstat hunb M k ℓ hM hk hℓ
  -- the countable union over `M`, `ℓ` and `z`
  have hae : ∀ᵐ ω ∂P, ∀ (M ℓ : ℕ) (z : Pt 2), 1 ≤ M → 1 ≤ ℓ → ¬ SqEvent (h ω) M ℓ z := by
    refine ae_all_iff.2 fun M => ae_all_iff.2 fun ℓ => ae_all_iff.2 fun z => ?_
    by_cases hM : 1 ≤ M
    · by_cases hℓ : 1 ≤ ℓ
      · filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hzero M ℓ z hM hℓ)] with ω hω _ _
        exact hω
      · exact Filter.Eventually.of_forall fun _ _ h' => absurd h' hℓ
    · exact Filter.Eventually.of_forall fun _ h' => absurd h' hM
  filter_upwards [hae] with ω hω M hM S y h3
  obtain ⟨z, ℓ, hℓ, hS, hy⟩ := exists_sqBox S y
  exact hω M ℓ z hM hℓ ⟨S, y, hS, hy, h3⟩

namespace LevelSetsAux

/-- The side of `x` relative to `t`: `{h > t}` if `h(x) > t`, and `{h < t}` otherwise. -/
def side (h : Pt 2 → ℝ) (t : ℝ) (x : Pt 2) : Set (Pt 2) :=
  if t < h x then {y | t < h y} else {y | h y < t}

/-- Step 1 gives sites with `|h| > M` in every component of `{h > t}` and `{h < t}`. -/
theorem exists_far {h : Pt 2 → ℝ} (hunb : UnbddOnComps h) {t : ℝ} {x : Pt 2} (hx : h x ≠ t)
    (M : ℝ) : ∃ z ∈ compOf (side h t x) x, M < |h z| := by
  unfold side
  split_ifs with h1
  · obtain ⟨_, ⟨z, hz, rfl⟩, hzM⟩ := not_bddAbove_iff.1 (hunb.1 t x h1) M
    exact ⟨z, hz, lt_of_lt_of_le hzM (le_abs_self _)⟩
  · have h2 : h x < t := lt_of_le_of_ne (not_lt.1 h1) hx
    obtain ⟨_, ⟨z, hz, rfl⟩, hzM⟩ := not_bddBelow_iff.1 (hunb.2 t x h2) (-M)
    exact ⟨z, hz, by have := neg_le_abs (h z); linarith⟩

/-- "Since `M > |t|`, this site lies in a component of `{h > M}` or `{h < -M}` contained in the
original component." -/
theorem extComp_subset_comp {h : Pt 2 → ℝ} {t M : ℝ} (htM : |t| < M) {x y : Pt 2}
    (hx : h x ≠ t) (hy : y ∈ compOf (side h t x) x) (hyM : M < |h y|) :
    extComp h M y ⊆ compOf (side h t x) x := by
  have htt := le_abs_self t
  have htt' := neg_abs_le t
  unfold side at hy ⊢
  split_ifs at hy ⊢ with h1
  · have hyA : t < h y := compOf_subset (A := {y | t < h y}) h1 hy
    have hyM' : M < h y := by
      rcases lt_abs.1 hyM with h' | h'
      · exact h'
      · linarith
    unfold extComp
    rw [if_pos hyM', ← compOf_eq hy]
    exact compOf_mono (fun u (hu : M < h u) => show t < h u by linarith) y
  · have h2 : h x < t := lt_of_le_of_ne (not_lt.1 h1) hx
    have hyA : h y < t := compOf_subset (A := {y | h y < t}) h2 hy
    have hyM' : ¬ M < h y := by linarith
    unfold extComp
    rw [if_neg hyM', ← compOf_eq hy]
    exact compOf_mono (fun u (hu : h u < -M) => show h u < t by linarith) y

/-- A finite connected set of sites containing three given sites. -/
theorem exists_connected_finset (x : Fin 3 → Pt 2) :
    ∃ S : Finset (Pt 2), (∀ i, x i ∈ S) ∧ ZConnected (S : Set (Pt 2)) := by
  classical
  obtain ⟨P, h0P, h1P, -, hP⟩ := exists_finset_path (Set.mem_univ _) (lattice_rtg (x 0) (x 1))
  obtain ⟨Q, h0Q, h2Q, -, hQ⟩ := exists_finset_path (Set.mem_univ _) (lattice_rtg (x 0) (x 2))
  refine ⟨P ∪ Q, fun i => ?_, by rw [coe_union]; exact zconnected_union hP hQ h0P h0Q⟩
  fin_cases i
  · exact mem_union_left _ h0P
  · exact mem_union_left _ h1P
  · exact mem_union_right _ h2Q

/-- An integer `M ≥ 1` larger than `|t|` and than `|h|` on a finite set. -/
theorem exists_nat_bound (h : Pt 2 → ℝ) (t : ℝ) (S : Finset (Pt 2)) :
    ∃ M : ℕ, 1 ≤ M ∧ |t| < M ∧ ∀ p ∈ S, |h p| < M := by
  set B := |t| + ∑ p ∈ S, |h p|
  have hsum : 0 ≤ ∑ p ∈ S, |h p| := sum_nonneg fun p _ => abs_nonneg _
  have hB : B < ((⌈B⌉₊ + 1 : ℕ) : ℝ) := by
    push_cast; exact lt_of_le_of_lt (Nat.le_ceil B) (lt_add_one _)
  refine ⟨⌈B⌉₊ + 1, by omega, lt_of_le_of_lt (by simp only [B]; linarith) hB, fun p hp => ?_⟩
  refine lt_of_le_of_lt ?_ hB
  have := single_le_sum (f := fun p => |h p|) (fun p _ => abs_nonneg _) hp
  have := abs_nonneg t
  simp only [B]; linarith

/-- Step 3, the construction: three sites in pairwise disjoint components of `{h > t}` and `{h < t}`
give a `ThreeComps` configuration. -/
theorem step3_core {h : Pt 2 → ℝ} (hunb : UnbddOnComps h) (t : ℝ) (x : Fin 3 → Pt 2)
    (hx : ∀ i, h (x i) ≠ t)
    (hdisj : Pairwise fun i j =>
      Disjoint (compOf (side h t (x i)) (x i)) (compOf (side h t (x j)) (x j))) :
    ∃ M : ℕ, 1 ≤ M ∧ ∃ (S : Finset (Pt 2)) (y : Fin 3 → Pt 2), ThreeComps h M S y := by
  classical
  -- a finite connected set meeting the three components, and `M`
  obtain ⟨S0, hS0x, hS0c⟩ := exists_connected_finset x
  obtain ⟨M, hM1, htM, hSM⟩ := exists_nat_bound h t S0
  -- the three paths, until they first reach a site where `|h| > M`
  have hpath : ∀ i, ∃ P : Finset (Pt 2), x i ∈ P ∧ ZConnected (P : Set (Pt 2)) ∧
      (∀ p ∈ P, |h p| ≤ M ∧ p ∈ compOf (side h t (x i)) (x i)) ∧
      ∃ y ∈ compOf (side h t (x i)) (x i), ¬ |h y| ≤ M ∧ ∃ p ∈ P, ZAdj p y := by
    intro i
    obtain ⟨z, hz, hzM⟩ := exists_far hunb (hx i) M
    exact exit_path _ (fun p => |h p| ≤ M) (hSM _ (hS0x i)).le hz (not_le.2 hzM)
  choose P hxP hPc hPQ y hyC hyM hyadj using hpath
  obtain ⟨S, hS⟩ : ∃ S : Finset (Pt 2), S = S0 ∪ P 0 ∪ P 1 ∪ P 2 := ⟨_, rfl⟩
  have hPS : ∀ i, ∀ p ∈ P i, p ∈ S := by
    intro i p hp
    rw [hS]
    simp only [mem_union]
    fin_cases i
    · exact Or.inl (Or.inl (Or.inr hp))
    · exact Or.inl (Or.inr hp)
    · exact Or.inr hp
  have hSc : ZConnected (S : Set (Pt 2)) := by
    rw [hS]
    simp only [coe_union]
    refine zconnected_union (zconnected_union (zconnected_union hS0c (hPc 0) (hS0x 0) (hxP 0))
      (hPc 1) (Or.inl (hS0x 1)) (hxP 1)) (hPc 2) (Or.inl (Or.inl (hS0x 2))) (hxP 2)
  refine ⟨M, hM1, S, y, hSc, ?_, fun i => ⟨not_le.1 (hyM i), ?_⟩, ?_⟩
  · intro p hp
    rw [hS] at hp
    simp only [mem_union] at hp
    rcases hp with ((hp | hp) | hp) | hp
    · exact (hSM p hp).le
    · exact (hPQ 0 p hp).1
    · exact (hPQ 1 p hp).1
    · exact (hPQ 2 p hp).1
  · obtain ⟨p, hp, hpy⟩ := hyadj i
    exact ⟨p, hPS i p hp, hpy⟩
  · intro i j hij heq
    have hyi : y i ∈ extComp h M (y i) := by
      unfold extComp; split_ifs <;> exact mem_compOf_self _ _
    rw [heq] at hyi
    exact Set.disjoint_left.1 (hdisj hij) (hyC i)
      (extComp_subset_comp htM (hx j) (hyC j) (not_le.1 (hyM j)) hyi)

theorem disjoint_compOf_of_notMem {A : Set (Pt 2)} {u v : Pt 2} (hv : v ∉ compOf A u) :
    Disjoint (compOf A u) (compOf A v) :=
  Set.disjoint_left.2 fun _ hp hq => hv (compOf_trans hp (compOf_symm hq))

theorem disjoint_compOf_of_disjoint {A B : Set (Pt 2)} (hAB : Disjoint A B) {u w : Pt 2}
    (hu : u ∈ A) (hw : w ∈ B) : Disjoint (compOf A u) (compOf B w) :=
  hAB.mono (compOf_subset hu) (compOf_subset hw)

/-- Step 3: two sites `u, v` in different components of `A` and a site `w` of `B` (`A`, `B` the
sets `{h > t}`, `{h < t}` in some order) contradict Step 2. -/
theorem step3_contra {h : Pt 2 → ℝ} (hunb : UnbddOnComps h)
    (hthree : ∀ M : ℕ, 1 ≤ M → ∀ (S : Finset (Pt 2)) (y : Fin 3 → Pt 2), ¬ ThreeComps h M S y)
    {t : ℝ} {A B : Set (Pt 2)} (hAB : Disjoint A B) {u v w : Pt 2} (hu : h u ≠ t) (hv : h v ≠ t)
    (hw : h w ≠ t) (hsu : side h t u = A) (hsv : side h t v = A) (hsw : side h t w = B)
    (huA : u ∈ A) (hwB : w ∈ B) (hne : v ∉ compOf A u) : False := by
  have hvA : v ∈ A := by rw [← hsv]; unfold side; split_ifs with h1
                         · exact h1
                         · exact lt_of_le_of_ne (not_lt.1 h1) hv
  have d01 : Disjoint (compOf A u) (compOf A v) := disjoint_compOf_of_notMem hne
  have d02 : Disjoint (compOf A u) (compOf B w) := disjoint_compOf_of_disjoint hAB huA hwB
  have d12 : Disjoint (compOf A v) (compOf B w) := disjoint_compOf_of_disjoint hAB hvA hwB
  have hx : ∀ i, h (![u, v, w] i) ≠ t := by
    intro i; fin_cases i
    · exact hu
    · exact hv
    · exact hw
  have hlt : ∀ i j : Fin 3, i < j → Disjoint (compOf (side h t (![u, v, w] i)) (![u, v, w] i))
      (compOf (side h t (![u, v, w] j)) (![u, v, w] j)) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first
      | exact absurd hij (by decide)
      | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Fin.isValue]
         simp only [hsu, hsv, hsw]
         first | exact d01 | exact d02 | exact d12)
  obtain ⟨M, hM, S, y, hS⟩ := step3_core hunb t ![u, v, w] hx fun i j hij =>
    (lt_or_gt_of_ne hij).elim (hlt i j) fun h' => (hlt j i h').symm
  exact hthree M hM S y hS

end LevelSetsAux

/-- **Lemma 5.1, Step 3.** From the conclusions of Steps 1 and 2: for every `t`, the sets `{h > t}`
and `{h < t}` are connected. -/
theorem lemma_5_1_step_3 (h : Pt 2 → ℝ) (hunb : UnbddOnComps h)
    (hthree : ∀ M : ℕ, 1 ≤ M → ∀ (S : Finset (Pt 2)) (y : Fin 3 → Pt 2), ¬ ThreeComps h M S y)
    (t : ℝ) : ZConnected {x | t < h x} ∧ ZConnected {x | h x < t} := by
  -- both sets are nonempty by Step 1
  obtain ⟨xa, hxa⟩ : ∃ x, t < h x := by
    by_cases h0 : t < h 0
    · exact ⟨0, h0⟩
    · obtain ⟨_, ⟨z, -, rfl⟩, hz⟩ := not_bddAbove_iff.1 (hunb.1 (h 0 - 1) 0 (by linarith)) t
      exact ⟨z, hz⟩
  obtain ⟨xb, hxb⟩ : ∃ x, h x < t := by
    by_cases h0 : h 0 < t
    · exact ⟨0, h0⟩
    · obtain ⟨_, ⟨z, -, rfl⟩, hz⟩ := not_bddBelow_iff.1 (hunb.2 (h 0 + 1) 0 (by linarith)) t
      exact ⟨z, hz⟩
  have sa : ∀ {u}, t < h u → side h t u = {y | t < h y} := fun hu => if_pos hu
  have sb : ∀ {u}, h u < t → side h t u = {y | h y < t} := fun hu => if_neg (not_lt.2 hu.le)
  have hAB : Disjoint {y | t < h y} {y | h y < t} :=
    Set.disjoint_left.2 fun y (h1 : t < h y) (h2 : h y < t) => by linarith
  constructor
  · intro u hu v hv
    by_contra hne
    exact step3_contra hunb hthree hAB (ne_of_gt hu) (ne_of_gt hv) (ne_of_lt hxb) (sa hu)
      (sa hv) (sb hxb) hu hxb hne
  · intro u hu v hv
    by_contra hne
    exact step3_contra hunb hthree hAB.symm (ne_of_lt hu) (ne_of_lt hv) (ne_of_gt hxa) (sb hu)
      (sb hv) (sa hxa) hu hxa hne

/-- **Lemma 5.1.** Let `h` and `a` be as in Theorem 1.5, with `h` almost surely nonconstant. Almost
surely, for every `t ∈ ℝ`, the sets `{h > t}` and `{h < t}` are connected. -/
theorem lemma_5_1 {Λ : ℝ} (hΛ : 1 ≤ Λ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (c : Ω → Pt 2 → Fin 2 → ℝ) (h : Ω → Pt 2 → ℝ)
    (hmeas : ∀ x, Measurable fun ω => h ω x)
    (hstat : ∀ y : Pt 2, P.map (fun ω x => h ω (x + y)) = P.map h)
    (hch : ∀ᵐ ω ∂P, CondBounds Λ (c ω) ∧ CHarmonic (c ω) (h ω))
    (hnc : ∀ᵐ ω ∂P, ∃ x, h ω x ≠ h ω 0) :
    ∀ᵐ ω ∂P, ∀ t : ℝ, ZConnected {x | t < h ω x} ∧ ZConnected {x | h ω x < t} := by
  -- Step 1, for almost every realization
  have h1 : ∀ᵐ ω ∂P, UnbddOnComps (h ω) := by
    filter_upwards [hch, hnc] with ω hω hn
    exact lemma_5_1_step_1 hΛ (c ω) hω.1 (h ω) hω.2 hn
  -- Step 2
  have h2 := lemma_5_1_step_2 P h hmeas hstat h1
  -- Step 3
  filter_upwards [h1, h2] with ω hu ht t
  exact lemma_5_1_step_3 (h ω) hu ht t

end StationaryHarmonic.Planarity
