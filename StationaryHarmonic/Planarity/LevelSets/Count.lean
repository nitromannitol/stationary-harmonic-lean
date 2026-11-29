import StationaryHarmonic.Planarity.LevelSets.Comp

/-!
# Lemma 5.1, Step 2: the components of the restrictions to the large square

Helpers for `lemma_5_1_step_2_count` (`Planarity/LevelSets.lean`): the squares `sqBox (ℓa) ℓ` are disjoint
and lie in `B = {1, …, kℓ}²`; the components `rcomp` of the restrictions of `{h > M}` and
`{h < -M}` to `B`; by Step 1 each contains a site of the boundary of `B`, and there are at most
`4kℓ` such sites.
-/

noncomputable section

open Finset

namespace StationaryHarmonic.Planarity.LevelSetsAux

open StationaryHarmonic.Homogenization StationaryHarmonic.Lattice

/-- The set `{h > M}` if `h(x) > M`, and `{h < -M}` otherwise (so `extComp h M x = compOf (sideM h M
x) x`). -/
def sideM (h : Pt 2 → ℝ) (M : ℝ) (x : Pt 2) : Set (Pt 2) :=
  if M < h x then {u | M < h u} else {u | h u < -M}

theorem extComp_eq (h : Pt 2 → ℝ) (M : ℝ) (x : Pt 2) : extComp h M x = compOf (sideM h M x) x := by
  unfold extComp sideM; split_ifs <;> rfl

theorem mem_sideM {h : Pt 2 → ℝ} {M : ℝ} {x : Pt 2} (hx : M < |h x|) : x ∈ sideM h M x := by
  unfold sideM
  split_ifs with h1
  · exact h1
  · rcases lt_abs.1 hx with h' | h'
    · exact absurd h' h1
    · show h x < -M; linarith

/-- Sites with `|h| > M` in the same component have the same side. -/
theorem sideM_eq {h : Pt 2 → ℝ} {M : ℝ} (hM : 0 ≤ M) {x z : Pt 2} (hz : z ∈ sideM h M x) :
    sideM h M z = sideM h M x := by
  unfold sideM at hz ⊢
  by_cases h1 : M < h x
  · rw [if_pos h1] at hz ⊢; rw [if_pos (show M < h z from hz)]
  · rw [if_neg h1] at hz ⊢
    have : h z < -M := hz
    rw [if_neg (by linarith)]

theorem abs_of_mem_sideM {h : Pt 2 → ℝ} {M : ℝ} {x z : Pt 2}
    (hz : z ∈ sideM h M x) : M < |h z| := by
  unfold sideM at hz
  split_ifs at hz with h1
  · exact lt_of_lt_of_le hz (le_abs_self _)
  · have : h z < -M := hz
    have := neg_le_abs (h z); linarith

theorem extComp_eq_of_mem {h : Pt 2 → ℝ} {M : ℝ} (hM : 0 ≤ M) {y z : Pt 2} (hy : M < |h y|)
    (hz : z ∈ extComp h M y) : extComp h M z = extComp h M y := by
  rw [extComp_eq] at hz ⊢
  rw [extComp_eq, sideM_eq hM (compOf_subset (mem_sideM hy) hz), compOf_eq hz]

/-- The squares `ℓa + {1, …, ℓ}²` lie in `{1, …, kℓ}²`. -/
theorem sqBox_subset_big (k ℓ : ℕ) (a : Fin 2 → ℕ) (ha : a ∈ Fintype.piFinset fun _ => range k) :
    sqBox (fun i => (ℓ : ℤ) * (a i : ℤ)) ℓ ⊆ sqBox 0 (k * ℓ) := by
  intro x hx
  simp only [sqBox, Fintype.mem_piFinset, Finset.mem_Icc, Finset.mem_range, Pi.zero_apply]
    at hx ha ⊢
  intro i
  obtain ⟨h1, h1'⟩ := hx i
  have h2 : (a i : ℤ) + 1 ≤ k := by exact_mod_cast ha i
  have h3 : (ℓ : ℤ) * (a i + 1) ≤ ℓ * k := mul_le_mul_of_nonneg_left h2 (by positivity)
  have h4 : (0 : ℤ) ≤ ℓ * a i := by positivity
  push_cast
  constructor <;> nlinarith

/-- The squares `ℓa + {1, …, ℓ}²` are disjoint. -/
theorem sqBox_disjoint (ℓ : ℕ) {a b : Fin 2 → ℕ} (hab : a ≠ b) :
    Disjoint (sqBox (fun i => (ℓ : ℤ) * (a i : ℤ)) ℓ) (sqBox (fun i => (ℓ : ℤ) * (b i : ℤ)) ℓ) := by
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ b i := by
    by_contra hne; push Not at hne; exact hab (funext hne)
  rw [Finset.disjoint_left]
  intro x hxa hxb
  simp only [sqBox, Fintype.mem_piFinset, Finset.mem_Icc] at hxa hxb
  obtain ⟨h1, h1'⟩ := hxa i
  obtain ⟨h2, h2'⟩ := hxb i
  have hℓ : (0 : ℤ) ≤ ℓ := by positivity
  rcases lt_or_gt_of_ne hi with h | h
  · have : (a i : ℤ) + 1 ≤ b i := by exact_mod_cast h
    nlinarith
  · have : (b i : ℤ) + 1 ≤ a i := by exact_mod_cast h
    nlinarith

open Classical in
/-- The component of `x` in the restriction of `sideM h M x` to `B`. -/
def rcomp (h : Pt 2 → ℝ) (M : ℝ) (B : Finset (Pt 2)) (x : Pt 2) : Finset (Pt 2) :=
  B.filter fun z => z ∈ compOf (sideM h M x ∩ (B : Set (Pt 2))) x

theorem mem_rcomp_self {h : Pt 2 → ℝ} {M : ℝ} {B : Finset (Pt 2)} {x : Pt 2} (hx : x ∈ B) :
    x ∈ rcomp h M B x := by
  classical
  unfold rcomp; rw [mem_filter]; exact ⟨hx, mem_compOf_self _ _⟩

theorem coe_rcomp {h : Pt 2 → ℝ} {M : ℝ} {B : Finset (Pt 2)} {x : Pt 2} (hx : x ∈ B)
    (hxM : M < |h x|) :
    (rcomp h M B x : Set (Pt 2)) = compOf (sideM h M x ∩ (B : Set (Pt 2))) x := by
  classical
  ext z
  unfold rcomp
  rw [coe_filter, Set.mem_setOf_eq]
  exact ⟨fun hz => hz.2, fun hz =>
    ⟨(compOf_subset (A := sideM h M x ∩ (B : Set (Pt 2))) ⟨mem_sideM hxM, hx⟩ hz).2, hz⟩⟩

theorem rcomp_connected {h : Pt 2 → ℝ} {M : ℝ} {B : Finset (Pt 2)} {x : Pt 2} (hx : x ∈ B)
    (hxM : M < |h x|) : ZConnected (rcomp h M B x : Set (Pt 2)) := by
  rw [coe_rcomp hx hxM]; exact zconnected_compOf _ _

theorem rcomp_subset_extComp {h : Pt 2 → ℝ} {M : ℝ} {B : Finset (Pt 2)} {x : Pt 2} :
    (rcomp h M B x : Set (Pt 2)) ⊆ extComp h M x := by
  classical
  intro z hz
  unfold rcomp at hz
  rw [coe_filter, Set.mem_setOf_eq] at hz
  rw [extComp_eq]
  exact compOf_mono Set.inter_subset_left x hz.2

theorem abs_of_mem_rcomp {h : Pt 2 → ℝ} {M : ℝ} {B : Finset (Pt 2)} {x z : Pt 2}
    (hxM : M < |h x|) (hz : z ∈ rcomp h M B x) : M < |h z| := by
  have := rcomp_subset_extComp (B := B) hz
  rw [extComp_eq] at this
  exact abs_of_mem_sideM (compOf_subset (mem_sideM hxM) this)

theorem rcomp_eq_of_mem {h : Pt 2 → ℝ} {M : ℝ} (hM : 0 ≤ M) {B : Finset (Pt 2)} {x z : Pt 2}
    (hxB : x ∈ B) (hxM : M < |h x|) (hz : z ∈ rcomp h M B x) : rcomp h M B z = rcomp h M B x := by
  classical
  have hz' : z ∈ compOf (sideM h M x ∩ (B : Set (Pt 2))) x := by
    unfold rcomp at hz; exact (mem_filter.1 hz).2
  have hside : sideM h M z = sideM h M x :=
    sideM_eq hM (compOf_subset (A := sideM h M x ∩ (B : Set (Pt 2))) ⟨mem_sideM hxM, hxB⟩ hz').1
  ext w
  unfold rcomp
  rw [mem_filter, mem_filter, hside, compOf_eq hz']

/-- By Step 1, every component of the restriction contains a site of the boundary of `B`. -/
theorem rcomp_subset {h : Pt 2 → ℝ} {M : ℝ} {B : Finset (Pt 2)} {x : Pt 2} :
    rcomp h M B x ⊆ B := by
  classical
  unfold rcomp; exact filter_subset _ _

theorem rcomp_boundary {h : Pt 2 → ℝ} (hunb : UnbddOnComps h) {M : ℝ}
    {B : Finset (Pt 2)} {x : Pt 2} (hx : x ∈ B) (hxM : M < |h x|) :
    ∃ b ∈ rcomp h M B x, ∃ v, ZAdj b v ∧ v ∉ B := by
  classical
  by_contra hne
  push Not at hne
  -- otherwise the component of `x` in `{h > M}` or `{h < -M}` would lie in the finite set
  have hsub : compOf (sideM h M x) x ⊆ (rcomp h M B x : Set (Pt 2)) := by
    refine compOf_subset_of_closed (mem_rcomp_self hx) fun u hu v huv hv => ?_
    have hvB := hne u hu v huv
    rw [coe_rcomp hx hxM] at hu ⊢
    exact compOf_step ⟨mem_sideM hxM, hx⟩ hu huv ⟨hv, hvB⟩
  have hfin : (h '' compOf (sideM h M x) x).Finite :=
    ((rcomp h M B x).finite_toSet.subset hsub).image h
  unfold sideM at hfin
  split_ifs at hfin with h1
  · exact hunb.1 M x h1 hfin.bddAbove
  · have h2 : h x < -M := by
      rcases lt_abs.1 hxM with h' | h'
      · exact absurd h' h1
      · linarith
    exact hunb.2 (-M) x h2 hfin.bddBelow

theorem zadj_coord {b v : Pt 2} (h : ZAdj b v) (i : Fin 2) : b i - 1 ≤ v i ∧ v i ≤ b i + 1 := by
  obtain ⟨j, rfl | rfl⟩ := h <;>
  · simp only [Pi.add_apply, Pi.sub_apply, unitVec, Pi.single_apply]
    split_ifs <;> omega

theorem mem_sqBox0 {n : ℕ} {x : Pt 2} : x ∈ sqBox 0 n ↔ ∀ i, 1 ≤ x i ∧ x i ≤ n := by
  simp [sqBox, Fintype.mem_piFinset]

open Classical in
/-- The boundary of `{1, …, n}²` has at most `4n` sites. -/
theorem boundary_card (n : ℕ) :
    ((sqBox 0 n).filter fun b => ∃ v, ZAdj b v ∧ v ∉ sqBox 0 n).card ≤ 4 * n := by
  set I := Finset.Icc (1 : ℤ) n
  have hI : I.card = n := by simp [I]
  set T := I.image (fun j => ![1, j]) ∪ I.image (fun j => ![(n : ℤ), j]) ∪
    I.image (fun j => ![j, 1]) ∪ I.image (fun j => ![j, (n : ℤ)])
  have hsub : ((sqBox 0 n).filter fun b => ∃ v, ZAdj b v ∧ v ∉ sqBox 0 n) ⊆ T := by
    intro b hb
    rw [mem_filter, mem_sqBox0] at hb
    obtain ⟨hbB, v, hbv, hvB⟩ := hb
    rw [mem_sqBox0] at hvB
    have h0 := hbB 0
    have h1 := hbB 1
    have m0 : b 0 ∈ I := by simp only [I, mem_Icc]; omega
    have m1 : b 1 ∈ I := by simp only [I, mem_Icc]; omega
    simp only [T, mem_union, mem_image]
    by_cases e1 : b 0 = 1
    · exact Or.inl (Or.inl (Or.inl ⟨b 1, m1, by funext i; fin_cases i <;> simp [e1]⟩))
    by_cases e2 : b 0 = n
    · exact Or.inl (Or.inl (Or.inr ⟨b 1, m1, by funext i; fin_cases i <;> simp [e2]⟩))
    by_cases e3 : b 1 = 1
    · exact Or.inl (Or.inr ⟨b 0, m0, by funext i; fin_cases i <;> simp [e3]⟩)
    by_cases e4 : b 1 = n
    · exact Or.inr ⟨b 0, m0, by funext i; fin_cases i <;> simp [e4]⟩
    exfalso
    apply hvB
    rw [Fin.forall_fin_two]
    have a0 := zadj_coord hbv 0
    have a1 := zadj_coord hbv 1
    omega
  calc _ ≤ T.card := card_le_card hsub
    _ ≤ n + n + n + n := by
      refine (card_union_le _ _).trans (add_le_add ((card_union_le _ _).trans (add_le_add
        ((card_union_le _ _).trans (add_le_add ?_ ?_)) ?_)) ?_) <;>
      exact card_image_le.trans hI.le
    _ = 4 * n := by ring

open Classical in
/-- At most `4n` components of the restrictions to `{1, …, n}²`. -/
theorem rcomps_card {h : Pt 2 → ℝ} (hunb : UnbddOnComps h) {M : ℝ} (hM : 0 ≤ M) (n : ℕ) :
    (((sqBox 0 n).filter fun x => M < |h x|).image (rcomp h M (sqBox 0 n))).card ≤ 4 * n := by
  set B := sqBox 0 n
  set Bd := B.filter fun b => ∃ v, ZAdj b v ∧ v ∉ B
  have hsub : (B.filter fun x => M < |h x|).image (rcomp h M B) ⊆
      (Bd.filter fun x => M < |h x|).image (rcomp h M B) := by
    intro C hC
    rw [mem_image] at hC ⊢
    obtain ⟨x, hx, rfl⟩ := hC
    rw [mem_filter] at hx
    obtain ⟨b, hb, v, hbv, hvB⟩ := rcomp_boundary hunb hx.1 hx.2
    exact ⟨b, mem_filter.2 ⟨mem_filter.2 ⟨rcomp_subset hb, v, hbv, hvB⟩,
      abs_of_mem_rcomp hx.2 hb⟩, rcomp_eq_of_mem hM hx.1 hx.2 hb⟩
  exact (card_le_card hsub).trans (card_image_le.trans ((card_filter_le _ _).trans
    (boundary_card n)))

end StationaryHarmonic.Planarity.LevelSetsAux
