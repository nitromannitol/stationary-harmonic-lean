import StationaryHarmonic.Elliptic.Planar.MaxPrin

/-!
# Section 5.1: Step 1 of the proof of Theorem 1.5 (three connections, one of them one-sided)

Paper: Section 5.1, proof of Theorem 1.5(a), Step 1: "By the
maximum principle, some `x ∈ ∂Q_{2n}` lies in `A`, and the component of `A` that contains `x` is
infinite. [...] the three annuli of sites `z` with `n + jn/3 < |z - x|_∞ < n + (j+1)n/3`. Each
annulus contains, in its middle third, an arc from `Q_n` to `A` whose interior lies in a component
of the annulus minus `Q_n ∪ A`. By Lemma 5.1 with `t = t_n` and `B = Q_n`, one of these three
components, which we call `U`, is adjacent to only one of `A₊` and `A₋`." The site `w ∈ ∂Q_{2n}`
has `|w|_∞ = 2n + 1`, the circuits `{z : |z - w|_∞ = r}` with `n + 1 ≤ r ≤ 2n + 1` meet `Q_n`, and
they meet the infinite component of `A` that contains `w`.

The realization is fixed: `c` are conductances with `λ⁻¹ ≤ c ≤ λ`, `h` is `c`-harmonic and satisfies
the conclusion of Lemma 5.1 (`NoTwoSidedTriple h`), `t = t_n = tMax h n`, `K = Q_n = cube 2 n`,
`A = bigSet h t`, `A₊ = superSet h t`, `A₋ = subSet h t`. The arc is `Connection h n w j x₀ x₁`, and
`U_j = compOf (connSet h n w j) x₀`.

| Lean | Paper |
| --- | --- |
| `theorem_1_5_a_step_1_w` | "`t > 0`, and some site `w ∈ ∂Q_{2n}` lies in `A`" (maximum principle) |
| `theorem_1_5_a_step_1_arc` | "a circuit in the middle third of `D_j` contains an arc from `K` to `A` whose other sites lie outside `K ∪ A`" |
| `theorem_1_5_a_step_1` | Step 1 (with Lemma 5.1) |
-/

noncomputable section

open Finset

namespace StationaryHarmonic.Elliptic

open StationaryHarmonic.Homogenization StationaryHarmonic.Lattice StationaryHarmonic.Planarity

namespace Step1Aux

open StationaryHarmonic.Planarity.LevelSetsAux

/-- Positive conductances from `λ⁻¹ ≤ c`. -/
theorem cond_pos {Λ : ℝ} (hΛ : 1 ≤ Λ) {c : Pt 2 → Fin 2 → ℝ} (hc : CondBounds Λ c) :
    ∀ x j, 0 < c x j := by
  intro x j
  exact lt_of_lt_of_le (inv_pos.2 (by linarith)) (hc x j).1

/-- `x ∈ Q_m ↔ |x|_∞ ≤ m`. -/
theorem mem_cube_iff_supNorm (x : Pt 2) (m : ℕ) : x ∈ cube 2 m ↔ supNorm x ≤ m := by
  simp only [cube, Fintype.mem_piFinset, Finset.mem_Icc, supNorm, max_le_iff, Fin.forall_fin_two]
  omega

/-- A step changes the distance to `w` by at most one. -/
theorem supNorm_adj_le {x y : Pt 2} (hxy : ZAdj x y) (w : Pt 2) :
    supNorm (y - w) ≤ supNorm (x - w) + 1 := by
  obtain ⟨j, rfl | rfl⟩ := hxy <;> fin_cases j <;>
    simp [supNorm, unitVec] <;> omega

/-- Discrete intermediate values along a path. -/
theorem ivt_path {S : Set (Pt 2)} (f : Pt 2 → ℕ) (hf : ∀ x y, ZAdj x y → f y ≤ f x + 1)
    {a b : Pt 2} (hab : Relation.ReflTransGen (RA S) a b) (ha : a ∈ S) (r : ℕ)
    (har : f a ≤ r) (hrb : r ≤ f b) : ∃ z ∈ S, f z = r := by
  revert hrb
  induction hab with
  | refl => exact fun hrb => ⟨a, ha, le_antisymm har hrb⟩
  | @tail b c _ hbc ih =>
    intro hrc
    by_cases hb : r ≤ f b
    · exact ih hb
    · have := hf _ _ hbc.2.2
      exact ⟨c, hbc.2.1, le_antisymm (by omega) hrc⟩

theorem pt_eq (x : Pt 2) : x = ![x 0, x 1] := by
  funext i
  fin_cases i <;> rfl

theorem adj_h (a b : ℤ) : ZAdj (![a, b] : Pt 2) ![a + 1, b] :=
  ⟨0, Or.inl (by funext i; fin_cases i <;> simp [unitVec])⟩

theorem adj_v (a b : ℤ) : ZAdj (![a, b] : Pt 2) ![a, b + 1] :=
  ⟨1, Or.inl (by funext i; fin_cases i <;> simp [unitVec])⟩

theorem seg_h_le (S : Set (Pt 2)) (b a a' : ℤ) (h : a ≤ a')
    (hS : ∀ t, a ≤ t → t ≤ a' → (![t, b] : Pt 2) ∈ S) :
    Relation.ReflTransGen (RA S) ![a, b] ![a', b] := by
  revert hS
  induction a', h using Int.leInduction with
  | base => exact fun _ => .refl
  | succ k hk ih =>
    intro hS
    exact (ih fun t h1 h2 => hS t h1 (by omega)).tail
      ⟨hS k hk (by omega), hS (k + 1) (by omega) le_rfl, adj_h k b⟩

theorem seg_v_le (S : Set (Pt 2)) (a b b' : ℤ) (h : b ≤ b')
    (hS : ∀ t, b ≤ t → t ≤ b' → (![a, t] : Pt 2) ∈ S) :
    Relation.ReflTransGen (RA S) ![a, b] ![a, b'] := by
  revert hS
  induction b', h using Int.leInduction with
  | base => exact fun _ => .refl
  | succ k hk ih =>
    intro hS
    exact (ih fun t h1 h2 => hS t h1 (by omega)).tail
      ⟨hS k hk (by omega), hS (k + 1) (by omega) le_rfl, adj_v a k⟩

theorem seg_h (S : Set (Pt 2)) (b a a' : ℤ)
    (hS : ∀ t, min a a' ≤ t → t ≤ max a a' → (![t, b] : Pt 2) ∈ S) :
    Relation.ReflTransGen (RA S) ![a, b] ![a', b] := by
  rcases le_total a a' with h | h
  · exact seg_h_le S b a a' h fun t h1 h2 => hS t (by omega) (by omega)
  · exact rtg_symm S (seg_h_le S b a' a h fun t h1 h2 => hS t (by omega) (by omega))

theorem seg_v (S : Set (Pt 2)) (a b b' : ℤ)
    (hS : ∀ t, min b b' ≤ t → t ≤ max b b' → (![a, t] : Pt 2) ∈ S) :
    Relation.ReflTransGen (RA S) ![a, b] ![a, b'] := by
  rcases le_total b b' with h | h
  · exact seg_v_le S a b b' h fun t h1 h2 => hS t (by omega) (by omega)
  · exact rtg_symm S (seg_v_le S a b' b h fun t h1 h2 => hS t (by omega) (by omega))

theorem rtg_add {S : Set (Pt 2)} (w : Pt 2) {a b : Pt 2} (hab : Relation.ReflTransGen (RA S) a b) :
    Relation.ReflTransGen (RA {z | z - w ∈ S}) (a + w) (b + w) := by
  induction hab with
  | refl => exact .refl
  | tail _ hbc ih =>
    refine ih.tail ⟨by simpa using hbc.1, by simpa using hbc.2.1, ?_⟩
    obtain ⟨j, hj | hj⟩ := hbc.2.2
    · exact ⟨j, Or.inl (by rw [hj]; abel)⟩
    · exact ⟨j, Or.inr (by rw [hj]; abel)⟩

theorem sphere0_connected (r : ℕ) : ZConnected {z : Pt 2 | supNorm z = r} := by
  have hmem : ∀ a b : ℤ, max a.natAbs b.natAbs = r → (![a, b] : Pt 2) ∈ {z : Pt 2 | supNorm z = r} :=
    fun a b h => by simpa [supNorm] using h
  refine zconnected_of_hub (p := ![(r : ℤ), r]) ?_
  intro u hu
  simp only [Set.mem_setOf_eq, supNorm] at hu
  rw [pt_eq u]
  rcases (by omega : u 0 = r ∨ u 0 = -r ∨ u 1 = r ∨ u 1 = -r) with h | h | h | h <;> rw [h]
  · exact seg_v _ _ _ _ fun t h1 h2 => hmem _ _ (by omega)
  · exact (seg_v _ _ _ (r : ℤ) fun t h1 h2 => hmem _ _ (by omega)).trans
      (seg_h _ _ _ _ fun t h1 h2 => hmem _ _ (by omega))
  · exact seg_h _ _ _ _ fun t h1 h2 => hmem _ _ (by omega)
  · exact (seg_h _ _ _ (r : ℤ) fun t h1 h2 => hmem _ _ (by omega)).trans
      (seg_v _ _ _ _ fun t h1 h2 => hmem _ _ (by omega))

/-- `Q_m` is connected. -/
theorem cube_connected (m : ℕ) : ZConnected (cube 2 m : Set (Pt 2)) := by
  have hmem : ∀ a b : ℤ, a.natAbs ≤ m → b.natAbs ≤ m → (![a, b] : Pt 2) ∈ (cube 2 m : Set (Pt 2)) := by
    intro a b ha hb
    rw [Finset.mem_coe, mem_cube_iff_supNorm]
    simp [supNorm]
    omega
  refine zconnected_of_hub (p := ![0, 0]) ?_
  intro u hu
  rw [Finset.mem_coe, mem_cube_iff_supNorm] at hu
  simp only [supNorm] at hu
  rw [pt_eq u]
  exact (seg_v _ (u 0) (u 1) 0 fun t h1 h2 => hmem _ _ (by omega) (by omega)).trans
    (seg_h _ 0 (u 0) 0 fun t h1 h2 => hmem _ _ (by omega) (by omega))

/-- The circuit `{z : |z - w|_∞ = r}` is connected. -/
theorem sphere_connected (w : Pt 2) (r : ℕ) : ZConnected {z : Pt 2 | supNorm (z - w) = r} := by
  intro u hu v hv
  have := rtg_add w (sphere0_connected r (u - w) hu (v - w) hv)
  rwa [sub_add_cancel, sub_add_cancel] at this

/-- `|h| ≤ t_n` on `Q_{2n}`. -/
theorem abs_le_tMax (h : Pt 2 → ℝ) (n : ℕ) {x : Pt 2} (hx : x ∈ cube 2 (2 * n)) :
    |h x| ≤ tMax h n := by
  exact le_csSup ((Set.Finite.image _ (Finset.finite_toSet _)).bddAbove)
    (Set.mem_image_of_mem _ (Finset.mem_coe.2 hx))

/-- `t_n` is attained on `Q_{2n}`. -/
theorem tMax_attained (h : Pt 2 → ℝ) (n : ℕ) : ∃ z ∈ cube 2 (2 * n), |h z| = tMax h n := by
  have h0 : (0 : Pt 2) ∈ cube 2 (2 * n) := (mem_cube_iff_supNorm _ _).2 (by simp [supNorm])
  have hmem := Set.Nonempty.csSup_mem (Set.Nonempty.image (fun x => |h x|) ⟨0, Finset.mem_coe.2 h0⟩)
    (Set.Finite.image _ (Finset.finite_toSet (cube 2 (2 * n))))
  obtain ⟨z, hz, hzeq⟩ := hmem
  exact ⟨z, hz, hzeq⟩

/-- No site of `K = Q_n` is adjacent to `A` (`n ≥ 1`). -/
theorem cube_not_adj_big (h : Pt 2 → ℝ) {n : ℕ} (hn : 1 ≤ n) {k a : Pt 2} (hk : k ∈ cube 2 n)
    (hka : ZAdj k a) : a ∉ bigSet h (tMax h n) := by
  have h1 := supNorm_adj_le hka 0
  rw [sub_zero, sub_zero] at h1
  rw [mem_cube_iff_supNorm] at hk
  have ha : a ∈ cube 2 (2 * n) := (mem_cube_iff_supNorm _ _).2 (by omega)
  exact fun hA => absurd (abs_le_tMax h n ha) (not_le.2 hA)

/-- At a site where `h` attains the maximum of `h` over its neighbours, harmonicity forces every
neighbour to have the same value. -/
theorem nbr_eq (c : Pt 2 → Fin 2 → ℝ) (hc : ∀ x j, 0 < c x j) (h : Pt 2 → ℝ) (x : Pt 2)
    (hx : condLap c h x = 0) (t : ℝ) (hxt : h x = t) (hle : ∀ y, ZAdj x y → h y ≤ t) {y : Pt 2}
    (hy : ZAdj x y) : h y = t := by
  have q : ∀ j, c x j * (h (x + unitVec j) - h x) ≤ 0 := fun j =>
    mul_nonpos_of_nonneg_of_nonpos (hc x j).le (by linarith [hle _ ⟨j, Or.inl rfl⟩])
  have q' : ∀ j, c (x - unitVec j) j * (h (x - unitVec j) - h x) ≤ 0 := fun j =>
    mul_nonpos_of_nonneg_of_nonpos (hc _ j).le (by linarith [hle _ ⟨j, Or.inr rfl⟩])
  unfold condLap at hx
  have hall := (Finset.sum_eq_zero_iff_of_nonpos (fun j _ => add_nonpos (q j) (q' j))).1 hx
  obtain ⟨j, rfl | rfl⟩ := hy
  · have := hall j (Finset.mem_univ _)
    have h0 : c x j * (h (x + unitVec j) - h x) = 0 := by linarith [q j, q' j]
    rcases mul_eq_zero.1 h0 with h1 | h1
    · exact absurd h1 (hc x j).ne'
    · linarith
  · have := hall j (Finset.mem_univ _)
    have h0 : c (x - unitVec j) j * (h (x - unitVec j) - h x) = 0 := by linarith [q j, q' j]
    rcases mul_eq_zero.1 h0 with h1 | h1
    · exact absurd h1 (hc _ j).ne'
    · linarith

/-- Strong maximum principle on `Q_m`: if `h ≤ t` on `Q_m` and on the neighbours of `Q_m`, and
`h = t` at a site of `Q_m`, then `h = t` on `Q_m`. -/
theorem max_spread (c : Pt 2 → Fin 2 → ℝ) (hc : ∀ x j, 0 < c x j) (h : Pt 2 → ℝ)
    (hh : CHarmonic c h) (m : ℕ) (t : ℝ)
    (hle : ∀ x, (x ∈ cube 2 m ∨ ∃ y ∈ cube 2 m, ZAdj y x) → h x ≤ t) {z : Pt 2}
    (hz : z ∈ cube 2 m) (hzt : h z = t) : ∀ x ∈ cube 2 m, h x = t := by
  have hcl : ∀ x ∈ cube 2 m, h x = t → ∀ y, ZAdj x y → h y = t := by
    intro x hx hxt y hy
    exact nbr_eq c hc h x (hh x) t hxt (fun y' hy' => hle y' (Or.inr ⟨x, hx, hy'⟩)) hy
  intro x hx
  have hp := cube_connected m z hz x hx
  clear hx
  induction hp with
  | refl => exact hzt
  | tail _ hbc ih => exact hcl _ hbc.1 ih _ hbc.2.2

/-- The minimal arc: a path in `C` from `K` to `A` contains an arc from a site adjacent to `K` to a
site adjacent to `A` whose sites lie in `C ∖ (K ∪ A) ⊆ S`. -/
theorem arc_of_path {C K A S : Set (Pt 2)} (hCS : C \ (K ∪ A) ⊆ S)
    (hKA : ∀ k ∈ K, ∀ a, ZAdj k a → a ∉ A) (hdisj : ∀ k ∈ K, k ∉ A) {k a : Pt 2} (hk : k ∈ K)
    (ha : a ∈ A) (hpath : Relation.ReflTransGen (RA C) k a) :
    ∃ x₀ x₁, x₀ ∈ S ∧ (∃ k' ∈ K, ZAdj x₀ k') ∧ (∃ a' ∈ A, ZAdj x₁ a') ∧
      Relation.ReflTransGen (RA S) x₀ x₁ := by
  have key : ∀ x, Relation.ReflTransGen (RA C) x a →
      (∃ x₀ x₁, x₀ ∈ S ∧ (∃ k' ∈ K, ZAdj x₀ k') ∧ (∃ a' ∈ A, ZAdj x₁ a') ∧
        Relation.ReflTransGen (RA S) x₀ x₁) ∨ x ∈ A ∨
      (x ∉ K ∧ x ∉ A ∧ ∃ x₁, Relation.ReflTransGen (RA S) x x₁ ∧ ∃ a' ∈ A, ZAdj x₁ a') := by
    intro x hx
    induction hx using Relation.ReflTransGen.head_induction_on with
    | refl => exact Or.inr (Or.inl ha)
    | @head x y hxy _ ih =>
      rcases ih with hfin | hyA | ⟨hyK, hyA, x₁, hp, hx₁⟩
      · exact Or.inl hfin
      · by_cases hxA : x ∈ A
        · exact Or.inr (Or.inl hxA)
        · by_cases hxK : x ∈ K
          · exact absurd hyA (hKA x hxK y hxy.2.2)
          · exact Or.inr (Or.inr ⟨hxK, hxA, x, .refl, y, hyA, hxy.2.2⟩)
      · by_cases hxA : x ∈ A
        · exact Or.inr (Or.inl hxA)
        · have hyS : y ∈ S := hCS ⟨hxy.2.1, fun h => h.elim hyK hyA⟩
          by_cases hxK : x ∈ K
          · exact Or.inl ⟨y, x₁, hyS, ⟨x, hxK, zadj_symm hxy.2.2⟩, hx₁, hp⟩
          · have hxS : x ∈ S := hCS ⟨hxy.1, fun h => h.elim hxK hxA⟩
            exact Or.inr (Or.inr ⟨hxK, hxA, x₁, .head ⟨hxS, hyS, hxy.2.2⟩ hp, hx₁⟩)
  rcases key k hpath with hfin | hkA | ⟨hkK, _⟩
  · exact hfin
  · exact absurd hkA (hdisj k hk)
  · exact absurd hk hkK

/-- A radius in the middle third of `D_j`. -/
theorem exists_radius {n : ℕ} (hn : 9 ≤ n) (j : Fin 3) : ∃ r : ℕ,
    (n : ℝ) + (j.val : ℝ) * n / 3 + n / 9 ≤ r ∧ (r : ℝ) ≤ n + (j.val : ℝ) * n / 3 + 2 * n / 9 := by
  have hn' : (9 : ℝ) ≤ n := by exact_mod_cast hn
  have hL : (0 : ℝ) ≤ (n : ℝ) + (j.val : ℝ) * n / 3 + n / 9 := by positivity
  refine ⟨⌈(n : ℝ) + (j.val : ℝ) * n / 3 + n / 9⌉₊, Nat.le_ceil _, ?_⟩
  have := Nat.ceil_lt_add_one hL
  linarith

/-- The middle third lies in the annulus. -/
theorem midThird_subset_annulus {n : ℕ} (hn : 1 ≤ n) (w : Pt 2) (j : Fin 3) :
    midThird w n j ⊆ annulus w n j := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  intro z hz
  exact ⟨by linarith [hz.1], by linarith [hz.2]⟩

/-- The circuit of radius `r ∈ [n + 1, 2n + 1]` about `w` (`|w|_∞ = 2n + 1`) meets `K = Q_n`. -/
theorem sphere_meets_cube {n : ℕ} {w : Pt 2} (hw : supNorm w = 2 * n + 1) {r : ℕ}
    (hr1 : n + 1 ≤ r) (hr2 : r ≤ 2 * n + 1) : ∃ z ∈ cube 2 n, supNorm (z - w) = r := by
  set p : Pt 2 := fun i => max (-(n : ℤ)) (min n (w i)) with hp
  have hw' : (w 0).natAbs ≤ 2 * n + 1 ∧ (w 1).natAbs ≤ 2 * n + 1 := by
    simp only [supNorm] at hw
    omega
  have hpK : p ∈ cube 2 n := by
    rw [mem_cube_iff_supNorm]
    simp only [supNorm, hp]
    omega
  have hpw : supNorm (p - w) ≤ n + 1 := by
    simp only [supNorm, hp, Pi.sub_apply]
    omega
  have h0K : (0 : Pt 2) ∈ cube 2 n := (mem_cube_iff_supNorm _ _).2 (by simp [supNorm])
  have h0w : supNorm (0 - w) = 2 * n + 1 := by
    rw [zero_sub]
    simpa only [supNorm, Pi.neg_apply, Int.natAbs_neg] using hw
  obtain ⟨z, hz, hzr⟩ := ivt_path (fun z => supNorm (z - w)) (fun x y hxy => supNorm_adj_le hxy w)
    (cube_connected n p hpK 0 h0K) hpK r (by omega) (by omega)
  exact ⟨z, hz, hzr⟩

/-- An infinite connected set containing `w` meets every circuit about `w`. -/
theorem sphere_meets_infinite {W : Set (Pt 2)} (hWc : ZConnected W) (hWi : W.Infinite) {w : Pt 2}
    (hw : w ∈ W) (r : ℕ) : ∃ z ∈ W, supNorm (z - w) = r := by
  obtain ⟨z, hzW, hzr⟩ : ∃ z ∈ W, r ≤ supNorm (z - w) := by
    by_contra hno
    push Not at hno
    apply hWi
    refine Set.Finite.subset ((cube 2 r).image (· + w)).finite_toSet ?_
    intro z hz
    rw [Finset.coe_image]
    exact ⟨z - w, (mem_cube_iff_supNorm _ _).2 (hno z hz).le, by simp⟩
  exact ivt_path (fun z => supNorm (z - w)) (fun x y hxy => supNorm_adj_le hxy w)
    (hWc w hw z hzW) hw r (by simp [supNorm]) hzr

/-- The annuli are disjoint. -/
theorem annulus_disjoint (w : Pt 2) (n : ℕ) {i j : Fin 3} (hij : i ≠ j) :
    Disjoint (annulus w n i) (annulus w n j) := by
  rw [Set.disjoint_left]
  intro z hzi hzj
  have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
  have hn0 : (0 : ℝ) ≤ n := by positivity
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have h1 : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast hlt
    have := mul_le_mul_of_nonneg_right h1 hn0
    linarith [hzi.2, hzj.1]
  · have h1 : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast hlt
    have := mul_le_mul_of_nonneg_right h1 hn0
    linarith [hzi.1, hzj.2]

/-- A site of `∂Q_{2n}` has `|w|_∞ = 2n + 1`. -/
theorem supNorm_of_outerBoundary {n : ℕ} {w : Pt 2}
    (hw : w ∈ outerBoundary (cube 2 (2 * n) : Set (Pt 2))) : supNorm w = 2 * n + 1 := by
  obtain ⟨hw1, y, hy, hwy⟩ := hw
  have h1 := supNorm_adj_le (zadj_symm hwy) 0
  have h2 := supNorm_adj_le hwy 0
  rw [sub_zero, sub_zero] at h1 h2
  rw [Finset.mem_coe, mem_cube_iff_supNorm] at hy hw1
  omega

/-- The annulus minus `K ∪ A` is finite: it lies in `Q_{2n}(w)`. -/
theorem connSet_finite (h : Pt 2 → ℝ) (n : ℕ) (w : Pt 2) (j : Fin 3) :
    (connSet h n w j).Finite := by
  have hj2 : (j.val : ℝ) ≤ 2 := by exact_mod_cast (by omega : j.val ≤ 2)
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have hjn : ((j.val : ℝ) + 1) * n ≤ 3 * n := mul_le_mul_of_nonneg_right (by linarith) hn0
  refine Set.Finite.subset ((cube 2 (2 * n)).image (· + w)).finite_toSet ?_
  intro z hz
  have hz2 := hz.1.2
  have hle : supNorm (z - w) ≤ 2 * n := by
    have : (supNorm (z - w) : ℝ) < 2 * n := by linarith
    have : supNorm (z - w) < 2 * n := by exact_mod_cast this
    omega
  rw [Finset.coe_image]
  exact ⟨z - w, (mem_cube_iff_supNorm _ _).2 hle, by simp⟩

end Step1Aux

open Step1Aux StationaryHarmonic.Planarity.LevelSetsAux

/-- Step 1: if `h` is not constant on `Q_{2n}`, then `t_n > 0`, and some site `w ∈ ∂Q_{2n}` lies in
`A = {|h| > t_n}` ("by the maximum principle, some `x ∈ ∂Q_{2n}` lies in `A`"). -/
theorem theorem_1_5_a_step_1_w {Λ : ℝ} (hΛ : 1 ≤ Λ) (c : Pt 2 → Fin 2 → ℝ) (hc : CondBounds Λ c)
    (h : Pt 2 → ℝ) (hh : CHarmonic c h) (n : ℕ) (hnc : ∃ x ∈ cube 2 (2 * n), h x ≠ h 0) :
    0 < tMax h n ∧ ∃ w ∈ outerBoundary (cube 2 (2 * n) : Set (Pt 2)), w ∈ bigSet h (tMax h n) := by
  have hcp := cond_pos hΛ hc
  obtain ⟨x, hx, hx0⟩ := hnc
  have h0 : (0 : Pt 2) ∈ cube 2 (2 * n) := (mem_cube_iff_supNorm _ _).2 (by simp [supNorm])
  have ht : 0 < tMax h n := by
    by_contra hle
    push Not at hle
    have h1 : |h x| = 0 := le_antisymm ((abs_le_tMax h n hx).trans hle) (abs_nonneg _)
    have h2 : |h 0| = 0 := le_antisymm ((abs_le_tMax h n h0).trans hle) (abs_nonneg _)
    rw [abs_eq_zero] at h1 h2
    exact hx0 (h1.trans h2.symm)
  refine ⟨ht, ?_⟩
  by_contra hno
  push Not at hno
  have hle : ∀ y, (y ∈ cube 2 (2 * n) ∨ ∃ y' ∈ cube 2 (2 * n), ZAdj y' y) → |h y| ≤ tMax h n := by
    intro y hy
    by_cases hyc : y ∈ cube 2 (2 * n)
    · exact abs_le_tMax h n hyc
    · obtain ⟨y', hy', hyy'⟩ := hy.resolve_left hyc
      have := hno y ⟨fun hh' => hyc (Finset.mem_coe.1 hh'), y', Finset.mem_coe.2 hy', zadj_symm hyy'⟩
      simpa [bigSet] using this
  obtain ⟨z, hz, hzt⟩ := tMax_attained h n
  rcases (abs_eq ht.le).1 hzt with hp | hm
  · have := max_spread c hcp h hh (2 * n) (tMax h n)
      (fun y hy => (le_abs_self _).trans (hle y hy)) hz hp
    exact hx0 ((this x hx).trans (this 0 h0).symm)
  · have hh' : CHarmonic c (fun y => -h y) := by
      intro y
      have := hh y
      unfold condLap at this ⊢
      rw [← neg_eq_zero, ← this, ← Finset.sum_neg_distrib]
      congr 1
      ext j
      ring
    have := max_spread c hcp (fun y => -h y) hh' (2 * n) (tMax h n)
      (fun y hy => (neg_le_abs _).trans (hle y hy)) hz (by simp [hm])
    exact hx0 (neg_inj.1 ((this x hx).trans (this 0 h0).symm))

/-- Step 1: for `w ∈ ∂Q_{2n}` in `A` and each `j`, the annulus of sites `z` with
`n + jn/3 < |z - w|_∞ < n + (j+1)n/3` contains, in its middle third, an arc from `Q_n` to `A` whose
other sites lie in the annulus minus `Q_n ∪ A`. -/
theorem theorem_1_5_a_step_1_arc {Λ : ℝ} (hΛ : 1 ≤ Λ) (c : Pt 2 → Fin 2 → ℝ) (hc : CondBounds Λ c)
    (h : Pt 2 → ℝ) (hh : CHarmonic c h) (n : ℕ) (hn : 9 ≤ n) (w : Pt 2)
    (hw : w ∈ outerBoundary (cube 2 (2 * n) : Set (Pt 2))) (hwA : w ∈ bigSet h (tMax h n))
    (j : Fin 3) : ∃ x₀ x₁ : Pt 2, Connection h n w j x₀ x₁ := by
  have hcp := cond_pos hΛ hc
  have hw' := supNorm_of_outerBoundary hw
  obtain ⟨r, hr1, hr2⟩ := exists_radius hn j
  have hj2 : (j.val : ℝ) ≤ 2 := by exact_mod_cast (by omega : j.val ≤ 2)
  have hn' : (9 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have hjn : (j.val : ℝ) * n ≤ 2 * n := mul_le_mul_of_nonneg_right hj2 hn0
  have hnr : n + 1 ≤ r := by
    have : (n : ℝ) < r := by
      have : (0 : ℝ) ≤ (j.val : ℝ) * n := by positivity
      linarith
    have : n < r := by exact_mod_cast this
    omega
  have hr2n : r ≤ 2 * n + 1 := by
    have : (r : ℝ) ≤ 2 * n := by linarith
    have : r ≤ 2 * n := by exact_mod_cast this
    omega
  set C : Set (Pt 2) := {z | supNorm (z - w) = r} with hC
  have hCS : C \ ((cube 2 n : Set (Pt 2)) ∪ bigSet h (tMax h n)) ⊆
      connSet h n w j ∩ midThird w n j := by
    intro z hz
    have hzm : z ∈ midThird w n j := by
      have hz1 : supNorm (z - w) = r := hz.1
      exact ⟨by rw [hz1]; exact hr1, by rw [hz1]; exact hr2⟩
    exact ⟨⟨midThird_subset_annulus (by omega) w j hzm, hz.2⟩, hzm⟩
  obtain ⟨k, hk, hkr⟩ := sphere_meets_cube hw' hnr hr2n
  obtain ⟨a, ha, har⟩ : ∃ a ∈ bigSet h (tMax h n), supNorm (a - w) = r := by
    have hinf := comps_infinite c hcp h hh (tMax h n) w
    rcases lt_abs.1 (show tMax h n < |h w| from hwA) with hpos | hneg
    · obtain ⟨z, hz, hzr⟩ := sphere_meets_infinite (zconnected_compOf _ _) (hinf.1 hpos)
        (mem_compOf_self _ w) r
      have : tMax h n < h z := compOf_subset (show w ∈ {y | tMax h n < h y} from hpos) hz
      exact ⟨z, lt_abs.2 (Or.inl this), hzr⟩
    · have hneg' : h w < -tMax h n := by linarith
      obtain ⟨z, hz, hzr⟩ := sphere_meets_infinite (zconnected_compOf _ _) (hinf.2 hneg')
        (mem_compOf_self _ w) r
      have : h z < -tMax h n := compOf_subset (show w ∈ {y | h y < -tMax h n} from hneg') hz
      exact ⟨z, lt_abs.2 (Or.inr (show tMax h n < -h z by linarith)), hzr⟩
  have hpath := sphere_connected w r k hkr a har
  obtain ⟨x₀, x₁, hx₀, hK, hA, hp⟩ := arc_of_path hCS
    (fun k' hk' a' hka => cube_not_adj_big h (by omega) hk' hka)
    (fun k' hk' hA => absurd (abs_le_tMax h n ((mem_cube_iff_supNorm _ _).2
      (by have := (mem_cube_iff_supNorm _ _).1 (Finset.mem_coe.1 hk'); omega))) (not_le.2 hA))
    (Finset.mem_coe.2 hk) ha hpath
  exact ⟨x₀, x₁, hx₀, hK, hA, hp⟩

/-- **Step 1.** Some `w ∈ ∂Q_{2n}` lies in `A`, and, by Lemma 5.1 with `t = t_n` and `B = Q_n`, one
of the three components of the annuli about `w` minus `Q_n ∪ A` that contain the arcs is adjacent
to only one of `A₊` and `A₋`. -/
theorem theorem_1_5_a_step_1 {Λ : ℝ} (hΛ : 1 ≤ Λ) (c : Pt 2 → Fin 2 → ℝ) (hc : CondBounds Λ c)
    (h : Pt 2 → ℝ) (hh : CHarmonic c h) (hplanar : NoTwoSidedTriple h) (n : ℕ) (hn : 9 ≤ n)
    (hnc : ∃ x ∈ cube 2 (2 * n), h x ≠ h 0) : OneSidedConnection h n := by
  obtain ⟨ht, w, hw, hwA⟩ := theorem_1_5_a_step_1_w hΛ c hc h hh n hnc
  choose x₀ x₁ hconn using fun j => theorem_1_5_a_step_1_arc hΛ c hc h hh n hn w hw hwA j
  set t := tMax h n with ht_def
  refine ⟨w, hw, hwA, ?_⟩
  by_contra hcon
  have hx0 : ∀ j, x₀ j ∈ connSet h n w j := fun j => (hconn j).1.1
  have hsub : ∀ j, compOf (connSet h n w j) (x₀ j) ⊆ connSet h n w j :=
    fun j => compOf_subset (hx0 j)
  have key : ∀ j, Adjacent (compOf (connSet h n w j) (x₀ j)) {x | t < h x} ∧
      Adjacent (compOf (connSet h n w j) (x₀ j)) {x | h x < -t} := by
    intro j
    by_contra hboth
    apply hcon
    refine ⟨j, x₀ j, x₁ j, hconn j, ?_⟩
    have hx1 : x₁ j ∈ compOf (connSet h n w j) (x₀ j) :=
      rtg_mono Set.inter_subset_left (hconn j).2.2.2
    obtain ⟨a, ha, hadj⟩ := (hconn j).2.2.1
    have hor : Adjacent (compOf (connSet h n w j) (x₀ j)) (superSet h t) ∨
        Adjacent (compOf (connSet h n w j) (x₀ j)) (subSet h t) := by
      rcases lt_abs.1 (show t < |h a| from ha) with hpos | hneg
      · exact Or.inl ⟨x₁ j, hx1, a, hpos, hadj⟩
      · exact Or.inr ⟨x₁ j, hx1, a, show h a < -t by linarith, hadj⟩
    unfold Xor
    unfold superSet subSet at hor
    tauto
  have hKsub : (cube 2 n : Set (Pt 2)) ⊆ {x | |h x| ≤ t} := by
    intro y hy
    rw [Finset.mem_coe, mem_cube_iff_supNorm] at hy
    exact abs_le_tMax h n ((mem_cube_iff_supNorm _ _).2 (by omega))
  obtain ⟨i, hi⟩ := hplanar t ht (cube 2 n : Set (Pt 2)) (Finset.finite_toSet _) (cube_connected n)
    hKsub (fun j => compOf (connSet h n w j) (x₀ j))
    (by
      intro i j hij
      exact (annulus_disjoint w n hij).mono (fun y hy => (hsub i hy).1) (fun y hy => (hsub j hy).1))
    (by
      intro j
      refine ⟨?_, (connSet_finite h n w j).subset (hsub j), zconnected_compOf _ _, ?_⟩
      · intro y hy
        have hy' := hsub j hy
        exact ⟨show |h y| ≤ t from not_lt.1 fun h' => hy'.2 (Or.inr h'),
          fun hk => hy'.2 (Or.inl hk)⟩
      · obtain ⟨k, hk, hadj⟩ := (hconn j).2.1
        exact ⟨x₀ j, mem_compOf_self _ _, k, hk, hadj⟩)
  exact hi (key i)

end StationaryHarmonic.Elliptic
