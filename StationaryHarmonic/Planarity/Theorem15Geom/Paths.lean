import StationaryHarmonic.Planarity.Theorem15Geom.Sides

/-!
# Theorem 1.5, Step 2: horizontal-then-vertical paths and the length bound

Paper, in the numbering of `Planarity/Defs.lean`: proof of Theorem 1.5, Step 2: "Join each marked `x ∈ Q_n`
with `z_x ∈ B_R` to each marked `y ∈ Q_n` with `z_y ∉ B_{2R}` by the path in `Q_n` that first moves
horizontally and then vertically. Each edge of `Q_n` lies on at most `(2n+1)³` of these at least
`cn⁴` paths, since it determines the row of the start or the column of the end. … we get
`cn⁴R ≤ 2(2n+1)³ Σ_{e ⊆ Q_{n+1}} ℓ_e`."

The path from `x` to `y` runs along the row of `x` to the corner `(y₁, x₂)`, then along the column of
`y`. Its edges in the row lie among the horizontal edges of `Q_n` in the row of `x` (`rowSum`), those
in the column among the vertical edges in the column of `y` (`colSum`). Summing over the pairs, a
row is the row of the start of `(2n+1)³` pairs (`sum_rowSum_le`), and likewise for columns.

| Lean | Paper |
| --- | --- |
| `edgesQ n` | the edges `(u, i)`, `u, u + e_i ∈ Q_n` (for `n + 1`: the edges `e ⊆ Q_{n+1}`) |
| `edgeW` | `ℓ` of the two rectangles whose sides replace an edge of `Q_n` |
| `path_bound` | the curve from `z_x` to `z_y` along the path; its length inside `B_{2R}` |
| `sum_rowSum_le`, `sum_colSum_le` | each edge determines the row of the start or the column of the end |
| `sum_edgeW_le` | each rectangle `T_e`, `e ⊆ Q_{n+1}`, arises at most twice |
| `length_sum_bound` | `|In| |Out| R ≤ 2(2n+1)³ Σ_{e ⊆ Q_{n+1}} ℓ_e` |
-/

noncomputable section

open Finset

namespace StationaryHarmonic.Planarity.Theorem15GeomAux

open StationaryHarmonic.Homogenization

/-- The edges `(u, i)` of `Q_n`: `u ∈ Q_n` and `u + e_i ∈ Q_n`. -/
def edgesQ (n : ℕ) : Finset (Pt 2 × Fin 2) :=
  (cube 2 n ×ˢ univ).filter fun f => f.1 + unitVec f.2 ∈ cube 2 n

/-- The weight of the edge `f = (u, i)` of `Q_n`: `ℓ_{u, u+e_i} + ℓ_{u+e_i, u+e_i+e_{3-i}}`. -/
def edgeW (h g : Pt 2 → ℝ) (s R : ℝ) (f : Pt 2 × Fin 2) : ℝ :=
  sideLen h g s R f.1 f.2 + sideLen h g s R (f.1 + unitVec f.2) (oth f.2)

open Classical in
/-- The sum of `edgeW` over the horizontal edges of `Q_n` in the row of `x`. -/
def rowSum (h g : Pt 2 → ℝ) (s R : ℝ) (n : ℕ) (x : Pt 2) : ℝ :=
  ∑ f ∈ (edgesQ n).filter (fun f => f.2 = 0 ∧ f.1 1 = x 1), edgeW h g s R f

open Classical in
/-- The sum of `edgeW` over the vertical edges of `Q_n` in the column of `y`. -/
def colSum (h g : Pt 2 → ℝ) (s R : ℝ) (n : ℕ) (y : Pt 2) : ℝ :=
  ∑ f ∈ (edgesQ n).filter (fun f => f.2 = 1 ∧ f.1 0 = y 0), edgeW h g s R f

/-- Telescoping along a line of `ℤ`: if consecutive values of `F` differ by at most `W ≥ 0` on
`[lo, hi)`, then `|F b - F a| ≤ Σ_{[lo, hi)} W` for `a, b ∈ [lo, hi]`. -/
theorem telescope_abs_le (F W : ℤ → ℝ) {lo hi : ℤ}
    (hF : ∀ k ∈ Ico lo hi, |F (k + 1) - F k| ≤ W k) (hW : ∀ k ∈ Ico lo hi, 0 ≤ W k)
    {a b : ℤ} (ha : a ∈ Icc lo hi) (hb : b ∈ Icc lo hi) :
    |F b - F a| ≤ ∑ k ∈ Ico lo hi, W k := by
  have main : ∀ a b, a ∈ Icc lo hi → b ∈ Icc lo hi → a ≤ b →
      |F b - F a| ≤ ∑ k ∈ Ico lo hi, W k := by
    intro a b ha hb hab
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, b = a + m := ⟨(b - a).toNat, by omega⟩
    have htel : F (a + m) - F a = ∑ i ∈ range m, (F (a + (i + 1 : ℕ)) - F (a + i)) := by
      have := Finset.sum_range_sub (fun i : ℕ => F (a + i)) m
      simp only [Nat.cast_zero, add_zero] at this
      exact this.symm
    have hsub : (range m).image (fun i : ℕ => a + i) ⊆ Ico lo hi := by
      intro k hk
      simp only [mem_image, mem_range] at hk
      obtain ⟨i, hi, rfl⟩ := hk
      simp only [mem_Icc, mem_Ico] at ha hb ⊢
      omega
    rw [htel]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i ∈ range m, |F (a + (i + 1 : ℕ)) - F (a + i)| ≤ ∑ i ∈ range m, W (a + i) := by
          refine sum_le_sum fun i hi => ?_
          have := hF (a + i) (hsub (mem_image_of_mem _ hi))
          simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using this
      _ = ∑ k ∈ (range m).image (fun i : ℕ => a + i), W k := by
          rw [sum_image]
          intro i _ j _ hij
          simpa using hij
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun k hk _ => hW k hk
  rcases le_total a b with hab | hab
  · exact main a b ha hb hab
  · rw [abs_sub_comm]; exact main b a hb ha hab

theorem edgeW_nonneg (h g : Pt 2 → ℝ) (s R : ℝ) (f : Pt 2 × Fin 2) : 0 ≤ edgeW h g s R f :=
  add_nonneg (sideLen_nonneg _ _ _ _ _ _) (sideLen_nonneg _ _ _ _ _ _)

/-- The site `(a, b)` of `ℤ²`. -/
def pt (a b : ℤ) : Pt 2 := ![a, b]

theorem pt_eta (x : Pt 2) : pt (x 0) (x 1) = x := by
  funext i; fin_cases i <;> rfl

theorem pt_apply_zero (a b : ℤ) : pt a b 0 = a := rfl

theorem pt_apply_one (a b : ℤ) : pt a b 1 = b := rfl

theorem pt_add_e₁ (a b : ℤ) : pt a b + unitVec 0 = pt (a + 1) b := by
  funext i; fin_cases i <;> simp [pt, unitVec]

theorem pt_add_e₂ (a b : ℤ) : pt a b + unitVec 1 = pt a (b + 1) := by
  funext i; fin_cases i <;> simp [pt, unitVec]

theorem mem_cube_two {n : ℕ} {x : Pt 2} :
    x ∈ cube 2 n ↔ x 0 ∈ Icc (-(n : ℤ)) n ∧ x 1 ∈ Icc (-(n : ℤ)) n := by
  simp [cube, Fintype.mem_piFinset, Fin.forall_fin_two]

theorem pt_mem_cube {n : ℕ} {a b : ℤ} :
    pt a b ∈ cube 2 n ↔ a ∈ Icc (-(n : ℤ)) n ∧ b ∈ Icc (-(n : ℤ)) n := by
  rw [mem_cube_two]; rfl

theorem row_bound (h g : Pt 2 → ℝ) (s : ℝ) {R : ℝ} (hR : 0 ≤ R) {n : ℕ} {x : Pt 2}
    (hx : x ∈ cube 2 n) {b : ℤ} (hb : b ∈ Icc (-(n : ℤ)) n) :
    |capDist s (2 * R) (zpt h g (pt b (x 1))) - capDist s (2 * R) (zpt h g x)| ≤
      rowSum h g s R n x := by
  classical
  obtain ⟨hx0, hx1⟩ := mem_cube_two.1 hx
  conv_lhs => rw [← pt_eta x]
  refine (telescope_abs_le (fun k => capDist s (2 * R) (zpt h g (pt k (x 1))))
    (fun k => edgeW h g s R (pt k (x 1), 0)) (fun k _ => ?_) (fun k _ => edgeW_nonneg _ _ _ _ _)
    hx0 hb).trans ?_
  · have := edge_bound h g s hR (pt k (x 1)) 0
    simp only [edgeW]; rw [← pt_add_e₁]; exact this
  · rw [← sum_image (g := fun k => (pt k (x 1), (0 : Fin 2))) (fun i _ j _ hij => by
      simpa [pt] using congrFun (congrArg Prod.fst hij) 0)]
    refine sum_le_sum_of_subset_of_nonneg (fun f hf => ?_) fun f _ _ => edgeW_nonneg _ _ _ _ _
    obtain ⟨k, hk, rfl⟩ := mem_image.1 hf
    simp only [mem_Ico] at hk
    simp only [mem_Icc] at hx1
    simp only [edgesQ, mem_filter, mem_product, mem_univ, pt_add_e₁, pt_mem_cube, mem_Icc,
      pt_apply_one, and_true]
    omega

theorem col_bound (h g : Pt 2 → ℝ) (s : ℝ) {R : ℝ} (hR : 0 ≤ R) {n : ℕ} {y : Pt 2}
    (hy : y ∈ cube 2 n) {a : ℤ} (ha : a ∈ Icc (-(n : ℤ)) n) :
    |capDist s (2 * R) (zpt h g y) - capDist s (2 * R) (zpt h g (pt (y 0) a))| ≤
      colSum h g s R n y := by
  classical
  obtain ⟨hy0, hy1⟩ := mem_cube_two.1 hy
  conv_lhs => rw [← pt_eta y]
  refine (telescope_abs_le (fun k => capDist s (2 * R) (zpt h g (pt (y 0) k)))
    (fun k => edgeW h g s R (pt (y 0) k, 1)) (fun k _ => ?_) (fun k _ => edgeW_nonneg _ _ _ _ _)
    ha hy1).trans ?_
  · have := edge_bound h g s hR (pt (y 0) k) 1
    simp only [edgeW]; rw [← pt_add_e₂]; exact this
  · rw [← sum_image (g := fun k => (pt (y 0) k, (1 : Fin 2))) (fun i _ j _ hij => by
      simpa [pt] using congrFun (congrArg Prod.fst hij) 1)]
    refine sum_le_sum_of_subset_of_nonneg (fun f hf => ?_) fun f _ _ => edgeW_nonneg _ _ _ _ _
    obtain ⟨k, hk, rfl⟩ := mem_image.1 hf
    simp only [mem_Ico] at hk
    simp only [mem_Icc] at hy0
    simp only [edgesQ, mem_filter, mem_product, mem_univ, pt_add_e₂, pt_mem_cube, mem_Icc,
      pt_apply_zero, and_true]
    omega

/-- **Paths, length.** The curve from `z_x` to `z_y` along the horizontal-then-vertical path. -/
theorem path_bound (h g : Pt 2 → ℝ) (s : ℝ) {R : ℝ} (hR : 0 ≤ R) {n : ℕ} {x y : Pt 2}
    (hx : x ∈ cube 2 n) (hy : y ∈ cube 2 n) :
    |capDist s (2 * R) (zpt h g y) - capDist s (2 * R) (zpt h g x)| ≤
      rowSum h g s R n x + colSum h g s R n y := by
  have h1 := row_bound h g s hR hx (mem_cube_two.1 hy).1
  have h2 := col_bound h g s hR hy (mem_cube_two.1 hx).2
  exact (abs_sub_le _ _ _).trans (by rw [add_comm]; exact add_le_add h1 h2)

theorem card_filter_row_le (n : ℕ) (r : ℤ) :
    ((cube 2 n).filter (fun x => r = x 1)).card ≤ 2 * n + 1 := by
  have := card_le_card_of_injOn (fun x : Pt 2 => x 0)
    (s := (cube 2 n).filter (fun x => r = x 1)) (t := Icc (-(n : ℤ)) n)
    (fun x hx => (mem_cube_two.1 (mem_filter.1 hx).1).1) (fun x hx x' hx' hxx' => by
      have h1 : r = x 1 := (mem_filter.1 hx).2
      have h2 : r = x' 1 := (mem_filter.1 hx').2
      rw [← pt_eta x, ← pt_eta x', ← h1, ← h2]
      exact congrArg (pt · r) hxx')
  rw [Int.card_Icc] at this
  omega

theorem card_filter_col_le (n : ℕ) (r : ℤ) :
    ((cube 2 n).filter (fun x => r = x 0)).card ≤ 2 * n + 1 := by
  have := card_le_card_of_injOn (fun x : Pt 2 => x 1)
    (s := (cube 2 n).filter (fun x => r = x 0)) (t := Icc (-(n : ℤ)) n)
    (fun x hx => (mem_cube_two.1 (mem_filter.1 hx).1).2) (fun x hx x' hx' hxx' => by
      have h1 : r = x 0 := (mem_filter.1 hx).2
      have h2 : r = x' 0 := (mem_filter.1 hx').2
      rw [← pt_eta x, ← pt_eta x', ← h1, ← h2]
      exact congrArg (pt r ·) hxx')
  rw [Int.card_Icc] at this
  omega

theorem sum_rowSum_le (h g : Pt 2 → ℝ) (s R : ℝ) (n : ℕ) :
    ∑ x ∈ cube 2 n, rowSum h g s R n x ≤
      (2 * n + 1) * ∑ f ∈ (edgesQ n).filter (fun f => f.2 = 0), edgeW h g s R f := by
  classical
  simp only [rowSum, sum_filter]
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun f _ => ?_
  by_cases hf : f.2 = 0
  · simp only [hf, true_and, if_true]
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (edgeW_nonneg _ _ _ _ _)
    exact_mod_cast card_filter_row_le n (f.1 1)
  · simp [hf]

theorem sum_colSum_le (h g : Pt 2 → ℝ) (s R : ℝ) (n : ℕ) :
    ∑ y ∈ cube 2 n, colSum h g s R n y ≤
      (2 * n + 1) * ∑ f ∈ (edgesQ n).filter (fun f => f.2 = 1), edgeW h g s R f := by
  classical
  simp only [colSum, sum_filter]
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun f _ => ?_
  by_cases hf : f.2 = 1
  · simp only [hf, true_and, if_true]
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (edgeW_nonneg _ _ _ _ _)
    exact_mod_cast card_filter_col_le n (f.1 0)
  · simp [hf]

theorem mem_markedIn {h g : Pt 2 → ℝ} {n : ℕ} {B : Set (ℝ × ℝ)} {x : Pt 2} :
    x ∈ markedIn h g n B ↔ x ∈ cube 2 n ∧ IsMarked h x ∧ (h x, g x) ∈ B := by
  unfold markedIn; simp only [mem_filter]

theorem oth_injective : Function.Injective oth := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all [oth]

theorem cube_two_mono {n : ℕ} {v : Pt 2} (hv : v ∈ cube 2 n) : v ∈ cube 2 (n + 1) := by
  rw [mem_cube_two] at hv ⊢
  simp only [mem_Icc] at hv ⊢
  push_cast
  omega

theorem add_unitVec_mem_cube {n : ℕ} {v : Pt 2} (hv : v ∈ cube 2 n) (j : Fin 2) :
    v + unitVec j ∈ cube 2 (n + 1) := by
  rw [mem_cube_two] at hv ⊢
  simp only [mem_Icc, Pi.add_apply] at hv ⊢
  have a0 := unitVec_apply_mem j 0
  have a1 := unitVec_apply_mem j 1
  generalize unitVec j 0 = a at *
  generalize unitVec j 1 = b at *
  generalize v 0 = p at *
  generalize v 1 = q at *
  push_cast
  omega

theorem sum_edgeW_le (h g : Pt 2 → ℝ) (s R : ℝ) (n : ℕ) :
    ∑ f ∈ edgesQ n, edgeW h g s R f ≤ 2 * ∑ e ∈ edgesQ (n + 1), sideLen h g s R e.1 e.2 := by
  classical
  have hsub : edgesQ n ⊆ edgesQ (n + 1) := by
    intro f hf
    simp only [edgesQ, mem_filter, mem_product, mem_univ, and_true] at hf ⊢
    exact ⟨cube_two_mono hf.1, cube_two_mono hf.2⟩
  have hmem : ∀ f ∈ edgesQ n, (f.1 + unitVec f.2, oth f.2) ∈ edgesQ (n + 1) := by
    intro f hf
    simp only [edgesQ, mem_filter, mem_product, mem_univ, and_true] at hf ⊢
    exact ⟨cube_two_mono hf.2, add_unitVec_mem_cube hf.2 _⟩
  have hinj : Set.InjOn (fun f : Pt 2 × Fin 2 => (f.1 + unitVec f.2, oth f.2)) (edgesQ n) := by
    intro f _ f' _ hff'
    simp only [Prod.mk.injEq] at hff'
    have h2 : f.2 = f'.2 := oth_injective hff'.2
    have h1 : f.1 = f'.1 := by rw [h2] at hff'; exact add_right_cancel hff'.1
    exact Prod.ext h1 h2
  simp only [edgeW, sum_add_distrib]
  rw [two_mul]
  refine add_le_add (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sideLen_nonneg _ _ _ _ _ _) ?_
  calc ∑ f ∈ edgesQ n, sideLen h g s R (f.1 + unitVec f.2) (oth f.2)
        = ∑ e ∈ (edgesQ n).image (fun f : Pt 2 × Fin 2 => (f.1 + unitVec f.2, oth f.2)),
            sideLen h g s R e.1 e.2 :=
          (sum_image (f := fun e : Pt 2 × Fin 2 => sideLen h g s R e.1 e.2) hinj).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun e he => by
          obtain ⟨f, hf, rfl⟩ := mem_image.1 he; exact hmem f hf)
        fun _ _ _ => sideLen_nonneg _ _ _ _ _ _

theorem card_cube_two (n : ℕ) : ((cube 2 n).card : ℝ) = (2 * n + 1) ^ 2 := by
  have : (cube 2 n).card = (2 * n + 1) ^ 2 := by
    unfold cube
    simp only [Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    congr 1
    omega
  rw [this]; push_cast; ring

/-- **Length.** `|In| |Out| R ≤ 2(2n+1)³ Σ_{e ⊆ Q_{n+1}} ℓ_e`. -/
theorem length_sum_bound (h g : Pt 2 → ℝ) (s : ℝ) {R : ℝ} (hR : 0 ≤ R) (n : ℕ) :
    ((markedIn h g n (boxB s R)).card : ℝ) * ((markedIn h g n (boxB s (2 * R))ᶜ).card : ℝ) * R ≤
      2 * (2 * n + 1) ^ 3 * ∑ e ∈ edgesQ (n + 1), sideLen h g s R e.1 e.2 := by
  classical
  set In := markedIn h g n (boxB s R)
  set Out := markedIn h g n (boxB s (2 * R))ᶜ
  have hrow0 : ∀ x, 0 ≤ rowSum h g s R n x := fun x => sum_nonneg fun f _ => edgeW_nonneg _ _ _ _ _
  have hcol0 : ∀ y, 0 ≤ colSum h g s R n y := fun y => sum_nonneg fun f _ => edgeW_nonneg _ _ _ _ _
  have hpair : ∀ x ∈ In, ∀ y ∈ Out, R ≤ rowSum h g s R n x + colSum h g s R n y := by
    intro x hx y hy
    rw [mem_markedIn] at hx hy
    have h1 := capDist_le_of_mem (s := s) hx.2.2
    have h2 := capDist_eq_of_not_mem (s := s) hy.2.2
    have h3 := path_bound h g s hR hx.1 hy.1
    simp only [zpt] at h3
    have := le_abs_self (capDist s (2 * R) (h y, g y) - capDist s (2 * R) (h x, g x))
    linarith
  have hsplit : ∀ i : Fin 2, ¬ i = 0 ↔ i = 1 := by decide
  calc (In.card : ℝ) * Out.card * R = ∑ x ∈ In, ∑ y ∈ Out, R := by
        simp only [sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ x ∈ In, ∑ y ∈ Out, (rowSum h g s R n x + colSum h g s R n y) :=
        sum_le_sum fun x hx => sum_le_sum fun y hy => hpair x hx y hy
    _ ≤ ∑ x ∈ cube 2 n, ∑ y ∈ cube 2 n, (rowSum h g s R n x + colSum h g s R n y) := by
        refine (sum_le_sum fun x _ => sum_le_sum_of_subset_of_nonneg
          (fun y hy => (mem_markedIn.1 hy).1) fun y _ _ => add_nonneg (hrow0 x) (hcol0 y)).trans ?_
        exact sum_le_sum_of_subset_of_nonneg (fun x hx => (mem_markedIn.1 hx).1)
          fun x _ _ => sum_nonneg fun y _ => add_nonneg (hrow0 x) (hcol0 y)
    _ = (2 * n + 1) ^ 2 * (∑ x ∈ cube 2 n, rowSum h g s R n x +
          ∑ y ∈ cube 2 n, colSum h g s R n y) := by
        simp only [sum_add_distrib, sum_const, nsmul_eq_mul, card_cube_two, mul_add, mul_sum]
    _ ≤ (2 * n + 1) ^ 2 *
          ((2 * n + 1) * ∑ f ∈ (edgesQ n).filter (fun f => f.2 = 0), edgeW h g s R f +
            (2 * n + 1) * ∑ f ∈ (edgesQ n).filter (fun f => f.2 = 1), edgeW h g s R f) := by
        gcongr
        · exact sum_rowSum_le h g s R n
        · exact sum_colSum_le h g s R n
    _ = (2 * n + 1) ^ 3 * ∑ f ∈ edgesQ n, edgeW h g s R f := by
        rw [← sum_filter_add_sum_filter_not (edgesQ n) (fun f => f.2 = 0),
          filter_congr (p := fun f : Pt 2 × Fin 2 => ¬ f.2 = 0) (q := fun f => f.2 = 1)
            fun f _ => hsplit f.2]
        ring
    _ ≤ (2 * n + 1) ^ 3 * (2 * ∑ e ∈ edgesQ (n + 1), sideLen h g s R e.1 e.2) := by
        gcongr; exact sum_edgeW_le h g s R n
    _ = _ := by ring

end StationaryHarmonic.Planarity.Theorem15GeomAux
