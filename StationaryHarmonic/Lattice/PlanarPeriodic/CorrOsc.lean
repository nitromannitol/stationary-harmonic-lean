import StationaryHarmonic.Lattice.PlanarPeriodic.CorrCacc

/-!
# Harmonic coordinates on a periodic graph: maximum principle and oscillation

The maximum principle on finite sets, and the oscillation of a function on a lattice annulus
bounded by the sum of its local gradients over the annulus (four rectangles, L-shaped paths).
-/

noncomputable section

open Finset

namespace StationaryHarmonic.Lattice.PlanarPeriodic.CorrAux

variable {V : Type}

/-- **The maximum principle.** A function harmonic (for positive conductances) at the vertices of a
finite set `D` of a connected graph, with a vertex outside `D`, takes at a vertex adjacent to `D`
outside `D` a value at least its value at any vertex of `D`. -/
theorem max_princ {H : SimpleGraph V} [H.LocallyFinite] (hconn : H.Connected) {c : V → V → ℝ}
    (hc : ∀ x y, H.Adj x y → 0 < c x y) {u : V → ℝ} {D : Finset V}
    (hu : ∀ z ∈ D, ∑ w ∈ H.neighborFinset z, c z w * (u w - u z) = 0) (hout : ∃ v, v ∉ D)
    {x : V} (hx : x ∈ D) : ∃ y, y ∉ D ∧ (∃ z ∈ D, H.Adj z y) ∧ u x ≤ u y := by
  classical
  obtain ⟨x', hx', hmax⟩ := D.exists_max_image u ⟨x, hx⟩
  by_contra hno
  push Not at hno
  -- every neighbour of a maximizer in `D` is a maximizer in `D`
  have hprop : ∀ z ∈ D, u z = u x' → ∀ w, H.Adj z w → w ∈ D ∧ u w = u x' := by
    intro z hz hzm w hw
    have hle : ∀ w ∈ H.neighborFinset z, u w ≤ u z := by
      intro w' hw'
      rw [SimpleGraph.mem_neighborFinset] at hw'
      by_cases hw'D : w' ∈ D
      · rw [hzm]; exact hmax w' hw'D
      · have := hno w' hw'D ⟨z, hz, hw'⟩; rw [hzm]; linarith [hmax x hx]
    have hsum := hu z hz
    have hall : ∀ w ∈ H.neighborFinset z, c z w * (u w - u z) = 0 := by
      have hnp : ∀ w ∈ H.neighborFinset z, c z w * (u w - u z) ≤ 0 := fun w hw' =>
        mul_nonpos_of_nonneg_of_nonpos (hc z w ((SimpleGraph.mem_neighborFinset _ _ _).1 hw')).le
          (by linarith [hle w hw'])
      exact (Finset.sum_eq_zero_iff_of_nonpos hnp).1 hsum
    have hw' := (SimpleGraph.mem_neighborFinset _ _ _).2 hw
    have h1 := hall w hw'
    have h2 : u w = u z := by
      rcases mul_eq_zero.1 h1 with h | h
      · exact absurd h (hc z w hw).ne'
      · linarith
    refine ⟨?_, h2.trans hzm⟩
    by_contra hwD
    have := hno w hwD ⟨z, hz, hw⟩
    rw [h2, hzm] at this
    linarith [hmax x hx]
  -- a walk from `x'` leaving `D`
  obtain ⟨v, hv⟩ := hout
  obtain ⟨p⟩ := hconn.preconnected x' v
  have key : ∀ (a b : V) (q : H.Walk a b), a ∈ D → u a = u x' → b ∈ D := by
    intro a b q
    induction q with
    | nil => exact fun h _ => h
    | cons hab q ih =>
      intro ha hau
      obtain ⟨h1, h2⟩ := hprop _ ha hau _ hab
      exact ih h1 h2
  exact hv (key x' v p hx' rfl)

/-! ### Oscillation on rectangles and annuli of the lattice -/

theorem tele_le (h γ : ℤ → ℝ) (a : ℤ) (n : ℕ)
    (hγ : ∀ t ∈ Finset.Ico a (a + n), |h (t + 1) - h t| ≤ γ t) :
    |h (a + n) - h a| ≤ ∑ t ∈ Finset.Ico a (a + n), γ t := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsub : Finset.Ico a (a + n) ⊆ Finset.Ico a (a + (n + 1 : ℕ)) :=
      Finset.Ico_subset_Ico le_rfl (by push_cast; omega)
    have e : a + ((n + 1 : ℕ) : ℤ) = (a + n) + 1 := by push_cast; ring
    have hins : Finset.Ico a (a + n + 1) = insert (a + n) (Finset.Ico a (a + n)) := by
      ext t; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [e, hins, Finset.sum_insert (by simp)]
    have h1 := ih fun t ht => hγ t (hsub ht)
    have h2 := hγ (a + n) (by rw [Finset.mem_Ico]; push_cast; omega)
    calc |h (a + n + 1) - h a| ≤ |h (a + n + 1) - h (a + n)| + |h (a + n) - h a| := by
          rw [show h (a + n + 1) - h a = (h (a + n + 1) - h (a + n)) + (h (a + n) - h a) by ring]
          exact abs_add_le _ _
      _ ≤ _ := by linarith

theorem tele_abs (h γ : ℤ → ℝ) (a b : ℤ)
    (hγ : ∀ t ∈ Finset.Ico (min a b) (max a b), |h (t + 1) - h t| ≤ γ t) :
    |h b - h a| ≤ ∑ t ∈ Finset.Ico (min a b) (max a b), γ t := by
  rcases le_total a b with hab | hab
  · rw [min_eq_left hab, max_eq_right hab] at hγ ⊢
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, b = a + n := ⟨(b - a).toNat, by omega⟩
    exact tele_le h γ a n hγ
  · rw [min_eq_right hab, max_eq_left hab] at hγ ⊢
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, a = b + n := ⟨(a - b).toNat, by omega⟩
    rw [abs_sub_comm]; exact tele_le h γ b n hγ

/-- The lattice point `(t, s)`. -/
def pt2 (t s : ℤ) : Pt 2 := ![t, s]

@[simp] theorem pt2_zero (t s : ℤ) : pt2 t s 0 = t := rfl
@[simp] theorem pt2_one (t s : ℤ) : pt2 t s 1 = s := rfl

theorem pt2_eta (z : Pt 2) : pt2 (z 0) (z 1) = z := by
  funext i; fin_cases i <;> rfl

theorem pt2_add_e0 (t s : ℤ) : pt2 t s + unitVec 0 = pt2 (t + 1) s := by
  funext i; fin_cases i <;> simp [pt2, unitVec]

theorem pt2_add_e1 (t s : ℤ) : pt2 t s + unitVec 1 = pt2 t (s + 1) := by
  funext i; fin_cases i <;> simp [pt2, unitVec]

theorem pt2_injective : Function.Injective fun p : ℤ × ℤ => pt2 p.1 p.2 := by
  intro p q h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [pt2_zero, pt2_one] at h0 h1
  exact Prod.ext h0 h1

/-- The rectangle `[a₀, b₀] × [a₁, b₁]` of the lattice. -/
def rect (a₀ b₀ a₁ b₁ : ℤ) : Finset (Pt 2) :=
  (Finset.Icc a₀ b₀ ×ˢ Finset.Icc a₁ b₁).image fun p => pt2 p.1 p.2

theorem mem_rect {a₀ b₀ a₁ b₁ : ℤ} {z : Pt 2} :
    z ∈ rect a₀ b₀ a₁ b₁ ↔ (a₀ ≤ z 0 ∧ z 0 ≤ b₀) ∧ (a₁ ≤ z 1 ∧ z 1 ≤ b₁) := by
  simp only [rect, Finset.mem_image, Finset.mem_product, Finset.mem_Icc, Prod.exists]
  constructor
  · rintro ⟨t, s, ⟨h1, h2⟩, rfl⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨z 0, z 1, ⟨h1, h2⟩, pt2_eta z⟩

theorem sum_line_le {g : Pt 2 → ℝ} (hg : ∀ z, 0 ≤ g z) {A : Finset (Pt 2)} (f : ℤ → Pt 2)
    (hf : Function.Injective f) {I : Finset ℤ} (hI : ∀ t ∈ I, f t ∈ A) :
    ∑ t ∈ I, g (f t) ≤ ∑ z ∈ A, g z := by
  classical
  rw [← Finset.sum_image (fun a _ b _ h => hf h)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hz; exact hI t ht) fun z _ _ => hg z

/-- **Oscillation on a rectangle**, along L-shaped paths. -/
theorem rect_osc {H g : Pt 2 → ℝ} (hg : ∀ z, 0 ≤ g z) {a₀ b₀ a₁ b₁ : ℤ}
    (hstep : ∀ z ∈ rect a₀ b₀ a₁ b₁, ∀ i : Fin 2, z + unitVec i ∈ rect a₀ b₀ a₁ b₁ →
      |H (z + unitVec i) - H z| ≤ g z)
    {p q : Pt 2} (hp : p ∈ rect a₀ b₀ a₁ b₁) (hq : q ∈ rect a₀ b₀ a₁ b₁) :
    |H q - H p| ≤ 2 * ∑ z ∈ rect a₀ b₀ a₁ b₁, g z := by
  rw [mem_rect] at hp hq
  set Rc := rect a₀ b₀ a₁ b₁
  have h1 : |H (pt2 (q 0) (p 1)) - H (pt2 (p 0) (p 1))| ≤
      ∑ t ∈ Finset.Ico (min (p 0) (q 0)) (max (p 0) (q 0)), g (pt2 t (p 1)) := by
    refine tele_abs (fun t => H (pt2 t (p 1))) (fun t => g (pt2 t (p 1))) _ _ fun t ht => ?_
    rw [Finset.mem_Ico] at ht
    have hm : pt2 t (p 1) ∈ Rc := by
      rw [mem_rect]; simp only [pt2_zero, pt2_one]
      refine ⟨⟨?_, ?_⟩, hp.2⟩ <;> omega
    have hm' : pt2 t (p 1) + unitVec 0 ∈ Rc := by
      rw [pt2_add_e0, mem_rect]; simp only [pt2_zero, pt2_one]
      refine ⟨⟨?_, ?_⟩, hp.2⟩ <;> omega
    have := hstep _ hm 0 hm'
    rwa [pt2_add_e0] at this
  have h2 : |H (pt2 (q 0) (q 1)) - H (pt2 (q 0) (p 1))| ≤
      ∑ s ∈ Finset.Ico (min (p 1) (q 1)) (max (p 1) (q 1)), g (pt2 (q 0) s) := by
    refine tele_abs (fun s => H (pt2 (q 0) s)) (fun s => g (pt2 (q 0) s)) _ _ fun s hs => ?_
    rw [Finset.mem_Ico] at hs
    have hm : pt2 (q 0) s ∈ Rc := by
      rw [mem_rect]; simp only [pt2_zero, pt2_one]
      refine ⟨hq.1, ?_, ?_⟩ <;> omega
    have hm' : pt2 (q 0) s + unitVec 1 ∈ Rc := by
      rw [pt2_add_e1, mem_rect]; simp only [pt2_zero, pt2_one]
      refine ⟨hq.1, ?_, ?_⟩ <;> omega
    have := hstep _ hm 1 hm'
    rwa [pt2_add_e1] at this
  have i1 : ∑ t ∈ Finset.Ico (min (p 0) (q 0)) (max (p 0) (q 0)), g (pt2 t (p 1)) ≤
      ∑ z ∈ Rc, g z := by
    refine sum_line_le hg (fun t => pt2 t (p 1)) (fun t t' h => by
      simpa using congrFun h 0) fun t ht => ?_
    rw [Finset.mem_Ico] at ht
    rw [mem_rect]; simp only [pt2_zero, pt2_one]
    refine ⟨⟨?_, ?_⟩, hp.2⟩ <;> omega
  have i2 : ∑ s ∈ Finset.Ico (min (p 1) (q 1)) (max (p 1) (q 1)), g (pt2 (q 0) s) ≤
      ∑ z ∈ Rc, g z := by
    refine sum_line_le hg (fun s => pt2 (q 0) s) (fun s s' h => by
      simpa using congrFun h 1) fun s hs => ?_
    rw [Finset.mem_Ico] at hs
    rw [mem_rect]; simp only [pt2_zero, pt2_one]
    refine ⟨hq.1, ?_, ?_⟩ <;> omega
  rw [pt2_eta] at h2
  rw [pt2_eta] at h1
  calc |H q - H p| ≤ |H q - H (pt2 (q 0) (p 1))| + |H (pt2 (q 0) (p 1)) - H p| := by
        rw [show H q - H p = (H q - H (pt2 (q 0) (p 1))) + (H (pt2 (q 0) (p 1)) - H p) by ring]
        exact abs_add_le _ _
    _ ≤ _ := by linarith

open StationaryHarmonic.Homogenization.Correctors (mem_cube_iff_norm)

theorem norm_pt_le {w : Pt 2} {n : ℕ} :
    ‖w‖ ≤ n ↔ (-(n : ℤ) ≤ w 0 ∧ w 0 ≤ n) ∧ (-(n : ℤ) ≤ w 1 ∧ w 1 ≤ n) := by
  rw [← mem_cube_iff_norm]
  simp only [cube, Fintype.mem_piFinset, Finset.mem_Icc, Fin.forall_fin_two]

theorem lt_norm_pt {w : Pt 2} {n : ℕ} :
    (n : ℝ) < ‖w‖ ↔ (w 0 < -(n : ℤ) ∨ (n : ℤ) < w 0) ∨ (w 1 < -(n : ℤ) ∨ (n : ℤ) < w 1) := by
  rw [← not_le, norm_pt_le]; omega

/-- The lattice annulus `j < ‖z - c‖ ≤ J`. -/
def annF (c : Pt 2) (j J : ℕ) : Finset (Pt 2) :=
  ((cube 2 J).filter fun w : Pt 2 => (j : ℝ) < ‖w‖).image fun w => c + w

theorem mem_annF {c z : Pt 2} {j J : ℕ} :
    z ∈ annF c j J ↔ (j : ℝ) < ‖z - c‖ ∧ ‖z - c‖ ≤ J := by
  simp only [annF, Finset.mem_image, Finset.mem_filter, mem_cube_iff_norm]
  constructor
  · rintro ⟨w, ⟨h1, h2⟩, rfl⟩; rw [add_sub_cancel_left]; exact ⟨h2, h1⟩
  · rintro ⟨h1, h2⟩; exact ⟨z - c, ⟨h2, h1⟩, by abel⟩

/-- **Oscillation on a lattice annulus.** -/
theorem ann_osc {H g : Pt 2 → ℝ} (hg : ∀ z, 0 ≤ g z) {c : Pt 2} {j J : ℕ} (hjJ : j < J)
    (hstep : ∀ z ∈ annF c j J, ∀ i : Fin 2, z + unitVec i ∈ annF c j J →
      |H (z + unitVec i) - H z| ≤ g z)
    {p q : Pt 2} (hp : p ∈ annF c j J) (hq : q ∈ annF c j J) :
    |H q - H p| ≤ 8 * ∑ z ∈ annF c j J, g z := by
  set A := annF c j J
  set S := ∑ z ∈ A, g z
  have hS : ∀ {a₀ b₀ a₁ b₁ : ℤ}, rect a₀ b₀ a₁ b₁ ⊆ A →
      ∀ p' ∈ rect a₀ b₀ a₁ b₁, ∀ q' ∈ rect a₀ b₀ a₁ b₁, |H q' - H p'| ≤ 2 * S := by
    intro a₀ b₀ a₁ b₁ hsub p' hp' q' hq'
    refine (rect_osc hg (fun z hz i hz' => hstep z (hsub hz) i (hsub hz')) hp' hq').trans ?_
    gcongr
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ => hg z
  have hmem : ∀ z : Pt 2, z ∈ A ↔ ((z 0 - c 0 < -(j : ℤ) ∨ (j : ℤ) < z 0 - c 0) ∨
      (z 1 - c 1 < -(j : ℤ) ∨ (j : ℤ) < z 1 - c 1)) ∧
      ((-(J : ℤ) ≤ z 0 - c 0 ∧ z 0 - c 0 ≤ J) ∧ (-(J : ℤ) ≤ z 1 - c 1 ∧ z 1 - c 1 ≤ J)) := by
    intro z
    rw [mem_annF, lt_norm_pt, norm_pt_le]; rfl
  set Rr := rect (c 0 + j + 1) (c 0 + J) (c 1 - J) (c 1 + J)
  set Rl := rect (c 0 - J) (c 0 - j - 1) (c 1 - J) (c 1 + J)
  set Rt := rect (c 0 - J) (c 0 + J) (c 1 + j + 1) (c 1 + J)
  set Rb := rect (c 0 - J) (c 0 + J) (c 1 - J) (c 1 - j - 1)
  have hRr : Rr ⊆ A := fun z hz => by rw [mem_rect] at hz; rw [hmem]; omega
  have hRl : Rl ⊆ A := fun z hz => by rw [mem_rect] at hz; rw [hmem]; omega
  have hRt : Rt ⊆ A := fun z hz => by rw [mem_rect] at hz; rw [hmem]; omega
  have hRb : Rb ⊆ A := fun z hz => by rw [mem_rect] at hz; rw [hmem]; omega
  set κ := pt2 (c 0 + J) (c 1 + J)
  have hκr : κ ∈ Rr := by rw [mem_rect]; simp only [κ, pt2_zero, pt2_one]; omega
  have hκt : κ ∈ Rt := by rw [mem_rect]; simp only [κ, pt2_zero, pt2_one]; omega
  have hcorner : ∀ p' ∈ A, |H κ - H p'| ≤ 4 * S := by
    intro p' hp'
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun z _ => hg z
    rw [hmem] at hp'
    rcases hp' with ⟨(h | h) | (h | h), hb⟩
    · -- left strip, then the top-left corner
      set κ' := pt2 (c 0 - J) (c 1 + J)
      have h1 : p' ∈ Rl := by rw [mem_rect]; omega
      have h2 : κ' ∈ Rl := by rw [mem_rect]; simp only [κ', pt2_zero, pt2_one]; omega
      have h3 : κ' ∈ Rt := by rw [mem_rect]; simp only [κ', pt2_zero, pt2_one]; omega
      have e1 := hS hRl p' h1 κ' h2
      have e2 := hS hRt κ' h3 κ hκt
      calc |H κ - H p'| ≤ |H κ - H κ'| + |H κ' - H p'| := by
            rw [show H κ - H p' = (H κ - H κ') + (H κ' - H p') by ring]; exact abs_add_le _ _
        _ ≤ 4 * S := by linarith
    · have h1 : p' ∈ Rr := by rw [mem_rect]; omega
      linarith [hS hRr p' h1 κ hκr]
    · -- bottom strip, then the bottom-right corner
      set κ' := pt2 (c 0 + J) (c 1 - J)
      have h1 : p' ∈ Rb := by rw [mem_rect]; omega
      have h2 : κ' ∈ Rb := by rw [mem_rect]; simp only [κ', pt2_zero, pt2_one]; omega
      have h3 : κ' ∈ Rr := by rw [mem_rect]; simp only [κ', pt2_zero, pt2_one]; omega
      have e1 := hS hRb p' h1 κ' h2
      have e2 := hS hRr κ' h3 κ hκr
      calc |H κ - H p'| ≤ |H κ - H κ'| + |H κ' - H p'| := by
            rw [show H κ - H p' = (H κ - H κ') + (H κ' - H p') by ring]; exact abs_add_le _ _
        _ ≤ 4 * S := by linarith
    · have h1 : p' ∈ Rt := by rw [mem_rect]; omega
      linarith [hS hRt p' h1 κ hκt]
  have e1 := hcorner p hp
  have e2 := hcorner q hq
  calc |H q - H p| ≤ |H κ - H q| + |H κ - H p| := by
        rw [show H q - H p = -(H κ - H q) + (H κ - H p) by ring]
        exact (abs_add_le _ _).trans (by rw [abs_neg])
    _ ≤ 8 * S := by linarith

end StationaryHarmonic.Lattice.PlanarPeriodic.CorrAux
