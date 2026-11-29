import StationaryHarmonic.Lattice.PlanarPeriodic.CorrCL

/-!
# Harmonic coordinates on a periodic graph: the Courant–Lebesgue selection

Among the annuli of radii `mT`, `M ≤ m < 2^q M`, weighted by `1/m` (whose total weight is at least
`q/2`), one has a small gradient sum and a vertex where the corrector is small; the maximum
principle on the box inside it then bounds the corrector at its centre.
-/

noncomputable section

open Finset

namespace StationaryHarmonic.Lattice.PlanarPeriodic.CorrAux

variable {V : Type} {G : PeriodicPlaneGraph V}

/-- **Harmonic sums over dyadic ranges.** -/
theorem harm_lower (M : ℕ) (hM : 1 ≤ M) (q : ℕ) :
    (q : ℝ) / 2 ≤ ∑ m ∈ Finset.Ico M (2 ^ q * M), (1 / (m : ℝ)) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hle : M ≤ 2 ^ q * M := Nat.le_mul_of_pos_left M (by positivity)
    have hle' : 2 ^ q * M ≤ 2 ^ (q + 1) * M := by
      exact Nat.mul_le_mul_right M (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [← Finset.sum_Ico_consecutive _ hle hle']
    have hblock : (1 : ℝ) / 2 ≤ ∑ m ∈ Finset.Ico (2 ^ q * M) (2 ^ (q + 1) * M), (1 / (m : ℝ)) := by
      have hcard : (Finset.Ico (2 ^ q * M) (2 ^ (q + 1) * M)).card = 2 ^ q * M := by
        rw [Nat.card_Ico, pow_succ]; ring_nf; omega
      have hpos : (0 : ℝ) < 2 ^ (q + 1) * M := by positivity
      have h := Finset.card_nsmul_le_sum (Finset.Ico (2 ^ q * M) (2 ^ (q + 1) * M))
        (fun m : ℕ => 1 / (m : ℝ)) (1 / ((2 ^ (q + 1) * M : ℕ) : ℝ)) fun m hm => by
          rw [Finset.mem_Ico] at hm
          have hm0 : (0 : ℝ) < m := by
            have : 0 < m := lt_of_lt_of_le (by positivity) hm.1
            exact_mod_cast this
          exact one_div_le_one_div_of_le hm0 (by exact_mod_cast hm.2.le)
      rw [hcard, nsmul_eq_mul] at h
      refine le_trans (le_of_eq ?_) h
      push_cast; field_simp; ring
    push_cast at ih ⊢
    linarith

/-- The annuli of radii `mT`, `T = K + 1`, thickness `K`, are disjoint. -/
theorem annF_disj (c : Pt 2) (K : ℕ) {m m' : ℕ} (h : m ≠ m') :
    Disjoint (annF c (m * (K + 1)) (m * (K + 1) + K)) (annF c (m' * (K + 1)) (m' * (K + 1) + K)) := by
  rw [Finset.disjoint_left]
  intro z hz hz'
  rw [mem_annF] at hz hz'
  set t := ‖z - c‖
  push_cast at hz hz'
  rcases Nat.lt_or_gt_of_ne h with hlt | hlt
  · have : ((m + 1 : ℕ) : ℝ) ≤ m' := by exact_mod_cast hlt
    push_cast at this
    nlinarith
  · have : ((m' + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hlt
    push_cast at this
    nlinarith

open StationaryHarmonic.Homogenization.Correctors (mem_cube_iff_norm) in
/-- **The conclusion from one annulus**: by the maximum principle on the box inside it, the value at
the centre is within the oscillation on the layer of the value at any vertex of the layer. -/
theorem from_annulus {Λ : ℝ} (hΛ : 1 ≤ Λ) {c : V → V → ℝ} (hc : GraphCondBounds G.graph Λ c)
    {u : V → ℝ} (hu : GraphHarmonic G.graph c u) (o : V) {K : ℕ}
    (hK : ∀ x y, G.graph.Adj x y → ‖zc G y - zc G x‖ ≤ K) (x : V) {j : ℕ} (hK1 : 1 ≤ K)
    {y : V} (hy : zc G y ∈ annF (zc G x) j (j + K)) :
    |u x - u y| ≤ 10 * ∑ z ∈ annF (zc G x) j (j + K), gloc G u o z := by
  have hΛ0 : 0 < Λ := by linarith
  set D := vbox G (zc G x) j
  have hcpos : ∀ a b, G.graph.Adj a b → 0 < c a b := fun a b h =>
    lt_of_lt_of_le (inv_pos.2 hΛ0) (hc a b h).2.1
  have hxD : x ∈ D := by rw [mem_vbox, mem_cube_iff_norm, sub_self, norm_zero]; positivity
  have hout : ∃ v, v ∉ D := by
    refine ⟨G.shift (pt2 (j + 1) 0) x, fun h => ?_⟩
    rw [mem_vbox, mem_cube_iff_norm, zc_shift, add_sub_cancel_right] at h
    have : ((j : ℝ) + 1) ≤ ‖pt2 (j + 1) 0‖ := by
      have := norm_le_pi_norm (pt2 ((j : ℤ) + 1) 0) 0
      simp only [pt2_zero, Int.norm_eq_abs] at this
      rw [Int.cast_add, Int.cast_natCast, Int.cast_one, abs_of_pos (by positivity)] at this
      exact_mod_cast this
    linarith
  have hlayer : ∀ y', y' ∉ D → (∃ z ∈ D, G.graph.Adj z y') → zc G y' ∈ annF (zc G x) j (j + K) := by
    rintro y' hy' ⟨z, hz, hzy⟩
    rw [mem_vbox, mem_cube_iff_norm, not_le] at hy'
    rw [mem_vbox, mem_cube_iff_norm] at hz
    rw [mem_annF]
    refine ⟨hy', ?_⟩
    calc ‖zc G y' - zc G x‖ = ‖(zc G y' - zc G z) + (zc G z - zc G x)‖ := by abel_nf
      _ ≤ ‖zc G y' - zc G z‖ + ‖zc G z - zc G x‖ := norm_add_le _ _
      _ ≤ ((j + K : ℕ) : ℝ) := by push_cast; linarith [hK z y' hzy]
  have hharm : ∀ z ∈ D, ∑ w ∈ G.graph.neighborFinset z, c z w * (u w - u z) = 0 :=
    fun z _ => hu z
  obtain ⟨y₂, hy₂, hy₂D, hle₂⟩ := max_princ G.connected hcpos hharm hout hxD
  have hharm' : ∀ z ∈ D, ∑ w ∈ G.graph.neighborFinset z, c z w * ((-u) w - (-u) z) = 0 := by
    intro z hz
    have := hu z
    simp only [Pi.neg_apply]
    rw [← neg_eq_zero, ← Finset.sum_neg_distrib]
    rw [← this]; exact Finset.sum_congr rfl fun w _ => by ring
  obtain ⟨y₁, hy₁, hy₁D, hle₁⟩ := max_princ G.connected hcpos hharm' hout hxD
  simp only [Pi.neg_apply, neg_le_neg_iff] at hle₁
  have hjK : j < j + K := by omega
  have e₂ := layer_osc u o hjK hy (hlayer y₂ hy₂ hy₂D)
  have e₁ := layer_osc u o hjK hy (hlayer y₁ hy₁ hy₁D)
  rw [abs_le] at e₁ e₂ ⊢
  constructor <;> linarith [e₁.1, e₁.2, e₂.1, e₂.2]

/-- A weighted average below the total weight forces a small term. -/
theorem sel_exists {I : Finset ℕ} (hI0 : ∀ m ∈ I, 0 < m) {X Y : ℕ → ℝ} {P₁ P₂ : ℝ}
    (hX : ∑ m ∈ I, X m / m ≤ P₁) (hY : ∑ m ∈ I, Y m / m ≤ P₂)
    (hsum : P₁ + P₂ < ∑ m ∈ I, 1 / (m : ℝ)) : ∃ m ∈ I, X m + Y m < 1 := by
  by_contra h
  push Not at h
  have : ∑ m ∈ I, 1 / (m : ℝ) ≤ ∑ m ∈ I, (X m / m + Y m / m) := by
    refine Finset.sum_le_sum fun m hm => ?_
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hI0 m hm
    rw [← add_div]; exact div_le_div_of_nonneg_right (h m hm) hm0.le
  rw [Finset.sum_add_distrib] at this
  linarith

/-- The positions are bi-Lipschitz in the lattice coordinate, up to a constant. -/
theorem pos_diff (G : PeriodicPlaneGraph V) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ x y : V, ‖G.pos x - G.pos y‖ ≤ C₁ * ‖zc G x - zc G y‖ + C₂ := by
  obtain ⟨Cb, hCb0, hCb⟩ := pos_bound G
  obtain ⟨Cper, hCper0, hCper⟩ := period_bounds G
  refine ⟨Cper, 2 * Cb, hCper0.le, by positivity, fun x y => ?_⟩
  have e : G.pos x - G.pos y = (G.pos x - G.period (fun i => (zc G x i : ℝ))) -
      (G.pos y - G.period (fun i => (zc G y i : ℝ))) +
      G.period (fun i => ((zc G x - zc G y) i : ℝ)) := by
    have : (fun i => ((zc G x - zc G y) i : ℝ)) =
        (fun i => (zc G x i : ℝ)) - (fun i => (zc G y i : ℝ)) := by
      funext i; simp
    rw [this, map_sub]; abel
  rw [e]
  calc _ ≤ ‖G.pos x - G.period (fun i => (zc G x i : ℝ))‖ +
        ‖G.pos y - G.period (fun i => (zc G y i : ℝ))‖ +
        ‖G.period (fun i => ((zc G x - zc G y) i : ℝ))‖ :=
        (norm_add_le _ _).trans (by gcongr; exact norm_sub_le _ _)
    _ ≤ Cb + Cb + Cper * ‖zc G x - zc G y‖ := by
        gcongr
        · exact hCb x
        · exact hCb y
        · rw [← norm_cast_pt]; exact (hCper _).1
    _ = _ := by ring

theorem card_annF_le (c : Pt 2) {j K : ℕ} (hj : 1 ≤ j) :
    ((annF c j (j + K)).card : ℝ) ≤ 4 * K * (K + 3) * j := by
  rw [card_annF]; push_cast
  have : (1 : ℝ) ≤ j := by exact_mod_cast hj
  nlinarith [sq_nonneg (K : ℝ)]

theorem card_annF_ge (c : Pt 2) {j K : ℕ} (hK : 1 ≤ K) :
    8 * (j : ℝ) ≤ (annF c j (j + K)).card := by
  rw [card_annF]; push_cast
  have : (1 : ℝ) ≤ K := by exact_mod_cast hK
  nlinarith

open StationaryHarmonic.Homogenization.Correctors (mem_cube_iff_norm) in
/-- The weighted gradient sums over the annuli (the Courant–Lebesgue bound). -/
theorem B1_bound (u : V → ℝ) (o : V) (K : ℕ) (cc : Pt 2) {M₁ M₂ n : ℕ} (hM₁ : 1 ≤ M₁)
    {θ Ē : ℝ} (hθ : 0 < θ) (hn : (0 : ℝ) < n)
    (hsub : vbox G cc (M₂ * (K + 1) + K + Lext G o) ⊆ vbox G 0 (2 * n))
    (hEn : ∑ x ∈ vbox G 0 (2 * n), ∑ y ∈ G.graph.neighborFinset x, (u y - u x) ^ 2 ≤
      Ē * (n : ℝ) ^ 2) :
    ∑ m ∈ Finset.Ico M₁ M₂, ((∑ z ∈ annF cc (m * (K + 1)) (m * (K + 1) + K), gloc G u o z) ^ 2 /
        (θ ^ 2 * n ^ 2)) / m ≤
      4 * K * (K + 3) * (K + 1) * (2 * (2 + ((R₀ G).card : ℝ)) * Lmax G o) * Lmax G o * Ē /
        θ ^ 2 := by
  set T := K + 1
  set A : ℕ → Finset (Pt 2) := fun m => annF cc (m * T) (m * T + K)
  set P := 2 * (2 + ((R₀ G).card : ℝ)) * Lmax G o
  have hP : 0 ≤ P := by have := Lmax_nonneg (G := G) o; positivity
  have hL := Lmax_nonneg (G := G) o
  set Ca : ℝ := 4 * K * (K + 3)
  have hI0 : ∀ m ∈ Finset.Ico M₁ M₂, 0 < m := fun m hm => by rw [Finset.mem_Ico] at hm; omega
  have hdisj : ((Finset.Ico M₁ M₂ : Finset ℕ) : Set ℕ).PairwiseDisjoint A :=
    fun m _ m' _ h => annF_disj cc K h
  have hs : ∀ m ∈ Finset.Ico M₁ M₂, ((∑ z ∈ A m, gloc G u o z) ^ 2 / (θ ^ 2 * n ^ 2)) / m ≤
      Ca * T * P / (θ ^ 2 * n ^ 2) * ∑ z ∈ A m, eloc G u o z := by
    intro m hm
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hI0 m hm
    have hmT : 1 ≤ m * T := Nat.one_le_iff_ne_zero.2 (by have := hI0 m hm; positivity)
    have hc1 := sq_sum_le_card_mul_sum_sq (s := A m) (f := gloc G u o)
    have hc2 : ∑ z ∈ A m, gloc G u o z ^ 2 ≤ P * ∑ z ∈ A m, eloc G u o z := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun z _ => gloc_sq_le u o z
    have hc3 := card_annF_le cc (K := K) hmT
    push_cast at hc3
    have hE0 : 0 ≤ ∑ z ∈ A m, eloc G u o z := Finset.sum_nonneg fun z _ => eloc_nonneg u o z
    have hG0 : 0 ≤ ∑ z ∈ A m, gloc G u o z ^ 2 := Finset.sum_nonneg fun z _ => sq_nonneg _
    have key : (∑ z ∈ A m, gloc G u o z) ^ 2 ≤ Ca * (m * T) * (P * ∑ z ∈ A m, eloc G u o z) :=
      hc1.trans (mul_le_mul (by simpa [Ca, T, mul_assoc] using hc3) hc2 hG0 (by positivity))
    rw [div_div, div_le_iff₀ (by positivity)]
    calc (∑ z ∈ A m, gloc G u o z) ^ 2 ≤ Ca * (m * T) * (P * ∑ z ∈ A m, eloc G u o z) := key
      _ = Ca * T * P / (θ ^ 2 * n ^ 2) * (∑ z ∈ A m, eloc G u o z) * (θ ^ 2 * n ^ 2 * m) := by
        field_simp
  refine (Finset.sum_le_sum hs).trans ?_
  rw [← Finset.mul_sum, ← Finset.sum_biUnion hdisj]
  have hbox := eloc_sum_le (G := G) u o (B := (Finset.Ico M₁ M₂).biUnion A) (c := cc)
    (R := M₂ * T + K) fun z hz => by
      obtain ⟨m, hm, hzm⟩ := Finset.mem_biUnion.1 hz
      rw [Finset.mem_Ico] at hm
      refine (mem_annF.1 hzm).2.trans ?_
      push_cast
      have : (m : ℝ) ≤ M₂ := by exact_mod_cast hm.2.le
      nlinarith
  have hEsub : ∑ y ∈ vbox G cc (M₂ * T + K + Lext G o), ∑ w ∈ G.graph.neighborFinset y,
      (u w - u y) ^ 2 ≤ ∑ y ∈ vbox G 0 (2 * n), ∑ w ∈ G.graph.neighborFinset y, (u w - u y) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun y _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc Ca * T * P / (θ ^ 2 * n ^ 2) * ∑ z ∈ (Finset.Ico M₁ M₂).biUnion A, eloc G u o z
      ≤ Ca * T * P / (θ ^ 2 * n ^ 2) * (Lmax G o * (Ē * n ^ 2)) := by
        gcongr
        exact hbox.trans (mul_le_mul_of_nonneg_left (hEsub.trans hEn) hL)
    _ = _ := by simp only [Ca, T, P]; push_cast; field_simp

/-- The weighted mean squares of the corrector over the annuli. -/
theorem B2_bound {K : ℕ} (hK1 : 1 ≤ K) (cc : Pt 2) {M₁ M₂ n : ℕ} (hM₁ : 1 ≤ M₁) {Yv : Pt 2 → ℝ}
    (hY0 : ∀ z, 0 ≤ Yv z) {η B : ℝ} (hη : 0 < η) (hn : (0 : ℝ) < n)
    (hcube : ∀ m ∈ Finset.Ico M₁ M₂, ∀ z ∈ annF cc (m * (K + 1)) (m * (K + 1) + K),
      z ∈ cube 2 (2 * n))
    (hrn : ∑ z ∈ cube 2 (2 * n), Yv z ≤ B) :
    ∑ m ∈ Finset.Ico M₁ M₂, ((∑ z ∈ annF cc (m * (K + 1)) (m * (K + 1) + K), Yv z) /
      ((annF cc (m * (K + 1)) (m * (K + 1) + K)).card * η ^ 2 * n ^ 2)) / m ≤
      B / (8 * (K + 1) * M₁ ^ 2 * η ^ 2 * n ^ 2) := by
  set T := K + 1
  set A : ℕ → Finset (Pt 2) := fun m => annF cc (m * T) (m * T + K)
  have hI0 : ∀ m ∈ Finset.Ico M₁ M₂, 0 < m := fun m hm => by rw [Finset.mem_Ico] at hm; omega
  have hdisj : ((Finset.Ico M₁ M₂ : Finset ℕ) : Set ℕ).PairwiseDisjoint A :=
    fun m _ m' _ h => annF_disj cc K h
  have hTpos : (0 : ℝ) < T := by positivity
  have hM₁0 : (0 : ℝ) < M₁ := by exact_mod_cast hM₁
  have hs : ∀ m ∈ Finset.Ico M₁ M₂, ((∑ z ∈ A m, Yv z) / ((A m).card * η ^ 2 * n ^ 2)) / m ≤
      (∑ z ∈ A m, Yv z) / (8 * T * M₁ ^ 2 * η ^ 2 * n ^ 2) := by
    intro m hm
    have hm1 : (M₁ : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Ico.1 hm).1
    have hcard := card_annF_ge cc (j := m * T) hK1
    push_cast at hcard
    have hS : 0 ≤ ∑ z ∈ A m, Yv z := Finset.sum_nonneg fun z _ => hY0 z
    rw [div_div]
    refine div_le_div_of_nonneg_left hS (by positivity) ?_
    have hmm : (M₁ : ℝ) ^ 2 ≤ m * m := by
      rw [sq]; exact mul_le_mul hm1 hm1 (Nat.cast_nonneg _) (by linarith)
    calc 8 * (T : ℝ) * M₁ ^ 2 * η ^ 2 * n ^ 2 = (8 * T * η ^ 2 * n ^ 2) * M₁ ^ 2 := by ring
      _ ≤ (8 * T * η ^ 2 * n ^ 2) * (m * m) := mul_le_mul_of_nonneg_left hmm (by positivity)
      _ = (8 * (m * T)) * (m * η ^ 2 * n ^ 2) := by ring
      _ ≤ (A m).card * (m * η ^ 2 * n ^ 2) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (A m).card * η ^ 2 * n ^ 2 * m := by ring
  refine (Finset.sum_le_sum hs).trans ?_
  rw [← Finset.sum_div, ← Finset.sum_biUnion hdisj]
  have hsub : (Finset.Ico M₁ M₂).biUnion A ⊆ cube 2 (2 * n) := by
    intro z hz
    obtain ⟨m, hm, hzm⟩ := Finset.mem_biUnion.1 hz
    exact hcube m hm z hzm
  have hsum := (Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ => hY0 z).trans hrn
  simp only [T]; push_cast
  exact div_le_div_of_nonneg_right hsum (by positivity)

/-- The final estimate at a vertex, from one annulus and one vertex of it. -/
theorem sup_final {Λ : ℝ} (hΛ : 1 ≤ Λ) {c : V → V → ℝ} (hc : GraphCondBounds G.graph Λ c)
    {u : V → ℝ} (hu : GraphHarmonic G.graph c u) (o : V) (k : Fin 2) {K : ℕ} (hK1 : 1 ≤ K)
    (hK : ∀ x y, G.graph.Adj x y → ‖zc G y - zc G x‖ ≤ K) {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁)
    (hpos : ∀ x y, ‖G.pos x - G.pos y‖ ≤ C₁ * ‖zc G x - zc G y‖ + C₂) (x : V) {j : ℕ}
    {z : Pt 2} (hz : z ∈ annF (zc G x) j (j + K)) :
    |(u x - G.pos x k) - (u (rep G o) - G.pos (rep G o) k)| ≤
      10 * ∑ w ∈ annF (zc G x) j (j + K), gloc G u o w + (C₁ * ((j : ℝ) + K) + C₂) +
        |u (G.shift z (rep G o)) - G.pos (G.shift z (rep G o)) k -
          (u (rep G o) - G.pos (rep G o) k)| := by
  set y := G.shift z (rep G o)
  have hzy : zc G y = z := by simp only [y]; rw [zc_shift, zc_rep, add_zero]
  have hfa := from_annulus hΛ hc hu o hK x hK1 (y := y) (by rw [hzy]; exact hz)
  have hzc : ‖zc G x - zc G y‖ ≤ (j : ℝ) + K := by
    rw [hzy, norm_sub_rev]
    have := (mem_annF.1 hz).2; push_cast at this; exact this
  have hpk : |G.pos x k - G.pos y k| ≤ ‖G.pos x - G.pos y‖ := by
    have := norm_le_pi_norm (G.pos x - G.pos y) k
    rwa [Real.norm_eq_abs, Pi.sub_apply] at this
  calc |(u x - G.pos x k) - (u (rep G o) - G.pos (rep G o) k)|
      ≤ |u x - u y| + |G.pos x k - G.pos y k| +
          |u y - G.pos y k - (u (rep G o) - G.pos (rep G o) k)| := by
        rw [show (u x - G.pos x k) - (u (rep G o) - G.pos (rep G o) k) = (u x - u y) -
          (G.pos x k - G.pos y k) + (u y - G.pos y k - (u (rep G o) - G.pos (rep G o) k)) by ring]
        exact (abs_add_le _ _).trans (by gcongr; exact abs_sub _ _)
    _ ≤ _ := by
        gcongr
        exact hpk.trans ((hpos x y).trans (by gcongr))

set_option maxHeartbeats 400000 in
open Filter in
open StationaryHarmonic.Homogenization.Correctors (mem_cube_iff_norm) in
/-- **The sup bound** (deterministic): with energy `O(n²)` on the boxes and the corrector small in
mean square along the orbit of `rep o`, the corrector is `o(n)` on the boxes. -/
theorem sup_main {Λ : ℝ} (hΛ : 1 ≤ Λ) {c : V → V → ℝ} (hc : GraphCondBounds G.graph Λ c)
    {u : V → ℝ} (hu : GraphHarmonic G.graph c u) (o : V) (k : Fin 2) {Ē : ℝ} (hĒ : 0 ≤ Ē)
    (hE : ∀ᶠ n : ℕ in atTop, ∑ x ∈ vbox G 0 (2 * n), ∑ y ∈ G.graph.neighborFinset x,
      (u y - u x) ^ 2 ≤ Ē * (n : ℝ) ^ 2)
    (hrms : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∑ z ∈ cube 2 (2 * n),
      (u (G.shift z (rep G o)) - G.pos (G.shift z (rep G o)) k -
        (u (rep G o) - G.pos (rep G o) k)) ^ 2 ≤ ε * (n : ℝ) ^ 4) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ x : V, ‖zc G x‖ ≤ n →
      |(u x - G.pos x k) - (u (rep G o) - G.pos (rep G o) k)| ≤ ε * n := by
  intro ε hε
  obtain ⟨K₀, hK₀⟩ := bounded_jump G
  set K := K₀ + 1 with hKdef
  have hK1 : 1 ≤ K := by omega
  have hK : ∀ x y, G.graph.Adj x y → ‖zc G y - zc G x‖ ≤ K := fun x y h =>
    (hK₀ x y h).trans (by rw [hKdef]; push_cast; linarith)
  set T := K + 1 with hTdef
  obtain ⟨C₁, C₂, hC₁, hC₂, hpos⟩ := pos_diff G
  set P := 2 * (2 + ((R₀ G).card : ℝ)) * Lmax G o
  have hP : 0 ≤ P := by have := Lmax_nonneg (G := G) o; positivity
  set L := Lmax G o
  have hL : 0 ≤ L := Lmax_nonneg o
  set Lx := Lext G o
  set Ca : ℝ := 4 * K * (K + 3)
  set θ := ε / 40
  set η := ε / 4
  set δ := min (1 / 2 : ℝ) (ε / (4 * (C₁ + 1)))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  set P₁ := Ca * T * P * L * Ē / θ ^ 2
  have hP₁ : 0 ≤ P₁ := by positivity
  set q := ⌈2 * P₁⌉₊ + 2
  set η₀ := δ ^ 2 * η ^ 2 / (T * 4 ^ q)
  have hη₀ : 0 < η₀ := by positivity
  set N₀ := ⌈4 * T * 2 ^ q / δ + 2 * (K + Lx + 1) + 4 * (C₁ * K + C₂) / ε⌉₊ + 1
  filter_upwards [hE, hrms η₀ hη₀, eventually_ge_atTop N₀] with n hEn hrn hn
  intro x hx
  set cc := zc G x
  have hTpos : (0 : ℝ) < T := by positivity
  have hq : (0 : ℝ) < 2 ^ q := by positivity
  have hnN : (N₀ : ℝ) ≤ n := by exact_mod_cast hn
  have hN₀ : 4 * T * 2 ^ q / δ + 2 * (K + Lx + 1) + 4 * (C₁ * K + C₂) / ε < N₀ := by
    have := Nat.le_ceil (4 * T * 2 ^ q / δ + 2 * (K + Lx + 1) + 4 * (C₁ * K + C₂) / ε)
    simp only [N₀]; push_cast; linarith
  have h1 : 0 ≤ 2 * ((K : ℝ) + Lx + 1) := by positivity
  have h2 : 0 ≤ 4 * (C₁ * K + C₂) / ε := by positivity
  have h3 : 0 ≤ 4 * T * 2 ^ q / δ := by positivity
  have hnpos : (0 : ℝ) < n := by linarith
  -- the radii
  set M₁ := ⌊δ * n / (T * 2 ^ q)⌋₊
  set M₂ := 2 ^ q * M₁
  have hbig : 4 ≤ δ * n / (T * 2 ^ q) := by
    rw [le_div_iff₀ (by positivity)]
    have : 4 * T * 2 ^ q / δ ≤ n := by linarith
    rw [div_le_iff₀ hδ] at this; linarith
  have hM₁a : δ * n / (T * 2 ^ q) - 1 < M₁ := Nat.sub_one_lt_floor _
  have hM₁b : (M₁ : ℝ) ≤ δ * n / (T * 2 ^ q) := Nat.floor_le (by positivity)
  have hM₁1 : 1 ≤ M₁ := by
    have : (1 : ℝ) < M₁ := by linarith
    exact_mod_cast this.le
  have hM₁c : δ * n / (2 * (T * 2 ^ q)) ≤ M₁ := by
    have : δ * n / (2 * (T * 2 ^ q)) = (δ * n / (T * 2 ^ q)) / 2 := by ring
    rw [this]; linarith
  have hM₂T : (M₂ : ℝ) * T ≤ δ * n := by
    simp only [M₂]; push_cast
    calc (2 : ℝ) ^ q * M₁ * T ≤ 2 ^ q * (δ * n / (T * 2 ^ q)) * T := by gcongr
      _ = δ * n := by field_simp
  have hδn : δ * n ≤ n / 2 := by
    have : δ ≤ 1 / 2 := min_le_left _ _
    nlinarith
  have hKL : (K : ℝ) + Lx + 1 ≤ n / 2 := by linarith
  -- the annuli
  set A : ℕ → Finset (Pt 2) := fun m => annF cc (m * T) (m * T + K)
  set I := Finset.Ico M₁ M₂
  have hI0 : ∀ m ∈ I, 0 < m := fun m hm => by
    rw [Finset.mem_Ico] at hm; omega
  have hAz : ∀ m ∈ I, ∀ z ∈ A m, ‖z - cc‖ ≤ ((M₂ * T + K : ℕ) : ℝ) := by
    intro m hm z hz
    rw [Finset.mem_Ico] at hm
    have := (mem_annF.1 hz).2
    refine this.trans ?_
    push_cast
    have : (m : ℝ) ≤ M₂ := by exact_mod_cast hm.2.le
    nlinarith
  have hdisj : (I : Set ℕ).PairwiseDisjoint A := fun m _ m' _ h => annF_disj cc K h
  set s : ℕ → ℝ := fun m => ∑ z ∈ A m, gloc G u o z
  set Yv : Pt 2 → ℝ := fun z => (u (G.shift z (rep G o)) - G.pos (G.shift z (rep G o)) k -
    (u (rep G o) - G.pos (rep G o) k)) ^ 2
  have hB1 : ∑ m ∈ I, (s m ^ 2 / (θ ^ 2 * n ^ 2)) / m ≤ P₁ := by
    have hsub : vbox G cc (M₂ * (K + 1) + K + Lext G o) ⊆ vbox G 0 (2 * n) := by
      intro y hy
      rw [mem_vbox, mem_cube_iff_norm] at hy ⊢
      rw [sub_zero]
      calc ‖zc G y‖ = ‖(zc G y - cc) + cc‖ := by abel_nf
        _ ≤ ‖zc G y - cc‖ + ‖cc‖ := norm_add_le _ _
        _ ≤ ((M₂ * (K + 1) + K + Lext G o : ℕ) : ℝ) + n := by gcongr
        _ ≤ ((2 * n : ℕ) : ℝ) := by push_cast; push_cast [T] at hM₂T; linarith
    refine (B1_bound u o K cc hM₁1 (by positivity) hnpos hsub hEn).trans (le_of_eq ?_)
    have hT' : ((K : ℝ) + 1) = (T : ℝ) := by simp only [T]; push_cast; ring
    rw [hT']
  have hB2 : ∑ m ∈ I, ((∑ z ∈ A m, Yv z) / ((A m).card * η ^ 2 * n ^ 2)) / m ≤ 1 / 2 := by
    have hη : 0 < η := by positivity
    have hcube : ∀ m ∈ I, ∀ z ∈ A m, z ∈ cube 2 (2 * n) := by
      intro m hm z hzm
      rw [mem_cube_iff_norm]
      calc ‖z‖ = ‖(z - cc) + cc‖ := by abel_nf
        _ ≤ ‖z - cc‖ + ‖cc‖ := norm_add_le _ _
        _ ≤ ((M₂ * T + K : ℕ) : ℝ) + n := by gcongr; exact hAz m hm z hzm
        _ ≤ ((2 * n : ℕ) : ℝ) := by push_cast; linarith
    refine (B2_bound hK1 cc hM₁1 (fun z => sq_nonneg _) hη hnpos hcube hrn).trans ?_
    have hM₁sq : δ ^ 2 * n ^ 2 / (4 * T ^ 2 * 4 ^ q) ≤ (M₁ : ℝ) ^ 2 := by
      have h4 : (4 : ℝ) ^ q = (2 ^ q) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [h4]
      have := pow_le_pow_left₀ (by positivity) hM₁c 2
      calc δ ^ 2 * n ^ 2 / (4 * T ^ 2 * (2 ^ q) ^ 2) = (δ * n / (2 * (T * 2 ^ q))) ^ 2 := by
            field_simp; ring
        _ ≤ _ := this
    have hT' : ((K : ℝ) + 1) = (T : ℝ) := by simp only [T]; push_cast; ring
    rw [div_le_iff₀ (by positivity), hT']
    calc η₀ * n ^ 4 = 1 / 2 * (8 * T * (δ ^ 2 * n ^ 2 / (4 * T ^ 2 * 4 ^ q)) * η ^ 2 * n ^ 2) := by
          simp only [η₀]; field_simp; ring
      _ ≤ 1 / 2 * (8 * T * M₁ ^ 2 * η ^ 2 * n ^ 2) := by gcongr
  have hB3 : P₁ + 1 / 2 < ∑ m ∈ I, 1 / (m : ℝ) := by
    have h : (q : ℝ) / 2 ≤ ∑ m ∈ I, 1 / (m : ℝ) := harm_lower M₁ hM₁1 q
    have hq2 : 2 * P₁ + 2 ≤ (q : ℝ) := by
      have := Nat.le_ceil (2 * P₁)
      have e : (q : ℝ) = (⌈2 * P₁⌉₊ : ℝ) + 2 := by simp only [q]; push_cast; ring
      rw [e]; linarith
    exact lt_of_lt_of_le (by linarith) h
  obtain ⟨m, hmI, hm⟩ := sel_exists hI0 hB1 hB2 hB3
  have hθ : 0 < θ := by positivity
  have hη : 0 < η := by positivity
  have hm0 : 0 < m := hI0 m hmI
  have hmT1 : 1 ≤ m * T := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hcard := card_annF_ge cc (j := m * T) hK1
  have hcard0 : (0 : ℝ) < (A m).card := by
    have : (1 : ℝ) ≤ ((m * T : ℕ) : ℝ) := by exact_mod_cast hmT1
    linarith
  have hX0 : 0 ≤ s m ^ 2 / (θ ^ 2 * n ^ 2) := by positivity
  have hY0 : 0 ≤ (∑ z ∈ A m, Yv z) / ((A m).card * η ^ 2 * n ^ 2) :=
    div_nonneg (Finset.sum_nonneg fun z _ => sq_nonneg _) (by positivity)
  have hXm : s m ^ 2 / (θ ^ 2 * n ^ 2) < 1 := by linarith
  have hYm : (∑ z ∈ A m, Yv z) / ((A m).card * η ^ 2 * n ^ 2) < 1 := by linarith
  -- a small gradient sum
  have hs0 : 0 ≤ s m := Finset.sum_nonneg fun z _ => gloc_nonneg u o z
  have hsm : s m < θ * n := by
    rw [div_lt_one (by positivity)] at hXm
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) (by rw [mul_pow]; exact hXm)
  -- a vertex of the annulus where the corrector is small
  obtain ⟨z, hz, hzY⟩ : ∃ z ∈ A m, Yv z < η ^ 2 * n ^ 2 := by
    by_contra hcon
    push Not at hcon
    have h1 := Finset.card_nsmul_le_sum (A m) Yv (η ^ 2 * n ^ 2) hcon
    rw [nsmul_eq_mul] at h1
    rw [div_lt_one (by positivity)] at hYm
    linarith
  have hfin := sup_final hΛ hc hu o k hK1 hK hC₁ hpos x hz
  have hyy : |u (G.shift z (rep G o)) - G.pos (G.shift z (rep G o)) k -
      (u (rep G o) - G.pos (rep G o) k)| < η * n :=
    abs_lt_of_sq_lt_sq (by rw [mul_pow]; simpa [Yv] using hzY) (by positivity)
  have hmTδ : ((m * T : ℕ) : ℝ) ≤ δ * n := by
    have : (m : ℝ) ≤ M₂ := by exact_mod_cast (Finset.mem_Ico.1 hmI).2.le
    push_cast
    exact (mul_le_mul_of_nonneg_right this hTpos.le).trans hM₂T
  have hδε : C₁ * δ ≤ ε / 4 := by
    have h1 : δ ≤ ε / (4 * (C₁ + 1)) := min_le_right _ _
    calc C₁ * δ ≤ C₁ * (ε / (4 * (C₁ + 1))) := mul_le_mul_of_nonneg_left h1 hC₁
      _ ≤ ε / 4 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
        have e : ε * (4 * (C₁ + 1)) = C₁ * ε * 4 + 4 * ε := by ring
        rw [e]; linarith
  have hconst : C₁ * K + C₂ ≤ ε * n / 4 := by
    have : 4 * (C₁ * K + C₂) / ε < n := by linarith
    rw [div_lt_iff₀ hε] at this; linarith
  have h10 : 10 * s m ≤ ε * n / 4 := by
    have : 10 * (θ * n) = ε * n / 4 := by simp only [θ]; ring
    linarith
  have hlin : C₁ * (((m * T : ℕ) : ℝ) + K) + C₂ ≤ ε * n / 4 + ε * n / 4 := by
    have h1 := mul_le_mul_of_nonneg_left hmTδ hC₁
    have h2 := mul_le_mul_of_nonneg_right hδε hnpos.le
    have e1 : C₁ * (((m * T : ℕ) : ℝ) + K) + C₂ = C₁ * ((m * T : ℕ) : ℝ) + (C₁ * K + C₂) := by
      ring
    have e2 : C₁ * (δ * n) = C₁ * δ * n := by ring
    have e3 : ε / 4 * n = ε * n / 4 := by ring
    rw [e1]; linarith
  have hη' : η * n = ε * n / 4 := by simp only [η]; ring
  linarith

end StationaryHarmonic.Lattice.PlanarPeriodic.CorrAux
