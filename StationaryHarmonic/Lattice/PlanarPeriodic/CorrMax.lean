import StationaryHarmonic.Lattice.PlanarPeriodic.CorrPhi

/-!
# Harmonic coordinates on a periodic graph: maximal inequalities

Ported from `Homogenization/Correctors.lean` (the part between `iterate_shiftC` and `sublin_main`), with the
action of `ℤ²` on `Homogenization`'s conductances replaced by any measurable action (`ZAct`), to be applied to
the environments of a periodic graph. For component functions `G i` approximated in `L²` by the
gradients of bounded functions, the mean square of their path sums over `Q_{2n}` is `o(n²)` almost
surely (`sublin_main`), by Garsia's maximal lemma along the two axes.
-/

noncomputable section

open Finset MeasureTheory Filter Topology

namespace StationaryHarmonic.Lattice.PlanarPeriodic.ZAux

open StationaryHarmonic.Homogenization
open StationaryHarmonic.Homogenization.Correctors (maxAvgE avg_le_maxAvgE maximal_strong maximal_weak pathInt
  pathInt_add pathInt_grad abs_pathInt_le card_cube)

/-- A measurable action of `ℤ²`. -/
class ZAct (α : Type*) [MeasurableSpace α] where
  /-- The action. -/
  act : Pt 2 → α → α
  act_act : ∀ y z a, act y (act z a) = act (y + z) a
  act_zero : ∀ a, act 0 a = a
  measurable_act : ∀ z, Measurable (act z)

attribute [simp] ZAct.act_zero

variable {α : Type*} [MeasurableSpace α] [ZAct α]

/-- The discrete gradient along `e_i`. -/
def gradZ (ψ : α → ℝ) (p : α × Fin 2) : ℝ := ψ (ZAct.act (unitVec p.2) p.1) - ψ p.1

theorem measurable_gradZ {ψ : α → ℝ} (hψ : Measurable ψ) : Measurable (gradZ ψ) :=
  measurable_from_prod_countable_left fun i =>
    (hψ.comp (ZAct.measurable_act (unitVec i))).sub hψ

/-- Bounded measurable functions. -/
def IsBddZ (ψ : α → ℝ) : Prop := Measurable ψ ∧ ∃ C, ∀ a, |ψ a| ≤ C

theorem iterate_act (v : Pt 2) (t : ℕ) (a : α) :
    (ZAct.act v)^[t] a = ZAct.act ((t : ℤ) • v) a := by
  induction t generalizing a with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply, ih, ZAct.act_act]
    congr 1; push_cast; rw [add_smul, one_smul]

omit [MeasurableSpace α] [ZAct α] in
theorem sum_range_le_maxAvgE (T : α → α) (F : α → ENNReal) (m : ℕ) (a : α) :
    ∑ t ∈ Finset.range (m + 1), F (T^[t] a) ≤ ((m : ENNReal) + 1) * maxAvgE T F a := by
  have h := avg_le_maxAvgE (T := T) F m a
  rw [ENNReal.div_le_iff (by positivity) (by simp)] at h
  rw [mul_comm]; exact h

theorem sum_Icc_le (F : ℤ → ENNReal) (m : ℕ) :
    ∑ t ∈ Finset.Icc (-(m : ℤ)) m, F t ≤
      ∑ t ∈ Finset.range (m + 1), F t + ∑ t ∈ Finset.range (m + 1), F (-(t : ℤ)) := by
  classical
  have hsub : Finset.Icc (-(m : ℤ)) m ⊆ (Finset.range (m + 1)).image (fun t : ℕ => (t : ℤ)) ∪
      (Finset.range (m + 1)).image (fun t : ℕ => -(t : ℤ)) := by
    intro t ht
    rw [Finset.mem_Icc] at ht
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
    rcases le_or_gt 0 t with h | h
    · exact Or.inl ⟨t.toNat, Finset.mem_range.2 (by omega), by omega⟩
    · exact Or.inr ⟨(-t).toNat, Finset.mem_range.2 (by omega), by omega⟩
  calc ∑ t ∈ Finset.Icc (-(m : ℤ)) m, F t
      ≤ ∑ t ∈ (Finset.range (m + 1)).image (fun t : ℕ => (t : ℤ)) ∪
          (Finset.range (m + 1)).image (fun t : ℕ => -(t : ℤ)), F t :=
        Finset.sum_le_sum_of_subset hsub
    _ ≤ ∑ t ∈ (Finset.range (m + 1)).image (fun t : ℕ => (t : ℤ)), F t +
          ∑ t ∈ (Finset.range (m + 1)).image (fun t : ℕ => -(t : ℤ)), F t := by
        rw [← Finset.sum_union_inter]; exact le_self_add
    _ = _ := by
        rw [Finset.sum_image (fun a _ b _ h => by exact_mod_cast h),
          Finset.sum_image (fun a _ b _ h => by simpa using h)]

/-- `Σ_{|t| ≤ m} F(T_{t v} a) ≤ (m + 1) (M_v F(a) + M_{-v} F(a))`. -/
theorem sum_Icc_shift_le (F : α → ENNReal) (v : Pt 2) (m : ℕ) (a : α) :
    ∑ t ∈ Finset.Icc (-(m : ℤ)) m, F (ZAct.act (t • v) a) ≤
      ((m : ENNReal) + 1) * (maxAvgE (ZAct.act v) F a + maxAvgE (ZAct.act (-v)) F a) := by
  refine (sum_Icc_le (fun t => F (ZAct.act (t • v) a)) m).trans ?_
  rw [mul_add]
  refine add_le_add ?_ ?_
  · refine le_of_eq_of_le ?_ (sum_range_le_maxAvgE (ZAct.act v) F m a)
    exact Finset.sum_congr rfl fun t _ => by rw [iterate_act]
  · refine le_of_eq_of_le ?_ (sum_range_le_maxAvgE (ZAct.act (-v)) F m a)
    exact Finset.sum_congr rfl fun t _ => by rw [iterate_act, smul_neg, neg_smul]

theorem sum_cube_fst (h : ℤ → ℝ) (m : ℕ) :
    ∑ x ∈ cube 2 m, h (x 0) = (2 * (m : ℝ) + 1) * ∑ t ∈ Finset.Icc (-(m : ℤ)) m, h t := by
  have := Finset.prod_univ_sum (t := fun _ : Fin 2 => Finset.Icc (-(m : ℤ)) m)
    (f := fun i j => if i = 0 then h j else 1)
  simp only [Fin.prod_univ_two, if_true, show (1 : Fin 2) ≠ 0 by decide, if_false, mul_one,
    Finset.sum_const, nsmul_eq_mul, Int.card_Icc] at this
  unfold cube
  rw [← this, mul_comm]
  congr 1
  have : ((m : ℤ) + 1 - -(m : ℤ)).toNat = 2 * m + 1 := by omega
  rw [this]; push_cast; ring

/-- The residual `r_i = ĝ_i - ∇_i ψ`. -/
def resid (G : Fin 2 → α → ℝ) (ψ : α → ℝ) (i : Fin 2) (b : α) : ℝ :=
  G i b - gradZ ψ (b, i)

/-- The path sum of `ĝ` is the path sum of `∇ψ` plus that of the residual. -/
theorem abs_pathInt_split (G : Fin 2 → α → ℝ) {ψ : α → ℝ} {C : ℝ} (hC : ∀ a, |ψ a| ≤ C)
    (a : α) {N : ℕ} {x : Pt 2} (hx : x ∈ cube 2 N) :
    |pathInt (fun y i => G i (ZAct.act y a)) x| ≤ 2 * C +
      ∑ t ∈ Finset.Icc (-(N : ℤ)) N, |resid G ψ 0 (ZAct.act (t • e₁) a)| +
      ∑ s ∈ Finset.Icc (-(N : ℤ)) N, |resid G ψ 1 (ZAct.act (s • e₂) (ZAct.act (x 0 • e₁) a))| := by
  have hsplit : pathInt (fun y i => G i (ZAct.act y a)) x =
      pathInt (fun y i => ψ (ZAct.act (y + unitVec i) a) - ψ (ZAct.act y a)) x +
        pathInt (fun y i => resid G ψ i (ZAct.act y a)) x := by
    rw [← pathInt_add]
    congr 1; ext y i
    simp only [resid, gradZ, ZAct.act_act, add_comm (unitVec i) y]
    ring
  rw [hsplit, pathInt_grad (fun y => ψ (ZAct.act y a))]
  have h1 : |ψ (ZAct.act x a) - ψ (ZAct.act 0 a)| ≤ 2 * C :=
    (abs_sub _ _).trans (by linarith [hC (ZAct.act x a), hC (ZAct.act 0 a)])
  have h2 := abs_pathInt_le (fun y i => resid G ψ i (ZAct.act y a)) hx
  simp only [ZAct.act_act] at h2 ⊢
  have e : ∀ s : ℤ, x 0 • e₁ + s • e₂ = s • e₂ + x 0 • e₁ := fun s => add_comm _ _
  simp only [e] at h2
  calc _ ≤ |ψ (ZAct.act x a) - ψ (ZAct.act 0 a)| +
        |pathInt (fun y i => resid G ψ i (ZAct.act y a)) x| := abs_add_le _ _
    _ ≤ _ := by linarith



/-- The mean square of the corrector over `Q_N`. -/
def Vavg (G : Fin 2 → α → ℝ) (a : α) (N : ℕ) : ℝ :=
  ((cube 2 N).card : ℝ)⁻¹ * ∑ x ∈ cube 2 N, (pathInt (fun y i => G i (ZAct.act y a)) x) ^ 2

/-- The sum of `|r_0|` along the horizontal segment through `a`. -/
def lineA (G : Fin 2 → α → ℝ) (ψ : α → ℝ) (N : ℕ) (a : α) : ℝ :=
  ∑ t ∈ Finset.Icc (-(N : ℤ)) N, |resid G ψ 0 (ZAct.act (t • e₁) a)|

/-- The sum of `|r_1|` along the vertical segment through `b`. -/
def lineB (G : Fin 2 → α → ℝ) (ψ : α → ℝ) (N : ℕ) (b : α) : ℝ :=
  ∑ s ∈ Finset.Icc (-(N : ℤ)) N, |resid G ψ 1 (ZAct.act (s • e₂) b)|

theorem lineA_nonneg (G : Fin 2 → α → ℝ) (ψ : α → ℝ) (N : ℕ) (a : α) :
    0 ≤ lineA G ψ N a := Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem lineB_nonneg (G : Fin 2 → α → ℝ) (ψ : α → ℝ) (N : ℕ) (b : α) :
    0 ≤ lineB G ψ N b := Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem Vavg_le (G : Fin 2 → α → ℝ) {ψ : α → ℝ} {C : ℝ} (hC : ∀ a, |ψ a| ≤ C)
    (a : α) (N : ℕ) :
    Vavg G a N ≤ 12 * C ^ 2 + 3 * lineA G ψ N a ^ 2 + 3 * (2 * (N : ℝ) + 1)⁻¹ *
      ∑ t ∈ Finset.Icc (-(N : ℤ)) N, lineB G ψ N (ZAct.act (t • e₁) a) ^ 2 := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC a)
  have hpt : ∀ x ∈ cube 2 N, (pathInt (fun y i => G i (ZAct.act y a)) x) ^ 2 ≤
      12 * C ^ 2 + 3 * lineA G ψ N a ^ 2 + 3 * lineB G ψ N (ZAct.act (x 0 • e₁) a) ^ 2 := by
    intro x hx
    have h := abs_pathInt_split G hC a hx
    have hA := lineA_nonneg G ψ N a
    have hB := lineB_nonneg G ψ N (ZAct.act (x 0 • e₁) a)
    change _ ≤ 2 * C + lineA G ψ N a + lineB G ψ N (ZAct.act (x 0 • e₁) a) at h
    have h2 : (pathInt (fun y i => G i (ZAct.act y a)) x) ^ 2 ≤
        (2 * C + lineA G ψ N a + lineB G ψ N (ZAct.act (x 0 • e₁) a)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
    nlinarith [sq_nonneg (2 * C - lineA G ψ N a), sq_nonneg (2 * C - lineB G ψ N
      (ZAct.act (x 0 • e₁) a)), sq_nonneg (lineA G ψ N a - lineB G ψ N (ZAct.act (x 0 • e₁) a))]
  have hQ : ((cube 2 N).card : ℝ) = (2 * (N : ℝ) + 1) ^ 2 := card_cube 2 N
  have hpos : (0 : ℝ) < 2 * (N : ℝ) + 1 := by positivity
  unfold Vavg
  rw [hQ, inv_mul_le_iff₀ (by positivity)]
  calc ∑ x ∈ cube 2 N, (pathInt (fun y i => G i (ZAct.act y a)) x) ^ 2
      ≤ ∑ x ∈ cube 2 N, (12 * C ^ 2 + 3 * lineA G ψ N a ^ 2 +
          3 * lineB G ψ N (ZAct.act (x 0 • e₁) a) ^ 2) := Finset.sum_le_sum hpt
    _ = (2 * (N : ℝ) + 1) ^ 2 * (12 * C ^ 2 + 3 * lineA G ψ N a ^ 2) +
          3 * ((2 * (N : ℝ) + 1) * ∑ t ∈ Finset.Icc (-(N : ℤ)) N,
            lineB G ψ N (ZAct.act (t • e₁) a) ^ 2) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hQ, ← Finset.mul_sum,
          sum_cube_fst (fun t => lineB G ψ N (ZAct.act (t • e₁) a) ^ 2)]
    _ = _ := by field_simp

/-- `|r_i|` as a `[0, ∞]`-valued function. -/
def fr (G : Fin 2 → α → ℝ) (ψ : α → ℝ) (i : Fin 2) (b : α) : ENNReal :=
  ENNReal.ofReal |resid G ψ i b|

/-- The two-sided maximal function of `|r_i|` along `e_i`. -/
def Mx (G : Fin 2 → α → ℝ) (ψ : α → ℝ) (i : Fin 2) (b : α) : ENNReal :=
  maxAvgE (ZAct.act (unitVec i)) (fr G ψ i) b + maxAvgE (ZAct.act (-unitVec i)) (fr G ψ i) b

theorem ofReal_lineA_le (G : Fin 2 → α → ℝ) (ψ : α → ℝ) (N : ℕ) (a : α) :
    ENNReal.ofReal (lineA G ψ N a) ≤ ((N : ENNReal) + 1) * Mx G ψ 0 a := by
  unfold lineA
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _]
  exact sum_Icc_shift_le (fr G ψ 0) e₁ N a

theorem ofReal_lineB_le (G : Fin 2 → α → ℝ) (ψ : α → ℝ) (N : ℕ) (b : α) :
    ENNReal.ofReal (lineB G ψ N b) ≤ ((N : ENNReal) + 1) * Mx G ψ 1 b := by
  unfold lineB
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _]
  exact sum_Icc_shift_le (fr G ψ 1) e₂ N b

/-- `ofReal (L / n) ≤ 3 M` from `ofReal L ≤ (2n + 1) M`, for `n ≥ 1`. -/
theorem ofReal_div_le_three {L : ℝ} {M : ENNReal} {n : ℕ} (hn : 1 ≤ n)
    (h : ENNReal.ofReal L ≤ (((2 * n : ℕ) : ENNReal) + 1) * M) :
    ENNReal.ofReal (L / n) ≤ 3 * M := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [ENNReal.ofReal_div_of_pos hn0, ENNReal.ofReal_natCast,
    ENNReal.div_le_iff (by exact_mod_cast (by omega : n ≠ 0)) (ENNReal.natCast_ne_top n)]
  refine h.trans ?_
  have : ((2 * n : ℕ) : ENNReal) + 1 ≤ 3 * n := by
    have : ((2 * n + 1 : ℕ) : ENNReal) ≤ ((3 * n : ℕ) : ENNReal) := by
      exact_mod_cast (by omega : 2 * n + 1 ≤ 3 * n)
    simpa using this
  calc (((2 * n : ℕ) : ENNReal) + 1) * M ≤ (3 * n) * M := by gcongr
    _ = 3 * M * n := by ring

/-- `W = (M_1)²`. -/
def Wf (G : Fin 2 → α → ℝ) (ψ : α → ℝ) (b : α) : ENNReal := Mx G ψ 1 b ^ 2

/-- The bound `Z(a)` for `limsup_n Vavg / n²`, independent of `n`. -/
def Zf (G : Fin 2 → α → ℝ) (ψ : α → ℝ) (a : α) : ENNReal :=
  27 * Mx G ψ 0 a ^ 2 +
    27 * (maxAvgE (ZAct.act e₁) (Wf G ψ) a + maxAvgE (ZAct.act (-e₁)) (Wf G ψ) a)

theorem Vavg_div_le (G : Fin 2 → α → ℝ) {ψ : α → ℝ} {C : ℝ} (hC : ∀ a, |ψ a| ≤ C)
    (a : α) {n : ℕ} (hn : 1 ≤ n) :
    Vavg G a (2 * n) / (n : ℝ) ^ 2 ≤ 12 * C ^ 2 / (n : ℝ) ^ 2 +
      3 * (lineA G ψ (2 * n) a / n) ^ 2 + 3 * (2 * ((2 * n : ℕ) : ℝ) + 1)⁻¹ *
        ∑ t ∈ Finset.Icc (-((2 * n : ℕ) : ℤ)) (2 * n : ℕ),
          (lineB G ψ (2 * n) (ZAct.act (t • e₁) a) / n) ^ 2 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have h := div_le_div_of_nonneg_right (Vavg_le G hC a (2 * n)) hn0.le
  refine h.trans (le_of_eq ?_)
  simp only [div_pow, ← Finset.sum_div]
  field_simp

theorem inv_mul_mul_le {c d X : ENNReal} (hc0 : c ≠ 0) (hct : c ≠ ⊤) (hdc : d ≤ c) :
    c⁻¹ * (d * X) ≤ X := by
  rw [← mul_assoc]
  calc c⁻¹ * d * X ≤ c⁻¹ * c * X := by gcongr
    _ = X := by rw [ENNReal.inv_mul_cancel hc0 hct, one_mul]

theorem Vavg_ennreal (G : Fin 2 → α → ℝ) {ψ : α → ℝ} {C : ℝ} (hC : ∀ a, |ψ a| ≤ C)
    (a : α) {n : ℕ} (hn : 1 ≤ n) :
    ENNReal.ofReal (Vavg G a (2 * n) / (n : ℝ) ^ 2) ≤
      ENNReal.ofReal (12 * C ^ 2 / (n : ℝ) ^ 2) + Zf G ψ a := by
  set N := 2 * n with hN
  set A := lineA G ψ N a / n with hAdef
  set B : ℤ → ℝ := fun t => lineB G ψ N (ZAct.act (t • e₁) a) / n with hBdef
  have hA0 : 0 ≤ A := div_nonneg (lineA_nonneg _ _ _ _) (Nat.cast_nonneg n)
  have hB0 : ∀ t, 0 ≤ B t := fun t => div_nonneg (lineB_nonneg _ _ _ _) (Nat.cast_nonneg n)
  have hAn : ENNReal.ofReal A ≤ 3 * Mx G ψ 0 a := ofReal_div_le_three hn (ofReal_lineA_le _ _ _ _)
  have hBn : ∀ t, ENNReal.ofReal (B t) ≤ 3 * Mx G ψ 1 (ZAct.act (t • e₁) a) := fun t =>
    ofReal_div_le_three hn (ofReal_lineB_le _ _ _ _)
  have h1 := Vavg_div_le G hC a hn
  have hc : (0 : ℝ) < 2 * (N : ℝ) + 1 := by positivity
  have hcE : ENNReal.ofReal (2 * (N : ℝ) + 1) = 2 * (N : ENNReal) + 1 := by
    rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_mul (by norm_num)]; simp
  have e1 : ENNReal.ofReal (3 * A ^ 2) = 3 * ENNReal.ofReal A ^ 2 := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow hA0]; simp
  have e2 : ENNReal.ofReal (3 * (2 * (N : ℝ) + 1)⁻¹ * ∑ t ∈ Finset.Icc (-(N : ℤ)) N, B t ^ 2) =
      3 * (2 * (N : ENNReal) + 1)⁻¹ * ∑ t ∈ Finset.Icc (-(N : ℤ)) N, ENNReal.ofReal (B t) ^ 2 := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_inv_of_pos hc, hcE, ENNReal.ofReal_sum_of_nonneg fun t _ => sq_nonneg _]
    simp only [ENNReal.ofReal_pow (hB0 _), ENNReal.ofReal_ofNat]
  have hsum : ∑ t ∈ Finset.Icc (-(N : ℤ)) N, ENNReal.ofReal (B t) ^ 2 ≤
      9 * (((N : ENNReal) + 1) * (maxAvgE (ZAct.act e₁) (Wf G ψ) a +
        maxAvgE (ZAct.act (-e₁)) (Wf G ψ) a)) := by
    refine le_trans ?_ (mul_le_mul_right (sum_Icc_shift_le (Wf G ψ) e₁ N a) 9)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ => ?_
    calc ENNReal.ofReal (B t) ^ 2 ≤ (3 * Mx G ψ 1 (ZAct.act (t • e₁) a)) ^ 2 := by gcongr; exact hBn t
      _ = 9 * Wf G ψ (ZAct.act (t • e₁) a) := by rw [Wf]; ring
  calc ENNReal.ofReal (Vavg G a (2 * n) / (n : ℝ) ^ 2)
      ≤ ENNReal.ofReal (12 * C ^ 2 / (n : ℝ) ^ 2 + 3 * A ^ 2 +
          3 * (2 * (N : ℝ) + 1)⁻¹ * ∑ t ∈ Finset.Icc (-(N : ℤ)) N, B t ^ 2) :=
        ENNReal.ofReal_le_ofReal h1
    _ = ENNReal.ofReal (12 * C ^ 2 / (n : ℝ) ^ 2) + 3 * ENNReal.ofReal A ^ 2 +
          3 * (2 * (N : ENNReal) + 1)⁻¹ *
            ∑ t ∈ Finset.Icc (-(N : ℤ)) N, ENNReal.ofReal (B t) ^ 2 := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity), e1, e2]
    _ ≤ ENNReal.ofReal (12 * C ^ 2 / (n : ℝ) ^ 2) + 3 * (3 * Mx G ψ 0 a) ^ 2 +
          3 * (2 * (N : ENNReal) + 1)⁻¹ * (9 * (((N : ENNReal) + 1) *
            (maxAvgE (ZAct.act e₁) (Wf G ψ) a + maxAvgE (ZAct.act (-e₁)) (Wf G ψ) a))) := by
        gcongr
    _ ≤ ENNReal.ofReal (12 * C ^ 2 / (n : ℝ) ^ 2) + Zf G ψ a := by
        rw [Zf, ← add_assoc]
        refine add_le_add (add_le_add_right (le_of_eq (by ring)) _) ?_
        have hle : (N : ENNReal) + 1 ≤ 2 * (N : ENNReal) + 1 := by
          gcongr; exact le_mul_of_one_le_left (zero_le) (by norm_num)
        calc 3 * (2 * (N : ENNReal) + 1)⁻¹ * (9 * (((N : ENNReal) + 1) *
              (maxAvgE (ZAct.act e₁) (Wf G ψ) a + maxAvgE (ZAct.act (-e₁)) (Wf G ψ) a)))
            = 27 * ((2 * (N : ENNReal) + 1)⁻¹ * (((N : ENNReal) + 1) *
              (maxAvgE (ZAct.act e₁) (Wf G ψ) a + maxAvgE (ZAct.act (-e₁)) (Wf G ψ) a))) := by ring
          _ ≤ _ := by
            gcongr
            exact inv_mul_mul_le (by positivity)
              (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by simp) (by simp), by simp⟩) hle



theorem ennreal_add_sq_le (a b : ENNReal) : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  rcases eq_or_ne a ⊤ with rfl | ha
  · simp
  rcases eq_or_ne b ⊤ with rfl | hb
  · simp
  lift a to NNReal using ha
  lift b to NNReal using hb
  exact_mod_cast add_sq_le (a := a) (b := b)

omit [ZAct α] in
theorem measurable_maxAvgE {T : α → α} (hT : Measurable T) {f : α → ENNReal}
    (hf : Measurable f) : Measurable (maxAvgE T f) := by
  unfold maxAvgE
  exact Measurable.iSup fun k => (Finset.measurable_sum _ fun s _ =>
    hf.comp (hT.iterate s)).div_const _

theorem measurable_fr {G : Fin 2 → α → ℝ} (hG : ∀ i, Measurable (G i)) {ψ : α → ℝ}
    (hψ : Measurable ψ) (i : Fin 2) : Measurable (fr G ψ i) := by
  unfold fr resid
  exact (((hG i).sub ((measurable_gradZ hψ).comp (measurable_id.prodMk measurable_const))).abs
    ).ennreal_ofReal

theorem measurable_Mx {G : Fin 2 → α → ℝ} (hG : ∀ i, Measurable (G i)) {ψ : α → ℝ}
    (hψ : Measurable ψ) (i : Fin 2) : Measurable (Mx G ψ i) :=
  (measurable_maxAvgE (ZAct.measurable_act _) (measurable_fr hG hψ i)).add
    (measurable_maxAvgE (ZAct.measurable_act _) (measurable_fr hG hψ i))

variable {ν : Measure α} [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure ν] in
theorem lintegral_fr_sq {G : Fin 2 → α → ℝ} {ψ : α → ℝ} {i : Fin 2}
    (hi : Integrable (fun a => resid G ψ i a ^ 2) ν) :
    ∫⁻ b, fr G ψ i b ^ 2 ∂ν = ENNReal.ofReal (∫ a, resid G ψ i a ^ 2 ∂ν) := by
  rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun a => sq_nonneg _)]
  refine lintegral_congr fun b => ?_
  rw [fr, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

/-- `∫ (M_i)² ≤ 16 ∫ r_i²`, by the strong `(2,2)` maximal inequality along `±e_i`. -/
theorem lintegral_Mx_sq (hν : ∀ z, ν.map (ZAct.act z) = ν) {G : Fin 2 → α → ℝ}
    (hG : ∀ i, Measurable (G i)) {ψ : α → ℝ} (hψ : Measurable ψ) (i : Fin 2) :
    ∫⁻ b, Mx G ψ i b ^ 2 ∂ν ≤ 16 * ∫⁻ b, fr G ψ i b ^ 2 ∂ν := by
  have hp := maximal_strong (T := ZAct.act (unitVec i)) ⟨ZAct.measurable_act _, hν _⟩
    (measurable_fr hG hψ i)
  have hm := maximal_strong (T := ZAct.act (-unitVec i)) ⟨ZAct.measurable_act _, hν _⟩
    (measurable_fr hG hψ i)
  calc ∫⁻ b, Mx G ψ i b ^ 2 ∂ν
      ≤ ∫⁻ b, 2 * (maxAvgE (ZAct.act (unitVec i)) (fr G ψ i) b ^ 2 +
          maxAvgE (ZAct.act (-unitVec i)) (fr G ψ i) b ^ 2) ∂ν :=
        lintegral_mono fun b => ennreal_add_sq_le _ _
    _ = 2 * (∫⁻ b, maxAvgE (ZAct.act (unitVec i)) (fr G ψ i) b ^ 2 ∂ν +
          ∫⁻ b, maxAvgE (ZAct.act (-unitVec i)) (fr G ψ i) b ^ 2 ∂ν) := by
        rw [lintegral_const_mul' _ _ (by norm_num), lintegral_add_left
          ((measurable_maxAvgE (ZAct.measurable_act _) (measurable_fr hG hψ i)).pow_const 2)]
    _ ≤ 2 * (4 * ∫⁻ b, fr G ψ i b ^ 2 ∂ν + 4 * ∫⁻ b, fr G ψ i b ^ 2 ∂ν) := by gcongr
    _ = 16 * ∫⁻ b, fr G ψ i b ^ 2 ∂ν := by ring

omit [ZAct α] in
/-- `ν{μ ≤ M_T W} ≤ ∫ W / (μ/2)`, from the weak `(1,1)` maximal inequality. -/
theorem meas_le_maxAvgE {T : α → α} (hT : MeasurePreserving T ν ν) {W : α → ENNReal}
    (hW : Measurable W) {μ : ENNReal} (hμ0 : μ ≠ 0) (hμt : μ ≠ ⊤) :
    ν {a | μ ≤ maxAvgE T W a} ≤ (∫⁻ b, W b ∂ν) / (μ / 2) := by
  have hsub : {a | μ ≤ maxAvgE T W a} ⊆
      {x | ∃ k : ℕ, ((k : ENNReal) + 1) * (μ / 2) < ∑ s ∈ Finset.range (k + 1), W (T^[s] x)} := by
    intro a ha
    have hlt : μ / 2 < maxAvgE T W a := lt_of_lt_of_le (ENNReal.half_lt_self hμ0 hμt) ha
    unfold maxAvgE at hlt
    rw [lt_iSup_iff] at hlt
    obtain ⟨k, hk⟩ := hlt
    refine ⟨k, ?_⟩
    rw [ENNReal.lt_div_iff_mul_lt (Or.inl (by positivity)) (Or.inl (by simp))] at hk
    rwa [mul_comm]
  have hw := maximal_weak hT hW (μ / 2)
  have h2 : μ / 2 ≠ 0 := by simp [hμ0]
  have h3 : μ / 2 ≠ ⊤ := ENNReal.div_ne_top hμt (by norm_num)
  refine (measure_mono hsub).trans ?_
  rw [ENNReal.le_div_iff_mul_le (Or.inl h2) (Or.inl h3), mul_comm]
  exact hw

/-- The probability that `Z ≥ c` is at most `K_c (∫ r_0² + ∫ r_1²)`. -/
theorem meas_Zf_le (hν : ∀ z, ν.map (ZAct.act z) = ν) {G : Fin 2 → α → ℝ}
    (hG : ∀ i, Measurable (G i)) {ψ : α → ℝ} (hψ : Measurable ψ) {c : ENNReal} (hc0 : c ≠ 0)
    (hct : c ≠ ⊤) :
    ν {a | c ≤ Zf G ψ a} ≤ (432 * (c / 3)⁻¹ + 32 * (c / 81 / 2)⁻¹) *
      (∫⁻ b, fr G ψ 0 b ^ 2 ∂ν + ∫⁻ b, fr G ψ 1 b ^ 2 ∂ν) := by
  set X := fun a => Mx G ψ 0 a ^ 2
  set Y₁ := maxAvgE (ZAct.act e₁) (Wf G ψ)
  set Y₂ := maxAvgE (ZAct.act (-e₁)) (Wf G ψ)
  have hX : Measurable X := (measurable_Mx hG hψ 0).pow_const 2
  have hW : Measurable (Wf G ψ) := (measurable_Mx hG hψ 1).pow_const 2
  have hsub : {a | c ≤ Zf G ψ a} ⊆ {a | c / 3 ≤ 27 * X a} ∪ {a | c / 81 ≤ Y₁ a} ∪
      {a | c / 81 ≤ Y₂ a} := by
    intro a ha
    by_contra hcon
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_le] at hcon
    obtain ⟨⟨h1, h2⟩, h3⟩ := hcon
    have h2' : 27 * Y₁ a < c / 3 := by
      rw [ENNReal.lt_div_iff_mul_lt (Or.inl (by norm_num)) (Or.inl (by norm_num))] at h2 ⊢
      calc 27 * Y₁ a * 3 = Y₁ a * 81 := by ring
        _ < c := h2
    have h3' : 27 * Y₂ a < c / 3 := by
      rw [ENNReal.lt_div_iff_mul_lt (Or.inl (by norm_num)) (Or.inl (by norm_num))] at h3 ⊢
      calc 27 * Y₂ a * 3 = Y₂ a * 81 := by ring
        _ < c := h3
    have : Zf G ψ a < c := by
      calc Zf G ψ a = 27 * X a + 27 * Y₁ a + 27 * Y₂ a := by simp only [Zf, X, Y₁, Y₂]; ring
        _ < c / 3 + c / 3 + c / 3 := ENNReal.add_lt_add (ENNReal.add_lt_add h1 h2') h3'
        _ = c := ENNReal.add_thirds c
    exact absurd ha (not_le.2 this)
  set D₀ := ∫⁻ b, fr G ψ 0 b ^ 2 ∂ν
  set D₁ := ∫⁻ b, fr G ψ 1 b ^ 2 ∂ν
  have hc3 : c / 3 ≠ 0 := by simp [ENNReal.div_eq_zero_iff, hc0]
  have hc3t : c / 3 ≠ ⊤ := ENNReal.div_ne_top hct (by norm_num)
  have hc81 : c / 81 ≠ 0 := by simp [ENNReal.div_eq_zero_iff, hc0]
  have hc81t : c / 81 ≠ ⊤ := ENNReal.div_ne_top hct (by norm_num)
  have hmX : ν {a | c / 3 ≤ 27 * X a} ≤ (∫⁻ a, 27 * X a ∂ν) / (c / 3) :=
    meas_ge_le_lintegral_div (hX.const_mul 27).aemeasurable hc3 hc3t
  have hmY1 := meas_le_maxAvgE (ν := ν) ⟨ZAct.measurable_act e₁, hν e₁⟩ hW hc81 hc81t
  have hmY2 := meas_le_maxAvgE (ν := ν) ⟨ZAct.measurable_act (-e₁), hν (-e₁)⟩ hW hc81 hc81t
  have hIX : ∫⁻ a, 27 * X a ∂ν ≤ 432 * D₀ := by
    rw [lintegral_const_mul _ hX]
    calc 27 * ∫⁻ a, X a ∂ν ≤ 27 * (16 * D₀) := by gcongr; exact lintegral_Mx_sq hν hG hψ 0
      _ = 432 * D₀ := by ring
  have hIW : ∫⁻ b, Wf G ψ b ∂ν ≤ 16 * D₁ := lintegral_Mx_sq hν hG hψ 1
  calc ν {a | c ≤ Zf G ψ a}
      ≤ ν ({a | c / 3 ≤ 27 * X a} ∪ {a | c / 81 ≤ Y₁ a} ∪ {a | c / 81 ≤ Y₂ a}) :=
        measure_mono hsub
    _ ≤ ν {a | c / 3 ≤ 27 * X a} + ν {a | c / 81 ≤ Y₁ a} + ν {a | c / 81 ≤ Y₂ a} :=
        (measure_union_le _ _).trans (by gcongr; exact measure_union_le _ _)
    _ ≤ 432 * D₀ / (c / 3) + 16 * D₁ / (c / 81 / 2) + 16 * D₁ / (c / 81 / 2) := by
        gcongr
        · exact hmX.trans (by gcongr)
        · exact hmY1.trans (by gcongr)
        · exact hmY2.trans (by gcongr)
    _ = 432 * (c / 3)⁻¹ * D₀ + 32 * (c / 81 / 2)⁻¹ * D₁ := by
        simp only [div_eq_mul_inv]; ring
    _ ≤ 432 * (c / 3)⁻¹ * (D₀ + D₁) + 32 * (c / 81 / 2)⁻¹ * (D₀ + D₁) := by
        gcongr
        · exact le_self_add
        · exact le_add_self
    _ = _ := by ring



variable {ν : Measure α} [IsProbabilityMeasure ν]

theorem Vavg_nonneg (G : Fin 2 → α → ℝ) (a : α) (N : ℕ) : 0 ≤ Vavg G a N := by
  unfold Vavg; positivity

/-- For each `λ > 0`, almost surely `Vavg/n² ≤ λ` for all large `n`. -/
theorem sublin_level (hν : ∀ z, ν.map (ZAct.act z) = ν) {G : Fin 2 → α → ℝ}
    (hG : ∀ i, Measurable (G i))
    (happrox : ∀ δ : ℝ, 0 < δ → ∃ ψ, IsBddZ ψ ∧ ∀ i, Integrable (fun a => resid G ψ i a ^ 2) ν ∧
      ∫ a, resid G ψ i a ^ 2 ∂ν ≤ δ) {l : ℝ} (hl : 0 < l) :
    ν {a | ¬ ∀ᶠ n : ℕ in atTop, Vavg G a (2 * n) / (n : ℝ) ^ 2 ≤ l} = 0 := by
  set c := ENNReal.ofReal (l / 2) with hc
  have hc0 : c ≠ 0 := by simp [hc]; linarith
  have hct : c ≠ ⊤ := ENNReal.ofReal_ne_top
  set K := 432 * (c / 3)⁻¹ + 32 * (c / 81 / 2)⁻¹ with hK
  have hKt : K ≠ ⊤ := by
    have h1 : c / 3 ≠ 0 := by simp [ENNReal.div_eq_zero_iff, hc0]
    have h2 : c / 81 / 2 ≠ 0 := by simp [ENNReal.div_eq_zero_iff, hc0]
    exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by norm_num) (ENNReal.inv_ne_top.2 h1),
      ENNReal.mul_ne_top (by norm_num) (ENNReal.inv_ne_top.2 h2)⟩
  have hbound : ∀ δ : ℝ, 0 < δ →
      ν {a | ¬ ∀ᶠ n : ℕ in atTop, Vavg G a (2 * n) / (n : ℝ) ^ 2 ≤ l} ≤
        K * (2 * ENNReal.ofReal δ) := by
    intro δ hδ
    obtain ⟨ψ, ⟨hψm, C, hC⟩, hr⟩ := happrox δ hδ
    have hsub : {a | ¬ ∀ᶠ n : ℕ in atTop, Vavg G a (2 * n) / (n : ℝ) ^ 2 ≤ l} ⊆
        {a | c ≤ Zf G ψ a} := by
      intro a ha
      by_contra hZ
      replace hZ : Zf G ψ a < c := not_le.1 hZ
      apply ha
      have hlim : Tendsto (fun n : ℕ => 12 * C ^ 2 / (n : ℝ) ^ 2) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_pow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop)
      filter_upwards [hlim.eventually (ge_mem_nhds (half_pos hl)), eventually_ge_atTop 1]
        with n hn hn1
      have h1 := Vavg_ennreal G hC a hn1
      have h2 : ENNReal.ofReal (12 * C ^ 2 / (n : ℝ) ^ 2) ≤ c := ENNReal.ofReal_le_ofReal hn
      have h3 : ENNReal.ofReal (Vavg G a (2 * n) / (n : ℝ) ^ 2) < ENNReal.ofReal l := by
        calc _ ≤ ENNReal.ofReal (12 * C ^ 2 / (n : ℝ) ^ 2) + Zf G ψ a := h1
          _ ≤ c + Zf G ψ a := by gcongr
          _ < c + c := ENNReal.add_lt_add_left hct hZ
          _ = ENNReal.ofReal l := by
              rw [hc, ← ENNReal.ofReal_add (by linarith) (by linarith)]; congr 1; ring
      exact ((ENNReal.ofReal_lt_ofReal_iff hl).1 h3).le
    refine (measure_mono hsub).trans ((meas_Zf_le hν hG hψm hc0 hct).trans ?_)
    gcongr
    rw [two_mul]
    gcongr
    · rw [lintegral_fr_sq (hr 0).1]; exact ENNReal.ofReal_le_ofReal (hr 0).2
    · rw [lintegral_fr_sq (hr 1).1]; exact ENNReal.ofReal_le_ofReal (hr 1).2
  have hT : Tendsto (fun j : ℕ => K * (2 * ENNReal.ofReal (1 / ((j : ℝ) + 1)))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun j : ℕ => ENNReal.ofReal (1 / ((j : ℝ) + 1))) atTop (𝓝 0) := by
      have := ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat)
      simpa using this
    have := ENNReal.Tendsto.const_mul (a := K)
      (ENNReal.Tendsto.const_mul (a := 2) h0 (Or.inr (by norm_num))) (Or.inr hKt)
    simpa using this
  exact le_antisymm (ge_of_tendsto' hT fun j => hbound _ (by positivity)) bot_le

/-- **Sublinearity of the corrector** in mean square: `|Q_{2n}|⁻¹ Σ_{Q_{2n}} χ² / n² → 0`
almost surely, for a field approximable by gradients of bounded functions. -/
theorem sublin_main (hν : ∀ z, ν.map (ZAct.act z) = ν) {G : Fin 2 → α → ℝ}
    (hG : ∀ i, Measurable (G i))
    (happrox : ∀ δ : ℝ, 0 < δ → ∃ ψ, IsBddZ ψ ∧ ∀ i, Integrable (fun a => resid G ψ i a ^ 2) ν ∧
      ∫ a, resid G ψ i a ^ 2 ∂ν ≤ δ) :
    ∀ᵐ a ∂ν, Tendsto (fun n : ℕ => Vavg G a (2 * n) / (n : ℝ) ^ 2) atTop (𝓝 0) := by
  have h : ∀ j : ℕ, ∀ᵐ a ∂ν, ∀ᶠ n : ℕ in atTop,
      Vavg G a (2 * n) / (n : ℝ) ^ 2 ≤ 1 / ((j : ℝ) + 1) := fun j =>
    ae_iff.2 (sublin_level hν hG happrox (by positivity))
  filter_upwards [ae_all_iff.2 h] with a ha
  rw [tendsto_order]
  refine ⟨fun ε hε => Eventually.of_forall fun n =>
    lt_of_lt_of_le hε (div_nonneg (Vavg_nonneg _ _ _) (sq_nonneg _)), fun ε hε => ?_⟩
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
  filter_upwards [ha j] with n hn
  exact lt_of_le_of_lt hn hj

end StationaryHarmonic.Lattice.PlanarPeriodic.ZAux
