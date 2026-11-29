import StationaryHarmonic.Lattice.PlanarReduction.Basic

/-!
# Winding numbers and the faces of periodic drawings (helpers for `Lattice/PlanarReduction.lean`)

Winding numbers of loops in `ℂ ∖ {0}` by lifting through the covering map `exp`
(`Complex.isCoveringMap_exp`, `IsCoveringMap.liftPath`, `IsCoveringMap.liftHomotopy`), their
homotopy invariance, and the winding number `1` of a square about its centre. From these: the faces
of a `ℤ²`-periodic set `D ⊆ ℝ²` containing paths from `x` to `x + e₁` and to `x + e₂` lie in balls
of a uniform radius (`face_bound`). The loop around a lattice square made of translates of the two
paths has winding number `1` about points near the centre of the square and `0` about points far
from it.
-/

noncomputable section

open Set Metric Complex
open scoped Real

namespace StationaryHarmonic.Lattice.PlanarReductionAux

/-! ### Continuous logarithms along `[0, 1]` -/

/-- `w` is the total change of a continuous logarithm of `f` along `[0, 1]` (for a loop, `2πi` times
its winding number about `0`). -/
def IsWind (f : unitInterval → ℂ) (w : ℂ) : Prop :=
  ∃ L : unitInterval → ℂ, Continuous L ∧ (∀ t, exp (L t) = f t) ∧ L 1 - L 0 = w

/-- A continuous function with `exp g = 1` on a preconnected space is constant. -/
theorem const_of_exp_eq_one {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] {g : X → ℂ}
    (hg : Continuous g) (h : ∀ t, exp (g t) = 1) (s t : X) : g s = g t := by
  have key : ∀ x y : X, dist (g y) (g x) < 1 → g y = g x := by
    intro x y hxy
    obtain ⟨n, hn⟩ := exp_eq_one_iff.mp (h x)
    obtain ⟨m, hm⟩ := exp_eq_one_iff.mp (h y)
    rw [hn, hm] at hxy ⊢
    rw [dist_eq_norm, ← sub_mul, norm_mul, ← Int.cast_sub] at hxy
    have h2 : ‖(2 * π * I : ℂ)‖ = 2 * π := by
      rw [norm_mul, norm_mul, norm_I, mul_one, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    rw [h2, Complex.norm_intCast] at hxy
    have hmn : m - n = 0 := by
      by_contra hne
      have h1 : (1 : ℝ) ≤ |((m - n : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hne
      nlinarith [Real.pi_gt_three]
    rw [sub_eq_zero.mp hmn]
  have hloc : IsLocallyConstant g := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    filter_upwards [hg.continuousAt.eventually (Metric.ball_mem_nhds (g x) one_pos)] with y hy
    exact key x y hy
  exact hloc.apply_eq_of_preconnectedSpace s t

/-- Two continuous logarithms differ by a constant. -/
theorem log_diff_const {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] {L L' : X → ℂ}
    (hL : Continuous L) (hL' : Continuous L') (h : ∀ t, exp (L t) = exp (L' t)) (s t : X) :
    L s - L' s = L t - L' t :=
  const_of_exp_eq_one (hL.sub hL')
    (fun t => by rw [Pi.sub_apply, exp_sub, h, div_self (exp_ne_zero _)]) s t

theorem IsWind.unique {f : unitInterval → ℂ} {w w' : ℂ} (hw : IsWind f w) (hw' : IsWind f w') :
    w = w' := by
  obtain ⟨L, hL, hLf, rfl⟩ := hw
  obtain ⟨L', hL', hLf', rfl⟩ := hw'
  have := log_diff_const hL hL' (fun t => by rw [hLf, hLf']) 1 0
  linear_combination this

/-- The exponential covering map onto `ℂ ∖ {0}`. -/
abbrev expC : ℂ → {z : ℂ // z ≠ 0} := fun z => ⟨exp z, exp_ne_zero z⟩

theorem exists_isWind {f : unitInterval → ℂ} (hf : Continuous f) (h0 : ∀ t, f t ≠ 0) :
    ∃ w, IsWind f w := by
  let γ : C(unitInterval, {z : ℂ // z ≠ 0}) := ⟨fun t => ⟨f t, h0 t⟩, hf.subtype_mk _⟩
  have hγ0 : γ 0 = expC (log (f 0)) := Subtype.ext (exp_log (h0 0)).symm
  let Γ := isCoveringMap_exp.liftPath γ (log (f 0)) hγ0
  have hΓ := isCoveringMap_exp.liftPath_lifts γ (log (f 0)) hγ0
  refine ⟨Γ 1 - Γ 0, Γ, Γ.continuous, fun t => ?_, rfl⟩
  have := congrArg Subtype.val (congrFun hΓ t)
  exact this

/-- **Homotopy invariance.** A homotopy of loops in `ℂ ∖ {0}` keeps the change of a continuous
logarithm. -/
theorem IsWind.homotopy {H : unitInterval × unitInterval → ℂ} (hH : Continuous H)
    (h0 : ∀ q, H q ≠ 0) (hloop : ∀ s, H (0, s) = H (1, s)) {w : ℂ}
    (hw : IsWind (fun t => H (t, 0)) w) : IsWind (fun t => H (t, 1)) w := by
  let H' : C(unitInterval × unitInterval, {z : ℂ // z ≠ 0}) :=
    ⟨fun q => ⟨H q, h0 q⟩, hH.subtype_mk _⟩
  let β : C(unitInterval, {z : ℂ // z ≠ 0}) := ⟨fun s => ⟨H (0, s), h0 _⟩,
    (hH.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  have hβ0 : β 0 = expC (log (H (0, 0))) := Subtype.ext (exp_log (h0 _)).symm
  let f₀ := isCoveringMap_exp.liftPath β (log (H (0, 0))) hβ0
  have hf₀ := isCoveringMap_exp.liftPath_lifts β (log (H (0, 0))) hβ0
  have H_0 : ∀ s, H' (0, s) = expC (f₀ s) := fun s => by
    have := congrFun hf₀ s
    exact this.symm
  let L := isCoveringMap_exp.liftHomotopy H' f₀ H_0
  have hL : ∀ q, exp (L q) = H q := fun q => by
    have := congrArg Subtype.val (congrFun (isCoveringMap_exp.liftHomotopy_lifts H' f₀ H_0) q)
    exact this
  have hD : ∀ s, L (1, s) - L (0, s) = L (1, 0) - L (0, 0) := fun s =>
    log_diff_const (L.continuous.comp (continuous_const.prodMk continuous_id))
      (L.continuous.comp (continuous_const.prodMk continuous_id))
      (fun s => by simp only [Function.comp_apply]; rw [hL, hL, hloop]) s 0
  have hw0 : IsWind (fun t => H (t, 0)) (L (1, 0) - L (0, 0)) :=
    ⟨fun t => L (t, 0), L.continuous.comp (continuous_id.prodMk continuous_const),
      fun t => hL _, rfl⟩
  rw [hw.unique hw0]
  exact ⟨fun t => L (t, 1), L.continuous.comp (continuous_id.prodMk continuous_const),
    fun t => hL _, hD 1⟩

theorem isWind_const {a : ℂ} (ha : a ≠ 0) : IsWind (fun _ => a) 0 :=
  ⟨fun _ => log a, continuous_const, fun _ => exp_log ha, sub_self _⟩

/-- The change of a logarithm along a concatenation is the sum of the changes. -/
theorem IsWind.trans {X : Type*} [TopologicalSpace X] {x y z : X} {γ₁ : Path x y}
    {γ₂ : Path y z} {g : X → ℂ} {w₁ w₂ : ℂ} (h₁ : IsWind (fun t => g (γ₁ t)) w₁)
    (h₂ : IsWind (fun t => g (γ₂ t)) w₂) : IsWind (fun t => g ((γ₁.trans γ₂) t)) (w₁ + w₂) := by
  obtain ⟨L₁, hL₁, hf₁, hw₁⟩ := h₁
  obtain ⟨L₂, hL₂, hf₂, hw₂⟩ := h₂
  let P₁ : Path (L₁ 0) (L₁ 1) := ⟨⟨L₁, hL₁⟩, rfl, rfl⟩
  let P₂ : Path (L₁ 1) (L₂ 1 + (L₁ 1 - L₂ 0)) :=
    ⟨⟨fun t => L₂ t + (L₁ 1 - L₂ 0), hL₂.add continuous_const⟩, by simp, rfl⟩
  have hy : exp (L₁ 1 - L₂ 0) = 1 := by
    have e1 : exp (L₁ 1) = g y := by rw [hf₁]; exact congrArg g γ₁.target
    have e2 : exp (L₂ 0) = g y := by rw [hf₂]; exact congrArg g γ₂.source
    rw [Complex.exp_sub, e1, ← e2, div_self (exp_ne_zero _)]
  refine ⟨P₁.trans P₂, (P₁.trans P₂).continuous, fun t => ?_, ?_⟩
  · show exp ((P₁.trans P₂) t) = g ((γ₁.trans γ₂) t)
    rw [Path.trans_apply, Path.trans_apply]
    split_ifs
    · exact hf₁ _
    · change exp (L₂ _ + (L₁ 1 - L₂ 0)) = _
      rw [Complex.exp_add, hy, mul_one, hf₂]
  · rw [Path.source, Path.target]
    linear_combination hw₁ + hw₂

/-- The plane as `ℂ`. -/
def toC : Plane →L[ℝ] ℂ :=
  Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.proj 0).prod (ContinuousLinearMap.proj 1))

@[simp] theorem toC_re (p : Plane) : (toC p).re = p 0 := rfl

@[simp] theorem toC_im (p : Plane) : (toC p).im = p 1 := rfl

theorem toC_ne_zero {p : Plane} (hp : p ≠ 0) : toC p ≠ 0 := by
  intro h
  apply hp
  ext i
  fin_cases i
  · simpa using congrArg Complex.re h
  · simpa using congrArg Complex.im h

/-- A segment seen from a point in a sector of angle less than `π`. -/
theorem isWind_segment (A B c : Plane) (hA : A ≠ c)
    (hAB : toC (B - c) / toC (A - c) ∈ slitPlane) :
    IsWind (fun t => toC (Path.segment A B t - c)) (log (toC (B - c) / toC (A - c))) := by
  set a := toC (A - c)
  set w := toC (B - c) / a
  have ha : a ≠ 0 := toC_ne_zero (sub_ne_zero.mpr hA)
  have hmem : ∀ t : unitInterval, 1 + (t : ℝ) • (w - 1) ∈ slitPlane := fun t =>
    starConvex_one_slitPlane.add_smul_mem (by simpa using hAB) t.2.1 t.2.2
  refine ⟨fun t => log a + log (1 + (t : ℝ) • (w - 1)), ?_, fun t => ?_, ?_⟩
  · exact continuous_const.add (Continuous.clog (continuous_const.add
      (continuous_subtype_val.smul continuous_const)) hmem)
  · rw [Complex.exp_add, exp_log ha, exp_log (slitPlane_ne_zero (hmem t))]
    simp only [Path.segment_apply, AffineMap.lineMap_apply_module', w]
    have : (t : ℝ) • (B - A) + A - c = (A - c) + (t : ℝ) • ((B - c) - (A - c)) := by
      rw [sub_sub_sub_cancel_right]; abel
    rw [this, map_add, map_smul, map_sub]
    simp only [Complex.real_smul]
    change a * (1 + _ * (toC (B - c) / a - 1)) = a + _ * (toC (B - c) - a)
    field_simp
  · simp [w]

/-! ### The square -/

/-- The corners of the square `[-1, 1]²`, counterclockwise from `(1, -1)`. -/
def sqv : Fin 4 → Plane := ![![1, -1], ![1, 1], ![-1, 1], ![-1, -1]]

/-- A loop made of four paths. -/
def loop4 {X : Type*} [TopologicalSpace X] {A B C D : X} (P₀ : Path A B) (P₁ : Path B C)
    (P₂ : Path C D) (P₃ : Path D A) : Path A A :=
  (P₀.trans P₁).trans (P₂.trans P₃)

theorem range_loop4 {X : Type*} [TopologicalSpace X] {A B C D : X} (P₀ : Path A B)
    (P₁ : Path B C) (P₂ : Path C D) (P₃ : Path D A) :
    range (loop4 P₀ P₁ P₂ P₃) = range P₀ ∪ range P₁ ∪ (range P₂ ∪ range P₃) := by
  simp only [loop4, Path.trans_range]

/-- The boundary of the square of centre `c` and half-side `ρ`. -/
def sqLoop (c : Plane) (ρ : ℝ) : Path (c + ρ • sqv 0) (c + ρ • sqv 0) :=
  loop4 (Path.segment _ (c + ρ • sqv 1)) (Path.segment _ (c + ρ • sqv 2))
    (Path.segment _ (c + ρ • sqv 3)) (Path.segment _ (c + ρ • sqv 0))


theorem sqv_ne_zero (k : Fin 4) : sqv k ≠ 0 := by
  intro h
  have := congrFun h 0
  fin_cases k <;> simp [sqv] at this

theorem isWind_sqSide (c : Plane) {ρ : ℝ} (hρ : 0 < ρ) (k k' : Fin 4)
    (hk : toC (sqv k') = I * toC (sqv k)) :
    IsWind (fun t => toC (Path.segment (c + ρ • sqv k) (c + ρ • sqv k') t - c))
      (π / 2 * I) := by
  have hz : toC (sqv k) ≠ 0 := toC_ne_zero (sqv_ne_zero k)
  have hratio : toC (c + ρ • sqv k' - c) / toC (c + ρ • sqv k - c) = I := by
    rw [add_sub_cancel_left, add_sub_cancel_left, map_smul, map_smul, hk,
      Complex.real_smul, Complex.real_smul]
    have : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
    field_simp
  have h := isWind_segment (c + ρ • sqv k) (c + ρ • sqv k') c
    (by intro h; apply sqv_ne_zero k; simpa [hρ.ne'] using h)
    (by rw [hratio, mem_slitPlane_iff]; simp)
  rwa [hratio, log_I] at h

/-- The boundary of a square winds once around its centre. -/
theorem isWind_sqLoop (c : Plane) {ρ : ℝ} (hρ : 0 < ρ) :
    IsWind (fun t => toC (sqLoop c ρ t - c)) (2 * π * I) := by
  have hk : ∀ k k' : Fin 4, k' = k + 1 → toC (sqv k') = I * toC (sqv k) := by
    intro k k' h
    subst h
    fin_cases k <;> apply Complex.ext <;> simp [sqv]
  have h := ((isWind_sqSide c hρ 0 1 (hk _ _ rfl)).trans (g := fun p => toC (p - c))
    (isWind_sqSide c hρ 1 2 (hk _ _ rfl))).trans (g := fun p => toC (p - c))
    ((isWind_sqSide c hρ 2 3 (hk _ _ rfl)).trans (g := fun p => toC (p - c))
    (isWind_sqSide c hρ 3 0 (hk _ _ rfl)))
  have e : (π / 2 * I + π / 2 * I + (π / 2 * I + π / 2 * I)) = 2 * π * I := by ring
  rw [e] at h
  exact h

/-- A point of a segment between adjacent corners of `[-1, 1]²` has norm `1`. -/
theorem norm_side {v v' u : Plane} {i : Fin 2} (hv : ∀ j, |v j| ≤ 1) (hv' : ∀ j, |v' j| ≤ 1)
    (hi : v i = v' i) (hi1 : |v i| = 1) (hu : u ∈ segment ℝ v v') : ‖u‖ = 1 := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hu
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs]
    calc |a * v j + b * v' j| ≤ |a * v j| + |b * v' j| := abs_add_le _ _
      _ = a * |v j| + b * |v' j| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * 1 + b * 1 := by gcongr; exacts [hv j, hv' j]
      _ = 1 := by rw [mul_one, mul_one, hab]
  · have h := norm_le_pi_norm (a • v + b • v') i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, ← hi,
      ← add_mul, hab, one_mul, hi1] at h
    exact h

theorem sqv_abs_le (k : Fin 4) (j : Fin 2) : |sqv k j| ≤ 1 := by
  fin_cases k <;> fin_cases j <;> simp [sqv]

/-- The boundary of the square lies at distance `ρ` from the centre. -/
theorem norm_sqLoop (c : Plane) {ρ : ℝ} (hρ : 0 ≤ ρ) (t : unitInterval) :
    ‖sqLoop c ρ t - c‖ = ρ := by
  have key : ∀ k : Fin 4, ∀ i : Fin 2, sqv k i = sqv (k + 1) i → |sqv k i| = 1 →
      ∀ p ∈ segment ℝ (c + ρ • sqv k) (c + ρ • sqv (k + 1)), ‖p - c‖ = ρ := by
    intro k i hi hi1 p hp
    rw [segment_eq_image'] at hp
    obtain ⟨θ, hθ, rfl⟩ := hp
    have hu : sqv k + θ • (sqv (k + 1) - sqv k) ∈ segment ℝ (sqv k) (sqv (k + 1)) := by
      rw [segment_eq_image']; exact ⟨θ, hθ, rfl⟩
    have e : c + ρ • sqv k + θ • (c + ρ • sqv (k + 1) - (c + ρ • sqv k)) - c =
        ρ • (sqv k + θ • (sqv (k + 1) - sqv k)) := by
      rw [add_sub_add_left_eq_sub, ← smul_sub, smul_comm θ ρ, smul_add]
      abel
    rw [e, norm_smul, Real.norm_eq_abs, abs_of_nonneg hρ,
      norm_side (sqv_abs_le k) (sqv_abs_le (k + 1)) hi hi1 hu, mul_one]
  have hmem : sqLoop c ρ t ∈ range (sqLoop c ρ) := mem_range_self t
  rw [sqLoop, range_loop4] at hmem
  simp only [Path.range_segment, mem_union] at hmem
  rcases hmem with (h | h) | (h | h)
  · exact key 0 0 (by simp [sqv]) (by simp [sqv]) _ h
  · exact key 1 1 (by simp [sqv]) (by simp [sqv]) _ h
  · exact key 2 0 (by simp [sqv]) (by simp [sqv]) _ h
  · exact key 3 1 (by simp [sqv]) (by simp [sqv]) _ h

/-! ### Homotopies of plane loops -/

theorem IsWind.congr {f g : unitInterval → ℂ} {w : ℂ} (hw : IsWind f w) (h : ∀ t, f t = g t) :
    IsWind g w := by
  obtain ⟨L, hL, hLf, hLw⟩ := hw
  exact ⟨L, hL, fun t => (hLf t).trans (h t), hLw⟩

theorem IsWind.homotopy' {f g : unitInterval → ℂ} {H : unitInterval × unitInterval → ℂ}
    (hH : Continuous H) (h0 : ∀ q, H q ≠ 0) (hloop : ∀ s, H (0, s) = H (1, s))
    (hf : ∀ t, H (t, 0) = f t) (hg : ∀ t, H (t, 1) = g t) {w : ℂ} (hw : IsWind f w) :
    IsWind g w :=
  ((hw.congr fun t => (hf t).symm).homotopy hH h0 hloop).congr hg

theorem toC_sub_ne_zero {u v : Plane} (h : 0 < ‖u - v‖) : toC (u - v) ≠ 0 :=
  toC_ne_zero (norm_pos_iff.mp h)

/-- Concatenations of pointwise close paths are pointwise close. -/
theorem trans_close {x y z x' y' z' : Plane} (α : Path x y) (β : Path y z) (α' : Path x' y')
    (β' : Path y' z') {M : ℝ} (hα : ∀ t, ‖α t - α' t‖ ≤ M) (hβ : ∀ t, ‖β t - β' t‖ ≤ M)
    (t : unitInterval) : ‖(α.trans β) t - (α'.trans β') t‖ ≤ M := by
  rw [Path.trans_apply, Path.trans_apply]
  by_cases h : (t : ℝ) ≤ 1 / 2
  · rw [dif_pos h, dif_pos h]; exact hα _
  · rw [dif_neg h, dif_neg h]; exact hβ _

theorem zv_zsmul (k : ℤ) (e : Pt 2) : zv (k • e) = (k : ℝ) • zv e := by
  ext i; simp [zv]

/-- **A side of the loop.** Translates of a path from `x` to `x + e` in a periodic set, laid end
to end, follow the segment from `x + j` to `x + j + n e` within a uniform distance. -/
theorem exists_side (D : Set Plane) (hD : ∀ z : Pt 2, ∀ p ∈ D, p + zv z ∈ D) {x : Plane}
    {e : Pt 2} (γ : Path x (x + zv e)) (hγ : range γ ⊆ D) :
    ∃ M, 0 ≤ M ∧ ∀ (j : Pt 2) (n : ℕ) (A B : Plane), A = x + zv j → B = A + (n : ℝ) • zv e →
      ∃ P : Path A B, range P ⊆ D ∧ ∀ t, ‖P t - Path.segment A B t‖ ≤ M := by
  let h : ℝ → Plane := fun u => γ.extend u - u • zv e
  have hc : Continuous h := γ.continuous_extend.sub (continuous_id.smul continuous_const)
  have h0 : h 0 = x := by simp [h]
  have h1 : h 1 = x := by simp [h]
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := fun u => h u - x) (hc.sub continuous_const).continuousOn
  refine ⟨max C 0, le_max_right _ _, fun j n A B hA hB => ?_⟩
  have hfr : Continuous (h ∘ Int.fract) := hc.continuousOn.comp_fract'' (h0.trans h1.symm)
  have hnt : Continuous fun t : unitInterval => (n : ℝ) * t :=
    continuous_const.mul continuous_subtype_val
  let P : Path A B :=
    { toFun := fun t => A + (h (Int.fract ((n : ℝ) * t)) - x) + ((n : ℝ) * t) • zv e
      continuous_toFun := (continuous_const.add ((hfr.comp hnt).sub continuous_const)).add
        (hnt.smul continuous_const)
      source' := by simp [h0]
      target' := by simp [hB, h0] }
  refine ⟨P, ?_, fun t => ?_⟩
  · rintro _ ⟨t, rfl⟩
    have key : P t = γ.extend (Int.fract ((n : ℝ) * t)) + zv (j + ⌊(n : ℝ) * t⌋ • e) := by
      change A + (γ.extend _ - _ • zv e - x) + ((n : ℝ) * t) • zv e = _
      rw [hA, zv_add, zv_zsmul, ← Int.self_sub_fract ((n : ℝ) * t), sub_smul]
      abel
    rw [key]
    refine hD _ _ (hγ ?_)
    rw [← γ.extend_range]; exact mem_range_self _
  · have : P t - Path.segment A B t = h (Int.fract ((n : ℝ) * t)) - x := by
      change A + (h _ - x) + ((n : ℝ) * t) • zv e - Path.segment A B t = _
      rw [Path.segment_apply, AffineMap.lineMap_apply_module', hB, add_sub_cancel_left,
        smul_smul, mul_comm]
      abel
    rw [this]
    exact (hC _ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩).trans (le_max_left _ _)

/-- The winding number of a loop is constant on preconnected sets off the loop. -/
theorem isWind_of_preconnected {a : Plane} (Γ : Path a a) {K : Set Plane}
    (hK : IsPreconnected K) (hKΓ : ∀ q ∈ K, q ∉ range Γ) {p q : Plane} (hp : p ∈ K)
    (hq : q ∈ K) {w : ℂ} (hw : IsWind (fun t => toC (Γ t - p)) w) :
    IsWind (fun t => toC (Γ t - q)) w := by
  classical
  have hex : ∀ q ∉ range Γ, ∃ w, IsWind (fun t => toC (Γ t - q)) w := fun q hq =>
    exists_isWind (toC.continuous.comp (Γ.continuous.sub continuous_const))
      (fun t => toC_ne_zero (sub_ne_zero.mpr fun h => hq ⟨t, h⟩))
  let wf : Plane → ℂ := fun q =>
    if h : ∃ w, IsWind (fun t => toC (Γ t - q)) w then h.choose else 0
  have hwf : ∀ q ∉ range Γ, IsWind (fun t => toC (Γ t - q)) (wf q) := fun q hq => by
    simp only [wf, dif_pos (hex q hq)]; exact (hex q hq).choose_spec
  have hclosed : IsClosed (range Γ) := (isCompact_range Γ.continuous).isClosed
  have hloc : ∀ q₀ ∉ range Γ, ∀ᶠ q in nhds q₀, wf q = wf q₀ := by
    intro q₀ hq₀
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl q₀ hq₀
    filter_upwards [Metric.ball_mem_nhds q₀ hδ] with q hq
    have hseg : ∀ s : unitInterval, q₀ + (s : ℝ) • (q - q₀) ∉ range Γ := fun s =>
      hball ((convex_ball q₀ δ).add_smul_sub_mem (mem_ball_self hδ) hq s.2)
    have := (hwf q₀ hq₀).homotopy' (g := fun t => toC (Γ t - q))
      (H := fun x => toC (Γ x.1 - (q₀ + (x.2 : ℝ) • (q - q₀))))
      (toC.continuous.comp ((Γ.continuous.comp continuous_fst).sub (continuous_const.add
        ((continuous_subtype_val.comp continuous_snd).smul continuous_const))))
      (fun x => toC_ne_zero (sub_ne_zero.mpr fun h => hseg x.2 ⟨x.1, h⟩))
      (fun s => by simp only [Path.source, Path.target])
      (fun t => by simp) (fun t => by simp)
    exact ((hwf q (hball hq)).unique this)
  haveI : PreconnectedSpace K := Subtype.preconnectedSpace hK
  have hlc : IsLocallyConstant (fun x : K => wf x) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    exact (continuous_subtype_val.tendsto x).eventually (hloc x (hKΓ x x.2))
  have heq : wf q = wf p := hlc.apply_eq_of_preconnectedSpace ⟨q, hq⟩ ⟨p, hp⟩
  rw [hw.unique (hwf p (hKΓ p hp)), ← heq]
  exact hwf q (hKΓ q hq)

end StationaryHarmonic.Lattice.PlanarReductionAux

namespace StationaryHarmonic.Lattice.PlanarReductionAux

/-- **Faces of a periodic drawing are uniformly bounded.** If `D` is invariant under `ℤ²` and
contains paths from `x` to `x + e₁` and to `x + e₂`, the connected components of its complement lie
in balls of a uniform radius. -/
theorem face_bound (D : Set Plane) (hD : ∀ z : Pt 2, ∀ p ∈ D, p + zv z ∈ D) (x : Plane)
    (γ₁ : Path x (x + zv (Pi.single 0 1))) (γ₂ : Path x (x + zv (Pi.single 1 1)))
    (h₁ : range γ₁ ⊆ D) (h₂ : range γ₂ ⊆ D) :
    ∃ R : ℝ, ∀ p ∉ D, ∃ c : Plane, connectedComponentIn Dᶜ p ⊆ closedBall c R := by
  have hsymm : ∀ {y : Plane} {e : Pt 2} (γ : Path y (y + zv e)),
      ∃ γ' : Path (y + zv e) ((y + zv e) + zv (-e)), range γ' = range γ :=
    fun γ => ⟨γ.symm.cast rfl (by simp), by
      change range γ.symm = _; exact γ.symm_range⟩
  obtain ⟨γ₁', hγ₁'⟩ := hsymm γ₁
  obtain ⟨γ₂', hγ₂'⟩ := hsymm γ₂
  obtain ⟨M₀, hM₀, hS₀⟩ := exists_side D hD γ₂ h₂
  obtain ⟨M₁, hM₁, hS₁⟩ := exists_side D hD γ₁' (hγ₁' ▸ h₁)
  obtain ⟨M₂, hM₂, hS₂⟩ := exists_side D hD γ₂' (hγ₂' ▸ h₂)
  obtain ⟨M₃, hM₃, hS₃⟩ := exists_side D hD γ₁ h₁
  set M := max (max M₀ M₁) (max M₂ M₃) with hMdef
  have hM0 : 0 ≤ M := le_max_of_le_left (le_max_of_le_left hM₀)
  set m : ℕ := ⌈M⌉₊ + 2
  set n : ℕ := 2 * m
  set ρ : ℝ := (m : ℝ)
  have hρM : M + 2 ≤ ρ := by
    simp only [ρ, m, Nat.cast_add, Nat.cast_ofNat]; linarith [Nat.le_ceil M]
  refine ⟨ρ + M, fun p hp => ?_⟩
  set j : Pt 2 := fun i => ⌊p i - x i - ρ⌋
  set c : Plane := x + zv j + ρ • ![1, 1]
  refine ⟨c, ?_⟩
  have hn : (n : ℝ) = 2 * ρ := by simp [n, ρ]
  have hK0 : c + ρ • sqv 0 = x + zv (j + (n : ℤ) • (Pi.single 0 1 : Pt 2)) := by
    ext i; fin_cases i
    · simp [c, sqv, zv, hn, Matrix.vecHead, Matrix.vecTail]; ring
    · simp [c, sqv, zv, Matrix.vecHead, Matrix.vecTail]
  have hK1 : c + ρ • sqv 1 = (c + ρ • sqv 0) + (n : ℝ) • zv (Pi.single 1 1 : Pt 2) := by
    ext i; fin_cases i
    · simp [sqv, zv, hn, Matrix.vecHead, Matrix.vecTail]
    · simp [sqv, zv, hn, Matrix.vecHead, Matrix.vecTail]; ring
  have hK1' : c + ρ • sqv 1 = (x + zv (Pi.single 0 1 : Pt 2)) +
      zv (j + (n : ℤ) • (Pi.single 0 1 : Pt 2) + (n : ℤ) • (Pi.single 1 1 : Pt 2) -
        (Pi.single 0 1 : Pt 2)) := by
    ext i; fin_cases i
    · simp [c, sqv, zv, hn, Matrix.vecHead, Matrix.vecTail]; ring
    · simp [c, sqv, zv, hn, Matrix.vecHead, Matrix.vecTail]; ring
  have hK2 : c + ρ • sqv 2 = (c + ρ • sqv 1) + (n : ℝ) • zv (-(Pi.single 0 1 : Pt 2)) := by
    ext i; fin_cases i
    · simp [sqv, zv, hn, Matrix.vecHead, Matrix.vecTail]; ring
    · simp [sqv, zv, hn, Matrix.vecHead, Matrix.vecTail]
  have hK2' : c + ρ • sqv 2 = (x + zv (Pi.single 1 1 : Pt 2)) +
      zv (j + (n : ℤ) • (Pi.single 1 1 : Pt 2) - (Pi.single 1 1 : Pt 2)) := by
    ext i; fin_cases i
    · simp [c, sqv, zv, Matrix.vecHead, Matrix.vecTail]
    · simp [c, sqv, zv, hn, Matrix.vecHead, Matrix.vecTail]; ring
  have hK3 : c + ρ • sqv 3 = (c + ρ • sqv 2) + (n : ℝ) • zv (-(Pi.single 1 1 : Pt 2)) := by
    ext i; fin_cases i
    · simp [sqv, zv, hn, Matrix.vecHead, Matrix.vecTail]
    · simp [sqv, zv, hn, Matrix.vecHead, Matrix.vecTail]; ring
  have hK3' : c + ρ • sqv 3 = x + zv j := by
    ext i; fin_cases i
    · simp [c, sqv, zv, Matrix.vecHead, Matrix.vecTail]
    · simp [c, sqv, zv, Matrix.vecHead, Matrix.vecTail]
  have hK0' : c + ρ • sqv 0 = (c + ρ • sqv 3) + (n : ℝ) • zv (Pi.single 0 1 : Pt 2) := by
    ext i; fin_cases i
    · simp [sqv, zv, hn, Matrix.vecHead, Matrix.vecTail]; ring
    · simp [sqv, zv, hn, Matrix.vecHead, Matrix.vecTail]
  obtain ⟨P₀, hP₀D, hP₀⟩ := hS₀ _ n _ _ hK0 hK1
  obtain ⟨P₁, hP₁D, hP₁⟩ := hS₁ _ n _ _ hK1' hK2
  obtain ⟨P₂, hP₂D, hP₂⟩ := hS₂ _ n _ _ hK2' hK3
  obtain ⟨P₃, hP₃D, hP₃⟩ := hS₃ _ n _ _ hK3' hK0'
  let Γ := loop4 P₀ P₁ P₂ P₃
  have hΓS : ∀ t, ‖Γ t - sqLoop c ρ t‖ ≤ M := fun t =>
    trans_close _ _ _ _ (trans_close _ _ _ _ (fun t => (hP₀ t).trans (by simp [hMdef]))
        (fun t => (hP₁ t).trans (by simp [hMdef])))
      (trans_close _ _ _ _ (fun t => (hP₂ t).trans (by simp [hMdef]))
        (fun t => (hP₃ t).trans (by simp [hMdef]))) t
  have hΓD : range Γ ⊆ D := by
    rw [range_loop4]
    exact union_subset (union_subset hP₀D hP₁D) (union_subset hP₂D hP₃D)
  have hρ : 0 < ρ := by linarith
  have hS : ∀ t, ‖sqLoop c ρ t - c‖ = ρ := norm_sqLoop c hρ.le
  have hpc : ‖p - c‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
    have h11 : (![1, 1] : Plane) i = 1 := by fin_cases i <;> rfl
    have e : p i - c i = Int.fract (p i - x i - ρ) := by
      simp only [c, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h11, zv_apply, j, Int.fract]
      ring
    rw [Real.norm_eq_abs, Pi.sub_apply, e, abs_le]
    constructor <;> linarith [Int.fract_nonneg (p i - x i - ρ), Int.fract_lt_one (p i - x i - ρ)]
  have hSp : ∀ t, M + 1 ≤ ‖sqLoop c ρ t - p‖ := fun t => by
    have := norm_sub_le (sqLoop c ρ t - p) (c - p)
    rw [sub_sub_sub_cancel_right, hS, norm_sub_rev c p] at this
    linarith
  -- the loop winds once around `p`
  have hw1 : IsWind (fun t => toC (sqLoop c ρ t - p)) (2 * π * I) :=
    (isWind_sqLoop c hρ).homotopy'
      (H := fun x => toC (sqLoop c ρ x.1 - (c + (x.2 : ℝ) • (p - c))))
      (toC.continuous.comp (((sqLoop c ρ).continuous.comp continuous_fst).sub
        (continuous_const.add ((continuous_subtype_val.comp continuous_snd).smul
          continuous_const))))
      (fun x => toC_sub_ne_zero (by
        have h1 := norm_sub_norm_le (sqLoop c ρ x.1 - c) ((x.2 : ℝ) • (p - c))
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg x.2.2.1, hS] at h1
        have h2 : (x.2 : ℝ) * ‖p - c‖ ≤ 1 := by nlinarith [x.2.2.1, x.2.2.2, norm_nonneg (p - c)]
        rw [sub_sub] at h1
        linarith))
      (fun s => by simp only [Path.source, Path.target]) (fun t => by simp) (fun t => by simp)
  have hwp : IsWind (fun t => toC (Γ t - p)) (2 * π * I) :=
    hw1.homotopy'
      (H := fun x => toC (sqLoop c ρ x.1 + (x.2 : ℝ) • (Γ x.1 - sqLoop c ρ x.1) - p))
      (toC.continuous.comp ((((sqLoop c ρ).continuous.comp continuous_fst).add
        ((continuous_subtype_val.comp continuous_snd).smul ((Γ.continuous.comp continuous_fst).sub
          ((sqLoop c ρ).continuous.comp continuous_fst)))).sub continuous_const))
      (fun x => toC_sub_ne_zero (by
        have h1 := norm_sub_norm_le (sqLoop c ρ x.1 - p) (-((x.2 : ℝ) • (Γ x.1 - sqLoop c ρ x.1)))
        rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg x.2.2.1] at h1
        have h2 : (x.2 : ℝ) * ‖Γ x.1 - sqLoop c ρ x.1‖ ≤ M := by
          nlinarith [x.2.2.1, x.2.2.2, norm_nonneg (Γ x.1 - sqLoop c ρ x.1), hΓS x.1]
        have h3 := hSp x.1
        have e : sqLoop c ρ x.1 - p - -((x.2 : ℝ) • (Γ x.1 - sqLoop c ρ x.1)) =
          sqLoop c ρ x.1 + (x.2 : ℝ) • (Γ x.1 - sqLoop c ρ x.1) - p := by abel
        rw [e] at h1
        linarith))
      (fun s => by simp only [Path.source, Path.target]) (fun t => by simp) (fun t => by simp)
  -- the loop does not wind around points far from `c`
  have hfar : ∀ q, ρ + M < ‖q - c‖ → IsWind (fun t => toC (Γ t - q)) 0 := by
    intro q hq
    have hcq : toC (c - q) ≠ 0 := toC_sub_ne_zero (by rw [norm_sub_rev]; linarith)
    refine (isWind_const hcq).homotopy'
      (H := fun x => toC (c + (x.2 : ℝ) • (Γ x.1 - c) - q))
      (toC.continuous.comp ((continuous_const.add ((continuous_subtype_val.comp
        continuous_snd).smul ((Γ.continuous.comp continuous_fst).sub continuous_const))).sub
          continuous_const))
      (fun x => toC_sub_ne_zero ?_)
      (fun s => by simp only [Path.source, Path.target]) (fun t => by simp) (fun t => by simp)
    have h1 := norm_sub_norm_le (q - c) ((x.2 : ℝ) • (Γ x.1 - c))
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg x.2.2.1] at h1
    have hΓc : ‖Γ x.1 - c‖ ≤ M + ρ := by
      have := norm_add_le (Γ x.1 - sqLoop c ρ x.1) (sqLoop c ρ x.1 - c)
      rw [sub_add_sub_cancel, hS] at this
      linarith [hΓS x.1]
    have h2 : (x.2 : ℝ) * ‖Γ x.1 - c‖ ≤ M + ρ := by
      nlinarith [x.2.2.1, x.2.2.2, norm_nonneg (Γ x.1 - c)]
    have e : ‖q - c - (x.2 : ℝ) • (Γ x.1 - c)‖ = ‖c + (x.2 : ℝ) • (Γ x.1 - c) - q‖ := by
      rw [← norm_neg]; congr 1; abel
    rw [e] at h1
    linarith
  intro q hq
  have hK : ∀ q ∈ connectedComponentIn Dᶜ p, q ∉ range Γ := fun q hq hqΓ =>
    connectedComponentIn_subset _ _ hq (hΓD hqΓ)
  have hwq := isWind_of_preconnected Γ isPreconnected_connectedComponentIn hK
    (mem_connectedComponentIn hp) hq hwp
  rw [mem_closedBall, dist_eq_norm]
  by_contra hfarq
  push Not at hfarq
  have := (hfar q hfarq).unique hwq
  have h2 : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  exact h2 this.symm

end StationaryHarmonic.Lattice.PlanarReductionAux
