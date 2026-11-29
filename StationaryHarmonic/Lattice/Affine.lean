import StationaryHarmonic.Lattice.Signs
import StationaryHarmonic.Lattice.Polygon
import StationaryHarmonic.Homogenization.SquareLattice

/-!
# Section 5.1: Lemma 5.5 (`h` is affine in `Φ`) and Theorem 1.5

Paper: Section 5.1: Lemma 5.5 and its proof (the space
`𝒱 = span{1, Φ₁, Φ₂, h}`, Steps 1–2), the proof of Theorem 1.5 (Steps 1–2), and Theorem 1.5
(Section 1.3). The numbers in this file (Lemma 5.1, Lemma 5.4, Lemma 5.5, (5.1), (5.2)) are those of the text this proof was first written from, not of the paper.

`𝒱` is spanned by `spanFns Φ h = ![1, Φ₁, Φ₂, h]`; its element with coefficients `a` is
`combo (spanFns Φ h) a`. The restriction of `𝒱` to sites `Y₁, …, Y_k` is the range of
`restrictMap (spanFns Φ h) Y`; the four vertices of a face are `faceVertex z`, and a site with its
four neighbours is `starPts x`. Steps 1 and 2 are stated for one realization.

| Lean | Paper |
| --- | --- |
| `no_alt_of_rat` | "Since the inequalities in (5.1) and (5.2) are strict, the same holds for every element of `𝒱`" |
| `no_alt_ae` | the first paragraph of the proof: almost surely no element of `𝒱` satisfies (5.1) at a site or (5.2) at a face (Lemma 5.1) |
| `affine_step_1` | Step 1: the restrictions of `𝒱` to a face and to a site with its four neighbours have dimension at most three |
| `affine_step_2` | Step 2: with Lemma 5.4, `g = h - s · Φ - h(0)` vanishes on `ℤ²` |
| `lemma_5_5` | **Lemma 5.5** (same statement as `Homogenization.lemma_6_4`) |
| `Homogenization.joint_stationary_reduction` | proof of Theorem 1.5, Step 1 (reused) |
| `theorem_1_5_step_2` | proof of Theorem 1.5, Step 2: `h` is constant when `(a, h)` is jointly stationary |
| `theorem_1_5_a_polygons` | **Theorem 1.5** (same statement as `Homogenization.theorem_1_5_a_corrector`) |
-/

noncomputable section

open Finset MeasureTheory Filter

namespace StationaryHarmonic.Lattice

namespace AffineAux

lemma continuous_combo (f : Fin 4 → Pt 2 → ℝ) (y : Pt 2) :
    Continuous fun a : Fin 4 → ℝ => combo f a y := by
  unfold combo; fun_prop

/-- (5.1) at `x` is an open condition on the coefficients. -/
lemma isOpen_altSite (f : Fin 4 → Pt 2 → ℝ) (x : Pt 2) :
    IsOpen {a : Fin 4 → ℝ | AltSite (combo f a) x} := by
  have hd : ∀ y z : Pt 2, Continuous fun a : Fin 4 → ℝ => combo f a y - combo f a z := fun y z =>
    (continuous_combo f y).sub (continuous_combo f z)
  simp only [AltSite, Set.setOf_and]
  exact (isOpen_lt ((hd _ _).mul (hd _ _)) continuous_const).inter
    ((isOpen_lt ((hd _ _).mul (hd _ _)) continuous_const).inter
      (isOpen_lt ((hd _ _).mul (hd _ _)) continuous_const))

/-- (5.2) at `z` is an open condition on the coefficients. -/
lemma isOpen_altFace (f : Fin 4 → Pt 2 → ℝ) (z : Pt 2) :
    IsOpen {a : Fin 4 → ℝ | AltFace (combo f a) z} := by
  have hd : ∀ y z : Pt 2, Continuous fun a : Fin 4 → ℝ => combo f a y - combo f a z := fun y z =>
    (continuous_combo f y).sub (continuous_combo f z)
  simp only [AltFace, Set.setOf_and]
  exact (isOpen_lt ((hd _ _).mul (hd _ _)) continuous_const).inter
    ((isOpen_lt ((hd _ _).mul (hd _ _)) continuous_const).inter
      (isOpen_lt ((hd _ _).mul (hd _ _)) continuous_const))

end AffineAux

/-- "Since the inequalities in (5.1) and (5.2) are strict": if no element of `span{f₁, …, f₄}` with
rational coefficients satisfies (5.1) at a site or (5.2) at a face, then no element does. -/
theorem no_alt_of_rat (f : Fin 4 → Pt 2 → ℝ)
    (h : ∀ a : Fin 4 → ℚ, (∀ x, ¬ AltSite (combo f fun i => (a i : ℝ)) x) ∧
      ∀ z, ¬ AltFace (combo f fun i => (a i : ℝ)) z) :
    ∀ a : Fin 4 → ℝ, (∀ x, ¬ AltSite (combo f a) x) ∧ ∀ z, ¬ AltFace (combo f a) z := by
  have hdense : DenseRange (Pi.map fun (_ : Fin 4) (q : ℚ) => (q : ℝ)) :=
    DenseRange.piMap fun _ => Rat.denseRange_cast
  refine fun a => ⟨fun x hx => ?_, fun z hz => ?_⟩
  · obtain ⟨q, hq⟩ := hdense.exists_mem_open (AffineAux.isOpen_altSite f x) ⟨a, hx⟩
    exact (h q).1 x hq
  · obtain ⟨q, hq⟩ := hdense.exists_mem_open (AffineAux.isOpen_altFace f z) ⟨a, hz⟩
    exact (h q).2 z hq

namespace AffineAux

lemma combo_spanFns (Φ : Pt 2 → Fin 2 → ℝ) (h : Pt 2 → ℝ) (a : Fin 4 → ℝ) (y : Pt 2) :
    combo (spanFns Φ h) a y = a 0 + a 1 * Φ y 0 + a 2 * Φ y 1 + a 3 * h y := by
  simp [combo, spanFns, Fin.sum_univ_four]

/-- The elements of the span of `c`-harmonic functions are `c`-harmonic. -/
lemma cHarmonic_combo (c : Pt 2 → Fin 2 → ℝ) (f : Fin 4 → Pt 2 → ℝ)
    (hf : ∀ i, CHarmonic c (f i)) (a : Fin 4 → ℝ) : CHarmonic c (combo f a) := by
  intro x
  have key : condLap c (combo f a) x = ∑ i, a i * condLap c (f i) x := by
    simp only [condLap, StationaryHarmonic.Homogenization.condLap, combo, Fin.sum_univ_two, Fin.sum_univ_four]
    ring
  rw [key]
  exact sum_eq_zero fun i _ => by rw [hf i x, mul_zero]

/-- `1, Φ₁, Φ₂, h` are `c`-harmonic. -/
lemma cHarmonic_spanFns (c : Pt 2 → Fin 2 → ℝ) (Φ : Pt 2 → Fin 2 → ℝ) (h : Pt 2 → ℝ)
    (hΦ : ∀ k, CHarmonic c (fun x => Φ x k)) (hh : CHarmonic c h) :
    ∀ i, CHarmonic c (spanFns Φ h i) := by
  intro i
  fin_cases i
  · intro x; simp [spanFns, condLap, StationaryHarmonic.Homogenization.condLap]
  · exact hΦ 0
  · exact hΦ 1
  · exact hh

lemma pos_of_condBounds {Λ : ℝ} (hΛ : 1 ≤ Λ) {c : Pt 2 → Fin 2 → ℝ} (hc : CondBounds Λ c) :
    ∀ x j, 0 < c x j := fun x j =>
  lt_of_lt_of_le (inv_pos.2 (by linarith)) (hc x j).1

open Homogenization.SqLat.Aff in
/-- Lemma 5.1 for one element of `𝒱` with deterministic coefficients: its increments are measurable
functions of the jointly stationary data, so it has stationary increments; and it is harmonic. -/
lemma ae_no_alt {Λ : ℝ} (hΛ : 1 ≤ Λ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (c : Ω → Pt 2 → Fin 2 → ℝ) (hcm : ∀ x j, Measurable fun ω => c ω x j)
    (h : Ω → Pt 2 → ℝ) (hmeas : ∀ x, Measurable fun ω => h ω x)
    (hbd : ∀ᵐ ω ∂P, CondBounds Λ (c ω)) (hharm : ∀ᵐ ω ∂P, CHarmonic (c ω) (h ω))
    (Φ : Ω → Pt 2 → Fin 2 → ℝ) (hΦm : ∀ x k, Measurable fun ω => Φ ω x k) (hΦ0 : ∀ ω, Φ ω 0 = 0)
    (hΦ : ∀ᵐ ω ∂P, ∀ k, CHarmonic (c ω) (fun x => Φ ω x k))
    (hjoint : ∀ z : Pt 2,
      P.map (fun ω => (shiftC z (c ω), shiftF z (h ω), shiftI z (incrField (Φ ω)))) =
        P.map (fun ω => (c ω, h ω, incrField (Φ ω))))
    (a : Fin 4 → ℝ) :
    ∀ᵐ ω ∂P, (∀ x, ¬ AltSite (combo (spanFns (Φ ω) (h ω)) a) x) ∧
      ∀ z, ¬ AltFace (combo (spanFns (Φ ω) (h ω)) a) z := by
  have hdata : ∀ z : Pt 2, Measurable fun ω =>
      (shiftC z (c ω), shiftF z (h ω), shiftI z (incrField (Φ ω))) := fun z =>
    (measurable_pi_lambda _ fun x => measurable_pi_lambda _ fun j => hcm _ _).prodMk
      ((measurable_pi_lambda _ fun x => hmeas _).prodMk
        (measurable_pi_lambda _ fun x => measurable_pi_lambda _ fun i =>
          measurable_pi_lambda _ fun k => (hΦm _ _).sub (hΦm _ _)))
  have hdata0 : Measurable fun ω => (c ω, h ω, incrField (Φ ω)) :=
    (measurable_pi_lambda _ fun x => measurable_pi_lambda _ fun j => hcm _ _).prodMk
      ((measurable_pi_lambda _ fun x => hmeas _).prodMk
        (measurable_pi_lambda _ fun x => measurable_pi_lambda _ fun i =>
          measurable_pi_lambda _ fun k => (hΦm _ _).sub (hΦm _ _)))
  -- the increments `u(x + z) - u(z)` of `u = combo (spanFns Φ h) a` as a function `G` of the data
  let G : (Pt 2 → Fin 2 → ℝ) × (Pt 2 → ℝ) × (Pt 2 → Fin 2 → Fin 2 → ℝ) → Pt 2 → ℝ :=
    fun p x => a 1 * recon p.2.2 x 0 + a 2 * recon p.2.2 x 1 + a 3 * (p.2.1 x - p.2.1 0)
  have hG : Measurable G := by
    refine measurable_pi_lambda _ fun x => ?_
    refine (((measurable_const.mul ((measurable_recon x 0).comp (measurable_snd.comp
      measurable_snd)))).add (measurable_const.mul ((measurable_recon x 1).comp
      (measurable_snd.comp measurable_snd)))).add (measurable_const.mul ?_)
    exact ((measurable_pi_apply x).comp (measurable_fst.comp measurable_snd)).sub
      ((measurable_pi_apply 0).comp (measurable_fst.comp measurable_snd))
  have hGz : ∀ z : Pt 2, (G ∘ fun ω => (shiftC z (c ω), shiftF z (h ω),
      shiftI z (incrField (Φ ω)))) = fun ω x => combo (spanFns (Φ ω) (h ω)) a (x + z) -
        combo (spanFns (Φ ω) (h ω)) a z := by
    intro z
    funext ω x
    simp only [G, Function.comp, recon_shift, shiftF, zero_add, combo_spanFns]
    ring
  have hG0 : (G ∘ fun ω => (c ω, h ω, incrField (Φ ω))) =
      fun ω x => combo (spanFns (Φ ω) (h ω)) a x - combo (spanFns (Φ ω) (h ω)) a 0 := by
    funext ω x
    simp only [G, Function.comp, recon_incr, hΦ0, combo_spanFns, Pi.zero_apply]
    ring
  refine lemma_5_1_stationary P (fun ω => combo (spanFns (Φ ω) (h ω)) a) (fun x => ?_)
    (fun z => ?_) ?_
  · simp only [combo_spanFns]
    exact ((measurable_const.add (measurable_const.mul (hΦm x 0))).add
      (measurable_const.mul (hΦm x 1))).add (measurable_const.mul (hmeas x))
  · rw [← hGz z, ← hG0, ← Measure.map_map hG (hdata z), ← Measure.map_map hG hdata0, hjoint z]
  · filter_upwards [hbd, hharm, hΦ] with ω hb hh hΦω
    exact ⟨c ω, pos_of_condBounds hΛ hb,
      cHarmonic_combo (c ω) _ (cHarmonic_spanFns (c ω) _ _ hΦω hh) a⟩

end AffineAux

/-- The first paragraph of the proof of Lemma 5.5: almost surely, no element of
`𝒱 = span{1, Φ₁, Φ₂, h}` satisfies (5.1) at a site or (5.2) at a face. -/
theorem no_alt_ae {Λ : ℝ} (hΛ : 1 ≤ Λ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (c : Ω → Pt 2 → Fin 2 → ℝ) (hcm : ∀ x j, Measurable fun ω => c ω x j)
    (h : Ω → Pt 2 → ℝ) (hmeas : ∀ x, Measurable fun ω => h ω x)
    (hbd : ∀ᵐ ω ∂P, CondBounds Λ (c ω)) (hharm : ∀ᵐ ω ∂P, CHarmonic (c ω) (h ω))
    (Φ : Ω → Pt 2 → Fin 2 → ℝ) (hΦm : ∀ x k, Measurable fun ω => Φ ω x k) (hΦ0 : ∀ ω, Φ ω 0 = 0)
    (hΦ : ∀ᵐ ω ∂P, ∀ k, CHarmonic (c ω) (fun x => Φ ω x k))
    (hjoint : ∀ z : Pt 2,
      P.map (fun ω => (shiftC z (c ω), shiftF z (h ω), shiftI z (incrField (Φ ω)))) =
        P.map (fun ω => (c ω, h ω, incrField (Φ ω)))) :
    ∀ᵐ ω ∂P, ∀ a : Fin 4 → ℝ, (∀ x, ¬ AltSite (combo (spanFns (Φ ω) (h ω)) a) x) ∧
      ∀ z, ¬ AltFace (combo (spanFns (Φ ω) (h ω)) a) z := by
  have hrat : ∀ᵐ ω ∂P, ∀ a : Fin 4 → ℚ,
      (∀ x, ¬ AltSite (combo (spanFns (Φ ω) (h ω)) fun i => (a i : ℝ)) x) ∧
        ∀ z, ¬ AltFace (combo (spanFns (Φ ω) (h ω)) fun i => (a i : ℝ)) z :=
    ae_all_iff.2 fun a => AffineAux.ae_no_alt hΛ P c hcm h hmeas hbd hharm Φ hΦm hΦ0 hΦ hjoint
      fun i => (a i : ℝ)
  filter_upwards [hrat] with ω hω
  exact no_alt_of_rat _ hω

namespace AffineAux

lemma restrictMap_apply (f : Fin 4 → Pt 2 → ℝ) {k : ℕ} (Y : Fin k → Pt 2) (a : Fin 4 → ℝ)
    (j : Fin k) : restrictMap f Y a j = combo f a (Y j) := by
  simp [restrictMap, Matrix.mulVec, dotProduct, combo, mul_comm]

/-- If the restriction of `span{f₁, …, f₄}` to four sites had dimension four, some element would
take any prescribed values at them. -/
lemma exists_combo_eq (f : Fin 4 → Pt 2 → ℝ) (Y : Fin 4 → Pt 2)
    (hdim : ¬ Module.finrank ℝ (LinearMap.range (restrictMap f Y)) ≤ 3) (v : Fin 4 → ℝ) :
    ∃ a, ∀ j, combo f a (Y j) = v j := by
  have h1 : Module.finrank ℝ (LinearMap.range (restrictMap f Y)) ≤
      Module.finrank ℝ (Fin 4 → ℝ) := Submodule.finrank_le _
  rw [Module.finrank_fin_fun] at h1
  have htop : LinearMap.range (restrictMap f Y) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; omega)
  have hv : v ∈ LinearMap.range (restrictMap f Y) := htop ▸ Submodule.mem_top
  obtain ⟨a, ha⟩ := hv
  exact ⟨a, fun j => by rw [← restrictMap_apply, ha]⟩

/-- The four neighbours of `x`, in the order of (5.1). -/
def nbPts (x : Pt 2) : Fin 4 → Pt 2 := ![x + e₁, x + e₂, x - e₁, x - e₂]

/-- The weights of the four neighbours of `x` in the average `u(x)` of a `c`-harmonic `u`. -/
def nbWeight (c : Pt 2 → Fin 2 → ℝ) (x : Pt 2) : Fin 4 → ℝ := fun i =>
  ![c x 0, c x 1, c (x - e₁) 0, c (x - e₂) 1] i /
    (c x 0 + c x 1 + c (x - e₁) 0 + c (x - e₂) 1)

/-- A `c`-harmonic function is at `x` the average of its values at the neighbours of `x`. -/
lemma eq_sum_nbWeight (c : Pt 2 → Fin 2 → ℝ) (hc : ∀ x j, 0 < c x j) (u : Pt 2 → ℝ)
    (hu : CHarmonic c u) (x : Pt 2) : u x = ∑ i, nbWeight c x i * u (nbPts x i) := by
  have hW : 0 < c x 0 + c x 1 + c (x - e₁) 0 + c (x - e₂) 1 := by
    have h1 := hc x 0
    have h2 := hc x 1
    have h3 := hc (x - e₁) 0
    have h4 := hc (x - e₂) 1
    linarith
  have h := hu x
  simp only [condLap, StationaryHarmonic.Homogenization.condLap, Fin.sum_univ_two] at h
  simp only [nbWeight, nbPts, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    div_mul_eq_mul_div, ← add_div]
  rw [eq_div_iff hW.ne']
  linear_combination -h

/-- `v ↦ (Σ_i w_i v_i, v)`: the values at `x` and its neighbours from those at the neighbours. -/
def starExt (w : Fin 4 → ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ) where
  toFun v := Fin.cons (∑ i, w i * v i) v
  map_add' v v' := by
    ext j
    refine Fin.cases ?_ (fun i => ?_) j <;> simp [mul_add, sum_add_distrib]
  map_smul' t v := by
    ext j
    refine Fin.cases ?_ (fun i => ?_) j <;> simp [mul_sum, mul_left_comm]

lemma restrictMap_starPts (c : Pt 2 → Fin 2 → ℝ) (hc : ∀ x j, 0 < c x j) (f : Fin 4 → Pt 2 → ℝ)
    (hf : ∀ i, CHarmonic c (f i)) (x : Pt 2) :
    restrictMap f (starPts x) = starExt (nbWeight c x) ∘ₗ restrictMap f (nbPts x) := by
  have hstar : ∀ i : Fin 4, starPts x i.succ = nbPts x i := fun i => by fin_cases i <;> rfl
  refine LinearMap.ext fun a => funext fun j => ?_
  refine Fin.cases ?_ (fun i => ?_) j
  · rw [restrictMap_apply]
    show combo f a x = ∑ i, nbWeight c x i * restrictMap f (nbPts x) a i
    simp only [restrictMap_apply]
    exact eq_sum_nbWeight c hc _ (cHarmonic_combo c f hf a) x
  · rw [restrictMap_apply, hstar]
    show _ = restrictMap f (nbPts x) a i
    rw [restrictMap_apply]

end AffineAux

/-- Step 1: if `f₁, …, f₄` are `c`-harmonic for positive conductances and no element of their span
satisfies (5.1) or (5.2), then the restrictions of the span to the four vertices of a face, and to a
site together with its four neighbours, have dimension at most three. -/
theorem affine_step_1 (c : Pt 2 → Fin 2 → ℝ) (hc : ∀ x j, 0 < c x j) (f : Fin 4 → Pt 2 → ℝ)
    (hf : ∀ i, CHarmonic c (f i))
    (hno : ∀ a : Fin 4 → ℝ, (∀ x, ¬ AltSite (combo f a) x) ∧ ∀ z, ¬ AltFace (combo f a) z) :
    (∀ z, Module.finrank ℝ (LinearMap.range (restrictMap f (faceVertex z))) ≤ 3) ∧
      ∀ x, Module.finrank ℝ (LinearMap.range (restrictMap f (starPts x))) ≤ 3 := by
  constructor
  · -- otherwise some element takes the values `0, 1, 0, 1` around the face, and (5.2) holds
    intro z
    by_contra hdim
    obtain ⟨a, ha⟩ := AffineAux.exists_combo_eq f (faceVertex z) hdim ![0, 1, 0, 1]
    have h0 : combo f a z = 0 := ha 0
    have h1 : combo f a (z + e₁) = 1 := ha 1
    have h2 : combo f a (z + e₁ + e₂) = 0 := ha 2
    have h3 : combo f a (z + e₂) = 1 := ha 3
    refine (hno a).2 z ?_
    refine ⟨?_, ?_, ?_⟩ <;> simp only [h0, h1, h2, h3] <;> norm_num
  · intro x
    -- the restriction to the four neighbours has dimension at most three: otherwise some element
    -- takes the values `0, 1, 0, 1` at them, its value at `x` is in `(0, 1)`, and (5.1) holds
    have hnb : Module.finrank ℝ (LinearMap.range (restrictMap f (AffineAux.nbPts x))) ≤ 3 := by
      by_contra hdim
      obtain ⟨a, ha⟩ := AffineAux.exists_combo_eq f (AffineAux.nbPts x) hdim ![0, 1, 0, 1]
      have h0 : combo f a (x + e₁) = 0 := ha 0
      have h1 : combo f a (x + e₂) = 1 := ha 1
      have h2 : combo f a (x - e₁) = 0 := ha 2
      have h3 : combo f a (x - e₂) = 1 := ha 3
      have hx := AffineAux.eq_sum_nbWeight c hc _ (AffineAux.cHarmonic_combo c f hf a) x
      simp only [ha, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, mul_zero,
        mul_one, zero_add, add_zero, AffineAux.nbWeight, ← add_div] at hx
      have c0 := hc x 0
      have c1 := hc x 1
      have c2 := hc (x - e₁) 0
      have c3 := hc (x - e₂) 1
      have hpos : 0 < combo f a x := by rw [hx]; exact div_pos (by linarith) (by linarith)
      have hlt : combo f a x < 1 := by
        rw [hx, div_lt_one (by linarith)]; linarith
      have key : (0 - combo f a x) * (1 - combo f a x) < 0 :=
        mul_neg_of_neg_of_pos (by linarith) (by linarith)
      refine (hno a).1 x ⟨?_, ?_, ?_⟩
      · rw [h0, h1]; exact key
      · rw [h1, h2, mul_comm]; exact key
      · rw [h2, h3]; exact key
    -- adding `x` does not increase the dimension
    rw [AffineAux.restrictMap_starPts c hc f hf x, LinearMap.range_comp]
    exact (Submodule.finrank_map_le _ _).trans hnb

namespace AffineAux

/-- The restrictions of `1, Φ₁, Φ₂` to three sites with non-collinear images under `Φ` are
linearly independent, hence span all functions on those sites. -/
lemma surjective_restrict_three (Φ : Pt 2 → Fin 2 → ℝ) (h : Pt 2 → ℝ) (p : Fin 3 → Pt 2)
    (hnc : ¬ Collinear3 (Φ (p 0)) (Φ (p 1)) (Φ (p 2))) :
    Function.Surjective (restrictMap (spanFns Φ h) p) := by
  intro v
  obtain ⟨r, hr1, hr2⟩ := Homogenization.SqLat.Aff.cramer
    (X0 := Φ (p 1) 0 - Φ (p 0) 0) (X1 := Φ (p 1) 1 - Φ (p 0) 1)
    (Y0 := Φ (p 2) 0 - Φ (p 0) 0) (Y1 := Φ (p 2) 1 - Φ (p 0) 1) hnc (v 1 - v 0) (v 2 - v 0)
  refine ⟨![v 0 - r 0 * Φ (p 0) 0 - r 1 * Φ (p 0) 1, r 0, r 1, 0], funext fun j => ?_⟩
  rw [restrictMap_apply, combo_spanFns]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, zero_mul, add_zero]
  fin_cases j
  · show _ = v 0
    simp only [Fin.zero_eta]; ring
  · show _ = v 1
    simp only [Fin.mk_one]; linear_combination hr1
  · show _ = v 2
    simp only [Fin.reduceFinMk]; linear_combination hr2

/-- If the restriction of `𝒱` to the sites `Y` has dimension at most three and the restrictions to
three of them span all functions on those three, then an element of `𝒱` that vanishes at the three
sites vanishes on `Y`. -/
lemma vanish_of_three (f : Fin 4 → Pt 2 → ℝ) {k : ℕ} (Y : Fin k → Pt 2) (ι : Fin 3 → Fin k)
    (hdim : Module.finrank ℝ (LinearMap.range (restrictMap f Y)) ≤ 3)
    (hsurj : Function.Surjective (restrictMap f (Y ∘ ι))) (a : Fin 4 → ℝ)
    (ha : ∀ j, combo f a (Y (ι j)) = 0) : ∀ j, combo f a (Y j) = 0 := by
  set R := restrictMap f Y with hR
  set π : (Fin k → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) := LinearMap.funLeft ℝ ℝ ι with hπ
  have hcomp : ∀ b, π (R b) = restrictMap f (Y ∘ ι) b := fun b => funext fun j => by
    rw [restrictMap_apply]
    exact restrictMap_apply f Y b (ι j)
  set ρ := π.domRestrict (LinearMap.range R) with hρdef
  have hρ : Function.Surjective ρ := fun v => by
    obtain ⟨b, hb⟩ := hsurj v
    exact ⟨⟨R b, b, rfl⟩, by rw [← hb, ← hcomp]; rfl⟩
  have h3 : 3 ≤ Module.finrank ℝ (LinearMap.range R) := by
    have := ρ.finrank_range_le
    rwa [LinearMap.range_eq_top.2 hρ, finrank_top, Module.finrank_fin_fun] at this
  have heq : Module.finrank ℝ (LinearMap.range R) = Module.finrank ℝ (Fin 3 → ℝ) := by
    rw [Module.finrank_fin_fun]; omega
  have hinj : Function.Injective ρ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).2 hρ
  have h0 : ρ ⟨R a, a, rfl⟩ = ρ 0 := by
    rw [map_zero]
    show π (R a) = 0
    rw [hcomp]
    funext j
    rw [restrictMap_apply]
    exact ha j
  have hRa : R a = 0 := congrArg Subtype.val (hinj h0)
  intro j
  rw [← restrictMap_apply, ← hR, hRa]
  rfl

/-- The indices, in `faceVertex z`, of the vertex `l` of a face and of its two neighbours on it. -/
def faceIdx : Fin 4 → Fin 3 → Fin 4 := ![![0, 1, 3], ![1, 2, 0], ![2, 3, 1], ![3, 0, 2]]

/-- The indices of the same three sites in `starPts (faceVertex z l)`. -/
def starIdx : Fin 4 → Fin 3 → Fin 5 := ![![0, 1, 2], ![0, 2, 3], ![0, 3, 4], ![0, 4, 1]]

lemma starPts_starIdx (z : Pt 2) (l : Fin 4) (j : Fin 3) :
    starPts (faceVertex z l) (starIdx l j) = faceVertex z (faceIdx l j) := by
  fin_cases l <;> fin_cases j <;> simp [starPts, faceVertex, faceIdx, starIdx] <;> abel

lemma faceIdx_ne (l : Fin 4) : faceIdx l 0 ≠ faceIdx l 1 ∧ faceIdx l 0 ≠ faceIdx l 2 ∧
    faceIdx l 1 ≠ faceIdx l 2 := by
  fin_cases l <;> decide

section Propagation

variable {Φ : Pt 2 → Fin 2 → ℝ} {h : Pt 2 → ℝ}
  (hface : ∀ z, Module.finrank ℝ (LinearMap.range (restrictMap (spanFns Φ h) (faceVertex z))) ≤ 3)
  (hstar : ∀ x, Module.finrank ℝ (LinearMap.range (restrictMap (spanFns Φ h) (starPts x))) ≤ 3)
  (hnc : ∀ z : Pt 2, ∀ l₁ l₂ l₃ : Fin 4, l₁ ≠ l₂ → l₁ ≠ l₃ → l₂ ≠ l₃ →
    ¬ Collinear3 (Φ (faceVertex z l₁)) (Φ (faceVertex z l₂)) (Φ (faceVertex z l₃)))
  (a : Fin 4 → ℝ)

include hnc in
lemma surjective_face (z : Pt 2) (l : Fin 4) :
    Function.Surjective (restrictMap (spanFns Φ h) (faceVertex z ∘ faceIdx l)) :=
  surjective_restrict_three Φ h _
    (hnc z _ _ _ (faceIdx_ne l).1 (faceIdx_ne l).2.1 (faceIdx_ne l).2.2)

include hstar hnc in
/-- An element of `𝒱` that vanishes on a face vanishes on each of its vertices together with their
neighbours. -/
lemma star_of_face (z : Pt 2) (l : Fin 4) (hz : ∀ j, combo (spanFns Φ h) a (faceVertex z j) = 0) :
    ∀ j, combo (spanFns Φ h) a (starPts (faceVertex z l) j) = 0 := by
  have hcomp : starPts (faceVertex z l) ∘ starIdx l = faceVertex z ∘ faceIdx l :=
    funext (starPts_starIdx z l)
  refine vanish_of_three _ _ (starIdx l) (hstar _) ?_ a fun j => ?_
  · rw [hcomp]; exact surjective_face hnc z l
  · rw [starPts_starIdx]; exact hz _

include hface hnc in
/-- An element of `𝒱` that vanishes at a site and its neighbours vanishes on every face containing
the site. -/
lemma face_of_star (z : Pt 2) (l : Fin 4)
    (hs : ∀ j, combo (spanFns Φ h) a (starPts (faceVertex z l) j) = 0) :
    ∀ j, combo (spanFns Φ h) a (faceVertex z j) = 0 := by
  refine vanish_of_three _ _ (faceIdx l) (hface z) (surjective_face hnc z l) a fun j => ?_
  rw [← starPts_starIdx]
  exact hs _

include hface hstar hnc in
/-- Agreement propagates from a face to the faces next to it, and so to every face. -/
lemma vanish_everywhere (h0 : ∀ j, combo (spanFns Φ h) a (faceVertex 0 j) = 0) (x : Pt 2) :
    combo (spanFns Φ h) a x = 0 := by
  let Z : Pt 2 → Prop := fun z => ∀ j, combo (spanFns Φ h) a (faceVertex z j) = 0
  -- from the face `z` to a face `w` through a common vertex
  have move : ∀ z w : Pt 2, ∀ l m : Fin 4, faceVertex w m = faceVertex z l → Z z → Z w := by
    intro z w l m hv hz
    refine face_of_star hface hnc a w m ?_
    rw [hv]
    exact star_of_face hstar hnc a z l hz
  have right : ∀ z, Z z → Z (z + e₁) := fun z =>
    move z (z + e₁) 1 0 (by simp [faceVertex])
  have left : ∀ z, Z z → Z (z - e₁) := fun z =>
    move z (z - e₁) 0 1 (by simp [faceVertex])
  have up : ∀ z, Z z → Z (z + e₂) := fun z =>
    move z (z + e₂) 3 0 (by simp [faceVertex])
  have down : ∀ z, Z z → Z (z - e₂) := fun z =>
    move z (z - e₂) 0 3 (by simp [faceVertex])
  have line : ∀ e : Pt 2, (∀ z, Z z → Z (z + e)) → (∀ z, Z z → Z (z - e)) →
      ∀ (n : ℤ) (w : Pt 2), Z w → Z (w + n • e) := by
    intro e hp hm n w hw
    induction n using Int.induction_on with
    | zero => simpa using hw
    | succ k ih => rw [add_zsmul, one_zsmul, ← add_assoc]; exact hp _ ih
    | pred k ih => rw [sub_zsmul, one_zsmul, ← add_assoc, ← sub_eq_add_neg]; exact hm _ ih
  have hx : x = (0 + x 0 • e₁) + x 1 • e₂ := by
    ext k; fin_cases k <;> simp [unitVec]
  have hZ : Z x := by
    rw [hx]
    exact line e₂ up down _ _ (line e₁ right left _ _ h0)
  exact hZ 0

end Propagation

end AffineAux

/-- Step 2: if the restrictions of `𝒱` to faces and to sites with their neighbours have dimension
at most three, and no three vertices of a face have collinear images under `Φ` (Lemma 5.4), then
`h = s · Φ + h(0)` for some `s ∈ ℝ²`. -/
theorem affine_step_2 (Φ : Pt 2 → Fin 2 → ℝ) (h : Pt 2 → ℝ) (hΦ0 : Φ 0 = 0)
    (hface : ∀ z, Module.finrank ℝ (LinearMap.range (restrictMap (spanFns Φ h) (faceVertex z))) ≤ 3)
    (hstar : ∀ x, Module.finrank ℝ (LinearMap.range (restrictMap (spanFns Φ h) (starPts x))) ≤ 3)
    (hnc : ∀ z : Pt 2, ∀ l₁ l₂ l₃ : Fin 4, l₁ ≠ l₂ → l₁ ≠ l₃ → l₂ ≠ l₃ →
      ¬ Collinear3 (Φ (faceVertex z l₁)) (Φ (faceVertex z l₂)) (Φ (faceVertex z l₃))) :
    ∃ s : Fin 2 → ℝ, ∀ x, h x = s 0 * Φ x 0 + s 1 * Φ x 1 + h 0 := by
  -- choose `s` such that `g = h - s · Φ - h(0)` vanishes at `0`, `e₁` and `e₂`
  have h00 : ∀ k, Φ 0 k = 0 := fun k => by rw [hΦ0]; rfl
  have hD : Φ e₁ 0 * Φ e₂ 1 - Φ e₁ 1 * Φ e₂ 0 ≠ 0 := by
    have := hnc 0 0 1 3 (by decide) (by decide) (by decide)
    simpa [faceVertex, Collinear3, StationaryHarmonic.Homogenization.Collinear3, h00] using this
  obtain ⟨s, hs1, hs2⟩ := Homogenization.SqLat.Aff.cramer hD (h e₁ - h 0) (h e₂ - h 0)
  set a : Fin 4 → ℝ := ![-h 0, -s 0, -s 1, 1] with ha
  have hg : ∀ y, combo (spanFns Φ h) a y = h y - (s 0 * Φ y 0 + s 1 * Φ y 1) - h 0 := by
    intro y
    rw [AffineAux.combo_spanFns]
    simp only [ha, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    ring
  -- `g` vanishes on the face `[0, 1]²`
  have h0 : ∀ j, combo (spanFns Φ h) a (faceVertex 0 j) = 0 := by
    refine AffineAux.vanish_of_three _ _ (AffineAux.faceIdx 0) (hface 0)
      (AffineAux.surjective_face hnc 0 0) a fun j => ?_
    rw [hg]
    fin_cases j
    · show h (0 : Pt 2) - (s 0 * Φ 0 0 + s 1 * Φ 0 1) - h 0 = 0
      rw [h00, h00]; ring
    · have e : faceVertex 0 (AffineAux.faceIdx 0 1) = e₁ := by
        simp [AffineAux.faceIdx, faceVertex]
      show h (faceVertex 0 (AffineAux.faceIdx 0 1)) - (s 0 * Φ (faceVertex 0
        (AffineAux.faceIdx 0 1)) 0 + s 1 * Φ (faceVertex 0 (AffineAux.faceIdx 0 1)) 1) - h 0 = 0
      rw [e]; linear_combination -hs1
    · have e : faceVertex 0 (AffineAux.faceIdx 0 2) = e₂ := by
        simp [AffineAux.faceIdx, faceVertex]
      show h (faceVertex 0 (AffineAux.faceIdx 0 2)) - (s 0 * Φ (faceVertex 0
        (AffineAux.faceIdx 0 2)) 0 + s 1 * Φ (faceVertex 0 (AffineAux.faceIdx 0 2)) 1) - h 0 = 0
      rw [e]; linear_combination -hs2
  -- so `g = 0` on `ℤ²`
  refine ⟨s, fun x => ?_⟩
  have hx := AffineAux.vanish_everywhere hface hstar hnc a h0 x
  rw [hg] at hx
  linarith

/-- **Lemma 5.5.** Almost surely there is `s ∈ ℝ²` such that `h(x) = s · Φ(x) + h(0)` for every
`x ∈ ℤ²`. -/
theorem lemma_5_5 {Λ : ℝ} (hΛ : 1 ≤ Λ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (c : Ω → Pt 2 → Fin 2 → ℝ) (hcm : ∀ x j, Measurable fun ω => c ω x j)
    (h : Ω → Pt 2 → ℝ) (hmeas : ∀ x, Measurable fun ω => h ω x)
    (hbd : ∀ᵐ ω ∂P, CondBounds Λ (c ω)) (hharm : ∀ᵐ ω ∂P, CHarmonic (c ω) (h ω))
    (Φ : Ω → Pt 2 → Fin 2 → ℝ) (hΦm : ∀ x k, Measurable fun ω => Φ ω x k) (hΦ0 : ∀ ω, Φ ω 0 = 0)
    (hΦ : ∀ᵐ ω ∂P, ∀ k, CHarmonic (c ω) (fun x => Φ ω x k))
    (hjoint : ∀ z : Pt 2,
      P.map (fun ω => (shiftC z (c ω), shiftF z (h ω), shiftI z (incrField (Φ ω)))) =
        P.map (fun ω => (c ω, h ω, incrField (Φ ω))))
    (hsub : ∀ᵐ ω ∂P, Sublinear (Φ ω)) :
    ∀ᵐ ω ∂P, ∃ a : Fin 2 → ℝ, ∀ x, h ω x = a 0 * Φ ω x 0 + a 1 * Φ ω x 1 + h ω 0 := by
  filter_upwards [no_alt_ae hΛ P c hcm h hmeas hbd hharm Φ hΦm hΦ0 hΦ hjoint,
    lemma_5_4 hΛ P c Φ hbd hΦ hsub, hbd, hharm, hΦ] with ω hno hnc hb hh hΦω
  have hstep1 := affine_step_1 (c ω) (AffineAux.pos_of_condBounds hΛ hb) (spanFns (Φ ω) (h ω))
    (AffineAux.cHarmonic_spanFns (c ω) _ _ hΦω hh) hno
  exact affine_step_2 (Φ ω) (h ω) (hΦ0 ω) hstep1.1 hstep1.2 hnc

namespace AffineAux

/-- "By stationarity, the left side tends to `0` in probability": for a jointly stationary `(c, h)`,
the probability that `|h(m e_i) - h(0)| > m / (k + 1)` for all `m ≥ M` is zero. -/
lemma measure_incr_large_eq_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (c : Ω → Pt 2 → Fin 2 → ℝ) (hcm : ∀ x j, Measurable fun ω => c ω x j)
    (h : Ω → Pt 2 → ℝ) (hmeas : ∀ x, Measurable fun ω => h ω x)
    (hjoint : ∀ z : Pt 2, P.map (fun ω => (shiftC z (c ω), shiftF z (h ω))) =
      P.map (fun ω => (c ω, h ω))) (i : Fin 2) (k M : ℕ) :
    P {ω | ∀ m ≥ M, 1 / ((k : ℝ) + 1) * m < |h ω ((m : ℤ) • unitVec i) - h ω 0|} = 0 := by
  -- the law of `h(x)` is that of `h(0)`
  have hlaw : ∀ (x : Pt 2) (r : ℝ), P {ω | r < |h ω x|} = P {ω | r < |h ω 0|} := by
    intro x r
    have hS : MeasurableSet {q : (Pt 2 → Fin 2 → ℝ) × (Pt 2 → ℝ) | r < |q.2 0|} :=
      measurableSet_lt measurable_const
        (continuous_abs.measurable.comp ((measurable_pi_apply 0).comp measurable_snd))
    have hT : Measurable fun ω => (shiftC x (c ω), shiftF x (h ω)) :=
      (measurable_pi_lambda _ fun y => measurable_pi_lambda _ fun j => hcm _ _).prodMk
        (measurable_pi_lambda _ fun y => hmeas _)
    have hT0 : Measurable fun ω => (c ω, h ω) :=
      (measurable_pi_lambda _ fun y => measurable_pi_lambda _ fun j => hcm _ _).prodMk
        (measurable_pi_lambda _ fun y => hmeas _)
    have := congrArg (fun μ => μ {q : (Pt 2 → Fin 2 → ℝ) × (Pt 2 → ℝ) | r < |q.2 0|}) (hjoint x)
    simp only [Measure.map_apply hT hS, Measure.map_apply hT0 hS] at this
    simpa [Set.preimage_setOf_eq, shiftF] using this
  -- `P(|h(0)| > n) → 0`
  have hs_meas : ∀ n : ℕ, MeasurableSet {ω | (n : ℝ) < |h ω 0|} := fun n =>
    measurableSet_lt measurable_const (continuous_abs.measurable.comp (hmeas 0))
  have hs_anti : Antitone fun n : ℕ => {ω | (n : ℝ) < |h ω 0|} := fun n n' hnn' ω hω => by
    simp only [Set.mem_setOf_eq] at hω ⊢
    exact lt_of_le_of_lt (by exact_mod_cast hnn') hω
  have hs_inter : (⋂ n : ℕ, {ω | (n : ℝ) < |h ω 0|}) = ∅ := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_forall,
      not_lt]
    exact exists_nat_ge _
  have hs_tend : Tendsto (fun n : ℕ => P {ω | (n : ℝ) < |h ω 0|}) atTop (nhds 0) := by
    have := tendsto_measure_iInter_atTop (μ := P) (fun n => (hs_meas n).nullMeasurableSet) hs_anti
      ⟨0, measure_ne_top _ _⟩
    rw [hs_inter, measure_empty] at this
    exact this
  -- the set is contained in `{|h(m e_i)| > n} ∪ {|h(0)| > n}` for `m` large
  have hle : ∀ n : ℕ, P {ω | ∀ m ≥ M, 1 / ((k : ℝ) + 1) * m < |h ω ((m : ℤ) • unitVec i) - h ω 0|} ≤
      P {ω | (n : ℝ) < |h ω 0|} + P {ω | (n : ℝ) < |h ω 0|} := by
    intro n
    set m := max M (2 * n * (k + 1)) with hmdef
    have hsub : {ω | ∀ m ≥ M, 1 / ((k : ℝ) + 1) * m < |h ω ((m : ℤ) • unitVec i) - h ω 0|} ⊆
        {ω | (n : ℝ) < |h ω ((m : ℤ) • unitVec i)|} ∪ {ω | (n : ℝ) < |h ω 0|} := by
      intro ω hω
      have hωm := hω m (le_max_left _ _)
      by_contra hcon
      simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_lt] at hcon
      have hd : |h ω ((m : ℤ) • unitVec i) - h ω 0| ≤ 2 * n :=
        (abs_sub _ _).trans (by linarith [hcon.1, hcon.2])
      have h2n : (2 * n : ℝ) ≤ 1 / ((k : ℝ) + 1) * m := by
        have hm' : ((2 * n * (k + 1) : ℕ) : ℝ) ≤ m := by exact_mod_cast le_max_right _ _
        push_cast at hm'
        rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
        linarith
      linarith
    calc P {ω | ∀ m ≥ M, 1 / ((k : ℝ) + 1) * m < |h ω ((m : ℤ) • unitVec i) - h ω 0|}
        ≤ P ({ω | (n : ℝ) < |h ω ((m : ℤ) • unitVec i)|} ∪ {ω | (n : ℝ) < |h ω 0|}) :=
          measure_mono hsub
      _ ≤ P {ω | (n : ℝ) < |h ω ((m : ℤ) • unitVec i)|} + P {ω | (n : ℝ) < |h ω 0|} :=
          measure_union_le _ _
      _ = P {ω | (n : ℝ) < |h ω 0|} + P {ω | (n : ℝ) < |h ω 0|} := by rw [hlaw]
  have ht2 : Tendsto (fun n : ℕ => P {ω | (n : ℝ) < |h ω 0|} + P {ω | (n : ℝ) < |h ω 0|})
      atTop (nhds 0) := by
    simpa using hs_tend.add hs_tend
  exact le_antisymm (ge_of_tendsto' ht2 hle) zero_le

end AffineAux

/-- Proof of Theorem 1.5, Step 2: `h` is constant when `(a, h)` is jointly stationary. -/
theorem theorem_1_5_step_2 {Λ : ℝ} (hΛ : 1 ≤ Λ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (c : Ω → Pt 2 → Fin 2 → ℝ) (hcm : ∀ x j, Measurable fun ω => c ω x j)
    (h : Ω → Pt 2 → ℝ) (hmeas : ∀ x, Measurable fun ω => h ω x)
    (hjoint : ∀ z : Pt 2, P.map (fun ω => (shiftC z (c ω), shiftF z (h ω))) =
      P.map (fun ω => (c ω, h ω)))
    (hch : ∀ᵐ ω ∂P, CondBounds Λ (c ω) ∧ CHarmonic (c ω) (h ω)) :
    ∀ᵐ ω ∂P, ∀ x, h ω x = h ω 0 := by
  have hbd : ∀ᵐ ω ∂P, CondBounds Λ (c ω) := hch.mono fun ω hω => hω.1
  have hharm : ∀ᵐ ω ∂P, CHarmonic (c ω) (h ω) := hch.mono fun ω hω => hω.2
  -- the harmonic coordinates (Lemma 5.2) and `h = s · Φ + h(0)` (Lemma 5.5)
  obtain ⟨Φ, hΦm, hΦ0, hΦh, hΦj, hΦs⟩ := lemma_5_2 hΛ P c hcm h hmeas hjoint hbd
  have haff := lemma_5_5 hΛ P c hcm h hmeas hbd hharm Φ hΦm hΦ0 hΦh hΦj hΦs
  -- the left side of `(h(m e_i) - h(0))/m = s · Φ(m e_i)/m` tends to `0` in probability
  have hN : ∀ᵐ ω ∂P, ∀ (i : Fin 2) (k M : ℕ), ω ∉
      {ω | ∀ m ≥ M, 1 / ((k : ℝ) + 1) * m < |h ω ((m : ℤ) • unitVec i) - h ω 0|} := by
    simp only [ae_all_iff]
    intro i k M
    exact measure_eq_zero_iff_ae_notMem.1
      (AffineAux.measure_incr_large_eq_zero P c hcm h hmeas hjoint i k M)
  -- the right side tends to `s_i` by (5.3), so `s = 0`
  filter_upwards [haff, hΦs, hN] with ω ⟨s, hs⟩ hsubω hNω
  have hs0 : ∀ i, s i = 0 := by
    intro i
    by_contra hsi
    obtain ⟨k, M, hkM⟩ := Homogenization.SqLat.Thm.slope_lower (Φ ω) hsubω s i hsi
    apply hNω i k M
    intro m hm
    have := hkM m hm
    rw [hs ((m : ℤ) • unitVec i), add_sub_cancel_right]
    exact this
  intro x
  rw [hs x, hs0 0, hs0 1]
  ring

/-- **Theorem 1.5.** -/
theorem theorem_1_5_a_polygons {Λ : ℝ} (hΛ : 1 ≤ Λ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (c : Ω → Pt 2 → Fin 2 → ℝ) (hcm : ∀ x j, Measurable fun ω => c ω x j)
    (h : Ω → Pt 2 → ℝ) (hmeas : ∀ x, Measurable fun ω => h ω x)
    (hstat : ∀ y : Pt 2, P.map (fun ω x => h ω (x + y)) = P.map h)
    (hch : ∀ᵐ ω ∂P, CondBounds Λ (c ω) ∧ CHarmonic (c ω) (h ω)) :
    ∀ᵐ ω ∂P, ∀ x, h ω x = h ω 0 := by
  -- Step 1: a jointly stationary pair `Q` whose second marginal is the law of `h`
  obtain ⟨Q, hQp, hQinv, hQgood, hQsnd⟩ :=
    Homogenization.joint_stationary_reduction hΛ P c hcm h hmeas hstat hch
  -- Step 2
  have hQconst : ∀ᵐ q ∂Q, ∀ x, q.2 x = q.2 0 :=
    theorem_1_5_step_2 hΛ Q (fun q => q.1)
      (fun x j => (measurable_pi_apply j).comp ((measurable_pi_apply x).comp measurable_fst))
      (fun q => q.2) (fun x => (measurable_pi_apply x).comp measurable_snd)
      (fun z => (hQinv z).trans Measure.map_id'.symm) hQgood
  -- back to `P`, through `Q.map Prod.snd = P.map h`
  have hhm : Measurable h := measurable_pi_lambda _ hmeas
  have hS : MeasurableSet {f : Pt 2 → ℝ | ∀ x, f x = f 0} := by
    simp only [Set.setOf_forall]
    exact MeasurableSet.iInter fun x =>
      measurableSet_eq_fun (measurable_pi_apply x) (measurable_pi_apply 0)
  have h1 : ∀ᵐ f ∂(Q.map Prod.snd), ∀ x, f x = f 0 :=
    (ae_map_iff measurable_snd.aemeasurable hS).2 hQconst
  rw [hQsnd] at h1
  exact (ae_map_iff hhm.aemeasurable hS).1 h1

end StationaryHarmonic.Lattice
