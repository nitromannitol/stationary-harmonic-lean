import StationaryHarmonic.Lattice.PlanarPeriodic.CoreGraph
import StationaryHarmonic.Lattice.PlanarPeriodic.CorrOsc

/-!
# The 3-connected core: the reduced conductances

On a component `W` of the non-core vertices (finite, with one or two attachments), the harmonic
measure `hmeas W c x` of an attachment `x` is the function harmonic at the vertices of `W`, equal
to `1` at `x` and to `0` at the other vertices outside `W`; it is given by the Laplacian of `G` on
`W` with Dirichlet conditions, `h = (det A)⁻¹ • adj(A) b` (so it is measurable in `c`), and for
positive symmetric conductances it is the unique such function (maximum principle). The effective
conductance `ceff W c x` is its flux at `x`.

The reduced conductance of the core edge `{x, y}` is
`red0 c x y = c x y 1[x ∼ y] + Σ_{W attached at x and y} ceff W c x`;
`red c x y` evaluates it at the representative of `x`, so it is equivariant by construction, and it
equals `red0 c x y` for positive symmetric conductances. A harmonic function of `G` restricts to a
harmonic function of the core for `red0 c` (flux of a component: `ceff (f y - f x)`, or `0` for a
component attached only at `x`), and vanishes if it vanishes on the core.
-/

noncomputable section

open Finset Matrix

namespace StationaryHarmonic.Lattice.PlanarPeriodic.CoreAux

open CorrAux

variable {V : Type} (G : PeriodicPlaneGraph V)

open Classical in
/-- The component of `w` as a finset. -/
def compF (w : V) : Finset V := if h : (comp G w).Finite then h.toFinset else ∅

open Classical in
/-- The Laplacian of `G` on `W` with Dirichlet conditions outside `W`. -/
def lapW (W : Finset V) (c : V → V → ℝ) : Matrix W W ℝ := fun i j =>
  if i = j then ∑ u ∈ G.graph.neighborFinset i.1, c i.1 u
  else if G.graph.Adj i.1 j.1 then - c i.1 j.1 else 0

open Classical in
/-- The boundary data of the harmonic measure of `x`. -/
def bdW (W : Finset V) (c : V → V → ℝ) (x : V) : W → ℝ := fun i =>
  if G.graph.Adj i.1 x ∧ x ∉ W then c i.1 x else 0

open Classical in
/-- The harmonic measure of `x` on `W`. -/
def hmeas (W : Finset V) (c : V → V → ℝ) (x : V) : V → ℝ := fun v =>
  if hv : v ∈ W then
    ((lapW G W c).det⁻¹ • ((lapW G W c).adjugate *ᵥ bdW G W c x)) ⟨v, hv⟩
  else if v = x then 1 else 0

open Classical in
/-- The effective conductance of `W` at `x`: the flux of the harmonic measure of `x`. -/
def ceff (W : Finset V) (c : V → V → ℝ) (x : V) : ℝ :=
  ∑ u ∈ G.graph.neighborFinset x, if u ∈ W then c x u * (1 - hmeas G W c x u) else 0

open Classical in
/-- The components attached at `x` and `y`. -/
def compsAt (x y : V) : Finset (Finset V) :=
  ((G.graph.neighborFinset x).filter fun w => ¬ IsCore G w ∧ y ∈ att G w).image (compF G)

open Classical in
/-- The reduced conductance of `{x, y}`. -/
def red0 (c : V → V → ℝ) (x y : V) : ℝ :=
  (if G.graph.Adj x y then c x y else 0) + ∑ W ∈ compsAt G x y, ceff G W c x

/-- The reduced conductance, evaluated at the representative of `x`. -/
def red (c : V → V → ℝ) (x y : V) : ℝ :=
  red0 G (shiftCond G (zc G x) c) (rep G x) (G.shift (-zc G x) y)

variable {G}

/-- Positive symmetric conductances on the edges of `G`. -/
def PosC (c : V → V → ℝ) : Prop := ∀ v w, G.graph.Adj v w → 0 < c v w ∧ c v w = c w v

theorem red_shift (a : Pt 2) (c : V → V → ℝ) (x y : V) :
    red G (shiftCond G a c) x y = red G c (G.shift a x) (G.shift a y) := by
  unfold red
  rw [shiftCond_shiftCond, rep_shift, zc_shift, add_comm (zc G x) a, ← G.shift_add,
    show -(a + zc G x) + a = -zc G x by abel]

theorem measurable_lapW (W : Finset V) (i j : W) :
    Measurable fun c : V → V → ℝ => lapW G W c i j := by
  classical
  unfold lapW
  split_ifs
  · exact Finset.measurable_sum _ fun u _ => (measurable_pi_apply u).comp (measurable_pi_apply i.1)
  · have h : Measurable fun c : V → V → ℝ => c i.1 j.1 :=
      (measurable_pi_apply j.1).comp (measurable_pi_apply i.1)
    exact h.neg
  · exact measurable_const

theorem measurable_hmeas (W : Finset V) (x u : V) :
    Measurable fun c : V → V → ℝ => hmeas G W c x u := by
  classical
  letI : MeasurableSpace (Matrix W W ℝ) := MeasurableSpace.pi
  haveI : BorelSpace (Matrix W W ℝ) := inferInstanceAs (BorelSpace (W → W → ℝ))
  have hA : Measurable fun c : V → V → ℝ => lapW G W c :=
    measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => measurable_lapW W i j
  have hdet : Measurable fun c : V → V → ℝ => (lapW G W c).det :=
    (continuous_id.matrix_det).measurable.comp hA
  have hadj : ∀ i j : W, Measurable fun c : V → V → ℝ => (lapW G W c).adjugate i j := fun i j =>
    ((continuous_apply j).comp ((continuous_apply i).comp continuous_id.matrix_adjugate)).measurable.comp hA
  have hb : ∀ j : W, Measurable fun c : V → V → ℝ => bdW G W c x j := fun j => by
    unfold bdW; split_ifs
    · exact (measurable_pi_apply x).comp (measurable_pi_apply j.1)
    · exact measurable_const
  unfold hmeas
  split_ifs with hu
  · simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    exact hdet.inv.mul (Finset.measurable_sum _ fun j _ => (hadj _ j).mul (hb j))
  · exact measurable_const
  · exact measurable_const

theorem measurable_red0 (x y : V) : Measurable fun c : V → V → ℝ => red0 G c x y := by
  classical
  unfold red0
  refine Measurable.add ?_ (Finset.measurable_sum _ fun W _ => ?_)
  · split_ifs
    · exact (measurable_pi_apply y).comp (measurable_pi_apply x)
    · exact measurable_const
  · unfold ceff
    refine Finset.measurable_sum _ fun u _ => ?_
    split_ifs
    · have h1 := measurable_hmeas (G := G) W x u
      have h2 : Measurable fun c : V → V → ℝ => c x u :=
        (measurable_pi_apply u).comp (measurable_pi_apply x)
      have h3 : Measurable fun c : V → V → ℝ => 1 - hmeas G W c x u := measurable_const.sub h1
      exact h2.mul h3
    · exact measurable_const

theorem measurable_red (x y : V) : Measurable fun c : V → V → ℝ => red G c x y :=
  (measurable_red0 _ _).comp (measurable_shiftCond G _)

open Classical in
/-- The Dirichlet Laplacian applied to the restriction of `g`: the boundary terms minus the
Laplacian of `g`. -/
theorem lapW_mulVec (W : Finset V) (c : V → V → ℝ) (g : V → ℝ) {v : V} (hv : v ∈ W) :
    (lapW G W c *ᵥ fun i => g i.1) ⟨v, hv⟩ =
      (∑ u ∈ G.graph.neighborFinset v, if u ∈ W then 0 else c v u * g u) -
        ∑ u ∈ G.graph.neighborFinset v, c v u * (g u - g v) := by
  set S := ∑ u ∈ G.graph.neighborFinset v, c v u
  have h1 : (lapW G W c *ᵥ fun i => g i.1) ⟨v, hv⟩ =
      ∑ u ∈ W, ((if v = u then S * g u else 0) + (if G.graph.Adj v u then - c v u * g u else 0)) := by
    simp only [Matrix.mulVec, dotProduct]
    rw [← Finset.sum_coe_sort W]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [lapW, Subtype.ext_iff]
    by_cases hj : v = j.1
    · rw [if_pos hj, if_pos hj, if_neg (by rw [← hj]; exact G.graph.loopless.irrefl v), add_zero]
    · rw [if_neg hj, if_neg hj]; split_ifs <;> ring
  have h2 : ∑ u ∈ W, (if v = u then S * g u else 0) = S * g v := by
    rw [Finset.sum_ite_eq]; simp [hv]
  have h3 : ∑ u ∈ W, (if G.graph.Adj v u then - c v u * g u else 0) =
      - ∑ u ∈ G.graph.neighborFinset v, if u ∈ W then c v u * g u else 0 := by
    rw [← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr ?_ fun _ _ => by ring
    ext u; simp [and_comm]
  rw [h1, Finset.sum_add_distrib, h2, h3]
  have h4 : ∑ u ∈ G.graph.neighborFinset v, c v u * (g u - g v) =
      (∑ u ∈ G.graph.neighborFinset v, if u ∈ W then c v u * g u else 0) +
      (∑ u ∈ G.graph.neighborFinset v, if u ∈ W then 0 else c v u * g u) - S * g v := by
    rw [← Finset.sum_add_distrib, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    split_ifs <;> ring
  rw [h4]; ring

theorem mem_compF {w v : V} (hw : ¬ IsCore G w) : v ∈ compF G w ↔ v ∈ comp G w := by
  classical
  simp only [compF, dif_pos (comp_finite hw), Set.Finite.mem_toFinset]

theorem att_of_boundary {w v u : V} (hw : ¬ IsCore G w) (hv : v ∈ compF G w)
    (hvu : G.graph.Adj v u) (hu : u ∉ compF G w) : u ∈ att G w := by
  rw [mem_compF hw] at hv hu
  by_cases hcu : IsCore G u
  · exact ⟨hcu, v, hv, hvu⟩
  · exact absurd (mem_comp_of_adj hv hvu hcu) hu

theorem att_not_mem {w x : V} (hw : ¬ IsCore G w) (hx : x ∈ att G w) : x ∉ compF G w := by
  rw [mem_compF hw]; intro h; exact not_core_of_mem_comp h hx.1

/-- **Uniqueness on a component** (maximum principle). -/
theorem comp_uniq {c : V → V → ℝ} (hc : PosC (G := G) c) {w : V} (hw : ¬ IsCore G w) {g : V → ℝ}
    (hg : ∀ v ∈ compF G w, ∑ u ∈ G.graph.neighborFinset v, c v u * (g u - g v) = 0)
    (h0 : ∀ x ∈ att G w, g x = 0) : ∀ v ∈ compF G w, g v = 0 := by
  obtain ⟨x₀, hx₀⟩ := att_nonempty hw
  have hout : ∃ v, v ∉ compF G w := ⟨x₀, att_not_mem hw hx₀⟩
  have hpos : ∀ x y, G.graph.Adj x y → 0 < c x y := fun x y h => (hc x y h).1
  have bound : ∀ g : V → ℝ, (∀ v ∈ compF G w, ∑ u ∈ G.graph.neighborFinset v, c v u * (g u - g v) = 0) →
      (∀ x ∈ att G w, g x = 0) → ∀ v ∈ compF G w, g v ≤ 0 := by
    intro g hg h0 v hv
    obtain ⟨y, hy, ⟨z, hz, hzy⟩, hle⟩ := max_princ G.connected hpos hg hout hv
    rw [h0 y (att_of_boundary hw hz hzy hy)] at hle
    exact hle
  intro v hv
  have h1 := bound g hg h0 v hv
  have h2 := bound (fun u => - g u) (fun v hv => by
      have := hg v hv
      calc ∑ u ∈ G.graph.neighborFinset v, c v u * (-g u - -g v)
          = - ∑ u ∈ G.graph.neighborFinset v, c v u * (g u - g v) := by
            rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = 0 := by rw [this, neg_zero])
    (fun x hx => by simp [h0 x hx]) v hv
  linarith

open Classical in
theorem lapW_det_ne {c : V → V → ℝ} (hc : PosC (G := G) c) {w : V} (hw : ¬ IsCore G w) :
    (lapW G (compF G w) c).det ≠ 0 := by
  classical
  set W := compF G w
  intro hdet
  obtain ⟨g, hg0, hg⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  set ext : V → ℝ := fun v => if hv : v ∈ W then g ⟨v, hv⟩ else 0
  have hext : (fun i : W => ext i.1) = g := by funext i; simp [ext, i.2]
  have hharm : ∀ v ∈ W, ∑ u ∈ G.graph.neighborFinset v, c v u * (ext u - ext v) = 0 := by
    intro v hv
    have := lapW_mulVec (G := G) W c ext hv
    rw [hext, hg] at this
    have hb : (∑ u ∈ G.graph.neighborFinset v, if u ∈ W then 0 else c v u * ext u) = 0 :=
      Finset.sum_eq_zero fun u _ => by split_ifs with hu <;> simp [ext, hu]
    rw [hb] at this
    simpa using this.symm
  have hz := comp_uniq hc hw hharm (fun x hx => by
    have : x ∉ W := att_not_mem hw hx
    simp only [ext, dif_neg this])
  apply hg0
  funext i
  have := hz i.1 i.2
  simpa [ext, i.2] using this

open Classical in
/-- **The harmonic measure is harmonic on the component.** -/
theorem hmeas_harm {c : V → V → ℝ} (hc : PosC (G := G) c) {w x : V} (hw : ¬ IsCore G w) : ∀ v ∈ compF G w, ∑ u ∈ G.graph.neighborFinset v,
      c v u * (hmeas G (compF G w) c x u - hmeas G (compF G w) c x v) = 0 := by
  set W := compF G w
  set A := lapW G W c
  set b := bdW G W c x
  set H := hmeas G W c x
  have hdet := lapW_det_ne hc hw
  have hsol : A *ᵥ (A.det⁻¹ • (A.adjugate *ᵥ b)) = b := by
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
      Matrix.one_mulVec, smul_smul, inv_mul_cancel₀ hdet, one_smul]
  have hHW : (fun i : W => H i.1) = A.det⁻¹ • (A.adjugate *ᵥ b) := by
    funext i; simp only [H, hmeas, dif_pos i.2]; rfl
  intro v hv
  have h1 := lapW_mulVec (G := G) W c H hv
  rw [hHW, hsol] at h1
  have h2 : (∑ u ∈ G.graph.neighborFinset v, if u ∈ W then 0 else c v u * H u) = b ⟨v, hv⟩ := by
    have : ∀ u ∈ G.graph.neighborFinset v, (if u ∈ W then 0 else c v u * H u) =
        if u = x then (if x ∈ W then 0 else c v x) else 0 := by
      intro u _
      by_cases hu : u ∈ W
      · rw [if_pos hu]
        by_cases hux : u = x
        · rw [if_pos hux, if_pos (hux ▸ hu)]
        · rw [if_neg hux]
      · rw [if_neg hu]
        simp only [H, hmeas, dif_neg hu]
        split_ifs with hux <;> simp_all
    rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
    simp only [b, bdW, SimpleGraph.mem_neighborFinset]
    by_cases hvx : G.graph.Adj v x <;> by_cases hxW : x ∈ W <;> simp [hvx, hxW]
  rw [h2] at h1
  linarith

open Classical in
theorem hmeas_off {W : Finset V} {c : V → V → ℝ} {x v : V} (hv : v ∉ W) :
    hmeas G W c x v = if v = x then 1 else 0 := by
  classical
  simp only [hmeas, dif_neg hv]

open Classical in
/-- **The flux of a component attached at `x` and `y`.** -/
theorem flux_live {c : V → V → ℝ} (hc : PosC (G := G) c) {w x y : V} (hw : ¬ IsCore G w)
    (hx : x ∈ att G w) (hy : y ∈ att G w) (hxy : x ≠ y)
    (hatt : ∀ z ∈ att G w, z = x ∨ z = y) {f : V → ℝ} (hf : GraphHarmonic G.graph c f) :
    (∑ u ∈ G.graph.neighborFinset x, if u ∈ compF G w then c x u * (f u - f x) else 0) =
      ceff G (compF G w) c x * (f y - f x) := by
  classical
  set W := compF G w
  set H := hmeas G W c x
  set g : V → ℝ := fun v => f v - f y - (f x - f y) * H v
  have hHx : H x = 1 := by
    show hmeas G W c x x = 1; rw [hmeas_off (att_not_mem hw hx), if_pos rfl]
  have hHy : H y = 0 := by
    show hmeas G W c x y = 0; rw [hmeas_off (att_not_mem hw hy), if_neg hxy.symm]
  have hg : ∀ v ∈ W, ∑ u ∈ G.graph.neighborFinset v, c v u * (g u - g v) = 0 := by
    intro v hv
    have h1 := hf v
    have h2 := hmeas_harm (x := x) hc hw v hv
    calc ∑ u ∈ G.graph.neighborFinset v, c v u * (g u - g v)
        = ∑ u ∈ G.graph.neighborFinset v, c v u * (f u - f v) -
            (f x - f y) * ∑ u ∈ G.graph.neighborFinset v, c v u * (H u - H v) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun u _ => by simp only [g]; ring
      _ = 0 := by rw [h1, h2]; ring
  have hz := comp_uniq hc hw hg fun z hz => by
    rcases hatt z hz with rfl | rfl
    · simp only [g, hHx]; ring
    · simp only [g, hHy]; ring
  unfold ceff
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  split_ifs with hu
  · have := hz u hu
    simp only [g] at this
    have e : f u = f y + (f x - f y) * H u := by linarith
    rw [e]; ring
  · ring

open Classical in
/-- **A component attached only at `x` carries no flux.** -/
theorem flux_dead {c : V → V → ℝ} (hc : PosC (G := G) c) {w x : V} (hw : ¬ IsCore G w)
    (hatt : ∀ z ∈ att G w, z = x) {f : V → ℝ} (hf : GraphHarmonic G.graph c f) :
    (∑ u ∈ G.graph.neighborFinset x, if u ∈ compF G w then c x u * (f u - f x) else 0) = 0 := by
  classical
  have hz := comp_uniq hc hw (g := fun v => f v - f x) (fun v hv => by
      rw [← hf v]; exact Finset.sum_congr rfl fun u _ => by ring)
    fun z hz => by rw [hatt z hz]; ring
  refine Finset.sum_eq_zero fun u _ => ?_
  split_ifs with hu
  · have := hz u hu; rw [show f u - f x = 0 from this]; ring
  · rfl

/-- The harmonic measure is at most `1`. -/
theorem hmeas_le_one {c : V → V → ℝ} (hc : PosC (G := G) c) {w x : V} (hw : ¬ IsCore G w)
    (v : V) : hmeas G (compF G w) c x v ≤ 1 := by
  classical
  by_cases hv : v ∈ compF G w
  · obtain ⟨x₀, hx₀⟩ := att_nonempty hw
    obtain ⟨y, hy, ⟨z, hz, hzy⟩, hle⟩ := max_princ G.connected (fun a b h => (hc a b h).1)
      (hmeas_harm (x := x) hc hw) ⟨x₀, att_not_mem hw hx₀⟩ hv
    rw [hmeas_off hy] at hle
    split_ifs at hle <;> linarith
  · rw [hmeas_off hv]; split_ifs <;> norm_num

theorem ceff_nonneg {c : V → V → ℝ} (hc : PosC (G := G) c) {w x : V} (hw : ¬ IsCore G w) :
    0 ≤ ceff G (compF G w) c x := by
  classical
  refine Finset.sum_nonneg fun u hu => ?_
  split_ifs
  · exact mul_nonneg (hc x u (G.graph.mem_neighborFinset _ _ |>.1 hu)).1.le
      (by linarith [hmeas_le_one (x := x) hc hw u])
  · rfl

/-- **The effective conductance between two attachments is positive.** -/
theorem ceff_pos {c : V → V → ℝ} (hc : PosC (G := G) c) {w x y : V} (hw : ¬ IsCore G w)
    (hx : x ∈ att G w) (hy : y ∈ att G w) (hxy : x ≠ y) : 0 < ceff G (compF G w) c x := by
  classical
  set W := compF G w
  set H := hmeas G W c x
  refine lt_of_le_of_ne (ceff_nonneg hc hw) fun h0 => ?_
  -- every neighbour of `x` in `W` has `H = 1`
  have hone : ∀ u, G.graph.Adj x u → u ∈ W → H u = 1 := by
    intro u hxu huW
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun u hu => by
      split_ifs
      · exact mul_nonneg (hc x u ((G.graph.mem_neighborFinset _ _).1 hu)).1.le
          (by linarith [hmeas_le_one (x := x) hc hw u])
      · exact le_rfl).1 h0.symm u ((G.graph.mem_neighborFinset _ _).2 hxu)
    rw [if_pos huW] at hterm
    have := (hc x u hxu).1
    have : 1 - H u = 0 := by
      rcases mul_eq_zero.1 hterm with h | h
      · linarith
      · exact h
    linarith
  -- `H = 1` propagates along walks in the component
  have hprop : ∀ v ∈ W, H v = 1 → ∀ u, G.graph.Adj v u → H u = 1 := by
    intro v hv hHv u hvu
    have hharm := hmeas_harm (x := x) hc hw v hv
    have hnp : ∀ u' ∈ G.graph.neighborFinset v, c v u' * (H u' - H v) ≤ 0 := fun u' hu' =>
      mul_nonpos_of_nonneg_of_nonpos (hc v u' ((G.graph.mem_neighborFinset _ _).1 hu')).1.le
        (by rw [hHv]; linarith [hmeas_le_one (x := x) hc hw u'])
    have := (Finset.sum_eq_zero_iff_of_nonpos hnp).1 hharm u ((G.graph.mem_neighborFinset _ _).2 hvu)
    have hcu := (hc v u hvu).1
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · linarith
  -- a walk in the component from a neighbour of `x` to a neighbour of `y`
  have hy' := hy
  obtain ⟨-, a, ha, hax⟩ := hx
  obtain ⟨-, b, hb, hby⟩ := hy
  have hcomp : ∀ {p q : V} (r : G.graph.Walk p q), (∀ z ∈ r.support, z ∈ comp G w) →
      H p = 1 → H q = 1 := by
    intro p q r hr
    induction r with
    | nil => exact id
    | @cons p' m q' hpm r' ih =>
      intro hp
      exact ih (fun z hz => hr z (by simp [hz]))
        (hprop p' ((mem_compF hw).2 (hr p' (by simp))) hp m hpm)
  obtain ⟨r₁, hr₁⟩ := ha
  obtain ⟨r₂, hr₂⟩ := hb
  have hin : ∀ {t : V} (r : G.graph.Walk w t), (∀ z ∈ r.support, ¬ IsCore G z) →
      ∀ z ∈ r.support, z ∈ comp G w := fun r hr z hz =>
    ⟨r.takeUntil z hz, fun u hu => hr u (r.support_takeUntil_subset_support hz hu)⟩
  have hHa : H a = 1 := hone a hax.symm ((mem_compF hw).2 (hin r₁ hr₁ a r₁.end_mem_support))
  have hHb : H b = 1 := hcomp (r₁.reverse.append r₂) (fun z hz => by
    rcases (SimpleGraph.Walk.mem_support_append_iff _ _).1 hz with h | h
    · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h; exact hin r₁ hr₁ z h
    · exact hin r₂ hr₂ z h) hHa
  have hHy := hprop b ((mem_compF hw).2 (hin r₂ hr₂ b r₂.end_mem_support)) hHb y hby
  have : H y = 0 := by
    show hmeas G W c x y = 0
    rw [hmeas_off (att_not_mem hw hy'), if_neg hxy.symm]
  linarith

theorem att_pair {w x y : V} (hx : x ∈ att G w) (hy : y ∈ att G w) (hxy : x ≠ y) :
    ∀ z ∈ att G w, z = x ∨ z = y := by
  intro z hz
  by_contra hne
  simp only [not_or] at hne
  have hsub : ({x, y, z} : Set V) ⊆ att G w := by
    intro t ht
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl | rfl <;> assumption
  have h3 : ({x, y, z} : Set V).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [hxy, Ne.symm hne.1]),
      Set.ncard_pair (Ne.symm hne.2)]
  have := (Set.ncard_le_ncard hsub (att_finite w)).trans (att_ncard_le w)
  omega

theorem compF_eq {w v : V} (hv : v ∈ comp G w) : compF G v = compF G w := by
  classical
  simp only [compF, comp_eq hv]

open Classical in
theorem mem_compsAt {x y : V} {W : Finset V} :
    W ∈ compsAt G x y ↔ ∃ w, G.graph.Adj x w ∧ ¬ IsCore G w ∧ y ∈ att G w ∧ compF G w = W := by
  simp only [compsAt, Finset.mem_image, Finset.mem_filter, SimpleGraph.mem_neighborFinset, and_assoc]

theorem compsAt_symm {x y : V} (hx : IsCore G x) : compsAt G x y ⊆ compsAt G y x := by
  intro W hW
  obtain ⟨w, hxw, hw, hy, rfl⟩ := mem_compsAt.1 hW
  obtain ⟨-, b, hb, hby⟩ := hy
  refine mem_compsAt.2 ⟨b, hby.symm, not_core_of_mem_comp hb, ?_, compF_eq hb⟩
  rw [att_eq hb]; exact att_of_adj hx hw hxw

open Classical in
/-- **Flux conservation**: the effective conductance is the same from both attachments. -/
theorem ceff_symm {c : V → V → ℝ} (hc : PosC (G := G) c) {w x y : V} (hw : ¬ IsCore G w)
    (hx : x ∈ att G w) (hy : y ∈ att G w) (hxy : x ≠ y) :
    ceff G (compF G w) c x = ceff G (compF G w) c y := by
  set W := compF G w
  set H := hmeas G W c x
  have hatt := att_pair hx hy hxy
  have hxW : x ∉ W := att_not_mem hw hx
  have hyW : y ∉ W := att_not_mem hw hy
  have hsymm : ∀ a b, G.graph.Adj a b → c a b = c b a := fun a b h => (hc a b h).2
  -- the harmonic measure of `y` is `1 - H` on `W`
  have hHy : ∀ v ∈ W, hmeas G W c y v = 1 - H v := by
    have := comp_uniq hc hw (g := fun v => hmeas G W c y v - (1 - H v)) (fun v hv => by
        have h1 := hmeas_harm (x := y) hc hw v hv
        have h2 := hmeas_harm (x := x) hc hw v hv
        calc ∑ u ∈ G.graph.neighborFinset v, c v u * ((hmeas G W c y u - (1 - H u)) -
              (hmeas G W c y v - (1 - H v)))
            = ∑ u ∈ G.graph.neighborFinset v, c v u * (hmeas G W c y u - hmeas G W c y v) +
                ∑ u ∈ G.graph.neighborFinset v, c v u * (H u - H v) := by
              rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
          _ = 0 := by rw [h1, h2]; ring)
      (fun z hz => by
        rcases hatt z hz with h | h <;> rw [h]
        · rw [hmeas_off hxW, show H x = 1 by
            show hmeas G W c x x = 1; rw [hmeas_off hxW, if_pos rfl], if_neg hxy]; ring
        · rw [hmeas_off hyW, show H y = 0 by
            show hmeas G W c x y = 0; rw [hmeas_off hyW, if_neg (Ne.symm hxy)], if_pos rfl]; ring)
    intro v hv; have := this v hv; linarith
  -- the sum of the harmonic equations over `W`
  have hsum : ∑ v ∈ W, ∑ u ∈ G.graph.neighborFinset v, c v u * (H u - H v) = 0 :=
    Finset.sum_eq_zero fun v hv => hmeas_harm (x := x) hc hw v hv
  have hHx1 : H x = 1 := by show hmeas G W c x x = 1; rw [hmeas_off hxW, if_pos rfl]
  have hHy0 : H y = 0 := by show hmeas G W c x y = 0; rw [hmeas_off hyW, if_neg (Ne.symm hxy)]
  have swapW : ∀ (z : V) (F : V → ℝ), (∑ u ∈ G.graph.neighborFinset z, if u ∈ W then F u else 0) =
      ∑ u ∈ W, if G.graph.Adj z u then F u else 0 := by
    intro z F
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    exact Finset.sum_congr (by ext u; simp [and_comm]) fun _ _ => rfl
  -- splitting each harmonic equation into the inner part and the two boundary terms
  have hsplit : ∀ v ∈ W, ∑ u ∈ G.graph.neighborFinset v, c v u * (H u - H v) =
      (∑ u ∈ W, if G.graph.Adj v u then c v u * (H u - H v) else 0) +
        ((if G.graph.Adj v x then c v x * (1 - H v) else 0) +
          (if G.graph.Adj v y then c v y * (0 - H v) else 0)) := by
    intro v hv
    rw [← swapW v]
    have hb : ∀ u ∈ G.graph.neighborFinset v, c v u * (H u - H v) =
        (if u ∈ W then c v u * (H u - H v) else 0) +
          ((if u = x then c v x * (1 - H v) else 0) + (if u = y then c v y * (0 - H v) else 0)) := by
      intro u hu
      by_cases huW : u ∈ W
      · have h1 : u ≠ x := fun h => hxW (h ▸ huW)
        have h2 : u ≠ y := fun h => hyW (h ▸ huW)
        rw [if_pos huW, if_neg h1, if_neg h2]; ring
      · rw [if_neg huW]
        rcases hatt u (att_of_boundary hw hv ((G.graph.mem_neighborFinset _ _).1 hu) huW) with
          rfl | rfl
        · rw [if_pos rfl, if_neg hxy, hHx1]; ring
        · rw [if_neg (Ne.symm hxy), if_pos rfl, hHy0]; ring
    rw [Finset.sum_congr rfl hb, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp only [SimpleGraph.mem_neighborFinset]
  -- the inner part vanishes by antisymmetry
  have hT : ∑ v ∈ W, ∑ u ∈ W, (if G.graph.Adj v u then c v u * (H u - H v) else 0) = 0 := by
    have h1 : ∑ v ∈ W, ∑ u ∈ W, (if G.graph.Adj v u then c v u * (H u - H v) else 0) =
        - ∑ v ∈ W, ∑ u ∈ W, (if G.graph.Adj v u then c v u * (H u - H v) else 0) := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases h : G.graph.Adj u v
      · rw [if_pos h, if_pos h.symm, hsymm u v h]; ring
      · rw [if_neg h, if_neg (fun h' => h h'.symm)]; ring
    linarith
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, hT, zero_add,
    Finset.sum_add_distrib] at hsum
  have hcx : ceff G W c x = ∑ v ∈ W, if G.graph.Adj v x then c v x * (1 - H v) else 0 := by
    unfold ceff
    rw [swapW x]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases h : G.graph.Adj x v
    · rw [if_pos h, if_pos h.symm, hsymm x v h]
    · rw [if_neg h, if_neg (fun h' => h h'.symm)]
  have hcy : ceff G W c y = - ∑ v ∈ W, if G.graph.Adj v y then c v y * (0 - H v) else 0 := by
    unfold ceff
    rw [swapW y, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v hv => ?_
    by_cases h : G.graph.Adj y v
    · rw [if_pos h, if_pos h.symm, hsymm y v h, hHy v hv]; ring
    · rw [if_neg h, if_neg (fun h' => h h'.symm)]; ring
  rw [hcx, hcy]; linarith

open Classical in
theorem nbrs_shift (a : Pt 2) (z : V) :
    G.graph.neighborFinset (G.shift a z) = (G.graph.neighborFinset z).image (G.shift a) := by
  ext u
  simp only [SimpleGraph.mem_neighborFinset, Finset.mem_image]
  constructor
  · intro h
    refine ⟨G.shift (-a) u, ?_, shift_shift_neg G a u⟩
    rw [← G.shift_adj a, shift_shift_neg]; exact h
  · rintro ⟨u', h, rfl⟩; exact (G.shift_adj a z u').2 h

theorem sum_nbrs_shift (a : Pt 2) (z : V) (F : V → ℝ) :
    ∑ u ∈ G.graph.neighborFinset (G.shift a z), F u =
      ∑ u ∈ G.graph.neighborFinset z, F (G.shift a u) := by
  classical
  rw [nbrs_shift, Finset.sum_image fun _ _ _ _ h => shift_injective a h]

open Classical in
theorem compF_shift (a : Pt 2) (w : V) : compF G (G.shift a w) = (compF G w).image (G.shift a) := by
  by_cases hf : (comp G w).Finite
  · have hf' : (comp G (G.shift a w)).Finite := by rw [comp_shift]; exact hf.image _
    simp only [compF, dif_pos hf, dif_pos hf']
    ext v; simp [comp_shift]
  · have hf' : ¬ (comp G (G.shift a w)).Finite := by
      rw [comp_shift]; exact fun h => hf (h.of_finite_image (shift_injective a).injOn)
    simp only [compF, dif_neg hf, dif_neg hf', Finset.image_empty]

theorem posC_shift {c : V → V → ℝ} (hc : PosC (G := G) c) (a : Pt 2) :
    PosC (G := G) (shiftCond G a c) := fun v w h => hc _ _ ((G.shift_adj a v w).2 h)

theorem mem_compF_shift {a : Pt 2} {w v : V} :
    G.shift a v ∈ compF G (G.shift a w) ↔ v ∈ compF G w := by
  classical
  rw [compF_shift, Finset.mem_image]
  exact ⟨fun ⟨v', hv', h⟩ => (shift_injective a h) ▸ hv', fun h => ⟨v, h, rfl⟩⟩

theorem hmeas_shift {c : V → V → ℝ} (hc : PosC (G := G) c) {w : V} (hw : ¬ IsCore G w)
    (a : Pt 2) (x v : V) :
    hmeas G (compF G (G.shift a w)) c (G.shift a x) (G.shift a v) =
      hmeas G (compF G w) (shiftCond G a c) x v := by
  classical
  have hw' : ¬ IsCore G (G.shift a w) := by rwa [isCore_shift]
  by_cases hv : v ∈ compF G w
  · have := comp_uniq (posC_shift hc a) hw
      (g := fun v => hmeas G (compF G (G.shift a w)) c (G.shift a x) (G.shift a v) -
        hmeas G (compF G w) (shiftCond G a c) x v) (fun v hv => by
        have h1 := hmeas_harm (x := G.shift a x) hc hw' (G.shift a v) (mem_compF_shift.2 hv)
        have h2 := hmeas_harm (x := x) (posC_shift hc a) hw v hv
        rw [sum_nbrs_shift] at h1
        calc ∑ u ∈ G.graph.neighborFinset v, shiftCond G a c v u *
              ((hmeas G (compF G (G.shift a w)) c (G.shift a x) (G.shift a u) -
                hmeas G (compF G w) (shiftCond G a c) x u) -
              (hmeas G (compF G (G.shift a w)) c (G.shift a x) (G.shift a v) -
                hmeas G (compF G w) (shiftCond G a c) x v))
            = ∑ u ∈ G.graph.neighborFinset v, c (G.shift a v) (G.shift a u) *
                (hmeas G (compF G (G.shift a w)) c (G.shift a x) (G.shift a u) -
                  hmeas G (compF G (G.shift a w)) c (G.shift a x) (G.shift a v)) -
              ∑ u ∈ G.graph.neighborFinset v, shiftCond G a c v u *
                (hmeas G (compF G w) (shiftCond G a c) x u -
                  hmeas G (compF G w) (shiftCond G a c) x v) := by
              rw [← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun u _ => by simp only [shiftCond]; ring
          _ = 0 := by rw [h1, h2]; ring)
      (fun z hz => by
        have hz' : z ∉ compF G w := att_not_mem hw hz
        have hz'' : G.shift a z ∉ compF G (G.shift a w) := fun h => hz' (mem_compF_shift.1 h)
        simp only [hmeas_off hz', hmeas_off hz'', (shift_injective a).eq_iff, sub_self]) v hv
    linarith
  · have hv' : G.shift a v ∉ compF G (G.shift a w) := fun h => hv (mem_compF_shift.1 h)
    rw [hmeas_off hv, hmeas_off hv', (shift_injective a).eq_iff]

open Classical in
theorem compsAt_shift (a : Pt 2) (x y : V) :
    compsAt G (G.shift a x) (G.shift a y) = (compsAt G x y).image fun W => W.image (G.shift a) := by
  ext W
  rw [mem_compsAt, Finset.mem_image]
  constructor
  · rintro ⟨w, hxw, hw, hy, rfl⟩
    refine ⟨compF G (G.shift (-a) w), mem_compsAt.2 ⟨G.shift (-a) w, ?_, ?_, ?_, rfl⟩, ?_⟩
    · rw [← G.shift_adj a, shift_shift_neg]; exact hxw
    · rwa [isCore_shift]
    · rw [att_shift]; exact ⟨G.shift a y, hy, shift_neg_shift G a y⟩
    · rw [← compF_shift, shift_shift_neg]
  · rintro ⟨W', hW', rfl⟩
    obtain ⟨w, hxw, hw, hy, rfl⟩ := mem_compsAt.1 hW'
    refine ⟨G.shift a w, (G.shift_adj a x w).2 hxw, by rwa [isCore_shift], ?_, compF_shift a w⟩
    rw [att_shift]; exact ⟨y, hy, rfl⟩

open Classical in
theorem ceff_shift {c : V → V → ℝ} (hc : PosC (G := G) c) {w : V} (hw : ¬ IsCore G w)
    (a : Pt 2) (x : V) :
    ceff G ((compF G w).image (G.shift a)) c (G.shift a x) = ceff G (compF G w) (shiftCond G a c) x := by
  classical
  rw [← compF_shift]
  unfold ceff
  rw [sum_nbrs_shift]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [mem_compF_shift, hmeas_shift hc hw, shiftCond]

theorem red0_shift {c : V → V → ℝ} (hc : PosC (G := G) c) (a : Pt 2) (x y : V) :
    red0 G (shiftCond G a c) x y = red0 G c (G.shift a x) (G.shift a y) := by
  classical
  unfold red0
  congr 1
  · simp only [G.shift_adj, shiftCond]
  · rw [compsAt_shift, Finset.sum_image fun W₁ _ W₂ _ h => Finset.image_injective
      (shift_injective a) h]
    refine Finset.sum_congr rfl fun W hW => ?_
    obtain ⟨w, -, hw, -, rfl⟩ := mem_compsAt.1 hW
    exact (ceff_shift hc hw a x).symm

theorem red_eq {c : V → V → ℝ} (hc : PosC (G := G) c) {x y : V} (_hx : IsCore G x) :
    red G c x y = red0 G c x y := by
  unfold red
  rw [red0_shift hc, shift_zc, shift_shift_neg]

theorem red0_pos {c : V → V → ℝ} (hc : PosC (G := G) c) {x y : V} (hxy : CoreAdj G x y) :
    0 < red0 G c x y := by
  classical
  obtain ⟨hx, w, hxw, hy, hyx, hw⟩ := hxy
  have hnn : ∀ W ∈ compsAt G x y, 0 ≤ ceff G W c x := by
    intro W hW
    obtain ⟨w', -, hw', -, rfl⟩ := mem_compsAt.1 hW
    exact ceff_nonneg hc hw'
  have hsum := Finset.sum_nonneg hnn
  unfold red0
  rcases hw with rfl | ⟨hwc, hya⟩
  · rw [if_pos hxw]; linarith [(hc x w hxw).1]
  · have hmem : compF G w ∈ compsAt G x y := mem_compsAt.2 ⟨w, hxw, hwc, hya, rfl⟩
    have hpos := ceff_pos hc hwc (att_of_adj hx hwc hxw) hya hyx.symm
    have := Finset.single_le_sum hnn hmem
    have h0 : 0 ≤ (if G.graph.Adj x y then c x y else 0) := by
      split_ifs with h
      · exact (hc x y h).1.le
      · exact le_rfl
    linarith

theorem red0_symm {c : V → V → ℝ} (hc : PosC (G := G) c) {x y : V} (hxy : CoreAdj G x y) :
    red0 G c x y = red0 G c y x := by
  classical
  have hx : IsCore G x := hxy.1
  have hy : IsCore G y := (coreAdj_symm hxy).1
  have hne : x ≠ y := coreAdj_ne hxy
  have hcomps : compsAt G x y = compsAt G y x :=
    Finset.Subset.antisymm (compsAt_symm hx) (compsAt_symm hy)
  unfold red0
  congr 1
  · by_cases h : G.graph.Adj x y
    · rw [if_pos h, if_pos h.symm, (hc x y h).2]
    · rw [if_neg h, if_neg (fun h' => h h'.symm)]
  · rw [hcomps]
    refine Finset.sum_congr rfl fun W hW => ?_
    obtain ⟨w, hyw, hw, hxa, rfl⟩ := mem_compsAt.1 hW
    exact (ceff_symm hc hw (att_of_adj hy hw hyw) hxa hne.symm).symm

/-- **Harmonic restriction.** -/
theorem harm_red {c : V → V → ℝ} (hc : PosC (G := G) c) {f : V → ℝ}
    (hf : GraphHarmonic G.graph c f) (x : {v : V // IsCore G v}) :
    ∑ y ∈ (coreGraph G).neighborFinset x, red0 G c x.1 y.1 * (f y.1 - f x.1) = 0 := by
  classical
  obtain ⟨x₀, hx⟩ := x
  set N := G.graph.neighborFinset x₀
  set Y := ((coreGraph G).neighborFinset ⟨x₀, hx⟩).map (Function.Embedding.subtype _)
  have hY : ∀ y, y ∈ Y ↔ CoreAdj G x₀ y := by
    intro y
    simp only [Y, Finset.mem_map, SimpleGraph.mem_neighborFinset, Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨y', hy', rfl⟩; exact hy'
    · intro h; exact ⟨⟨y, (coreAdj_symm h).1⟩, h, rfl⟩
  have hgoal : ∑ y ∈ (coreGraph G).neighborFinset ⟨x₀, hx⟩, red0 G c x₀ y.1 * (f y.1 - f x₀) =
      ∑ y ∈ Y, red0 G c x₀ y * (f y - f x₀) := by
    rw [Finset.sum_map]; rfl
  rw [hgoal]
  set 𝒲 := (N.filter fun u => ¬ IsCore G u).image (compF G)
  set flux : Finset V → ℝ := fun W => ∑ u ∈ N, if u ∈ W then c x₀ u * (f u - f x₀) else 0
  -- the direct edges
  have h3 : (∑ y ∈ Y, if G.graph.Adj x₀ y then c x₀ y * (f y - f x₀) else 0) =
      ∑ u ∈ N, if IsCore G u then c x₀ u * (f u - f x₀) else 0 := by
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_congr (Finset.ext fun u => ?_) fun _ _ => rfl
    simp only [Finset.mem_filter, hY, N, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h2, (coreAdj_symm h1).1⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨hx, u, h1, h2, h1.ne.symm, Or.inl rfl⟩, h1⟩
  -- the components, fibre by fibre
  have hfib : ∀ W ∈ 𝒲, ∀ u, (u ∈ N ∧ ¬ IsCore G u ∧ compF G u = W) ↔ (u ∈ N ∧ u ∈ W) := by
    intro W hW u
    obtain ⟨u₀, hu₀, rfl⟩ := Finset.mem_image.1 hW
    have hu₀c := (Finset.mem_filter.1 hu₀).2
    constructor
    · rintro ⟨h1, h2, h3⟩; refine ⟨h1, ?_⟩; rw [← h3]; exact (mem_compF h2).2 (mem_comp_self h2)
    · rintro ⟨h1, h2⟩
      have h2' := (mem_compF hu₀c).1 h2
      exact ⟨h1, not_core_of_mem_comp h2', compF_eq h2'⟩
  have h4 : (∑ u ∈ N, if IsCore G u then 0 else c x₀ u * (f u - f x₀)) = ∑ W ∈ 𝒲, flux W := by
    have e1 : (∑ u ∈ N, if IsCore G u then 0 else c x₀ u * (f u - f x₀)) =
        ∑ u ∈ N.filter (fun u => ¬ IsCore G u), c x₀ u * (f u - f x₀) := by
      rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun u _ => by split_ifs <;> simp_all
    rw [e1, ← Finset.sum_fiberwise_of_maps_to (g := compF G) (t := 𝒲)
      (fun u hu => Finset.mem_image_of_mem _ hu)]
    refine Finset.sum_congr rfl fun W hW => ?_
    simp only [flux]
    rw [← Finset.sum_filter, Finset.filter_filter]
    refine Finset.sum_congr (Finset.ext fun u => ?_) fun _ _ => rfl
    simp only [Finset.mem_filter]
    exact hfib W hW u
  -- each component: its flux is spread over the attachment other than `x₀`
  have h5 : ∀ W ∈ 𝒲, flux W =
      ∑ y ∈ Y, if W ∈ compsAt G x₀ y then ceff G W c x₀ * (f y - f x₀) else 0 := by
    intro W hW
    obtain ⟨u₀, hu₀, rfl⟩ := Finset.mem_image.1 hW
    obtain ⟨hu₀N, hu₀c⟩ := Finset.mem_filter.1 hu₀
    have hxu : G.graph.Adj x₀ u₀ := (G.graph.mem_neighborFinset _ _).1 hu₀N
    have hxa := att_of_adj hx hu₀c hxu
    have key : ∀ y, compF G u₀ ∈ compsAt G x₀ y ↔ y ∈ att G u₀ := by
      intro y
      constructor
      · intro h
        obtain ⟨w, -, hw, hyw, hww⟩ := mem_compsAt.1 h
        have hwc : w ∈ comp G u₀ := (mem_compF hu₀c).1 (hww ▸ (mem_compF hw).2 (mem_comp_self hw))
        rw [← att_eq hwc]; exact hyw
      · intro h; exact mem_compsAt.2 ⟨u₀, hxu, hu₀c, h, rfl⟩
    have hYne : ∀ y ∈ Y, y ≠ x₀ := fun y hy => (coreAdj_ne ((hY y).1 hy)).symm
    by_cases hlive : ∃ y ∈ att G u₀, y ≠ x₀
    · obtain ⟨y, hy, hyx⟩ := hlive
      have hpair := att_pair hxa hy hyx.symm
      have hyY : y ∈ Y := (hY y).2 ⟨hx, u₀, hxu, hy.1, hyx, Or.inr ⟨hu₀c, hy⟩⟩
      rw [show flux (compF G u₀) = _ from flux_live hc hu₀c hxa hy hyx.symm hpair hf]
      rw [Finset.sum_eq_single_of_mem y hyY fun y' hy' hne => by
        rw [if_neg]; intro h
        rcases hpair y' ((key y').1 h) with h' | h'
        · exact hYne y' hy' h'
        · exact hne h']
      rw [if_pos ((key y).2 hy)]
    · simp only [not_exists, not_and, not_not] at hlive
      rw [show flux (compF G u₀) = 0 from flux_dead hc hu₀c hlive hf]
      refine (Finset.sum_eq_zero fun y hy => ?_).symm
      rw [if_neg]; intro h
      exact hYne y hy (hlive y ((key y).1 h))
  -- exchanging the sums
  have h6 : ∑ W ∈ 𝒲, (∑ y ∈ Y, if W ∈ compsAt G x₀ y then ceff G W c x₀ * (f y - f x₀) else 0) =
      ∑ y ∈ Y, ∑ W ∈ compsAt G x₀ y, ceff G W c x₀ * (f y - f x₀) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_filter]
    congr 1
    ext W
    simp only [Finset.mem_filter, and_iff_right_iff_imp]
    intro hW
    obtain ⟨w, hxw, hw, -, rfl⟩ := mem_compsAt.1 hW
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨(G.graph.mem_neighborFinset _ _).2 hxw, hw⟩)
  -- assembling
  have hsplit : ∀ y, red0 G c x₀ y * (f y - f x₀) =
      (if G.graph.Adj x₀ y then c x₀ y * (f y - f x₀) else 0) +
        ∑ W ∈ compsAt G x₀ y, ceff G W c x₀ * (f y - f x₀) := by
    intro y; unfold red0; rw [add_mul, Finset.sum_mul]; split_ifs <;> ring
  rw [Finset.sum_congr rfl fun y _ => hsplit y, Finset.sum_add_distrib, h3, ← h6,
    ← Finset.sum_congr rfl h5, ← h4, ← Finset.sum_add_distrib]
  exact (Finset.sum_congr rfl fun u _ => by split_ifs <;> ring).trans (hf x₀)

/-- **A harmonic function vanishing on the core vanishes.** -/
theorem harm_vanish {c : V → V → ℝ} (hc : PosC (G := G) c) {f : V → ℝ}
    (hf : GraphHarmonic G.graph c f) (h0 : ∀ v, IsCore G v → f v = 0) (v : V) : f v = 0 := by
  by_cases hv : IsCore G v
  · exact h0 v hv
  · exact comp_uniq hc hv (fun u _ => hf u) (fun x hx => h0 x hx.1) v
      ((mem_compF hv).2 (mem_comp_self hv))

end StationaryHarmonic.Lattice.PlanarPeriodic.CoreAux
