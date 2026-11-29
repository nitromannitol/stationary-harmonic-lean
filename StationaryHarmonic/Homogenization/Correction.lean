import StationaryHarmonic.Homogenization.Defs

/-!
# Section 6.2: the correction lemma, Lemma 6.6

Paper: Section 6.2, Lemma 6.6 and (6.4). The numbers in this file (Section 6.2, Lemma 6.6, (6.4)) are those of the text this proof was first written from, not of the paper.

The parent `p(x)` is `parent dir h x`: a neighbour of `x` at which `|h|` is largest, ties broken by
the order `dir` of the six directions (any order, `ValidDirs dir`). On `ℤ³`, `6Δh(x)` is
`6 * discreteLaplacian h x = Σ_{y∼x} (h(y) - h(x))`. Conductances are `c x j` on `{x, x + e_j}`.
"These conductances are a measurable function of `h`, and translating `h` translates them" is the
existence of a measurable map `Φ` from functions to conductances, equivariant on the functions
satisfying the hypotheses (a translation-invariant class).

| Lean | Paper |
| --- | --- |
| `lemma_6_6` | Lemma 6.6, with `β = η/((1 - 5/θ)(1 - 1/θ))` |

The proof follows the paper. The helpers are in the namespace `CorrectionLemma`:

| Lean | Paper (proof of Lemma 6.6) |
| --- | --- |
| `CorrectionLemma.Desc` | `w ∈ 𝒟(x)`: `w` is a descendant of `x` (`p^k(w) = x` for some `k ≥ 0`) |
| `CorrectionLemma.Good.iterate`, `CorrectionLemma.Good.desc_mem` | "`|h|` grows at least by the factor `θ` along parents, each site has finitely many descendants" |
| `CorrectionLemma.Good.parent_parent_ne` | "no edge is of the form `{x, p(x)}` for two different sites `x`" |
| `CorrectionLemma.J` | `J(x) = -Σ_{w ∈ 𝒟(x)} 6Δh(w)` (the sum over the finite set `𝒟(x)`, written measurably) |
| `CorrectionLemma.J_rec` | "`𝒟(x)` is the disjoint union of `{x}` and the sets `𝒟(w)` with `p(w) = x`" |
| `CorrectionLemma.J_bound` | `|J(x)| ≤ η|h(p(x))|/(1 - 5/θ)` (at most five children, the geometric series) |
| `CorrectionLemma.cond` | `c(x, p(x)) = 1 + J(x)/(h(p(x)) - h(x))`, and `1` on the other edges |
| `CorrectionLemma.cond_bound` | `|c - 1| ≤ β` |
| `CorrectionLemma.cond_harmonic` | `Σ_{y∼x} c(x,y)(h(y) - h(x)) = 6Δh(x) + J(x) - Σ_{p(w)=x} J(w) = 0` |
| `CorrectionLemma.measurable_cond`, `CorrectionLemma.cond_shift` | measurability and translation equivariance |
-/

noncomputable section

open Finset

namespace StationaryHarmonic.Homogenization

open LSA

namespace CorrectionLemma

variable {dir : Fin 6 → Pt 3}

/-! ### The six neighbours and the parent -/

theorem find_congr {n : ℕ} {P Q : Fin n → Prop} [DecidablePred P] [DecidablePred Q]
    (hP : ∃ i, P i) (hQ : ∃ i, Q i) (hPQ : ∀ i, P i ↔ Q i) : Fin.find P hP = Fin.find Q hQ := by
  rw [Fin.find_eq_iff]
  exact ⟨(hPQ _).2 (Fin.find_spec hQ), fun j hj hPj => Fin.find_min hQ hj ((hPQ j).1 hPj)⟩

/-- The neighbour `x + e_j` (`b = true`) or `x - e_j` (`b = false`) of `x`, for `q = (j, b)`. -/
def nb (x : Pt 3) (q : Fin 3 × Bool) : Pt 3 := if q.2 then x + unitVec q.1 else x - unitVec q.1

theorem sum_nb (x : Pt 3) (F : Pt 3 → ℝ) :
    ∑ j : Fin 3, (F (x + unitVec j) + F (x - unitVec j)) = ∑ q : Fin 3 × Bool, F (nb x q) := by
  rw [Fintype.sum_prod_type]
  simp [nb]

theorem unitVec_apply (j i : Fin 3) : (unitVec j : Pt 3) i = if i = j then 1 else 0 := by
  simp [unitVec, Pi.single_apply]

theorem nb_injective (x : Pt 3) : Function.Injective (nb x) := by
  rintro ⟨j, b⟩ ⟨j', b'⟩ hq
  have h1 := congrFun hq j
  have h2 := congrFun hq j'
  cases b <;> cases b' <;> simp only [nb, unitVec_apply, Pi.add_apply, Pi.sub_apply, if_true,
    if_false, Bool.false_eq_true] at h1 h2 <;> by_cases hjj : j = j' <;> simp_all <;> omega

theorem dir_cases (hdir : ValidDirs dir) (k : Fin 6) :
    ∃ q : Fin 3 × Bool, ∀ x : Pt 3, x + dir k = nb x q := by
  obtain ⟨i, hi | hi⟩ := hdir.2 k
  · exact ⟨(i, true), fun x => by simp [nb, hi]⟩
  · exact ⟨(i, false), fun x => by simp [nb, hi, sub_eq_add_neg]⟩

theorem parent_eq_add (dir : Fin 6 → Pt 3) (h : Pt 3 → ℝ) (x : Pt 3) :
    ∃ k, parent dir h x = x + dir k := ⟨_, rfl⟩

theorem parent_nb (hdir : ValidDirs dir) (h : Pt 3 → ℝ) (x : Pt 3) :
    ∃ q, parent dir h x = nb x q := by
  obtain ⟨k, hk⟩ := parent_eq_add dir h x
  obtain ⟨q, hq⟩ := dir_cases hdir k
  exact ⟨q, hk.trans (hq x)⟩

theorem nb_flip (x : Pt 3) (q : Fin 3 × Bool) : nb (nb x q) (q.1, !q.2) = x := by
  rcases q with ⟨j, b⟩; cases b <;> simp [nb]

theorem eq_nb_parent (hdir : ValidDirs dir) (h : Pt 3 → ℝ) (y : Pt 3) :
    ∃ q, y = nb (parent dir h y) q := by
  obtain ⟨q, hq⟩ := parent_nb hdir h y
  exact ⟨(q.1, !q.2), by rw [hq, nb_flip]⟩

theorem abs_nb_sub_le (x : Pt 3) (q : Fin 3 × Bool) (i : Fin 3) : |nb x q i - x i| ≤ 1 := by
  rcases q with ⟨j, b⟩
  cases b <;> simp only [nb, unitVec_apply, Pi.add_apply, Pi.sub_apply, if_true, if_false,
    Bool.false_eq_true] <;> split_ifs <;> simp

theorem abs_parent_sub_le (hdir : ValidDirs dir) (h : Pt 3 → ℝ) (y : Pt 3) (i : Fin 3) :
    |parent dir h y i - y i| ≤ 1 := by
  obtain ⟨q, hq⟩ := parent_nb hdir h y
  rw [hq]; exact abs_nb_sub_le y q i

theorem iterate_dist (hdir : ValidDirs dir) (h : Pt 3 → ℝ) (w : Pt 3) (k : ℕ) (i : Fin 3) :
    |w i - (parent dir h)^[k] w i| ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have h1 := abs_parent_sub_le hdir h ((parent dir h)^[k] w) i
    have h2 := abs_sub_le (w i) ((parent dir h)^[k] w i) (parent dir h ((parent dir h)^[k] w) i)
    rw [abs_sub_comm (parent dir h ((parent dir h)^[k] w) i)] at h1
    push_cast
    linarith

/-! ### The hypotheses on the growth of `|h|` along parents -/

/-- The hypotheses of Lemma 6.6 on the growth along parents: `θ > 5`, `|h| ≥ 1` and
`|h(p(x))| ≥ θ|h(x)|`. -/
structure Good (dir : Fin 6 → Pt 3) (θ : ℝ) (h : Pt 3 → ℝ) : Prop where
  hθ : 5 < θ
  one_le : ∀ x, 1 ≤ |h x|
  grow : ∀ x, θ * |h x| ≤ |h (parent dir h x)|

variable {θ : ℝ} {h : Pt 3 → ℝ}

theorem Good.lt_parent (hG : Good dir θ h) (x : Pt 3) : |h x| < |h (parent dir h x)| := by
  have := hG.one_le x; have := hG.grow x; have := hG.hθ; nlinarith

theorem Good.parent_parent_ne (hG : Good dir θ h) (x : Pt 3) :
    parent dir h (parent dir h x) ≠ x := by
  intro hpp
  have h1 := hG.lt_parent x
  have h2 := hG.lt_parent (parent dir h x)
  rw [hpp] at h2
  linarith

theorem Good.iterate (hG : Good dir θ h) (w : Pt 3) (k : ℕ) :
    θ ^ k * |h w| ≤ |h ((parent dir h)^[k] w)| := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ]
    have := hG.grow ((parent dir h)^[k] w)
    have hθ0 : 0 ≤ θ := by linarith [hG.hθ]
    calc θ ^ k * θ * |h w| = θ * (θ ^ k * |h w|) := by ring
      _ ≤ θ * |h ((parent dir h)^[k] w)| := by gcongr
      _ ≤ _ := this

theorem Good.le_bnd (hG : Good dir θ h) {w x : Pt 3} {k : ℕ} (hk : (parent dir h)^[k] w = x) :
    k ≤ ⌊|h x|⌋₊ := by
  apply Nat.le_floor
  have h1 : (k : ℝ) < 2 ^ k := by exact_mod_cast Nat.lt_two_pow_self
  have h2 : (2 : ℝ) ^ k ≤ θ ^ k := pow_le_pow_left₀ (by norm_num) (by linarith [hG.hθ]) k
  have h3 := hG.iterate w k
  have h4 := hG.one_le w
  rw [hk] at h3
  have : θ ^ k ≤ θ ^ k * |h w| :=
    le_mul_of_one_le_right (pow_nonneg (by linarith [hG.hθ]) k) h4
  linarith

theorem Good.no_cycle (hG : Good dir θ h) {w : Pt 3} {k : ℕ} (hk : (parent dir h)^[k] w = w) :
    k = 0 := by
  by_contra hk0
  have h3 := hG.iterate w k
  rw [hk] at h3
  have h1 : 1 < θ ^ k := one_lt_pow₀ (by linarith [hG.hθ]) hk0
  have h4 := hG.one_le w
  nlinarith

theorem Good.iterate_inj (hG : Good dir θ h) {w : Pt 3} {a b : ℕ}
    (hab : (parent dir h)^[a] w = (parent dir h)^[b] w) : a = b := by
  rcases lt_trichotomy a b with hlt | heq | hgt
  · have : (parent dir h)^[b - a] ((parent dir h)^[a] w) = (parent dir h)^[a] w := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le]; exact hab.symm
    have := hG.no_cycle this; omega
  · exact heq
  · have : (parent dir h)^[a - b] ((parent dir h)^[b] w) = (parent dir h)^[b] w := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hgt.le]; exact hab
    have := hG.no_cycle this; omega

theorem Good.floor_lt (hG : Good dir θ h) {x y : Pt 3} (hy : parent dir h y = x) :
    ⌊|h y|⌋₊ < ⌊|h x|⌋₊ := by
  have h1 := hG.one_le y
  have h2 := hG.grow y
  rw [hy] at h2
  have := hG.hθ
  have h3 : |h y| + 1 ≤ |h x| := by nlinarith
  calc ⌊|h y|⌋₊ < ⌊|h y|⌋₊ + 1 := Nat.lt_succ_self _
    _ = ⌊|h y| + 1⌋₊ := (Nat.floor_add_one (abs_nonneg _)).symm
    _ ≤ ⌊|h x|⌋₊ := Nat.floor_le_floor h3

/-! ### Descendants -/

/-- `w ∈ 𝒟(x)`: `w` is a descendant of `x`, including `w = x`. -/
def Desc (dir : Fin 6 → Pt 3) (h : Pt 3 → ℝ) (x w : Pt 3) : Prop :=
  ∃ k, (parent dir h)^[k] w = x

theorem desc_self (x : Pt 3) : Desc dir h x x := ⟨0, rfl⟩

theorem desc_of_parent {x y w : Pt 3} (hy : parent dir h y = x) (hw : Desc dir h y w) :
    Desc dir h x w := by
  obtain ⟨k, hk⟩ := hw
  exact ⟨k + 1, by rw [Function.iterate_succ_apply', hk, hy]⟩

theorem Good.desc_mem (hG : Good dir θ h) (hdir : ValidDirs dir) {x w : Pt 3}
    (hw : Desc dir h x w) : w ∈ (cube 3 ⌊|h x|⌋₊).image (x + ·) := by
  obtain ⟨k, hk⟩ := hw
  have hkb : (k : ℤ) ≤ ⌊|h x|⌋₊ := by exact_mod_cast hG.le_bnd hk
  refine Finset.mem_image.2 ⟨w - x, ?_, by abel⟩
  simp only [cube, Fintype.mem_piFinset, Finset.mem_Icc, Pi.sub_apply]
  intro i
  have := iterate_dist hdir h w k i
  rw [hk] at this
  have := abs_le.1 this
  constructor <;> linarith [this.1, this.2]

theorem Good.not_desc_of_parent (hG : Good dir θ h) {x y : Pt 3} (hy : parent dir h y = x) :
    ¬ Desc dir h y x := by
  rintro ⟨k, hk⟩
  have : (parent dir h)^[k + 1] x = x := by rw [Function.iterate_succ_apply', hk, hy]
  have := hG.no_cycle this
  omega

theorem exists_child {x w : Pt 3} (hw : Desc dir h x w) (hne : w ≠ x) :
    ∃ y, parent dir h y = x ∧ Desc dir h y w := by
  obtain ⟨k, hk⟩ := hw
  cases k with
  | zero => exact absurd hk hne
  | succ k =>
    exact ⟨(parent dir h)^[k] w, by rwa [Function.iterate_succ_apply'] at hk, k, rfl⟩

theorem Good.child_unique (hG : Good dir θ h) {x y y' w : Pt 3} (hy : parent dir h y = x)
    (hy' : parent dir h y' = x) (hw : Desc dir h y w) (hw' : Desc dir h y' w) : y = y' := by
  obtain ⟨a, ha⟩ := hw
  obtain ⟨b, hb⟩ := hw'
  have : (parent dir h)^[a + 1] w = (parent dir h)^[b + 1] w := by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ha, hb, hy, hy']
  have hab : a = b := by have := hG.iterate_inj this; omega
  rw [← ha, ← hb, hab]

/-! ### The sums `J(x)` -/

/-- `6Δh(w) = Σ_{y∼w} (h(y) - h(w))`. -/
def g6 (h : Pt 3 → ℝ) (w : Pt 3) : ℝ := 6 * discreteLaplacian h w

/-- `-Σ 6Δh(w)` over the sites `w = x + v`, `v ∈ Q_N`, with `p^k(w) = x` for some `k ≤ N`. -/
def Jsum (dir : Fin 6 → Pt 3) (h : Pt 3 → ℝ) (N : ℕ) (x : Pt 3) : ℝ :=
  -∑ v ∈ cube 3 N, if ∃ k ∈ Finset.range (N + 1), (parent dir h)^[k] (x + v) = x then
    g6 h (x + v) else 0

/-- `J(x) = -Σ_{w ∈ 𝒟(x)} 6Δh(w)`: under the hypotheses of Lemma 6.6, a descendant `w` with
`p^k(w) = x` has `k ≤ ⌊|h(x)|⌋` and `w - x ∈ Q_k` (`J_eq_sum`). -/
def J (dir : Fin 6 → Pt 3) (h : Pt 3 → ℝ) (x : Pt 3) : ℝ := Jsum dir h ⌊|h x|⌋₊ x

theorem sum_indicator_superset {S T : Finset (Pt 3)} (D : Set (Pt 3)) (f : Pt 3 → ℝ)
    (hS : ∀ w ∈ D, w ∈ S) (hT : ∀ w ∈ D, w ∈ T) :
    ∑ w ∈ S, D.indicator f w = ∑ w ∈ T, D.indicator f w := by
  classical
  have hz : ∀ U : Finset (Pt 3), (∀ w ∈ D, w ∈ U) → ∀ w ∈ S ∪ T, w ∉ U → D.indicator f w = 0 :=
    fun U hU w _ hw => Set.indicator_of_notMem (fun hD => hw (hU w hD)) f
  rw [Finset.sum_subset Finset.subset_union_left (hz S hS),
    Finset.sum_subset Finset.subset_union_right (hz T hT)]

/-- `J(x) = -Σ_{w ∈ 𝒟(x)} 6Δh(w)`, the sum taken over any finite set containing `𝒟(x)`. -/
theorem J_eq_sum (hG : Good dir θ h) (hdir : ValidDirs dir) (x : Pt 3) (S : Finset (Pt 3))
    (hS : ∀ w, Desc dir h x w → w ∈ S) :
    J dir h x = -∑ w ∈ S, {w | Desc dir h x w}.indicator (g6 h) w := by
  unfold J Jsum
  rw [neg_inj]
  have step : ∀ v, (if ∃ k ∈ Finset.range (⌊|h x|⌋₊ + 1), (parent dir h)^[k] (x + v) = x then
      g6 h (x + v) else 0) = {w | Desc dir h x w}.indicator (g6 h) (x + v) := by
    intro v
    by_cases hv : Desc dir h x (x + v)
    · rw [Set.indicator_of_mem (s := {w | Desc dir h x w}) hv, if_pos]
      obtain ⟨k, hk⟩ := hv
      exact ⟨k, Finset.mem_range.2 (Nat.lt_succ_of_le (hG.le_bnd hk)), hk⟩
    · rw [Set.indicator_of_notMem (s := {w | Desc dir h x w}) hv, if_neg]
      rintro ⟨k, -, hk⟩; exact hv ⟨k, hk⟩
  rw [Finset.sum_congr rfl (fun v _ => step v)]
  rw [← Finset.sum_image (f := fun w => {w | Desc dir h x w}.indicator (g6 h) w)
    (fun a _ b _ hab => add_left_cancel hab)]
  exact sum_indicator_superset _ _ (fun w hw => hG.desc_mem hdir hw) hS

/-- The recursion `J(x) = -6Δh(x) + Σ_{p(w) = x} J(w)`: "`𝒟(x)` is the disjoint union of `{x}` and
the sets `𝒟(w)` with `p(w) = x`". -/
theorem J_rec (hG : Good dir θ h) (hdir : ValidDirs dir) (x : Pt 3) :
    J dir h x = -g6 h x +
      ∑ q : Fin 3 × Bool, if parent dir h (nb x q) = x then J dir h (nb x q) else 0 := by
  set S := (cube 3 ⌊|h x|⌋₊).image (x + ·) with hSdef
  have hS : ∀ w, Desc dir h x w → w ∈ S := fun w hw => hG.desc_mem hdir hw
  have hxS : x ∈ S := Finset.mem_image.2 ⟨0, by simp [cube], add_zero x⟩
  have hchild : ∀ q, parent dir h (nb x q) = x →
      J dir h (nb x q) = -∑ w ∈ S, {w | Desc dir h (nb x q) w}.indicator (g6 h) w :=
    fun q hq => J_eq_sum hG hdir _ S (fun w hw => hS w (desc_of_parent hq hw))
  have hsplit : ∀ w, {w | Desc dir h x w}.indicator (g6 h) w = (if w = x then g6 h w else 0) +
      ∑ q : Fin 3 × Bool,
        if parent dir h (nb x q) = x then {w | Desc dir h (nb x q) w}.indicator (g6 h) w
        else 0 := by
    intro w
    by_cases hwx : w = x
    · subst hwx
      rw [Set.indicator_of_mem (s := {w' | Desc dir h w w'}) (desc_self w), if_pos rfl, Finset.sum_eq_zero, add_zero]
      intro q _
      split_ifs with hq
      · exact Set.indicator_of_notMem (s := {w' | Desc dir h (nb w q) w'})
          (hG.not_desc_of_parent hq) _
      · rfl
    · rw [if_neg hwx, zero_add]
      by_cases hd : Desc dir h x w
      · rw [Set.indicator_of_mem (s := {w | Desc dir h x w}) hd]
        obtain ⟨y, hy, hyw⟩ := exists_child hd hwx
        obtain ⟨q₀, hq₀⟩ := eq_nb_parent hdir h y
        rw [hy] at hq₀
        rw [Finset.sum_eq_single q₀]
        · rw [← hq₀, if_pos hy, Set.indicator_of_mem (s := {w' | Desc dir h y w'}) hyw]
        · intro q _ hne
          split_ifs with hq
          · refine Set.indicator_of_notMem (fun hqd => hne ?_) _
            apply nb_injective x
            rw [← hq₀]
            exact hG.child_unique hq hy hqd hyw
          · rfl
        · intro hq; exact absurd (Finset.mem_univ q₀) hq
      · rw [Set.indicator_of_notMem (s := {w | Desc dir h x w}) hd, Finset.sum_eq_zero]
        intro q _
        split_ifs with hq
        · exact Set.indicator_of_notMem (s := {w' | Desc dir h (nb x q) w'})
            (fun hqd => hd (desc_of_parent hq hqd)) _
        · rfl
  rw [J_eq_sum hG hdir x S hS, Finset.sum_congr rfl (fun w _ => hsplit w), Finset.sum_add_distrib,
    Finset.sum_ite_eq' S x, if_pos hxS, Finset.sum_comm, neg_add, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl (fun q _ => ?_)
  by_cases hq : parent dir h (nb x q) = x
  · rw [if_pos hq, hchild q hq]
    simp only [hq, if_true]
  · rw [if_neg hq]
    simp [hq]

/-- `|J(x)| ≤ η|h(p(x))|/(1 - 5/θ)`: each site has at most five children, whose parents' values
are at most `θ⁻¹|h(p(x))|`. -/
theorem J_bound (hG : Good dir θ h) (hdir : ValidDirs dir) {η : ℝ} (hη : 0 < η)
    (hL : ∀ x, 6 * |discreteLaplacian h x| ≤ η * |h (parent dir h x)|) (x : Pt 3) :
    |J dir h x| ≤ η / (1 - 5 / θ) * |h (parent dir h x)| := by
  have hθ := hG.hθ
  have hθ0 : 0 < θ := by linarith
  have h5 : 0 < 1 - 5 / θ := by rw [sub_pos, div_lt_one hθ0]; exact hθ
  set B := η / (1 - 5 / θ) with hB
  have hB0 : 0 ≤ B := div_nonneg hη.le h5.le
  have hBη : B * (1 - 5 / θ) = η := div_mul_cancel₀ η h5.ne'
  suffices key : ∀ n : ℕ, ∀ x, ⌊|h x|⌋₊ ≤ n → |J dir h x| ≤ B * |h (parent dir h x)| from
    key _ x le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hxn
    rw [J_rec hG hdir x]
    obtain ⟨q₀, hq₀⟩ := parent_nb hdir h x
    have hchild : ∀ q, |if parent dir h (nb x q) = x then J dir h (nb x q) else 0| ≤
        if q = q₀ then 0 else B * |h x| := by
      intro q
      split_ifs with hq hqq hqq
      · exfalso; subst hqq; rw [← hq₀] at hq; exact hG.parent_parent_ne x hq
      · have hlt : ⌊|h (nb x q)|⌋₊ < n := lt_of_lt_of_le (hG.floor_lt hq) hxn
        have := ih _ hlt (nb x q) le_rfl
        rwa [hq] at this
      · simp
      · simp only [abs_zero]; positivity
    have hsum : ∑ q : Fin 3 × Bool, (if q = q₀ then (0 : ℝ) else B * |h x|) = 5 * (B * |h x|) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, Finset.filter_ne']
      rw [Finset.card_erase_of_mem (Finset.mem_univ _)]
      simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
        nsmul_eq_mul]
      norm_num
    have hg : |g6 h x| ≤ η * |h (parent dir h x)| := by
      unfold g6; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]; exact hL x
    have e1 : |h x| ≤ |h (parent dir h x)| / θ := by
      rw [le_div_iff₀ hθ0]; linarith [hG.grow x]
    have e2 : B * |h (parent dir h x)| =
        η * |h (parent dir h x)| + 5 * B * (|h (parent dir h x)| / θ) := by
      rw [← hBη]; field_simp; ring
    calc |-g6 h x + ∑ q : Fin 3 × Bool,
          if parent dir h (nb x q) = x then J dir h (nb x q) else 0|
        ≤ |g6 h x| + ∑ q : Fin 3 × Bool,
            |if parent dir h (nb x q) = x then J dir h (nb x q) else 0| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_neg]
          gcongr
          exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ η * |h (parent dir h x)| + 5 * (B * |h x|) := by
          rw [← hsum]
          gcongr with q
          exact hchild q
      _ ≤ η * |h (parent dir h x)| + 5 * B * (|h (parent dir h x)| / θ) := by
          rw [← mul_assoc]; gcongr
      _ = B * |h (parent dir h x)| := e2.symm

/-! ### The conductances -/

/-- The conductance of `{x, x + e_j}`: `1 + J(x)/(h(p(x)) - h(x))` if it is `{x, p(x)}`,
`1 + J(x + e_j)/(h(x) - h(x + e_j))` if it is `{x + e_j, p(x + e_j)}`, and `1` otherwise. -/
def cond (dir : Fin 6 → Pt 3) (h : Pt 3 → ℝ) (x : Pt 3) (j : Fin 3) : ℝ :=
  if parent dir h x = x + unitVec j then 1 + J dir h x / (h (x + unitVec j) - h x)
  else if parent dir h (x + unitVec j) = x then
    1 + J dir h (x + unitVec j) / (h x - h (x + unitVec j))
  else 1

theorem corr_bound (hG : Good dir θ h) (hdir : ValidDirs dir) {η : ℝ} (hη : 0 < η)
    (hL : ∀ x, 6 * |discreteLaplacian h x| ≤ η * |h (parent dir h x)|) (y : Pt 3) :
    |J dir h y / (h (parent dir h y) - h y)| ≤ η / ((1 - 5 / θ) * (1 - 1 / θ)) := by
  have hJ := J_bound hG hdir hη hL y
  have hθ := hG.hθ
  have hθ0 : 0 < θ := by linarith
  have hθ1 : 0 < 1 - 1 / θ := by rw [sub_pos, div_lt_one hθ0]; linarith
  have h5 : 0 < 1 - 5 / θ := by rw [sub_pos, div_lt_one hθ0]; exact hθ
  have hya : θ * |h y| ≤ |h (parent dir h y)| := hG.grow y
  have hy1 := hG.one_le y
  have ha0 : 0 < |h (parent dir h y)| := by nlinarith
  have hden : (1 - 1 / θ) * |h (parent dir h y)| ≤ |h (parent dir h y) - h y| := by
    have h1 := abs_sub_abs_le_abs_sub (h (parent dir h y)) (h y)
    have h2 : |h y| ≤ |h (parent dir h y)| / θ := by rw [le_div_iff₀ hθ0]; linarith
    calc (1 - 1 / θ) * |h (parent dir h y)| = |h (parent dir h y)| - |h (parent dir h y)| / θ := by
          ring
      _ ≤ |h (parent dir h y)| - |h y| := by linarith
      _ ≤ _ := h1
  rw [abs_div, div_le_iff₀ (lt_of_lt_of_le (mul_pos hθ1 ha0) hden)]
  calc |J dir h y| ≤ η / (1 - 5 / θ) * |h (parent dir h y)| := hJ
    _ = η / ((1 - 5 / θ) * (1 - 1 / θ)) * ((1 - 1 / θ) * |h (parent dir h y)|) := by
        have e : η / ((1 - 5 / θ) * (1 - 1 / θ)) * (1 - 1 / θ) = η / (1 - 5 / θ) := by
          rw [← div_div, div_mul_cancel₀ _ hθ1.ne']
        rw [← mul_assoc, e]
    _ ≤ η / ((1 - 5 / θ) * (1 - 1 / θ)) * |h (parent dir h y) - h y| := by
        gcongr

theorem cond_bound (hG : Good dir θ h) (hdir : ValidDirs dir) {η : ℝ} (hη : 0 < η)
    (hL : ∀ x, 6 * |discreteLaplacian h x| ≤ η * |h (parent dir h x)|) (x : Pt 3) (j : Fin 3) :
    |cond dir h x j - 1| ≤ η / ((1 - 5 / θ) * (1 - 1 / θ)) := by
  have hθ := hG.hθ
  have hθ0 : 0 < θ := by linarith
  have hθ1 : 0 < 1 - 1 / θ := by rw [sub_pos, div_lt_one hθ0]; linarith
  have h5 : 0 < 1 - 5 / θ := by rw [sub_pos, div_lt_one hθ0]; exact hθ
  unfold cond
  split_ifs with h1 h2
  · rw [add_sub_cancel_left, ← h1]; exact corr_bound hG hdir hη hL x
  · rw [add_sub_cancel_left]
    have := corr_bound hG hdir hη hL (x + unitVec j)
    rwa [h2] at this
  · rw [sub_self, abs_zero]; exact div_nonneg hη.le (mul_pos h5 hθ1).le

theorem cond_mul_fwd (hG : Good dir θ h) (x : Pt 3) (j : Fin 3) :
    cond dir h x j * (h (x + unitVec j) - h x) = (h (x + unitVec j) - h x) +
      (if parent dir h x = x + unitVec j then J dir h x else 0) -
      (if parent dir h (x + unitVec j) = x then J dir h (x + unitVec j) else 0) := by
  unfold cond
  by_cases h1 : parent dir h x = x + unitVec j
  · have h2 : ¬ parent dir h (x + unitVec j) = x := by
      intro h2; have := hG.parent_parent_ne x; rw [h1, h2] at this; exact this rfl
    have hne : h (x + unitVec j) - h x ≠ 0 := by
      intro he; have := hG.lt_parent x; rw [h1, ← sub_eq_zero.1 he] at this
      exact lt_irrefl _ this
    rw [if_pos h1, if_pos h1, if_neg h2]
    field_simp
    ring
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : parent dir h (x + unitVec j) = x
    · have hne : h x - h (x + unitVec j) ≠ 0 := by
        intro he; have := hG.lt_parent (x + unitVec j); rw [h2, sub_eq_zero.1 he] at this
        exact lt_irrefl _ this
      rw [if_pos h2, if_pos h2]
      field_simp
      ring
    · rw [if_neg h2, if_neg h2]; ring

theorem cond_mul_bwd (hG : Good dir θ h) (x : Pt 3) (j : Fin 3) :
    cond dir h (x - unitVec j) j * (h (x - unitVec j) - h x) = (h (x - unitVec j) - h x) +
      (if parent dir h x = x - unitVec j then J dir h x else 0) -
      (if parent dir h (x - unitVec j) = x then J dir h (x - unitVec j) else 0) := by
  unfold cond
  rw [sub_add_cancel]
  by_cases h1 : parent dir h (x - unitVec j) = x
  · have h2 : ¬ parent dir h x = x - unitVec j := by
      intro h2; have := hG.parent_parent_ne (x - unitVec j); rw [h1] at this; exact this h2
    have hne : h x - h (x - unitVec j) ≠ 0 := by
      intro he; have := hG.lt_parent (x - unitVec j); rw [h1, sub_eq_zero.1 he] at this
      exact lt_irrefl _ this
    rw [if_pos h1, if_pos h1, if_neg h2]
    field_simp
    ring
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : parent dir h x = x - unitVec j
    · have hne : h (x - unitVec j) - h x ≠ 0 := by
        intro he; have := hG.lt_parent x; rw [h2, ← sub_eq_zero.1 he] at this
        exact lt_irrefl _ this
      rw [if_pos h2, if_pos h2]
      field_simp
      ring
    · rw [if_neg h2, if_neg h2]; ring

/-- `Σ_{y∼x} c(x,y)(h(y) - h(x)) = 6Δh(x) + J(x) - Σ_{p(w)=x} J(w) = 0`. -/
theorem cond_harmonic (hG : Good dir θ h) (hdir : ValidDirs dir) (x : Pt 3) :
    condLap (cond dir h) h x = 0 := by
  unfold condLap
  simp only [cond_mul_fwd hG, cond_mul_bwd hG]
  have e1 : ∑ j : Fin 3, ((h (x + unitVec j) - h x) + (h (x - unitVec j) - h x)) = g6 h x := by
    unfold g6 discreteLaplacian; push_cast; ring
  have e2 : ∑ j : Fin 3, ((if parent dir h x = x + unitVec j then J dir h x else 0) +
      (if parent dir h x = x - unitVec j then J dir h x else 0)) = J dir h x := by
    rw [sum_nb x (fun y => if parent dir h x = y then J dir h x else 0)]
    obtain ⟨q₀, hq₀⟩ := parent_nb hdir h x
    simp only [hq₀, (nb_injective x).eq_iff]
    simp
  have e3 : ∑ j : Fin 3, ((if parent dir h (x + unitVec j) = x then J dir h (x + unitVec j) else 0) +
      (if parent dir h (x - unitVec j) = x then J dir h (x - unitVec j) else 0)) =
      ∑ q : Fin 3 × Bool, if parent dir h (nb x q) = x then J dir h (nb x q) else 0 :=
    sum_nb x (fun y => if parent dir h y = x then J dir h y else 0)
  have hrec := J_rec hG hdir x
  calc _ = ∑ j : Fin 3, ((h (x + unitVec j) - h x) + (h (x - unitVec j) - h x)) +
        ∑ j : Fin 3, ((if parent dir h x = x + unitVec j then J dir h x else 0) +
          (if parent dir h x = x - unitVec j then J dir h x else 0)) -
        ∑ j : Fin 3, ((if parent dir h (x + unitVec j) = x then J dir h (x + unitVec j) else 0) +
          (if parent dir h (x - unitVec j) = x then J dir h (x - unitVec j) else 0)) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun j _ => by ring)
    _ = 0 := by rw [e1, e2, e3, hrec, g6]; ring

/-! ### Translation equivariance -/

/-- The parent is translation equivariant. -/
theorem parent_shift (dir : Fin 6 → Pt 3) (h : Pt 3 → ℝ) (z x : Pt 3) :
    parent dir (shiftF z h) x + z = parent dir h (x + z) := by
  unfold parent
  rw [find_congr (exists_maxDir dir (shiftF z h) x) (exists_maxDir dir h (x + z))
    (fun i => by simp only [shiftF, add_right_comm])]
  abel

theorem iterate_parent_shift (dir : Fin 6 → Pt 3) (h : Pt 3 → ℝ) (z w : Pt 3) (k : ℕ) :
    (parent dir (shiftF z h))^[k] w + z = (parent dir h)^[k] (w + z) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', parent_shift, ih]

theorem g6_shift (h : Pt 3 → ℝ) (z w : Pt 3) : g6 (shiftF z h) w = g6 h (w + z) := by
  simp only [g6, discreteLaplacian, shiftF, add_right_comm _ (unitVec _) z, sub_add_eq_add_sub]

theorem J_shift (dir : Fin 6 → Pt 3) (h : Pt 3 → ℝ) (z x : Pt 3) :
    J dir (shiftF z h) x = J dir h (x + z) := by
  unfold J
  change Jsum dir (shiftF z h) ⌊|h (x + z)|⌋₊ x = Jsum dir h ⌊|h (x + z)|⌋₊ (x + z)
  generalize ⌊|h (x + z)|⌋₊ = N
  unfold Jsum
  congr 1
  refine Finset.sum_congr rfl (fun v _ => ?_)
  refine if_congr ?_ ?_ rfl
  · refine exists_congr fun k => and_congr_right fun _ => ?_
    rw [← add_left_inj z, iterate_parent_shift, add_right_comm x v z]
  · rw [g6_shift, add_right_comm x v z]

theorem cond_shift (dir : Fin 6 → Pt 3) (h : Pt 3 → ℝ) (z x : Pt 3) (j : Fin 3) :
    cond dir (shiftF z h) x j = cond dir h (x + z) j := by
  unfold cond
  have e1 : parent dir (shiftF z h) x = x + unitVec j ↔ parent dir h (x + z) = x + z + unitVec j := by
    rw [← add_left_inj z, parent_shift, add_right_comm x (unitVec j) z]
  have e2 : parent dir (shiftF z h) (x + unitVec j) = x ↔
      parent dir h (x + z + unitVec j) = x + z := by
    rw [← add_left_inj z, parent_shift, add_right_comm x (unitVec j) z]
  refine if_congr e1 ?_ (if_congr e2 ?_ rfl)
  · rw [J_shift]; simp only [shiftF, add_right_comm x (unitVec j) z]
  · rw [J_shift]; simp only [shiftF, add_right_comm x (unitVec j) z]

/-! ### Measurability -/

section Meas

open MeasureTheory

theorem measurable_parent (dir : Fin 6 → Pt 3) (y : Pt 3) :
    Measurable fun h : Pt 3 → ℝ => parent dir h y := by
  apply measurable_to_countable'
  intro z
  have : (fun h : Pt 3 → ℝ => parent dir h y) ⁻¹' {z} = ⋃ i ∈ {i : Fin 6 | y + dir i = z},
      ({h : Pt 3 → ℝ | ∀ i', |h (y + dir i')| ≤ |h (y + dir i)|} ∩
        ⋂ j ∈ {j : Fin 6 | j < i}, {h : Pt 3 → ℝ | ∀ i', |h (y + dir i')| ≤ |h (y + dir j)|}ᶜ) := by
    ext h
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_setOf_eq, Set.mem_compl_iff, exists_prop]
    unfold parent
    constructor
    · intro hz
      exact ⟨_, hz, Fin.find_spec (exists_maxDir dir h y),
        fun j hj => Fin.find_min (exists_maxDir dir h y) hj⟩
    · rintro ⟨i, hi, hP⟩; rw [(Fin.find_eq_iff (exists_maxDir dir h y)).2 hP]; exact hi
  rw [this]
  have hP : ∀ i : Fin 6,
      MeasurableSet {h : Pt 3 → ℝ | ∀ i', |h (y + dir i')| ≤ |h (y + dir i)|} := by
    intro i
    simp only [Set.setOf_forall]
    exact MeasurableSet.iInter fun i' => measurableSet_le (by fun_prop) (by fun_prop)
  exact MeasurableSet.biUnion (Set.to_countable _) fun i _ => (hP i).inter
    (MeasurableSet.biInter (Set.to_countable _) fun j _ => (hP j).compl)

theorem measurable_iterate (dir : Fin 6 → Pt 3) (w : Pt 3) (k : ℕ) :
    Measurable fun h : Pt 3 → ℝ => (parent dir h)^[k] w := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    have hm : Measurable fun p : (Pt 3 → ℝ) × Pt 3 => parent dir p.1 p.2 :=
      measurable_from_prod_countable_left (fun y => measurable_parent dir y)
    exact hm.comp (measurable_id.prodMk ih)

theorem measurable_g6 (w : Pt 3) : Measurable fun h : Pt 3 → ℝ => g6 h w := by
  unfold g6 discreteLaplacian
  fun_prop

theorem measurable_Jsum (dir : Fin 6 → Pt 3) (N : ℕ) (x : Pt 3) :
    Measurable fun h : Pt 3 → ℝ => Jsum dir h N x := by
  unfold Jsum
  refine (Finset.measurable_sum _ (fun v _ => ?_)).neg
  refine Measurable.ite ?_ (measurable_g6 _) measurable_const
  simp only [Set.setOf_exists, Set.setOf_and]
  exact MeasurableSet.iUnion fun k => (MeasurableSet.const _).inter
    (measurable_iterate dir (x + v) k (measurableSet_singleton x))

theorem measurable_J (dir : Fin 6 → Pt 3) (x : Pt 3) : Measurable fun h : Pt 3 → ℝ => J dir h x := by
  have h1 : Measurable fun p : (Pt 3 → ℝ) × ℕ => Jsum dir p.1 p.2 x := by
    apply measurable_from_prod_countable_left
    intro N
    exact measurable_Jsum dir N x
  have h2 : Measurable fun h : Pt 3 → ℝ => (h, ⌊|h x|⌋₊) :=
    measurable_id.prodMk (Nat.measurable_floor.comp (measurable_pi_apply x).abs)
  have h3 := h1.comp h2
  have e : ((fun p : (Pt 3 → ℝ) × ℕ => Jsum dir p.1 p.2 x) ∘ fun h : Pt 3 → ℝ => (h, ⌊|h x|⌋₊)) =
      fun h => J dir h x := by
    funext h; simp only [Function.comp_apply, J]
  rwa [e] at h3

theorem measurable_cond (dir : Fin 6 → Pt 3) (x : Pt 3) (j : Fin 3) :
    Measurable fun h : Pt 3 → ℝ => cond dir h x j := by
  unfold cond
  have hJ1 := measurable_J dir x
  have hJ2 := measurable_J dir (x + unitVec j)
  refine Measurable.ite ?_ ?_ (Measurable.ite ?_ ?_ measurable_const)
  · exact measurable_parent dir x (measurableSet_singleton _)
  · fun_prop
  · exact measurable_parent dir _ (measurableSet_singleton _)
  · fun_prop

end Meas

end CorrectionLemma

open CorrectionLemma in
/-- **Lemma 6.6.** Let `θ > 5` and `η > 0` with `β = η/((1 - 5/θ)(1 - 1/θ)) < 1`, and let
`h : ℤ³ → ℝ` satisfy `|h| ≥ 1`. For every `x`, let `p(x)` be a neighbour of `x` at which `|h|` is
largest, with ties broken by a fixed order of the six directions, and suppose that (6.4)
`|h(p(x))| ≥ θ|h(x)|` and `6|Δh(x)| ≤ η|h(p(x))|` for every `x`. Then `h` is `c`-harmonic for some
conductances `c` with `|c - 1| ≤ β`. These conductances are a measurable function of `h`, and
translating `h` translates them. -/
theorem lemma_6_6 {θ η : ℝ} (hθ : 5 < θ) (hη : 0 < η)
    (hβ : η / ((1 - 5 / θ) * (1 - 1 / θ)) < 1) (dir : Fin 6 → Pt 3) (hdir : ValidDirs dir) :
    ∃ Φ : (Pt 3 → ℝ) → (Pt 3 → Fin 3 → ℝ), Measurable Φ ∧
      ∀ h : Pt 3 → ℝ, (∀ x, 1 ≤ |h x|) →
        (∀ x, θ * |h x| ≤ |h (parent dir h x)| ∧
          6 * |discreteLaplacian h x| ≤ η * |h (parent dir h x)|) →
        (∀ x j, |Φ h x j - 1| ≤ η / ((1 - 5 / θ) * (1 - 1 / θ))) ∧ CHarmonic (Φ h) h ∧
          ∀ z : Pt 3, Φ (shiftF z h) = shiftC z (Φ h) := by
  -- `β < 1` is not needed for the conclusion (only `|c - 1| ≤ β` is claimed)
  have _ := hβ
  refine ⟨fun h x j => cond dir h x j, ?_, ?_⟩
  · exact measurable_pi_lambda _ fun x => measurable_pi_lambda _ fun j => measurable_cond dir x j
  · intro h h1 h64
    have hG : Good dir θ h := ⟨hθ, h1, fun x => (h64 x).1⟩
    have hL : ∀ x, 6 * |discreteLaplacian h x| ≤ η * |h (parent dir h x)| := fun x => (h64 x).2
    refine ⟨fun x j => cond_bound hG hdir hη hL x j, fun x => cond_harmonic hG hdir x,
      fun z => ?_⟩
    funext x j
    exact cond_shift dir h z x j

end StationaryHarmonic.Homogenization
