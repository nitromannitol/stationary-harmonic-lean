import StationaryHarmonic.Lattice.PlanarPeriodic.Reduced

/-!
# Formalization, first extension: Section 5.1 on a reduced network

Lemmas 5.3, 5.4, 5.1 and 5.5 (numbers of `Lattice/Superlevel.lean`, `Lattice/Polygon.lean`,
`Lattice/Signs.lean`, `Lattice/Affine.lean`) on a reduced
periodic planar network `N` (the 3-connected core of a periodic plane graph, `ReducedNet`).
`F = (Φ₁, Φ₂, h)` (`trip`), and the elements of `𝒱` up to constants are `ℓ · F` (`lin`).
"Changes sign at least four times in cyclic order" is `VertexAlt4` at a vertex (increments to the
neighbours, in the order of the rotation) and `FaceAlt4` along a face (increments along the face
walk, starting with the dart `d`).

| Lean | Step | Paper |
| --- | --- | --- |
| `reduced_superlevel` | F1 | Lemma 5.3 |
| `reduced_noncollinear` | F2 | Lemma 5.4 (corners; Menger and `K₃,₃` in place of rays and diagonals) |
| `reduced_count` | F3 | Lemma 5.1 (Euler's formula; increments without zeros) |
| `reduced_no_alt` | F4 | Lemma 5.5, first paragraph (all `ℓ`, by Fubini over `ℓ`) |
| `reduced_polygon` | F5 | Lemma 5.5, Step 1 (polygon argument at faces and at vertices) |
| `reduced_propagate` | F6 | Lemma 5.5, Step 2 |
| `reduced_affine` | F | Lemma 5.5 on the core |
-/

noncomputable section

open Finset MeasureTheory

namespace StationaryHarmonic.Lattice.PlanarPeriodic

variable {V' : Type}

/-- `F = (Φ₁, Φ₂, h)`. -/
def trip (Φ : V' → Fin 2 → ℝ) (h : V' → ℝ) (x : V') : Fin 3 → ℝ := ![Φ x 0, Φ x 1, h x]

/-- `ℓ · F`. -/
def lin (ℓ : Fin 3 → ℝ) (F : V' → Fin 3 → ℝ) (x : V') : ℝ := ∑ k, ℓ k * F x k

/-- The increments of `f` from `v` to its neighbours change sign at least four times in the cyclic
order of the rotation. -/
def VertexAlt4 (N : ReducedNet V') (f : V' → ℝ) (v : V') : Prop :=
  ∃ w, N.graph.Adj v w ∧ ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ c < N.graph.degree v ∧
    0 < f w - f v ∧ f ((N.rot.succ v)^[a] w) - f v < 0 ∧
    0 < f ((N.rot.succ v)^[b] w) - f v ∧ f ((N.rot.succ v)^[c] w) - f v < 0

/-- The increment of `f` along the `k`-th dart of the face of the dart `d`. -/
def faceIncr (N : ReducedNet V') (f : V' → ℝ) (d : V' × V') (k : ℕ) : ℝ :=
  f (N.rot.faceSucc^[k] d).2 - f (N.rot.faceSucc^[k] d).1

/-- The increments of `f` along the face of the dart `d` change sign at least four times in cyclic
order (starting with the dart `d`). -/
def FaceAlt4 (N : ReducedNet V') (f : V' → ℝ) (d : V' × V') : Prop :=
  ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ c < Function.minimalPeriod N.rot.faceSucc d ∧
    0 < faceIncr N f d 0 ∧ faceIncr N f d a < 0 ∧ 0 < faceIncr N f d b ∧ faceIncr N f d c < 0

namespace OnCoreAux

theorem lin_trip (ℓ : Fin 3 → ℝ) (Φ : V' → Fin 2 → ℝ) (h : V' → ℝ) (x : V') :
    lin ℓ (trip Φ h) x = ℓ 0 * Φ x 0 + ℓ 1 * Φ x 1 + ℓ 2 * h x := by
  simp [lin, trip, Fin.sum_univ_three]

/-- Two slopes agreeing on two independent directions agree. -/
theorem slope_unique {a b c : Fin 2 → ℝ} (hnc : ¬ Collinear3 a b c) {s s' : Fin 2 → ℝ}
    {hb hc : ℝ} (h1 : hb = s 0 * (b 0 - a 0) + s 1 * (b 1 - a 1))
    (h2 : hc = s 0 * (c 0 - a 0) + s 1 * (c 1 - a 1))
    (h1' : hb = s' 0 * (b 0 - a 0) + s' 1 * (b 1 - a 1))
    (h2' : hc = s' 0 * (c 0 - a 0) + s' 1 * (c 1 - a 1)) : s = s' := by
  unfold Collinear3 at hnc
  have e1 : (s 0 - s' 0) * (b 0 - a 0) + (s 1 - s' 1) * (b 1 - a 1) = 0 := by linarith
  have e2 : (s 0 - s' 0) * (c 0 - a 0) + (s 1 - s' 1) * (c 1 - a 1) = 0 := by linarith
  have k0 : (s 0 - s' 0) * ((b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)) = 0 := by
    linear_combination (c 1 - a 1) * e1 - (b 1 - a 1) * e2
  have k1 : (s 1 - s' 1) * ((b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)) = 0 := by
    linear_combination (b 0 - a 0) * e2 - (c 0 - a 0) * e1
  rcases mul_eq_zero.1 k0 with h0 | h0
  · rcases mul_eq_zero.1 k1 with h1 | h1
    · ext i; fin_cases i <;> simp <;> linarith
    · exact absurd h1 hnc
  · exact absurd h0 hnc

/-- A plane `ℓ · F = const` through three points with noncollinear `Φ`-images is the graph of an
affine function of `Φ`. -/
theorem slope_of_lin {Φ : V' → Fin 2 → ℝ} {h : V' → ℝ} {ℓ : Fin 3 → ℝ} (hℓ : ℓ ≠ 0) {a b c : V'}
    (hnc : ¬ Collinear3 (Φ a) (Φ b) (Φ c)) (hb : lin ℓ (trip Φ h) b = lin ℓ (trip Φ h) a)
    (hc : lin ℓ (trip Φ h) c = lin ℓ (trip Φ h) a) :
    ∃ s : Fin 2 → ℝ, ∀ x, lin ℓ (trip Φ h) x = lin ℓ (trip Φ h) a →
      h x - h a = s 0 * (Φ x 0 - Φ a 0) + s 1 * (Φ x 1 - Φ a 1) := by
  simp only [lin_trip] at hb hc
  have h2 : ℓ 2 ≠ 0 := by
    intro h2
    rw [h2] at hb hc
    have e1 : ℓ 0 * (Φ b 0 - Φ a 0) + ℓ 1 * (Φ b 1 - Φ a 1) = 0 := by linarith
    have e2 : ℓ 0 * (Φ c 0 - Φ a 0) + ℓ 1 * (Φ c 1 - Φ a 1) = 0 := by linarith
    have := slope_unique (s := ![ℓ 0, ℓ 1]) (s' := 0) (hb := 0) (hc := 0) hnc
      (by simp; linarith) (by simp; linarith) (by simp) (by simp)
    apply hℓ
    ext i
    fin_cases i
    · simpa using congrFun this 0
    · simpa using congrFun this 1
    · simpa using h2
  refine ⟨![-(ℓ 0 / ℓ 2), -(ℓ 1 / ℓ 2)], fun x hx => ?_⟩
  simp only [lin_trip] at hx
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp
  linarith

/-- The neighbour preceding `v` in the rotation at `w`. -/
theorem exists_pred {G : SimpleGraph V'} (R : RotationSystem G) {w v : V'} (h : G.Adj w v) :
    ∃ p, G.Adj w p ∧ R.succ w p = v := by
  obtain ⟨k, hk⟩ := R.cycle (R.succ_adj h) h
  refine ⟨(R.succ w)^[k] v, ?_, ?_⟩
  · clear hk
    induction k with
    | zero => exact h
    | succ k ih => rw [Function.iterate_succ_apply']; exact R.succ_adj ih
  · rw [← Function.iterate_succ_apply' (R.succ w), Function.iterate_succ_apply]
    exact hk


/-- A proper subspace spanned by at most two vectors is annihilated by a nonzero functional. -/
theorem exists_ann_two (a b : Fin 3 → ℝ) :
    ∃ L : (Fin 3 → ℝ) →ₗ[ℝ] ℝ, L ≠ 0 ∧ L a = 0 ∧ L b = 0 := by
  set W := Submodule.span ℝ ({a, b} : Set (Fin 3 → ℝ))
  have hW : W < ⊤ := by
    refine lt_top_iff_ne_top.2 fun h => ?_
    have h1 := finrank_span_le_card (R := ℝ) ({a, b} : Set (Fin 3 → ℝ))
    have h2 : (({a, b} : Set (Fin 3 → ℝ)).toFinset.card) ≤ 2 := by
      classical
      rw [Set.toFinset_insert, Set.toFinset_singleton]
      exact Finset.card_insert_le _ _
    change Module.finrank ℝ W ≤ _ at h1
    rw [h, finrank_top, Module.finrank_fin_fun] at h1
    omega
  obtain ⟨L, hL, hle⟩ := Submodule.exists_le_ker_of_lt_top W hW
  exact ⟨L, hL, hle (Submodule.subset_span (by simp)), hle (Submodule.subset_span (by simp))⟩

/-- **The polygon argument.** If the sides `D 0, …, D (n-1)` of a closed polygon in `ℝ³` are
annihilated by no nonzero functional, some functional takes the signs `+, -, +, -` on four sides in
increasing order. -/
theorem alt_of_span (n : ℕ) (D : ℕ → Fin 3 → ℝ) (hclose : ∑ i ∈ Finset.range n, D i = 0)
    (hspan : ∀ L : (Fin 3 → ℝ) →ₗ[ℝ] ℝ, (∀ i < n, L (D i) = 0) → L = 0) :
    ∃ L : (Fin 3 → ℝ) →ₗ[ℝ] ℝ, ∃ i₁ i₂ i₃ i₄ : ℕ, i₁ < i₂ ∧ i₂ < i₃ ∧ i₃ < i₄ ∧ i₄ < n ∧
      0 < L (D i₁) ∧ L (D i₂) < 0 ∧ 0 < L (D i₃) ∧ L (D i₄) < 0 := by
  classical
  set Q : ℕ → Fin 3 → ℝ := fun j => ∑ i ∈ Finset.range j, D i with hQ
  have hQ0 : Q 0 = 0 := by simp [hQ]
  have hQn : Q n = 0 := hclose
  have hDQ : ∀ i, D i = Q (i + 1) - Q i := fun i => by simp [hQ, Finset.sum_range_succ]
  -- if all `Q j`, `j < n`, lie in a subspace killed by `L`, then `L = 0`
  have hker : ∀ L : (Fin 3 → ℝ) →ₗ[ℝ] ℝ, (∀ j < n, L (Q j) = 0) → L = 0 := by
    intro L hL
    refine hspan L fun i hi => ?_
    rw [hDQ, map_sub]
    rcases Nat.lt_or_ge (i + 1) n with h | h
    · rw [hL _ h, hL _ hi, sub_zero]
    · have : i + 1 = n := by omega
      rw [this, hQn, map_zero, hL _ hi, sub_zero]
  -- the three indices
  have ex1 : ∃ j, j < n ∧ Q j ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨L, hL, -, -⟩ := exists_ann_two 0 0
    exact hL (hker L fun j hj => by rw [hcon j hj, map_zero])
  set j₁ := Nat.find ex1 with hj₁
  obtain ⟨hj₁n, hQ₁⟩ := Nat.find_spec ex1
  have ex2 : ∃ j, j < n ∧ Q j ∉ Submodule.span ℝ {Q j₁} := by
    by_contra hcon
    push Not at hcon
    obtain ⟨L, hL, h1, -⟩ := exists_ann_two (Q j₁) (Q j₁)
    refine hL (hker L fun j hj => ?_)
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 (hcon j hj)
    rw [← ht, map_smul, h1, smul_zero]
  set j₂ := Nat.find ex2 with hj₂
  obtain ⟨hj₂n, hQ₂⟩ := Nat.find_spec ex2
  have ex3 : ∃ j, j < n ∧ Q j ∉ Submodule.span ℝ {Q j₁, Q j₂} := by
    by_contra hcon
    push Not at hcon
    obtain ⟨L, hL, h1, h2⟩ := exists_ann_two (Q j₁) (Q j₂)
    refine hL (hker L fun j hj => ?_)
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.1 (hcon j hj)
    rw [← hab, map_add, map_smul, map_smul, h1, h2, smul_zero, smul_zero, add_zero]
  set j₃ := Nat.find ex3 with hj₃
  obtain ⟨hj₃n, hQ₃⟩ := Nat.find_spec ex3
  -- the order of the indices
  have h12 : j₁ < j₂ := by
    by_contra hle
    push Not at hle
    apply hQ₂
    rcases hle.lt_or_eq with h | h
    · have : ¬ (j₂ < n ∧ Q j₂ ≠ 0) := Nat.find_min ex1 h
      have h0 : Q j₂ = 0 := by by_contra h0; exact this ⟨hj₂n, h0⟩
      change Q j₂ ∈ _
      rw [h0]; exact Submodule.zero_mem _
    · change Q j₂ ∈ _
      rw [congrArg Q h]; exact Submodule.mem_span_singleton_self _
  have h23 : j₂ < j₃ := by
    by_contra hle
    push Not at hle
    apply hQ₃
    rcases hle.lt_or_eq with h | h
    · have : ¬ (j₃ < n ∧ Q j₃ ∉ Submodule.span ℝ {Q j₁}) := Nat.find_min ex2 h
      have h0 : Q j₃ ∈ Submodule.span ℝ {Q j₁} := by by_contra h0; exact this ⟨hj₃n, h0⟩
      exact Submodule.span_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _)) h0
    · change Q j₃ ∈ _
      rw [congrArg Q h]; exact Submodule.subset_span (by simp)
  -- the functional with values `1, 0, 1` at `Q j₁, Q j₂, Q j₃`
  have hli : LinearIndependent ℝ ![Q j₃, Q j₂, Q j₁] := by
    rw [linearIndependent_finSucc]
    refine ⟨?_, ?_⟩
    · rw [linearIndependent_finSucc]
      refine ⟨?_, ?_⟩
      · rw [linearIndependent_finSucc]
        refine ⟨linearIndependent_empty_type, ?_⟩
        simpa using hQ₁
      · simpa [Fin.tail] using hQ₂
    · have : Set.range (Fin.tail ![Q j₃, Q j₂, Q j₁]) = {Q j₁, Q j₂} := by
        rw [show Fin.tail ![Q j₃, Q j₂, Q j₁] = ![Q j₂, Q j₁] from rfl, Matrix.range_cons,
          Matrix.range_cons, Matrix.range_empty, Set.union_empty]
        ext x; simp
      rw [this]; exact hQ₃
  set b := basisOfLinearIndependentOfCardEqFinrank hli (by simp) with hb
  set L := b.constr ℝ ![(1 : ℝ), 0, 1] with hL
  have L₁ : L (Q j₁) = 1 := by
    have := b.constr_basis ℝ ![(1 : ℝ), 0, 1] 2
    simpa [hb, hL] using this
  have L₂ : L (Q j₂) = 0 := by
    have := b.constr_basis ℝ ![(1 : ℝ), 0, 1] 1
    simpa [hb, hL] using this
  have L₃ : L (Q j₃) = 1 := by
    have := b.constr_basis ℝ ![(1 : ℝ), 0, 1] 0
    simpa [hb, hL] using this
  -- a side of each sign in each of the four intervals
  have hsum : ∀ a c, a ≤ c → ∑ i ∈ Finset.Ico a c, L (D i) = L (Q c) - L (Q a) := by
    intro a c hac
    rw [← map_sum, hQ]
    simp only
    rw [← Finset.sum_range_add_sum_Ico _ hac, map_add]
    ring
  obtain ⟨i₁, hi₁, hp₁⟩ : ∃ i ∈ Finset.Ico 0 j₁, 0 < L (D i) := by
    by_contra hcon
    push Not at hcon
    have := Finset.sum_nonpos hcon
    rw [hsum 0 j₁ (Nat.zero_le _), L₁, hQ0, map_zero] at this
    linarith
  obtain ⟨i₂, hi₂, hp₂⟩ : ∃ i ∈ Finset.Ico j₁ j₂, L (D i) < 0 := by
    by_contra hcon
    push Not at hcon
    have := Finset.sum_nonneg hcon
    rw [hsum j₁ j₂ h12.le, L₁, L₂] at this
    linarith
  obtain ⟨i₃, hi₃, hp₃⟩ : ∃ i ∈ Finset.Ico j₂ j₃, 0 < L (D i) := by
    by_contra hcon
    push Not at hcon
    have := Finset.sum_nonpos hcon
    rw [hsum j₂ j₃ h23.le, L₂, L₃] at this
    linarith
  obtain ⟨i₄, hi₄, hp₄⟩ : ∃ i ∈ Finset.Ico j₃ n, L (D i) < 0 := by
    by_contra hcon
    push Not at hcon
    have := Finset.sum_nonneg hcon
    rw [hsum j₃ n hj₃n.le, L₃, hQn, map_zero] at this
    linarith
  simp only [Finset.mem_Ico] at hi₁ hi₂ hi₃ hi₄
  exact ⟨L, i₁, i₂, i₃, i₄, by omega, by omega, by omega, by omega, hp₁, hp₂, hp₃, hp₄⟩


section Enum

variable {G : SimpleGraph V'} [G.LocallyFinite] (R : RotationSystem G)

omit [G.LocallyFinite] in
theorem iterate_adj {v w : V'} (h : G.Adj v w) (i : ℕ) : G.Adj v ((R.succ v)^[i] w) := by
  induction i with
  | zero => exact h
  | succ i ih => rw [Function.iterate_succ_apply']; exact R.succ_adj ih

omit [G.LocallyFinite] in
/-- Cancelling iterates of the rotation on the neighbours. -/
theorem iterate_cancel {v w : V'} (h : G.Adj v w) {i j : ℕ}
    (hij : (R.succ v)^[i] w = (R.succ v)^[i + j] w) : (R.succ v)^[j] w = w := by
  induction i with
  | zero => simpa using hij.symm
  | succ i ih =>
    apply ih
    have e : (R.succ v)^[i + 1 + j] w = R.succ v ((R.succ v)^[i + j] w) := by
      rw [show i + 1 + j = (i + j) + 1 by omega, Function.iterate_succ_apply']
    rw [Function.iterate_succ_apply', e] at hij
    exact R.succ_injOn v (iterate_adj R h i) (iterate_adj R h (i + j)) hij

/-- The neighbour `w` is a periodic point of the rotation at `v`. -/
theorem mem_periodicPts {v w : V'} (h : G.Adj v w) :
    w ∈ Function.periodicPts (R.succ v) := by
  classical
  have hmaps : ∀ i, (R.succ v)^[i] w ∈ G.neighborFinset v := fun i => by
    rw [SimpleGraph.mem_neighborFinset]; exact iterate_adj R h i
  obtain ⟨i, -, j, -, hne, hij⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range ((G.neighborFinset v).card + 1)) (t := G.neighborFinset v)
    (by simp) (fun i _ => hmaps i)
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · refine ⟨j - i, by omega, ?_⟩
    exact iterate_cancel R h (i := i) (j := j - i) (by rw [show i + (j - i) = j by omega]; exact hij)
  · refine ⟨i - j, by omega, ?_⟩
    exact iterate_cancel R h (i := j) (j := i - j) (by rw [show j + (i - j) = i by omega]; exact hij.symm)

/-- The neighbours of `v` are the `succ_v^i(w)`, `i < deg v`, each once. -/
theorem minimalPeriod_eq_degree {v w : V'} (h : G.Adj v w) :
    Function.minimalPeriod (R.succ v) w = G.degree v := by
  classical
  set p := Function.minimalPeriod (R.succ v) w with hp
  have hpos : 0 < p := Function.minimalPeriod_pos_of_mem_periodicPts (mem_periodicPts R h)
  have himage : (Finset.range p).image (fun i => (R.succ v)^[i] w) = G.neighborFinset v := by
    ext u
    simp only [Finset.mem_image, Finset.mem_range, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨i, -, rfl⟩; exact iterate_adj R h i
    · intro hu
      obtain ⟨k, hk⟩ := R.cycle h hu
      exact ⟨k % p, Nat.mod_lt _ hpos, by rw [Function.iterate_mod_minimalPeriod_eq, hk]⟩
  have hinj : Set.InjOn (fun i => (R.succ v)^[i] w) (Finset.range p) := by
    intro i hi j hj hij
    exact Function.iterate_injOn_Iio_minimalPeriod (by simpa using hi) (by simpa using hj) hij
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← himage, Finset.card_image_of_injOn hinj,
    Finset.card_range]

theorem sum_neighbor_eq {v w : V'} (h : G.Adj v w) (f : V' → ℝ) :
    ∑ u ∈ G.neighborFinset v, f u = ∑ i ∈ Finset.range (G.degree v), f ((R.succ v)^[i] w) := by
  classical
  rw [← minimalPeriod_eq_degree R h]
  set p := Function.minimalPeriod (R.succ v) w
  have hpos : 0 < p := Function.minimalPeriod_pos_of_mem_periodicPts (mem_periodicPts R h)
  have himage : (Finset.range p).image (fun i => (R.succ v)^[i] w) = G.neighborFinset v := by
    ext u
    simp only [Finset.mem_image, Finset.mem_range, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨i, -, rfl⟩; exact iterate_adj R h i
    · intro hu
      obtain ⟨k, hk⟩ := R.cycle h hu
      exact ⟨k % p, Nat.mod_lt _ hpos, by rw [Function.iterate_mod_minimalPeriod_eq, hk]⟩
  rw [← himage, Finset.sum_image]
  intro i hi j hj hij
  exact Function.iterate_injOn_Iio_minimalPeriod (by simpa using hi) (by simpa using hj) hij

end Enum


/-- The coefficients of a functional on `ℝ³`. -/
def coeffs (L : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) : Fin 3 → ℝ := fun k => L fun j => if k = j then 1 else 0

theorem apply_eq_sum (L : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) (x : Fin 3 → ℝ) :
    L x = ∑ k, coeffs L k * x k := by
  rw [LinearMap.pi_apply_eq_sum_univ L x]
  simp [coeffs, smul_eq_mul, mul_comm]

theorem eq_zero_of_coeffs (L : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) (h : coeffs L = 0) : L = 0 :=
  LinearMap.ext fun x => by rw [apply_eq_sum, h]; simp

theorem apply_sub_eq_lin (L : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) (F : V' → Fin 3 → ℝ) (x y : V') :
    L (F x - F y) = lin (coeffs L) F x - lin (coeffs L) F y := by
  rw [apply_eq_sum]
  simp only [lin, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- **F5 at a vertex.** -/
theorem polygon_vertex (N : ReducedNet V') (c : V' → V' → ℝ) (hc : PosCond N.graph c)
    (F : V' → Fin 3 → ℝ) (hF : ∀ k, GraphHarmonic N.graph c fun x => F x k) (v : V')
    (hno : ∀ ℓ : Fin 3 → ℝ, ¬ VertexAlt4 N (lin ℓ F) v) :
    ∃ ℓ : Fin 3 → ℝ, ℓ ≠ 0 ∧ ∀ w, N.graph.Adj v w → lin ℓ F w = lin ℓ F v := by
  classical
  haveI := N.infinite
  by_contra hcon
  push Not at hcon
  obtain ⟨w₀, hw₀⟩ : ∃ w, N.graph.Adj v w := by
    obtain ⟨x, hx⟩ := exists_ne v
    obtain ⟨p⟩ := N.connected.preconnected v x
    cases p with
    | nil => exact absurd rfl hx
    | cons h _ => exact ⟨_, h⟩
  set R := N.rot
  set d := N.graph.degree v with hd
  set W : ℕ → V' := fun i => (R.succ v)^[i] w₀ with hW
  have hWadj : ∀ i, N.graph.Adj v (W i) := iterate_adj R hw₀
  set D : ℕ → Fin 3 → ℝ := fun i => c v (W i) • (F (W i) - F v) with hD
  have hclose : ∑ i ∈ Finset.range d, D i = 0 := by
    ext k
    rw [Finset.sum_apply, Pi.zero_apply]
    have := hF k v
    rw [sum_neighbor_eq R hw₀] at this
    simpa [hD, hW] using this
  -- every neighbour is some `W i`, `i < d`
  have hcover : ∀ u, N.graph.Adj v u → ∃ i < d, W i = u := by
    intro u hu
    obtain ⟨k, hk⟩ := R.cycle hw₀ hu
    have hpos : 0 < Function.minimalPeriod (R.succ v) w₀ :=
      Function.minimalPeriod_pos_of_mem_periodicPts (mem_periodicPts R hw₀)
    refine ⟨k % Function.minimalPeriod (R.succ v) w₀, ?_, ?_⟩
    · rw [hd, ← minimalPeriod_eq_degree R hw₀]; exact Nat.mod_lt _ hpos
    · simp only [hW]; rw [Function.iterate_mod_minimalPeriod_eq, hk]
  have hspan : ∀ L : (Fin 3 → ℝ) →ₗ[ℝ] ℝ, (∀ i < d, L (D i) = 0) → L = 0 := by
    intro L hL
    by_contra hL0
    have hℓ : coeffs L ≠ 0 := fun h => hL0 (eq_zero_of_coeffs L h)
    obtain ⟨u, hu, hne⟩ := hcon (coeffs L) hℓ
    obtain ⟨i, hi, rfl⟩ := hcover u hu
    have := hL i hi
    rw [hD, map_smul, smul_eq_mul, apply_sub_eq_lin] at this
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd h0 (hc v (W i) (hWadj i)).1.ne'
    · exact hne (by linarith)
  obtain ⟨L, i₁, i₂, i₃, i₄, h12, h23, h34, h4d, p₁, p₂, p₃, p₄⟩ := alt_of_span d D hclose hspan
  have hsign : ∀ i, L (D i) = c v (W i) * (lin (coeffs L) F (W i) - lin (coeffs L) F v) := by
    intro i; rw [hD, map_smul, smul_eq_mul, apply_sub_eq_lin]
  have pos_iff : ∀ i, 0 < L (D i) → 0 < lin (coeffs L) F (W i) - lin (coeffs L) F v := by
    intro i h; rw [hsign] at h; exact pos_of_mul_pos_right h (hc v (W i) (hWadj i)).1.le
  have neg_iff : ∀ i, L (D i) < 0 → lin (coeffs L) F (W i) - lin (coeffs L) F v < 0 := by
    intro i h; rw [hsign] at h
    exact neg_of_mul_neg_right h (hc v (W i) (hWadj i)).1.le
  have hit : ∀ a, (R.succ v)^[a] (W i₁) = W (a + i₁) := fun a => by
    simp only [hW]; rw [Function.iterate_add_apply]
  apply hno (coeffs L)
  refine ⟨W i₁, hWadj i₁, i₂ - i₁, i₃ - i₁, i₄ - i₁, by omega, by omega, by omega, by omega,
    pos_iff _ p₁, ?_, ?_, ?_⟩
  · rw [hit, show i₂ - i₁ + i₁ = i₂ by omega]; exact neg_iff _ p₂
  · rw [hit, show i₃ - i₁ + i₁ = i₃ by omega]; exact pos_iff _ p₃
  · rw [hit, show i₄ - i₁ + i₁ = i₄ by omega]; exact neg_iff _ p₄


/-- The face successor maps darts to darts. -/
theorem faceSucc_adj {G : SimpleGraph V'} (R : RotationSystem G) {e : V' × V'}
    (he : G.Adj e.1 e.2) : G.Adj (R.faceSucc e).1 (R.faceSucc e).2 :=
  R.succ_adj he.symm

theorem iterate_faceSucc_adj {G : SimpleGraph V'} (R : RotationSystem G) {e : V' × V'}
    (he : G.Adj e.1 e.2) (n : ℕ) : G.Adj (R.faceSucc^[n] e).1 (R.faceSucc^[n] e).2 := by
  induction n with
  | zero => exact he
  | succ n ih => rw [Function.iterate_succ_apply']; exact faceSucc_adj R ih

/-- **F5 along a face.** -/
theorem polygon_face (N : ReducedNet V') (F : V' → Fin 3 → ℝ) {x y : V'} (hxy : N.graph.Adj x y)
    (hno : ∀ ℓ : Fin 3 → ℝ, ∀ x' y', N.graph.Adj x' y' → ¬ FaceAlt4 N (lin ℓ F) (x', y')) :
    ∃ ℓ : Fin 3 → ℝ, ℓ ≠ 0 ∧ ∀ n : ℕ, lin ℓ F (N.rot.faceSucc^[n] (x, y)).1 = lin ℓ F x := by
  classical
  by_contra hcon
  push Not at hcon
  set R := N.rot
  set d₀ : V' × V' := (x, y)
  have hper : d₀ ∈ Function.periodicPts R.faceSucc := by
    obtain ⟨ℓ₀, hℓ₀⟩ := N.faceLength
    obtain ⟨k, hk, -, hkd⟩ := hℓ₀ hxy
    exact ⟨k, hk, hkd⟩
  set p := Function.minimalPeriod R.faceSucc d₀ with hp
  have hpos : 0 < p := Function.minimalPeriod_pos_of_mem_periodicPts hper
  set X : ℕ → V' := fun n => (R.faceSucc^[n] d₀).1 with hX
  have hX2 : ∀ n, (R.faceSucc^[n] d₀).2 = X (n + 1) := fun n => by
    simp only [hX]; rw [Function.iterate_succ_apply']; rfl
  set D : ℕ → Fin 3 → ℝ := fun n => F (X (n + 1)) - F (X n) with hD
  have hXp : X p = X 0 := by simp only [hX]; rw [Function.iterate_minimalPeriod]; rfl
  have hclose : ∑ n ∈ Finset.range p, D n = 0 := by
    rw [Finset.sum_range_sub (fun n => F (X n)), hXp, sub_self]
  have hmod : ∀ n, X n = X (n % p) := fun n => by
    simp only [hX]; rw [Function.iterate_mod_minimalPeriod_eq]
  have hspan : ∀ L : (Fin 3 → ℝ) →ₗ[ℝ] ℝ, (∀ n < p, L (D n) = 0) → L = 0 := by
    intro L hL
    by_contra hL0
    have hℓ : coeffs L ≠ 0 := fun h => hL0 (eq_zero_of_coeffs L h)
    have hle : ∀ n ≤ p, lin (coeffs L) F (X n) = lin (coeffs L) F (X 0) := by
      intro n hn
      induction n with
      | zero => rfl
      | succ n ih =>
        have := hL n (by omega)
        rw [hD, apply_sub_eq_lin] at this
        rw [← ih (by omega)]
        linarith
    obtain ⟨n, hn⟩ := hcon (coeffs L) hℓ
    apply hn
    have := hle (n % p) (Nat.mod_lt _ hpos).le
    rw [← hmod] at this
    exact this
  obtain ⟨L, i₁, i₂, i₃, i₄, h12, h23, h34, h4p, p₁, p₂, p₃, p₄⟩ := alt_of_span p D hclose hspan
  set d' := R.faceSucc^[i₁] d₀ with hd'
  have hd'adj : N.graph.Adj d'.1 d'.2 := iterate_faceSucc_adj R hxy i₁
  have hincr : ∀ k, faceIncr N (lin (coeffs L) F) (d'.1, d'.2) k = L (D (k + i₁)) := by
    intro k
    simp only [faceIncr, Prod.mk.eta, hd']
    rw [← Function.iterate_add_apply, hX2, hD, apply_sub_eq_lin]
  have hper' : Function.minimalPeriod R.faceSucc (d'.1, d'.2) = p := by
    rw [Prod.mk.eta, hd', Function.minimalPeriod_apply_iterate hper]
  apply hno (coeffs L) d'.1 d'.2 hd'adj
  refine ⟨i₂ - i₁, i₃ - i₁, i₄ - i₁, by omega, by omega, by omega, by rw [hper']; omega, ?_, ?_, ?_, ?_⟩
  · rw [hincr, zero_add]; exact p₁
  · rw [hincr, show i₂ - i₁ + i₁ = i₂ by omega]; exact p₂
  · rw [hincr, show i₃ - i₁ + i₁ = i₃ by omega]; exact p₃
  · rw [hincr, show i₄ - i₁ + i₁ = i₄ by omega]; exact p₄


/-- A reduced network has countably many vertices. -/
theorem countable_reduced (N : ReducedNet V') : Countable V' := by
  have hsurj : Function.Surjective
      (fun p : {v // v ∈ N.representatives} × Pt 2 => N.shift p.2 p.1.1) := by
    intro x
    obtain ⟨v, hv, a, rfl⟩ := N.covers x
    exact ⟨(⟨v, hv⟩, a), rfl⟩
  exact hsurj.countable

/-- `ℓ · F` is harmonic when the coordinates of `F` are. -/
theorem graphHarmonic_lin {W : Type} (H : SimpleGraph W) [H.LocallyFinite] (c : W → W → ℝ)
    (F : W → Fin 3 → ℝ) (hF : ∀ k, GraphHarmonic H c fun x => F x k) (ℓ : Fin 3 → ℝ) :
    GraphHarmonic H c (lin ℓ F) := by
  intro v
  have e : ∀ w, c v w * (lin ℓ F w - lin ℓ F v) = ∑ k, ℓ k * (c v w * (F w k - F v k)) := by
    intro w
    simp only [lin, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  simp only [e]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [← Finset.mul_sum, hF k v, mul_zero]

/-- No edge is flat for `Φ` when the corners are not collinear. -/
theorem ne_of_noncollinear (N : ReducedNet V') (Φ : V' → Fin 2 → ℝ)
    (hnc : ∀ v w, N.graph.Adj v w → ¬ Collinear3 (Φ v) (Φ w) (Φ (N.rot.succ v w)))
    {x y : V'} (hxy : N.graph.Adj x y) : Φ x ≠ Φ y := by
  intro he
  apply hnc x y hxy
  unfold Collinear3
  rw [← he]
  ring

/-- A hyperplane of `ℝ³` is Lebesgue-null. -/
theorem volume_hyperplane {u : Fin 3 → ℝ} (hu : u ≠ 0) :
    MeasureTheory.volume {ℓ : Fin 3 → ℝ | ∑ k, ℓ k * u k = 0} = 0 := by
  set L : (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun ℓ => ∑ k, ℓ k * u k
      map_add' := fun a b => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r a => by simp [Finset.mul_sum, mul_assoc] } with hL
  have hker : {ℓ : Fin 3 → ℝ | ∑ k, ℓ k * u k = 0} = (LinearMap.ker L : Set (Fin 3 → ℝ)) := by
    ext ℓ; simp [hL]
  rw [hker]
  refine MeasureTheory.Measure.addHaar_submodule _ _ fun htop => hu ?_
  have : ∀ k, ∑ j, (fun i => if i = k then (1 : ℝ) else 0) j * u j = 0 := fun k => by
    have hk : (fun i => if i = k then (1 : ℝ) else 0) ∈ LinearMap.ker L := by rw [htop]; trivial
    simpa [hL] using hk
  ext k
  simpa using this k


/-- Three collinear points lie on a line `{b · x = const}` with `b ≠ 0`. -/
theorem exists_level_three (p q r : Fin 2 → ℝ) (h : Collinear3 p q r) :
    ∃ b : Fin 2 → ℝ, b ≠ 0 ∧ b 0 * q 0 + b 1 * q 1 = b 0 * p 0 + b 1 * p 1 ∧
      b 0 * r 0 + b 1 * r 1 = b 0 * p 0 + b 1 * p 1 := by
  unfold Collinear3 at h
  by_cases hq : q = p
  · by_cases hr : r = p
    · refine ⟨![1, 0], fun h0 => by simpa using congrFun h0 0, ?_, ?_⟩ <;> simp [hq, hr]
    · refine ⟨![-(r 1 - p 1), r 0 - p 0], fun h0 => hr ?_, ?_, ?_⟩
      · have h0' := congrFun h0 0
        have h1' := congrFun h0 1
        simp at h0' h1'
        ext i; fin_cases i <;> simp <;> linarith
      · subst hq; simp
      · simp; ring
  · refine ⟨![-(q 1 - p 1), q 0 - p 0], fun h0 => hq ?_, ?_, ?_⟩
    · have h0' := congrFun h0 0
      have h1' := congrFun h0 1
      simp at h0' h1'
      ext i; fin_cases i <;> simp <;> linarith
    · simp; ring
    · simp; linarith

/-- In a reduced network the rotation at a vertex is not trivial (the vertex has another
neighbour). -/
theorem succ_ne (N : ReducedNet V') {v w : V'} (h : N.graph.Adj v w) : N.rot.succ v w ≠ w := by
  classical
  haveI := N.infinite
  intro he
  -- every neighbour of `v` is `w`
  have hnb : ∀ w', N.graph.Adj v w' → w' = w := by
    intro w' hw'
    obtain ⟨k, hk⟩ := N.rot.cycle h hw'
    rw [← hk]
    clear hk
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, he]
  obtain ⟨z, hz⟩ : ∃ z, z ≠ v ∧ z ≠ w := by
    obtain ⟨z, hz⟩ := (Set.finite_singleton v |>.union (Set.finite_singleton w)).infinite_compl.nonempty
    simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_singleton_iff, not_or] at hz
    exact ⟨z, hz⟩
  obtain ⟨q, hq⟩ := N.threeConnected {w} (by simp) v z (by simpa using h.ne) (by simpa using hz.2)
  cases q with
  | nil => exact hz.1 rfl
  | cons hvx q' =>
    have hx := hnb _ hvx
    have hmem := hq _ (by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ q'.start_mem_support)
    rw [hx] at hmem
    exact hmem (Finset.mem_singleton_self w)

/-- `b · Φ` exceeds any level outside any finite set, when `b ≠ 0` and `Φ` is sublinear. -/
theorem exists_far (N : ReducedNet V') (Φ : V' → Fin 2 → ℝ) (hsub : N.Sublinear Φ)
    {b : Fin 2 → ℝ} (hb : b ≠ 0) (t : ℝ) (X : Finset V') :
    ∃ x, x ∉ X ∧ t < b 0 * Φ x 0 + b 1 * Φ x 1 := by
  classical
  haveI := N.infinite
  obtain ⟨r⟩ : Nonempty V' := inferInstance
  set dot : Plane → ℝ := fun z => b 0 * z 0 + b 1 * z 1 with hdot
  -- a lattice vector along which `b · period` increases
  obtain ⟨a, ha⟩ : ∃ a : Pt 2, 0 < dot (N.period fun i => (a i : ℝ)) := by
    by_contra hcon
    push Not at hcon
    have h0 : ∀ i : Fin 2, dot (N.period fun j => ((unitVec i : Pt 2) j : ℝ)) = 0 := by
      intro i
      refine le_antisymm (hcon _) ?_
      have := hcon (-unitVec i)
      have e : (fun j => (((-unitVec i : Pt 2)) j : ℝ)) = -(fun j => ((unitVec i : Pt 2) j : ℝ)) := by
        ext j; simp
      rw [e, map_neg] at this
      simp only [hdot, Pi.neg_apply] at this ⊢
      linarith
    apply hb
    have hbasis : ∀ x : Plane, x = x 0 • (fun j => ((unitVec (0 : Fin 2) : Pt 2) j : ℝ)) +
        x 1 • (fun j => ((unitVec (1 : Fin 2) : Pt 2) j : ℝ)) := by
      intro x; ext j; fin_cases j <;> simp [unitVec, Pi.single_apply]
    ext k
    set x := N.period.symm (Pi.single k 1)
    have hk : (Pi.single k 1 : Plane) = x 0 • N.period (fun j => ((unitVec (0 : Fin 2) : Pt 2) j : ℝ)) +
        x 1 • N.period (fun j => ((unitVec (1 : Fin 2) : Pt 2) j : ℝ)) := by
      rw [← map_smul, ← map_smul, ← map_add, ← hbasis x, LinearEquiv.apply_symm_apply]
    have e0 := congrFun hk 0
    have e1 := congrFun hk 1
    have z0 := h0 0
    have z1 := h0 1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hdot] at e0 e1 z0 z1
    have : b k = b 0 * (Pi.single k 1 : Plane) 0 + b 1 * (Pi.single k 1 : Plane) 1 := by
      fin_cases k <;> simp
    rw [this, e0, e1, Pi.zero_apply]
    linear_combination x 0 * z0 + x 1 * z1
  set pa : Plane := N.period fun i => (a i : ℝ) with hpa
  set δ := dot pa with hδ
  set B := |b 0| + |b 1| with hB
  have hB0 : 0 ≤ B := by positivity
  have hdotle : ∀ z : Plane, |dot z| ≤ B * ‖z‖ := by
    intro z
    have h0 : |z 0| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm z 0
    have h1 : |z 1| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm z 1
    simp only [hdot, hB]
    calc |b 0 * z 0 + b 1 * z 1| ≤ |b 0 * z 0| + |b 1 * z 1| := abs_add_le _ _
      _ = |b 0| * |z 0| + |b 1| * |z 1| := by rw [abs_mul, abs_mul]
      _ ≤ |b 0| * ‖z‖ + |b 1| * ‖z‖ := by gcongr
      _ = _ := by ring
  have hdotsub : ∀ z z' : Plane, dot (z - z') = dot z - dot z' := fun z z' => by
    simp only [hdot, Pi.sub_apply]; ring
  have hdotadd : ∀ z z' : Plane, dot (z + z') = dot z + dot z' := fun z z' => by
    simp only [hdot, Pi.add_apply]; ring
  have hdotsmul : ∀ (m : ℝ) (z : Plane), dot (m • z) = m * dot z := fun m z => by
    simp only [hdot, Pi.smul_apply, smul_eq_mul]; ring
  set K := B * (‖pa‖ + 1) + 1 with hK
  have hK0 : 0 < K := by positivity
  set ε := δ / (2 * K) with hε
  have hε0 : 0 ≤ ε := by positivity
  obtain ⟨C, hC⟩ := hsub ε (by positivity)
  set x : ℕ → V' := fun m => N.shift ((m : ℤ) • a) r with hx
  have hposx : ∀ m : ℕ, N.pos (x m) = N.pos r + (m : ℝ) • pa := by
    intro m
    simp only [hx]
    rw [N.pos_shift, hpa, ← map_smul]
    congr 2
    ext i
    simp
  set A₀ := dot (N.pos r) - B * ε * ‖N.pos r‖ - B * |C| with hA₀
  have hlow : ∀ m : ℕ, A₀ + m * (δ / 2) ≤ dot (Φ (x m)) := by
    intro m
    have h1 := hC (x m)
    have h2 := hdotle (Φ (x m) - N.pos (x m))
    rw [hdotsub] at h2
    have h3 : ‖N.pos (x m)‖ ≤ ‖N.pos r‖ + m * ‖pa‖ := by
      rw [hposx]
      calc _ ≤ ‖N.pos r‖ + ‖(m : ℝ) • pa‖ := norm_add_le _ _
        _ = _ := by rw [norm_smul, Real.norm_natCast]
    have h4 : dot (N.pos (x m)) = dot (N.pos r) + m * δ := by rw [hposx, hdotadd, hdotsmul]
    have h5 : B * ‖Φ (x m) - N.pos (x m)‖ ≤ B * (ε * ‖N.pos (x m)‖ + |C|) :=
      mul_le_mul_of_nonneg_left (h1.trans (by linarith [le_abs_self C])) hB0
    have h6 : B * ε * ‖N.pos (x m)‖ ≤ B * ε * ‖N.pos r‖ + m * (B * ‖pa‖ * ε) := by
      have := mul_le_mul_of_nonneg_left h3 (mul_nonneg hB0 hε0)
      linarith
    have h7 : (m : ℝ) * (B * ‖pa‖ * ε) ≤ m * (δ / 2) := by
      have hBK : B * ‖pa‖ ≤ K := by rw [hK]; nlinarith [norm_nonneg pa]
      have : B * ‖pa‖ * ε ≤ δ / 2 := by
        calc B * ‖pa‖ * ε ≤ K * ε := mul_le_mul_of_nonneg_right hBK hε0
          _ = δ / 2 := by rw [hε]; field_simp
      exact mul_le_mul_of_nonneg_left this (Nat.cast_nonneg m)
    have h8 := (abs_le.1 h2).1
    nlinarith
  have hinj : Function.Injective x := by
    intro m m' hmm
    have := congrArg N.pos hmm
    rw [hposx, hposx] at this
    have h' : ((m : ℝ) - m') • pa = 0 := by rw [sub_smul]; exact sub_eq_zero.2 (add_left_cancel this)
    rcases smul_eq_zero.1 h' with h0 | h0
    · exact_mod_cast sub_eq_zero.1 h0
    · exfalso
      have : δ = 0 := by rw [hδ, h0]; simp [hdot]
      exact ha.ne' this
  have hfin : {m : ℕ | x m ∈ X}.Finite := X.finite_toSet.preimage hinj.injOn
  obtain ⟨M₂, hM₂⟩ := hfin.bddAbove
  obtain ⟨M₁, hM₁⟩ := exists_nat_gt ((t - A₀) / (δ / 2))
  refine ⟨x (max M₁ M₂ + 1), fun hmem => ?_, ?_⟩
  · have := hM₂ (show max M₁ M₂ + 1 ∈ {m | x m ∈ X} from hmem)
    omega
  · have hl := hlow (max M₁ M₂ + 1)
    have hlt : (M₁ : ℝ) < ((max M₁ M₂ + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show M₁ < max M₁ M₂ + 1 by omega)
    rw [div_lt_iff₀ (by positivity)] at hM₁
    have := mul_lt_mul_of_pos_right hlt (show 0 < δ / 2 by positivity)
    simp only [hdot] at hl
    linarith


/-- A zero of a harmonic function (positive conductances) with a nonzero neighbour has neighbours
of both signs. -/
theorem both_signs {W : Type} (H : SimpleGraph W) [H.LocallyFinite] (c : W → W → ℝ)
    (hc : PosCond H c) (U : W → ℝ) (hU : GraphHarmonic H c U) {z y : W} (hz : U z = 0)
    (hzy : H.Adj z y) (hy : U y ≠ 0) :
    (∃ y₁, H.Adj z y₁ ∧ 0 < U y₁) ∧ ∃ y₂, H.Adj z y₂ ∧ U y₂ < 0 := by
  have hsum := hU z
  simp only [hz, sub_zero] at hsum
  have hyN : y ∈ H.neighborFinset z := (SimpleGraph.mem_neighborFinset _ _ _).2 hzy
  constructor
  · by_contra hcon
    push Not at hcon
    have hlt : ∑ w ∈ H.neighborFinset z, c z w * U w < ∑ w ∈ H.neighborFinset z, (0 : ℝ) := by
      refine Finset.sum_lt_sum (fun w hw => ?_) ⟨y, hyN, ?_⟩
      · have hw' := (SimpleGraph.mem_neighborFinset _ _ _).1 hw
        exact mul_nonpos_of_nonneg_of_nonpos (hc z w hw').1.le (hcon w hw')
      · exact mul_neg_of_pos_of_neg (hc z y hzy).1 (lt_of_le_of_ne (hcon y hzy) hy)
    simp only [Finset.sum_const_zero] at hlt
    linarith
  · by_contra hcon
    push Not at hcon
    have hlt : ∑ w ∈ H.neighborFinset z, (0 : ℝ) < ∑ w ∈ H.neighborFinset z, c z w * U w := by
      refine Finset.sum_lt_sum (fun w hw => ?_) ⟨y, hyN, ?_⟩
      · have hw' := (SimpleGraph.mem_neighborFinset _ _ _).1 hw
        exact mul_nonneg (hc z w hw').1.le (hcon w hw')
      · exact mul_pos (hc z y hzy).1 (lt_of_le_of_ne (hcon y hzy) (Ne.symm hy))
    simp only [Finset.sum_const_zero] at hlt
    linarith

/-- `b · Φ - t` is harmonic when the coordinates of `Φ` are. -/
theorem graphHarmonic_level {W : Type} (H : SimpleGraph W) [H.LocallyFinite] (c : W → W → ℝ)
    (Φ : W → Fin 2 → ℝ) (hΦ : ∀ k, GraphHarmonic H c fun x => Φ x k) (b : Fin 2 → ℝ) (t : ℝ) :
    GraphHarmonic H c (fun x => b 0 * Φ x 0 + b 1 * Φ x 1 - t) := by
  intro v
  have e : ∀ w, c v w * ((b 0 * Φ w 0 + b 1 * Φ w 1 - t) - (b 0 * Φ v 0 + b 1 * Φ v 1 - t)) =
      b 0 * (c v w * (Φ w 0 - Φ v 0)) + b 1 * (c v w * (Φ w 1 - Φ v 1)) := fun w => by ring
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, hΦ 0 v, hΦ 1 v]
  ring

end OnCoreAux

open OnCoreAux

/-! ### F1: connected superlevel sets on a reduced network

The proof of Lemma 5.3 with the rows of `ℤ²` replaced by the translates of a walk from a vertex to
its translate by a lattice vector `a` with `b · period(a) > 0`, and the horizontal axis replaced by
the strip `|b⊥ · pos| ≤ L` (`L` bounds the lengths of the edges). -/

namespace SuperAux

open SimpleGraph

variable {V' : Type}

/-- `b · z`. -/
def dot2 (b z : Fin 2 → ℝ) : ℝ := b 0 * z 0 + b 1 * z 1

theorem dot2_add (b z z' : Fin 2 → ℝ) : dot2 b (z + z') = dot2 b z + dot2 b z' := by
  simp only [dot2, Pi.add_apply]; ring

theorem dot2_sub (b z z' : Fin 2 → ℝ) : dot2 b (z - z') = dot2 b z - dot2 b z' := by
  simp only [dot2, Pi.sub_apply]; ring

theorem dot2_smul (b z : Fin 2 → ℝ) (m : ℝ) : dot2 b (m • z) = m * dot2 b z := by
  simp only [dot2, Pi.smul_apply, smul_eq_mul]; ring

theorem abs_dot2_le (b z : Fin 2 → ℝ) : |dot2 b z| ≤ (|b 0| + |b 1|) * ‖z‖ := by
  have h0 : |z 0| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm z 0
  have h1 : |z 1| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm z 1
  calc |dot2 b z| ≤ |b 0 * z 0| + |b 1 * z 1| := abs_add_le _ _
    _ = |b 0| * |z 0| + |b 1| * |z 1| := by rw [abs_mul, abs_mul]
    _ ≤ |b 0| * ‖z‖ + |b 1| * ‖z‖ := by gcongr
    _ = _ := by ring

/-- `b · z` and `b⊥ · z` control `‖z‖`: `|b · z| + |b⊥ · z| ≥ max(|b₁|, |b₂|) ‖z‖`. -/
theorem norm_le_dot2 (b z : Fin 2 → ℝ) :
    max |b 0| |b 1| * ‖z‖ ≤ |dot2 b z| + |dot2 ![-b 1, b 0] z| := by
  have hn : ‖z‖ ≤ max |z 0| |z 1| := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    fin_cases i
    · simp [Real.norm_eq_abs]
    · simp [Real.norm_eq_abs]
  have sqmax : ∀ x y : ℝ, (max |x| |y|) ^ 2 ≤ x ^ 2 + y ^ 2 := by
    intro x y
    rcases le_total |x| |y| with h | h
    · rw [max_eq_right h, sq_abs]; nlinarith [sq_nonneg x]
    · rw [max_eq_left h, sq_abs]; nlinarith [sq_nonneg y]
  set p := dot2 b z
  set q := dot2 ![-b 1, b 0] z
  have hpq : p ^ 2 + q ^ 2 = (b 0 ^ 2 + b 1 ^ 2) * (z 0 ^ 2 + z 1 ^ 2) := by
    simp only [p, q, dot2, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hmb := sqmax (b 0) (b 1)
  have hmz := sqmax (z 0) (z 1)
  have h0b : 0 ≤ max |b 0| |b 1| := by positivity
  have h0z : 0 ≤ max |z 0| |z 1| := by positivity
  have hsq : (max |b 0| |b 1| * max |z 0| |z 1|) ^ 2 ≤ (|p| + |q|) ^ 2 := by
    rw [mul_pow]
    have := mul_le_mul hmb hmz (by positivity) (by positivity)
    nlinarith [abs_nonneg p, abs_nonneg q, sq_abs p, sq_abs q, mul_nonneg (abs_nonneg p) (abs_nonneg q)]
  have hle : max |b 0| |b 1| * max |z 0| |z 1| ≤ |p| + |q| := by
    nlinarith [abs_nonneg p, abs_nonneg q, mul_nonneg h0b h0z]
  calc max |b 0| |b 1| * ‖z‖ ≤ max |b 0| |b 1| * max |z 0| |z 1| :=
        mul_le_mul_of_nonneg_left hn h0b
    _ ≤ _ := hle

/-- Reachability inside a set. -/
def ReachIn (H : SimpleGraph V') (A : Set V') (x y : V') : Prop :=
  ∃ p : H.Walk x y, ∀ z ∈ p.support, z ∈ A

theorem ReachIn.refl {H : SimpleGraph V'} {A : Set V'} {x : V'} (hx : x ∈ A) : ReachIn H A x x :=
  ⟨Walk.nil, by simpa using hx⟩

theorem ReachIn.symm {H : SimpleGraph V'} {A : Set V'} {x y : V'} (h : ReachIn H A x y) :
    ReachIn H A y x := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p.reverse, fun z hz => hp z (by simpa using hz)⟩

theorem ReachIn.trans {H : SimpleGraph V'} {A : Set V'} {x y z : V'} (h : ReachIn H A x y)
    (h' : ReachIn H A y z) : ReachIn H A x z := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨q, hq⟩ := h'
  refine ⟨p.append q, fun w hw => ?_⟩
  rw [Walk.mem_support_append_iff] at hw
  rcases hw with hw | hw
  · exact hp w hw
  · exact hq w hw

/-- The translation by `a` as a graph homomorphism. -/
def shiftHom (N : ReducedNet V') (a : Pt 2) : N.graph →g N.graph where
  toFun := N.shift a
  map_rel' := fun h => (N.shift_adj a _ _).2 h

@[simp] theorem shiftHom_apply (N : ReducedNet V') (a : Pt 2) (x : V') :
    shiftHom N a x = N.shift a x := rfl

theorem shift_neg (N : ReducedNet V') (a : Pt 2) (x : V') : N.shift (-a) (N.shift a x) = x := by
  rw [← N.shift_add, neg_add_cancel, N.shift_zero]

theorem shift_comm (N : ReducedNet V') (a a' : Pt 2) (x : V') :
    N.shift a (N.shift a' x) = N.shift a' (N.shift a x) := by
  rw [← N.shift_add, ← N.shift_add, add_comm]

theorem pos_shift_sub (N : ReducedNet V') (a : Pt 2) (x : V') :
    N.pos (N.shift a x) - N.pos x = N.period fun i => (a i : ℝ) := by
  rw [N.pos_shift]; abel

/-- The edges have bounded length. -/
theorem edge_bound (N : ReducedNet V') : ∃ L, 0 ≤ L ∧ ∀ x y, N.graph.Adj x y →
    ‖N.pos x - N.pos y‖ ≤ L := by
  classical
  set L := ∑ ρ ∈ N.representatives, ∑ w ∈ N.graph.neighborFinset ρ, ‖N.pos ρ - N.pos w‖
  refine ⟨L, by positivity, fun x y hxy => ?_⟩
  obtain ⟨ρ, hρ, a, rfl⟩ := N.covers x
  have hw : N.graph.Adj ρ (N.shift (-a) y) := by
    rw [← N.shift_adj a, ← N.shift_add, add_neg_cancel, N.shift_zero]; exact hxy
  have e : N.pos (N.shift a ρ) - N.pos y = N.pos ρ - N.pos (N.shift (-a) y) := by
    have h1 := pos_shift_sub N a ρ
    have h2 := pos_shift_sub N (-a) y
    have h3 : (N.period fun i => ((-a) i : ℝ)) = -(N.period fun i => (a i : ℝ)) := by
      rw [← map_neg]; congr 1; ext i; simp
    rw [h3] at h2
    have : N.pos (N.shift (-a) y) = N.pos y - N.period (fun i => (a i : ℝ)) := by
      rw [sub_eq_add_neg]; rw [← h2]; abel
    rw [this]
    have : N.pos (N.shift a ρ) = N.pos ρ + N.period (fun i => (a i : ℝ)) := by
      rw [← h1]; abel
    rw [this]; abel
  rw [e]
  calc ‖N.pos ρ - N.pos (N.shift (-a) y)‖
      ≤ ∑ w ∈ N.graph.neighborFinset ρ, ‖N.pos ρ - N.pos w‖ :=
        Finset.single_le_sum (f := fun w => ‖N.pos ρ - N.pos w‖) (fun _ _ => norm_nonneg _)
          ((SimpleGraph.mem_neighborFinset _ _ _).2 hw)
    _ ≤ L := Finset.single_le_sum (f := fun ρ => ∑ w ∈ N.graph.neighborFinset ρ,
          ‖N.pos ρ - N.pos w‖) (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) hρ

theorem pos_shift_nsmul (N : ReducedNet V') (a : Pt 2) (k : ℕ) (x : V') :
    N.pos (N.shift ((k : ℤ) • a) x) = N.pos x + (k : ℝ) • N.period fun i => (a i : ℝ) := by
  rw [N.pos_shift, ← map_smul]
  congr 2
  ext i
  simp

theorem shift_succ_nsmul (N : ReducedNet V') (a : Pt 2) (k : ℕ) (x : V') :
    N.shift (((k + 1 : ℕ) : ℤ) • a) x = N.shift a (N.shift ((k : ℤ) • a) x) := by
  rw [← N.shift_add]; congr 1; push_cast; rw [add_smul, one_smul, add_comm]

/-- The lower bound `b · Φ ≥ b · pos - Bε‖pos‖ - B|C|` from sublinearity. -/
theorem dot_lower {N : ReducedNet V'} {Φ : V' → Fin 2 → ℝ} {ε C : ℝ}
    (hC : ∀ x, ‖Φ x - N.pos x‖ ≤ ε * ‖N.pos x‖ + C) (b : Fin 2 → ℝ) (x : V') :
    dot2 b (N.pos x) - (|b 0| + |b 1|) * (ε * ‖N.pos x‖ + C) ≤ dot2 b (Φ x) := by
  have h1 := abs_dot2_le b (Φ x - N.pos x)
  rw [dot2_sub] at h1
  have h2 := mul_le_mul_of_nonneg_left (hC x) (by positivity : (0 : ℝ) ≤ |b 0| + |b 1|)
  linarith [(abs_le.1 h1).1]

/-- The upper bound `b · Φ ≤ b · pos + Bε‖pos‖ + B|C|` from sublinearity. -/
theorem dot_upper {N : ReducedNet V'} {Φ : V' → Fin 2 → ℝ} {ε C : ℝ}
    (hC : ∀ x, ‖Φ x - N.pos x‖ ≤ ε * ‖N.pos x‖ + C) (b : Fin 2 → ℝ) (x : V') :
    dot2 b (Φ x) ≤ dot2 b (N.pos x) + (|b 0| + |b 1|) * (ε * ‖N.pos x‖ + C) := by
  have h1 := abs_dot2_le b (Φ x - N.pos x)
  rw [dot2_sub] at h1
  have h2 := mul_le_mul_of_nonneg_left (hC x) (by positivity : (0 : ℝ) ≤ |b 0| + |b 1|)
  linarith [(abs_le.1 h1).2]

/-- Walks from the representatives to their translates by `a`, translated to every vertex: the
vertices of the walk from `x` to its translate stay within `M` of `x`. -/
theorem period_walks (N : ReducedNet V') (a : Pt 2) : ∃ M, 0 ≤ M ∧ ∀ x : V',
    ∃ p : N.graph.Walk x (N.shift a x), ∀ z ∈ p.support, ‖N.pos z - N.pos x‖ ≤ M := by
  classical
  have hQ : ∀ ρ : V', ∃ p : N.graph.Walk ρ (N.shift a ρ), True := fun ρ =>
    ⟨(N.connected.preconnected ρ (N.shift a ρ)).some, trivial⟩
  choose Q _ using hQ
  set M := ∑ ρ ∈ N.representatives, ∑ q ∈ (Q ρ).support.toFinset, ‖N.pos q - N.pos ρ‖
  refine ⟨M, by positivity, fun x => ?_⟩
  obtain ⟨ρ, hρ, z₀, rfl⟩ := N.covers x
  refine ⟨((Q ρ).map (shiftHom N z₀)).copy rfl (shift_comm N z₀ a ρ), fun z hz => ?_⟩
  rw [Walk.support_copy, Walk.support_map, List.mem_map] at hz
  obtain ⟨q, hq, rfl⟩ := hz
  have e : N.pos (shiftHom N z₀ q) - N.pos (N.shift z₀ ρ) = N.pos q - N.pos ρ := by
    simp only [shiftHom_apply, N.pos_shift]; abel
  rw [e]
  calc ‖N.pos q - N.pos ρ‖ ≤ ∑ q ∈ (Q ρ).support.toFinset, ‖N.pos q - N.pos ρ‖ :=
        Finset.single_le_sum (f := fun q => ‖N.pos q - N.pos ρ‖) (fun _ _ => norm_nonneg _)
          (List.mem_toFinset.2 hq)
    _ ≤ M := Finset.single_le_sum (f := fun ρ => ∑ q ∈ (Q ρ).support.toFinset,
          ‖N.pos q - N.pos ρ‖) (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) hρ

/-- **Step 1 on `N`**: the vertices of a cone `b · pos ≥ δ‖pos‖`, `b · pos ≥ R`, lie in one component
of `{b · Φ > t}`, for `δ‖period a‖ ≤ b · period a`. -/
theorem far_cone (N : ReducedNet V') (Φ : V' → Fin 2 → ℝ) (hsub : N.Sublinear Φ)
    (b : Fin 2 → ℝ) (t : ℝ) {a : Pt 2} (ha : 0 < dot2 b (N.period fun i => (a i : ℝ)))
    {δ : ℝ} (hδ : 0 < δ) (hδa : δ * ‖N.period fun i => (a i : ℝ)‖ ≤
      dot2 b (N.period fun i => (a i : ℝ))) :
    ∃ R, ∀ x y, δ * ‖N.pos x‖ ≤ dot2 b (N.pos x) → R ≤ dot2 b (N.pos x) →
      δ * ‖N.pos y‖ ≤ dot2 b (N.pos y) → R ≤ dot2 b (N.pos y) →
      ReachIn N.graph {z | t < dot2 b (Φ z)} x y := by
  classical
  set pa : Plane := N.period fun i => (a i : ℝ) with hpa
  set β := dot2 b pa with hβ
  set Bb := |b 0| + |b 1| with hBb
  have hBb0 : 0 ≤ Bb := by positivity
  set ε := δ / (4 * (Bb + 1)) with hε
  have hε0 : 0 < ε := by positivity
  have hBε : Bb * ε ≤ δ / 4 := by
    rw [hε, mul_div_assoc']
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨C, hC⟩ := hsub ε hε0
  obtain ⟨M, hM0, hM⟩ := period_walks N a
  set R := 2 * (|t| + Bb * M + δ * M + Bb * |C| + 1) with hR
  -- a vertex of the cone reaches its translate by `a`
  have hstep : ∀ x, δ * ‖N.pos x‖ ≤ dot2 b (N.pos x) → R ≤ dot2 b (N.pos x) →
      ReachIn N.graph {z | t < dot2 b (Φ z)} x (N.shift a x) := by
    intro x hx1 hx2
    obtain ⟨p, hp⟩ := hM x
    refine ⟨p, fun z hz => ?_⟩
    have hz := hp z hz
    have h1 := dot_lower hC b z
    rw [← hBb] at h1
    have h2 : dot2 b (N.pos x) - Bb * M ≤ dot2 b (N.pos z) := by
      have := abs_dot2_le b (N.pos z - N.pos x)
      rw [dot2_sub] at this
      have := mul_le_mul_of_nonneg_left hz hBb0
      linarith [(abs_le.1 (abs_dot2_le b (N.pos z - N.pos x))).1, dot2_sub b (N.pos z) (N.pos x)]
    have h3 : ‖N.pos z‖ ≤ ‖N.pos x‖ + M := by
      have := norm_sub_norm_le (N.pos z) (N.pos x); linarith
    have h4 : Bb * (ε * ‖N.pos z‖ + C) ≤ δ / 4 * (‖N.pos x‖ + M) + Bb * |C| := by
      have := mul_le_mul_of_nonneg_left h3 (mul_nonneg hBb0 hε0.le)
      have := mul_le_mul_of_nonneg_right hBε (by positivity : (0 : ℝ) ≤ ‖N.pos x‖ + M)
      nlinarith [le_abs_self C, mul_le_mul_of_nonneg_left (le_abs_self C) hBb0]
    have h5 : δ * ‖N.pos x‖ / 4 ≤ dot2 b (N.pos x) / 4 := by linarith
    show t < dot2 b (Φ z)
    have hδM : 0 ≤ δ * M := by positivity
    have hBC : 0 ≤ Bb * |C| := by positivity
    have hBM : 0 ≤ Bb * M := by positivity
    have k1 : dot2 b (N.pos x) - Bb * M - (δ / 4 * (‖N.pos x‖ + M) + Bb * |C|) ≤
        dot2 b (Φ z) := by linarith
    have k2 : δ / 4 * (‖N.pos x‖ + M) = δ * ‖N.pos x‖ / 4 + δ * M / 4 := by ring
    rw [k2] at k1
    have k3 : R ≤ dot2 b (N.pos x) := hx2
    rw [hR] at k3
    linarith [le_abs_self t, abs_nonneg t]
  -- the cone is invariant under the translation by `a`
  have hinv : ∀ x, δ * ‖N.pos x‖ ≤ dot2 b (N.pos x) → R ≤ dot2 b (N.pos x) →
      δ * ‖N.pos (N.shift a x)‖ ≤ dot2 b (N.pos (N.shift a x)) ∧
        R ≤ dot2 b (N.pos (N.shift a x)) := by
    intro x hx1 hx2
    rw [N.pos_shift, dot2_add, ← hpa]
    refine ⟨?_, by linarith⟩
    have := norm_add_le (N.pos x) pa
    nlinarith
  have hray : ∀ x, δ * ‖N.pos x‖ ≤ dot2 b (N.pos x) → R ≤ dot2 b (N.pos x) → ∀ k : ℕ,
      ReachIn N.graph {z | t < dot2 b (Φ z)} x (N.shift ((k : ℤ) • a) x) ∧
        δ * ‖N.pos (N.shift ((k : ℤ) • a) x)‖ ≤ dot2 b (N.pos (N.shift ((k : ℤ) • a) x)) ∧
        R ≤ dot2 b (N.pos (N.shift ((k : ℤ) • a) x)) := by
    intro x hx1 hx2 k
    induction k with
    | zero =>
      simp only [Nat.cast_zero, zero_smul, N.shift_zero]
      refine ⟨?_, hx1, hx2⟩
      obtain ⟨p, hp⟩ := hstep x hx1 hx2
      exact ReachIn.refl (hp x p.start_mem_support)
    | succ k ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      rw [shift_succ_nsmul]
      exact ⟨h1.trans (hstep _ h2 h3), hinv _ h2 h3⟩
  refine ⟨R, fun x y hx1 hx2 hy1 hy2 => ?_⟩
  obtain ⟨Q⟩ := N.connected.preconnected x y
  set S := ∑ q ∈ Q.support.toFinset, (|dot2 b (N.pos q)| + Bb * ε * ‖N.pos q‖) + Bb * |C| + |t| + 1
    with hS
  obtain ⟨k, hk⟩ := exists_nat_gt (S / (3 * β / 4))
  rw [div_lt_iff₀ (by positivity)] at hk
  refine (hray x hx1 hx2 k).1.trans (ReachIn.trans ?_ (hray y hy1 hy2 k).1.symm)
  refine ⟨(Q.map (shiftHom N ((k : ℤ) • a))).copy rfl rfl, fun z hz => ?_⟩
  rw [Walk.support_copy, Walk.support_map, List.mem_map] at hz
  obtain ⟨q, hq, rfl⟩ := hz
  show t < dot2 b (Φ (N.shift ((k : ℤ) • a) q))
  have h1 := dot_lower hC b (N.shift ((k : ℤ) • a) q)
  rw [← hBb, pos_shift_nsmul, dot2_add, dot2_smul, ← hpa, ← hβ] at h1
  have h2 : ‖N.pos q + (k : ℝ) • pa‖ ≤ ‖N.pos q‖ + k * ‖pa‖ := by
    calc _ ≤ ‖N.pos q‖ + ‖(k : ℝ) • pa‖ := norm_add_le _ _
      _ = _ := by rw [norm_smul, Real.norm_natCast]
  have h3 : Bb * ε * ‖pa‖ ≤ β / 4 := by
    have := mul_le_mul_of_nonneg_right hBε (norm_nonneg pa)
    nlinarith
  have h4 : |dot2 b (N.pos q)| + Bb * ε * ‖N.pos q‖ ≤
      ∑ q ∈ Q.support.toFinset, (|dot2 b (N.pos q)| + Bb * ε * ‖N.pos q‖) :=
    Finset.single_le_sum (f := fun q => |dot2 b (N.pos q)| + Bb * ε * ‖N.pos q‖)
      (fun _ _ => by positivity) (List.mem_toFinset.2 hq)
  have h5 : Bb * (ε * ‖N.pos q + (k : ℝ) • pa‖ + C) ≤
      Bb * ε * ‖N.pos q‖ + k * (Bb * ε * ‖pa‖) + Bb * |C| := by
    have := mul_le_mul_of_nonneg_left h2 (mul_nonneg hBb0 hε0.le)
    have := mul_le_mul_of_nonneg_left (le_abs_self C) hBb0
    nlinarith
  have h6 : (k : ℝ) * (Bb * ε * ‖pa‖) ≤ k * (β / 4) :=
    mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg k)
  have h7 := neg_abs_le (dot2 b (N.pos q))
  have h8 : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
  nlinarith [le_abs_self t]

/-- At a local maximum of a harmonic function, all neighbours take the same value. -/
theorem local_max {W : Type} {H : SimpleGraph W} [H.LocallyFinite] {c : W → W → ℝ}
    (hc : PosCond H c) {w : W → ℝ} (hw : GraphHarmonic H c w) {z : W}
    (h : ∀ y, H.Adj z y → w y ≤ w z) : ∀ y, H.Adj z y → w y = w z := by
  intro y hy
  by_contra hne
  have hsum := hw z
  have hlt : ∑ y' ∈ H.neighborFinset z, c z y' * (w y' - w z) < ∑ y' ∈ H.neighborFinset z, 0 := by
    refine Finset.sum_lt_sum (fun y' hy' => ?_) ⟨y, (SimpleGraph.mem_neighborFinset _ _ _).2 hy, ?_⟩
    · have hy'' := (SimpleGraph.mem_neighborFinset _ _ _).1 hy'
      exact mul_nonpos_of_nonneg_of_nonpos (hc z y' hy'').1.le (by linarith [h y' hy''])
    · exact mul_neg_of_pos_of_neg (hc z y hy).1 (by
        have := h y hy; exact sub_neg.2 (lt_of_le_of_ne this hne))
  simp only [Finset.sum_const_zero] at hlt
  linarith

/-- A nonempty set closed under adjacency in a connected graph is everything. -/
theorem closed_univ {W : Type} {H : SimpleGraph W} (hH : H.Connected) {E : Set W} {z : W}
    (hz : z ∈ E) (hE : ∀ x y, x ∈ E → H.Adj x y → y ∈ E) (y : W) : y ∈ E := by
  obtain ⟨p⟩ := hH.preconnected z y
  induction p with
  | nil => exact hz
  | cons h p ih => exact ih (hE _ _ hz h)

/-- **The maximum principle on a set**: a harmonic function exceeding its values on the outer
boundary of a set `E` somewhere in `E` and having finite superlevel sets in `E` cannot exist on an
infinite connected graph. -/
theorem no_max {W : Type} [Infinite W] {H : SimpleGraph W} [H.LocallyFinite] (hH : H.Connected)
    {c : W → W → ℝ} (hc : PosCond H c) {w : W → ℝ} (hw : GraphHarmonic H c w) {E : Set W}
    {x₀ : W} (hx₀ : x₀ ∈ E) (hbd : ∀ x y, x ∈ E → H.Adj x y → y ∉ E → w y < w x₀)
    (hfin : {z | z ∈ E ∧ w x₀ ≤ w z}.Finite) : False := by
  classical
  obtain ⟨z₁, hz₁, hmax⟩ := Set.exists_max_image _ w hfin ⟨x₀, hx₀, le_rfl⟩
  have hz₁E := hz₁.1
  -- `z₁` is a maximum of `w` on `E` and its outer boundary
  have hall : ∀ z, z ∈ E → w z = w z₁ → ∀ y, H.Adj z y → w y = w z₁ ∧ y ∈ E := by
    intro z hzE hzv
    have hle : ∀ y, H.Adj z y → w y ≤ w z := by
      intro y hy
      by_cases hyE : y ∈ E
      · by_cases hy0 : w x₀ ≤ w y
        · rw [hzv]; exact hmax y ⟨hyE, hy0⟩
        · rw [hzv]; linarith [hz₁.2]
      · rw [hzv]; linarith [hbd z y hzE hy hyE, hz₁.2]
    intro y hy
    have hyv := (local_max hc hw hle y hy).trans hzv
    refine ⟨hyv, ?_⟩
    by_contra hyE
    have := hbd z y hzE hy hyE
    linarith [hz₁.2]
  have hclosed := closed_univ hH (E := {z | z ∈ E ∧ w z = w z₁}) ⟨hz₁E, rfl⟩
    (fun x y hx hxy => ⟨(hall x hx.1 hx.2 y hxy).2, (hall x hx.1 hx.2 y hxy).1⟩)
  have hsub : (Set.univ : Set W) ⊆ {z | z ∈ E ∧ w x₀ ≤ w z} := fun y _ =>
    ⟨(hclosed y).1, by rw [(hclosed y).2]; exact hz₁.2⟩
  exact Set.infinite_univ (hfin.subset hsub)

/-- The bounds on a component `D` of `{b · Φ > t}` avoiding all the far cones: `b · pos` and
`b · Φ - t` are `o(‖pos‖)` on `D`. -/
theorem comp_bounds (N : ReducedNet V') (Φ : V' → Fin 2 → ℝ) (hsub : N.Sublinear Φ)
    (b : Fin 2 → ℝ) (t : ℝ) {D : Set V'} (hDU : ∀ z ∈ D, t < dot2 b (Φ z))
    (hD : ∀ δ : ℝ, 0 < δ → ∃ R, ∀ z ∈ D, ¬ (δ * ‖N.pos z‖ ≤ dot2 b (N.pos z) ∧
      R ≤ dot2 b (N.pos z))) {η : ℝ} (hη : 0 < η) :
    ∃ K, ∀ z ∈ D, |dot2 b (N.pos z)| ≤ η * ‖N.pos z‖ + K ∧
      dot2 b (Φ z) - t ≤ η * ‖N.pos z‖ + K := by
  set Bb := |b 0| + |b 1| with hBb
  have hBb0 : 0 ≤ Bb := by positivity
  obtain ⟨R, hR⟩ := hD (η / 2) (by positivity)
  set ε := η / (2 * (Bb + 1)) with hε
  have hε0 : 0 < ε := by positivity
  have hBε : Bb * ε ≤ η / 2 := by
    rw [hε, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  obtain ⟨C, hC⟩ := hsub ε hε0
  refine ⟨|R| + |t| + Bb * |C|, fun z hz => ?_⟩
  have h1 := dot_lower hC b z
  have h2 := dot_upper hC b z
  rw [← hBb] at h1 h2
  have h3 : Bb * (ε * ‖N.pos z‖ + C) ≤ η / 2 * ‖N.pos z‖ + Bb * |C| := by
    have := mul_le_mul_of_nonneg_right hBε (norm_nonneg (N.pos z))
    have := mul_le_mul_of_nonneg_left (le_abs_self C) hBb0
    nlinarith
  have hn0 : 0 ≤ η / 2 * ‖N.pos z‖ := by positivity
  have h4 : dot2 b (N.pos z) ≤ η / 2 * ‖N.pos z‖ + |R| := by
    by_contra hlt
    push Not at hlt
    exact hR z hz ⟨by linarith [abs_nonneg R], by linarith [le_abs_self R]⟩
  have h5 := hDU z hz
  have hn := norm_nonneg (N.pos z)
  have hBC : 0 ≤ Bb * |C| := by positivity
  refine ⟨abs_le.2 ⟨by linarith [neg_abs_le t, abs_nonneg R],
    by linarith [abs_nonneg t]⟩, ?_⟩
  linarith [neg_abs_le t, abs_nonneg R]

theorem harmonic_sub_smul {W : Type} {H : SimpleGraph W} [H.LocallyFinite] {c : W → W → ℝ}
    {u v : W → ℝ} (hu : GraphHarmonic H c u) (hv : GraphHarmonic H c v) (ε : ℝ) :
    GraphHarmonic H c (fun z => u z - ε * v z) := by
  intro z
  have e : ∀ y, c z y * ((u y - ε * v y) - (u z - ε * v z)) =
      c z y * (u y - u z) - ε * (c z y * (v y - v z)) := fun y => by ring
  simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, hu z, hv z]
  ring

theorem harmonic_dot {W : Type} {H : SimpleGraph W} [H.LocallyFinite] {c : W → W → ℝ}
    {Φ : W → Fin 2 → ℝ} (hΦ : ∀ k, GraphHarmonic H c fun x => Φ x k) (b : Fin 2 → ℝ) (s : ℝ) :
    GraphHarmonic H c (fun z => dot2 b (Φ z) + s) := by
  have := graphHarmonic_level H c Φ hΦ b (-s)
  convert this using 2; simp [dot2]

/-- **Steps 2 and 3 on `N`**: a component of `{b · Φ > t}` avoiding all the far cones does not
exist. Its intersection with the strip `|b⊥ · pos| ≤ L'` is finite; some vertex `x₀` of it exceeds
the values of `u = b · Φ - t` on that intersection; on the side `D'` of the strip containing `x₀`,
`u - ε v` with `v = σ b⊥ · Φ + K` contradicts the maximum principle. -/
theorem steps23 (N : ReducedNet V') (c : V' → V' → ℝ) (hc : PosCond N.graph c)
    (Φ : V' → Fin 2 → ℝ) (hΦ : ∀ k, GraphHarmonic N.graph c fun x => Φ x k)
    (hsub : N.Sublinear Φ) {b : Fin 2 → ℝ} (hb : b ≠ 0) (t : ℝ) {x₁ : V'}
    (hx₁ : t < dot2 b (Φ x₁))
    (hD : ∀ δ : ℝ, 0 < δ → ∃ R, ∀ z, ReachIn N.graph {z | t < dot2 b (Φ z)} x₁ z →
      ¬ (δ * ‖N.pos z‖ ≤ dot2 b (N.pos z) ∧ R ≤ dot2 b (N.pos z))) : False := by
  classical
  haveI := N.infinite
  set D := {z | ReachIn N.graph {z | t < dot2 b (Φ z)} x₁ z} with hDdef
  have hDU : ∀ z ∈ D, t < dot2 b (Φ z) := fun z ⟨p, hp⟩ => hp z p.end_mem_support
  have hDnb : ∀ z ∈ D, ∀ y, N.graph.Adj z y → t < dot2 b (Φ y) → y ∈ D := by
    intro z hz y hy hyU
    exact ReachIn.trans hz ⟨Walk.cons hy Walk.nil, fun w hw => by
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact hDU _ hz
      · exact hyU⟩
  have hx₁D : x₁ ∈ D := ReachIn.refl hx₁
  have hu : GraphHarmonic N.graph c (fun z => dot2 b (Φ z) - t) := by
    have := harmonic_dot hΦ b (-t); simpa [sub_eq_add_neg] using this
  set mb := max |b 0| |b 1| with hmb
  have hmb0 : 0 < mb := by
    by_contra hle
    push Not at hle
    apply hb
    ext i
    have h0 : |b 0| ≤ 0 := (le_max_left _ _).trans hle
    have h1 : |b 1| ≤ 0 := (le_max_right _ _).trans hle
    fin_cases i
    · simpa using abs_nonpos_iff.1 h0
    · simpa using abs_nonpos_iff.1 h1
  set bp : Fin 2 → ℝ := ![-b 1, b 0] with hbp
  set Bp := |bp 0| + |bp 1| with hBp
  have hBp0 : 0 ≤ Bp := by positivity
  obtain ⟨L, hL0, hL⟩ := edge_bound N
  set Lχ := Bp * L with hLχ
  have hLχ0 : 0 ≤ Lχ := by positivity
  have hD' : ∀ δ : ℝ, 0 < δ → ∃ R, ∀ z ∈ D, ¬ (δ * ‖N.pos z‖ ≤ dot2 b (N.pos z) ∧
      R ≤ dot2 b (N.pos z)) := hD
  obtain ⟨K, hK⟩ := comp_bounds N Φ hsub b t hDU hD' (η := mb / 2) (by positivity)
  have hχ : ∀ z ∈ D, mb / 2 * ‖N.pos z‖ - K ≤ |dot2 bp (N.pos z)| := by
    intro z hz
    have h1 := norm_le_dot2 b (N.pos z)
    have h2 := (hK z hz).1
    rw [← hmb] at h1
    linarith
  have hχadj : ∀ x y, N.graph.Adj x y → |dot2 bp (N.pos y) - dot2 bp (N.pos x)| ≤ Lχ := by
    intro x y hxy
    rw [← dot2_sub]
    calc _ ≤ Bp * ‖N.pos y - N.pos x‖ := abs_dot2_le bp _
      _ ≤ Bp * L := by
        apply mul_le_mul_of_nonneg_left _ hBp0
        rw [norm_sub_rev]; exact hL x y hxy
  -- the strip meets `D` in finitely many vertices
  have hfinS : {z | z ∈ D ∧ |dot2 bp (N.pos z)| ≤ Lχ}.Finite := by
    refine (N.finite_pos ((Lχ + K) / (mb / 2))).subset fun z ⟨hz, hzS⟩ => ?_
    show ‖N.pos z‖ ≤ (Lχ + K) / (mb / 2)
    rw [le_div_iff₀ (by positivity)]
    have := hχ z hz
    linarith
  -- Step 2: a vertex `x₀` of `D` above the values on the strip
  obtain ⟨x₀, hx₀D, MS, hMS0, hMSx₀, hMS⟩ : ∃ x₀ ∈ D, ∃ MS : ℝ, 0 ≤ MS ∧
      MS < dot2 b (Φ x₀) - t ∧
      ∀ z ∈ D, |dot2 bp (N.pos z)| ≤ Lχ → dot2 b (Φ z) - t ≤ MS := by
    by_cases hne : {z | z ∈ D ∧ |dot2 bp (N.pos z)| ≤ Lχ}.Nonempty
    · obtain ⟨zs, ⟨hzsD, hzsS⟩, hzsmax⟩ :=
        Set.exists_max_image _ (fun z => dot2 b (Φ z) - t) hfinS hne
      by_contra hno
      push Not at hno
      have hle : ∀ z ∈ D, dot2 b (Φ z) - t ≤ dot2 b (Φ zs) - t := by
        intro z hz
        by_contra hlt
        push Not at hlt
        obtain ⟨z', hz'D, hz'S, hz'⟩ := hno z hz (dot2 b (Φ zs) - t)
          (by linarith [hDU zs hzsD]) hlt
        linarith [hzsmax z' ⟨hz'D, hz'S⟩]
      have hloc : ∀ z, z ∈ D ∧ dot2 b (Φ z) - t = dot2 b (Φ zs) - t → ∀ y, N.graph.Adj z y →
          y ∈ D ∧ dot2 b (Φ y) - t = dot2 b (Φ zs) - t := by
        rintro z ⟨hzD, hzv⟩
        have hle' : ∀ y, N.graph.Adj z y → dot2 b (Φ y) - t ≤ dot2 b (Φ z) - t := by
          intro y hy
          by_cases hyU : t < dot2 b (Φ y)
          · rw [hzv]; exact hle y (hDnb z hzD y hy hyU)
          · push Not at hyU; linarith [hDU z hzD]
        intro y hy
        have hyv := local_max hc hu hle' y hy
        have hyU : t < dot2 b (Φ y) := by
          have := hDU z hzD; linarith
        exact ⟨hDnb z hzD y hy hyU, hyv.trans hzv⟩
      have hall := closed_univ N.connected
        (E := {z | z ∈ D ∧ dot2 b (Φ z) - t = dot2 b (Φ zs) - t}) ⟨hzsD, rfl⟩
        (fun x y hx hxy => hloc x hx y hxy)
      obtain ⟨y, -, hy⟩ := exists_far N Φ hsub (neg_ne_zero.2 hb) (-t) ∅
      have h1 := (hall y).2
      have h2 := hDU zs hzsD
      simp only [Pi.neg_apply, dot2] at hy h1 h2
      linarith
    · exact ⟨x₁, hx₁D, 0, le_rfl, by linarith, fun z hz hzS => absurd ⟨z, hz, hzS⟩ hne⟩
  -- Step 3: `x₀` is off the strip; the side `D'` of the strip containing it
  have hx₀S : Lχ < |dot2 bp (N.pos x₀)| := by
    by_contra hle; push Not at hle; linarith [hMS x₀ hx₀D hle]
  obtain ⟨σ, hσ, hσx₀⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      σ * dot2 bp (N.pos x₀) = |dot2 bp (N.pos x₀)| := by
    rcases le_or_gt 0 (dot2 bp (N.pos x₀)) with h | h
    · exact ⟨1, Or.inl rfl, by rw [abs_of_nonneg h]; ring⟩
    · exact ⟨-1, Or.inr rfl, by rw [abs_of_neg h]; ring⟩
  have hσeq : ∀ r : ℝ, 0 < σ * r → σ * r = |r| := by
    intro r hr
    rcases hσ with rfl | rfl
    · rw [abs_of_pos (by linarith)]; ring
    · rw [abs_of_neg (by linarith)]; ring
  have hσadj : ∀ x y, N.graph.Adj x y →
      σ * dot2 bp (N.pos x) - Lχ ≤ σ * dot2 bp (N.pos y) := by
    intro x y hxy
    have hadj := hχadj x y hxy
    rcases hσ with rfl | rfl <;> linarith [(abs_le.1 hadj).1, (abs_le.1 hadj).2]
  set D' := {z | z ∈ D ∧ Lχ < σ * dot2 bp (N.pos z)} with hD'def
  have hx₀D' : x₀ ∈ D' := ⟨hx₀D, by rw [hσx₀]; exact hx₀S⟩
  have hbd : ∀ x y, x ∈ D' → N.graph.Adj x y → y ∉ D' → dot2 b (Φ y) - t ≤ MS := by
    intro x y ⟨hxD, hxσ⟩ hxy hyD'
    have hσy : 0 < σ * dot2 bp (N.pos y) := by linarith [hσadj x y hxy]
    by_cases hyD : y ∈ D
    · have hyle : σ * dot2 bp (N.pos y) ≤ Lχ := by
        by_contra h; push Not at h; exact hyD' ⟨hyD, h⟩
      exact hMS y hyD (by rw [← hσeq _ hσy]; exact hyle)
    · by_contra hlt; push Not at hlt
      exact hyD (hDnb x hxD y hxy (by linarith))
  -- the lower bound of `σ b⊥ · pos` on `D'` and its outer boundary
  have hlow : ∀ z, (z ∈ D' ∨ ∃ x ∈ D', N.graph.Adj x z) →
      mb / 2 * ‖N.pos z‖ - (K + Lχ + mb / 2 * L) ≤ σ * dot2 bp (N.pos z) := by
    have hmL : 0 ≤ mb / 2 * L := by positivity
    rintro z (⟨hzD, hzσ⟩ | ⟨x, ⟨hxD, hxσ⟩, hxz⟩)
    · have := hχ z hzD
      rw [hσeq _ (lt_of_le_of_lt hLχ0 hzσ)]
      linarith
    · have h1 := hχ x hxD
      rw [← hσeq _ (lt_of_le_of_lt hLχ0 hxσ)] at h1
      have h2 := hσadj x z hxz
      have hn : ‖N.pos z‖ ≤ ‖N.pos x‖ + L := by
        have := hL x z hxz
        have := norm_sub_norm_le (N.pos z) (N.pos x)
        rw [norm_sub_rev] at this; linarith
      nlinarith
  -- `v = σ b⊥ · Φ + K₃` grows linearly on `D'` and its outer boundary
  set ε' := mb / (4 * (Bp + 1)) with hε'
  have hε'0 : 0 < ε' := by positivity
  have hBpε' : Bp * ε' ≤ mb / 4 := by
    rw [hε', mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  obtain ⟨C', hC'⟩ := hsub ε' hε'0
  set K₃ := K + Lχ + mb / 2 * L + Bp * |C'| with hK₃
  set v : V' → ℝ := fun z => dot2 (σ • bp) (Φ z) + K₃ with hvdef
  have hv : GraphHarmonic N.graph c v := harmonic_dot hΦ (σ • bp) K₃
  have hdotσ : ∀ z : Fin 2 → ℝ, dot2 (σ • bp) z = σ * dot2 bp z := fun z => by
    simp only [dot2, Pi.smul_apply, smul_eq_mul]; ring
  have hvlow : ∀ z, (z ∈ D' ∨ ∃ x ∈ D', N.graph.Adj x z) → mb / 4 * ‖N.pos z‖ ≤ v z := by
    intro z hz
    have h1 := hlow z hz
    have h2 := dot_lower hC' bp z
    have h3 := dot_upper hC' bp z
    rw [← hBp] at h2 h3
    have h4 : σ * dot2 bp (N.pos z) - Bp * (ε' * ‖N.pos z‖ + C') ≤ σ * dot2 bp (Φ z) := by
      rcases hσ with rfl | rfl <;> linarith
    have h5 : Bp * (ε' * ‖N.pos z‖ + C') ≤ mb / 4 * ‖N.pos z‖ + Bp * |C'| := by
      have := mul_le_mul_of_nonneg_right hBpε' (norm_nonneg (N.pos z))
      have := mul_le_mul_of_nonneg_left (le_abs_self C') hBp0
      nlinarith
    simp only [hvdef, hdotσ]
    linarith
  -- `w = u - ε v`
  set ε := (dot2 b (Φ x₀) - t - MS) / (2 * (|v x₀| + 1)) with hεdef
  have hε0 : 0 < ε := div_pos (by linarith) (by positivity)
  have hεv : ε * |v x₀| < (dot2 b (Φ x₀) - t - MS) / 2 := by
    rw [hεdef, div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    have := abs_nonneg (v x₀)
    nlinarith
  have hw := harmonic_sub_smul hu hv ε
  set w : V' → ℝ := fun z => (dot2 b (Φ z) - t) - ε * v z with hwdef
  have hwx₀ : MS < w x₀ := by
    have := neg_abs_le (v x₀)
    have := mul_le_mul_of_nonneg_left (le_abs_self (v x₀)) hε0.le
    simp only [hwdef]; linarith
  have hwbd : ∀ x y, x ∈ D' → N.graph.Adj x y → y ∉ D' → w y < w x₀ := by
    intro x y hx hxy hyD'
    have h1 := hbd x y hx hxy hyD'
    have h2 := hvlow y (Or.inr ⟨x, hx, hxy⟩)
    have h3 : 0 ≤ ε * v y := mul_nonneg hε0.le (le_trans (by positivity) h2)
    simp only [hwdef]; linarith
  have hwfin : {z | z ∈ D' ∧ w x₀ ≤ w z}.Finite := by
    obtain ⟨K', hK'⟩ := comp_bounds N Φ hsub b t hDU hD' (η := ε * mb / 8) (by positivity)
    refine (N.finite_pos ((K' - w x₀) / (ε * mb / 8))).subset fun z ⟨hzD', hz⟩ => ?_
    have h1 := (hK' z hzD'.1).2
    have h2 := hvlow z (Or.inl hzD')
    have h3 := mul_le_mul_of_nonneg_left h2 hε0.le
    show ‖N.pos z‖ ≤ (K' - w x₀) / (ε * mb / 8)
    rw [le_div_iff₀ (by positivity)]
    simp only [hwdef] at hz
    nlinarith
  exact no_max N.connected hc hw hx₀D' hwbd hwfin

/-- A lattice direction along which `b · period` increases. -/
theorem exists_dir (N : ReducedNet V') {b : Fin 2 → ℝ} (hb : b ≠ 0) :
    ∃ a : Pt 2, 0 < dot2 b (N.period fun i => (a i : ℝ)) := by
  set dot : Plane → ℝ := fun z => b 0 * z 0 + b 1 * z 1 with hdot
  show ∃ a : Pt 2, 0 < dot (N.period fun i => (a i : ℝ))
  by_contra hcon
  push Not at hcon
  have h0 : ∀ i : Fin 2, dot (N.period fun j => ((unitVec i : Pt 2) j : ℝ)) = 0 := by
    intro i
    refine le_antisymm (hcon _) ?_
    have := hcon (-unitVec i)
    have e : (fun j => (((-unitVec i : Pt 2)) j : ℝ)) = -(fun j => ((unitVec i : Pt 2) j : ℝ)) := by
      ext j; simp
    rw [e, map_neg] at this
    simp only [hdot, Pi.neg_apply] at this ⊢
    linarith
  apply hb
  have hbasis : ∀ x : Plane, x = x 0 • (fun j => ((unitVec (0 : Fin 2) : Pt 2) j : ℝ)) +
      x 1 • (fun j => ((unitVec (1 : Fin 2) : Pt 2) j : ℝ)) := by
    intro x; ext j; fin_cases j <;> simp [unitVec, Pi.single_apply]
  ext k
  set x := N.period.symm (Pi.single k 1)
  have hk : (Pi.single k 1 : Plane) = x 0 • N.period (fun j => ((unitVec (0 : Fin 2) : Pt 2) j : ℝ)) +
      x 1 • N.period (fun j => ((unitVec (1 : Fin 2) : Pt 2) j : ℝ)) := by
    rw [← map_smul, ← map_smul, ← map_add, ← hbasis x, LinearEquiv.apply_symm_apply]
  have e0 := congrFun hk 0
  have e1 := congrFun hk 1
  have z0 := h0 0
  have z1 := h0 1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hdot] at e0 e1 z0 z1
  have : b k = b 0 * (Pi.single k 1 : Plane) 0 + b 1 * (Pi.single k 1 : Plane) 1 := by
    fin_cases k <;> simp
  rw [this, e0, e1, Pi.zero_apply]
  linear_combination x 0 * z0 + x 1 * z1

end SuperAux

open SuperAux

/-- **F1 (Lemma 5.3 on `N`).** For positive conductances, harmonic sublinear coordinates `Φ`, a
nonzero `b` and `t ∈ ℝ`, the set `{b · Φ > t}` is connected. -/
theorem reduced_superlevel (N : ReducedNet V') (c : V' → V' → ℝ) (hc : PosCond N.graph c)
    (Φ : V' → Fin 2 → ℝ) (hΦ : ∀ k, GraphHarmonic N.graph c fun x => Φ x k)
    (hsub : N.Sublinear Φ) (b : Fin 2 → ℝ) (hb : b ≠ 0) (t : ℝ) :
    GConnected N.graph {x | t < b 0 * Φ x 0 + b 1 * Φ x 1} := by
  obtain ⟨a, ha⟩ := exists_dir N hb
  set pa : Plane := N.period fun i => (a i : ℝ) with hpa
  set δ₀ := dot2 b pa / (‖pa‖ + 1) with hδ₀
  have hδ₀0 : 0 < δ₀ := div_pos ha (by positivity)
  have hδ₀a : δ₀ * ‖pa‖ ≤ dot2 b pa := by
    rw [hδ₀, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg pa]
  -- every component of the superlevel set reaches the far cones
  have hreach : ∀ x, t < dot2 b (Φ x) → ∃ δ, 0 < δ ∧ δ ≤ δ₀ ∧ ∀ R, ∃ z,
      ReachIn N.graph {z | t < dot2 b (Φ z)} x z ∧ δ * ‖N.pos z‖ ≤ dot2 b (N.pos z) ∧
        R ≤ dot2 b (N.pos z) := by
    intro x hx
    by_contra hno
    push Not at hno
    refine steps23 N c hc Φ hΦ hsub hb t hx fun δ hδ => ?_
    by_cases hle : δ ≤ δ₀
    · obtain ⟨R, hR⟩ := hno δ hδ hle
      exact ⟨R, fun z hz h => absurd (hR z hz h.1) (not_lt.2 h.2)⟩
    · obtain ⟨R, hR⟩ := hno δ₀ hδ₀0 le_rfl
      refine ⟨R, fun z hz h => absurd (hR z hz ?_) (not_lt.2 h.2)⟩
      have := mul_le_mul_of_nonneg_right (le_of_lt (not_le.1 hle)) (norm_nonneg (N.pos z))
      linarith [h.1]
  intro x hx y hy
  obtain ⟨δx, hδx, hδx₀, hx'⟩ := hreach x hx
  obtain ⟨δy, hδy, hδy₀, hy'⟩ := hreach y hy
  set δ := min δx δy
  have hδ : 0 < δ := lt_min hδx hδy
  obtain ⟨R, hR⟩ := far_cone N Φ hsub b t ha hδ
    ((mul_le_mul_of_nonneg_right ((min_le_left _ _).trans hδx₀) (norm_nonneg _)).trans hδ₀a)
  obtain ⟨zx, hzx, hzx1, hzx2⟩ := hx' R
  obtain ⟨zy, hzy, hzy1, hzy2⟩ := hy' R
  have hc1 : δ * ‖N.pos zx‖ ≤ dot2 b (N.pos zx) :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)).trans hzx1
  have hc2 : δ * ‖N.pos zy‖ ≤ dot2 b (N.pos zy) :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)).trans hzy1
  exact (hzx.trans (hR zx zy hc1 hzx2 hc2 hzy2)).trans hzy.symm

/-- **F2 (Lemma 5.4 on `N`, corners).** The images under `Φ` of a vertex and two consecutive
neighbours are not collinear. If `u = b · Φ - t` vanished at the three, three disjoint paths of zeros
of `u` (Menger, by 3-connectivity) would join them to vertices adjacent to both `{u > 0}` and
`{u < 0}`, connected by F1; with the face of the corner this is a `K₃,₃`, against genus `0`. -/
theorem reduced_noncollinear (N : ReducedNet V') (c : V' → V' → ℝ) (hc : PosCond N.graph c)
    (Φ : V' → Fin 2 → ℝ) (hΦ : ∀ k, GraphHarmonic N.graph c fun x => Φ x k)
    (hsub : N.Sublinear Φ) :
    ∀ v w, N.graph.Adj v w → ¬ Collinear3 (Φ v) (Φ w) (Φ (N.rot.succ v w)) := by
  classical
  intro v w hvw hcol
  obtain ⟨b, hb, hbw, hbu⟩ := exists_level_three (Φ v) (Φ w) (Φ (N.rot.succ v w)) hcol
  set t := b 0 * Φ v 0 + b 1 * Φ v 1 with ht
  set U : V' → ℝ := fun x => b 0 * Φ x 0 + b 1 * Φ x 1 - t with hUdef
  have hUh : GraphHarmonic N.graph c U := graphHarmonic_level N.graph c Φ hΦ b t
  set Z : Set V' := {x | U x = 0} with hZ
  set T : Set V' := {z | z ∈ Z ∧ ∃ y, N.graph.Adj z y ∧ y ∉ Z} with hT
  -- the subgraph of the zeros of `U`
  let H : SimpleGraph V' :=
    { Adj := fun x y => N.graph.Adj x y ∧ x ∈ Z ∧ y ∈ Z
      symm := ⟨fun x y h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
      loopless := ⟨fun x h => N.graph.loopless.irrefl x h.1⟩ }
  haveI : H.LocallyFinite := fun x =>
    ((N.graph.neighborSet x).toFinite.subset fun y hy => hy.1).fintype
  have hHle : H ≤ N.graph := fun x y h => h.1
  have hHZ : ∀ {a x : V'} (q : H.Walk a x), a ∈ Z → x ∈ Z := by
    intro a x q ha
    induction q with
    | nil => exact ha
    | cons h q ih => exact ih h.2.2
  set s : Fin 3 → V' := ![w, v, N.rot.succ v w] with hsdef
  have hsZ : ∀ i, s i ∈ Z := by
    intro i
    fin_cases i
    · show U w = 0; simp only [hUdef]; linarith
    · show U v = 0; simp only [hUdef]; linarith
    · show U (N.rot.succ v w) = 0; simp only [hUdef]; linarith
  have hs : Function.Injective s := by
    have h1 : w ≠ v := hvw.ne.symm
    have h2 : v ≠ N.rot.succ v w := (N.rot.succ_adj hvw).ne
    have h3 : w ≠ N.rot.succ v w := (succ_ne N hvw).symm
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have hsep : ∀ X : Finset V', X.card ≤ 2 → ∃ i, s i ∉ X ∧ ∃ y ∈ T, ∃ p : H.Walk (s i) y,
      ∀ x ∈ p.support, x ∉ X := by
    intro X hX
    by_contra hcon
    push Not at hcon
    obtain ⟨i, hi⟩ : ∃ i, s i ∉ X := by
      by_contra h
      push Not at h
      have hsub : Finset.univ.image s ⊆ X := by
        intro x hx
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
        exact h i
      have := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hs] at this
      simp at this
      omega
    have hK : ∀ z, z ∉ X → ∃ q : H.Walk (s i) z, ∀ x ∈ q.support, x ∉ X := by
      intro z hz
      obtain ⟨q, hq⟩ := N.threeConnected X hX (s i) z hi hz
      suffices key : ∀ a (q : N.graph.Walk a z), (∀ x ∈ q.support, x ∉ X) →
          (∃ q' : H.Walk (s i) a, ∀ x ∈ q'.support, x ∉ X) →
          ∃ q' : H.Walk (s i) z, ∀ x ∈ q'.support, x ∉ X from
        key _ q hq ⟨SimpleGraph.Walk.nil, by simpa using hi⟩
      clear hq q hz
      intro a₀ q₀
      induction q₀ with
      | nil => intro _ h; exact h
      | @cons a₁ b₁ z₁ hab q₁ ih =>
        intro hq₁ hw₁
        obtain ⟨q', hq'⟩ := hw₁
        have hq₂ : ∀ x ∈ q₁.support, x ∉ X := fun x hx =>
          hq₁ x (by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ hx)
        refine ih hq₂ ?_
        have haZ : a₁ ∈ Z := hHZ q' (hsZ i)
        have hbZ : b₁ ∈ Z := by
          by_contra hbZ
          obtain ⟨x, hx, hxX⟩ := hcon i hi a₁ ⟨haZ, b₁, hab, hbZ⟩ q'
          exact hq' x hx hxX
        refine ⟨q'.concat (show H.Adj a₁ b₁ from ⟨hab, haZ, hbZ⟩), fun x hx => ?_⟩
        rw [SimpleGraph.Walk.support_concat] at hx
        rcases List.mem_append.1 hx with hx | hx
        · exact hq' x hx
        · rw [List.mem_singleton.1 hx]; exact hq₂ b₁ q₁.start_mem_support
    obtain ⟨z, hzX, hz⟩ := exists_far N Φ hsub hb t X
    obtain ⟨q, -⟩ := hK z hzX
    have := hHZ q (hsZ i)
    simp only [hZ, hUdef, Set.mem_setOf_eq] at this
    linarith
  obtain ⟨y, p, hyT, -, hdisj⟩ := menger_three H s hs T hsep
  -- the superlevel and sublevel sets
  set A : Set V' := {x | t < b 0 * Φ x 0 + b 1 * Φ x 1} with hAdef
  set B : Set V' := {x | b 0 * Φ x 0 + b 1 * Φ x 1 < t} with hBdef
  have hA : GConnected N.graph A := reduced_superlevel N c hc Φ hΦ hsub b hb t
  have hB : GConnected N.graph B := by
    have := reduced_superlevel N c hc Φ hΦ hsub (-b) (neg_ne_zero.2 hb) (-t)
    have e : {x | -t < (-b) 0 * Φ x 0 + (-b) 1 * Φ x 1} = B := by
      ext x
      simp only [hBdef, Set.mem_setOf_eq, Pi.neg_apply]
      constructor <;> intro h <;> linarith
    rwa [e] at this
  have hpZ : ∀ i, ∀ x ∈ (p i).support, x ∈ Z := by
    intro i x hx
    rw [SimpleGraph.Walk.mem_support_iff_exists_append] at hx
    obtain ⟨q₁, -, -⟩ := hx
    exact hHZ q₁ (hsZ i)
  refine no_K33_face N.rot N.genus0 hvw (succ_ne N hvw) y (fun i => (p i).mapLe hHle) ?_ A B hA hB
    ?_ ?_ ?_ ?_ ?_
  · intro i j hij x hx hx'
    rw [SimpleGraph.Walk.support_mapLe_eq_support] at hx hx'
    exact hdisj i j hij x hx hx'
  · rw [Set.disjoint_left]
    intro x hxA hxB
    simp only [hAdef, hBdef, Set.mem_setOf_eq] at hxA hxB
    linarith
  · intro i x hx hxA
    rw [SimpleGraph.Walk.support_mapLe_eq_support] at hx
    have := hpZ i x hx
    simp only [hZ, hUdef, Set.mem_setOf_eq] at this
    simp only [hAdef, Set.mem_setOf_eq] at hxA
    linarith
  · intro i x hx hxB
    rw [SimpleGraph.Walk.support_mapLe_eq_support] at hx
    have := hpZ i x hx
    simp only [hZ, hUdef, Set.mem_setOf_eq] at this
    simp only [hBdef, Set.mem_setOf_eq] at hxB
    linarith
  · intro i
    obtain ⟨hyZ, y', hyy', hy'Z⟩ := hyT i
    obtain ⟨⟨y₁, h1, p1⟩, -⟩ := both_signs N.graph c hc U hUh hyZ hyy' hy'Z
    exact ⟨y₁, by simp only [hAdef, Set.mem_setOf_eq]; simp only [hUdef] at p1; linarith, h1⟩
  · intro i
    obtain ⟨hyZ, y', hyy', hy'Z⟩ := hyT i
    obtain ⟨-, ⟨y₂, h2, p2⟩⟩ := both_signs N.graph c hc U hUh hyZ hyy' hy'Z
    exact ⟨y₂, by simp only [hBdef, Set.mem_setOf_eq]; simp only [hUdef] at p2; linarith, h2⟩

/-! ### F3: the count of sign changes on finite subgraphs -/

namespace CountAux

/-- Between two places where `g` differs there is a change. -/
theorem exists_change {α : Type*} (σ : α → α) (x₀ : α) (g : α → Prop) {i : ℕ} :
    ∀ j, i ≤ j → g (σ^[i] x₀) ≠ g (σ^[j] x₀) →
      ∃ k, i ≤ k ∧ k < j ∧ g (σ^[k] x₀) ≠ g (σ^[k + 1] x₀) := by
  intro j
  induction j with
  | zero => intro hij h; simp at hij; subst hij; exact absurd rfl h
  | succ j ih =>
    intro hij h
    rcases Nat.lt_or_ge i (j + 1) with hlt | hge
    · by_cases hj : g (σ^[i] x₀) = g (σ^[j] x₀)
      · exact ⟨j, by omega, by omega, by rw [← hj]; exact h⟩
      · obtain ⟨k, hk1, hk2, hk⟩ := ih (by omega) hj
        exact ⟨k, hk1, by omega, hk⟩
    · have : i = j + 1 := by omega
      subst this; exact absurd rfl h

/-- Changes at distinct places of a cycle. -/
theorem card_changes {α : Type*} [DecidableEq α] (σ : α → α) (x₀ : α) (g : α → Prop) [DecidablePred g] (S : Finset α)
    (hS : ∀ k, σ^[k] x₀ ∈ S) (ks : List ℕ) (hks : ks.Nodup)
    (hlt : ∀ k ∈ ks, k < Function.minimalPeriod σ x₀)
    (hch : ∀ k ∈ ks, g (σ^[k] x₀) ≠ g (σ^[k + 1] x₀)) :
    ks.length ≤ (S.filter fun x => g x ≠ g (σ x)).card := by
  have hinj : Set.InjOn (fun k => σ^[k] x₀) {k | k ∈ ks} := by
    intro i hi j hj hij
    exact Function.iterate_injOn_Iio_minimalPeriod (hlt i hi) (hlt j hj) hij
  rw [← List.toFinset_card_of_nodup hks, ← Finset.card_image_of_injOn (f := fun k => σ^[k] x₀)
    (by intro i hi j hj; exact hinj (List.mem_toFinset.1 hi) (List.mem_toFinset.1 hj))]
  refine Finset.card_le_card fun y hy => ?_
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hy
  rw [List.mem_toFinset] at hk
  rw [Finset.mem_filter]
  refine ⟨hS k, ?_⟩
  have := hch k hk
  rwa [Function.iterate_succ_apply'] at this

/-- **Four changes** from an alternation `+, -, +, -` at places `0 < a < b < c < p`. -/
theorem four_changes {α : Type*} [DecidableEq α] (σ : α → α) (x₀ : α) (g : α → Prop) [DecidablePred g] (S : Finset α)
    (hS : ∀ k, σ^[k] x₀ ∈ S) {a b c : ℕ} (hab : a < b) (hbc : b < c)
    (hcp : c < Function.minimalPeriod σ x₀) (g0 : g x₀) (ga : ¬ g (σ^[a] x₀))
    (gb : g (σ^[b] x₀)) (gc : ¬ g (σ^[c] x₀)) :
    4 ≤ (S.filter fun x => g x ≠ g (σ x)).card := by
  have gp : g (σ^[Function.minimalPeriod σ x₀] x₀) := by
    rw [Function.iterate_minimalPeriod]; exact g0
  obtain ⟨k₁, h11, h12, hk₁⟩ := exists_change σ x₀ g a (Nat.zero_le a)
    (by simp only [Function.iterate_zero, id]; intro h; exact ga (h ▸ g0))
  obtain ⟨k₂, h21, h22, hk₂⟩ := exists_change σ x₀ g (i := a) b hab.le
    (fun h => ga (h ▸ gb))
  obtain ⟨k₃, h31, h32, hk₃⟩ := exists_change σ x₀ g (i := b) c hbc.le
    (fun h => gc (h ▸ gb))
  obtain ⟨k₄, h41, h42, hk₄⟩ := exists_change σ x₀ g (i := c) _ hcp.le
    (fun h => gc (h ▸ gp))
  have := card_changes σ x₀ g S hS [k₁, k₂, k₃, k₄]
    (by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
      List.nodup_nil, not_or, not_false_eq_true, and_true, or_false]; omega)
    (by intro k hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        omega)
    (by intro k hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl | rfl <;> assumption)
  simpa using this

/-- **Two changes** when both values occur on the cycle. -/
theorem two_changes {α : Type*} [DecidableEq α] (σ : α → α) (x₀ : α)
    (hp : x₀ ∈ Function.periodicPts σ) (g : α → Prop) [DecidablePred g] (S : Finset α)
    (hS : ∀ k, σ^[k] x₀ ∈ S) (g0 : g x₀) {j : ℕ} (gj : ¬ g (σ^[j] x₀)) :
    2 ≤ (S.filter fun x => g x ≠ g (σ x)).card := by
  set p := Function.minimalPeriod σ x₀
  have hpos : 0 < p := Function.minimalPeriod_pos_of_mem_periodicPts hp
  have gj' : ¬ g (σ^[j % p] x₀) := by rwa [Function.iterate_mod_minimalPeriod_eq]
  have hjp : j % p < p := Nat.mod_lt _ hpos
  have gp : g (σ^[p] x₀) := by rw [Function.iterate_minimalPeriod]; exact g0
  obtain ⟨k₁, h11, h12, hk₁⟩ := exists_change σ x₀ g (j % p) (Nat.zero_le _)
    (by simp only [Function.iterate_zero, id]; intro h; exact gj' (h ▸ g0))
  obtain ⟨k₂, h21, h22, hk₂⟩ := exists_change σ x₀ g (i := j % p) p hjp.le
    (fun h => gj' (h ▸ gp))
  have := card_changes σ x₀ g S hS [k₁, k₂]
    (by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
          List.nodup_nil, not_false_eq_true, and_true, or_false]; omega)
    (by intro k hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        omega)
    (by intro k hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl <;> assumption)
  simpa using this

/-- Two darts per edge. -/
theorem darts_card {W : Type} {H : SimpleGraph W} (hE : H.edgeSet.Finite) :
    (RotationSystem.FaceAux.darts H).ncard = 2 * H.edgeSet.ncard := by
  classical
  have hD := RotationSystem.FaceAux.darts_finite hE
  rw [Set.ncard_eq_toFinset_card _ hD, Set.ncard_eq_toFinset_card _ hE,
    Finset.card_eq_sum_card_fiberwise (f := fun d : W × W => s(d.1, d.2)) (t := hE.toFinset)
      (fun d hd => by simpa [RotationSystem.FaceAux.darts] using hd)]
  rw [Finset.sum_const_nat (m := 2)]
  · ring
  intro e he
  rw [Set.Finite.mem_toFinset] at he
  induction e using Sym2.ind with
  | _ x y =>
  have hxy : H.Adj x y := he
  have : {d ∈ hD.toFinset | s(d.1, d.2) = s(x, y)} = {(x, y), (y, x)} := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, RotationSystem.FaceAux.darts,
      Set.mem_setOf_eq, Sym2.eq_iff, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨-, h⟩; exact h
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨hxy, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨hxy.symm, Or.inr ⟨rfl, rfl⟩⟩
  rw [this, Finset.card_pair]
  simp only [ne_eq, Prod.mk.injEq, not_and]
  exact fun h => absurd h hxy.ne

/-- Around a face, the increments sum to zero. -/
theorem face_sum_zero {W : Type*} (fs : W × W → W × W) (hfs : ∀ d, (fs d).1 = d.2) (f : W → ℝ)
    (d : W × W) (p : ℕ) (hp : fs^[p] d = d) :
    ∑ k ∈ Finset.range p, (f (fs^[k] d).2 - f (fs^[k] d).1) = 0 := by
  have e : ∀ k, f (fs^[k] d).2 - f (fs^[k] d).1 = f (fs^[k + 1] d).1 - f (fs^[k] d).1 := by
    intro k; rw [Function.iterate_succ_apply', hfs]
  simp only [e]
  rw [Finset.sum_range_sub (fun k => f (fs^[k] d).1), hp]
  simp

end CountAux

namespace CountAux

section Fibers

variable {V' : Type} {G : SimpleGraph V'} [G.LocallyFinite] (R : RotationSystem G)

/-- The vertex change at the corner of the dart `d = (w, v)`. -/
def vch (H : SimpleGraph V') (f : V' → ℝ) (d : V' × V') : Prop :=
  (0 < f d.1 - f d.2) ≠ (0 < f (R.restrictSucc H d.2 d.1) - f d.2)

open Classical in
/-- At a vertex all of whose neighbours are in `H`, the vertex changes are those around the
rotation of `G`: two if both signs occur, four if they alternate. -/
theorem vertex_fiber {H : SimpleGraph V'} (f : V' → ℝ) {v : V'}
    (hv : ∀ w, G.Adj v w → H.Adj v w) (hp : ∃ w, G.Adj v w ∧ 0 < f w - f v)
    (hn : ∃ w, G.Adj v w ∧ f w - f v < 0) (D : Finset (V' × V'))
    (hD : ∀ d, d ∈ D ↔ H.Adj d.1 d.2) (k : ℕ)
    (hk : k = 2 ∨ (k = 4 ∧ ∃ w, G.Adj v w ∧ ∃ a b c : ℕ, a < b ∧ b < c ∧ c < G.degree v ∧
      0 < f w - f v ∧ f ((R.succ v)^[a] w) - f v < 0 ∧ 0 < f ((R.succ v)^[b] w) - f v ∧
      f ((R.succ v)^[c] w) - f v < 0)) :
    k ≤ ((D.filter (vch R H f)).filter (·.2 = v)).card := by
  set g : V' → Prop := fun w => 0 < f w - f v
  set S := G.neighborFinset v
  have hsub : (S.filter fun w => g w ≠ g (R.succ v w)).image (fun w => (w, v)) ⊆
      (D.filter (vch R H f)).filter (·.2 = v) := by
    intro d hd
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hd
    rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hw
    simp only [Finset.mem_filter, hD, and_true]
    refine ⟨(hv w hw.1).symm, ?_⟩
    simp only [vch]
    rw [FaceK33Aux.restrict1 R (hv _ (R.succ_adj hw.1))]
    exact hw.2
  refine le_trans ?_ (Finset.card_le_card hsub)
  rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1)]
  have hS : ∀ w, G.Adj v w → ∀ m, (R.succ v)^[m] w ∈ S := fun w hw m =>
    (SimpleGraph.mem_neighborFinset _ _ _).2 (OnCoreAux.iterate_adj R hw m)
  rcases hk with rfl | ⟨rfl, w, hw, a, b, c, hab, hbc, hc, h0, ha, hb, hc'⟩
  · obtain ⟨w₁, hw₁, h₁⟩ := hp
    obtain ⟨w₂, hw₂, h₂⟩ := hn
    obtain ⟨j, hj⟩ := R.cycle hw₁ hw₂
    exact CountAux.two_changes (R.succ v) w₁ (OnCoreAux.mem_periodicPts R hw₁) g S (hS w₁ hw₁) h₁
      (j := j) (by show ¬ (0 < f _ - f v); rw [hj]; linarith)
  · rw [← OnCoreAux.minimalPeriod_eq_degree R hw] at hc
    exact CountAux.four_changes (R.succ v) w g S (hS w hw) hab hbc hc h0
      (by show ¬ (0 < _); linarith) hb (by show ¬ (0 < _); linarith)

omit [G.LocallyFinite] in
open Classical in
/-- Around a face of `H`, the face changes: two (both signs occur, the increments summing to zero),
four if they alternate. -/
theorem face_fiber {H : SimpleGraph V'} (hH : H ≤ G) (hE : H.edgeSet.Finite) (f : V' → ℝ)
    (hnz : ∀ x y, H.Adj x y → f x ≠ f y) (D : Finset (V' × V'))
    (hD : ∀ d, d ∈ D ↔ H.Adj d.1 d.2) {d₀ : V' × V'} (hd₀ : d₀ ∈ D) (k : ℕ)
    (hk : k = 2 ∨ (k = 4 ∧ ∃ d ∈ D, RotationSystem.FaceAux.orb (RotationSystem.DeleteAux.fs R H) d =
      RotationSystem.FaceAux.orb (RotationSystem.DeleteAux.fs R H) d₀ ∧ ∃ a b c : ℕ, a < b ∧ b < c ∧
      c < Function.minimalPeriod (RotationSystem.DeleteAux.fs R H) d ∧ 0 < f d.2 - f d.1 ∧
      f ((RotationSystem.DeleteAux.fs R H)^[a] d).2 - f ((RotationSystem.DeleteAux.fs R H)^[a] d).1 < 0 ∧
      0 < f ((RotationSystem.DeleteAux.fs R H)^[b] d).2 - f ((RotationSystem.DeleteAux.fs R H)^[b] d).1 ∧
      f ((RotationSystem.DeleteAux.fs R H)^[c] d).2 - f ((RotationSystem.DeleteAux.fs R H)^[c] d).1 < 0)) :
    k ≤ ((D.filter fun d => ¬ vch R H f d).filter fun d =>
      RotationSystem.FaceAux.orb (RotationSystem.DeleteAux.fs R H) d =
        RotationSystem.FaceAux.orb (RotationSystem.DeleteAux.fs R H) d₀).card := by
  set fs := RotationSystem.DeleteAux.fs R H with hfs
  set O := RotationSystem.FaceAux.orb fs d₀
  set g : V' × V' → Prop := fun d => 0 < f d.2 - f d.1
  set S := D.filter fun d => RotationSystem.FaceAux.orb fs d = O
  have hmap := RotationSystem.DeleteAux.fs_mapsTo R hH
  have hper := RotationSystem.DeleteAux.fs_periodic R hH hE
  have hDd : ∀ d, d ∈ D ↔ d ∈ RotationSystem.FaceAux.darts H := hD
  have hsub : S.filter (fun d => g d ≠ g (fs d)) ⊆
      (D.filter fun d => ¬ vch R H f d).filter fun d => RotationSystem.FaceAux.orb fs d = O := by
    intro d hd
    simp only [Finset.mem_filter, S] at hd ⊢
    obtain ⟨⟨hdD, hdO⟩, hdg⟩ := hd
    refine ⟨⟨hdD, ?_⟩, hdO⟩
    have hne := hnz _ _ ((hD d).1 hdD)
    simp only [vch]
    simp only [g, hfs, RotationSystem.DeleteAux.fs] at hdg
    intro hv
    apply hdg
    have h1 : (0 < f d.1 - f d.2) ↔ ¬ (0 < f d.2 - f d.1) := by
      constructor
      · intro h h'; linarith
      · intro h; push Not at h; exact lt_of_le_of_ne (by linarith) (by
          intro h'; exact hne (by linarith))
    rw [h1] at hv
    by_cases ha : 0 < f d.2 - f d.1 <;> by_cases hb : 0 < f (R.restrictSucc H d.2 d.1) - f d.2 <;>
      simp_all
  refine le_trans ?_ (Finset.card_le_card hsub)
  have hS : ∀ x, x ∈ D → RotationSystem.FaceAux.orb fs x = O → ∀ m, fs^[m] x ∈ S := by
    intro x hx hxO m
    simp only [S, Finset.mem_filter]
    refine ⟨(hDd _).2 (hmap.iterate m ((hDd x).1 hx)), ?_⟩
    rw [RotationSystem.FaceAux.orb_eq (hper x ((hDd x).1 hx)) ⟨m, rfl⟩, hxO]
  rcases hk with rfl | ⟨rfl, d, hdD, hdO, a, b, c, hab, hbc, hc, h0, ha, hb, hc'⟩
  · obtain ⟨n, hn, hnd⟩ := hper d₀ ((hDd _).1 hd₀)
    have hpp : d₀ ∈ Function.periodicPts fs := ⟨n, hn, hnd⟩
    set p := Function.minimalPeriod fs d₀
    have hp0 : 0 < p := Function.minimalPeriod_pos_of_mem_periodicPts hpp
    have hsum := face_sum_zero fs (fun _ => rfl) f d₀ p (Function.iterate_minimalPeriod)
    have hdk : ∀ k, (fs^[k] d₀) ∈ RotationSystem.FaceAux.darts H := fun k =>
      hmap.iterate k ((hDd _).1 hd₀)
    obtain ⟨k₁, hk₁, hk₁g⟩ : ∃ k < p, ¬ g (fs^[k] d₀) := by
      by_contra hall
      push Not at hall
      have : 0 < ∑ k ∈ Finset.range p, (f (fs^[k] d₀).2 - f (fs^[k] d₀).1) :=
        Finset.sum_pos (fun k hk => hall k (Finset.mem_range.1 hk)) ⟨0, by simp [hp0]⟩
      linarith
    obtain ⟨k₂, hk₂, hk₂g⟩ : ∃ k < p, g (fs^[k] d₀) := by
      by_contra hall
      push Not at hall
      have : ∑ k ∈ Finset.range p, (f (fs^[k] d₀).2 - f (fs^[k] d₀).1) < 0 := by
        refine Finset.sum_neg (fun k hk => ?_) ⟨0, by simp [hp0]⟩
        have h1 : f (fs^[k] d₀).2 - f (fs^[k] d₀).1 ≤ 0 := not_lt.1 (hall k (Finset.mem_range.1 hk))
        have h2 := hnz _ _ (hdk k)
        exact lt_of_le_of_ne h1 (fun h => h2 (by linarith))
      linarith
    have hx₀S : ∀ m, fs^[m] (fs^[k₂] d₀) ∈ S := by
      intro m
      rw [← Function.iterate_add_apply]
      exact hS d₀ hd₀ rfl (m + k₂)
    refine CountAux.two_changes fs (fs^[k₂] d₀) ?_ g S hx₀S hk₂g (j := k₁ + p - k₂) ?_
    · exact ⟨n, hn, Function.IsPeriodicPt.apply_iterate (f := fs) hnd k₂⟩
    · rw [← Function.iterate_add_apply, show k₁ + p - k₂ + k₂ = k₁ + p by omega,
        Function.iterate_add_apply, Function.iterate_minimalPeriod]
      exact hk₁g
  · exact CountAux.four_changes fs d g S (hS d hdD hdO) hab hbc hc h0
      (by show ¬ (0 < _); linarith) hb (by show ¬ (0 < _); linarith)

open Classical in
/-- **The count on a finite connected subgraph `H`** of a graph with a genus-0 rotation system,
for `f` without zero increments on `H`: the interior vertices (all neighbours in `H`, both signs),
the alternating interior vertices and the alternating faces of `H` number at most
`#vertices - 2`. (`Σ_v ch(v) + Σ_F ch(F) = 2E = 2V + 2F - 4`.) -/
theorem count_bad (hR : R.Genus0) {H : SimpleGraph V'} (hH : H ≤ G) (hE : H.edgeSet.Finite)
    (hne : (RotationSystem.support' H).Nonempty)
    (hconn : ∀ u ∈ RotationSystem.support' H, ∀ v ∈ RotationSystem.support' H, H.Reachable u v)
    (f : V' → ℝ) (hnz : ∀ x y, H.Adj x y → f x ≠ f y) (I : Finset V')
    (hI : ∀ v ∈ I, (∀ w, G.Adj v w → H.Adj v w) ∧ (∃ w, G.Adj v w ∧ 0 < f w - f v) ∧
      (∃ w, G.Adj v w ∧ f w - f v < 0))
    (Bv : Finset V') (hBvI : Bv ⊆ I)
    (hBv : ∀ v ∈ Bv, ∃ w, G.Adj v w ∧ ∃ a b c : ℕ, a < b ∧ b < c ∧ c < G.degree v ∧
      0 < f w - f v ∧ f ((R.succ v)^[a] w) - f v < 0 ∧ 0 < f ((R.succ v)^[b] w) - f v ∧
      f ((R.succ v)^[c] w) - f v < 0)
    (BF : Finset (Set (V' × V')))
    (hBF : ∀ O ∈ BF, ∃ d ∈ RotationSystem.FaceAux.darts H,
      RotationSystem.FaceAux.orb (RotationSystem.DeleteAux.fs R H) d = O ∧ ∃ a b c : ℕ,
      a < b ∧ b < c ∧ c < Function.minimalPeriod (RotationSystem.DeleteAux.fs R H) d ∧
      0 < f d.2 - f d.1 ∧
      f ((RotationSystem.DeleteAux.fs R H)^[a] d).2 - f ((RotationSystem.DeleteAux.fs R H)^[a] d).1 < 0 ∧
      0 < f ((RotationSystem.DeleteAux.fs R H)^[b] d).2 - f ((RotationSystem.DeleteAux.fs R H)^[b] d).1 ∧
      f ((RotationSystem.DeleteAux.fs R H)^[c] d).2 - f ((RotationSystem.DeleteAux.fs R H)^[c] d).1 < 0) :
    I.card + Bv.card + BF.card + 2 ≤ (RotationSystem.support' H).ncard := by
  set fs := RotationSystem.DeleteAux.fs R H with hfs
  have hDfin := RotationSystem.FaceAux.darts_finite hE
  set D := hDfin.toFinset with hDdef
  have hD : ∀ d, d ∈ D ↔ H.Adj d.1 d.2 := fun d => by
    rw [hDdef, Set.Finite.mem_toFinset]; rfl
  have hSfin := RotationSystem.EulerAux.support_finite hE
  set Sup := hSfin.toFinset
  -- the darts split into vertex changes and face changes
  have h1 := Finset.card_filter_add_card_filter_not (s := D) (vch R H f)
  have h2 := darts_card hE
  rw [Set.ncard_eq_toFinset_card _ hDfin, ← hDdef] at h2
  -- vertex changes
  have hv : 2 * I.card + 2 * Bv.card ≤ (D.filter (vch R H f)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun d : V' × V' => d.2) (t := Sup)
      (fun d hd => Finset.mem_coe.2 (by
        rw [Set.Finite.mem_toFinset]
        exact ⟨d.1, ((hD d).1 (Finset.mem_filter.1 hd).1).symm⟩))]
    have hIS : I ⊆ Sup := fun v hv => by
      rw [Set.Finite.mem_toFinset]
      obtain ⟨w, hw, -⟩ := (hI v hv).2.1
      exact ⟨w, (hI v hv).1 w hw⟩
    calc 2 * I.card + 2 * Bv.card = ∑ v ∈ I, (2 + if v ∈ Bv then 2 else 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Finset.sum_ite_mem,
            Finset.inter_eq_right.2 hBvI, Finset.sum_const, smul_eq_mul]; ring
      _ ≤ ∑ v ∈ I, ((D.filter (vch R H f)).filter (·.2 = v)).card := by
          refine Finset.sum_le_sum fun v hvI => ?_
          obtain ⟨hall, hp, hn⟩ := hI v hvI
          by_cases hvB : v ∈ Bv
          · rw [if_pos hvB]
            exact vertex_fiber R f hall hp hn D hD 4 (Or.inr ⟨rfl, hBv v hvB⟩)
          · rw [if_neg hvB]
            exact vertex_fiber R f hall hp hn D hD 2 (Or.inl rfl)
      _ ≤ ∑ v ∈ Sup, ((D.filter (vch R H f)).filter (·.2 = v)).card :=
          Finset.sum_le_sum_of_subset_of_nonneg hIS fun _ _ _ => Nat.zero_le _
  -- face changes
  set FF := D.image (RotationSystem.FaceAux.orb fs) with hFF
  have hFc : R.faceCount H = FF.card := by
    rw [RotationSystem.DeleteAux.faceCount_eq, ← Set.ncard_coe_finset, hFF, Finset.coe_image,
      hDdef, Set.Finite.coe_toFinset]
  have hBFFF : BF ⊆ FF := fun O hO => by
    obtain ⟨d, hd, hdO, -⟩ := hBF O hO
    exact Finset.mem_image.2 ⟨d, (hD d).2 hd, hdO⟩
  have hf : 2 * FF.card + 2 * BF.card ≤ (D.filter fun d => ¬ vch R H f d).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := RotationSystem.FaceAux.orb fs) (t := FF)
      (fun d hd => Finset.mem_coe.2 (Finset.mem_image.2 ⟨d, (Finset.mem_filter.1 hd).1, rfl⟩))]
    calc 2 * FF.card + 2 * BF.card = ∑ O ∈ FF, (2 + if O ∈ BF then 2 else 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Finset.sum_ite_mem,
            Finset.inter_eq_right.2 hBFFF, Finset.sum_const, smul_eq_mul]; ring
      _ ≤ _ := by
          refine Finset.sum_le_sum fun O hO => ?_
          obtain ⟨d₀, hd₀, rfl⟩ := Finset.mem_image.1 hO
          by_cases hOB : RotationSystem.FaceAux.orb fs d₀ ∈ BF
          · rw [if_pos hOB]
            obtain ⟨d, hd, hdO, a, b, c, hab, hbc, hc, h0, ha, hb, hc'⟩ := hBF _ hOB
            exact face_fiber R hH hE f hnz D hD hd₀ 4
              (Or.inr ⟨rfl, d, (hD d).2 hd, hdO, a, b, c, hab, hbc, hc, h0, ha, hb, hc'⟩)
          · rw [if_neg hOB]
            exact face_fiber R hH hE f hnz D hD hd₀ 2 (Or.inl rfl)
  have heul := hR H hH hE hne hconn
  rw [hFc] at heul
  omega

end Fibers

end CountAux


namespace BoxAux

open SimpleGraph

variable {V' : Type}

/-- The vertices at distance at most `r` from `o`. -/
def ball (G : SimpleGraph V') (o : V') (r : ℕ) : Set V' := {v | ∃ p : G.Walk o v, p.length ≤ r}

theorem mem_ball_self (G : SimpleGraph V') (o : V') (r : ℕ) : o ∈ ball G o r :=
  ⟨Walk.nil, Nat.zero_le _⟩

theorem ball_succ (G : SimpleGraph V') (o : V') (r : ℕ) :
    ball G o (r + 1) ⊆ ball G o r ∪ ⋃ x ∈ ball G o r, G.neighborSet x := by
  rintro v ⟨p, hp⟩
  by_cases hle : p.length ≤ r
  · exact Or.inl ⟨p, hle⟩
  right
  have hlen : p.reverse.length = r + 1 := by rw [Walk.length_reverse]; omega
  cases hq : p.reverse with
  | nil => rw [hq] at hlen; simp at hlen
  | @cons _ x _ h q =>
    rw [hq, Walk.length_cons] at hlen
    exact Set.mem_biUnion (x := x) ⟨q.reverse, by rw [Walk.length_reverse]; omega⟩ h.symm

theorem ball_finite (G : SimpleGraph V') [G.LocallyFinite] (o : V') (r : ℕ) :
    (ball G o r).Finite := by
  induction r with
  | zero =>
    refine (Set.finite_singleton o).subset fun v ⟨p, hp⟩ => ?_
    have : p.length = 0 := by omega
    rw [Walk.length_eq_zero_iff] at this
    exact this.eq.symm
  | succ r ih =>
    exact (ih.union (ih.biUnion fun x _ => (G.neighborSet x).toFinite)).subset (ball_succ G o r)

theorem ball_walk (G : SimpleGraph V') {o v : V'} {r : ℕ} (hv : v ∈ ball G o r) :
    ∃ p : G.Walk o v, ∀ u ∈ p.support, u ∈ ball G o r := by
  classical
  obtain ⟨p, hp⟩ := hv
  exact ⟨p, fun u hu => ⟨p.takeUntil u hu, (p.length_takeUntil_le_length hu).trans hp⟩⟩

theorem ball_trans (G : SimpleGraph V') {o v w : V'} {r s : ℕ} (hv : v ∈ ball G o r)
    (hw : w ∈ ball G v s) : w ∈ ball G o (r + s) := by
  obtain ⟨p, hp⟩ := hv
  obtain ⟨q, hq⟩ := hw
  exact ⟨p.append q, by rw [Walk.length_append]; omega⟩

theorem mem_ball_of_walk (G : SimpleGraph V') {o v : V'} (p : G.Walk o v) :
    v ∈ ball G o p.length := ⟨p, le_rfl⟩

/-- The subgraph of `G` on a set of vertices. -/
def restr (G : SimpleGraph V') (W : Set V') : SimpleGraph V' where
  Adj x y := G.Adj x y ∧ x ∈ W ∧ y ∈ W
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩

theorem restr_le (G : SimpleGraph V') (W : Set V') : restr G W ≤ G := fun _ _ h => h.1

/-- A walk inside `W` is a walk of the subgraph on `W`. -/
theorem reach_restr {G : SimpleGraph V'} {W : Set V'} {x y : V'} (p : G.Walk x y)
    (hp : ∀ u ∈ p.support, u ∈ W) : (restr G W).Reachable x y := by
  induction p with
  | nil => rfl
  | @cons a b c h q ih =>
    have ha := hp a (by simp)
    have hb := hp b (by simp)
    have hadj : (restr G W).Adj a b := ⟨h, ha, hb⟩
    exact hadj.reachable.trans (ih fun u hu => hp u (by simp [hu]))

/-- The box `[0, n)²` of the lattice. -/
def bx (n : ℕ) : Finset (Pt 2) := Fintype.piFinset fun _ => Finset.Ico (0 : ℤ) n

/-- The box `[-m, n + m)²`. -/
def bx' (n m : ℕ) : Finset (Pt 2) := Fintype.piFinset fun _ => Finset.Ico (-(m : ℤ)) (n + m)

theorem card_bx (n : ℕ) : (bx n).card = n * n := by
  simp [bx, Fintype.card_piFinset, Int.card_Ico, sq]

theorem card_bx' (n m : ℕ) : (bx' n m).card = (n + 2 * m) * (n + 2 * m) := by
  simp only [bx', Fintype.card_piFinset, Int.card_Ico, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  have : (n : ℤ) + m - -(m : ℤ) = ((n + 2 * m : ℕ) : ℤ) := by push_cast; ring
  rw [this, Int.toNat_natCast]; ring

theorem bx_subset (n m : ℕ) : bx n ⊆ bx' n m := by
  intro z hz
  simp only [bx, bx', Fintype.mem_piFinset, Finset.mem_Ico] at hz ⊢
  intro i; constructor <;> linarith [(hz i).1, (hz i).2]

theorem ball_mono (G : SimpleGraph V') (o : V') {r r' : ℕ} (h : r ≤ r') :
    ball G o r ⊆ ball G o r' := fun _ ⟨p, hp⟩ => ⟨p, hp.trans h⟩

theorem shift_mem_ball (N : ReducedNet V') (z : Pt 2) {o v : V'} {r : ℕ}
    (hv : v ∈ ball N.graph o r) : N.shift z v ∈ ball N.graph (N.shift z o) r := by
  obtain ⟨p, hp⟩ := hv
  exact ⟨(p.map (SuperAux.shiftHom N z)).copy rfl rfl, by
    rw [Walk.length_copy, Walk.length_map]; exact hp⟩

theorem faceSucc_shift (N : ReducedNet V') (z : Pt 2) (d : V' × V') :
    N.rot.faceSucc (N.shift z d.1, N.shift z d.2) =
      (N.shift z (N.rot.faceSucc d).1, N.shift z (N.rot.faceSucc d).2) := by
  simp only [RotationSystem.faceSucc, N.shift_rot]

theorem iterate_faceSucc_shift (N : ReducedNet V') (z : Pt 2) (d : V' × V') (k : ℕ) :
    N.rot.faceSucc^[k] (N.shift z d.1, N.shift z d.2) =
      (N.shift z (N.rot.faceSucc^[k] d).1, N.shift z (N.rot.faceSucc^[k] d).2) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, faceSucc_shift, Function.iterate_succ_apply']

/-- The vertices of the face of a dart lie within its length of the dart. -/
theorem face_ball (N : ReducedNet V') {ℓ : ℕ} (hℓ : N.rot.FaceLengthLE ℓ) {ρ w : V'}
    (hρw : N.graph.Adj ρ w) (k : ℕ) : (N.rot.faceSucc^[k] (ρ, w)).2 ∈ ball N.graph ρ ℓ := by
  obtain ⟨p, hp0, hpℓ, hper⟩ := hℓ hρw
  have hk : N.rot.faceSucc^[k] (ρ, w) = N.rot.faceSucc^[k % p] (ρ, w) := by
    rw [← Function.IsPeriodicPt.iterate_mod_apply (f := N.rot.faceSucc) hper k]
  rw [hk]
  have hkp : k % p < p := Nat.mod_lt _ hp0
  have : ∀ j, (N.rot.faceSucc^[j] (ρ, w)).2 ∈ ball N.graph ρ (j + 1) := by
    intro j
    induction j with
    | zero => exact ⟨Walk.cons hρw Walk.nil, by simp⟩
    | succ j ih =>
      obtain ⟨q, hq⟩ := ih
      have hadj : N.graph.Adj (N.rot.faceSucc^[j] (ρ, w)).2 (N.rot.faceSucc^[j + 1] (ρ, w)).2 := by
        rw [Function.iterate_succ_apply']
        have := OnCoreAux.iterate_faceSucc_adj N.rot (e := (ρ, w)) hρw j
        exact N.rot.succ_adj this.symm
      exact ⟨q.concat hadj, by rw [Walk.length_concat]; omega⟩
  exact ball_mono _ _ (by omega) (this (k % p))

open Classical in
/-- **The box subgraphs**: for each `n > 0`, a finite connected subgraph containing the stars
and the faces of the translates `τ_z ρ` (`z ∈ [0, n)²`, `ρ` a representative), whose vertices are
translates `τ_z ρ` with `z ∈ [-m, n + m)²`. -/
theorem box_graph (N : ReducedNet V') : ∃ m : ℕ, ∀ n : ℕ, 0 < n → ∃ H : SimpleGraph V',
    H ≤ N.graph ∧ H.edgeSet.Finite ∧ (RotationSystem.support' H).Nonempty ∧
    (∀ u ∈ RotationSystem.support' H, ∀ v ∈ RotationSystem.support' H, H.Reachable u v) ∧
    (∀ z ∈ bx n, ∀ ρ ∈ N.representatives, ∀ w, N.graph.Adj (N.shift z ρ) w →
      H.Adj (N.shift z ρ) w) ∧
    (∀ z ∈ bx n, ∀ ρ ∈ N.representatives, ∀ w, N.graph.Adj ρ w → ∀ k y,
      N.graph.Adj (N.rot.faceSucc^[k] (N.shift z ρ, N.shift z w)).2 y →
      H.Adj (N.rot.faceSucc^[k] (N.shift z ρ, N.shift z w)).2 y) ∧
    RotationSystem.support' H ⊆
      (fun p : Pt 2 × V' => N.shift p.1 p.2) '' ↑(bx' n m ×ˢ N.representatives) := by
  haveI := N.infinite
  obtain ⟨o₀⟩ : Nonempty V' := inferInstance
  obtain ⟨o, ho, -⟩ := N.covers o₀
  obtain ⟨ℓ, hℓ⟩ := N.faceLength
  have hwalk : ∀ x y : V', ∃ _ : N.graph.Walk x y, True := fun x y =>
    ⟨(N.connected.preconnected x y).some, trivial⟩
  choose Wk _ using hwalk
  set r := ∑ ρ ∈ N.representatives, (Wk o ρ).length +
    (Wk o (N.shift (Pi.single 0 1) o)).length + (Wk o (N.shift (Pi.single 1 1) o)).length +
      ℓ + 2 with hr
  have hballS := BoxAux.ball_finite N.graph o r
  set S₀ := hballS.toFinset with hS₀
  have hS₀mem : ∀ v, v ∈ S₀ ↔ v ∈ ball N.graph o r := fun v => by rw [hS₀, Set.Finite.mem_toFinset]
  have hlenρ : ∀ ρ ∈ N.representatives, (Wk o ρ).length + ℓ + 1 ≤ r := by
    intro ρ hρ
    have := Finset.single_le_sum (f := fun ρ => (Wk o ρ).length) (fun _ _ => Nat.zero_le _) hρ
    omega
  have he0 : N.shift (Pi.single 0 1) o ∈ S₀ := by
    rw [hS₀mem]
    exact ball_mono _ _ (by omega) (mem_ball_of_walk _ (Wk o (N.shift (Pi.single 0 1) o)))
  have he1 : N.shift (Pi.single 1 1) o ∈ S₀ := by
    rw [hS₀mem]
    exact ball_mono _ _ (by omega) (mem_ball_of_walk _ (Wk o (N.shift (Pi.single 1 1) o)))
  choose ρs hρs zs hzs using N.covers
  set m := ∑ s ∈ S₀, ((zs s 0).natAbs + (zs s 1).natAbs) with hm
  refine ⟨m, fun n hn => ?_⟩
  set Wn := (bx n).biUnion (fun z => S₀.image (N.shift z)) with hWn
  have hmemW : ∀ z ∈ bx n, ∀ v ∈ ball N.graph o r, N.shift z v ∈ Wn := fun z hz v hv =>
    Finset.mem_biUnion.2 ⟨z, hz, Finset.mem_image.2 ⟨v, (hS₀mem v).2 hv, rfl⟩⟩
  have h0 : (0 : Pt 2) ∈ bx n := by
    simp only [bx, Fintype.mem_piFinset, Finset.mem_Ico]; intro i; simp; exact_mod_cast hn
  have hmembx : ∀ z, z ∈ bx n ↔ ∀ i, 0 ≤ z i ∧ z i < n := fun z => by
    simp only [bx, Fintype.mem_piFinset, Finset.mem_Ico]
  have hlocal : ∀ z ∈ bx n, ∀ v ∈ ball N.graph o r,
      (restr N.graph ↑Wn).Reachable (N.shift z o) (N.shift z v) := by
    intro z hz v hv
    obtain ⟨p, hp⟩ := BoxAux.ball_walk N.graph hv
    refine reach_restr ((p.map (SuperAux.shiftHom N z)).copy rfl rfl) fun u hu => ?_
    rw [Walk.support_copy, Walk.support_map, List.mem_map] at hu
    obtain ⟨u', hu', rfl⟩ := hu
    exact Finset.mem_coe.2 (hmemW z hz u' (hp u' hu'))
  have hcenter : ∀ k : ℕ, ∀ z ∈ bx n, (z 0).toNat + (z 1).toNat = k →
      (restr N.graph ↑Wn).Reachable o (N.shift z o) := by
    intro k
    induction k with
    | zero =>
      intro z hz hk
      have h0 := (hmembx z).1 hz 0
      have h1 := (hmembx z).1 hz 1
      have : z = 0 := by ext i; fin_cases i <;> simp <;> omega
      rw [this, N.shift_zero]
    | succ k ih =>
      intro z hz hk
      have h0 := (hmembx z).1 hz 0
      have h1 := (hmembx z).1 hz 1
      by_cases hz0 : 0 < z 0
      · set z' := z - Pi.single 0 1 with hz'
        have hz'b : z' ∈ bx n := (hmembx z').2 fun i => by
          fin_cases i <;> simp [hz'] <;> omega
        have hk' : (z' 0).toNat + (z' 1).toNat = k := by simp [hz']; omega
        have e : N.shift z o = N.shift z' (N.shift (Pi.single 0 1) o) := by
          rw [← N.shift_add]; congr 1; simp [hz']
        rw [e]
        exact (ih z' hz'b hk').trans (hlocal z' hz'b _ ((hS₀mem _).1 he0))
      · have hz1 : 0 < z 1 := by omega
        set z' := z - Pi.single 1 1 with hz'
        have hz'b : z' ∈ bx n := (hmembx z').2 fun i => by
          fin_cases i <;> simp [hz'] <;> omega
        have hk' : (z' 0).toNat + (z' 1).toNat = k := by simp [hz']; omega
        have e : N.shift z o = N.shift z' (N.shift (Pi.single 1 1) o) := by
          rw [← N.shift_add]; congr 1; simp [hz']
        rw [e]
        exact (ih z' hz'b hk').trans (hlocal z' hz'b _ ((hS₀mem _).1 he1))
  have hWdecomp : ∀ u ∈ Wn, ∃ z ∈ bx n, ∃ s ∈ ball N.graph o r, N.shift z s = u := by
    intro u hu
    obtain ⟨z, hz, hzs⟩ := Finset.mem_biUnion.1 hu
    obtain ⟨s, hsS, rfl⟩ := Finset.mem_image.1 hzs
    exact ⟨z, hz, s, (hS₀mem s).1 hsS, rfl⟩
  have hρball : ∀ ρ ∈ N.representatives, ∀ j, ℓ + 1 ≥ j →
      ∀ v ∈ ball N.graph ρ j, v ∈ ball N.graph o r := fun ρ hρ j hj v hv =>
    ball_mono _ _ (by have := hlenρ ρ hρ; omega) (ball_trans _ (mem_ball_of_walk _ (Wk o ρ)) hv)
  have hback : ∀ z : Pt 2, ∀ w : V', N.shift z (N.shift (-z) w) = w := fun z w => by
    rw [← N.shift_add, add_neg_cancel, N.shift_zero]
  have hnb : ∀ z : Pt 2, ∀ x w : V', N.graph.Adj (N.shift z x) w → N.graph.Adj x (N.shift (-z) w) :=
    fun z x w h => by rw [← N.shift_adj z, hback]; exact h
  refine ⟨restr N.graph ↑Wn, restr_le _ _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ((Wn ×ˢ Wn).image (fun p : V' × V' => s(p.1, p.2))).finite_toSet.subset fun e he => ?_
    induction e using Sym2.ind with
    | _ x y =>
      obtain ⟨-, hx, hy⟩ := he
      exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨(x, y), Finset.mem_product.2 ⟨hx, hy⟩, rfl⟩)
  · obtain ⟨y, hy⟩ := exists_ne o
    obtain ⟨p⟩ := N.connected.preconnected o y
    cases p with
    | nil => exact absurd rfl hy
    | @cons _ y' _ h _ =>
      refine ⟨o, y', h, ?_, ?_⟩
      · have := hmemW 0 h0 o (mem_ball_self _ _ _); rwa [N.shift_zero] at this
      · have := hmemW 0 h0 y' (ball_mono _ _ (by rw [Walk.length_cons, Walk.length_nil]; omega)
          (mem_ball_of_walk _ (Walk.cons h Walk.nil)))
        rwa [N.shift_zero] at this
  · have key : ∀ u ∈ RotationSystem.support' (restr N.graph ↑Wn),
        (restr N.graph ↑Wn).Reachable o u := by
      rintro u ⟨u', hu⟩
      obtain ⟨z, hz, s, hs, rfl⟩ := hWdecomp u hu.2.1
      exact (hcenter _ z hz rfl).trans (hlocal z hz s hs)
    exact fun u hu v hv => (key u hu).symm.trans (key v hv)
  · intro z hz ρ hρ w hw
    refine ⟨hw, hmemW z hz ρ (hρball ρ hρ 0 (by omega) ρ (mem_ball_self _ _ _)), ?_⟩
    rw [← hback z w]
    exact hmemW z hz _ (hρball ρ hρ 1 (by omega) _
      (mem_ball_of_walk _ (Walk.cons (hnb z ρ w hw) Walk.nil)))
  · intro z hz ρ hρ w hw k y hy
    rw [iterate_faceSucc_shift N z (ρ, w) k] at hy ⊢
    have hu := face_ball N hℓ hw k
    refine ⟨hy, hmemW z hz _ (hρball ρ hρ ℓ (by omega) _ hu), ?_⟩
    rw [← hback z y]
    exact hmemW z hz _ (hρball ρ hρ (ℓ + 1) le_rfl _
      (ball_trans _ hu (mem_ball_of_walk _ (Walk.cons (hnb z _ y hy) Walk.nil))))
  · rintro u ⟨u', hu⟩
    obtain ⟨z, hz, s, hs, rfl⟩ := hWdecomp u hu.2.1
    have hsS : s ∈ S₀ := (hS₀mem s).2 hs
    refine ⟨(z + zs s, ρs s), Finset.mem_coe.2 (Finset.mem_product.2 ⟨?_, hρs s⟩), ?_⟩
    · have hle : (zs s 0).natAbs + (zs s 1).natAbs ≤ m :=
        Finset.single_le_sum (f := fun s => (zs s 0).natAbs + (zs s 1).natAbs)
          (fun _ _ => Nat.zero_le _) hsS
      simp only [bx', Fintype.mem_piFinset, Finset.mem_Ico, Pi.add_apply]
      intro i
      have hzi := (hmembx z).1 hz i
      have hi : |zs s i| ≤ m := by
        fin_cases i
        · rw [Int.abs_eq_natAbs]; exact_mod_cast (by omega : (zs s 0).natAbs ≤ m)
        · rw [Int.abs_eq_natAbs]; exact_mod_cast (by omega : (zs s 1).natAbs ≤ m)
      constructor <;> linarith [(abs_le.1 hi).1, (abs_le.1 hi).2]
    · show N.shift (z + zs s) (ρs s) = N.shift z s
      rw [N.shift_add, hzs s]

end BoxAux

namespace ProbAux

open SimpleGraph

variable {V' : Type}

/-- No zero increment. -/
def NZ (N : ReducedNet V') (g : V' → V' → ℝ) : Prop := ∀ x y, N.graph.Adj x y → g x y ≠ 0

/-- `VertexAlt4` for a field of increments. -/
def VA (N : ReducedNet V') (g : V' → V' → ℝ) (v : V') : Prop :=
  ∃ w, N.graph.Adj v w ∧ ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ c < N.graph.degree v ∧
    0 < g v w ∧ g v ((N.rot.succ v)^[a] w) < 0 ∧ 0 < g v ((N.rot.succ v)^[b] w) ∧
    g v ((N.rot.succ v)^[c] w) < 0

/-- `FaceAlt4` for a field of increments. -/
def FA (N : ReducedNet V') (g : V' → V' → ℝ) (d : V' × V') : Prop :=
  ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ c < Function.minimalPeriod N.rot.faceSucc d ∧
    0 < g d.1 d.2 ∧ g (N.rot.faceSucc^[a] d).1 (N.rot.faceSucc^[a] d).2 < 0 ∧
    0 < g (N.rot.faceSucc^[b] d).1 (N.rot.faceSucc^[b] d).2 ∧
    g (N.rot.faceSucc^[c] d).1 (N.rot.faceSucc^[c] d).2 < 0

theorem va_iff (N : ReducedNet V') (f : V' → ℝ) (v : V') :
    VertexAlt4 N f v ↔ VA N (fun x y => f y - f x) v := Iff.rfl

theorem fa_iff (N : ReducedNet V') (f : V' → ℝ) (d : V' × V') :
    FaceAlt4 N f d ↔ FA N (fun x y => f y - f x) d := by
  simp only [FaceAlt4, FA, faceIncr, Function.iterate_zero, id]

/-- The translate of a field of increments. -/
def tr (N : ReducedNet V') (z : Pt 2) (g : V' → V' → ℝ) : V' → V' → ℝ :=
  fun x y => g (N.shift z x) (N.shift z y)

theorem shift_back (N : ReducedNet V') (z : Pt 2) (w : V') : N.shift z (N.shift (-z) w) = w := by
  rw [← N.shift_add, add_neg_cancel, N.shift_zero]

theorem iterate_succ_shift (N : ReducedNet V') (z : Pt 2) (v w : V') (k : ℕ) :
    (N.rot.succ (N.shift z v))^[k] (N.shift z w) = N.shift z ((N.rot.succ v)^[k] w) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, N.shift_rot, Function.iterate_succ_apply']

theorem degree_shift (N : ReducedNet V') (z : Pt 2) (v : V') :
    N.graph.degree (N.shift z v) = N.graph.degree v := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  have : N.graph.neighborFinset (N.shift z v) = (N.graph.neighborFinset v).image (N.shift z) := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_image]
    constructor
    · intro h
      refine ⟨N.shift (-z) w, ?_, shift_back N z w⟩
      rw [← N.shift_adj z, shift_back]; exact h
    · rintro ⟨w', hw', rfl⟩; exact (N.shift_adj z v w').2 hw'
  rw [this, Finset.card_image_of_injective]
  intro a b h
  have := congrArg (N.shift (-z)) h
  rwa [← N.shift_add, ← N.shift_add, neg_add_cancel, N.shift_zero, N.shift_zero] at this

theorem minimalPeriod_shift (N : ReducedNet V') (z : Pt 2) (d : V' × V') :
    Function.minimalPeriod N.rot.faceSucc (N.shift z d.1, N.shift z d.2) =
      Function.minimalPeriod N.rot.faceSucc d := by
  have hinj : ∀ e e' : V' × V', (N.shift z e.1, N.shift z e.2) = (N.shift z e'.1, N.shift z e'.2) →
      e = e' := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    simp only [Prod.mk.injEq] at h
    have h1 := congrArg (N.shift (-z)) h.1
    have h2 := congrArg (N.shift (-z)) h.2
    simp only [← N.shift_add, neg_add_cancel, N.shift_zero] at h1 h2
    rw [h1, h2]
  refine Function.minimalPeriod_eq_minimalPeriod_iff.2 fun n => ?_
  simp only [Function.IsPeriodicPt, Function.IsFixedPt]
  rw [BoxAux.iterate_faceSucc_shift N z d n]
  exact ⟨hinj _ _, fun h => by rw [h]⟩

theorem va_tr (N : ReducedNet V') (z : Pt 2) (g : V' → V' → ℝ) (v : V') :
    VA N (tr N z g) v ↔ VA N g (N.shift z v) := by
  simp only [VA, tr]
  constructor
  · rintro ⟨w, hw, a, b, c, h0, hab, hbc, hc, h1, h2, h3, h4⟩
    refine ⟨N.shift z w, (N.shift_adj z v w).2 hw, a, b, c, h0, hab, hbc,
      by rwa [degree_shift], ?_⟩
    simp only [iterate_succ_shift]; exact ⟨h1, h2, h3, h4⟩
  · rintro ⟨w, hw, a, b, c, h0, hab, hbc, hc, h1, h2, h3, h4⟩
    have hw' : N.graph.Adj v (N.shift (-z) w) := by rw [← N.shift_adj z, shift_back]; exact hw
    refine ⟨N.shift (-z) w, hw', a, b, c, h0, hab, hbc, by rwa [degree_shift] at hc, ?_⟩
    simp only [← iterate_succ_shift, shift_back]; exact ⟨h1, h2, h3, h4⟩

theorem fa_tr (N : ReducedNet V') (z : Pt 2) (g : V' → V' → ℝ) (d : V' × V') :
    FA N (tr N z g) d ↔ FA N g (N.shift z d.1, N.shift z d.2) := by
  simp only [FA, tr, minimalPeriod_shift, BoxAux.iterate_faceSucc_shift]

theorem nz_tr (N : ReducedNet V') (z : Pt 2) (g : V' → V' → ℝ) : NZ N (tr N z g) ↔ NZ N g := by
  simp only [NZ, tr]
  constructor
  · intro h x y hxy
    have := h (N.shift (-z) x) (N.shift (-z) y) (by
      rw [← N.shift_adj z, shift_back, shift_back]; exact hxy)
    rwa [shift_back, shift_back] at this
  · intro h x y hxy
    exact h _ _ ((N.shift_adj z x y).2 hxy)

theorem meas_eval (x y : V') : Measurable fun g : V' → V' → ℝ => g x y :=
  (measurable_pi_apply y).comp (measurable_pi_apply x)

theorem meas_NZ (N : ReducedNet V') : MeasurableSet {g : V' → V' → ℝ | NZ N g} := by
  haveI := OnCoreAux.countable_reduced N
  have : {g : V' → V' → ℝ | NZ N g} = ⋂ x, ⋂ y, {g | N.graph.Adj x y → g x y ≠ 0} := by
    ext g; simp [NZ]
  rw [this]
  refine MeasurableSet.iInter fun x => MeasurableSet.iInter fun y => ?_
  by_cases h : N.graph.Adj x y
  · simp only [h, true_implies]
    exact (measurableSet_singleton (0 : ℝ)).compl.preimage (meas_eval x y)
  · simp [h]

theorem meas_VA (N : ReducedNet V') (v : V') : MeasurableSet {g : V' → V' → ℝ | VA N g v} := by
  haveI := OnCoreAux.countable_reduced N
  have : {g : V' → V' → ℝ | VA N g v} = ⋃ w, ⋃ a : ℕ, ⋃ b : ℕ, ⋃ c : ℕ,
      {g | (N.graph.Adj v w ∧ 0 < a ∧ a < b ∧ b < c ∧ c < N.graph.degree v) ∧
        (0 < g v w ∧ g v ((N.rot.succ v)^[a] w) < 0 ∧ 0 < g v ((N.rot.succ v)^[b] w) ∧
          g v ((N.rot.succ v)^[c] w) < 0)} := by
    ext g; simp only [VA, Set.mem_setOf_eq, Set.mem_iUnion]; tauto
  rw [this]
  refine MeasurableSet.iUnion fun w => MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun b =>
    MeasurableSet.iUnion fun c => ?_
  by_cases h : N.graph.Adj v w ∧ 0 < a ∧ a < b ∧ b < c ∧ c < N.graph.degree v
  · simp only [h, true_and]
    refine (measurableSet_lt measurable_const (meas_eval _ _)).inter
      ((measurableSet_lt (meas_eval _ _) measurable_const).inter
        ((measurableSet_lt measurable_const (meas_eval _ _)).inter
          (measurableSet_lt (meas_eval _ _) measurable_const)))
  · simp [h]

theorem meas_FA (N : ReducedNet V') (d : V' × V') : MeasurableSet {g : V' → V' → ℝ | FA N g d} := by
  have : {g : V' → V' → ℝ | FA N g d} = ⋃ a : ℕ, ⋃ b : ℕ, ⋃ c : ℕ,
      {g | (0 < a ∧ a < b ∧ b < c ∧ c < Function.minimalPeriod N.rot.faceSucc d) ∧
        (0 < g d.1 d.2 ∧ g (N.rot.faceSucc^[a] d).1 (N.rot.faceSucc^[a] d).2 < 0 ∧
          0 < g (N.rot.faceSucc^[b] d).1 (N.rot.faceSucc^[b] d).2 ∧
          g (N.rot.faceSucc^[c] d).1 (N.rot.faceSucc^[c] d).2 < 0)} := by
    ext g; simp only [FA, Set.mem_setOf_eq, Set.mem_iUnion]; tauto
  rw [this]
  refine MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun b => MeasurableSet.iUnion fun c => ?_
  by_cases h : 0 < a ∧ a < b ∧ b < c ∧ c < Function.minimalPeriod N.rot.faceSucc d
  · simp only [h, true_and]
    refine (measurableSet_lt measurable_const (meas_eval _ _)).inter
      ((measurableSet_lt (meas_eval _ _) measurable_const).inter
        ((measurableSet_lt measurable_const (meas_eval _ _)).inter
          (measurableSet_lt (meas_eval _ _) measurable_const)))
  · simp [h]

/-- **Stationarity of the increments**: the events of the translated increments have the same
probability. -/
theorem prob_tr (N : ReducedNet V') {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (c : Ω → V' → V' → ℝ) (hcm : ∀ x y, Measurable fun ω => c ω x y)
    (f : Ω → V' → ℝ) (hfm : ∀ x, Measurable fun ω => f ω x)
    (hjoint : ∀ z : Pt 2, P.map (fun ω => (N.shiftCond z (c ω),
        fun x y => f ω (N.shift z y) - f ω (N.shift z x))) =
      P.map (fun ω => (c ω, fun x y => f ω y - f ω x)))
    (z : Pt 2) {S : Set (V' → V' → ℝ)} (hS : MeasurableSet S) :
    P {ω | tr N z (fun x y => f ω y - f ω x) ∈ S} = P {ω | (fun x y => f ω y - f ω x) ∈ S} := by
  have hm1 : Measurable fun ω => (N.shiftCond z (c ω),
      fun x y => f ω (N.shift z y) - f ω (N.shift z x)) := by
    refine Measurable.prodMk ?_ ?_
    · exact measurable_pi_iff.2 fun x => measurable_pi_iff.2 fun y => hcm _ _
    · exact measurable_pi_iff.2 fun x => measurable_pi_iff.2 fun y => (hfm _).sub (hfm _)
  have hm2 : Measurable fun ω => (c ω, fun x y => f ω y - f ω x) := by
    refine Measurable.prodMk ?_ ?_
    · exact measurable_pi_iff.2 fun x => measurable_pi_iff.2 fun y => hcm _ _
    · exact measurable_pi_iff.2 fun x => measurable_pi_iff.2 fun y => (hfm _).sub (hfm _)
  have hS' : MeasurableSet (Set.univ ×ˢ S : Set ((V' → V' → ℝ) × (V' → V' → ℝ))) :=
    MeasurableSet.univ.prod hS
  have := congrArg (fun μ => μ (Set.univ ×ˢ S)) (hjoint z)
  simp only [Measure.map_apply hm1 hS', Measure.map_apply hm2 hS'] at this
  simp only [Set.preimage, Set.mem_prod, Set.mem_univ, true_and] at this
  exact this

theorem shift_inj_left (N : ReducedNet V') {z z' : Pt 2} {x : V'} (h : N.shift z x = N.shift z' x) :
    z = z' := by
  have := congrArg N.pos h
  rw [N.pos_shift, N.pos_shift, add_right_inj] at this
  have h2 := N.period.injective this
  ext i
  have := congrFun h2 i
  exact_mod_cast this

open Classical in
/-- The fibers of `(z, x) ↦ τ_z x` over a set of `k` vertices `x` have at most `k` elements. -/
theorem fiber_shift (N : ReducedNet V') (A : Finset (Pt 2 × V')) (B : Finset V')
    (hA : ∀ p ∈ A, p.2 ∈ B) :
    A.card ≤ B.card * (A.image fun p : Pt 2 × V' => N.shift p.1 p.2).card := by
  classical
  refine Finset.card_le_mul_card_image _ _ fun v _ => ?_
  refine (Finset.card_le_card_of_injOn (fun p => p.2) (fun p hp => hA p (Finset.mem_filter.1 hp).1)
    ?_)
  intro p hp q hq hpq
  have hp' := (Finset.mem_filter.1 hp).2
  have hq' := (Finset.mem_filter.1 hq).2
  simp only at hpq
  have h1 : p.1 = q.1 := shift_inj_left N (x := p.2) (by rw [hp', hpq, hq'])
  exact Prod.ext h1 hpq

/-- Along a face all of whose vertices have all their neighbours in `H`, the face successor of `H`
is that of `N`. -/
theorem fs_eq_faceSucc (N : ReducedNet V') {H : SimpleGraph V'} {d : V' × V'}
    (hd : N.graph.Adj d.1 d.2)
    (h : ∀ k y, N.graph.Adj (N.rot.faceSucc^[k] d).2 y → H.Adj (N.rot.faceSucc^[k] d).2 y) :
    ∀ k, (RotationSystem.DeleteAux.fs N.rot H)^[k] d = N.rot.faceSucc^[k] d := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    have he := OnCoreAux.iterate_faceSucc_adj N.rot (e := d) hd k
    simp only [RotationSystem.DeleteAux.fs, RotationSystem.faceSucc]
    rw [FaceK33Aux.restrict1 N.rot (h k _ (N.rot.succ_adj he.symm))]

theorem minimalPeriod_fs (N : ReducedNet V') {H : SimpleGraph V'} {d : V' × V'}
    (h : ∀ k, (RotationSystem.DeleteAux.fs N.rot H)^[k] d = N.rot.faceSucc^[k] d) :
    Function.minimalPeriod (RotationSystem.DeleteAux.fs N.rot H) d =
      Function.minimalPeriod N.rot.faceSucc d :=
  Function.minimalPeriod_eq_minimalPeriod_iff.2 fun n => by
    simp only [Function.IsPeriodicPt, Function.IsFixedPt, h]

/-- At a vertex of a harmonic function without zero increments, both signs occur. -/
theorem both_signs_at (N : ReducedNet V') {c : V' → V' → ℝ} (hc : PosCond N.graph c)
    {f : V' → ℝ} (hf : GraphHarmonic N.graph c f) (hnz : NZ N fun x y => f y - f x) (v : V') :
    (∃ w, N.graph.Adj v w ∧ 0 < f w - f v) ∧ (∃ w, N.graph.Adj v w ∧ f w - f v < 0) := by
  haveI := N.infinite
  obtain ⟨y, hy⟩ := exists_ne v
  obtain ⟨p⟩ := N.connected.preconnected v y
  cases p with
  | nil => exact absurd rfl hy
  | @cons _ w _ hw _ =>
    have hU : GraphHarmonic N.graph c (fun x => f x - f v) := by
      intro x
      have := hf x
      simpa only [sub_sub_sub_cancel_right] using this
    exact OnCoreAux.both_signs N.graph c hc (fun x => f x - f v) hU (by simp) hw (hnz v w hw)

open Classical in
/-- The darts at the representatives. -/
def dartsRep (N : ReducedNet V') : Finset (V' × V') :=
  N.representatives.biUnion fun ρ => (N.graph.neighborFinset ρ).image fun w => (ρ, w)

theorem mem_dartsRep (N : ReducedNet V') {d : V' × V'} :
    d ∈ dartsRep N ↔ d.1 ∈ N.representatives ∧ N.graph.Adj d.1 d.2 := by
  classical
  obtain ⟨a, b⟩ := d
  simp only [dartsRep, Finset.mem_biUnion, Finset.mem_image, SimpleGraph.mem_neighborFinset,
    Prod.mk.injEq]
  constructor
  · rintro ⟨ρ, hρ, w, hw, rfl, rfl⟩; exact ⟨hρ, hw⟩
  · rintro ⟨hρ, hw⟩; exact ⟨a, hρ, b, hw, rfl, rfl⟩

open Classical in
/-- **The count for one realization**: the alternations at the translates of the representatives
and of their darts over `[0, n)²` are `O((n + 2m)² - n²)`. -/
theorem omega_bound (N : ReducedNet V') : ∃ m ℓ : ℕ, ∀ n, 0 < n → ∀ (c : V' → V' → ℝ)
    (f : V' → ℝ), PosCond N.graph c → GraphHarmonic N.graph c f → NZ N (fun x y => f y - f x) →
    ((BoxAux.bx n ×ˢ N.representatives).filter fun p =>
        VA N (fun x y => f y - f x) (N.shift p.1 p.2)).card ≤
      N.representatives.card * (((n + 2 * m) * (n + 2 * m) - n * n) * N.representatives.card) ∧
    ((BoxAux.bx n ×ˢ dartsRep N).filter fun p =>
        FA N (fun x y => f y - f x) (N.shift p.1 p.2.1, N.shift p.1 p.2.2)).card ≤
      (ℓ * (dartsRep N).card) * (((n + 2 * m) * (n + 2 * m) - n * n) * N.representatives.card) := by
  obtain ⟨m, hm⟩ := BoxAux.box_graph N
  obtain ⟨ℓ, hℓ⟩ := N.faceLength
  refine ⟨m, ℓ, fun n hn c f hc hf hnz => ?_⟩
  obtain ⟨H, hH, hE, hne, hconn, hint, hface, hsupp⟩ := hm n hn
  set g : V' → V' → ℝ := fun x y => f y - f x with hg
  set sp : Pt 2 × V' → V' := fun p => N.shift p.1 p.2 with hsp
  set I := (BoxAux.bx n ×ˢ N.representatives).image sp with hIdef
  set BV := (BoxAux.bx n ×ˢ N.representatives).filter fun p => VA N g (sp p) with hBVdef
  set Bv := BV.image sp with hBvdef
  set sd : Pt 2 × (V' × V') → V' × V' := fun p => (N.shift p.1 p.2.1, N.shift p.1 p.2.2) with hsd
  set BFc := (BoxAux.bx n ×ˢ dartsRep N).filter fun p => FA N g (sd p) with hBFcdef
  set fs := RotationSystem.DeleteAux.fs N.rot H with hfsdef
  set BF := BFc.image fun p => RotationSystem.FaceAux.orb fs (sd p) with hBFdef
  have hnz' : ∀ x y, H.Adj x y → f x ≠ f y := fun x y h hxy =>
    hnz x y (hH h) (by simp only [hg, hxy, sub_self])
  have hI : ∀ v ∈ I, (∀ w, N.graph.Adj v w → H.Adj v w) ∧ (∃ w, N.graph.Adj v w ∧ 0 < f w - f v) ∧
      (∃ w, N.graph.Adj v w ∧ f w - f v < 0) := by
    intro v hv
    obtain ⟨⟨z, ρ⟩, hp, rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨hz, hρ⟩ := Finset.mem_product.1 hp
    exact ⟨fun w hw => hint z hz ρ hρ w hw, both_signs_at N hc hf hnz _⟩
  have hBvI : Bv ⊆ I := Finset.image_subset_image (Finset.filter_subset _ _)
  have hBv : ∀ v ∈ Bv, ∃ w, N.graph.Adj v w ∧ ∃ a b c : ℕ, a < b ∧ b < c ∧
      c < N.graph.degree v ∧ 0 < f w - f v ∧ f ((N.rot.succ v)^[a] w) - f v < 0 ∧
      0 < f ((N.rot.succ v)^[b] w) - f v ∧ f ((N.rot.succ v)^[c] w) - f v < 0 := by
    intro v hv
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨w, hw, a, b, c, -, hab, hbc, hc, h1, h2, h3, h4⟩ := (Finset.mem_filter.1 hp).2
    exact ⟨w, hw, a, b, c, hab, hbc, hc, h1, h2, h3, h4⟩
  have hfsp : ∀ p ∈ BFc, N.graph.Adj (sd p).1 (sd p).2 ∧ ∀ k, fs^[k] (sd p) = N.rot.faceSucc^[k] (sd p) := by
    intro p hp
    obtain ⟨hz, hd⟩ := Finset.mem_product.1 (Finset.mem_filter.1 hp).1
    rw [mem_dartsRep] at hd
    have hadj : N.graph.Adj (sd p).1 (sd p).2 := (N.shift_adj _ _ _).2 hd.2
    exact ⟨hadj, fs_eq_faceSucc N hadj (hface p.1 hz p.2.1 hd.1 p.2.2 hd.2)⟩
  have hBF : ∀ O ∈ BF, ∃ d ∈ RotationSystem.FaceAux.darts H, RotationSystem.FaceAux.orb fs d = O ∧
      ∃ a b c : ℕ, a < b ∧ b < c ∧ c < Function.minimalPeriod fs d ∧ 0 < f d.2 - f d.1 ∧
      f (fs^[a] d).2 - f (fs^[a] d).1 < 0 ∧ 0 < f (fs^[b] d).2 - f (fs^[b] d).1 ∧
      f (fs^[c] d).2 - f (fs^[c] d).1 < 0 := by
    intro O hO
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hO
    obtain ⟨hadj, hfs⟩ := hfsp p hp
    obtain ⟨hz, hd⟩ := Finset.mem_product.1 (Finset.mem_filter.1 hp).1
    rw [mem_dartsRep] at hd
    obtain ⟨a, b, c, -, hab, hbc, hc, h1, h2, h3, h4⟩ := (Finset.mem_filter.1 hp).2
    refine ⟨sd p, hint p.1 hz p.2.1 hd.1 _ hadj, rfl, a, b, c, hab, hbc,
      by rw [minimalPeriod_fs N hfs]; exact hc, h1, ?_, ?_, ?_⟩
    · rw [hfs]; exact h2
    · rw [hfs]; exact h3
    · rw [hfs]; exact h4
  have hcount := CountAux.count_bad N.rot N.genus0 hH hE hne hconn f hnz' I hI Bv hBvI hBv BF hBF
  -- the number of vertices of the box graph
  have hsub : BoxAux.bx' n m ×ˢ N.representatives = (BoxAux.bx n ×ˢ N.representatives) ∪
      ((BoxAux.bx' n m \ BoxAux.bx n) ×ˢ N.representatives) := by
    rw [← Finset.union_product, Finset.union_sdiff_of_subset (BoxAux.bx_subset n m)]
  have hV : (RotationSystem.support' H).ncard ≤
      I.card + (BoxAux.bx' n m \ BoxAux.bx n).card * N.representatives.card := by
    calc (RotationSystem.support' H).ncard
        ≤ ((BoxAux.bx' n m ×ˢ N.representatives).image sp).card := by
          rw [← Set.ncard_coe_finset]
          refine Set.ncard_le_ncard ?_ (Finset.finite_toSet _)
          rw [Finset.coe_image]; exact hsupp
      _ ≤ I.card + (((BoxAux.bx' n m \ BoxAux.bx n) ×ˢ N.representatives).image sp).card := by
          rw [hsub, Finset.image_union]; exact Finset.card_union_le _ _
      _ ≤ _ := by
          rw [← Finset.card_product]; exact Nat.add_le_add_left Finset.card_image_le _
  have hbx : (BoxAux.bx' n m \ BoxAux.bx n).card = (n + 2 * m) * (n + 2 * m) - n * n := by
    rw [Finset.card_sdiff_of_subset (BoxAux.bx_subset n m), BoxAux.card_bx', BoxAux.card_bx]
  rw [hbx] at hV
  have h1 : BV.card ≤ N.representatives.card * Bv.card :=
    fiber_shift N BV N.representatives fun p hp =>
      (Finset.mem_product.1 (Finset.mem_filter.1 hp).1).2
  have h2 : BFc.card ≤ (ℓ * (dartsRep N).card) * BF.card := by
    refine Finset.card_le_mul_card_image _ _ fun O hO => ?_
    obtain ⟨p₀, hp₀, rfl⟩ := Finset.mem_image.1 hO
    obtain ⟨hadj₀, hfs₀⟩ := hfsp p₀ hp₀
    obtain ⟨q, hq0, hqℓ, hqper⟩ := hℓ hadj₀
    set Ofst := (Finset.range ℓ).image fun k => (fs^[k] (sd p₀)).1
    refine le_trans (Finset.card_le_card_of_injOn (fun p => ((sd p).1, p.2))
      (t := Ofst ×ˢ dartsRep N) ?_ ?_) ?_
    · intro p hp
      obtain ⟨hpB, hpO⟩ := Finset.mem_filter.1 hp
      refine Finset.mem_coe.2 (Finset.mem_product.2 ⟨?_, (Finset.mem_product.1
        (Finset.mem_filter.1 hpB).1).2⟩)
      have hmem : sd p ∈ RotationSystem.FaceAux.orb fs (sd p₀) := by
        rw [← hpO]; exact RotationSystem.FaceAux.mem_orb_self _ _
      obtain ⟨k, hk⟩ := hmem
      refine Finset.mem_image.2 ⟨k % q, Finset.mem_range.2 (lt_of_lt_of_le (Nat.mod_lt _ hq0) hqℓ),
        ?_⟩
      show (fs^[k % q] (sd p₀)).1 = (sd p).1
      rw [hfs₀, ← hk, hfs₀, Function.IsPeriodicPt.iterate_mod_apply hqper]
    · intro p hp p' hp' hpp
      simp only [Prod.mk.injEq] at hpp
      obtain ⟨h1', h2'⟩ := hpp
      have : p.1 = p'.1 := shift_inj_left N (x := p.2.1) (by
        have := h1'; simp only [hsd] at this; rw [this, h2'])
      exact Prod.ext this h2'
    · rw [Finset.card_product]
      exact Nat.mul_le_mul_right _ (Finset.card_image_le.trans (by rw [Finset.card_range]))
  constructor
  · calc BV.card ≤ N.representatives.card * Bv.card := h1
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  · calc BFc.card ≤ (ℓ * (dartsRep N).card) * BF.card := h2
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

open Classical in
/-- A sum of probabilities is bounded by an almost sure bound on the number of events that occur. -/
theorem sum_prob_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {ι : Type*} (s : Finset ι) (E : ι → Set Ω) (hE : ∀ i, MeasurableSet (E i)) (B : ℕ)
    (hB : ∀ᵐ ω ∂P, (s.filter fun i => ω ∈ E i).card ≤ B) : ∑ i ∈ s, P (E i) ≤ B := by
  have e1 : ∑ i ∈ s, P (E i) = ∫⁻ ω, ∑ i ∈ s, (E i).indicator 1 ω ∂P := by
    rw [lintegral_finsetSum _ fun i _ => (measurable_one.indicator (hE i))]
    exact Finset.sum_congr rfl fun i _ => (lintegral_indicator_one (hE i)).symm
  have e2 : ∀ ω, ∑ i ∈ s, (E i).indicator (1 : Ω → ENNReal) ω =
      ((s.filter fun i => ω ∈ E i).card : ENNReal) := by
    intro ω
    simp only [Set.indicator_apply, Pi.one_apply]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [e1]
  calc ∫⁻ ω, ∑ i ∈ s, (E i).indicator 1 ω ∂P ≤ ∫⁻ _, (B : ENNReal) ∂P := by
        refine lintegral_mono_ae (hB.mono fun ω hω => ?_)
        rw [e2]; exact_mod_cast hω
    _ = B := by rw [lintegral_const, measure_univ, mul_one]

/-- If `n² p ≤ K ((n + 2m)² - n²)` for every `n > 0`, then `p = 0`. -/
theorem eq_zero_of_quadratic {p : ENNReal} (hp : p ≠ ⊤) {K m : ℕ}
    (h : ∀ n : ℕ, 0 < n → (n * n : ENNReal) * p ≤ (K * ((n + 2 * m) * (n + 2 * m) - n * n) : ℕ)) :
    p = 0 := by
  by_contra hne
  have hpos : 0 < p.toReal := ENNReal.toReal_pos hne hp
  obtain ⟨n, hn⟩ := exists_nat_gt ((K * (4 * m + 4 * m * m) + 1 : ℝ) / p.toReal)
  rw [div_lt_iff₀ hpos] at hn
  have hn0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · rw [h0] at hn
      have : (0 : ℝ) ≤ K * (4 * m + 4 * m * m) := by positivity
      simp at hn; linarith
    · exact h0
  have h1 := h n hn0
  have e : (n + 2 * m) * (n + 2 * m) - n * n = 4 * m * n + 4 * m * m := by
    have : n * n ≤ (n + 2 * m) * (n + 2 * m) := Nat.mul_le_mul (by omega) (by omega)
    zify [this]; ring
  have h2 : (n : ℝ) * n * p.toReal ≤ K * (4 * m * n + 4 * m * m) := by
    have := ENNReal.toReal_mono (ENNReal.natCast_ne_top _) h1
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
      e] at this
    exact_mod_cast this
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
  have : (K : ℝ) * (4 * m * n + 4 * m * m) ≤ n * (K * (4 * m + 4 * m * m)) := by
    have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith [mul_nonneg hK hm, mul_nonneg (mul_nonneg hK hm) hm]
  have h4 : (n : ℝ) * (K * (4 * m + 4 * m * m) + 1) < n * (n * p.toReal) :=
    mul_lt_mul_of_pos_left hn (by linarith)
  nlinarith

/-- **The alternation events have probability zero.** -/
theorem prob_zero (N : ReducedNet V') {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (c : Ω → V' → V' → ℝ) (hcm : ∀ x y, Measurable fun ω => c ω x y)
    (f : Ω → V' → ℝ) (hfm : ∀ x, Measurable fun ω => f ω x)
    (hc : ∀ᵐ ω ∂P, PosCond N.graph (c ω)) (hf : ∀ᵐ ω ∂P, GraphHarmonic N.graph (c ω) (f ω))
    (hjoint : ∀ z : Pt 2, P.map (fun ω => (N.shiftCond z (c ω),
        fun x y => f ω (N.shift z y) - f ω (N.shift z x))) =
      P.map (fun ω => (c ω, fun x y => f ω y - f ω x))) :
    (∀ v, P {ω | NZ N (fun x y => f ω y - f ω x) ∧ VA N (fun x y => f ω y - f ω x) v} = 0) ∧
    (∀ d : V' × V', N.graph.Adj d.1 d.2 →
      P {ω | NZ N (fun x y => f ω y - f ω x) ∧ FA N (fun x y => f ω y - f ω x) d} = 0) := by
  classical
  obtain ⟨m, ℓ, hb⟩ := omega_bound N
  have hmi : Measurable fun ω => (fun x y => f ω y - f ω x : V' → V' → ℝ) :=
    measurable_pi_iff.2 fun x => measurable_pi_iff.2 fun y => (hfm y).sub (hfm x)
  -- vertices
  have hSV : ∀ ρ, MeasurableSet {g : V' → V' → ℝ | NZ N g ∧ VA N g ρ} := fun ρ =>
    (meas_NZ N).inter (meas_VA N ρ)
  have hPV : ∀ z ρ, P {ω | NZ N (fun x y => f ω y - f ω x) ∧
      VA N (fun x y => f ω y - f ω x) (N.shift z ρ)} =
      P {ω | (fun x y => f ω y - f ω x) ∈ {g : V' → V' → ℝ | NZ N g ∧ VA N g ρ}} := by
    intro z ρ
    rw [← prob_tr N P c hcm f hfm hjoint z (hSV ρ)]
    congr 1; ext ω; simp only [Set.mem_setOf_eq, nz_tr, va_tr]
  have hzeroV : ∀ ρ ∈ N.representatives,
      P {ω | (fun x y => f ω y - f ω x) ∈ {g : V' → V' → ℝ | NZ N g ∧ VA N g ρ}} = 0 := by
    have hsum : ∑ ρ ∈ N.representatives,
        P {ω | (fun x y => f ω y - f ω x) ∈ {g : V' → V' → ℝ | NZ N g ∧ VA N g ρ}} = 0 := by
      refine eq_zero_of_quadratic (ENNReal.sum_ne_top.2 fun ρ _ => measure_ne_top P _)
        (K := N.representatives.card * N.representatives.card) (m := m) fun n hn => ?_
      have := sum_prob_le P (BoxAux.bx n ×ˢ N.representatives)
        (fun p => {ω | NZ N (fun x y => f ω y - f ω x) ∧
          VA N (fun x y => f ω y - f ω x) (N.shift p.1 p.2)})
        (fun p => hmi (hSV _)) (N.representatives.card * (((n + 2 * m) * (n + 2 * m) - n * n) *
          N.representatives.card)) (by
          filter_upwards [hc, hf] with ω hcω hfω
          by_cases hnz : NZ N (fun x y => f ω y - f ω x)
          · refine le_trans (Finset.card_le_card fun p hp => ?_) (hb n hn _ _ hcω hfω hnz).1
            simp only [Finset.mem_filter] at hp ⊢
            exact ⟨hp.1, hp.2.2⟩
          · simp [hnz])
      rw [Finset.sum_product] at this
      simp only [hPV] at this
      rw [Finset.sum_const, BoxAux.card_bx, nsmul_eq_mul] at this
      calc ((n : ENNReal) * n) * _ = ((n * n : ℕ) : ENNReal) * _ := by push_cast; ring
        _ ≤ _ := this
        _ = _ := by push_cast; ring_nf
    exact (Finset.sum_eq_zero_iff.1 hsum)
  -- faces
  have hSF : ∀ d, MeasurableSet {g : V' → V' → ℝ | NZ N g ∧ FA N g d} := fun d =>
    (meas_NZ N).inter (meas_FA N d)
  have hPF : ∀ z d, P {ω | NZ N (fun x y => f ω y - f ω x) ∧
      FA N (fun x y => f ω y - f ω x) (N.shift z d.1, N.shift z d.2)} =
      P {ω | (fun x y => f ω y - f ω x) ∈ {g : V' → V' → ℝ | NZ N g ∧ FA N g d}} := by
    intro z d
    rw [← prob_tr N P c hcm f hfm hjoint z (hSF d)]
    congr 1; ext ω; simp only [Set.mem_setOf_eq, nz_tr, fa_tr]
  have hzeroF : ∀ d ∈ dartsRep N,
      P {ω | (fun x y => f ω y - f ω x) ∈ {g : V' → V' → ℝ | NZ N g ∧ FA N g d}} = 0 := by
    have hsum : ∑ d ∈ dartsRep N,
        P {ω | (fun x y => f ω y - f ω x) ∈ {g : V' → V' → ℝ | NZ N g ∧ FA N g d}} = 0 := by
      refine eq_zero_of_quadratic (ENNReal.sum_ne_top.2 fun ρ _ => measure_ne_top P _)
        (K := ℓ * (dartsRep N).card * N.representatives.card) (m := m) fun n hn => ?_
      have := sum_prob_le P (BoxAux.bx n ×ˢ dartsRep N)
        (fun p => {ω | NZ N (fun x y => f ω y - f ω x) ∧
          FA N (fun x y => f ω y - f ω x) (N.shift p.1 p.2.1, N.shift p.1 p.2.2)})
        (fun p => hmi (hSF _)) (ℓ * (dartsRep N).card * (((n + 2 * m) * (n + 2 * m) - n * n) *
          N.representatives.card)) (by
          filter_upwards [hc, hf] with ω hcω hfω
          by_cases hnz : NZ N (fun x y => f ω y - f ω x)
          · refine le_trans (Finset.card_le_card fun p hp => ?_) (hb n hn _ _ hcω hfω hnz).2
            simp only [Finset.mem_filter] at hp ⊢
            exact ⟨hp.1, hp.2.2⟩
          · simp [hnz])
      rw [Finset.sum_product] at this
      simp only [hPF] at this
      rw [Finset.sum_const, BoxAux.card_bx, nsmul_eq_mul] at this
      calc ((n : ENNReal) * n) * _ = ((n * n : ℕ) : ENNReal) * _ := by push_cast; ring
        _ ≤ _ := this
        _ = _ := by push_cast; ring_nf
    exact (Finset.sum_eq_zero_iff.1 hsum)
  refine ⟨fun v => ?_, fun d hd => ?_⟩
  · obtain ⟨ρ, hρ, z, rfl⟩ := N.covers v
    rw [hPV z ρ]; exact hzeroV ρ hρ
  · obtain ⟨ρ, hρ, z, hz⟩ := N.covers d.1
    have hd₀ : (ρ, N.shift (-z) d.2) ∈ dartsRep N := by
      rw [mem_dartsRep]
      refine ⟨hρ, ?_⟩
      rw [← N.shift_adj z, hz, shift_back]; exact hd
    have hdd : d = (N.shift z (ρ, N.shift (-z) d.2).1, N.shift z (ρ, N.shift (-z) d.2).2) := by
      simp only [hz, shift_back]
    rw [hdd, hPF z]; exact hzeroF _ hd₀

end ProbAux

/-- **F3 (Lemma 5.1 on `N`).** If `f` is almost surely harmonic for positive conductances and
`(c, increments of f)` is jointly stationary, then almost surely, if no increment of `f` vanishes,
no vertex and no face has increments changing sign at least four times. (Euler's formula on the box
subgraphs: `Σ_v ch(v) + Σ_faces ch = 2E = 2V + 2F - 4`, with `ch ≥ 2` at the interior vertices and
faces, and the boundary terms `O(n)`.) -/
theorem reduced_count (N : ReducedNet V') {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (c : Ω → V' → V' → ℝ) (hcm : ∀ x y, Measurable fun ω => c ω x y)
    (f : Ω → V' → ℝ) (hfm : ∀ x, Measurable fun ω => f ω x)
    (hc : ∀ᵐ ω ∂P, PosCond N.graph (c ω)) (hf : ∀ᵐ ω ∂P, GraphHarmonic N.graph (c ω) (f ω))
    (hjoint : ∀ z : Pt 2, P.map (fun ω => (N.shiftCond z (c ω),
        fun x y => f ω (N.shift z y) - f ω (N.shift z x))) =
      P.map (fun ω => (c ω, fun x y => f ω y - f ω x))) :
    ∀ᵐ ω ∂P, (∀ x y, N.graph.Adj x y → f ω x ≠ f ω y) →
      (∀ v, ¬ VertexAlt4 N (f ω) v) ∧ ∀ x y, N.graph.Adj x y → ¬ FaceAlt4 N (f ω) (x, y) := by
  haveI := countable_reduced N
  obtain ⟨hV, hF⟩ := ProbAux.prob_zero N P c hcm f hfm hc hf hjoint
  have h1 : ∀ᵐ ω ∂P, ∀ v, ¬ (ProbAux.NZ N (fun x y => f ω y - f ω x) ∧
      ProbAux.VA N (fun x y => f ω y - f ω x) v) :=
    ae_all_iff.2 fun v => measure_eq_zero_iff_ae_notMem.1 (hV v)
  have h2 : ∀ᵐ ω ∂P, ∀ d : V' × V', N.graph.Adj d.1 d.2 → ¬ (ProbAux.NZ N (fun x y => f ω y - f ω x) ∧
      ProbAux.FA N (fun x y => f ω y - f ω x) d) := by
    refine ae_all_iff.2 fun d => ?_
    by_cases hd : N.graph.Adj d.1 d.2
    · exact (measure_eq_zero_iff_ae_notMem.1 (hF d hd)).mono fun ω hω _ => hω
    · exact Filter.Eventually.of_forall fun ω h => absurd h hd
  filter_upwards [h1, h2] with ω h1 h2
  intro hnz
  have hNZ : ProbAux.NZ N (fun x y => f ω y - f ω x) := fun x y h =>
    sub_ne_zero.2 (hnz x y h).symm
  exact ⟨fun v hv => h1 v ⟨hNZ, (ProbAux.va_iff N _ v).1 hv⟩,
    fun x y hxy hfa => h2 (x, y) hxy ⟨hNZ, (ProbAux.fa_iff N _ (x, y)).1 hfa⟩⟩

/-- **F4 (Lemma 5.5, first paragraph, on `N`).** Almost surely no `ℓ · F` changes sign four times
around a vertex or a face: by F2 the zero increments of `ℓ · F` occur for `ℓ` in countably many
planes; F3 for fixed `ℓ`, Fubini over `ℓ`, and the openness in `ℓ` of the alternation. -/
theorem reduced_no_alt (N : ReducedNet V') {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (c : Ω → V' → V' → ℝ) (hcm : ∀ x y, Measurable fun ω => c ω x y)
    (h : Ω → V' → ℝ) (hmeas : ∀ x, Measurable fun ω => h ω x)
    (Φ : Ω → V' → Fin 2 → ℝ) (hΦm : ∀ x k, Measurable fun ω => Φ ω x k)
    (hc : ∀ᵐ ω ∂P, PosCond N.graph (c ω))
    (hharm : ∀ᵐ ω ∂P, GraphHarmonic N.graph (c ω) (h ω))
    (hΦ : ∀ᵐ ω ∂P, ∀ k, GraphHarmonic N.graph (c ω) (fun x => Φ ω x k))
    (hjoint : ∀ z : Pt 2, P.map (fun ω => (N.shiftCond z (c ω), N.shiftFun z (h ω),
        N.shiftIncr z (incr (Φ ω)))) = P.map (fun ω => (c ω, h ω, incr (Φ ω))))
    (hsub : ∀ᵐ ω ∂P, N.Sublinear (Φ ω)) :
    ∀ᵐ ω ∂P, ∀ ℓ : Fin 3 → ℝ, (∀ v, ¬ VertexAlt4 N (lin ℓ (trip (Φ ω) (h ω))) v) ∧
      ∀ x y, N.graph.Adj x y → ¬ FaceAlt4 N (lin ℓ (trip (Φ ω) (h ω))) (x, y) := by
  classical
  haveI : Countable V' := countable_reduced N
  set F : Ω → V' → Fin 3 → ℝ := fun ω => trip (Φ ω) (h ω) with hFdef
  set f : Ω → (Fin 3 → ℝ) → V' → ℝ := fun ω ℓ => lin ℓ (F ω) with hfdef
  have hFm : ∀ x k, Measurable fun ω => F ω x k := by
    intro x k
    fin_cases k
    · exact hΦm x 0
    · exact hΦm x 1
    · exact hmeas x
  have hfm2 : ∀ x, Measurable fun q : Ω × (Fin 3 → ℝ) => f q.1 q.2 x := by
    intro x
    simp only [hfdef, lin]
    exact Finset.measurable_sum _ fun k _ =>
      ((measurable_pi_apply k).comp measurable_snd).mul ((hFm x k).comp measurable_fst)
  -- the bad set and the set without zero increments
  set Bad : Set (Ω × (Fin 3 → ℝ)) := {q | (∃ v, VertexAlt4 N (f q.1 q.2) v) ∨
      ∃ x y, N.graph.Adj x y ∧ FaceAlt4 N (f q.1 q.2) (x, y)} with hBad
  set NZ : Set (Ω × (Fin 3 → ℝ)) :=
    {q | ∀ x y, N.graph.Adj x y → f q.1 q.2 x ≠ f q.1 q.2 y} with hNZ
  have hlt : ∀ x y, MeasurableSet {q : Ω × (Fin 3 → ℝ) | 0 < f q.1 q.2 x - f q.1 q.2 y} :=
    fun x y => measurableSet_lt measurable_const ((hfm2 x).sub (hfm2 y))
  have hgt : ∀ x y, MeasurableSet {q : Ω × (Fin 3 → ℝ) | f q.1 q.2 x - f q.1 q.2 y < 0} :=
    fun x y => measurableSet_lt ((hfm2 x).sub (hfm2 y)) measurable_const
  have hVm : ∀ v, MeasurableSet {q : Ω × (Fin 3 → ℝ) | VertexAlt4 N (f q.1 q.2) v} := by
    intro v
    have e : {q : Ω × (Fin 3 → ℝ) | VertexAlt4 N (f q.1 q.2) v} = ⋃ w, ⋃ a, ⋃ b, ⋃ c,
        {_q : Ω × (Fin 3 → ℝ) | N.graph.Adj v w ∧ 0 < a ∧ a < b ∧ b < c ∧
          c < N.graph.degree v} ∩
        ((({q | 0 < f q.1 q.2 w - f q.1 q.2 v} ∩
          {q | f q.1 q.2 ((N.rot.succ v)^[a] w) - f q.1 q.2 v < 0}) ∩
          {q | 0 < f q.1 q.2 ((N.rot.succ v)^[b] w) - f q.1 q.2 v}) ∩
          {q | f q.1 q.2 ((N.rot.succ v)^[c] w) - f q.1 q.2 v < 0}) := by
      ext q
      simp only [VertexAlt4, Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff]
      constructor
      · rintro ⟨w, hw, a, b, c, ha, hab, hbc, hcd, i1, i2, i3, i4⟩
        exact ⟨w, a, b, c, ⟨hw, ha, hab, hbc, hcd⟩, ⟨⟨⟨i1, i2⟩, i3⟩, i4⟩⟩
      · rintro ⟨w, a, b, c, ⟨hw, ha, hab, hbc, hcd⟩, ⟨⟨⟨i1, i2⟩, i3⟩, i4⟩⟩
        exact ⟨w, hw, a, b, c, ha, hab, hbc, hcd, i1, i2, i3, i4⟩
    rw [e]
    exact MeasurableSet.iUnion fun w => MeasurableSet.iUnion fun a => MeasurableSet.iUnion
      fun b => MeasurableSet.iUnion fun c => (MeasurableSet.const _).inter
        ((((hlt _ _).inter (hgt _ _)).inter (hlt _ _)).inter (hgt _ _))
  have hFm' : ∀ d : V' × V', MeasurableSet {q : Ω × (Fin 3 → ℝ) | FaceAlt4 N (f q.1 q.2) d} := by
    intro d
    have e : {q : Ω × (Fin 3 → ℝ) | FaceAlt4 N (f q.1 q.2) d} = ⋃ a, ⋃ b, ⋃ c,
        {_q : Ω × (Fin 3 → ℝ) | 0 < a ∧ a < b ∧ b < c ∧
          c < Function.minimalPeriod N.rot.faceSucc d} ∩
        ((({q | 0 < f q.1 q.2 (N.rot.faceSucc^[0] d).2 - f q.1 q.2 (N.rot.faceSucc^[0] d).1} ∩
          {q | f q.1 q.2 (N.rot.faceSucc^[a] d).2 - f q.1 q.2 (N.rot.faceSucc^[a] d).1 < 0}) ∩
          {q | 0 < f q.1 q.2 (N.rot.faceSucc^[b] d).2 - f q.1 q.2 (N.rot.faceSucc^[b] d).1}) ∩
          {q | f q.1 q.2 (N.rot.faceSucc^[c] d).2 - f q.1 q.2 (N.rot.faceSucc^[c] d).1 < 0}) := by
      ext q
      simp only [FaceAlt4, faceIncr, Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff]
      constructor
      · rintro ⟨a, b, c, ha, hab, hbc, hcd, i1, i2, i3, i4⟩
        exact ⟨a, b, c, ⟨ha, hab, hbc, hcd⟩, ⟨⟨⟨i1, i2⟩, i3⟩, i4⟩⟩
      · rintro ⟨a, b, c, ⟨ha, hab, hbc, hcd⟩, ⟨⟨⟨i1, i2⟩, i3⟩, i4⟩⟩
        exact ⟨a, b, c, ha, hab, hbc, hcd, i1, i2, i3, i4⟩
    rw [e]
    exact MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun b => MeasurableSet.iUnion
      fun c => (MeasurableSet.const _).inter
        ((((hlt _ _).inter (hgt _ _)).inter (hlt _ _)).inter (hgt _ _))
  have hBadm : MeasurableSet Bad := by
    have e : Bad = (⋃ v, {q : Ω × (Fin 3 → ℝ) | VertexAlt4 N (f q.1 q.2) v}) ∪
        ⋃ x, ⋃ y, {_q : Ω × (Fin 3 → ℝ) | N.graph.Adj x y} ∩
          {q | FaceAlt4 N (f q.1 q.2) (x, y)} := by
      ext q; simp [hBad]
    rw [e]
    exact (MeasurableSet.iUnion hVm).union (MeasurableSet.iUnion fun x =>
      MeasurableSet.iUnion fun y => (MeasurableSet.const _).inter (hFm' _))
  have hNZm : MeasurableSet NZ := by
    have e : NZ = ⋂ x, ⋂ y,
        {q : Ω × (Fin 3 → ℝ) | N.graph.Adj x y → f q.1 q.2 x ≠ f q.1 q.2 y} := by
      ext q; simp [hNZ]
    rw [e]
    refine MeasurableSet.iInter fun x => MeasurableSet.iInter fun y => ?_
    by_cases hxy : N.graph.Adj x y
    · simp only [hxy, true_implies]
      exact (measurableSet_eq_fun (hfm2 x) (hfm2 y)).compl
    · simp only [hxy, false_implies, Set.setOf_true, MeasurableSet.univ]
  -- Step 1: for a fixed `ℓ`, F3
  have hcm' : Measurable c :=
    measurable_pi_iff.2 fun x => measurable_pi_iff.2 fun y => hcm x y
  have hX : ∀ z : Pt 2, Measurable fun ω => (N.shiftCond z (c ω), N.shiftFun z (h ω),
      N.shiftIncr z (incr (Φ ω))) := by
    intro z
    refine Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_)
    · exact measurable_pi_iff.2 fun v => measurable_pi_iff.2 fun w => hcm _ _
    · exact measurable_pi_iff.2 fun v => hmeas _
    · exact measurable_pi_iff.2 fun v => measurable_pi_iff.2 fun w => measurable_pi_iff.2
        fun k => (hΦm _ k).sub (hΦm _ k)
  have hX0 : Measurable fun ω => (c ω, h ω, incr (Φ ω)) := by
    refine hcm'.prodMk ((measurable_pi_iff.2 hmeas).prodMk ?_)
    exact measurable_pi_iff.2 fun v => measurable_pi_iff.2 fun w => measurable_pi_iff.2
      fun k => (hΦm _ k).sub (hΦm _ k)
  have h1 : ∀ ℓ : Fin 3 → ℝ, P ((fun ω => (ω, ℓ)) ⁻¹' (Bad ∩ NZ)) = 0 := by
    intro ℓ
    set T : (V' → V' → ℝ) × (V' → ℝ) × (V' → V' → Fin 2 → ℝ) → (V' → V' → ℝ) × (V' → V' → ℝ) :=
      fun q => (q.1, fun x y => ℓ 0 * q.2.2 x y 0 + ℓ 1 * q.2.2 x y 1 + ℓ 2 * (q.2.1 y - q.2.1 x))
      with hT
    have hTm : Measurable T := by
      refine measurable_fst.prodMk (measurable_pi_iff.2 fun x => measurable_pi_iff.2 fun y => ?_)
      have g1 : ∀ k, Measurable fun q : (V' → V' → ℝ) × (V' → ℝ) × (V' → V' → Fin 2 → ℝ) =>
          q.2.2 x y k := fun k => (measurable_pi_apply k).comp ((measurable_pi_apply y).comp
            ((measurable_pi_apply x).comp (measurable_snd.comp measurable_snd)))
      have g2 : ∀ x', Measurable fun q : (V' → V' → ℝ) × (V' → ℝ) × (V' → V' → Fin 2 → ℝ) =>
          q.2.1 x' := fun x' => (measurable_pi_apply x').comp (measurable_fst.comp measurable_snd)
      exact ((measurable_const.mul (g1 0)).add (measurable_const.mul (g1 1))).add
        (measurable_const.mul ((g2 y).sub (g2 x)))
    have hjoint' : ∀ z : Pt 2, P.map (fun ω => (N.shiftCond z (c ω),
        fun x y => f ω ℓ (N.shift z y) - f ω ℓ (N.shift z x))) =
        P.map (fun ω => (c ω, fun x y => f ω ℓ y - f ω ℓ x)) := by
      intro z
      have e1 : (fun ω => (N.shiftCond z (c ω),
          fun x y => f ω ℓ (N.shift z y) - f ω ℓ (N.shift z x))) =
          T ∘ fun ω => (N.shiftCond z (c ω), N.shiftFun z (h ω), N.shiftIncr z (incr (Φ ω))) := by
        funext ω
        refine Prod.ext rfl ?_
        funext x y
        simp only [Function.comp_apply, hT, hfdef, hFdef, lin_trip, ReducedNet.shiftFun,
          ReducedNet.shiftIncr, incr, Pi.sub_apply]
        ring
      have e2 : (fun ω => (c ω, fun x y => f ω ℓ y - f ω ℓ x)) =
          T ∘ fun ω => (c ω, h ω, incr (Φ ω)) := by
        funext ω
        refine Prod.ext rfl ?_
        funext x y
        simp only [Function.comp_apply, hT, hfdef, hFdef, lin_trip, incr, Pi.sub_apply]
        ring
      rw [e1, e2, ← Measure.map_map hTm (hX z), ← Measure.map_map hTm hX0, hjoint z]
    have hcount := reduced_count N P c hcm (fun ω => f ω ℓ)
      (fun x => (hfm2 x).comp (measurable_id.prodMk measurable_const)) hc
      ((hharm.and hΦ).mono fun ω hω => graphHarmonic_lin N.graph (c ω) (F ω) (by
        intro k
        fin_cases k
        · exact hω.2 0
        · exact hω.2 1
        · exact hω.1) ℓ)
      hjoint'
    refine measure_mono_null ?_ (ae_iff.1 hcount)
    intro ω hω hgood
    simp only [Set.mem_preimage, Set.mem_inter_iff, hBad, hNZ, Set.mem_setOf_eq] at hω
    obtain ⟨hbad, hnz⟩ := hω
    obtain ⟨hv, hf⟩ := hgood hnz
    rcases hbad with ⟨v, hv'⟩ | ⟨x, y, hxy, hf'⟩
    · exact hv v hv'
    · exact hf x y hxy hf'
  -- Fubini
  have hB : MeasurableSet (Bad ∩ NZ) := hBadm.inter hNZm
  have h2 : (P.prod (MeasureTheory.volume : Measure (Fin 3 → ℝ))) (Bad ∩ NZ) = 0 := by
    rw [Measure.prod_apply_symm hB]
    exact (lintegral_congr fun ℓ => h1 ℓ).trans lintegral_zero
  have h3 := (Measure.measure_prod_null hB).1 h2
  -- by F2, no edge is flat for `Φ`
  have h4 : ∀ᵐ ω ∂P, ∀ x y, N.graph.Adj x y → Φ ω x ≠ Φ ω y := by
    filter_upwards [hc, hΦ, hsub] with ω hcω hΦω hsubω x y hxy
    exact ne_of_noncollinear N (Φ ω) (reduced_noncollinear N (c ω) hcω (Φ ω) hΦω hsubω) hxy
  -- so the zero increments occur for `ℓ` in a null set
  have h5 : ∀ ω, (∀ x y, N.graph.Adj x y → Φ ω x ≠ Φ ω y) →
      MeasureTheory.volume (Prod.mk ω ⁻¹' NZᶜ) = 0 := by
    intro ω hω
    have hsub' : Prod.mk ω ⁻¹' NZᶜ ⊆ ⋃ x, ⋃ y, ⋃ (_ : N.graph.Adj x y),
        {ℓ : Fin 3 → ℝ | ∑ k, ℓ k * (F ω y k - F ω x k) = 0} := by
      intro ℓ hℓ
      simp only [Set.mem_preimage, Set.mem_compl_iff, hNZ, Set.mem_setOf_eq, not_forall,
        not_not] at hℓ
      obtain ⟨x, y, hxy, he⟩ := hℓ
      simp only [Set.mem_iUnion, Set.mem_setOf_eq]
      refine ⟨x, y, hxy, ?_⟩
      simp only [hfdef, lin] at he
      simp only [mul_sub, Finset.sum_sub_distrib]
      linarith
    refine measure_mono_null hsub' (measure_iUnion_null fun x => measure_iUnion_null fun y =>
      measure_iUnion_null fun hxy => volume_hyperplane ?_)
    intro h0
    apply hω x y hxy
    have c0 := congrFun h0 0
    have c1 := congrFun h0 1
    simp [hFdef, trip] at c0 c1
    ext k
    fin_cases k
    · simp; linarith
    · simp; linarith
  filter_upwards [h3, h4] with ω h3ω h4ω
  simp only [Pi.zero_apply] at h3ω
  have hnull : MeasureTheory.volume {ℓ : Fin 3 → ℝ | (ω, ℓ) ∈ Bad} = 0 := by
    refine measure_mono_null (t := Prod.mk ω ⁻¹' (Bad ∩ NZ) ∪ Prod.mk ω ⁻¹' NZᶜ) ?_
      (measure_union_null h3ω (h5 ω h4ω))
    intro ℓ hℓ
    by_cases hz : (ω, ℓ) ∈ NZ
    · exact Or.inl ⟨hℓ, hz⟩
    · exact Or.inr hz
  -- the bad set of `ℓ` is open, hence empty
  have hcont : ∀ x y, Continuous fun ℓ : Fin 3 → ℝ => f ω ℓ x - f ω ℓ y := by
    intro x y
    simp only [hfdef, lin]
    fun_prop
  have hopen : IsOpen {ℓ : Fin 3 → ℝ | (ω, ℓ) ∈ Bad} := by
    rw [isOpen_iff_mem_nhds]
    intro ℓ₀ hℓ₀
    simp only [Set.mem_setOf_eq, hBad] at hℓ₀
    rcases hℓ₀ with ⟨v, w, hw, a, b, c, ha, hab, hbc, hcd, i1, i2, i3, i4⟩ |
      ⟨x, y, hxy, a, b, c, ha, hab, hbc, hcd, i1, i2, i3, i4⟩
    · have e1 := continuousAt_const.eventually_lt (hcont _ _).continuousAt i1
      have e2 := (hcont _ _).continuousAt.eventually_lt continuousAt_const i2
      have e3 := continuousAt_const.eventually_lt (hcont _ _).continuousAt i3
      have e4 := (hcont _ _).continuousAt.eventually_lt continuousAt_const i4
      filter_upwards [e1, e2, e3, e4] with ℓ j1 j2 j3 j4
      exact Or.inl ⟨v, w, hw, a, b, c, ha, hab, hbc, hcd, j1, j2, j3, j4⟩
    · simp only [faceIncr] at i1 i2 i3 i4
      have e1 := continuousAt_const.eventually_lt (hcont _ _).continuousAt i1
      have e2 := (hcont _ _).continuousAt.eventually_lt continuousAt_const i2
      have e3 := continuousAt_const.eventually_lt (hcont _ _).continuousAt i3
      have e4 := (hcont _ _).continuousAt.eventually_lt continuousAt_const i4
      filter_upwards [e1, e2, e3, e4] with ℓ j1 j2 j3 j4
      exact Or.inr ⟨x, y, hxy, a, b, c, ha, hab, hbc, hcd, j1, j2, j3, j4⟩
  have hempty := (hopen.measure_eq_zero_iff MeasureTheory.volume).1 hnull
  intro ℓ
  have hℓ : (ω, ℓ) ∉ Bad := fun hb => by
    have : ℓ ∈ {ℓ : Fin 3 → ℝ | (ω, ℓ) ∈ Bad} := hb
    rw [hempty] at this
    exact this
  exact ⟨fun v hv => hℓ (Or.inl ⟨v, hv⟩), fun x y hxy hf => hℓ (Or.inr ⟨x, y, hxy, hf⟩)⟩

/-- **F5 (Lemma 5.5, Step 1, on `N`; the polygon argument).** If no `ℓ · F` changes sign four times
around a vertex or a face, then the increments of `F` at each vertex lie in a plane (the polygon with
sides `c(v, w)(F(w) - F(v))`, closed by harmonicity), and the values of `F` on each face lie in an
affine plane (values `0, 1, 0, 1` at four affinely independent points otherwise). -/
theorem reduced_polygon (N : ReducedNet V') (c : V' → V' → ℝ) (hc : PosCond N.graph c)
    (F : V' → Fin 3 → ℝ) (hF : ∀ k, GraphHarmonic N.graph c fun x => F x k)
    (hno : ∀ ℓ : Fin 3 → ℝ, (∀ v, ¬ VertexAlt4 N (lin ℓ F) v) ∧
      ∀ x y, N.graph.Adj x y → ¬ FaceAlt4 N (lin ℓ F) (x, y)) :
    (∀ v, ∃ ℓ : Fin 3 → ℝ, ℓ ≠ 0 ∧ ∀ w, N.graph.Adj v w → lin ℓ F w = lin ℓ F v) ∧
      ∀ x y, N.graph.Adj x y → ∃ ℓ : Fin 3 → ℝ, ℓ ≠ 0 ∧
        ∀ n : ℕ, lin ℓ F (N.rot.faceSucc^[n] (x, y)).1 = lin ℓ F x :=
  ⟨fun v => polygon_vertex N c hc F hF v fun ℓ => (hno ℓ).1 v,
    fun _ _ hxy => polygon_face N F hxy fun ℓ => (hno ℓ).2⟩



/-- **F6 (Lemma 5.5, Step 2, on `N`).** If the corners are not collinear under `Φ` and the stars and
faces of `F` are planar, the slopes of the star of a vertex and of a face sharing a corner agree, so
`h - s · Φ` is constant. -/
theorem reduced_propagate (N : ReducedNet V') (o : V') (Φ : V' → Fin 2 → ℝ) (h : V' → ℝ)
    (hnc : ∀ v w, N.graph.Adj v w → ¬ Collinear3 (Φ v) (Φ w) (Φ (N.rot.succ v w)))
    (hstar : ∀ v, ∃ ℓ : Fin 3 → ℝ, ℓ ≠ 0 ∧
      ∀ w, N.graph.Adj v w → lin ℓ (trip Φ h) w = lin ℓ (trip Φ h) v)
    (hface : ∀ x y, N.graph.Adj x y → ∃ ℓ : Fin 3 → ℝ, ℓ ≠ 0 ∧
      ∀ n : ℕ, lin ℓ (trip Φ h) (N.rot.faceSucc^[n] (x, y)).1 = lin ℓ (trip Φ h) x) :
    ∃ s : Fin 2 → ℝ, ∀ x, h x - h o = s 0 * (Φ x 0 - Φ o 0) + s 1 * (Φ x 1 - Φ o 1) := by
  classical
  haveI := N.infinite
  -- every vertex has a neighbour
  have hnb : ∀ v, ∃ w, N.graph.Adj v w := by
    intro v
    obtain ⟨x, hx⟩ := exists_ne v
    obtain ⟨p⟩ := N.connected.preconnected v x
    cases p with
    | nil => exact absurd rfl hx
    | cons h _ => exact ⟨_, h⟩
  -- the slope of the star of each vertex
  have hslope : ∀ v, ∃ s : Fin 2 → ℝ, ∀ w, N.graph.Adj v w →
      h w - h v = s 0 * (Φ w 0 - Φ v 0) + s 1 * (Φ w 1 - Φ v 1) := by
    intro v
    obtain ⟨w, hw⟩ := hnb v
    obtain ⟨ℓ, hℓ, hst⟩ := hstar v
    obtain ⟨s, hs⟩ := slope_of_lin hℓ (hnc v w hw) (hst w hw) (hst _ (N.rot.succ_adj hw))
    exact ⟨s, fun w' hw' => hs w' (hst w' hw')⟩
  choose S hS using hslope
  -- adjacent vertices have the same slope, through the face of their common corners
  have hadj : ∀ v w, N.graph.Adj v w → S v = S w := by
    intro v w hvw
    obtain ⟨p, hwp, hpv⟩ := exists_pred N.rot hvw.symm
    set u := N.rot.succ v w with hu
    obtain ⟨ℓ, hℓ, hfc⟩ := hface p w hwp.symm
    have x1 : (N.rot.faceSucc^[1] (p, w)).1 = w := rfl
    have x2 : (N.rot.faceSucc^[2] (p, w)).1 = v := by
      simp [RotationSystem.faceSucc, hpv]
    have x3 : (N.rot.faceSucc^[3] (p, w)).1 = u := by
      simp [RotationSystem.faceSucc, hpv, hu]
    have lw := hfc 1
    have lv := hfc 2
    have lu := hfc 3
    rw [x1] at lw
    rw [x2] at lv
    rw [x3] at lu
    have hnc' : ¬ Collinear3 (Φ w) (Φ p) (Φ v) := hpv ▸ hnc w p hwp
    obtain ⟨sF, hsF⟩ := slope_of_lin hℓ hnc' lw.symm (lv.trans lw.symm)
    have fp := hsF p lw.symm
    have fv := hsF v (lv.trans lw.symm)
    have fu := hsF u (lu.trans lw.symm)
    have e1 : S w = sF := slope_unique hnc' (hS w p hwp) (hS w v hvw.symm) fp fv
    have e2 : S v = sF := slope_unique (hnc v w hvw) (hS v w hvw) (hS v u (N.rot.succ_adj hvw))
      (by linarith) (by linarith)
    rw [e1, e2]
  -- along a walk, the slope is constant and `h` follows it
  have hwalk : ∀ a b (q : N.graph.Walk a b), S a = S b ∧
      h b - h a = S a 0 * (Φ b 0 - Φ a 0) + S a 1 * (Φ b 1 - Φ a 1) := by
    intro a b q
    induction q with
    | nil => simp
    | @cons a c b hac q ih =>
      obtain ⟨h1, h2⟩ := ih
      have e := hadj a c hac
      refine ⟨e.trans h1, ?_⟩
      have h3 := hS a c hac
      rw [← e] at h2
      linarith
  refine ⟨S o, fun x => ?_⟩
  obtain ⟨q⟩ := N.connected.preconnected o x
  exact (hwalk o x q).2

/-- **Lemma 5.5 on a reduced network.** For a jointly stationary triple `(c, h, ΔΦ)` on a
reduced network, with `c` positive and symmetric on the edges, `h` and the coordinates of `Φ`
harmonic, and `Φ` sublinear, almost surely `h - h(o) = s · (Φ - Φ(o))`. -/
theorem reduced_affine (N : ReducedNet V') (o : V')
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (c : Ω → V' → V' → ℝ) (hcm : ∀ x y, Measurable fun ω => c ω x y)
    (h : Ω → V' → ℝ) (hmeas : ∀ x, Measurable fun ω => h ω x)
    (Φ : Ω → V' → Fin 2 → ℝ) (hΦm : ∀ x k, Measurable fun ω => Φ ω x k)
    (hc : ∀ᵐ ω ∂P, PosCond N.graph (c ω))
    (hharm : ∀ᵐ ω ∂P, GraphHarmonic N.graph (c ω) (h ω))
    (hΦ : ∀ᵐ ω ∂P, ∀ k, GraphHarmonic N.graph (c ω) (fun x => Φ ω x k))
    (hjoint : ∀ z : Pt 2, P.map (fun ω => (N.shiftCond z (c ω), N.shiftFun z (h ω),
        N.shiftIncr z (incr (Φ ω)))) = P.map (fun ω => (c ω, h ω, incr (Φ ω))))
    (hsub : ∀ᵐ ω ∂P, N.Sublinear (Φ ω)) :
    ∀ᵐ ω ∂P, ∃ s : Fin 2 → ℝ, ∀ x,
      h ω x - h ω o = s 0 * (Φ ω x 0 - Φ ω o 0) + s 1 * (Φ ω x 1 - Φ ω o 1) := by
  have hno := reduced_no_alt N P c hcm h hmeas Φ hΦm hc hharm hΦ hjoint hsub
  filter_upwards [hno, hc, hharm, hΦ, hsub] with ω hnoω hcω hhω hΦω hsubω
  have hF : ∀ k, GraphHarmonic N.graph (c ω) fun x => trip (Φ ω) (h ω) x k := by
    intro k
    fin_cases k
    · exact hΦω 0
    · exact hΦω 1
    · exact hhω
  obtain ⟨hstar, hface⟩ := reduced_polygon N (c ω) hcω (trip (Φ ω) (h ω)) hF hnoω
  exact reduced_propagate N o (Φ ω) (h ω)
    (reduced_noncollinear N (c ω) hcω (Φ ω) hΦω hsubω) hstar hface

end StationaryHarmonic.Lattice.PlanarPeriodic
