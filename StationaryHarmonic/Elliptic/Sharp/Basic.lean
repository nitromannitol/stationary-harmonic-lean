import StationaryHarmonic.Homogenization.Defs

/-!
# Theorem 1.5(b): the construction and its deterministic steps

Paper: Section 5.2 (`\label{s.examples}`), "Proof of Theorem 1.5(b)".
This file defines the construction for an arbitrary assignment `pat` of the two arrow patterns to
the blocks, and proves the deterministic claims of Steps 1–3. Dictionary:

| Lean | Paper |
| --- | --- |
| `blk x` | the block `z` with `x ∈ 2z + {0,1}²` |
| `Labels`, `L (0, i)`, `L (1, j)` | the labels of the columns `i` and the rows `j` of blocks |
| `patOf L b` | "the row label of the block `b` exceeds its column label" (`true`: lower sites point east, upper sites west; `false`: left sites north, right sites south) |
| `dir pat x`, `par pat x` | the arrow of `x`; its parent `p(x)` |
| `sgn pat x` | `σ(x)` |
| `desc pat x`, `N pat x` | the descendants of `x`; their number `𝒟(x)` |
| `children pat x` | the sites with parent `x` (`c(x)` is its cardinality) |
| `hgt pat` | `h = σ𝒟²` |
| `edgeA pat x y` | the conductance `a(x, y)` of Step 2 |
| `cond pat x j` | `a(x, x + e_j)` (set to `1` if it is not in `(0, 1]`, which happens only if some `𝒟(x)` is infinite) |
| `bmax L b` | the larger of the two labels of the block `b` |
-/

noncomputable section

open Finset

namespace StationaryHarmonic.Elliptic.Sharp

open StationaryHarmonic.Homogenization

/-! ## Definitions -/

/-- The four compass directions. -/
inductive Dir
  | E
  | N
  | W
  | S
  deriving DecidableEq, Fintype

/-- The unit vector of a direction: east `e₁`, north `e₂`, west `-e₁`, south `-e₂`. -/
def Dir.vec : Dir → Pt 2
  | .E => unitVec 0
  | .N => unitVec 1
  | .W => -unitVec 0
  | .S => -unitVec 1

/-- `σ = 1` for the directions east and north, `σ = -1` for west and south. -/
def Dir.sgn : Dir → ℤ
  | .E => 1
  | .N => 1
  | .W => -1
  | .S => -1

/-- The block `z` of a site `x`, that is, `x ∈ 2z + {0,1}²`. -/
def blk (x : Pt 2) : Pt 2 := fun i => x i / 2

/-- The arrow of `x`, for an assignment `pat` of the two patterns to the blocks. If `pat (blk x)`
(the row label of the block exceeds its column label), the two lower sites point east and the two
upper sites point west; otherwise the two left sites point north and the two right sites south. -/
def dir (pat : Pt 2 → Bool) (x : Pt 2) : Dir :=
  if pat (blk x) then (if x 1 % 2 = 0 then .E else .W) else (if x 0 % 2 = 0 then .N else .S)

/-- The parent `p(x)`: the neighbour that `x` points to. -/
def par (pat : Pt 2 → Bool) (x : Pt 2) : Pt 2 := x + (dir pat x).vec

/-- The sign `σ(x)`: `1` if `x` points east or north, `-1` otherwise. -/
def sgn (pat : Pt 2 → Bool) (x : Pt 2) : ℤ := (dir pat x).sgn

/-- The descendants of `x`: the sites `y` with `p^k(y) = x` for some `k ≥ 0`. -/
def desc (pat : Pt 2 → Bool) (x : Pt 2) : Set (Pt 2) := {y | ∃ k : ℕ, (par pat)^[k] y = x}

/-- `𝒟(x)`, the number of descendants of `x` (`0` if there are infinitely many). -/
def N (pat : Pt 2 → Bool) (x : Pt 2) : ℕ := (desc pat x).ncard

/-- `h = σ𝒟²`. -/
def hgt (pat : Pt 2 → Bool) (x : Pt 2) : ℝ := (sgn pat x : ℝ) * (N pat x : ℝ) ^ 2

/-- The conductance of Step 2 of the edge `{x, y}`: `(2𝒟(x) + 1)/(𝒟(p(x))² - 𝒟(x)²)` if `y = p(x)`
(and symmetrically if `x = p(y)`), and `1/(𝒟(x)² + 𝒟(y)²)` otherwise. -/
def edgeA (pat : Pt 2 → Bool) (x y : Pt 2) : ℝ :=
  if par pat x = y then (2 * (N pat x : ℝ) + 1) / ((N pat y : ℝ) ^ 2 - (N pat x : ℝ) ^ 2)
  else if par pat y = x then (2 * (N pat y : ℝ) + 1) / ((N pat x : ℝ) ^ 2 - (N pat y : ℝ) ^ 2)
  else 1 / ((N pat x : ℝ) ^ 2 + (N pat y : ℝ) ^ 2)

/-- The conductance `c x j = a(x, x + e_j)` of the edge `{x, x + e_j}`, replaced by `1` if it is not
in `(0, 1]` (which happens only if some site has infinitely many descendants). -/
def cond (pat : Pt 2 → Bool) (x : Pt 2) (j : Fin 2) : ℝ :=
  if 0 < edgeA pat x (x + unitVec j) ∧ edgeA pat x (x + unitVec j) ≤ 1 then
    edgeA pat x (x + unitVec j) else 1

/-- The four neighbours of `x`. -/
def nbrs (x : Pt 2) : Finset (Pt 2) := Finset.univ.image fun d : Dir => x + d.vec

/-- The children of `x`: its neighbours `y` with `p(y) = x`. -/
def children (pat : Pt 2 → Bool) (x : Pt 2) : Finset (Pt 2) :=
  (nbrs x).filter fun y => par pat y = x

/-- The labels: `L (0, i)` is the label of the column `i` of blocks, `L (1, j)` that of the row `j`
(the block `b` lies in the column `b 0` and the row `b 1`). -/
abbrev Labels := Fin 2 × ℤ → unitInterval

/-- The pattern of the block `b`: `true` if its row label exceeds its column label. -/
def patOf (L : Labels) (b : Pt 2) : Bool := decide (L (0, b 0) < L (1, b 1))

/-- The larger of the two labels of the block `b`. -/
def bmax (L : Labels) (b : Pt 2) : unitInterval := max (L (0, b 0)) (L (1, b 1))

/-- The pattern assignment translated by `t` blocks. -/
def shPat (t : Pt 2) (pat : Pt 2 → Bool) : Pt 2 → Bool := fun b => pat (b + t)

/-- The labels translated by `t` blocks: column `i` gets the label of column `i + t 0`, row `j`
that of row `j + t 1`. -/
def shL (t : Pt 2) (L : Labels) : Labels := fun p => L (p.1, p.2 + t p.1)

/-! ## Directions, neighbours and signs -/

@[simp] lemma unitVec_two_apply (j i : Fin 2) : (unitVec j : Pt 2) i = if i = j then 1 else 0 := by
  simp [unitVec, Pi.single_apply]

lemma vec_injective : Function.Injective Dir.vec := by
  intro a b h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  cases a <;> cases b <;> simp [Dir.vec] at h0 h1 ⊢

lemma vec_sum (d : Dir) : d.vec 0 + d.vec 1 = d.sgn := by
  cases d <;> simp [Dir.vec, Dir.sgn]

/-- The opposite direction. -/
def Dir.opp : Dir → Dir
  | .E => .W
  | .N => .S
  | .W => .E
  | .S => .N

lemma vec_opp (d : Dir) : d.opp.vec = -d.vec := by
  cases d <;> simp [Dir.opp, Dir.vec]

lemma sgn_cases (pat : Pt 2 → Bool) (x : Pt 2) : sgn pat x = 1 ∨ sgn pat x = -1 := by
  unfold sgn; cases dir pat x <;> simp [Dir.sgn]

lemma sgn_mul_self (pat : Pt 2 → Bool) (x : Pt 2) : sgn pat x * sgn pat x = 1 := by
  rcases sgn_cases pat x with h | h <;> rw [h] <;> norm_num

lemma mem_nbrs {x y : Pt 2} : y ∈ nbrs x ↔ ∃ d : Dir, y = x + d.vec := by
  simp [nbrs, eq_comm]

lemma nbrs_symm {x y : Pt 2} (h : y ∈ nbrs x) : x ∈ nbrs y := by
  obtain ⟨d, rfl⟩ := mem_nbrs.1 h
  exact mem_nbrs.2 ⟨d.opp, by rw [vec_opp]; abel⟩

lemma card_nbrs (x : Pt 2) : (nbrs x).card = 4 := by
  rw [nbrs, Finset.card_image_of_injective _ fun a b h => vec_injective (add_left_cancel h)]
  rfl

lemma par_mem_nbrs (pat : Pt 2 → Bool) (x : Pt 2) : par pat x ∈ nbrs x :=
  mem_nbrs.2 ⟨dir pat x, rfl⟩

lemma mem_nbrs_of_par (pat : Pt 2 → Bool) {x y : Pt 2} (h : par pat y = x) : y ∈ nbrs x :=
  nbrs_symm (h ▸ par_mem_nbrs pat y)

lemma univ_dir : (Finset.univ : Finset Dir) = {.E, .N, .W, .S} := rfl

lemma sum_nbrs (f : Pt 2 → ℝ) (x : Pt 2) :
    ∑ y ∈ nbrs x, f y = ∑ j : Fin 2, (f (x + unitVec j) + f (x - unitVec j)) := by
  rw [nbrs, Finset.sum_image fun a _ b _ h => vec_injective (add_left_cancel h), univ_dir]
  simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self, not_false_eq_true,
    Finset.sum_insert, Finset.sum_singleton, Fin.sum_univ_two, Dir.vec, ← sub_eq_add_neg]
  ring

lemma par_eq_add_iff (pat : Pt 2 → Bool) (x : Pt 2) (d : Dir) :
    par pat x = x + d.vec ↔ dir pat x = d := by
  rw [par, add_right_inj]; exact vec_injective.eq_iff

lemma par_add_eq_iff (pat : Pt 2 → Bool) (x : Pt 2) (d : Dir) :
    par pat (x + d.vec) = x ↔ dir pat (x + d.vec) = d.opp := by
  rw [par, ← vec_injective.eq_iff, vec_opp]
  constructor
  · intro h
    calc (dir pat (x + d.vec)).vec = x + d.vec + (dir pat (x + d.vec)).vec - x - d.vec := by abel
      _ = -d.vec := by rw [h]; abel
  · intro h; rw [h]; abel

lemma blk_add_e0 {x : Pt 2} (h : x 0 % 2 = 0) : blk (x + unitVec 0) = blk x := by
  funext i; fin_cases i
  · simp [blk]; omega
  · simp [blk]

lemma blk_add_e1 {x : Pt 2} (h : x 1 % 2 = 0) : blk (x + unitVec 1) = blk x := by
  funext i; fin_cases i
  · simp [blk]
  · simp [blk]; omega

/-- Equal signs iff parent, on the edge `{x, x + e_j}` (a check of the two patterns in the
neighbouring blocks, for every assignment of the patterns). -/
lemma sgn_eq_iff_step (pat : Pt 2 → Bool) (x : Pt 2) (j : Fin 2) :
    sgn pat x = sgn pat (x + unitVec j) ↔
      par pat x = x + unitVec j ∨ par pat (x + unitVec j) = x := by
  fin_cases j
  · have e : (unitVec 0 : Pt 2) = Dir.E.vec := rfl
    simp only [Fin.zero_eta, Fin.isValue]
    rw [e, par_eq_add_iff, par_add_eq_iff, ← e]
    simp only [sgn, dir, Dir.opp]
    have h0 : (x + unitVec 0 : Pt 2) 0 = x 0 + 1 := by simp
    have h1 : (x + unitVec 0 : Pt 2) 1 = x 1 := by simp
    rw [h0, h1]
    rcases Int.emod_two_eq_zero_or_one (x 0) with ha | ha
    · have ha' : (x 0 + 1) % 2 = 1 := by omega
      rw [blk_add_e0 ha]
      rcases Int.emod_two_eq_zero_or_one (x 1) with hc | hc <;>
        cases pat (blk x) <;> simp [ha, ha', hc, Dir.sgn]
    · have ha' : (x 0 + 1) % 2 = 0 := by omega
      rcases Int.emod_two_eq_zero_or_one (x 1) with hc | hc <;>
        cases pat (blk x) <;> cases pat (blk (x + unitVec 0)) <;> simp [ha, ha', hc, Dir.sgn]
  · have e : (unitVec 1 : Pt 2) = Dir.N.vec := rfl
    simp only [Fin.mk_one, Fin.isValue]
    rw [e, par_eq_add_iff, par_add_eq_iff, ← e]
    simp only [sgn, dir, Dir.opp]
    have h0 : (x + unitVec 1 : Pt 2) 0 = x 0 := by simp
    have h1 : (x + unitVec 1 : Pt 2) 1 = x 1 + 1 := by simp
    rw [h0, h1]
    rcases Int.emod_two_eq_zero_or_one (x 1) with ha | ha
    · have ha' : (x 1 + 1) % 2 = 1 := by omega
      rw [blk_add_e1 ha]
      rcases Int.emod_two_eq_zero_or_one (x 0) with hc | hc <;>
        cases pat (blk x) <;> simp [ha, ha', hc, Dir.sgn]
    · have ha' : (x 1 + 1) % 2 = 0 := by omega
      rcases Int.emod_two_eq_zero_or_one (x 0) with hc | hc <;>
        cases pat (blk x) <;> cases pat (blk (x + unitVec 1)) <;> simp [ha, ha', hc, Dir.sgn]

/-- Equal signs iff parent: neighbours `x` and `y` satisfy `σ(x) = σ(y)` if and only if one of
them is the parent of the other. -/
lemma sgn_eq_iff (pat : Pt 2 → Bool) {x y : Pt 2} (hy : y ∈ nbrs x) :
    sgn pat x = sgn pat y ↔ par pat x = y ∨ par pat y = x := by
  obtain ⟨d, rfl⟩ := mem_nbrs.1 hy
  have back : ∀ j : Fin 2, (x + -unitVec j) + unitVec j = x := fun j => by abel
  cases d
  · exact sgn_eq_iff_step pat x 0
  · exact sgn_eq_iff_step pat x 1
  · have := sgn_eq_iff_step pat (x + -unitVec 0) 0
    rw [back] at this
    simp only [Dir.vec]
    rw [eq_comm, this, or_comm]
  · have := sgn_eq_iff_step pat (x + -unitVec 1) 1
    rw [back] at this
    simp only [Dir.vec]
    rw [eq_comm, this, or_comm]

lemma sgn_par (pat : Pt 2 → Bool) (x : Pt 2) : sgn pat (par pat x) = sgn pat x :=
  ((sgn_eq_iff pat (par_mem_nbrs pat x)).2 (Or.inl rfl)).symm

/-! ## Descendants -/

/-- `σ(x)(x₁ + x₂)`, which increases by `1` along every arrow. -/
def pot (pat : Pt 2 → Bool) (x : Pt 2) : ℤ := sgn pat x * (x 0 + x 1)

lemma pot_par (pat : Pt 2 → Bool) (x : Pt 2) : pot pat (par pat x) = pot pat x + 1 := by
  have hs := sgn_mul_self pat x
  have hv := vec_sum (dir pat x)
  rw [pot, sgn_par, pot]
  simp only [par, Pi.add_apply]
  rw [sgn] at hs ⊢
  linear_combination (dir pat x).sgn * hv + hs

lemma pot_iter (pat : Pt 2 → Bool) (x : Pt 2) (k : ℕ) :
    pot pat ((par pat)^[k] x) = pot pat x + k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', pot_par, ih]; push_cast; ring

lemma not_par_par (pat : Pt 2 → Bool) {x y : Pt 2} (h : par pat y = x) : par pat x ≠ y := by
  intro h'
  have h1 := pot_par pat y
  have h2 := pot_par pat x
  rw [h] at h1; rw [h'] at h2
  omega

lemma self_mem (pat : Pt 2 → Bool) (x : Pt 2) : x ∈ desc pat x := ⟨0, rfl⟩

lemma pot_le_of_mem {pat : Pt 2 → Bool} {x w : Pt 2} (hw : w ∈ desc pat x) :
    pot pat w ≤ pot pat x := by
  obtain ⟨k, hk⟩ := hw
  have := pot_iter pat w k
  rw [hk] at this
  omega

lemma par_not_mem (pat : Pt 2 → Bool) (x : Pt 2) : par pat x ∉ desc pat x := by
  intro h
  have := pot_le_of_mem h
  rw [pot_par] at this
  omega

lemma mem_desc_par {pat : Pt 2 → Bool} {x w : Pt 2} (hw : w ∈ desc pat x) :
    w ∈ desc pat (par pat x) := by
  obtain ⟨k, hk⟩ := hw
  exact ⟨k + 1, by rw [Function.iterate_succ_apply', hk]⟩

lemma desc_subset_par (pat : Pt 2 → Bool) (x : Pt 2) : desc pat x ⊆ desc pat (par pat x) :=
  fun _ hw => mem_desc_par hw

lemma N_pos (pat : Pt 2 → Bool) (hfin : ∀ y, (desc pat y).Finite) (x : Pt 2) : 1 ≤ N pat x :=
  (Set.ncard_pos (hfin x)).2 ⟨x, self_mem pat x⟩

lemma N_lt_par (pat : Pt 2 → Bool) (hfin : ∀ y, (desc pat y).Finite) (x : Pt 2) :
    N pat x + 1 ≤ N pat (par pat x) := by
  have hsub : insert (par pat x) (desc pat x) ⊆ desc pat (par pat x) :=
    Set.insert_subset (self_mem pat _) (desc_subset_par pat x)
  have := Set.ncard_le_ncard hsub (hfin _)
  rwa [Set.ncard_insert_of_notMem (par_not_mem pat x) (hfin x)] at this

lemma mem_desc_iff (pat : Pt 2 → Bool) (x w : Pt 2) :
    w ∈ desc pat x ↔ w = x ∨ ∃ y ∈ children pat x, w ∈ desc pat y := by
  constructor
  · rintro ⟨k, hk⟩
    cases k with
    | zero => exact Or.inl hk
    | succ k =>
      rw [Function.iterate_succ_apply'] at hk
      exact Or.inr ⟨(par pat)^[k] w, Finset.mem_filter.2 ⟨mem_nbrs_of_par pat hk, hk⟩, k, rfl⟩
  · rintro (rfl | ⟨y, hy, k, hk⟩)
    · exact self_mem pat w
    · exact ⟨k + 1, by rw [Function.iterate_succ_apply', hk]; exact (Finset.mem_filter.1 hy).2⟩

lemma not_mem_desc_child (pat : Pt 2 → Bool) {x y : Pt 2} (hy : par pat y = x) :
    x ∉ desc pat y := by
  intro h
  have h1 := pot_le_of_mem h
  have h2 := pot_par pat y
  rw [hy] at h2
  omega

lemma desc_disjoint (pat : Pt 2 → Bool) {x y y' : Pt 2} (hy : par pat y = x) (hy' : par pat y' = x)
    (hne : y ≠ y') {w : Pt 2} (hw : w ∈ desc pat y) (hw' : w ∈ desc pat y') : False := by
  obtain ⟨k, hk⟩ := hw
  obtain ⟨k', hk'⟩ := hw'
  have h1 := pot_iter pat w k
  have h2 := pot_iter pat w k'
  have h3 := pot_par pat y
  have h4 := pot_par pat y'
  rw [hk] at h1; rw [hk'] at h2; rw [hy] at h3; rw [hy'] at h4
  have : k = k' := by omega
  subst this
  exact hne (hk.symm.trans hk')

/-- `𝒟(x) = 1 + Σ_{p(y) = x} 𝒟(y)`. -/
lemma N_eq (pat : Pt 2 → Bool) (hfin : ∀ y, (desc pat y).Finite) (x : Pt 2) :
    N pat x = 1 + ∑ y ∈ children pat x, N pat y := by
  classical
  have hset : desc pat x =
      ↑(insert x ((children pat x).biUnion fun y => (hfin y).toFinset)) := by
    ext w
    rw [mem_desc_iff]
    simp only [Finset.coe_insert, Finset.coe_biUnion, Set.Finite.coe_toFinset,
      Set.mem_insert_iff, Set.mem_iUnion, Finset.mem_coe, exists_prop]
  have hx : x ∉ (children pat x).biUnion fun y => (hfin y).toFinset := by
    simp only [Finset.mem_biUnion, Set.Finite.mem_toFinset, not_exists, not_and]
    exact fun y hy => not_mem_desc_child pat (Finset.mem_filter.1 hy).2
  have hdisj : (children pat x : Set (Pt 2)).PairwiseDisjoint fun y => (hfin y).toFinset := by
    intro y hy y' hy' hne
    rw [Function.onFun, Finset.disjoint_left]
    intro w hw hw'
    simp only [Set.Finite.mem_toFinset] at hw hw'
    exact desc_disjoint pat (Finset.mem_filter.1 hy).2 (Finset.mem_filter.1 hy').2 hne hw hw'
  rw [N, hset, Set.ncard_coe_finset, Finset.card_insert_of_notMem hx, Finset.card_biUnion hdisj,
    add_comm]
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [N, Set.ncard_eq_toFinset_card _ (hfin y)]

lemma par_notMem_children (pat : Pt 2 → Bool) (x : Pt 2) : par pat x ∉ children pat x := by
  intro h
  exact not_par_par pat (Finset.mem_filter.1 h).2 rfl

lemma filter_par (pat : Pt 2 → Bool) (x : Pt 2) :
    (nbrs x).filter (fun y => par pat x = y ∨ par pat y = x) =
      insert (par pat x) (children pat x) := by
  ext y
  simp only [Finset.mem_filter, Finset.mem_insert, children]
  constructor
  · rintro ⟨hy, rfl | h⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨hy, h⟩
  · rintro (rfl | ⟨hy, h⟩)
    · exact ⟨par_mem_nbrs pat x, Or.inl rfl⟩
    · exact ⟨hy, Or.inr h⟩

lemma filter_opp (pat : Pt 2 → Bool) (x : Pt 2) :
    (nbrs x).filter (fun y => sgn pat y ≠ sgn pat x) =
      (nbrs x).filter (fun y => ¬(par pat x = y ∨ par pat y = x)) :=
  Finset.filter_congr fun y hy => by rw [ne_comm, ne_eq, sgn_eq_iff pat hy]

lemma card_children_add (pat : Pt 2 → Bool) (x : Pt 2) :
    (children pat x).card + 1 +
      ((nbrs x).filter fun y => sgn pat y ≠ sgn pat x).card = 4 := by
  have h := Finset.card_filter_add_card_filter_not (s := nbrs x)
    (fun y => par pat x = y ∨ par pat y = x)
  rw [filter_par, ← filter_opp, Finset.card_insert_of_notMem (par_notMem_children pat x),
    card_nbrs] at h
  exact h

/-- `x` has `3 - c(x)` neighbours `y` with `σ(y) ≠ σ(x)`. -/
lemma card_opp (pat : Pt 2 → Bool) (x : Pt 2) :
    ((nbrs x).filter fun y => sgn pat y ≠ sgn pat x).card = 3 - (children pat x).card := by
  have := card_children_add pat x
  omega

/-! ## Conductances and harmonicity -/

lemma edgeA_symm (pat : Pt 2 → Bool) (x y : Pt 2) : edgeA pat x y = edgeA pat y x := by
  unfold edgeA
  by_cases h1 : par pat x = y
  · have h2 : par pat y ≠ x := fun h => not_par_par pat h h1
    rw [if_pos h1, if_neg h2, if_pos h1]
  · by_cases h2 : par pat y = x
    · rw [if_neg h1, if_pos h2, if_pos h2]
    · rw [if_neg h1, if_neg h2, if_neg h2, if_neg h1, add_comm]

private lemma frac_mem {a b : ℕ} (hab : a + 1 ≤ b) :
    0 < (2 * (a : ℝ) + 1) / ((b : ℝ) ^ 2 - (a : ℝ) ^ 2) ∧
      (2 * (a : ℝ) + 1) / ((b : ℝ) ^ 2 - (a : ℝ) ^ 2) ≤ 1 := by
  have hab' : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hd : 2 * (a : ℝ) + 1 ≤ (b : ℝ) ^ 2 - (a : ℝ) ^ 2 := by nlinarith
  have h0 : 0 < 2 * (a : ℝ) + 1 := by positivity
  exact ⟨div_pos h0 (by linarith), (div_le_one (by linarith)).2 hd⟩

/-- The conductances lie in `(0, 1]`. -/
lemma edgeA_mem (pat : Pt 2 → Bool) (hfin : ∀ y, (desc pat y).Finite) (x y : Pt 2) :
    0 < edgeA pat x y ∧ edgeA pat x y ≤ 1 := by
  unfold edgeA
  by_cases h1 : par pat x = y
  · rw [if_pos h1]; exact frac_mem (h1 ▸ N_lt_par pat hfin x)
  · rw [if_neg h1]
    by_cases h2 : par pat y = x
    · rw [if_pos h2]; exact frac_mem (h2 ▸ N_lt_par pat hfin y)
    · rw [if_neg h2]
      have ha : (1 : ℝ) ≤ N pat x := by exact_mod_cast N_pos pat hfin x
      have hb : (1 : ℝ) ≤ N pat y := by exact_mod_cast N_pos pat hfin y
      refine ⟨by positivity, (div_le_one (by positivity)).2 ?_⟩
      nlinarith

lemma cond_eq (pat : Pt 2 → Bool) (hfin : ∀ y, (desc pat y).Finite) (x : Pt 2) (j : Fin 2) :
    cond pat x j = edgeA pat x (x + unitVec j) := by
  unfold cond; rw [if_pos (edgeA_mem pat hfin _ _)]

/-- One term of `σ(x) Σ_y a(x, y)(h(y) - h(x))`: `2𝒟(x) + 1` for the parent, `-(2𝒟(y) + 1)` for a
child `y`, and `-1` for a neighbour of the other sign. -/
lemma term_eq (pat : Pt 2 → Bool) (hfin : ∀ y, (desc pat y).Finite) {x y : Pt 2}
    (hy : y ∈ nbrs x) :
    (sgn pat x : ℝ) * (edgeA pat x y * (hgt pat y - hgt pat x)) =
      if par pat x = y then 2 * (N pat x : ℝ) + 1
      else if par pat y = x then -(2 * (N pat y : ℝ) + 1) else -1 := by
  have hs : (sgn pat x : ℝ) * sgn pat x = 1 := by exact_mod_cast sgn_mul_self pat x
  unfold edgeA hgt
  by_cases h1 : par pat x = y
  · have hsy : sgn pat y = sgn pat x := ((sgn_eq_iff pat hy).2 (Or.inl h1)).symm
    have hlt : (N pat x : ℝ) + 1 ≤ N pat y := by exact_mod_cast h1 ▸ N_lt_par pat hfin x
    have hne : (N pat y : ℝ) ^ 2 - (N pat x : ℝ) ^ 2 ≠ 0 := by
      have := Nat.cast_nonneg (α := ℝ) (N pat x); nlinarith
    rw [if_pos h1, if_pos h1, hsy]
    calc (sgn pat x : ℝ) * ((2 * (N pat x : ℝ) + 1) / ((N pat y : ℝ) ^ 2 - (N pat x : ℝ) ^ 2) *
          ((sgn pat x : ℝ) * (N pat y : ℝ) ^ 2 - (sgn pat x : ℝ) * (N pat x : ℝ) ^ 2))
        = ((sgn pat x : ℝ) * sgn pat x) * ((2 * (N pat x : ℝ) + 1) /
            ((N pat y : ℝ) ^ 2 - (N pat x : ℝ) ^ 2) * ((N pat y : ℝ) ^ 2 - (N pat x : ℝ) ^ 2)) := by
          ring
      _ = 2 * (N pat x : ℝ) + 1 := by rw [hs, one_mul, div_mul_cancel₀ _ hne]
  · by_cases h2 : par pat y = x
    · have hsy : sgn pat y = sgn pat x := ((sgn_eq_iff pat hy).2 (Or.inr h2)).symm
      have hlt : (N pat y : ℝ) + 1 ≤ N pat x := by exact_mod_cast h2 ▸ N_lt_par pat hfin y
      have hne : (N pat x : ℝ) ^ 2 - (N pat y : ℝ) ^ 2 ≠ 0 := by
        have := Nat.cast_nonneg (α := ℝ) (N pat y); nlinarith
      rw [if_neg h1, if_pos h2, if_neg h1, if_pos h2, hsy]
      calc (sgn pat x : ℝ) * ((2 * (N pat y : ℝ) + 1) / ((N pat x : ℝ) ^ 2 - (N pat y : ℝ) ^ 2) *
            ((sgn pat x : ℝ) * (N pat y : ℝ) ^ 2 - (sgn pat x : ℝ) * (N pat x : ℝ) ^ 2))
          = -(((sgn pat x : ℝ) * sgn pat x) * ((2 * (N pat y : ℝ) + 1) /
              ((N pat x : ℝ) ^ 2 - (N pat y : ℝ) ^ 2) *
                ((N pat x : ℝ) ^ 2 - (N pat y : ℝ) ^ 2))) := by ring
        _ = -(2 * (N pat y : ℝ) + 1) := by rw [hs, one_mul, div_mul_cancel₀ _ hne]
    · have hne : sgn pat x ≠ sgn pat y := fun h => by
        rcases (sgn_eq_iff pat hy).1 h with h | h
        · exact h1 h
        · exact h2 h
      have hsy : sgn pat y = -sgn pat x := by
        rcases sgn_cases pat x with hx | hx <;> rcases sgn_cases pat y with hy' | hy' <;> omega
      have hpos : (N pat x : ℝ) ^ 2 + (N pat y : ℝ) ^ 2 ≠ 0 := by
        have ha : (1 : ℝ) ≤ N pat x := by exact_mod_cast N_pos pat hfin x
        positivity
      rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2, hsy, Int.cast_neg]
      calc (sgn pat x : ℝ) * (1 / ((N pat x : ℝ) ^ 2 + (N pat y : ℝ) ^ 2) *
            (-(sgn pat x : ℝ) * (N pat y : ℝ) ^ 2 - (sgn pat x : ℝ) * (N pat x : ℝ) ^ 2))
          = -(((sgn pat x : ℝ) * sgn pat x) * (1 / ((N pat x : ℝ) ^ 2 + (N pat y : ℝ) ^ 2) *
              ((N pat x : ℝ) ^ 2 + (N pat y : ℝ) ^ 2))) := by ring
        _ = -1 := by rw [hs, one_mul, div_mul_cancel₀ _ hpos]

/-- `h = σ𝒟²` is harmonic for the conductances of Step 2:
`σ(x) Σ_y a(x, y)(h(y) - h(x)) = 2𝒟(x) + 1 - Σ_{p(y)=x} (2𝒟(y) + 1) - (3 - c(x)) = 0`. -/
lemma harmonic (pat : Pt 2 → Bool) (hfin : ∀ y, (desc pat y).Finite) :
    CHarmonic (cond pat) (hgt pat) := by
  intro x
  have hc : ∀ j : Fin 2, cond pat (x - unitVec j) j = edgeA pat x (x - unitVec j) := fun j => by
    rw [cond_eq pat hfin, sub_add_cancel, edgeA_symm]
  have h1 : condLap (cond pat) (hgt pat) x =
      ∑ y ∈ nbrs x, edgeA pat x y * (hgt pat y - hgt pat x) := by
    rw [sum_nbrs]; unfold condLap
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [cond_eq pat hfin, hc]
  rw [h1]
  have hs : (sgn pat x : ℝ) ≠ 0 := by
    rcases sgn_cases pat x with h | h <;> rw [h] <;> norm_num
  refine (mul_eq_zero.1 ?_).resolve_left hs
  rw [Finset.mul_sum, Finset.sum_congr rfl fun y hy => term_eq pat hfin hy,
    ← Finset.sum_filter_add_sum_filter_not (nbrs x) (fun y => par pat x = y ∨ par pat y = x),
    filter_par, ← filter_opp, Finset.sum_insert (par_notMem_children pat x), if_pos rfl]
  have hch : ∀ y ∈ children pat x, (if par pat x = y then 2 * (N pat x : ℝ) + 1
      else if par pat y = x then -(2 * (N pat y : ℝ) + 1) else -1) =
        -(2 * (N pat y : ℝ) + 1) := fun y hy => by
    have h2 := (Finset.mem_filter.1 hy).2
    rw [if_neg (not_par_par pat h2), if_pos h2]
  have hopp : ∀ y ∈ (nbrs x).filter (fun y => sgn pat y ≠ sgn pat x),
      (if par pat x = y then 2 * (N pat x : ℝ) + 1
        else if par pat y = x then -(2 * (N pat y : ℝ) + 1) else -1) = -1 := fun y hy => by
    obtain ⟨hy, hne⟩ := Finset.mem_filter.1 hy
    have h3 : ¬(par pat x = y ∨ par pat y = x) := by
      rw [← sgn_eq_iff pat hy]; exact fun h => hne h.symm
    push Not at h3
    rw [if_neg h3.1, if_neg h3.2]
  rw [Finset.sum_congr rfl hch, Finset.sum_congr rfl hopp]
  have hcard := card_children_add pat x
  have hopp' : (((nbrs x).filter fun y => sgn pat y ≠ sgn pat x).card : ℝ) =
      3 - (children pat x).card := by
    rw [card_opp, Nat.cast_sub (by omega)]; norm_num
  have hN : (N pat x : ℝ) = 1 + ∑ y ∈ children pat x, (N pat y : ℝ) := by
    exact_mod_cast N_eq pat hfin x
  simp only [Finset.sum_neg_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, mul_one, hopp']
  linarith

/-! ## Translations by `2ℤ²` -/

lemma blk_sh (x t : Pt 2) : blk (x + (2 : ℤ) • t) = blk x + t := by
  funext i; simp only [blk, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; omega

lemma mod_sh (x t : Pt 2) (i : Fin 2) : (x + (2 : ℤ) • t) i % 2 = x i % 2 := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; omega

lemma dir_sh (pat : Pt 2 → Bool) (t x : Pt 2) :
    dir pat (x + (2 : ℤ) • t) = dir (shPat t pat) x := by
  unfold dir shPat; rw [blk_sh, mod_sh, mod_sh]

lemma par_sh (pat : Pt 2 → Bool) (t x : Pt 2) :
    par pat (x + (2 : ℤ) • t) = par (shPat t pat) x + (2 : ℤ) • t := by
  rw [par, par, dir_sh]; abel

lemma iter_sh (pat : Pt 2 → Bool) (t x : Pt 2) (k : ℕ) :
    (par pat)^[k] (x + (2 : ℤ) • t) = (par (shPat t pat))^[k] x + (2 : ℤ) • t := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, par_sh]

lemma mem_desc_sh (pat : Pt 2 → Bool) (t x w : Pt 2) :
    w + (2 : ℤ) • t ∈ desc pat (x + (2 : ℤ) • t) ↔ w ∈ desc (shPat t pat) x := by
  simp only [desc, Set.mem_setOf_eq, iter_sh, add_left_inj]

lemma desc_sh (pat : Pt 2 → Bool) (t x : Pt 2) :
    desc pat (x + (2 : ℤ) • t) = (· + (2 : ℤ) • t) '' desc (shPat t pat) x := by
  ext w
  constructor
  · intro hw
    refine ⟨w - (2 : ℤ) • t, ?_, sub_add_cancel _ _⟩
    rw [← mem_desc_sh pat t, sub_add_cancel]; exact hw
  · rintro ⟨v, hv, rfl⟩; exact (mem_desc_sh pat t x v).2 hv

lemma N_sh (pat : Pt 2 → Bool) (t x : Pt 2) : N pat (x + (2 : ℤ) • t) = N (shPat t pat) x := by
  rw [N, N, desc_sh, Set.ncard_image_of_injective _ (add_left_injective _)]

lemma sgn_sh (pat : Pt 2 → Bool) (t x : Pt 2) :
    sgn pat (x + (2 : ℤ) • t) = sgn (shPat t pat) x := by
  rw [sgn, sgn, dir_sh]

lemma hgt_sh (pat : Pt 2 → Bool) (t x : Pt 2) :
    hgt pat (x + (2 : ℤ) • t) = hgt (shPat t pat) x := by
  rw [hgt, hgt, sgn_sh, N_sh]

lemma edgeA_sh (pat : Pt 2 → Bool) (t x y : Pt 2) :
    edgeA pat (x + (2 : ℤ) • t) (y + (2 : ℤ) • t) = edgeA (shPat t pat) x y := by
  simp only [edgeA, par_sh, N_sh, add_left_inj]

lemma cond_sh (pat : Pt 2 → Bool) (t x : Pt 2) (j : Fin 2) :
    cond pat (x + (2 : ℤ) • t) j = cond (shPat t pat) x j := by
  have e : x + (2 : ℤ) • t + unitVec j = (x + unitVec j) + (2 : ℤ) • t := by abel
  simp only [cond, e, edgeA_sh]

lemma desc_finite_sh (pat : Pt 2 → Bool) (t : Pt 2) (hfin : ∀ y, (desc pat y).Finite) (x : Pt 2) :
    (desc (shPat t pat) x).Finite := by
  have := hfin (x + (2 : ℤ) • t)
  rw [desc_sh] at this
  exact (Set.finite_image_iff (add_left_injective _).injOn).1 this

lemma patOf_shL (t : Pt 2) (L : Labels) : patOf (shL t L) = shPat t (patOf L) := rfl

/-! ## Step 1: the barriers -/

/-- The larger of the two labels of a block does not decrease along arrows: an arrow that leaves a
block stays in its row of blocks if the row label of the block is larger, and in its column of
blocks otherwise. -/
lemma bmax_par (L : Labels) (w : Pt 2) : bmax L (blk w) ≤ bmax L (blk (par (patOf L) w)) := by
  unfold bmax
  by_cases hH : L (0, blk w 0) < L (1, blk w 1)
  · have hp : patOf L (blk w) = true := by simp [patOf, hH]
    have h1 : blk (par (patOf L) w) 1 = blk w 1 := by
      simp only [par, dir, hp, if_true]
      split_ifs <;> simp [Dir.vec, blk]
    rw [h1, max_eq_right hH.le]; exact le_max_right _ _
  · have hp : patOf L (blk w) = false := by simp [patOf, hH]
    have h0 : blk (par (patOf L) w) 0 = blk w 0 := by
      simp only [par, dir, hp, Bool.false_eq_true, if_false]
      split_ifs <;> simp [Dir.vec, blk]
    rw [h0, max_eq_left (not_lt.1 hH)]; exact le_max_left _ _

lemma blk_par_near (pat : Pt 2 → Bool) (w : Pt 2) (i : Fin 2) :
    blk w i ≤ blk (par pat w) i + 1 ∧ blk (par pat w) i ≤ blk w i + 1 := by
  simp only [par, blk, Pi.add_apply]
  cases dir pat w <;> fin_cases i <;> simp [Dir.vec] <;> omega

lemma bmax_iter (L : Labels) (k : ℕ) (w : Pt 2) :
    bmax L (blk w) ≤ bmax L (blk ((par (patOf L))^[k] w)) := by
  induction k generalizing w with
  | zero => exact le_rfl
  | succ k ih => rw [Function.iterate_succ_apply]; exact (bmax_par L w).trans (ih _)

/-- Every descendant of `x` lies in the rectangle enclosed by rows and columns of blocks, on the four
sides of the block of `x`, whose labels exceed the larger label of that block: along a path of
arrows that meets them, the larger label exceeds it from then on. -/
lemma desc_finite_of_barriers (L : Labels) (x : Pt 2) {i₁ i₂ j₁ j₂ : ℤ}
    (hi₁ : i₁ < blk x 0) (hi₂ : blk x 0 < i₂) (hj₁ : j₁ < blk x 1) (hj₂ : blk x 1 < j₂)
    (hL₁ : bmax L (blk x) < L (0, i₁)) (hL₂ : bmax L (blk x) < L (0, i₂))
    (hL₃ : bmax L (blk x) < L (1, j₁)) (hL₄ : bmax L (blk x) < L (1, j₂)) :
    (desc (patOf L) x).Finite := by
  have hbox : ∀ (k : ℕ) (w : Pt 2), (par (patOf L))^[k] w = x →
      i₁ < blk w 0 ∧ blk w 0 < i₂ ∧ j₁ < blk w 1 ∧ blk w 1 < j₂ := by
    intro k
    induction k with
    | zero => intro w hw; subst hw; exact ⟨hi₁, hi₂, hj₁, hj₂⟩
    | succ k ih =>
      intro w hw
      have hle : bmax L (blk w) ≤ bmax L (blk x) := hw ▸ bmax_iter L (k + 1) w
      rw [Function.iterate_succ_apply] at hw
      obtain ⟨a1, a2, a3, a4⟩ := ih _ hw
      have n0 := blk_par_near (patOf L) w 0
      have n1 := blk_par_near (patOf L) w 1
      have c0 : L (0, blk w 0) ≤ bmax L (blk x) := (le_max_left _ _).trans hle
      have c1 : L (1, blk w 1) ≤ bmax L (blk x) := (le_max_right _ _).trans hle
      refine ⟨?_, ?_, ?_, ?_⟩
      · by_contra hc
        have he : blk w 0 = i₁ := by omega
        rw [he] at c0; exact absurd (hL₁.trans_le c0) (lt_irrefl _)
      · by_contra hc
        have he : blk w 0 = i₂ := by omega
        rw [he] at c0; exact absurd (hL₂.trans_le c0) (lt_irrefl _)
      · by_contra hc
        have he : blk w 1 = j₁ := by omega
        rw [he] at c1; exact absurd (hL₃.trans_le c1) (lt_irrefl _)
      · by_contra hc
        have he : blk w 1 = j₂ := by omega
        rw [he] at c1; exact absurd (hL₄.trans_le c1) (lt_irrefl _)
  refine (Set.finite_Icc (![2 * i₁, 2 * j₁] : Pt 2) ![2 * i₂ + 1, 2 * j₂ + 1]).subset ?_
  rintro w ⟨k, hk⟩
  obtain ⟨a1, a2, a3, a4⟩ := hbox k w hk
  simp only [blk] at a1 a2 a3 a4
  refine ⟨fun i => ?_, fun i => ?_⟩ <;> fin_cases i <;> simp <;> omega

end StationaryHarmonic.Elliptic.Sharp
