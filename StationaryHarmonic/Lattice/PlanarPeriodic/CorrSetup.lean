import StationaryHarmonic.Lattice.PlanarPeriodic.Basic

/-!
# Harmonic coordinates on a periodic graph: the setting

Every vertex is `x = τ_{zc x} (rep x)` for a unique translation `zc x` and a representative
`rep x`, chosen once per orbit, so `rep (τ_a x) = rep x` and `zc (τ_a x) = a + zc x`. The darts at
the representatives (`dart0`) index the stationary edge fields: the value of a field at the dart
`(x, y)` in the environment `c` is its value at `dartRep x y` in the environment seen from `x`,
`shiftCond (zc x) c`.
-/

noncomputable section

open Finset

namespace StationaryHarmonic.Lattice.PlanarPeriodic.CorrAux

variable {V : Type} (G : PeriodicPlaneGraph V)

/-- The orbit of a vertex. -/
def orbit (x : V) : Set V := {y | ∃ a, G.shift a x = y}

theorem shift_neg_shift (a : Pt 2) (y : V) : G.shift (-a) (G.shift a y) = y := by
  rw [← G.shift_add, neg_add_cancel, G.shift_zero]

theorem shift_shift_neg (a : Pt 2) (y : V) : G.shift a (G.shift (-a) y) = y := by
  rw [← G.shift_add, add_neg_cancel, G.shift_zero]

theorem orbit_shift (a : Pt 2) (x : V) : orbit G (G.shift a x) = orbit G x := by
  ext y; constructor
  · rintro ⟨b, rfl⟩; exact ⟨b + a, by rw [G.shift_add]⟩
  · rintro ⟨b, rfl⟩; exact ⟨b - a, by rw [← G.shift_add, sub_add_cancel]⟩

theorem exists_rep (x : V) : ∃ v ∈ G.representatives, v ∈ orbit G x := by
  obtain ⟨v, hv, a, rfl⟩ := G.covers x
  exact ⟨v, hv, -a, shift_neg_shift G a v⟩

/-- A chosen representative of a set meeting the representatives. -/
def canon (S : Set V) (h : ∃ v ∈ G.representatives, v ∈ S) : V := Classical.choose h

/-- The representative of the orbit of `x`. -/
def rep (x : V) : V := canon G (orbit G x) (exists_rep G x)

theorem rep_mem (x : V) : rep G x ∈ G.representatives :=
  (Classical.choose_spec (exists_rep G x)).1

theorem rep_orbit (x : V) : rep G x ∈ orbit G x :=
  (Classical.choose_spec (exists_rep G x)).2

theorem canon_congr {S T : Set V} (hST : S = T) (h : ∃ v ∈ G.representatives, v ∈ S)
    (h' : ∃ v ∈ G.representatives, v ∈ T) : canon G S h = canon G T h' := by
  subst hST; rfl

theorem rep_shift (a : Pt 2) (x : V) : rep G (G.shift a x) = rep G x :=
  canon_congr G (orbit_shift G a x) _ _

/-- The translation is determined by its effect on one vertex (the action is free). -/
theorem shift_inj {z z' : Pt 2} {r : V} (h : G.shift z r = G.shift z' r) : z = z' := by
  have h1 := congrArg G.pos h
  rw [G.pos_shift, G.pos_shift, add_right_inj] at h1
  have h2 := G.period.injective h1
  funext i
  exact_mod_cast congrFun h2 i

theorem exists_zc (x : V) : ∃ z, G.shift z (rep G x) = x := by
  obtain ⟨a, ha⟩ := rep_orbit G x
  exact ⟨-a, by rw [← ha, shift_neg_shift]⟩

/-- The translation taking the representative of `x` to `x`. -/
def zc (x : V) : Pt 2 := Classical.choose (exists_zc G x)

theorem shift_zc (x : V) : G.shift (zc G x) (rep G x) = x := Classical.choose_spec (exists_zc G x)

theorem zc_unique {x : V} {z : Pt 2} (h : G.shift z (rep G x) = x) : z = zc G x :=
  shift_inj G (h.trans (shift_zc G x).symm)

theorem zc_shift (a : Pt 2) (x : V) : zc G (G.shift a x) = a + zc G x := by
  symm; apply zc_unique
  rw [rep_shift, G.shift_add, shift_zc]

theorem shift_neg_zc (x : V) : G.shift (-(zc G x)) x = rep G x := by
  have := shift_neg_shift G (zc G x) (rep G x)
  rwa [shift_zc] at this

theorem rep_rep (x : V) : rep G (rep G x) = rep G x :=
  calc rep G (rep G x) = rep G (G.shift (-(zc G x)) x) := by rw [shift_neg_zc]
    _ = rep G x := rep_shift G _ x

theorem zc_rep (x : V) : zc G (rep G x) = 0 := by
  symm; apply zc_unique; rw [G.shift_zero, rep_rep]

open Classical in
/-- The representatives, one per orbit. -/
def R₀ : Finset V := G.representatives.image (rep G)

theorem rep_mem_R₀ (x : V) : rep G x ∈ R₀ G := by
  classical
  rw [R₀, Finset.mem_image]
  exact ⟨rep G x, rep_mem G x, rep_rep G x⟩

theorem rep_of_mem_R₀ {r : V} (hr : r ∈ R₀ G) : rep G r = r := by
  classical
  rw [R₀, Finset.mem_image] at hr
  obtain ⟨v, -, rfl⟩ := hr
  exact rep_rep G v

theorem zc_of_mem_R₀ {r : V} (hr : r ∈ R₀ G) : zc G r = 0 := by
  rw [← rep_of_mem_R₀ G hr]; exact zc_rep G r

open Classical in
/-- The darts at the representatives. -/
def D0 : Finset (V × V) :=
  (R₀ G).biUnion fun r => (G.graph.neighborFinset r).image fun w => (r, w)

theorem mem_D0 {d : V × V} : d ∈ D0 G ↔ d.1 ∈ R₀ G ∧ G.graph.Adj d.1 d.2 := by
  classical
  simp only [D0, Finset.mem_biUnion, Finset.mem_image, SimpleGraph.mem_neighborFinset]
  constructor
  · rintro ⟨r, hr, w, hw, rfl⟩; exact ⟨hr, hw⟩
  · intro h; exact ⟨d.1, h.1, d.2, h.2, rfl⟩

/-- The darts at the representatives, as a type. -/
abbrev Dart0 := {d : V × V // d ∈ D0 G}

/-- The representative of the dart `(x, y)`. -/
def dartRep (x y : V) : V × V := (rep G x, G.shift (-(zc G x)) y)

theorem dartRep_mem {x y : V} (h : G.graph.Adj x y) : dartRep G x y ∈ D0 G := by
  rw [mem_D0]
  refine ⟨rep_mem_R₀ G x, ?_⟩
  show G.graph.Adj (rep G x) (G.shift (-(zc G x)) y)
  rw [← shift_neg_zc G x, G.shift_adj]; exact h

theorem dartRep_shift (a : Pt 2) (x y : V) :
    dartRep G (G.shift a x) (G.shift a y) = dartRep G x y := by
  simp only [dartRep, rep_shift, zc_shift, Prod.mk.injEq, true_and]
  rw [← G.shift_add, show -(a + zc G x) + a = -(zc G x) by abel]

theorem dartRep_of_mem {d : V × V} (hd : d ∈ D0 G) : dartRep G d.1 d.2 = d := by
  have h1 := ((mem_D0 G).1 hd).1
  simp only [dartRep, rep_of_mem_R₀ G h1, zc_of_mem_R₀ G h1, neg_zero, G.shift_zero]

/-! ### Environments -/

/-- The environments: conductance fields. -/
abbrev Cond (V : Type) := V → V → ℝ

theorem shiftCond_shiftCond (z z' : Pt 2) (c : Cond V) :
    shiftCond G z (shiftCond G z' c) = shiftCond G (z + z') c := by
  funext x y; simp only [shiftCond, ← G.shift_add, add_comm z z']

@[simp] theorem shiftCond_zero (c : Cond V) : shiftCond G 0 c = c := by
  funext x y; simp only [shiftCond, G.shift_zero]

theorem measurable_shiftCond (z : Pt 2) : Measurable (shiftCond G z : Cond V → Cond V) :=
  measurable_pi_lambda _ fun _ => measurable_pi_lambda _ fun _ =>
    (measurable_pi_apply _).comp (measurable_pi_apply _)

open Classical in
/-- The value at the dart `(x, y)` of a stationary edge field `F` in the environment `c`. -/
def fieldAt (F : Cond V × Dart0 G → ℝ) (c : Cond V) (x y : V) : ℝ :=
  if h : G.graph.Adj x y then F (shiftCond G (zc G x) c, ⟨dartRep G x y, dartRep_mem G h⟩) else 0

theorem fieldAt_shift (F : Cond V × Dart0 G → ℝ) (a : Pt 2) (c : Cond V) (x y : V) :
    fieldAt G F c (G.shift a x) (G.shift a y) = fieldAt G F (shiftCond G a c) x y := by
  by_cases h : G.graph.Adj x y
  · have h' : G.graph.Adj (G.shift a x) (G.shift a y) := (G.shift_adj a x y).2 h
    simp only [fieldAt, dif_pos h, dif_pos h', shiftCond_shiftCond, zc_shift]
    rw [add_comm a (zc G x)]
    congr 2
    exact Subtype.ext (dartRep_shift G a x y)
  · have h' : ¬ G.graph.Adj (G.shift a x) (G.shift a y) := fun h' => h ((G.shift_adj a x y).1 h')
    simp only [fieldAt, dif_neg h, dif_neg h']

end StationaryHarmonic.Lattice.PlanarPeriodic.CorrAux
