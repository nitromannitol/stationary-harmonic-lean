import StationaryHarmonic.Lattice.Defs

/-!
# Winding numbers of closed lattice walks (for Lemma 5.4, Step 2)

Helper file of `StationaryHarmonic/Lattice/Polygon.lean`, imported only there. The numbers in this file (Lemma 5.4) are those of the text this proof was first written from, not of the paper.

The definitions `steps`, `stepWind`, `wind`, `dbl`, the unit steps `UnitStep` (Lattice-Probability's
`IsUnit`, renamed so as not to clash with Mathlib's `IsUnit`) and the lemmas `sum_steps_sub`,
`sum_steps_sub_closed`, `mem_steps`, `steps_unit`, `sum_map_sub'`, `sum_map_indicator` are copied, with
small adaptations, from nitromannitol/Lattice-Probability, commit `0b69942`
(`LatticeProb/Lattice/Planar/Winding.lean`, `LatticeProb/Lattice/Planar/DoubledCurve.lean`,
`LatticeProb/Lattice/Planar/DualGeom.lean`; themselves adapted from nitromannitol/rotor-23, Apache-2.0,
copyright 2026 Ahmed Bou-Rabee and Yuval Peres).

`wind c y` is the winding number of the closed walk `c` about the centre `y + (1/2, 1/2)` of the unit
cell with lower left corner `y` (the signed number of crossings of the eastward ray at height
`y.2 + 1/2`). The two crossing formulas `wind_sub_right` and `wind_sub_up` say that the winding numbers
of two adjacent cells differ by the signed number of traversals of their common edge by `c`.

`walks_meet` is the planar fact of Step 2 of the proof of Lemma 5.4, for the face `[0, 1]²`: a walk of
lattice edges from `(0,0)` to `(1,1)` and a walk of lattice edges from `(1,0)` to `(0,1)` share a site.
Proof: if not, the closed polygon formed by the first walk `p` and the diagonal from `(1,1)` to `(0,0)`
is, in the doubled lattice, the closed walk `dbl p ++ [(2,1), (1,1), (1,0), (0,0)]` (the diagonal
becomes a staircase through the face centre `(1,1)`). Its winding number is constant along the doubled
second walk, which meets neither `p` nor the face, but differs by one at its two ends: the other
diagonal crosses the polygon exactly once (the step `(2,1) → (1,1)`).
-/

namespace StationaryHarmonic.Lattice.PolygonAux

/-- A site of the square lattice `ℤ²` (Lattice-Probability's `Site`). -/
abbrev Site := ℤ × ℤ

/-- The four unit steps (Lattice-Probability's `IsUnit`). -/
def UnitStep (d : Site) : Prop := d = (1, 0) ∨ d = (-1, 0) ∨ d = (0, 1) ∨ d = (0, -1)

/-- The steps of a walk: the consecutive pairs. -/
def steps (c : List Site) : List (Site × Site) := c.zip c.tail

/-- The signed crossing of the eastward ray from `y` (at height `y.2 + 1/2`) by the step `s`. -/
def stepWind (y : Site) (s : Site × Site) : ℤ :=
  if s.1.1 = s.2.1 ∧ y.1 < s.1.1 ∧ min s.1.2 s.2.2 = y.2 then s.2.2 - s.1.2 else 0

/-- The winding number of the closed walk `c` about the centre of the cell `y + [0, 1]²`. -/
def wind (c : List Site) (y : Site) : ℤ := ((steps c).map (stepWind y)).sum

/-- The doubled walk: the sites doubled, with the midpoints of the steps inserted. -/
def dbl : List Site → List Site
  | [] => []
  | [a] => [a + a]
  | a :: b :: l => (a + a) :: (a + b) :: dbl (b :: l)

theorem steps_cons_cons (a b : Site) (l : List Site) :
    steps (a :: b :: l) = (a, b) :: steps (b :: l) := rfl

theorem unitStep_iff {a1 a2 b1 b2 : ℤ} : UnitStep ((b1, b2) - (a1, a2)) ↔
    (b1 = a1 + 1 ∧ b2 = a2) ∨ (b1 = a1 - 1 ∧ b2 = a2) ∨ (b1 = a1 ∧ b2 = a2 + 1) ∨
      (b1 = a1 ∧ b2 = a2 - 1) := by
  simp only [UnitStep, Prod.mk_sub_mk, Prod.mk.injEq]
  omega

/-- Telescoping along a walk. -/
theorem sum_steps_sub (g : Site → ℤ) : ∀ (a : Site) (l : List Site),
    ((steps (a :: l)).map (fun s => g s.2 - g s.1)).sum = g ((a :: l).getLast (by simp)) - g a
  | a, [] => by simp [steps]
  | a, b :: l => by
    rw [steps_cons_cons, List.map_cons, List.sum_cons, sum_steps_sub g b l]
    simp only [List.getLast_cons_cons]
    ring

/-- Telescoping along a closed walk. -/
theorem sum_steps_sub_closed {c : List Site} (hne : c ≠ []) (hcl : c.head? = c.getLast?)
    (g : Site → ℤ) : ((steps c).map (fun s => g s.2 - g s.1)).sum = 0 := by
  rcases c with _ | ⟨a, l⟩
  · exact absurd rfl hne
  rw [sum_steps_sub g a l]
  rw [List.head?_cons, List.getLast?_eq_some_getLast (by simp)] at hcl
  simp only [Option.some.injEq] at hcl
  rw [← hcl, sub_self]

theorem mem_steps {c : List Site} {s : Site × Site} (hs : s ∈ steps c) : s.1 ∈ c ∧ s.2 ∈ c := by
  unfold steps at hs
  obtain ⟨i, hi, hs'⟩ := List.mem_iff_getElem.1 hs
  rw [List.getElem_zip] at hs'
  subst hs'
  simp only [List.length_zip, List.length_tail, lt_min_iff] at hi
  refine ⟨List.getElem_mem _, ?_⟩
  rw [List.getElem_tail]
  exact List.getElem_mem _

/-- The steps of a walk of unit steps are unit steps. -/
theorem steps_unit {c : List Site} (hch : c.IsChain (fun a b => UnitStep (b - a)))
    {s : Site × Site} (hs : s ∈ steps c) : UnitStep (s.2 - s.1) := by
  unfold steps at hs
  obtain ⟨i, hi, hs'⟩ := List.mem_iff_getElem.1 hs
  rw [List.getElem_zip] at hs'
  subst hs'
  simp only [List.length_zip, List.length_tail, lt_min_iff] at hi
  have := List.isChain_iff_getElem.1 hch i (by omega)
  simpa [List.getElem_tail] using this

theorem sum_map_sub' (l : List (Site × Site)) (f g : Site × Site → ℤ) :
    (l.map f).sum - (l.map g).sum = (l.map (fun s => f s - g s)).sum := by
  induction l with
  | nil => simp
  | cons s l ih => simp only [List.map_cons, List.sum_cons]; rw [← ih]; ring

theorem sum_map_indicator (l : List (Site × Site)) (x : Site × Site) :
    (l.map (fun s => if s = x then (1 : ℤ) else 0)).sum = l.count x := by
  induction l with
  | nil => simp
  | cons s l ih =>
    rw [List.map_cons, List.sum_cons, ih, List.count_cons]
    by_cases h : s = x
    · subst h
      simp only [if_true, beq_self_eq_true, Nat.cast_add, Nat.cast_one]
      ring
    · simp only [if_neg h, Nat.cast_add]
      rw [if_neg (by simpa using h)]
      simp

/-! ### Crossing formulas -/

/-- The per-step accounting between the cells `y` and `y + (1, 0)`: only the steps along their common
edge `y + (1, 0) — y + (1, 1)` count. -/
theorem stepWind_sub_right (y : Site) {s : Site × Site} (hu : UnitStep (s.2 - s.1)) :
    stepWind y s - stepWind (y + (1, 0)) s =
      (if s = (y + (1, 0), y + (1, 1)) then (1 : ℤ) else 0) -
        (if s = (y + (1, 1), y + (1, 0)) then (1 : ℤ) else 0) := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := s
  obtain ⟨y1, y2⟩ := y
  rw [unitStep_iff] at hu
  simp only [Prod.mk_add_mk, Prod.mk.injEq, stepWind]
  rcases hu with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ <;> subst h h' <;> split_ifs <;> omega

/-- The winding numbers of the cells `y` and `y + (1, 0)` differ by the signed number of traversals
of their common edge. -/
theorem wind_sub_right {c : List Site} (hch : c.IsChain (fun a b => UnitStep (b - a))) (y : Site) :
    wind c y - wind c (y + (1, 0)) =
      ((steps c).count (y + (1, 0), y + (1, 1)) : ℤ) - (steps c).count (y + (1, 1), y + (1, 0)) := by
  unfold wind
  rw [sum_map_sub', List.map_congr_left (fun s hs => stepWind_sub_right y (steps_unit hch hs)),
    ← sum_map_sub', sum_map_indicator, sum_map_indicator]

/-- The per-step accounting between the cells `y` and `y + (0, 1)`: entries into and exits from the
row `{(x, y.2 + 1) : x ≥ y.1 + 1}`, corrected along the common edge `y + (0, 1) — y + (1, 1)`. -/
theorem stepWind_sub_up (y : Site) {s : Site × Site} (hu : UnitStep (s.2 - s.1)) :
    stepWind y s - stepWind (y + (0, 1)) s =
      ((if y.1 + 1 ≤ s.2.1 ∧ s.2.2 = y.2 + 1 then (1 : ℤ) else 0) -
        (if y.1 + 1 ≤ s.1.1 ∧ s.1.2 = y.2 + 1 then (1 : ℤ) else 0)) +
      ((if s = (y + (1, 1), y + (0, 1)) then (1 : ℤ) else 0) -
        (if s = (y + (0, 1), y + (1, 1)) then (1 : ℤ) else 0)) := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := s
  obtain ⟨y1, y2⟩ := y
  rw [unitStep_iff] at hu
  simp only [Prod.mk_add_mk, Prod.mk.injEq, stepWind]
  rcases hu with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ <;> subst h h' <;> split_ifs <;> omega

/-- The winding numbers of the cells `y` and `y + (0, 1)` differ by the signed number of traversals
of their common edge. -/
theorem wind_sub_up {c : List Site} (hne : c ≠ []) (hcl : c.head? = c.getLast?)
    (hch : c.IsChain (fun a b => UnitStep (b - a))) (y : Site) :
    wind c y - wind c (y + (0, 1)) =
      ((steps c).count (y + (1, 1), y + (0, 1)) : ℤ) - (steps c).count (y + (0, 1), y + (1, 1)) := by
  unfold wind
  rw [sum_map_sub', List.map_congr_left (fun s hs => stepWind_sub_up y (steps_unit hch hs)),
    List.sum_map_add, sum_steps_sub_closed hne hcl
      (fun p => if y.1 + 1 ≤ p.1 ∧ p.2 = y.2 + 1 then (1 : ℤ) else 0),
    ← sum_map_sub', sum_map_indicator, sum_map_indicator, zero_add]

/-! ### The doubled walk -/

theorem dbl_cons (b : Site) : ∀ l : List Site, ∃ r, dbl (b :: l) = (b + b) :: r
  | [] => ⟨[], rfl⟩
  | c :: l => ⟨(b + c) :: dbl (c :: l), rfl⟩

theorem dbl_getLast? : ∀ (c : List Site), (dbl c).getLast? = c.getLast?.map (fun a => a + a)
  | [] => rfl
  | [_] => rfl
  | a :: b :: l => by
    obtain ⟨l', hq⟩ := dbl_cons b l
    have ih := dbl_getLast? (b :: l)
    show ((a + a) :: (a + b) :: dbl (b :: l)).getLast? = _
    rw [hq, List.getLast?_cons_cons, List.getLast?_cons_cons, ← hq, ih, List.getLast?_cons_cons]

/-- The doubled walk of a walk of unit steps is a walk of unit steps. -/
theorem dbl_isChain : ∀ {c : List Site}, c.IsChain (fun a b => UnitStep (b - a)) →
    (dbl c).IsChain (fun a b => UnitStep (b - a))
  | [], _ => List.IsChain.nil
  | [_], _ => List.isChain_singleton _
  | a :: b :: l, hc => by
    rw [List.isChain_cons_cons] at hc
    have ih := dbl_isChain hc.2
    obtain ⟨r, hr⟩ := dbl_cons b l
    show ((a + a) :: (a + b) :: dbl (b :: l)).IsChain _
    rw [hr] at ih ⊢
    refine List.IsChain.cons_cons ?_ (List.IsChain.cons_cons ?_ ih)
    · convert hc.1 using 1; abel
    · convert hc.1 using 1; abel

/-- The points of the doubled walk are the doubled sites and the midpoints of the steps, which have
exactly one odd coordinate. -/
theorem mem_dbl_of_isChain : ∀ {c : List Site}, c.IsChain (fun a b => UnitStep (b - a)) →
    ∀ {x : Site}, x ∈ dbl c → (∃ a ∈ c, x = a + a) ∨ (x.1 + x.2) % 2 = 1
  | [], _, x, h => by simp [dbl] at h
  | [a], _, x, h => by
    simp only [dbl, List.mem_singleton] at h
    exact Or.inl ⟨a, List.mem_singleton_self _, h⟩
  | a :: b :: l, hc, x, h => by
    rw [List.isChain_cons_cons] at hc
    simp only [dbl, List.mem_cons] at h
    rcases h with rfl | rfl | h
    · exact Or.inl ⟨a, List.mem_cons_self, rfl⟩
    · right
      have hu := hc.1
      obtain ⟨a1, a2⟩ := a
      obtain ⟨b1, b2⟩ := b
      rw [unitStep_iff] at hu
      simp only [Prod.mk_add_mk]
      omega
    · rcases mem_dbl_of_isChain hc.2 h with ⟨a', ha', rfl⟩ | h'
      · exact Or.inl ⟨a', List.mem_cons_of_mem _ ha', rfl⟩
      · exact Or.inr h'

theorem steps_append : ∀ (L M : List Site) (hL : L ≠ []),
    steps (L ++ M) = steps L ++ steps (L.getLast hL :: M)
  | [], _, h => absurd rfl h
  | [a], M, _ => rfl
  | a :: b :: L, M, _ => by
    rw [List.cons_append, List.cons_append, steps_cons_cons, steps_cons_cons, ← List.cons_append,
      steps_append (b :: L) M (List.cons_ne_nil _ _), List.getLast_cons_cons, List.cons_append]

theorem count_steps_left {c : List Site} {x : Site} (hx : x ∉ c) (y : Site) :
    (steps c).count (x, y) = 0 :=
  List.count_eq_zero_of_not_mem fun h => hx (mem_steps h).1

theorem count_steps_right {c : List Site} {x : Site} (hx : x ∉ c) (y : Site) :
    (steps c).count (y, x) = 0 :=
  List.count_eq_zero_of_not_mem fun h => hx (mem_steps h).2

/-! ### Winding numbers along a doubled walk -/

section Closed

variable {c : List Site} (hne : c ≠ []) (hcl : c.head? = c.getLast?)
  (hch : c.IsChain (fun a b => UnitStep (b - a)))
include hne hcl hch

omit hne hcl in
/-- A horizontal step `a → a + (1, 0)` whose doubled endpoints and the cell centre beside them are off
`c`: the winding numbers at the two doubled endpoints agree. -/
theorem wind_dbl_right {a : Site} (ha : a + a + (1, 1) ∉ c)
    (hb : (a + (1, 0)) + (a + (1, 0)) ∉ c) : wind c (a + a) = wind c ((a + (1, 0)) + (a + (1, 0))) := by
  have h1 := wind_sub_right hch (a + a)
  have h2 := wind_sub_right hch (a + a + (1, 0))
  have e : a + a + (1, 0) + (1, 0) = (a + (1, 0)) + (a + (1, 0)) := by abel
  rw [count_steps_right ha, count_steps_left ha] at h1
  rw [e, count_steps_left hb, count_steps_right hb] at h2
  omega

/-- A vertical step `a → a + (0, 1)` as in `wind_dbl_right`. -/
theorem wind_dbl_up {a : Site} (ha : a + a + (1, 1) ∉ c)
    (hb : (a + (0, 1)) + (a + (0, 1)) ∉ c) : wind c (a + a) = wind c ((a + (0, 1)) + (a + (0, 1))) := by
  have h1 := wind_sub_up hne hcl hch (a + a)
  have h2 := wind_sub_up hne hcl hch (a + a + (0, 1))
  have e : a + a + (0, 1) + (0, 1) = (a + (0, 1)) + (a + (0, 1)) := by abel
  rw [count_steps_left ha, count_steps_right ha] at h1
  rw [e, count_steps_left hb, count_steps_right hb] at h2
  omega

/-- Along a unit step `a → b` with `2a, 2b, 2a + (1,1), 2b + (1,1)` off `c`, the winding numbers at
`2a` and `2b` agree. -/
theorem wind_dbl_adj {a b : Site} (hab : UnitStep (b - a)) (ha : a + a ∉ c) (hb : b + b ∉ c)
    (ha' : a + a + (1, 1) ∉ c) (hb' : b + b + (1, 1) ∉ c) : wind c (a + a) = wind c (b + b) := by
  rcases hab with h | h | h | h <;> rw [sub_eq_iff_eq_add'] at h <;> subst h
  · exact wind_dbl_right hch ha' hb
  · have e : a + (-1, 0) + (1, 0) = a := by ext <;> simp
    have := wind_dbl_right hch (a := a + (-1, 0)) hb' (by rwa [e])
    rw [e] at this
    exact this.symm
  · exact wind_dbl_up hne hcl hch ha' hb
  · have e : a + (0, -1) + (0, 1) = a := by ext <;> simp
    have := wind_dbl_up hne hcl hch (a := a + (0, -1)) hb' (by rwa [e])
    rw [e] at this
    exact this.symm

/-- Along a walk of unit steps whose doubled sites and the cell centres beside them are off `c`, the
winding numbers at the doubled endpoints agree. -/
theorem wind_dbl_walk : ∀ (q : List Site), q.IsChain (fun a b => UnitStep (b - a)) →
    (∀ w ∈ q, w + w ∉ c ∧ w + w + (1, 1) ∉ c) → ∀ a b : Site, q.head? = some a →
      q.getLast? = some b → wind c (a + a) = wind c (b + b)
  | [], _, _, a, b, h, _ => by simp at h
  | [x], _, _, a, b, h1, h2 => by
    simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at h1 h2
    rw [← h1, ← h2]
  | x :: y :: l, hq, hoff, a, b, h1, h2 => by
    simp only [List.head?_cons, Option.some.injEq] at h1
    subst h1
    rw [List.isChain_cons_cons] at hq
    have hx := hoff x List.mem_cons_self
    have hy := hoff y (List.mem_cons_of_mem _ List.mem_cons_self)
    rw [wind_dbl_adj hne hcl hch hq.1 hx.1 hy.1 hx.2 hy.2]
    exact wind_dbl_walk (y :: l) hq.2 (fun w hw => hoff w (List.mem_cons_of_mem _ hw)) y b rfl
      (by rwa [List.getLast?_cons_cons] at h2)

end Closed

/-! ### Step 2 of the proof of Lemma 5.4 for the face `[0, 1]²` -/

/-- A walk of lattice edges from `(0,0)` to `(1,1)` and a walk of lattice edges from `(1,0)` to
`(0,1)` share a site: the closed polygon formed by the first walk and the diagonal of the face
separates `(1,0)` from `(0,1)`. -/
theorem walks_meet (p q : List Site) (hp : p.IsChain (fun a b => UnitStep (b - a)))
    (hq : q.IsChain (fun a b => UnitStep (b - a))) (hp0 : p.head? = some (0, 0))
    (hp2 : p.getLast? = some (1, 1)) (hq1 : q.head? = some (1, 0))
    (hq3 : q.getLast? = some (0, 1)) : ∃ x ∈ p, x ∈ q := by
  by_contra hdis
  push Not at hdis
  have m00 : ((0, 0) : Site) ∈ p := List.mem_of_mem_head? hp0
  have m10 : ((1, 0) : Site) ∈ q := List.mem_of_mem_head? hq1
  have m01 : ((0, 1) : Site) ∈ q := List.mem_of_mem_getLast? hq3
  have hpne : p ≠ [] := List.ne_nil_of_mem m00
  have hdp : dbl p ≠ [] := by
    obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hpne
    obtain ⟨r, hr⟩ := dbl_cons a l
    rw [hr]; exact List.cons_ne_nil _ _
  have hhead : (dbl p).head? = some (0, 0) := by
    obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hpne
    obtain ⟨r, hr⟩ := dbl_cons a l
    simp only [List.head?_cons, Option.some.injEq] at hp0
    rw [hr, hp0]; rfl
  have hlast : (dbl p).getLast? = some (2, 2) := by rw [dbl_getLast?, hp2]; rfl
  have hlast' : (dbl p).getLast hdp = (2, 2) := by
    rw [List.getLast?_eq_some_getLast hdp] at hlast; exact Option.some.inj hlast
  -- the closed polygon, in the doubled lattice
  obtain ⟨C, hC⟩ : ∃ C : List Site, C = dbl p ++ [(2, 1), (1, 1), (1, 0), (0, 0)] := ⟨_, rfl⟩
  have hCne : C ≠ [] := by rw [hC]; simp
  have hCcl : C.head? = C.getLast? := by
    rw [hC, List.head?_append, hhead, List.getLast?_append]; rfl
  have hCch : C.IsChain (fun a b => UnitStep (b - a)) := by
    rw [hC, List.isChain_append]
    refine ⟨dbl_isChain hp, ?_, ?_⟩
    · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true, UnitStep]
      norm_num
    · intro x hx y hy
      rw [hlast, Option.mem_some_iff] at hx
      simp only [List.head?_cons, Option.mem_some_iff] at hy
      subst hx hy
      simp only [UnitStep]; norm_num
  have hstepsC : steps C = steps (dbl p) ++
      [((2, 2), (2, 1)), ((2, 1), (1, 1)), ((1, 1), (1, 0)), ((1, 0), (0, 0))] := by
    rw [hC, steps_append _ _ hdp, hlast']; rfl
  have memC : ∀ x, x ∈ C → (∃ a ∈ p, x = a + a) ∨ (x.1 + x.2) % 2 = 1 ∨ x = (1, 1) := by
    intro x hx
    rw [hC, List.mem_append] at hx
    rcases hx with hx | hx
    · rcases mem_dbl_of_isChain hp hx with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · right; left; norm_num
      · right; right; rfl
      · right; left; norm_num
      · left; exact ⟨(0, 0), m00, rfl⟩
  -- doubled sites off `p` and cell centres other than the face's are off the polygon
  have off1 : ∀ w, w ∉ p → w + w ∉ C := by
    intro w hw hmem
    rcases memC _ hmem with ⟨a, ha, he⟩ | h | h
    · have : w = a := by
        obtain ⟨w1, w2⟩ := w; obtain ⟨a1, a2⟩ := a
        simp only [Prod.mk_add_mk, Prod.mk.injEq] at he
        ext <;> simp <;> omega
      exact hw (this ▸ ha)
    · obtain ⟨w1, w2⟩ := w; simp only [Prod.mk_add_mk] at h; omega
    · obtain ⟨w1, w2⟩ := w; simp only [Prod.mk_add_mk, Prod.mk.injEq] at h; omega
  have off2 : ∀ w, w ≠ (0, 0) → w + w + (1, 1) ∉ C := by
    intro w hw hmem
    rcases memC _ hmem with ⟨a, ha, he⟩ | h | h
    · obtain ⟨w1, w2⟩ := w; obtain ⟨a1, a2⟩ := a
      simp only [Prod.mk_add_mk, Prod.mk.injEq] at he; omega
    · obtain ⟨w1, w2⟩ := w; simp only [Prod.mk_add_mk] at h; omega
    · obtain ⟨w1, w2⟩ := w
      simp only [Prod.mk_add_mk, Prod.mk.injEq, ne_eq] at h hw
      omega
  have h11 : ((1, 1) : Site) ∉ dbl p := by
    intro h
    rcases mem_dbl_of_isChain hp h with ⟨a, _, he⟩ | h
    · obtain ⟨a1, a2⟩ := a
      simp only [Prod.mk_add_mk, Prod.mk.injEq] at he; omega
    · norm_num at h
  -- the winding number is constant along the doubled second walk
  have hconst := wind_dbl_walk hCne hCcl hCch q hq
    (fun w hw => ⟨off1 w (fun h => hdis w h hw), off2 w (fun h => hdis (0, 0) m00 (h ▸ hw))⟩)
    (1, 0) (0, 1) hq1 hq3
  -- but it changes by one across the diagonal
  have e1 := wind_sub_right hCch (1, 0)
  have e2 := wind_sub_up hCne hCcl hCch (1, 0)
  have e3 := wind_sub_right hCch (0, 1)
  have e4 := wind_sub_up hCne hCcl hCch (0, 1)
  rw [count_steps_left (off1 (1, 0) (fun h => hdis _ h m10)),
    count_steps_right (off1 (1, 0) (fun h => hdis _ h m10))] at e1
  rw [count_steps_left (off1 (0, 1) (fun h => hdis _ h m01)),
    count_steps_right (off1 (0, 1) (fun h => hdis _ h m01))] at e4
  simp only [Prod.mk_add_mk, add_zero, zero_add, one_add_one_eq_two] at e1 e2 e3 e4 hconst
  rw [hstepsC, List.count_append, List.count_append, count_steps_left h11,
    count_steps_right h11] at e2 e3
  norm_num at e1 e2 e3 e4
  omega

end StationaryHarmonic.Lattice.PolygonAux
