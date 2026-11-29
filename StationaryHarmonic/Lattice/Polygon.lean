import StationaryHarmonic.Lattice.Superlevel
import StationaryHarmonic.Lattice.Polygon.Winding
import StationaryHarmonic.Homogenization.SquareLattice

/-!
# Section 5.1: Lemma 5.4 (no three vertices of a face have collinear images)

Paper: Section 5.1: Lemma 5.4 and its proof (the labels `+` and
`-`, Steps 1–2, Figure 2; "This argument is taken from the proof of [BCG, Lemma 2.1]"). The numbers in this file (Lemma 5.4, Lemma 5.3, (5.3)) are those of the text this proof was first written from, not of the paper.

The proof works on the event where (5.3) and the conclusion of Lemma 5.3 hold; the Steps are stated
for one such realization, with `u = b · Φ - t` vanishing at three vertices of the face `z + [0,1]²`,
whose vertices `faceVertex z l` (`l = 0, 1, 2, 3`, counterclockwise) are labelled alternately: `+` on
the vertices with `l ≡ ε` and `-` on the others (mod 2), for some `ε ∈ {0, 1}`. In Lean, `U₊` and
`U₋` are `Up` and `Um`.

Step 2 is the planar fact behind the polygon argument: a closed polygon formed by a lattice path
between two opposite vertices of a face and the diagonal between them separates the two other
vertices, so a lattice path between those meets the first path (lattice paths meet only at sites).
`polygon_step_2` states it for walks of lattice edges, and `polygon_step_2_sets` is the consequence
for the connected sets `U₊`, `U₋` used in the paper.

**Proof of Step 2** (`PolygonAux.walks_meet`, in `Lattice/Polygon/Winding.lean`): winding numbers of closed
lattice walks, adapted from nitromannitol/Lattice-Probability (`LatticeProb/Lattice/Planar/Winding.lean`,
`DoubledCurve.lean`). After translating `z` to `0`, the closed polygon formed by the walk `p` and the
diagonal is, in the doubled lattice, the closed walk `dbl p ++ [(2,1), (1,1), (1,0), (0,0)]` (the
diagonal becomes a staircase through the face centre). If `q` avoided `p`, the winding number would be
constant along the doubled walk `q` (lattice edges meet only at sites, and `q` cannot use an edge of the
face), but it changes by one between its ends, since the other diagonal crosses the polygon exactly
once (the step `(2,1) → (1,1)` is traversed once). The crossing count needs neither a simple path nor
the Jordan curve theorem.

**Proof of Step 1**: the rays `PolygonAux.rayPt` from the zero vertices in direction `±e_j` leaving the
face; `u` is eventually nonzero on them by (5.3) (`PolygonAux.ray_eventually_ne`, through Homogenization's
`SqLat.Half.sublinear_bound`); the last zero site has neighbours of both signs
(`PolygonAux.both_signs_nbr`, from Homogenization's `SqLat.NC.both_signs`). Lemma 5.4 uses Homogenization's
`SqLat.NC.exists_line` for the line through three collinear points.

| Lean | Paper |
| --- | --- |
| `polygon_step_1` | Step 1: disjoint connected `U₊ ⊇ {u > 0}` and `U₋ ⊇ {u < 0}` meeting the face exactly at the vertices labelled `+` and `-` |
| `PolygonAux.ray_eventually_ne` | Step 1: "By (5.3), `u` is eventually nonzero along the ray" |
| `PolygonAux.both_signs_nbr` | Step 1: "Since `u` is `a`-harmonic, `u(w') = 0` and `w'` has a neighbor where `u ≠ 0`, `u` takes both signs at neighbors of `w'`" |
| `PolygonAux.rayPt_inj` | Step 1: "These rays are disjoint" |
| `polygon_step_2` | Step 2: a walk of lattice edges between two opposite vertices of a face meets every walk of lattice edges between the two other vertices (the closed polygon formed with the diagonal separates them) |
| `PolygonAux.walks_meet` | Step 2 for the face `[0,1]²`, by winding numbers (`Polygon/Winding.lean`) |
| `polygon_step_2_sets` | Step 2, conclusion: `U₊ ∋` two opposite vertices and `U₋ ∋` the two others cannot be disjoint and connected |
| `lemma_5_4_det` | **Lemma 5.4** for one realization (same statement as `Homogenization.lemma_6_3_det`) |
| `lemma_5_4` | **Lemma 5.4** (same statement as `Homogenization.lemma_6_3`), from Lemma 5.3 (`lemma_5_3`) and `lemma_5_4_det` |
-/

noncomputable section

open Finset MeasureTheory

namespace StationaryHarmonic.Lattice

namespace PolygonAux

open Relation

/-! ### Step 1: the rays leaving the face -/

/-- The direction (`±1` times `e_j`) of the ray from the vertex `faceVertex z l` that leaves the face:
`-e_j` from the vertices with `j`-th coordinate `z_j`, `+e_j` from the others. -/
def rayDir (j : Fin 2) (l : Fin 4) : ℤ := 2 * faceVertex 0 l j - 1

/-- The `k`-th site `faceVertex z l + k · rayDir j l · e_j` of the ray from the vertex
`faceVertex z l` that leaves the face in direction `±e_j`. -/
def rayPt (z : Pt 2) (j : Fin 2) (l : Fin 4) (k : ℕ) : Pt 2 :=
  faceVertex z l + (rayDir j l * k) • unitVec j

theorem rayDir_cases (j : Fin 2) (l : Fin 4) : rayDir j l = 1 ∨ rayDir j l = -1 := by
  fin_cases j <;> fin_cases l <;> simp [rayDir, faceVertex, unitVec]

theorem rayPt_zero (z : Pt 2) (j : Fin 2) (l : Fin 4) : rayPt z j l 0 = faceVertex z l := by
  simp [rayPt]

theorem rayPt_adj (z : Pt 2) (j : Fin 2) (l : Fin 4) (k : ℕ) :
    ZAdj (rayPt z j l k) (rayPt z j l (k + 1)) := by
  rcases rayDir_cases j l with h | h
  · refine ⟨j, Or.inl ?_⟩
    ext i; simp only [rayPt, h, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring
  · refine ⟨j, Or.inr ?_⟩
    ext i; simp only [rayPt, h, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    push_cast; ring

/-- The rays from distinct vertices of the face are disjoint. -/
theorem rayPt_inj {z : Pt 2} {j : Fin 2} {l l' : Fin 4} {k k' : ℕ}
    (h : rayPt z j l k = rayPt z j l' k') : l = l' := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  fin_cases j <;> fin_cases l <;> fin_cases l' <;>
    simp [rayPt, rayDir, faceVertex, unitVec] at h0 h1 ⊢ <;> omega

/-- By (5.3), `u = b · Φ - t` is eventually nonzero along a ray in direction `±e_j` if `b_j ≠ 0`. -/
theorem ray_eventually_ne {Φ : Pt 2 → Fin 2 → ℝ} (hsub : Sublinear Φ) {b : Fin 2 → ℝ}
    (hb : ∀ i, |b i| ≤ 1) {j : Fin 2} (hj : b j ≠ 0) (t : ℝ) (w : Pt 2) {σ : ℤ}
    (hσ : σ = 1 ∨ σ = -1) : ∃ k : ℕ, bPhi b Φ (w + (σ * k) • unitVec j) - t ≠ 0 := by
  by_contra H
  push Not at H
  set β := |b j| with hβdef
  have hβ : 0 < β := abs_pos.2 hj
  obtain ⟨C, hC0, hC⟩ := Homogenization.SqLat.Half.sublinear_bound hsub (ε := β / 4) (by positivity)
  set A := |t - (b 0 * w 0 + b 1 * w 1)| with hA
  obtain ⟨k, hk⟩ := exists_nat_gt ((2 * A + β * Homogenization.SqLat.Half.supN w + 4 * C) / β)
  rw [div_lt_iff₀ hβ] at hk
  set x := w + (σ * k) • unitVec j with hx
  have hbx : b 0 * (x 0 : ℝ) + b 1 * x 1 = (b 0 * w 0 + b 1 * w 1) + σ * k * b j := by
    fin_cases j <;> simp [x, unitVec] <;> ring
  have hσk : |(σ : ℝ) * k * b j| = k * β := by
    rcases hσ with rfl | rfl <;> simp [abs_mul, hβdef]
  have hsup : Homogenization.SqLat.Half.supN x ≤ Homogenization.SqLat.Half.supN w + k := by
    have e : |((σ * k : ℤ) : ℝ)| = k := by rcases hσ with rfl | rfl <;> simp
    have hs := Homogenization.SqLat.Half.supN_smul_le (σ * k) (unitVec j)
    rw [e] at hs
    have hs' := mul_le_mul_of_nonneg_left (Homogenization.SqLat.Half.supN_unitVec_le j) (Nat.cast_nonneg (α := ℝ) k)
    have := Homogenization.SqLat.Half.supN_add_le w ((σ * k) • unitVec j)
    linarith
  have hb0 : |b 0 * (Φ x 0 - x 0)| ≤ β / 4 * Homogenization.SqLat.Half.supN x + C := by
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (hb 0)).trans (hC x 0)
  have hb1 : |b 1 * (Φ x 1 - x 1)| ≤ β / 4 * Homogenization.SqLat.Half.supN x + C := by
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (hb 1)).trans (hC x 1)
  have hsum := abs_add_le (b 0 * (Φ x 0 - x 0)) (b 1 * (Φ x 1 - x 1))
  have hHx := H k
  have e2 : (σ : ℝ) * k * b j = -(b 0 * (Φ x 0 - x 0) + b 1 * (Φ x 1 - x 1)) +
      (t - (b 0 * w 0 + b 1 * w 1)) := by
    simp only [bPhi] at hHx; linarith
  have htri := abs_add_le (-(b 0 * (Φ x 0 - x 0) + b 1 * (Φ x 1 - x 1)))
    (t - (b 0 * w 0 + b 1 * w 1))
  rw [← e2, hσk, abs_neg] at htri
  have hmul := mul_le_mul_of_nonneg_left hsup (by positivity : (0 : ℝ) ≤ β / 2)
  nlinarith

/-- At a zero of a harmonic function with a nonzero neighbour, the function takes both signs at
neighbours (positive conductances). -/
theorem both_signs_nbr {c : Pt 2 → Fin 2 → ℝ} (hcpos : ∀ x j, 0 < c x j) {u : Pt 2 → ℝ}
    (hu : ∀ x, condLap c u x = 0) {x a : Pt 2} (hux : u x = 0) (hxa : ZAdj x a) (hua : u a ≠ 0) :
    (∃ y, ZAdj x y ∧ 0 < u y) ∧ (∃ y, ZAdj x y ∧ u y < 0) := by
  have hh := hu x
  simp only [condLap, Fin.sum_univ_two, hux, sub_zero] at hh
  have hne : u (x + e₁) ≠ 0 ∨ u (x - e₁) ≠ 0 ∨ u (x + e₂) ≠ 0 ∨ u (x - e₂) ≠ 0 := by
    by_contra H
    push Not at H
    apply hua
    obtain ⟨j, hj | hj⟩ := hxa <;> fin_cases j <;> rw [hj]
    exacts [H.1, H.2.2.1, H.2.1, H.2.2.2]
  obtain ⟨hp, hn⟩ := Homogenization.SqLat.NC.both_signs (hcpos x 0) (hcpos (x - e₁) 0) (hcpos x 1)
    (hcpos (x - e₂) 1) (by linarith [hh]) hne
  have adj1 : ZAdj x (x + e₁) := ⟨0, Or.inl rfl⟩
  have adj2 : ZAdj x (x - e₁) := ⟨0, Or.inr rfl⟩
  have adj3 : ZAdj x (x + e₂) := ⟨1, Or.inl rfl⟩
  have adj4 : ZAdj x (x - e₂) := ⟨1, Or.inr rfl⟩
  constructor
  · rcases hp with h | h | h | h
    exacts [⟨_, adj1, h⟩, ⟨_, adj2, h⟩, ⟨_, adj3, h⟩, ⟨_, adj4, h⟩]
  · rcases hn with h | h | h | h
    exacts [⟨_, adj1, h⟩, ⟨_, adj2, h⟩, ⟨_, adj3, h⟩, ⟨_, adj4, h⟩]

/-- Along a ray segment `r 0, …, r (K - 1)` in `A`, followed by a neighbour `a ∈ A` of its last
site, every site of the segment is joined to `a` in `A`. -/
theorem ray_reach (A : Set (Pt 2)) (r : ℕ → Pt 2) (hr : ∀ k, ZAdj (r k) (r (k + 1))) (K : ℕ)
    (hrA : ∀ k < K, r k ∈ A) (a : Pt 2) (haA : a ∈ A) (ha : ZAdj (r (K - 1)) a) :
    ∀ k < K, ReflTransGen (fun x y => x ∈ A ∧ y ∈ A ∧ ZAdj x y) (r k) a := by
  have key : ∀ m k, k + m + 1 = K → ReflTransGen (fun x y => x ∈ A ∧ y ∈ A ∧ ZAdj x y) (r k) a := by
    intro m
    induction m with
    | zero =>
      intro k hk
      have e : K - 1 = k := by omega
      rw [e] at ha
      exact ReflTransGen.single ⟨hrA k (by omega), haA, ha⟩
    | succ m ih =>
      intro k hk
      exact ReflTransGen.head ⟨hrA k (by omega), hrA (k + 1) (by omega), hr k⟩ (ih (k + 1) (by omega))
  intro k hk
  exact key (K - 1 - k) k (by omega)

/-- A connected set together with sites each joined to it stays connected. -/
theorem zConnected_union {P T : Set (Pt 2)} (hP : ZConnected P)
    (hT : ∀ x ∈ T, ∃ y ∈ P, ReflTransGen (fun a b => a ∈ P ∪ T ∧ b ∈ P ∪ T ∧ ZAdj a b) x y) :
    ZConnected (P ∪ T) := by
  have reach : ∀ x ∈ P ∪ T, ∃ y ∈ P,
      ReflTransGen (fun a b => a ∈ P ∪ T ∧ b ∈ P ∪ T ∧ ZAdj a b) x y := by
    rintro x (hx | hx)
    · exact ⟨x, hx, ReflTransGen.refl⟩
    · exact hT x hx
  intro x hx y hy
  obtain ⟨x', hx', hxx'⟩ := reach x hx
  obtain ⟨y', hy', hyy'⟩ := reach y hy
  have hmid : ReflTransGen (fun a b => a ∈ P ∪ T ∧ b ∈ P ∪ T ∧ ZAdj a b) x' y' :=
    ReflTransGen.lift id (fun a b h => ⟨Or.inl h.1, Or.inl h.2.1, h.2.2⟩) x' y' (hP x' hx' y' hy')
  exact hxx'.trans (hmid.trans (Homogenization.SqLat.NC.rtg_symm
    (fun a b h => ⟨h.2.1, h.1, Homogenization.SqLat.NC.zadj_symm h.2.2⟩) hyy'))

end PolygonAux

/-- Step 1: if `u = b · Φ - t` vanishes at three vertices of a face and `{u > 0}`, `{u < 0}` are
connected, there are disjoint connected sets `Up ⊇ {u > 0}` and `Um ⊇ {u < 0}` that meet the face
exactly at the vertices labelled `+` (those `faceVertex z l` with `l ≡ ε` mod 2) and `-`. -/
theorem polygon_step_1 {Λ : ℝ} (hΛ : 1 ≤ Λ) (c : Pt 2 → Fin 2 → ℝ) (hc : CondBounds Λ c)
    (Φ : Pt 2 → Fin 2 → ℝ) (hΦ : ∀ k, CHarmonic c (fun x => Φ x k)) (hsub : Sublinear Φ)
    (b : Fin 2 → ℝ) (hb : b 0 ^ 2 + b 1 ^ 2 = 1) (t : ℝ)
    (hpos : ZConnected {x | 0 < bPhi b Φ x - t}) (hneg : ZConnected {x | bPhi b Φ x - t < 0})
    (z : Pt 2) (l₁ l₂ l₃ : Fin 4) (h12 : l₁ ≠ l₂) (h13 : l₁ ≠ l₃) (h23 : l₂ ≠ l₃)
    (h₁ : bPhi b Φ (faceVertex z l₁) - t = 0) (h₂ : bPhi b Φ (faceVertex z l₂) - t = 0)
    (h₃ : bPhi b Φ (faceVertex z l₃) - t = 0) :
    ∃ ε : Fin 2, ∃ Up Um : Set (Pt 2), Disjoint Up Um ∧ ZConnected Up ∧ ZConnected Um ∧
      {x | 0 < bPhi b Φ x - t} ⊆ Up ∧ {x | bPhi b Φ x - t < 0} ⊆ Um ∧
      ∀ l : Fin 4, (faceVertex z l ∈ Up ↔ l.val % 2 = ε.val) ∧
        (faceVertex z l ∈ Um ↔ l.val % 2 ≠ ε.val) := by
  classical
  open PolygonAux in
  obtain ⟨u, hu⟩ : ∃ u : Pt 2 → ℝ, ∀ x, u x = bPhi b Φ x - t := ⟨_, fun _ => rfl⟩
  simp only [← hu] at hpos hneg h₁ h₂ h₃ ⊢
  have hcpos : ∀ x j, 0 < c x j := fun x j =>
    lt_of_lt_of_le (inv_pos.2 (by linarith)) (hc x j).1
  have hharm : ∀ x, condLap c u x = 0 := by
    intro x
    have e : u = fun y => b 0 * Φ y 0 + b 1 * Φ y 1 - t := funext fun y => by rw [hu]; rfl
    rw [e, Homogenization.SqLat.NC.condLap_lin, hΦ 0 x, hΦ 1 x]; ring
  -- choose `j` with `b_j ≠ 0`, and follow the rays in direction `±e_j` leaving the face
  obtain ⟨j, hj⟩ : ∃ j : Fin 2, b j ≠ 0 := by
    by_contra H
    push Not at H
    rw [H 0, H 1] at hb
    norm_num at hb
  have hex : ∀ l, ∃ k, u (rayPt z j l k) ≠ 0 := fun l => by
    obtain ⟨k, hk⟩ := ray_eventually_ne hsub (Homogenization.SqLat.Half.abs_le_one_of_unit b hb) hj t
      (faceVertex z l) (rayDir_cases j l)
    exact ⟨k, by rw [hu]; exact hk⟩
  -- `K l`: the first site of the ray where `u ≠ 0`; `S l`: the sites of the ray before it
  obtain ⟨K, hK, hKmin⟩ : ∃ K : Fin 4 → ℕ, (∀ l, u (rayPt z j l (K l)) ≠ 0) ∧
      ∀ l k, k < K l → u (rayPt z j l k) = 0 :=
    ⟨fun l => Nat.find (hex l), fun l => Nat.find_spec (hex l), fun l k hk => by
      have := Nat.find_min (hex l) hk; push Not at this; exact this⟩
  obtain ⟨S, hS⟩ : ∃ S : Fin 4 → Set (Pt 2), ∀ l x, x ∈ S l ↔ ∃ k < K l, x = rayPt z j l k :=
    ⟨fun l => {x | ∃ k < K l, x = rayPt z j l k}, fun _ _ => Iff.rfl⟩
  have hKpos : ∀ l, u (faceVertex z l) = 0 → 0 < K l := by
    intro l h0
    by_contra H
    have e : K l = 0 := by omega
    apply hK l
    rw [e, rayPt_zero]; exact h0
  have hSu : ∀ l x, x ∈ S l → u x = 0 := by
    intro l x hx
    obtain ⟨k, hk, rfl⟩ := (hS l x).1 hx
    exact hKmin l k hk
  have hfvS : ∀ l, u (faceVertex z l) = 0 → faceVertex z l ∈ S l := fun l h0 =>
    (hS l _).2 ⟨0, hKpos l h0, (rayPt_zero z j l).symm⟩
  have hSfv : ∀ l l', faceVertex z l ∈ S l' → l = l' := by
    intro l l' hx
    obtain ⟨k, -, hk⟩ := (hS l' _).1 hx
    rw [← rayPt_zero z j l] at hk
    exact rayPt_inj hk
  have hSS : ∀ l l' x, x ∈ S l → x ∈ S l' → l = l' := by
    intro l l' x hx hx'
    obtain ⟨k, -, rfl⟩ := (hS l x).1 hx
    obtain ⟨k', -, hk'⟩ := (hS l' _).1 hx'
    exact rayPt_inj hk'
  -- the last zero site of a ray has neighbours of both signs
  have hlast : ∀ l, 0 < K l → (∃ y, ZAdj (rayPt z j l (K l - 1)) y ∧ 0 < u y) ∧
      (∃ y, ZAdj (rayPt z j l (K l - 1)) y ∧ u y < 0) := by
    intro l hKl
    have hadj := rayPt_adj z j l (K l - 1)
    rw [Nat.sub_add_cancel hKl] at hadj
    exact both_signs_nbr hcpos hharm (hKmin l _ (by omega)) hadj (hK l)
  -- the fourth vertex, and the labels
  have hfour : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c →
      ∃ d : Fin 4, ∀ l, l = a ∨ l = b ∨ l = c ∨ l = d := by decide
  obtain ⟨l₄, h4⟩ := hfour l₁ l₂ l₃ h12 h13 h23
  have hzero : ∀ l, l ≠ l₄ → u (faceVertex z l) = 0 := by
    intro l hl
    rcases h4 l with rfl | rfl | rfl | rfl
    exacts [h₁, h₂, h₃, absurd rfl hl]
  obtain ⟨ε, hεpos, hεneg⟩ : ∃ ε : Fin 2, (0 ≤ u (faceVertex z l₄) → l₄.val % 2 = ε.val) ∧
      (u (faceVertex z l₄) < 0 → l₄.val % 2 ≠ ε.val) := by
    by_cases h : u (faceVertex z l₄) < 0
    · exact ⟨⟨(l₄.val + 1) % 2, by omega⟩, fun h' => absurd h (not_lt.2 h'), fun _ => by
        simp only; omega⟩
    · exact ⟨⟨l₄.val % 2, by omega⟩, fun _ => rfl, fun h' => absurd h' h⟩
  -- `U₊` and `U₋`
  obtain ⟨Up, hUp⟩ : ∃ Up : Set (Pt 2),
      Up = {x | 0 < u x} ∪ {x | ∃ l : Fin 4, l.val % 2 = ε.val ∧ x ∈ S l} := ⟨_, rfl⟩
  obtain ⟨Um, hUm⟩ : ∃ Um : Set (Pt 2),
      Um = {x | u x < 0} ∪ {x | ∃ l : Fin 4, l.val % 2 ≠ ε.val ∧ x ∈ S l} := ⟨_, rfl⟩
  have memUp : ∀ x, x ∈ Up ↔ 0 < u x ∨ ∃ l : Fin 4, l.val % 2 = ε.val ∧ x ∈ S l := fun x => by
    rw [hUp]; rfl
  have memUm : ∀ x, x ∈ Um ↔ u x < 0 ∨ ∃ l : Fin 4, l.val % 2 ≠ ε.val ∧ x ∈ S l := fun x => by
    rw [hUm]; rfl
  refine ⟨ε, Up, Um, ?_, ?_, ?_, fun x hx => (memUp x).2 (Or.inl hx),
    fun x hx => (memUm x).2 (Or.inl hx), ?_⟩
  · -- disjoint
    rw [Set.disjoint_left]
    intro x hx hy
    rcases (memUp x).1 hx with hx | ⟨l, hl, hxl⟩ <;> rcases (memUm x).1 hy with hy | ⟨l', hl', hxl'⟩
    · linarith
    · linarith [hSu l' x hxl']
    · linarith [hSu l x hxl]
    · exact hl' (hSS l l' x hxl hxl' ▸ hl)
  · -- `U₊` is connected
    rw [hUp]
    refine zConnected_union hpos ?_
    rintro x ⟨l, hl, hxl⟩
    obtain ⟨k, hk, rfl⟩ := (hS l x).1 hxl
    obtain ⟨⟨y, hy, hyu⟩, -⟩ := hlast l (by omega)
    exact ⟨y, hyu, ray_reach _ (rayPt z j l) (rayPt_adj z j l) (K l)
      (fun k' hk' => Or.inr ⟨l, hl, (hS l _).2 ⟨k', hk', rfl⟩⟩) y (Or.inl hyu) hy k hk⟩
  · -- `U₋` is connected
    rw [hUm]
    refine zConnected_union hneg ?_
    rintro x ⟨l, hl, hxl⟩
    obtain ⟨k, hk, rfl⟩ := (hS l x).1 hxl
    obtain ⟨-, ⟨y, hy, hyu⟩⟩ := hlast l (by omega)
    exact ⟨y, hyu, ray_reach _ (rayPt z j l) (rayPt_adj z j l) (K l)
      (fun k' hk' => Or.inr ⟨l, hl, (hS l _).2 ⟨k', hk', rfl⟩⟩) y (Or.inl hyu) hy k hk⟩
  · -- the vertices of the face
    have hzcase : ∀ l, u (faceVertex z l) = 0 → (faceVertex z l ∈ Up ↔ l.val % 2 = ε.val) ∧
        (faceVertex z l ∈ Um ↔ l.val % 2 ≠ ε.val) := by
      intro l hz
      refine ⟨⟨fun h => ?_, fun h => (memUp _).2 (Or.inr ⟨l, h, hfvS l hz⟩)⟩,
        ⟨fun h => ?_, fun h => (memUm _).2 (Or.inr ⟨l, h, hfvS l hz⟩)⟩⟩
      · rcases (memUp _).1 h with h | ⟨l', hl', hx⟩
        · linarith
        · rwa [hSfv l l' hx]
      · rcases (memUm _).1 h with h | ⟨l', hl', hx⟩
        · linarith
        · rwa [hSfv l l' hx]
    intro l
    by_cases hl4 : l = l₄
    · subst hl4
      rcases lt_trichotomy (u (faceVertex z l)) 0 with hn | hz | hp
      · have hne := hεneg hn
        refine ⟨⟨fun h => ?_, fun h => absurd h hne⟩, ⟨fun _ => hne, fun _ => (memUm _).2 (Or.inl hn)⟩⟩
        rcases (memUp _).1 h with h | ⟨l', hl', hx⟩
        · linarith
        · linarith [hSu l' _ hx]
      · exact hzcase l hz
      · have he := hεpos hp.le
        refine ⟨⟨fun _ => he, fun _ => (memUp _).2 (Or.inl hp)⟩, ⟨fun h => ?_, fun h => absurd he h⟩⟩
        rcases (memUm _).1 h with h | ⟨l', hl', hx⟩
        · linarith
        · linarith [hSu l' _ hx]
    · exact hzcase l (hzero l hl4)

namespace PolygonAux

/-- The translate `x - z` of a site, as a site of `ℤ × ℤ`. -/
def toSite (z x : Pt 2) : Site := (x 0 - z 0, x 1 - z 1)

theorem toSite_injective (z : Pt 2) : Function.Injective (toSite z) := by
  intro a b h
  simp only [toSite, Prod.mk.injEq, sub_left_inj] at h
  funext i
  fin_cases i
  exacts [h.1, h.2]

theorem unitStep_toSite (z : Pt 2) {a b : Pt 2} (h : ZAdj a b) :
    UnitStep (toSite z b - toSite z a) := by
  obtain ⟨j, h | h⟩ := h <;> subst h <;> fin_cases j <;>
    simp [toSite, UnitStep, unitVec]

theorem toSite_faceVertex (z : Pt 2) :
    toSite z (faceVertex z 0) = (0, 0) ∧ toSite z (faceVertex z 1) = (1, 0) ∧
      toSite z (faceVertex z 2) = (1, 1) ∧ toSite z (faceVertex z 3) = (0, 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [toSite, faceVertex, unitVec]

/-- A connected set gives walks of lattice edges in it between any two of its sites. -/
theorem walk_of_zConnected {U : Set (Pt 2)} (hU : ZConnected U) {a b : Pt 2} (ha : a ∈ U)
    (hb : b ∈ U) : ∃ p : List (Pt 2), List.IsChain ZAdj p ∧ p.head? = some a ∧
      p.getLast? = some b ∧ ∀ x ∈ p, x ∈ U := by
  obtain ⟨l, hl, hlast⟩ := List.exists_isChain_cons_of_relationReflTransGen (hU a ha b hb)
  refine ⟨a :: l, hl.imp (fun x y h => h.2.2), rfl, ?_, ?_⟩
  · rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), hlast]
  · intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ha
    · exact hl.cons_induction (· ∈ U) l (fun x y h _ => h.2.1) ha x hx

end PolygonAux

/-- Step 2: a walk of lattice edges from `z` to `z + e₁ + e₂` and a walk of lattice edges from
`z + e₁` to `z + e₂` have a common site. -/
theorem polygon_step_2 (z : Pt 2) (p q : List (Pt 2)) (hp : List.IsChain ZAdj p)
    (hq : List.IsChain ZAdj q) (hp0 : p.head? = some (faceVertex z 0))
    (hp2 : p.getLast? = some (faceVertex z 2)) (hq1 : q.head? = some (faceVertex z 1))
    (hq3 : q.getLast? = some (faceVertex z 3)) :
    ∃ x ∈ p, x ∈ q := by
  open PolygonAux in
  obtain ⟨f0, f1, f2, f3⟩ := toSite_faceVertex z
  have hch : ∀ l : List (Pt 2), List.IsChain ZAdj l →
      (l.map (toSite z)).IsChain (fun a b => UnitStep (b - a)) := fun l hl =>
    (List.isChain_map _).2 (hl.imp fun a b h => unitStep_toSite z h)
  obtain ⟨x, hxp, hxq⟩ := walks_meet (p.map (toSite z)) (q.map (toSite z)) (hch p hp) (hch q hq)
    (by rw [List.head?_map, hp0, Option.map_some, f0]) (by rw [List.getLast?_map, hp2, Option.map_some, f2])
    (by rw [List.head?_map, hq1, Option.map_some, f1]) (by rw [List.getLast?_map, hq3, Option.map_some, f3])
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hxp
  obtain ⟨b, hb, hab⟩ := List.mem_map.1 hxq
  exact ⟨a, ha, toSite_injective z hab ▸ hb⟩

/-- Step 2, conclusion: there are no disjoint connected sets `U₊`, `U₋` of `ℤ²` with `U₊`
containing the opposite vertices `z`, `z + e₁ + e₂` of a face and `U₋` containing the two other
vertices `z + e₁`, `z + e₂`. -/
theorem polygon_step_2_sets (z : Pt 2) (Up Um : Set (Pt 2)) (hdisj : Disjoint Up Um)
    (hUp : ZConnected Up) (hUm : ZConnected Um) (h0 : faceVertex z 0 ∈ Up)
    (h2 : faceVertex z 2 ∈ Up) (h1 : faceVertex z 1 ∈ Um) (h3 : faceVertex z 3 ∈ Um) : False := by
  obtain ⟨p, hp, hp0, hp2, hpU⟩ := PolygonAux.walk_of_zConnected hUp h0 h2
  obtain ⟨q, hq, hq1, hq3, hqU⟩ := PolygonAux.walk_of_zConnected hUm h1 h3
  obtain ⟨x, hxp, hxq⟩ := polygon_step_2 z p q hp hq hp0 hp2 hq1 hq3
  exact Set.disjoint_left.1 hdisj (hpU x hxp) (hqU x hxq)

/-- **Lemma 5.4** for one realization satisfying (5.3) and the conclusion of Lemma 5.3. -/
theorem lemma_5_4_det {Λ : ℝ} (hΛ : 1 ≤ Λ) (c : Pt 2 → Fin 2 → ℝ) (hc : CondBounds Λ c)
    (Φ : Pt 2 → Fin 2 → ℝ) (hΦ : ∀ k, CHarmonic c (fun x => Φ x k)) (hsub : Sublinear Φ)
    (hconn : ∀ b : Fin 2 → ℝ, b 0 ^ 2 + b 1 ^ 2 = 1 → ∀ t : ℝ,
      ZConnected {x : Pt 2 | t < b 0 * Φ x 0 + b 1 * Φ x 1}) :
    ∀ z : Pt 2, ∀ l₁ l₂ l₃ : Fin 4, l₁ ≠ l₂ → l₁ ≠ l₃ → l₂ ≠ l₃ →
      ¬ Collinear3 (Φ (faceVertex z l₁)) (Φ (faceVertex z l₂)) (Φ (faceVertex z l₃)) := by
  intro z l₁ l₂ l₃ h12 h13 h23 hcol
  -- a unit vector `b` and `t` with `u = b · Φ - t` vanishing at the three vertices
  obtain ⟨b, hb, hq, hr⟩ := Homogenization.SqLat.NC.exists_line _ _ _ hcol
  set t := b 0 * Φ (faceVertex z l₁) 0 + b 1 * Φ (faceVertex z l₁) 1 with ht
  -- Lemma 5.3 for `(b, t)` and `(-b, -t)`
  have hpos : ZConnected {x | 0 < bPhi b Φ x - t} := by
    convert hconn b hb t using 2 with x
    simp only [bPhi, sub_pos]
  have hneg : ZConnected {x | bPhi b Φ x - t < 0} := by
    have hset : {x | bPhi b Φ x - t < 0} = {x : Pt 2 | -t < (-b) 0 * Φ x 0 + (-b) 1 * Φ x 1} := by
      ext x
      simp only [bPhi, Set.mem_setOf_eq, Pi.neg_apply]
      constructor <;> intro h <;> linarith
    rw [hset]
    exact hconn (-b) (by simpa only [Pi.neg_apply, neg_sq] using hb) (-t)
  obtain ⟨ε, Up, Um, hdisj, hUp, hUm, -, -, hface⟩ := polygon_step_1 hΛ c hc Φ hΦ hsub b hb t hpos
    hneg z l₁ l₂ l₃ h12 h13 h23 (by simp only [bPhi, ht, sub_self])
    (by simp only [bPhi]; rw [hq, ht, sub_self]) (by simp only [bPhi]; rw [hr, ht, sub_self])
  -- Step 2
  fin_cases ε
  · exact polygon_step_2_sets z Up Um hdisj hUp hUm ((hface 0).1.2 (by decide))
      ((hface 2).1.2 (by decide)) ((hface 1).2.2 (by decide)) ((hface 3).2.2 (by decide))
  · exact polygon_step_2_sets z Um Up hdisj.symm hUm hUp ((hface 0).2.2 (by decide))
      ((hface 2).2.2 (by decide)) ((hface 1).1.2 (by decide)) ((hface 3).1.2 (by decide))

/-- **Lemma 5.4.** Almost surely, no three vertices of a face have collinear images under `Φ`. -/
theorem lemma_5_4 {Λ : ℝ} (hΛ : 1 ≤ Λ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (c : Ω → Pt 2 → Fin 2 → ℝ) (Φ : Ω → Pt 2 → Fin 2 → ℝ)
    (hbd : ∀ᵐ ω ∂P, CondBounds Λ (c ω)) (hΦ : ∀ᵐ ω ∂P, ∀ k, CHarmonic (c ω) (fun x => Φ ω x k))
    (hsub : ∀ᵐ ω ∂P, Sublinear (Φ ω)) :
    ∀ᵐ ω ∂P, ∀ z : Pt 2, ∀ l₁ l₂ l₃ : Fin 4, l₁ ≠ l₂ → l₁ ≠ l₃ → l₂ ≠ l₃ →
      ¬ Collinear3 (Φ ω (faceVertex z l₁)) (Φ ω (faceVertex z l₂)) (Φ ω (faceVertex z l₃)) := by
  filter_upwards [hbd, hΦ, hsub, lemma_5_3 hΛ P c Φ hbd hΦ hsub] with ω h1 h2 h3 h4
  exact lemma_5_4_det hΛ (c ω) h1 (Φ ω) h2 h3 h4

end StationaryHarmonic.Lattice
