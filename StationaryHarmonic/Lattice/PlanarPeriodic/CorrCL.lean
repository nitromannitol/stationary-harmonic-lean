import StationaryHarmonic.Lattice.PlanarPeriodic.CorrOsc

/-!
# Harmonic coordinates on a periodic graph: layers and local energies

Gradient sums along translated fixed walks control a function on a layer around a vertex; the
squares of these sums over a box are controlled by the energy of the function on a box.
-/

noncomputable section

open Finset

namespace StationaryHarmonic.Lattice.PlanarPeriodic.CorrAux

variable {V : Type} {G : PeriodicPlaneGraph V}

variable (G) in
/-- The sum of `|u(y) - u(x)|` over the darts of a walk. -/
def wabs (u : V → ℝ) {x y : V} (p : G.graph.Walk x y) : ℝ :=
  (p.darts.map fun d => |u d.snd - u d.fst|).sum

variable (G) in
/-- The sum of `(u(y) - u(x))²` over the darts of a walk. -/
def wsq2 (u : V → ℝ) {x y : V} (p : G.graph.Walk x y) : ℝ :=
  (p.darts.map fun d => (u d.snd - u d.fst) ^ 2).sum

theorem wabs_nonneg (u : V → ℝ) {x y : V} (p : G.graph.Walk x y) : 0 ≤ wabs G u p :=
  List.sum_nonneg fun _ h => by obtain ⟨d, -, rfl⟩ := List.mem_map.1 h; exact abs_nonneg _

theorem wsq2_nonneg (u : V → ℝ) {x y : V} (p : G.graph.Walk x y) : 0 ≤ wsq2 G u p :=
  List.sum_nonneg fun _ h => by obtain ⟨d, -, rfl⟩ := List.mem_map.1 h; exact sq_nonneg _

theorem abs_sub_le_wabs (u : V → ℝ) {x y : V} (p : G.graph.Walk x y) :
    |u y - u x| ≤ wabs G u p := by
  induction p with
  | nil => simp [wabs]
  | @cons a b c h p ih =>
    simp only [wabs, SimpleGraph.Walk.darts_cons, List.map_cons, List.sum_cons] at ih ⊢
    calc |u c - u a| ≤ |u b - u a| + |u c - u b| := by
          rw [show u c - u a = (u b - u a) + (u c - u b) by ring]; exact abs_add_le _ _
      _ ≤ _ := by linarith

theorem wabs_sq_le (u : V → ℝ) {x y : V} (p : G.graph.Walk x y) :
    wabs G u p ^ 2 ≤ p.length * wsq2 G u p := by
  induction p with
  | nil => simp [wabs, wsq2]
  | @cons a b c h p ih =>
    have e1 : wabs G u (SimpleGraph.Walk.cons h p) = |u b - u a| + wabs G u p := by
      simp [wabs]
    have e2 : wsq2 G u (SimpleGraph.Walk.cons h p) = (u b - u a) ^ 2 + wsq2 G u p := by
      simp [wsq2]
    rw [e1, e2, SimpleGraph.Walk.length_cons]
    push_cast
    set f := |u b - u a|
    have hf2 : f ^ 2 = (u b - u a) ^ 2 := sq_abs _
    rw [← hf2]
    set S := wabs G u p
    set Q := wsq2 G u p
    have hQ : 0 ≤ Q := wsq2_nonneg u p
    set L : ℝ := (p.length : ℝ)
    have hL : 0 ≤ L := Nat.cast_nonneg _
    rcases hL.lt_or_eq with hL0 | hL0
    · have key : L * ((L + 1) * (f ^ 2 + Q) - (f + S) ^ 2) ≥ 0 := by
        nlinarith [sq_nonneg (L * f - S), mul_le_mul_of_nonneg_left ih (by linarith : (0:ℝ) ≤ L + 1)]
      have := (mul_nonneg_iff_of_pos_left hL0).1 key
      linarith
    · rw [← hL0] at ih ⊢
      have : S = 0 := by nlinarith [sq_nonneg S]
      rw [this]; nlinarith [sq_nonneg f]

theorem wsq2_map (u : V → ℝ) (z : Pt 2) {x y : V} (p : G.graph.Walk x y) :
    wsq2 G u (p.map (shiftHom G z)) =
      (p.darts.map fun d => (u (G.shift z d.snd) - u (G.shift z d.fst)) ^ 2).sum := by
  simp only [wsq2, SimpleGraph.Walk.darts_map, List.map_map]
  rfl

variable (G) in
/-- The local gradient sum at the lattice point `z`: along the translates by `z` of the axis walks
and of the walks from `rep o` to the representatives. -/
def gloc (u : V → ℝ) (o : V) (z : Pt 2) : ℝ :=
  ∑ i : Fin 2, wabs G u ((axisWalk G o i).map (shiftHom G z)) +
    ∑ r ∈ R₀ G, wabs G u ((walkFrom G (rep G o) r).map (shiftHom G z))

variable (G) in
/-- The local energy at the lattice point `z`. -/
def eloc (u : V → ℝ) (o : V) (z : Pt 2) : ℝ :=
  ∑ i : Fin 2, wsq2 G u ((axisWalk G o i).map (shiftHom G z)) +
    ∑ r ∈ R₀ G, wsq2 G u ((walkFrom G (rep G o) r).map (shiftHom G z))

theorem gloc_nonneg (u : V → ℝ) (o : V) (z : Pt 2) : 0 ≤ gloc G u o z :=
  add_nonneg (Finset.sum_nonneg fun _ _ => wabs_nonneg _ _)
    (Finset.sum_nonneg fun _ _ => wabs_nonneg _ _)

theorem eloc_nonneg (u : V → ℝ) (o : V) (z : Pt 2) : 0 ≤ eloc G u o z :=
  add_nonneg (Finset.sum_nonneg fun _ _ => wsq2_nonneg _ _)
    (Finset.sum_nonneg fun _ _ => wsq2_nonneg _ _)

theorem gloc_step (u : V → ℝ) (o : V) (z : Pt 2) (i : Fin 2) :
    |u (G.shift (z + unitVec i) (rep G o)) - u (G.shift z (rep G o))| ≤ gloc G u o z := by
  have h := abs_sub_le_wabs u ((axisWalk G o i).map (shiftHom G z))
  have e : (shiftHom G z) (G.shift (unitVec i) (rep G o)) = G.shift (z + unitVec i) (rep G o) :=
    (G.shift_add _ _ _).symm
  have h' : |u (G.shift (z + unitVec i) (rep G o)) - u (G.shift z (rep G o))| ≤
      wabs G u ((axisWalk G o i).map (shiftHom G z)) := by
    calc _ = |u ((shiftHom G z) (G.shift (unitVec i) (rep G o))) -
          u ((shiftHom G z) (rep G o))| := by rw [e]; rfl
      _ ≤ _ := h
  refine h'.trans ?_
  refine le_trans ?_ (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => wabs_nonneg _ _))
  exact Finset.single_le_sum (f := fun i => wabs G u ((axisWalk G o i).map (shiftHom G z)))
    (fun _ _ => wabs_nonneg _ _) (Finset.mem_univ i)

theorem gloc_vertex (u : V → ℝ) (o y : V) :
    |u y - u (G.shift (zc G y) (rep G o))| ≤ gloc G u o (zc G y) := by
  have h := abs_sub_le_wabs u ((walkFrom G (rep G o) (rep G y)).map (shiftHom G (zc G y)))
  have e : (shiftHom G (zc G y)) (rep G y) = y := shift_zc G y
  have h' : |u y - u (G.shift (zc G y) (rep G o))| ≤
      wabs G u ((walkFrom G (rep G o) (rep G y)).map (shiftHom G (zc G y))) := by
    calc _ = |u ((shiftHom G (zc G y)) (rep G y)) - u ((shiftHom G (zc G y)) (rep G o))| := by
          rw [e]; rfl
      _ ≤ _ := h
  refine h'.trans ?_
  refine le_trans ?_ (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => wabs_nonneg _ _))
  exact Finset.single_le_sum (f := fun r => wabs G u ((walkFrom G (rep G o) r).map
    (shiftHom G (zc G y)))) (fun _ _ => wabs_nonneg _ _) (rep_mem_R₀ G y)

/-- **The oscillation on a layer.** -/
theorem layer_osc (u : V → ℝ) (o : V) {c : Pt 2} {j J : ℕ} (hjJ : j < J) {y y' : V}
    (hy : zc G y ∈ annF c j J) (hy' : zc G y' ∈ annF c j J) :
    |u y' - u y| ≤ 10 * ∑ z ∈ annF c j J, gloc G u o z := by
  set S := ∑ z ∈ annF c j J, gloc G u o z
  have h1 := ann_osc (H := fun z => u (G.shift z (rep G o))) (gloc_nonneg u o) hjJ
    (fun z _ i _ => gloc_step u o z i) hy hy'
  have h2 := gloc_vertex (G := G) u o y
  have h3 := gloc_vertex (G := G) u o y'
  have h4 : gloc G u o (zc G y) ≤ S :=
    Finset.single_le_sum (fun z _ => gloc_nonneg u o z) hy
  have h5 : gloc G u o (zc G y') ≤ S :=
    Finset.single_le_sum (fun z _ => gloc_nonneg u o z) hy'
  calc |u y' - u y| ≤ |u y' - u (G.shift (zc G y') (rep G o))| +
        |u (G.shift (zc G y') (rep G o)) - u (G.shift (zc G y) (rep G o))| +
        |u (G.shift (zc G y) (rep G o)) - u y| := by
        rw [show u y' - u y = (u y' - u (G.shift (zc G y') (rep G o))) +
          (u (G.shift (zc G y') (rep G o)) - u (G.shift (zc G y) (rep G o))) +
          (u (G.shift (zc G y) (rep G o)) - u y) by ring]
        exact (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _)
    _ ≤ 10 * S := by rw [abs_sub_comm (u (G.shift _ _)) (u y)]; linarith

variable (G) in
/-- The total length of the fixed walks. -/
def Lmax (o : V) : ℝ :=
  ∑ i : Fin 2, ((axisWalk G o i).length : ℝ) + ∑ r ∈ R₀ G, ((walkFrom G (rep G o) r).length : ℝ)

theorem Lmax_nonneg (o : V) : 0 ≤ Lmax G o := by unfold Lmax; positivity

/-- Cauchy–Schwarz for the local gradient sums. -/
theorem gloc_sq_le (u : V → ℝ) (o : V) (z : Pt 2) :
    gloc G u o z ^ 2 ≤ 2 * (2 + (R₀ G).card) * Lmax G o * eloc G u o z := by
  set a : Fin 2 → ℝ := fun i => wabs G u ((axisWalk G o i).map (shiftHom G z))
  set b : V → ℝ := fun r => wabs G u ((walkFrom G (rep G o) r).map (shiftHom G z))
  set w : Fin 2 → ℝ := fun i => wsq2 G u ((axisWalk G o i).map (shiftHom G z))
  set w' : V → ℝ := fun r => wsq2 G u ((walkFrom G (rep G o) r).map (shiftHom G z))
  have hL := Lmax_nonneg (G := G) o
  have hw : ∀ i, 0 ≤ w i := fun i => wsq2_nonneg _ _
  have hw' : ∀ r, 0 ≤ w' r := fun r => wsq2_nonneg _ _
  have ha : ∀ i, a i ^ 2 ≤ Lmax G o * w i := by
    intro i
    refine (wabs_sq_le u _).trans ?_
    rw [SimpleGraph.Walk.length_map]
    refine mul_le_mul_of_nonneg_right ?_ (hw i)
    refine le_trans ?_ (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _))
    exact Finset.single_le_sum (f := fun i => ((axisWalk G o i).length : ℝ))
      (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ i)
  have hb : ∀ r ∈ R₀ G, b r ^ 2 ≤ Lmax G o * w' r := by
    intro r hr
    refine (wabs_sq_le u _).trans ?_
    rw [SimpleGraph.Walk.length_map]
    refine mul_le_mul_of_nonneg_right ?_ (hw' r)
    refine le_trans ?_ (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _))
    exact Finset.single_le_sum (f := fun r => ((walkFrom G (rep G o) r).length : ℝ))
      (fun _ _ => Nat.cast_nonneg _) hr
  have hA := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 2))) (f := a)
  have hB := sq_sum_le_card_mul_sum_sq (s := R₀ G) (f := b)
  have hA' : ∑ i, a i ^ 2 ≤ Lmax G o * ∑ i, w i := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => ha i
  have hB' : ∑ r ∈ R₀ G, b r ^ 2 ≤ Lmax G o * ∑ r ∈ R₀ G, w' r := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun r hr => hb r hr
  simp only [Finset.card_univ, Fintype.card_fin] at hA
  have hW : 0 ≤ ∑ i, w i := Finset.sum_nonneg fun i _ => hw i
  have hW' : 0 ≤ ∑ r ∈ R₀ G, w' r := Finset.sum_nonneg fun r _ => hw' r
  have hc : (0 : ℝ) ≤ (R₀ G).card := Nat.cast_nonneg _
  show (∑ i, a i + ∑ r ∈ R₀ G, b r) ^ 2 ≤ 2 * (2 + (R₀ G).card) * Lmax G o *
    (∑ i, w i + ∑ r ∈ R₀ G, w' r)
  have hA2 : (2 : ℝ) * ↑(2 : ℕ) = 4 := by norm_num
  calc (∑ i, a i + ∑ r ∈ R₀ G, b r) ^ 2
      ≤ 2 * (∑ i, a i) ^ 2 + 2 * (∑ r ∈ R₀ G, b r) ^ 2 := by
        nlinarith [sq_nonneg (∑ i, a i - ∑ r ∈ R₀ G, b r)]
    _ ≤ 2 * (2 * (Lmax G o * ∑ i, w i)) + 2 * ((R₀ G).card * (Lmax G o * ∑ r ∈ R₀ G, w' r)) := by
        have h1 : (∑ i, a i) ^ 2 ≤ 2 * (Lmax G o * ∑ i, w i) := by
          have := hA.trans (mul_le_mul_of_nonneg_left hA' (by norm_num)); simpa using this
        have h2 : (∑ r ∈ R₀ G, b r) ^ 2 ≤ (R₀ G).card * (Lmax G o * ∑ r ∈ R₀ G, w' r) :=
          hB.trans (mul_le_mul_of_nonneg_left hB' hc)
        linarith
    _ ≤ 2 * (2 + (R₀ G).card) * Lmax G o * (∑ i, w i + ∑ r ∈ R₀ G, w' r) := by
        nlinarith [mul_nonneg hL hW, mul_nonneg hL hW', mul_nonneg hc (mul_nonneg hL hW)]

/-- The energy along translated copies of a walk is bounded by the energy on a set containing them. -/
theorem wsq2_sum_le (u : V → ℝ) {a b : V} (p : G.graph.Walk a b) {B : Finset (Pt 2)}
    {X : Finset V} (hX : ∀ z ∈ B, ∀ v ∈ p.support, G.shift z v ∈ X) :
    ∑ z ∈ B, wsq2 G u (p.map (shiftHom G z)) ≤
      p.length * ∑ x ∈ X, ∑ y ∈ G.graph.neighborFinset x, (u y - u x) ^ 2 := by
  classical
  induction p with
  | nil => simp [wsq2]
  | @cons a c d h p ih =>
    have hF0 : ∀ x, 0 ≤ ∑ y ∈ G.graph.neighborFinset x, (u y - u x) ^ 2 :=
      fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have e : ∀ z, wsq2 G u ((SimpleGraph.Walk.cons h p).map (shiftHom G z)) =
        (u (G.shift z c) - u (G.shift z a)) ^ 2 + wsq2 G u (p.map (shiftHom G z)) := by
      intro z; simp [wsq2, SimpleGraph.Walk.map_cons]; rfl
    simp only [e, Finset.sum_add_distrib, SimpleGraph.Walk.length_cons]
    have h1 : ∑ z ∈ B, (u (G.shift z c) - u (G.shift z a)) ^ 2 ≤
        ∑ x ∈ X, ∑ y ∈ G.graph.neighborFinset x, (u y - u x) ^ 2 := by
      calc ∑ z ∈ B, (u (G.shift z c) - u (G.shift z a)) ^ 2
          ≤ ∑ z ∈ B, ∑ y ∈ G.graph.neighborFinset (G.shift z a), (u y - u (G.shift z a)) ^ 2 :=
            Finset.sum_le_sum fun z _ => Finset.single_le_sum (f := fun y => (u y -
              u (G.shift z a)) ^ 2) (fun _ _ => sq_nonneg _)
              ((SimpleGraph.mem_neighborFinset _ _ _).2 ((G.shift_adj z a c).2 h))
        _ = ∑ x ∈ B.image (fun z => G.shift z a), ∑ y ∈ G.graph.neighborFinset x,
              (u y - u x) ^ 2 := by
            rw [Finset.sum_image fun z _ z' _ hz => shift_inj G hz]
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => by
              obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
              exact hX z hz a (SimpleGraph.Walk.start_mem_support _)) fun x _ _ => hF0 x
    have h2 := ih fun z hz v hv => hX z hz v (SimpleGraph.Walk.support_cons _ _ ▸
      List.mem_cons_of_mem _ hv)
    push_cast
    linarith

open Classical in
variable (G) in
/-- A bound for the lattice extent of the fixed walks. -/
def Lext (o : V) : ℕ :=
  ⌈∑ i : Fin 2, ∑ v ∈ (axisWalk G o i).support.toFinset, ‖zc G v‖ +
    ∑ r ∈ R₀ G, ∑ v ∈ (walkFrom G (rep G o) r).support.toFinset, ‖zc G v‖⌉₊

theorem ext_axis (o : V) (i : Fin 2) {v : V} (hv : v ∈ (axisWalk G o i).support) :
    ‖zc G v‖ ≤ Lext G o := by
  classical
  refine le_trans ?_ (Nat.le_ceil _)
  refine le_trans ?_ (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => norm_nonneg _))
  refine le_trans ?_ (Finset.single_le_sum (f := fun i => ∑ v ∈ (axisWalk G o i).support.toFinset,
    ‖zc G v‖) (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i))
  exact Finset.single_le_sum (f := fun v => ‖zc G v‖) (fun _ _ => norm_nonneg _)
    (List.mem_toFinset.2 hv)

theorem ext_conn (o : V) {r : V} (hr : r ∈ R₀ G) {v : V}
    (hv : v ∈ (walkFrom G (rep G o) r).support) : ‖zc G v‖ ≤ Lext G o := by
  classical
  refine le_trans ?_ (Nat.le_ceil _)
  refine le_trans ?_ (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => norm_nonneg _))
  refine le_trans ?_ (Finset.single_le_sum (f := fun r => ∑ v ∈ (walkFrom G (rep G o) r).support.toFinset,
    ‖zc G v‖) (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) hr)
  exact Finset.single_le_sum (f := fun v => ‖zc G v‖) (fun _ _ => norm_nonneg _)
    (List.mem_toFinset.2 hv)

open StationaryHarmonic.Homogenization.Correctors (mem_cube_iff_norm) in
/-- **The local energies over a box are bounded by the energy on a larger box.** -/
theorem eloc_sum_le (u : V → ℝ) (o : V) {B : Finset (Pt 2)} {c : Pt 2} {R : ℕ}
    (hB : ∀ z ∈ B, ‖z - c‖ ≤ R) :
    ∑ z ∈ B, eloc G u o z ≤ Lmax G o *
      ∑ x ∈ vbox G c (R + Lext G o), ∑ y ∈ G.graph.neighborFinset x, (u y - u x) ^ 2 := by
  set E := ∑ x ∈ vbox G c (R + Lext G o), ∑ y ∈ G.graph.neighborFinset x, (u y - u x) ^ 2
  have hmem : ∀ z ∈ B, ∀ v : V, ‖zc G v‖ ≤ Lext G o →
      G.shift z v ∈ vbox G c (R + Lext G o) := by
    intro z hz v hv
    rw [mem_vbox, mem_cube_iff_norm, zc_shift]
    calc ‖z + zc G v - c‖ = ‖(z - c) + zc G v‖ := by abel_nf
      _ ≤ ‖z - c‖ + ‖zc G v‖ := norm_add_le _ _
      _ ≤ ((R + Lext G o : ℕ) : ℝ) := by push_cast; linarith [hB z hz]
  have h1 : ∀ i : Fin 2, ∑ z ∈ B, wsq2 G u ((axisWalk G o i).map (shiftHom G z)) ≤
      (axisWalk G o i).length * E := fun i =>
    wsq2_sum_le u _ fun z hz v hv => hmem z hz v (ext_axis o i hv)
  have h2 : ∀ r ∈ R₀ G, ∑ z ∈ B, wsq2 G u ((walkFrom G (rep G o) r).map (shiftHom G z)) ≤
      (walkFrom G (rep G o) r).length * E := fun r hr =>
    wsq2_sum_le u _ fun z hz v hv => hmem z hz v (ext_conn o hr hv)
  simp only [eloc, Finset.sum_add_distrib]
  rw [Finset.sum_comm, Finset.sum_comm (s := B)]
  have e1 := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin 2))) => h1 i
  have e2 := Finset.sum_le_sum fun r (hr : r ∈ R₀ G) => h2 r hr
  simp only [Lmax, add_mul, Finset.sum_mul]
  linarith

open StationaryHarmonic.Homogenization.Correctors (mem_cube_iff_norm card_cube) in
theorem card_annF (c : Pt 2) (j K : ℕ) :
    ((annF c j (j + K)).card : ℝ) = (2 * ((j + K : ℕ) : ℝ) + 1) ^ 2 - (2 * (j : ℝ) + 1) ^ 2 := by
  classical
  have hinj : Function.Injective fun w : Pt 2 => c + w := add_right_injective c
  rw [annF, Finset.card_image_of_injective _ hinj]
  have hsplit := Finset.card_filter_add_card_filter_not (s := cube 2 (j + K))
    (p := fun w : Pt 2 => (j : ℝ) < ‖w‖)
  have hcube : (cube 2 (j + K)).filter (fun w : Pt 2 => ¬ (j : ℝ) < ‖w‖) = cube 2 j := by
    ext w
    simp only [Finset.mem_filter, not_lt, mem_cube_iff_norm]
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨h.trans (by push_cast; linarith), h⟩
  rw [hcube] at hsplit
  have h1 := card_cube 2 (j + K)
  have h2 := card_cube 2 j
  have : (((cube 2 (j + K)).filter fun w : Pt 2 => (j : ℝ) < ‖w‖).card : ℝ) =
      ((cube 2 (j + K)).card : ℝ) - ((cube 2 j).card : ℝ) := by
    rw [← hsplit]; push_cast; ring
  rw [this, h1, h2]

end StationaryHarmonic.Lattice.PlanarPeriodic.CorrAux
