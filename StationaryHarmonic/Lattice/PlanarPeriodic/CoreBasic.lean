import StationaryHarmonic.Lattice.PlanarPeriodic.CorrSetup
import StationaryHarmonic.Lattice.PlanarPeriodic.Rotation

/-!
# The 3-connected core: pieces and core vertices

A *piece* is a pair `(S, C)` with `|S| ≤ 2` and `C` a finite connected set of vertices outside `S`
closed in `G - S` (a finite component of `G - S`). The *core* is the set of vertices in no piece.

* `piece_card_le` (no planarity): the pieces have boundedly many vertices. A vertex
  `τ_z r` of a piece lies on the row and the column of `r` through it (translates of a fixed walk
  from `r` to `τ_{e_i} r`), which leave the finite set `C` and so meet `S`; this leaves at most
  `2 |walk|` values for each coordinate of `z`.
* `core_reach` (one-endedness): two core vertices outside a set `X` of at most two vertices are
  joined in `G - X`: their components in `G - X` are infinite, and all far vertices are joined
  along the rows and columns of one representative outside a box.
* `noncore_piece`: a non-core vertex lies in a piece whose boundary is in the core (a piece
  with the most vertices). So the component `comp w` of a non-core vertex in the non-core vertices
  is finite, with one or two attachments `att w` in the core.
* `core_exists`: the core is not empty.
-/

noncomputable section

open Finset

namespace StationaryHarmonic.Lattice.PlanarPeriodic.CoreAux

open CorrAux

variable {V : Type} (G : PeriodicPlaneGraph V)

/-- A piece `(S, C)`: `|S| ≤ 2`, `C` finite, nonempty, connected, outside `S` and closed in
`G - S`. -/
structure IsPiece (S C : Finset V) : Prop where
  card_le : S.card ≤ 2
  disjoint : Disjoint S C
  nonempty : C.Nonempty
  connected : GConnected G.graph (C : Set V)
  closed : ∀ x ∈ C, ∀ y, G.graph.Adj x y → y ∈ S ∨ y ∈ C

/-- The core: the vertices in no piece. -/
def IsCore (v : V) : Prop := ∀ S C, IsPiece G S C → v ∉ C

/-- The component of `w` in the non-core vertices. -/
def comp (w : V) : Set V := {v | ∃ p : G.graph.Walk w v, ∀ z ∈ p.support, ¬ IsCore G z}

/-- The attachments of the component of `w`: the core vertices adjacent to it. -/
def att (w : V) : Set V := {x | IsCore G x ∧ ∃ v ∈ comp G w, G.graph.Adj v x}

variable {G}

/-- The translation by `a` as a graph homomorphism. -/
def shiftHom (G : PeriodicPlaneGraph V) (a : Pt 2) : G.graph →g G.graph :=
  ⟨G.shift a, fun h => (G.shift_adj a _ _).2 h⟩

theorem shift_injective (a : Pt 2) : Function.Injective (G.shift a) := fun x y h => by
  have := congrArg (G.shift (-a)) h
  rwa [shift_neg_shift, shift_neg_shift] at this

open Classical in
theorem isPiece_shift (a : Pt 2) {S C : Finset V} (h : IsPiece G S C) :
    IsPiece G (S.image (G.shift a)) (C.image (G.shift a)) where
  card_le := Finset.card_image_le.trans h.card_le
  disjoint := by
    rw [Finset.disjoint_left]
    rintro _ hx hy
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨c, hc, hcs⟩ := Finset.mem_image.1 hy
    rw [shift_injective a hcs] at hc
    exact Finset.disjoint_left.1 h.disjoint hs hc
  nonempty := h.nonempty.image _
  connected := by
    rintro _ hx _ hy
    obtain ⟨x, hx', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    obtain ⟨y, hy', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
    obtain ⟨p, hp⟩ := h.connected x (Finset.mem_coe.2 hx') y (Finset.mem_coe.2 hy')
    refine ⟨p.map (shiftHom G a), fun z hz => ?_⟩
    have hz2 : z ∈ p.support.map (shiftHom G a) := by
      have := SimpleGraph.Walk.support_map (shiftHom G a) p
      exact this ▸ hz
    obtain ⟨z', hz', rfl⟩ := List.mem_map.1 hz2
    exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ (hp z' hz'))
  closed := by
    intro _ hx y hxy
    obtain ⟨x, hx', rfl⟩ := Finset.mem_image.1 hx
    have hadj : G.graph.Adj x (G.shift (-a) y) := by
      rw [← G.shift_adj a, shift_shift_neg]; exact hxy
    rcases h.closed x hx' _ hadj with h1 | h1
    · exact Or.inl (Finset.mem_image.2 ⟨_, h1, shift_shift_neg G a y⟩)
    · exact Or.inr (Finset.mem_image.2 ⟨_, h1, shift_shift_neg G a y⟩)

/-- The core is invariant under the translations. -/
theorem isCore_shift (a : Pt 2) (v : V) : IsCore G (G.shift a v) ↔ IsCore G v := by
  classical
  constructor
  · intro h S C hP hv
    exact h _ _ (isPiece_shift a hP) (Finset.mem_image_of_mem _ hv)
  · intro h S C hP hv
    have := isPiece_shift (-a) hP
    exact h _ _ this (Finset.mem_image.2 ⟨_, hv, shift_neg_shift G a v⟩)

/-- A walk avoiding `S` from a vertex of a piece `(S, C)` stays in `C`. -/
theorem walk_stays {S C : Finset V} (h : IsPiece G S C) {x y : V} (p : G.graph.Walk x y)
    (hx : x ∈ C) (hp : ∀ z ∈ p.support, z ∉ S) : ∀ z ∈ p.support, z ∈ C := by
  induction p with
  | nil => intro z hz; rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz; rw [hz]; exact hx
  | @cons a b c hab q ih =>
    intro z hz
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact hx
    · have hb : b ∈ C := by
        rcases h.closed a hx b hab with h1 | h1
        · exact absurd h1 (hp b (by simp))
        · exact h1
      exact ih hb (fun w hw => hp w (by simp [hw])) z hz

/-- The unit vector `e_i` of `ℤ²`. -/
def unitVec (i : Fin 2) : Pt 2 := Pi.single i 1

/-- A fixed walk from each representative to its translate by `e_i` (the rows and columns). -/
def rowWalk (G : PeriodicPlaneGraph V) (r : V) (i : Fin 2) :
    G.graph.Walk r (G.shift (unitVec i) r) :=
  (G.connected.preconnected r _).some

/-- **The row (or column) of a vertex of a piece meets the boundary of the piece.** -/
theorem row_meets {S C : Finset V} (h : IsPiece G S C) {v : V} (hv : v ∈ C) (i : Fin 2) :
    ∃ s ∈ S, ∃ u ∈ (rowWalk G (rep G v) i).support, ∃ k : ℕ,
      s = G.shift (zc G v + (k : ℤ) • unitVec i) u := by
  by_contra hno
  simp only [not_exists, not_and] at hno
  set r := rep G v
  set t : ℕ → V := fun k => G.shift (zc G v + (k : ℤ) • unitVec i) r
  have ht : ∀ k, t k ∈ C := by
    intro k
    induction k with
    | zero => simp only [t, Nat.cast_zero, zero_smul, add_zero, r, shift_zc]; exact hv
    | succ k ih =>
      set q := (rowWalk G r i).map (shiftHom G (zc G v + (k : ℤ) • unitVec i))
      have hq := walk_stays h q ih (fun z hz => by
        have hz2 : z ∈ (rowWalk G r i).support.map (shiftHom G (zc G v + (k : ℤ) • unitVec i)) := by
          have := SimpleGraph.Walk.support_map (shiftHom G (zc G v + (k : ℤ) • unitVec i))
            (rowWalk G r i)
          exact this ▸ hz
        obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hz2
        intro hS
        exact hno _ hS u hu k rfl) _ q.end_mem_support
      have he : (shiftHom G (zc G v + (k : ℤ) • unitVec i)) (G.shift (unitVec i) r) = t (k + 1) := by
        change G.shift _ (G.shift _ r) = G.shift _ r
        rw [← G.shift_add]; congr 1; push_cast; rw [add_smul, one_smul, add_assoc]
      rw [← he]; exact hq
  have hinj : Function.Injective t := by
    intro k k' hkk
    have := shift_inj G hkk
    have h2 := congrFun this i
    simp [unitVec] at h2
    exact_mod_cast h2
  exact Set.infinite_of_injective_forall_mem hinj (fun k => Finset.mem_coe.2 (ht k))
    C.finite_toSet

theorem row_coord {S C : Finset V} (h : IsPiece G S C) {v : V} (hv : v ∈ C) (i j : Fin 2)
    (hij : i ≠ j) : ∃ s ∈ S, ∃ u ∈ (rowWalk G (rep G v) i).support,
      (zc G s - zc G u) j = zc G v j := by
  obtain ⟨s, hs, u, hu, k, rfl⟩ := row_meets h hv i
  refine ⟨_, hs, u, hu, ?_⟩
  rw [zc_shift]
  simp [unitVec, hij.symm]

open Classical in
/-- **Item 1: the pieces are bounded.** -/
theorem piece_card_le (G : PeriodicPlaneGraph V) :
    ∃ M : ℕ, ∀ S C, IsPiece G S C → C.card ≤ M := by
  set m : V → Fin 2 → ℕ := fun r i => (rowWalk G r i).support.toFinset.card
  refine ⟨∑ r ∈ R₀ G, (2 * m r 1) * (2 * m r 0), fun S C h => ?_⟩
  set A : V → Fin 2 → Fin 2 → Finset ℤ := fun r i j =>
    (S ×ˢ (rowWalk G r i).support.toFinset).image fun p => (zc G p.1 - zc G p.2) j
  set B := (R₀ G).biUnion fun r =>
    (A r 1 0 ×ˢ A r 0 1).image fun ab => G.shift ![ab.1, ab.2] r
  have hA : ∀ r i j, (A r i j).card ≤ 2 * m r i := fun r i j =>
    Finset.card_image_le.trans (by rw [Finset.card_product]; exact Nat.mul_le_mul_right _ h.card_le)
  have hsub : C ⊆ B := by
    intro v hv
    obtain ⟨s₀, hs₀, u₀, hu₀, h₀⟩ := row_coord h hv 1 0 (by decide)
    obtain ⟨s₁, hs₁, u₁, hu₁, h₁⟩ := row_coord h hv 0 1 (by decide)
    refine Finset.mem_biUnion.2 ⟨rep G v, rep_mem_R₀ G v, Finset.mem_image.2
      ⟨(zc G v 0, zc G v 1), Finset.mem_product.2 ⟨Finset.mem_image.2 ⟨(s₀, u₀),
        Finset.mem_product.2 ⟨hs₀, List.mem_toFinset.2 hu₀⟩, h₀⟩,
        Finset.mem_image.2 ⟨(s₁, u₁), Finset.mem_product.2 ⟨hs₁, List.mem_toFinset.2 hu₁⟩, h₁⟩⟩,
        ?_⟩⟩
    have : (![zc G v 0, zc G v 1] : Pt 2) = zc G v := by
      funext j; fin_cases j <;> rfl
    simp only [this, shift_zc]
  calc C.card ≤ B.card := Finset.card_le_card hsub
    _ ≤ ∑ r ∈ R₀ G, ((A r 1 0 ×ˢ A r 0 1).image fun ab => G.shift ![ab.1, ab.2] r).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ r ∈ R₀ G, (2 * m r 1) * (2 * m r 0) := by
      refine Finset.sum_le_sum fun r _ => Finset.card_image_le.trans ?_
      rw [Finset.card_product]; exact Nat.mul_le_mul (hA r 1 0) (hA r 0 1)

/-- The translate of a walk. -/
def shiftWalk (a : Pt 2) {x y : V} (p : G.graph.Walk x y) :
    G.graph.Walk (G.shift a x) (G.shift a y) := p.map (shiftHom G a)

theorem support_shiftWalk (a : Pt 2) {x y : V} (p : G.graph.Walk x y) :
    (shiftWalk a p).support = p.support.map (G.shift a) :=
  SimpleGraph.Walk.support_map (shiftHom G a) p

namespace FarAux


/-- `a` and `b` are joined outside `X`. -/
def Rx (G : PeriodicPlaneGraph V) (X : Finset V) (a b : V) : Prop := ∃ p : G.graph.Walk a b, ∀ z ∈ p.support, z ∉ X

variable {X : Finset V}

theorem rx_trans {a b c : V} (h₁ : Rx G X a b) (h₂ : Rx G X b c) : Rx G X a c := by
  obtain ⟨p, hp⟩ := h₁; obtain ⟨q, hq⟩ := h₂
  refine ⟨p.append q, fun z hz => ?_⟩
  rcases (SimpleGraph.Walk.mem_support_append_iff _ _).1 hz with h | h
  · exact hp z h
  · exact hq z h

theorem rx_symm {a b : V} (h : Rx G X a b) : Rx G X b a := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p.reverse, fun z hz => hp z (by rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz)⟩

theorem rx_shift {x y : V} (p : G.graph.Walk x y) (z : Pt 2)
    (h : ∀ u ∈ p.support, G.shift z u ∉ X) : Rx G X (G.shift z x) (G.shift z y) := by
  refine ⟨shiftWalk z p, fun w hw => ?_⟩
  rw [support_shiftWalk, List.mem_map] at hw
  obtain ⟨u, hu, rfl⟩ := hw
  exact h u hu

/-- Far translates of a finite set of vertices avoid `X`. -/
theorem far_avoid (T : Finset V) {z : Pt 2}
    (hz : ∑ s ∈ X, ‖zc G s‖ + ∑ u ∈ T, ‖zc G u‖ < ‖z‖) : ∀ u ∈ T, G.shift z u ∉ X := by
  intro u hu hX
  have h1 : z = zc G (G.shift z u) - zc G u := by rw [zc_shift, add_sub_cancel_right]
  have h2 : ‖z‖ ≤ ‖zc G (G.shift z u)‖ + ‖zc G u‖ :=
    calc ‖z‖ = ‖zc G (G.shift z u) - zc G u‖ := by rw [← h1]
      _ ≤ _ := norm_sub_le _ _
  have h3 : ‖zc G (G.shift z u)‖ ≤ ∑ s ∈ X, ‖zc G s‖ :=
    Finset.single_le_sum (f := fun s => ‖zc G s‖) (fun _ _ => norm_nonneg _) hX
  have h4 : ‖zc G u‖ ≤ ∑ u ∈ T, ‖zc G u‖ :=
    Finset.single_le_sum (f := fun u => ‖zc G u‖) (fun _ _ => norm_nonneg _) hu
  linarith

theorem norm_vec_ge (a b : ℤ) : (|a| : ℝ) ≤ ‖(![a, b] : Pt 2)‖ ∧ (|b| : ℝ) ≤ ‖(![a, b] : Pt 2)‖ := by
  constructor
  · have := norm_le_pi_norm (![a, b] : Pt 2) 0
    simpa [Int.norm_eq_abs] using this
  · have := norm_le_pi_norm (![a, b] : Pt 2) 1
    simpa [Int.norm_eq_abs] using this

/-- Moving along a far row or column of `o`. -/
theorem rx_line (o : V) (T : Finset V) (i : Fin 2)
    (hT : ∀ u ∈ (rowWalk G o i).support, u ∈ T) (f : ℤ → Pt 2)
    (hf : ∀ t, f t + unitVec i = f (t + 1))
    (hfar : ∀ t, ∑ s ∈ X, ‖zc G s‖ + ∑ u ∈ T, ‖zc G u‖ < ‖f t‖) (a b : ℤ) :
    Rx G X (G.shift (f a) o) (G.shift (f b) o) := by
  have step : ∀ t, Rx G X (G.shift (f t) o) (G.shift (f (t + 1)) o) := by
    intro t
    have := rx_shift (X := X) (rowWalk G o i) (f t) fun u hu => far_avoid T (hfar t) u (hT u hu)
    rwa [← G.shift_add, hf] at this
  have up : ∀ (a : ℤ) (n : ℕ), Rx G X (G.shift (f a) o) (G.shift (f (a + n)) o) := by
    intro a n
    induction n with
    | zero =>
      simp only [Nat.cast_zero, add_zero]
      refine ⟨SimpleGraph.Walk.nil, fun z hz => ?_⟩
      rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
      rw [hz]
      exact far_avoid T (hfar a) o (hT o (rowWalk G o i).start_mem_support)
    | succ n ih =>
      have := rx_trans ih (step (a + n))
      rwa [show a + (n : ℤ) + 1 = a + ((n + 1 : ℕ) : ℤ) by push_cast; ring] at this
  rcases le_total a b with hab | hab
  · have := up a (b - a).toNat
    rwa [Int.toNat_of_nonneg (by omega), add_sub_cancel] at this
  · have := up b (a - b).toNat
    rw [Int.toNat_of_nonneg (by omega), add_sub_cancel] at this
    exact rx_symm this

theorem coord_large {z : Pt 2} {N : ℝ} (hN : 0 < N) (h : N ≤ ‖z‖) :
    N ≤ |(z 0 : ℝ)| ∨ N ≤ |(z 1 : ℝ)| := by
  by_contra hcon
  simp only [not_or, not_le] at hcon
  have : ‖z‖ < N := by
    refine (pi_norm_lt_iff hN).2 fun j => ?_
    fin_cases j
    · simpa [Int.norm_eq_abs] using hcon.1
    · simpa [Int.norm_eq_abs] using hcon.2
  linarith

end FarAux

/-- **One-endedness for the core.** -/
theorem core_reach {X : Finset V} (hX : X.card ≤ 2) {u v : V} (hu : IsCore G u) (hv : IsCore G v)
    (huX : u ∉ X) (hvX : v ∉ X) : ∃ p : G.graph.Walk u v, ∀ z ∈ p.support, z ∉ X := by
  classical
  obtain ⟨o⟩ := G.connected.nonempty
  let q : (r : V) → G.graph.Walk r o := fun r => (G.connected.preconnected r o).some
  obtain ⟨T, hT0, hT1, hTq⟩ : ∃ T : Finset V, (∀ u ∈ (rowWalk G o 0).support, u ∈ T) ∧
      (∀ u ∈ (rowWalk G o 1).support, u ∈ T) ∧ ∀ r ∈ R₀ G, ∀ u ∈ (q r).support, u ∈ T :=
    ⟨(rowWalk G o 0).support.toFinset ∪ (rowWalk G o 1).support.toFinset ∪
      (R₀ G).biUnion fun r => (q r).support.toFinset,
      fun u hu => Finset.mem_union_left _ (Finset.mem_union_left _ (List.mem_toFinset.2 hu)),
      fun u hu => Finset.mem_union_left _ (Finset.mem_union_right _ (List.mem_toFinset.2 hu)),
      fun r hr u hu => Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨r, hr, List.mem_toFinset.2 hu⟩)⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (∑ s ∈ X, ‖zc G s‖ + ∑ u ∈ T, ‖zc G u‖)
  have hB : 0 ≤ ∑ s ∈ X, ‖zc G s‖ + ∑ u ∈ T, ‖zc G u‖ :=
    add_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hN0 : (0 : ℝ) < N := lt_of_le_of_lt hB hN
  have hrow : ∀ c : ℤ, (N : ℝ) ≤ |(c : ℝ)| → ∀ a b : ℤ,
      FarAux.Rx G X (G.shift ![a, c] o) (G.shift ![b, c] o) := fun c hc a b =>
    FarAux.rx_line o T 0 hT0 (fun t => ![t, c])
      (fun t => by funext j; fin_cases j <;> simp [unitVec])
      (fun t => lt_of_lt_of_le hN (hc.trans (by exact_mod_cast (FarAux.norm_vec_ge t c).2))) a b
  have hcol : ∀ c : ℤ, (N : ℝ) ≤ |(c : ℝ)| → ∀ a b : ℤ,
      FarAux.Rx G X (G.shift ![c, a] o) (G.shift ![c, b] o) := fun c hc a b =>
    FarAux.rx_line o T 1 hT1 (fun t => ![c, t])
      (fun t => by funext j; fin_cases j <;> simp [unitVec])
      (fun t => lt_of_lt_of_le hN (hc.trans (by exact_mod_cast (FarAux.norm_vec_ge c t).1))) a b
  set hub := G.shift ![(N : ℤ), N] o
  have hNN : (N : ℝ) ≤ |((N : ℤ) : ℝ)| := by simp
  have hfar : ∀ z : Pt 2, (N : ℝ) ≤ |(z 0 : ℝ)| ∨ (N : ℝ) ≤ |(z 1 : ℝ)| →
      FarAux.Rx G X (G.shift z o) hub := by
    intro z hz
    have hz' : z = ![z 0, z 1] := by funext j; fin_cases j <;> rfl
    rw [hz']
    rcases hz with h | h
    · exact FarAux.rx_trans (hcol (z 0) h (z 1) N) (hrow N hNN (z 0) N)
    · exact FarAux.rx_trans (hrow (z 1) h (z 0) N) (hcol N hNN (z 1) N)
  have hvert : ∀ t, (N : ℝ) ≤ ‖zc G t‖ → FarAux.Rx G X t hub := by
    intro t ht
    have h1 := FarAux.rx_shift (X := X) (q (rep G t)) (zc G t) fun u hu =>
      FarAux.far_avoid T (lt_of_lt_of_le hN ht) u (hTq _ (rep_mem_R₀ G t) u hu)
    rw [shift_zc] at h1
    exact FarAux.rx_trans h1 (hfar _ (FarAux.coord_large hN0 ht))
  -- the near vertices are finitely many
  have hnear : {t : V | ‖zc G t‖ < N}.Finite := by
    refine (((R₀ G) ×ˢ (Fintype.piFinset fun _ : Fin 2 => Finset.Icc (-(N : ℤ)) N)).image
      fun p => G.shift p.2 p.1).finite_toSet.subset fun t ht => ?_
    refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨(rep G t, zc G t), Finset.mem_product.2
      ⟨rep_mem_R₀ G t, Fintype.mem_piFinset.2 fun j => Finset.mem_Icc.2 ?_⟩, shift_zc G t⟩)
    have h1 := (norm_le_pi_norm (zc G t) j).trans_lt ht
    rw [Int.norm_eq_abs] at h1
    have h2 : |zc G t j| < (N : ℤ) := by exact_mod_cast h1
    constructor <;> linarith [abs_lt.1 h2]
  -- a core vertex outside `X` reaches the hub
  have hinf : ∀ w, IsCore G w → w ∉ X → FarAux.Rx G X w hub := by
    intro w hw hwX
    by_contra hno
    set A := {t : V | FarAux.Rx G X w t}
    have hA : A ⊆ {t : V | ‖zc G t‖ < N} := fun t ht => by
      by_contra h
      exact hno (FarAux.rx_trans ht (hvert t (not_lt.1 h)))
    have hAf := hnear.subset hA
    have hpre : ∀ t ∈ A, ∀ (p : G.graph.Walk w t), (∀ z ∈ p.support, z ∉ X) →
        ∀ z ∈ p.support, z ∈ A := by
      intro t _ p hp z hz
      exact ⟨p.takeUntil z hz, fun y hy => hp y (p.support_takeUntil_subset_support hz hy)⟩
    refine hw X hAf.toFinset ⟨hX, ?_, ⟨w, hAf.mem_toFinset.2 ⟨SimpleGraph.Walk.nil, fun z hz => by
      rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz; rw [hz]; exact hwX⟩⟩, ?_, ?_⟩
      (hAf.mem_toFinset.2 ⟨SimpleGraph.Walk.nil, fun z hz => by
        rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz; rw [hz]; exact hwX⟩)
    · rw [Finset.disjoint_left]
      intro z hzX hzA
      obtain ⟨p, hp⟩ := hAf.mem_toFinset.1 hzA
      exact hp z p.end_mem_support hzX
    · intro a ha b hb
      obtain ⟨p, hp⟩ := hAf.mem_toFinset.1 (Finset.mem_coe.1 ha)
      obtain ⟨p', hp'⟩ := hAf.mem_toFinset.1 (Finset.mem_coe.1 hb)
      refine ⟨p.reverse.append p', fun z hz => Finset.mem_coe.2 (hAf.mem_toFinset.2 ?_)⟩
      rcases (SimpleGraph.Walk.mem_support_append_iff _ _).1 hz with h1 | h1
      · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h1
        exact hpre a (hAf.mem_toFinset.1 (Finset.mem_coe.1 ha)) p hp z h1
      · exact hpre b (hAf.mem_toFinset.1 (Finset.mem_coe.1 hb)) p' hp' z h1
    · intro a ha b hab
      by_cases hbX : b ∈ X
      · exact Or.inl hbX
      · right
        obtain ⟨p, hp⟩ := hAf.mem_toFinset.1 ha
        refine hAf.mem_toFinset.2 ⟨p.concat hab, fun z hz => ?_⟩
        rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hz
        rcases hz with hz | hz
        · exact hp z hz
        · rw [hz]; exact hbX
  exact FarAux.rx_trans (hinf u hu huX) (FarAux.rx_symm (hinf v hv hvX))

/-- Two connected sets joined by an edge have connected union. -/
theorem gconnected_union {A B : Set V} (hA : GConnected G.graph A) (hB : GConnected G.graph B)
    {a b : V} (ha : a ∈ A) (hb : b ∈ B) (hab : G.graph.Adj a b) : GConnected G.graph (A ∪ B) := by
  have key : ∀ x ∈ A, ∀ y ∈ B, ∃ p : G.graph.Walk x y, ∀ z ∈ p.support, z ∈ A ∪ B := by
    intro x hx y hy
    obtain ⟨p, hp⟩ := hA x hx a ha
    obtain ⟨q, hq⟩ := hB b hb y hy
    refine ⟨p.append (SimpleGraph.Walk.cons hab q), fun z hz => ?_⟩
    rw [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.support_cons,
      List.mem_cons] at hz
    rcases hz with hz | hz | hz
    · exact Or.inl (hp z hz)
    · rw [hz]; exact Or.inl ha
    · exact Or.inr (hq z hz)
  rintro x (hx | hx) y (hy | hy)
  · obtain ⟨p, hp⟩ := hA x hx y hy; exact ⟨p, fun z hz => Or.inl (hp z hz)⟩
  · exact key x hx y hy
  · obtain ⟨p, hp⟩ := key y hy x hx
    exact ⟨p.reverse, fun z hz => hp z (by rwa [SimpleGraph.Walk.support_reverse,
      List.mem_reverse] at hz)⟩
  · obtain ⟨p, hp⟩ := hB x hx y hy; exact ⟨p, fun z hz => Or.inr (hp z hz)⟩

open Classical in
/-- **Item 2: maximal pieces have their boundary in the core.** -/
theorem noncore_piece {w : V} (hw : ¬ IsCore G w) :
    ∃ S C, IsPiece G S C ∧ w ∈ C ∧ ∀ s ∈ S, IsCore G s := by
  obtain ⟨M, hM⟩ := piece_card_le G
  set P : ℕ → Prop := fun n => ∃ S C, IsPiece G S C ∧ w ∈ C ∧ C.card = n
  have hP0 : ∃ n, P n := by
    simp only [IsCore, not_forall, not_not] at hw
    obtain ⟨S, C, h, hwC⟩ := hw
    exact ⟨_, S, C, h, hwC, rfl⟩
  obtain ⟨n₀, hn₀⟩ := hP0
  have hn₀M : n₀ ≤ M := by obtain ⟨S, C, h, -, rfl⟩ := hn₀; exact hM S C h
  set n := Nat.findGreatest P M
  have hmax : ∀ S C, IsPiece G S C → w ∈ C → C.card ≤ n := fun S C h hw =>
    Nat.le_findGreatest (hM S C h) ⟨S, C, h, hw, rfl⟩
  obtain ⟨S, C, h, hwC, hcard⟩ : P n := Nat.findGreatest_spec hn₀M hn₀
  set S' := S.filter fun s => ∃ c ∈ C, G.graph.Adj c s
  have h' : IsPiece G S' C := ⟨(Finset.card_filter_le _ _).trans h.card_le,
    Finset.disjoint_of_subset_left (Finset.filter_subset _ _) h.disjoint, h.nonempty,
    h.connected, fun x hx y hxy => by
      rcases h.closed x hx y hxy with h1 | h1
      · exact Or.inl (Finset.mem_filter.2 ⟨h1, x, hx, hxy⟩)
      · exact Or.inr h1⟩
  refine ⟨S', C, h', hwC, fun s hs => ?_⟩
  obtain ⟨hsS, c, hc, hcs⟩ := Finset.mem_filter.1 hs
  intro S'' C'' h'' hsC''
  have hsC : s ∉ C := Finset.disjoint_left.1 h.disjoint hsS
  by_cases hdis : Disjoint S'' C
  · -- `C ∪ {s} ⊆ C''`
    have hcC'' : c ∈ C'' := by
      rcases h''.closed s hsC'' c hcs.symm with h1 | h1
      · exact absurd hc (Finset.disjoint_left.1 hdis h1)
      · exact h1
    have hCC'' : C ⊆ C'' := by
      intro c' hc'
      obtain ⟨p, hp⟩ := h.connected c (Finset.mem_coe.2 hc) c' (Finset.mem_coe.2 hc')
      exact walk_stays h'' p hcC'' (fun z hz hzS => Finset.disjoint_left.1 hdis hzS (hp z hz))
        c' p.end_mem_support
    have hlt : C.card < C''.card :=
      Finset.card_lt_card ⟨hCC'', fun hsub => hsC (hsub hsC'')⟩
    have := hmax S'' C'' h'' (hCC'' hwC)
    omega
  · -- `C ∪ C''` is a larger piece
    obtain ⟨t, htS'', htC⟩ := Finset.not_disjoint_iff.1 hdis
    set U := C ∪ C''
    set T := (S' ∪ S'') \ U
    have hcard1 : (S' \ U).card + 1 ≤ S'.card := by
      have := Finset.card_sdiff_add_card_inter S' U
      have h1 : 1 ≤ (S' ∩ U).card :=
        Finset.card_pos.2 ⟨s, Finset.mem_inter.2 ⟨hs, Finset.mem_union_right _ hsC''⟩⟩
      omega
    have hcard2 : (S'' \ U).card + 1 ≤ S''.card := by
      have := Finset.card_sdiff_add_card_inter S'' U
      have h1 : 1 ≤ (S'' ∩ U).card :=
        Finset.card_pos.2 ⟨t, Finset.mem_inter.2 ⟨htS'', Finset.mem_union_left _ htC⟩⟩
      omega
    have hT : T.card ≤ 2 := by
      have : T ⊆ (S' \ U) ∪ (S'' \ U) := by
        intro z hz
        obtain ⟨hz1, hz2⟩ := Finset.mem_sdiff.1 hz
        rcases Finset.mem_union.1 hz1 with h1 | h1
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨h1, hz2⟩)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨h1, hz2⟩)
      have := (Finset.card_le_card this).trans (Finset.card_union_le _ _)
      have := h'.card_le; have := h''.card_le
      omega
    have hU : IsPiece G T U := by
      refine ⟨hT, Finset.sdiff_disjoint, h.nonempty.mono Finset.subset_union_left, ?_, ?_⟩
      · rw [Finset.coe_union]
        exact gconnected_union h.connected h''.connected (Finset.mem_coe.2 hc)
          (Finset.mem_coe.2 hsC'') hcs
      · intro x hx y hxy
        by_cases hyU : y ∈ U
        · exact Or.inr hyU
        · left
          refine Finset.mem_sdiff.2 ⟨?_, hyU⟩
          rcases Finset.mem_union.1 hx with hx | hx
          · rcases h'.closed x hx y hxy with h1 | h1
            · exact Finset.mem_union_left _ h1
            · exact absurd (Finset.mem_union_left _ h1) hyU
          · rcases h''.closed x hx y hxy with h1 | h1
            · exact Finset.mem_union_right _ h1
            · exact absurd (Finset.mem_union_right _ h1) hyU
    have hlt : C.card < U.card :=
      Finset.card_lt_card ⟨Finset.subset_union_left, fun hsub =>
        hsC (hsub (Finset.mem_union_right _ hsC''))⟩
    have := hmax T U hU (Finset.mem_union_left _ hwC)
    omega

theorem comp_sub {w : V} {S C : Finset V} (h : IsPiece G S C) (hwC : w ∈ C)
    (hS : ∀ s ∈ S, IsCore G s) : comp G w ⊆ C := by
  rintro v ⟨p, hp⟩
  exact walk_stays h p hwC (fun z hz hzS => hp z hz (hS z hzS)) v p.end_mem_support

theorem att_sub {w : V} {S C : Finset V} (h : IsPiece G S C) (hwC : w ∈ C)
    (hS : ∀ s ∈ S, IsCore G s) : att G w ⊆ S := by
  rintro x ⟨hx, v, hv, hvx⟩
  rcases h.closed v (comp_sub h hwC hS hv) x hvx with h1 | h1
  · exact h1
  · exact absurd h1 (hx S C h)

theorem comp_finite {w : V} (hw : ¬ IsCore G w) : (comp G w).Finite := by
  obtain ⟨S, C, h, hwC, hS⟩ := noncore_piece hw
  exact C.finite_toSet.subset (comp_sub h hwC hS)

theorem mem_comp_self {w : V} (hw : ¬ IsCore G w) : w ∈ comp G w :=
  ⟨SimpleGraph.Walk.nil, fun z hz => by
    rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz; rw [hz]; exact hw⟩

theorem not_core_of_mem_comp {w v : V} (hv : v ∈ comp G w) : ¬ IsCore G v := by
  obtain ⟨p, hp⟩ := hv; exact hp v p.end_mem_support

theorem mem_comp_of_adj {w v y : V} (hv : v ∈ comp G w) (hvy : G.graph.Adj v y)
    (hy : ¬ IsCore G y) : y ∈ comp G w := by
  obtain ⟨p, hp⟩ := hv
  refine ⟨p.concat hvy, fun z hz => ?_⟩
  rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hz
  rcases hz with hz | hz
  · exact hp z hz
  · rw [hz]; exact hy

theorem comp_eq {w v : V} (hv : v ∈ comp G w) : comp G v = comp G w := by
  obtain ⟨p, hp⟩ := hv
  ext u; constructor
  · rintro ⟨q, hq⟩
    refine ⟨p.append q, fun z hz => ?_⟩
    rcases (SimpleGraph.Walk.mem_support_append_iff _ _).1 hz with h1 | h1
    · exact hp z h1
    · exact hq z h1
  · rintro ⟨q, hq⟩
    refine ⟨p.reverse.append q, fun z hz => ?_⟩
    rcases (SimpleGraph.Walk.mem_support_append_iff _ _).1 hz with h1 | h1
    · exact hp z (by rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h1)
    · exact hq z h1

theorem att_eq {w v : V} (hv : v ∈ comp G w) : att G v = att G w := by
  simp only [att, comp_eq hv]

theorem infinite_V (G : PeriodicPlaneGraph V) : Infinite V := by
  obtain ⟨r⟩ := G.connected.nonempty
  exact Infinite.of_injective (fun z : Pt 2 => G.shift z r) fun _ _ h => shift_inj G h

/-- A walk from the component of `w` to a vertex outside it passes an attachment. -/
theorem att_of_walk {w : V} : ∀ {a t : V} (_ : G.graph.Walk a t), a ∈ comp G w →
    t ∉ comp G w → (att G w).Nonempty
  | _, _, .nil, ha, ht => absurd ha ht
  | _, _, @SimpleGraph.Walk.cons _ _ _ b _ hab q, ha, ht => by
    by_cases hb : IsCore G b
    · exact ⟨b, hb, _, ha, hab⟩
    · exact att_of_walk q (mem_comp_of_adj ha hab hb) ht

theorem att_nonempty {w : V} (hw : ¬ IsCore G w) : (att G w).Nonempty := by
  haveI := infinite_V G
  obtain ⟨t, ht⟩ := (comp_finite hw).infinite_compl.nonempty
  exact att_of_walk (G.connected.preconnected w t).some (mem_comp_self hw) ht

theorem att_ncard_le (w : V) : (att G w).ncard ≤ 2 := by
  by_cases hw : IsCore G w
  · have : att G w = ∅ := by
      ext x; simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨-, v, hv, -⟩
      obtain ⟨p, hp⟩ := hv
      exact hp w p.start_mem_support hw
    rw [this, Set.ncard_empty]; omega
  · obtain ⟨S, C, h, hwC, hS⟩ := noncore_piece hw
    calc (att G w).ncard ≤ (S : Set V).ncard := Set.ncard_le_ncard (att_sub h hwC hS) S.finite_toSet
      _ = S.card := Set.ncard_coe_finset S
      _ ≤ 2 := h.card_le

theorem comp_shift_sub (a : Pt 2) (w : V) : G.shift a '' comp G w ⊆ comp G (G.shift a w) := by
  rintro _ ⟨v, ⟨p, hp⟩, rfl⟩
  refine ⟨shiftWalk a p, fun z hz => ?_⟩
  rw [support_shiftWalk, List.mem_map] at hz
  obtain ⟨z', hz', rfl⟩ := hz
  rw [isCore_shift]; exact hp z' hz'

theorem comp_shift (a : Pt 2) (w : V) : comp G (G.shift a w) = G.shift a '' comp G w := by
  refine Set.Subset.antisymm (fun v hv => ?_) (comp_shift_sub a w)
  have := comp_shift_sub (-a) (G.shift a w) ⟨v, hv, rfl⟩
  rw [shift_neg_shift] at this
  exact ⟨_, this, shift_shift_neg G a v⟩

theorem att_shift (a : Pt 2) (w : V) : att G (G.shift a w) = G.shift a '' att G w := by
  ext x; simp only [att, comp_shift, Set.mem_setOf_eq, Set.mem_image]
  constructor
  · rintro ⟨hx, _, ⟨v, hv, rfl⟩, hvx⟩
    refine ⟨G.shift (-a) x, ⟨(isCore_shift (-a) x).2 hx, v, hv, ?_⟩, shift_shift_neg G a x⟩
    rw [← G.shift_adj a, shift_shift_neg]; exact hvx
  · rintro ⟨x, ⟨hx, v, hv, hvx⟩, rfl⟩
    exact ⟨(isCore_shift a x).2 hx, _, ⟨v, hv, rfl⟩, (G.shift_adj a v x).2 hvx⟩

/-- **The core is not empty.** -/
theorem core_exists (G : PeriodicPlaneGraph V) : ∃ v, IsCore G v := by
  obtain ⟨w⟩ := G.connected.nonempty
  by_cases hw : IsCore G w
  · exact ⟨w, hw⟩
  · obtain ⟨x, hx, -⟩ := att_nonempty hw
    exact ⟨x, hx⟩

end StationaryHarmonic.Lattice.PlanarPeriodic.CoreAux
