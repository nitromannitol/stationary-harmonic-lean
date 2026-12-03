import StationaryHarmonic.ConductanceRange

/-!
A periodic network in coordinates determined by representatives of a free lattice action.
-/

noncomputable section

namespace StationaryHarmonic

variable {d : ℕ} {V : Type} [AddAction (Pt d) V] [Fintype (OrbitIndex d V)]

/-- Express the total conductances of a periodic graph in its chosen lattice coordinates. -/
def networkOfAction (rep : OrbitIndex d V → V)
    (hrep : ∀ i, orbitIndex (d := d) (rep i) = i)
    (hfree : ∀ v : V, Function.Injective (fun a : Pt d => a +ᵥ v))
    (A : V → V → ℝ) (hnonneg : ∀ v w, 0 ≤ A v w) (hsymm : ∀ v w, A v w = A w v)
    (htranslate : ∀ (a : Pt d) (v w : V), A (a +ᵥ v) (a +ᵥ w) = A v w)
    (hfinite : ∀ v, {w | A v w ≠ 0}.Finite) :
    Network d (OrbitIndex d V) where
  c i j b := A (rep i) (orbitCoordinates rep hrep hfree (b, j))
  R := conductanceRange rep hrep hfree fun v => (hfinite v).toFinset
  nonneg i j b := hnonneg _ _
  symm i j b := by
    simp only [orbitCoordinates_apply]
    calc
      A (rep i) (b +ᵥ rep j) =
          A ((-b) +ᵥ rep i) ((-b) +ᵥ (b +ᵥ rep j)) := (htranslate (-b) _ _).symm
      _ = A (rep j) ((-b) +ᵥ rep i) := by
        rw [← add_vadd, neg_add_cancel, zero_vadd]
        exact hsymm _ _
  finiteRange i j b hb :=
    nonzero_conductance_shift_mem_cube rep hrep hfree A
      (fun v => (hfinite v).toFinset) (fun v _ hw => (Set.Finite.mem_toFinset (hfinite v)).2 hw)
      i j b hb

/-- The coefficient at the coordinate displacement is the original total conductance. -/
theorem networkOfAction_c_sub (rep : OrbitIndex d V → V)
    (hrep : ∀ i, orbitIndex (d := d) (rep i) = i)
    (hfree : ∀ v : V, Function.Injective (fun a : Pt d => a +ᵥ v))
    (A : V → V → ℝ) (hnonneg : ∀ v w, 0 ≤ A v w) (hsymm : ∀ v w, A v w = A w v)
    (htranslate : ∀ (a : Pt d) (v w : V), A (a +ᵥ v) (a +ᵥ w) = A v w)
    (hfinite : ∀ v, {w | A v w ≠ 0}.Finite)
    (i j : OrbitIndex d V) (x y : Pt d) :
    (networkOfAction rep hrep hfree A hnonneg hsymm htranslate hfinite).c i j (y - x) =
      A (orbitCoordinates rep hrep hfree (x, i)) (orbitCoordinates rep hrep hfree (y, j)) := by
  change A (rep i) (orbitCoordinates rep hrep hfree (y - x, j)) = _
  simp only [orbitCoordinates_apply]
  have hxy : x + (y - x) = y := by abel
  calc
    A (rep i) ((y - x) +ᵥ rep j) =
        A (x +ᵥ rep i) (x +ᵥ ((y - x) +ᵥ rep j)) := (htranslate x _ _).symm
    _ = A (x +ᵥ rep i) (y +ᵥ rep j) := by rw [← add_vadd, hxy]

/-- Connectivity in action coordinates is equivalent to connectivity by positive off-diagonal
total conductance. Positive loop conductance does not change the paths between vertices. -/
theorem networkOfAction_connected_iff (rep : OrbitIndex d V → V)
    (hrep : ∀ i, orbitIndex (d := d) (rep i) = i)
    (hfree : ∀ v : V, Function.Injective (fun a : Pt d => a +ᵥ v))
    (A : V → V → ℝ) (hnonneg : ∀ v w, 0 ≤ A v w) (hsymm : ∀ v w, A v w = A w v)
    (htranslate : ∀ (a : Pt d) (v w : V), A (a +ᵥ v) (a +ᵥ w) = A v w)
    (hfinite : ∀ v, {w | A v w ≠ 0}.Finite) :
    (networkOfAction rep hrep hfree A hnonneg hsymm htranslate hfinite).Connected ↔
      ∀ v w : V, Relation.ReflTransGen (fun v w => v ≠ w ∧ 0 < A v w) v w := by
  classical
  let G := networkOfAction rep hrep hfree A hnonneg hsymm htranslate hfinite
  let e := orbitCoordinates rep hrep hfree
  let adj : V → V → Prop := fun v w => v ≠ w ∧ 0 < A v w
  change G.Connected ↔ ∀ v w : V, Relation.ReflTransGen adj v w
  have hadj (x y : Pt d × OrbitIndex d V) : G.Adj x y ↔ 0 < A (e x) (e y) := by
    change 0 < G.c x.2 y.2 (y.1 - x.1) ↔ _
    rw [networkOfAction_c_sub rep hrep hfree A hnonneg hsymm htranslate hfinite]
  constructor
  · intro h v w
    have hforward (x y : Pt d × OrbitIndex d V) (hxy : G.Adj x y) :
        Relation.ReflTransGen adj (e x) (e y) := by
      by_cases heq : e x = e y
      · exact heq ▸ Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.single ⟨heq, (hadj x y).mp hxy⟩
    have hpath : Relation.ReflTransGen adj (e (e.symm v)) (e (e.symm w)) :=
      Relation.ReflTransGen.lift' e hforward _ _ (h (e.symm v) (e.symm w))
    simpa only [Equiv.apply_symm_apply] using hpath
  · intro h x y
    have hback (v w : V) (hvw : adj v w) : G.Adj (e.symm v) (e.symm w) := by
      exact (hadj _ _).2 (by simpa only [Equiv.apply_symm_apply] using hvw.2)
    have hpath : Relation.ReflTransGen G.Adj (e.symm (e x)) (e.symm (e y)) :=
      Relation.ReflTransGen.lift e.symm hback _ _ (h (e x) (e y))
    simpa only [Equiv.symm_apply_apply] using hpath

end StationaryHarmonic
