import StationaryHarmonic.Lattice.PlanarPeriodic.CoreRot
import StationaryHarmonic.Lattice.PlanarPeriodic.CoreCond

/-!
# Formalization, first extension: reduced planar networks

The interface between the reduction to the 3-connected core and Section 5.1 on the core.
A `ReducedNet` is what the core of a periodic plane graph is: an infinite, connected,
locally finite, **3-connected** simple graph with a translation action of `ℤ²` with finitely many
orbits, positions on which the action is the translation by a lattice, and a translation-invariant
rotation system of genus `0` with faces of bounded length.

* `core_reduction`: the core `V'` of `G` (the vertices in no finite component of `G - S`,
  `|S| ≤ 2`), adjacent when joined through non-core vertices, with the conductances of the reduced
  network (`red c`: the conductance of the edge plus the effective conductances of the finite pieces
  attached at its two ends, UCPlanar `StepOne`); harmonic functions restrict to harmonic functions,
  and a harmonic function vanishing on the core vanishes.
* `reduced_affine` (`Lattice/PlanarPeriodic/OnCore.lean`): Lemma 5.5 on a reduced network, from
  Lemmas 5.1, 5.3, 5.4 adapted.

| Lean | Statement |
| --- | --- |
| `ReducedNet` | the 3-connected core with its rotation system |
| `ReducedNet.Sublinear` | sublinearity (5.3) on the core |
| `PosCond` | positive symmetric conductances on the edges |
| `core_reduction` | the reduction to the 3-connected core |
-/

noncomputable section

open Finset MeasureTheory

namespace StationaryHarmonic.Lattice.PlanarPeriodic

/-- A reduced periodic planar network (the 3-connected core of a periodic plane graph). -/
structure ReducedNet (V' : Type) where
  /-- The graph. -/
  graph : SimpleGraph V'
  locallyFinite : graph.LocallyFinite
  connected : graph.Connected
  infinite : Infinite V'
  /-- 3-connectivity: removing at most two vertices leaves the graph connected. -/
  threeConnected : ∀ X : Finset V', X.card ≤ 2 → ∀ u v, u ∉ X → v ∉ X →
    ∃ p : graph.Walk u v, ∀ x ∈ p.support, x ∉ X
  /-- The rotation system, of genus `0`, with faces of bounded length. -/
  rot : RotationSystem graph
  genus0 : rot.Genus0
  faceLength : ∃ ℓ : ℕ, rot.FaceLengthLE ℓ
  /-- The positions and the action of `ℤ²` by the translations of the lattice `period(ℤ²)`. -/
  pos : V' → Plane
  pos_injective : Function.Injective pos
  finite_pos : ∀ R : ℝ, {x | ‖pos x‖ ≤ R}.Finite
  period : Plane ≃ₗ[ℝ] Plane
  shift : Pt 2 → V' → V'
  shift_zero : ∀ x, shift 0 x = x
  shift_add : ∀ a b x, shift (a + b) x = shift a (shift b x)
  shift_adj : ∀ a x y, graph.Adj (shift a x) (shift a y) ↔ graph.Adj x y
  shift_rot : ∀ a x y, rot.succ (shift a x) (shift a y) = shift a (rot.succ x y)
  pos_shift : ∀ a x, pos (shift a x) = pos x + period (fun i => (a i : ℝ))
  representatives : Finset V'
  covers : ∀ x, ∃ v ∈ representatives, ∃ a, shift a v = x

attribute [instance] ReducedNet.locallyFinite

namespace ReducedNet

variable {V' : Type}

/-- Sublinearity (5.3) on a reduced network: `|Φ(x) - pos(x)| ≤ ε |pos(x)| + C_ε`. -/
def Sublinear (N : ReducedNet V') (Φ : V' → Fin 2 → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x, ‖Φ x - N.pos x‖ ≤ ε * ‖N.pos x‖ + C

/-- The translate `c(τ_z x, τ_z y)` of a conductance field on a reduced network. -/
def shiftCond (N : ReducedNet V') (z : Pt 2) (c : V' → V' → ℝ) : V' → V' → ℝ :=
  fun x y => c (N.shift z x) (N.shift z y)

/-- The translate `f(τ_z x)` of a function on a reduced network. -/
def shiftFun (N : ReducedNet V') (z : Pt 2) (f : V' → ℝ) : V' → ℝ := fun x => f (N.shift z x)

/-- The translate of a field of increments on a reduced network. -/
def shiftIncr (N : ReducedNet V') (z : Pt 2) (g : V' → V' → Fin 2 → ℝ) : V' → V' → Fin 2 → ℝ :=
  fun x y => g (N.shift z x) (N.shift z y)

end ReducedNet

/-- Positive symmetric conductances on the edges of a graph. -/
def PosCond {W : Type} (H : SimpleGraph W) (c : W → W → ℝ) : Prop :=
  ∀ v w, H.Adj v w → 0 < c v w ∧ c v w = c w v

variable {V : Type}

namespace CoreAux

open CorrAux

variable (G : PeriodicPlaneGraph V)

/-- The translations of the core. -/
def coreShift (a : Pt 2) (x : {v : V // IsCore G v}) : {v : V // IsCore G v} :=
  ⟨G.shift a x.1, (isCore_shift a x.1).2 x.2⟩

open Classical in
/-- **The core as a reduced network.** -/
def coreNet : ReducedNet {v : V // IsCore G v} where
  graph := coreGraph G
  locallyFinite := inferInstance
  connected := coreGraph_connected
  infinite := core_infinite
  threeConnected := coreGraph_threeConnected
  rot := coreRot G
  genus0 := (coreRot G).genus0_of_separatesCycles coreRot_separatesCycles
  faceLength := coreRot_faceLength
  pos x := G.pos x.1
  pos_injective := fun x y h => Subtype.ext (G.pos_injective h)
  finite_pos R := by
    refine ((G.finite_squares R).preimage Subtype.val_injective.injOn).subset fun x hx => ?_
    intro i
    have := (norm_le_pi_norm (G.pos x.1) i).trans hx
    rwa [Real.norm_eq_abs] at this
  period := G.period
  shift := coreShift G
  shift_zero x := Subtype.ext (G.shift_zero x.1)
  shift_add a b x := Subtype.ext (G.shift_add a b x.1)
  shift_adj a x y := coreAdj_shift a x.1 y.1
  shift_rot a x y := by
    classical
    apply Subtype.ext
    have hsucc : ∀ x y : {v : V // IsCore G v}, (coreRot G).succ x y =
        if h : CoreAdj G x.1 y.1 then ⟨rotSucc G x.1 y.1, (rotSucc_spec h).2.2.2.1⟩ else y :=
      fun _ _ => rfl
    change ((coreRot G).succ (coreShift G a x) (coreShift G a y)).1 =
      G.shift a ((coreRot G).succ x y).1
    rw [hsucc, hsucc]
    simp only [coreShift]
    by_cases h : CoreAdj G x.1 y.1
    · rw [dif_pos ((coreAdj_shift a x.1 y.1).2 h), dif_pos h]
      -- `coreRot_shift` holds for adjacent `x`, `y`
      exact coreRot_shift a x.1 y.1 h
    · rw [dif_neg (fun h' => h ((coreAdj_shift a x.1 y.1).1 h')), dif_neg h]
  pos_shift a x := G.pos_shift a x.1
  representatives := (R₀ G).subtype (IsCore G)
  covers x := by
    have hr : IsCore G (rep G x.1) := by
      have := (isCore_shift (G := G) (zc G x.1) (rep G x.1)).1
      rw [shift_zc] at this; exact this x.2
    refine ⟨⟨rep G x.1, hr⟩, Finset.mem_subtype.2 (rep_mem_R₀ G x.1), zc G x.1, ?_⟩
    exact Subtype.ext (shift_zc G x.1)

end CoreAux

/-- **The 3-connected core.** The core of `G` is a reduced network `N` on a type `V'` with an
injection `ι : V' → V` commuting with the translations and the positions; the reduced conductances
`red c` are equivariant, measurable, positive and symmetric on the edges of the core; harmonic
functions on `G` restrict to harmonic functions on the core for the reduced conductances; and a
function harmonic on `G` that vanishes on the core vanishes. -/
theorem core_reduction (G : PeriodicPlaneGraph V) :
    ∃ (V' : Type) (N : ReducedNet V') (ι : V' → V) (red : (V → V → ℝ) → V' → V' → ℝ),
      Function.Injective ι ∧ N.period = G.period ∧ (∀ x, N.pos x = G.pos (ι x)) ∧
      (∀ a x, ι (N.shift a x) = G.shift a (ι x)) ∧
      (∀ a c, red (shiftCond G a c) = N.shiftCond a (red c)) ∧
      Measurable red ∧
      (∀ c, PosCond G.graph c → PosCond N.graph (red c)) ∧
      (∀ c f, PosCond G.graph c → GraphHarmonic G.graph c f →
        GraphHarmonic N.graph (red c) (f ∘ ι)) ∧
      (∀ c f, PosCond G.graph c → GraphHarmonic G.graph c f → (∀ x, f (ι x) = 0) →
        ∀ v, f v = 0) := by
  open CoreAux in
  refine ⟨{v : V // IsCore G v}, coreNet G, Subtype.val, fun c x y => red G c x.1 y.1,
    Subtype.val_injective, rfl, fun x => rfl, fun a x => rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro a c; funext x y; exact red_shift a c x.1 y.1
  · exact measurable_pi_lambda _ fun x => measurable_pi_lambda _ fun y => measurable_red x.1 y.1
  · intro c hc x y hxy
    have hc' : PosC (G := G) c := hc
    show 0 < red G c x.1 y.1 ∧ red G c x.1 y.1 = red G c y.1 x.1
    rw [red_eq hc' x.2, red_eq hc' y.2]
    exact ⟨red0_pos hc' hxy, red0_symm hc' hxy⟩
  · intro c f hc hf x
    have hc' : PosC (G := G) c := hc
    have := harm_red hc' hf x
    rw [← this]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [Function.comp, red_eq hc' x.2]
  · intro c f hc hf h0 v
    exact harm_vanish hc hf (fun w hw => h0 ⟨w, hw⟩) v

end StationaryHarmonic.Lattice.PlanarPeriodic
