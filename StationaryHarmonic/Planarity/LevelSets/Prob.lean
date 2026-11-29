import StationaryHarmonic.Planarity.LevelSets.Count

/-!
# Lemma 5.1, Step 2: translations and measurability

Helpers for `lemma_5_1_step_2_prob` and `lemma_5_1_step_2` (`Planarity/LevelSets.lean`):
`SqEvent f M ℓ z ↔ SqEvent (shiftF z f) M ℓ 0`, measurability of `{f | SqEvent f M ℓ 0}` ("different
components" is a countable condition on finite paths), and the stationarity identity
`P{SqEvent (h ω) M ℓ z} = P{SqEvent (h ω) M ℓ 0}`.
-/

noncomputable section

open Finset MeasureTheory

namespace StationaryHarmonic.Planarity.LevelSetsAux

open StationaryHarmonic.Homogenization StationaryHarmonic.Lattice

/-! ### Translations -/

theorem zadj_add {a b : Pt 2} (h : ZAdj a b) (z : Pt 2) : ZAdj (a + z) (b + z) := by
  obtain ⟨j, rfl | rfl⟩ := h
  · exact ⟨j, Or.inl (by abel)⟩
  · exact ⟨j, Or.inr (by abel)⟩

theorem rtg_map {A B : Set (Pt 2)} (g : Pt 2 → Pt 2) (hg : ∀ a b, RA A a b → RA B (g a) (g b))
    {x y : Pt 2} (h : Relation.ReflTransGen (RA A) x y) :
    Relation.ReflTransGen (RA B) (g x) (g y) := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact ih.tail (hg _ _ hbc)

theorem compOf_shift (A : Set (Pt 2)) (y z u : Pt 2) :
    u ∈ compOf {v | v + z ∈ A} y ↔ u + z ∈ compOf A (y + z) := by
  constructor
  · intro hu
    exact rtg_map (A := {v | v + z ∈ A}) (· + z)
      (fun a b hab => ⟨hab.1, hab.2.1, zadj_add hab.2.2 z⟩) hu
  · intro hu
    have := rtg_map (A := A) (B := {v | v + z ∈ A}) (· - z) (fun a b hab =>
      ⟨by simpa using hab.1, by simpa using hab.2.1, by
        simpa [sub_eq_add_neg] using zadj_add hab.2.2 (-z)⟩) hu
    simp only [add_sub_cancel_right] at this
    exact this

theorem extComp_shift (f : Pt 2 → ℝ) (M : ℝ) (y z : Pt 2) :
    extComp (fun x => f (x + z)) M y = {u | u + z ∈ extComp f M (y + z)} := by
  unfold extComp
  split_ifs
  · ext u; exact compOf_shift {u | M < f u} y z u
  · ext u; exact compOf_shift {u | f u < -M} y z u

theorem zconnected_image_sub {S : Finset (Pt 2)} (hS : ZConnected (S : Set (Pt 2))) (z : Pt 2) :
    ZConnected ((S.image (· - z) : Finset (Pt 2)) : Set (Pt 2)) := by
  classical
  intro u hu v hv
  simp only [coe_image, Set.mem_image, mem_coe] at hu hv
  obtain ⟨s, hs, rfl⟩ := hu
  obtain ⟨s', hs', rfl⟩ := hv
  exact rtg_map (A := (S : Set (Pt 2))) (· - z) (fun a b hab =>
    ⟨mem_coe.2 (mem_image_of_mem _ hab.1), mem_coe.2 (mem_image_of_mem _ hab.2.1), by
      simpa [sub_eq_add_neg] using zadj_add hab.2.2 (-z)⟩) (hS s hs s' hs')

theorem threeComps_shift {f g : Pt 2 → ℝ} {M : ℝ} {S : Finset (Pt 2)} {y : Fin 3 → Pt 2}
    (z : Pt 2) (hg : ∀ x, g x = f (x + z)) (h : ThreeComps f M S y) :
    ThreeComps g M (S.image (· - z)) (fun i => y i - z) := by
  classical
  obtain rfl : g = fun x => f (x + z) := funext hg
  obtain ⟨hc, hS, hy, hd⟩ := h
  refine ⟨zconnected_image_sub hc z, ?_, fun i => ?_, ?_⟩
  · intro x hx
    obtain ⟨s, hs, rfl⟩ := mem_image.1 hx
    simpa using hS s hs
  · obtain ⟨hyM, s, hs, hsy⟩ := hy i
    refine ⟨by simpa using hyM, s - z, mem_image_of_mem _ hs, ?_⟩
    simpa [sub_eq_add_neg] using zadj_add hsy (-z)
  · intro i j hij heq
    apply hd hij
    rw [extComp_shift, extComp_shift] at heq
    simp only [sub_add_cancel] at heq
    ext w
    simpa using Set.ext_iff.1 heq (w - z)

theorem sqEvent_shift (f : Pt 2 → ℝ) (M : ℝ) (ℓ : ℕ) (z : Pt 2) :
    SqEvent f M ℓ z ↔ SqEvent (fun x => f (x + z)) M ℓ 0 := by
  classical
  have hbox : ∀ x : Pt 2, x ∈ sqBox z ℓ ↔ x - z ∈ sqBox 0 ℓ := by
    intro x
    simp only [sqBox, Fintype.mem_piFinset, Finset.mem_Icc, Pi.zero_apply, Pi.sub_apply]
    exact forall_congr' fun i => by omega
  constructor
  · rintro ⟨S, y, hS, hy, h3⟩
    refine ⟨S.image (· - z), fun i => y i - z, fun x hx => ?_, fun i => (hbox _).1 (hy i),
      threeComps_shift z (fun _ => rfl) h3⟩
    obtain ⟨s, hs, rfl⟩ := mem_image.1 hx
    exact (hbox s).1 (hS hs)
  · rintro ⟨S, y, hS, hy, h3⟩
    refine ⟨S.image (· - -z), fun i => y i - -z, fun x hx => ?_, fun i => (hbox _).2 ?_,
      threeComps_shift (-z) (fun x => by simp) h3⟩
    · obtain ⟨s, hs, rfl⟩ := mem_image.1 hx
      exact (hbox _).2 (by simpa using hS hs)
    · simpa using hy i

/-! ### Measurability -/

/-- Reachability from `x` in at most `n` steps. -/
def reachN {X : Type*} (r : X → X → Prop) (x : X) : ℕ → X → Prop
  | 0, y => x = y
  | n + 1, y => reachN r x n y ∨ ∃ z, reachN r x n z ∧ r z y

theorem rtg_iff_reachN {X : Type*} (r : X → X → Prop) (x y : X) :
    Relation.ReflTransGen r x y ↔ ∃ n, reachN r x n y := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, rfl⟩
    | @tail b c _ hbc ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, Or.inr ⟨b, hn, hbc⟩⟩
  · rintro ⟨n, hn⟩
    induction n generalizing y with
    | zero => cases hn; exact .refl
    | succ n ih =>
      rcases hn with hn | ⟨z, hz, hzy⟩
      · exact ih y hn
      · exact (ih z hz).tail hzy

/-- Reachability is measurable when each step is. -/
theorem measurable_rtg {α X : Type*} [MeasurableSpace α] [Countable X] (r : α → X → X → Prop)
    (hr : ∀ u v, Measurable fun a => r a u v) (x y : X) :
    Measurable fun a => Relation.ReflTransGen (r a) x y := by
  have hN : ∀ n y, Measurable fun a => reachN (r a) x n y := by
    intro n
    induction n with
    | zero => intro y; exact measurable_const
    | succ n ih =>
      intro y
      exact (ih y).or (Measurable.exists fun z => (ih z).and (hr z y))
  have : (fun a => Relation.ReflTransGen (r a) x y) = fun a => ∃ n, reachN (r a) x n y :=
    funext fun a => propext (rtg_iff_reachN (r a) x y)
  rw [this]
  exact Measurable.exists fun n => hN n y

theorem measurable_mem_extComp (M : ℝ) (y z : Pt 2) :
    Measurable fun f : Pt 2 → ℝ => z ∈ extComp f M y := by
  have hpt : ∀ x : Pt 2, Measurable fun f : Pt 2 → ℝ => f x := fun x => measurable_pi_apply x
  have hgt : ∀ x : Pt 2, Measurable fun f : Pt 2 → ℝ => M < f x := fun x =>
    measurableSet_setOf.1 (measurableSet_lt measurable_const (hpt x))
  have hlt : ∀ x : Pt 2, Measurable fun f : Pt 2 → ℝ => f x < -M := fun x =>
    measurableSet_setOf.1 (measurableSet_lt (hpt x) measurable_const)
  have h1 : Measurable fun f : Pt 2 → ℝ => z ∈ compOf {u | M < f u} y :=
    measurable_rtg (fun f : Pt 2 → ℝ => RA {u | M < f u}) (fun u v => (hgt u).and ((hgt v).and
      measurable_const)) y z
  have h2 : Measurable fun f : Pt 2 → ℝ => z ∈ compOf {u | f u < -M} y :=
    measurable_rtg (fun f : Pt 2 → ℝ => RA {u | f u < -M}) (fun u v => (hlt u).and ((hlt v).and
      measurable_const)) y z
  have : (fun f : Pt 2 → ℝ => z ∈ extComp f M y) = fun f =>
      (M < f y ∧ z ∈ compOf {u | M < f u} y) ∨ (¬ M < f y ∧ z ∈ compOf {u | f u < -M} y) := by
    funext f
    unfold extComp
    split_ifs with hy <;> simp [hy]
  rw [this]
  exact ((hgt y).and h1).or ((hgt y).not.and h2)

theorem measurable_threeComps (M : ℝ) (S : Finset (Pt 2)) (y : Fin 3 → Pt 2) :
    Measurable fun f : Pt 2 → ℝ => ThreeComps f M S y := by
  have habs : ∀ x : Pt 2, Measurable fun f : Pt 2 → ℝ => |f x| :=
    fun x => continuous_abs.measurable.comp (measurable_pi_apply x)
  unfold ThreeComps
  refine measurable_const.and ((Measurable.forall fun x => measurable_const.imp
    (measurableSet_setOf.1 (measurableSet_le (habs x) measurable_const))).and
    ((Measurable.forall fun i => (measurableSet_setOf.1
      (measurableSet_lt measurable_const (habs (y i)))).and measurable_const).and ?_))
  refine Measurable.forall fun i => Measurable.forall fun j => measurable_const.imp ?_
  simp only [ne_eq, Set.ext_iff]
  exact (Measurable.forall fun w =>
    (measurable_mem_extComp M (y i) w).iff (measurable_mem_extComp M (y j) w)).not

theorem measurableSet_sqEvent (M : ℝ) (ℓ : ℕ) :
    MeasurableSet {f : Pt 2 → ℝ | SqEvent f M ℓ 0} := by
  unfold SqEvent
  exact measurableSet_setOf.2 (Measurable.exists fun S => Measurable.exists fun y =>
    measurable_const.and (measurable_const.and (measurable_threeComps M S y)))

/-! ### Stationarity -/

theorem measurableSet_sqEvent_omega {Ω : Type*} [MeasurableSpace Ω] (h : Ω → Pt 2 → ℝ)
    (hmeas : ∀ x, Measurable fun ω => h ω x) (M : ℝ) (ℓ : ℕ) (z : Pt 2) :
    MeasurableSet {ω | SqEvent (h ω) M ℓ z} := by
  have hsh : Measurable fun ω x => h ω (x + z) := measurable_pi_lambda _ fun x => hmeas (x + z)
  have e1 : {ω | SqEvent (h ω) M ℓ z} =
      (fun ω x => h ω (x + z)) ⁻¹' {f | SqEvent f M ℓ 0} := by
    ext ω; exact sqEvent_shift (h ω) M ℓ z
  rw [e1]
  exact hsh (measurableSet_sqEvent M ℓ)

theorem prob_sqEvent_shift {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → Pt 2 → ℝ)
    (hmeas : ∀ x, Measurable fun ω => h ω x)
    (hstat : ∀ y : Pt 2, P.map (fun ω x => h ω (x + y)) = P.map h) (M : ℝ) (ℓ : ℕ) (z : Pt 2) :
    P {ω | SqEvent (h ω) M ℓ z} = P {ω | SqEvent (h ω) M ℓ 0} := by
  have hE := measurableSet_sqEvent M ℓ
  have hsh : Measurable fun ω x => h ω (x + z) := measurable_pi_lambda _ fun x => hmeas (x + z)
  have hh : Measurable h := measurable_pi_lambda _ hmeas
  have e1 : {ω | SqEvent (h ω) M ℓ z} =
      (fun ω x => h ω (x + z)) ⁻¹' {f | SqEvent f M ℓ 0} := by
    ext ω; exact sqEvent_shift (h ω) M ℓ z
  rw [e1, ← Measure.map_apply hsh hE, hstat z, Measure.map_apply hh hE]
  rfl

end StationaryHarmonic.Planarity.LevelSetsAux
