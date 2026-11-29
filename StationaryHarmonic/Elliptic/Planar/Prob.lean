import StationaryHarmonic.Elliptic.Defs
import StationaryHarmonic.Planarity.LevelSets

/-!
# Lemma 5.1: translations and measurability of the square event

Helpers for `Elliptic.lemma_5_1_step_2` and `Elliptic.lemma_5_1` (`Elliptic/Planar.lean`):
`SqConfig f t ℓ z ↔ SqConfig (f(· + z)) t ℓ 0`, measurability of `{f | SqConfig f t ℓ 0}` (it
depends on `f` through finitely many values), and the stationarity identity
`P{SqConfig (h ω) t ℓ z} = P{SqConfig (h ω) t ℓ 0}`.
-/

noncomputable section

open Finset MeasureTheory

namespace StationaryHarmonic.Elliptic.PlanarAux

open StationaryHarmonic.Homogenization StationaryHarmonic.Lattice StationaryHarmonic.Planarity
  StationaryHarmonic.Planarity.LevelSetsAux

/-- A configuration in `w + {1, …, ℓ}²` for `f` is one in `(w - z) + {1, …, ℓ}²` for `f(· + z)`. -/
theorem sqConfig_shift_aux {f : Pt 2 → ℝ} {t : ℝ} {ℓ : ℕ} {w : Pt 2} (z : Pt 2)
    (hS : SqConfig f t ℓ w) : SqConfig (fun x => f (x + z)) t ℓ (w - z) := by
  classical
  have hbox : ∀ x : Pt 2, x ∈ sqBox w ℓ ↔ x - z ∈ sqBox (w - z) ℓ := by
    intro x
    simp only [sqBox, Fintype.mem_piFinset, Finset.mem_Icc, Pi.sub_apply]
    exact forall_congr' fun i => by omega
  have himg : ∀ S : Finset (Pt 2), S ⊆ sqBox w ℓ → S.image (· - z) ⊆ sqBox (w - z) ℓ := by
    intro S hS x hx
    obtain ⟨s, hs, rfl⟩ := mem_image.1 hx
    exact (hbox s).1 (hS hs)
  have hadj : ∀ {a b : Pt 2}, ZAdj a b → ZAdj (a - z) (b - z) := fun hab => by
    simpa [sub_eq_add_neg] using zadj_add hab (-z)
  obtain ⟨K, U, hK, hKc, hKt, hUd, hU⟩ := hS
  refine ⟨K.image (· - z), fun i => (U i).image (· - z), himg K hK, zconnected_image_sub hKc z,
    ?_, ?_, fun i => ?_⟩
  · intro x hx
    obtain ⟨s, hs, rfl⟩ := mem_image.1 hx
    simpa using hKt s hs
  · intro i j hij
    exact (Finset.disjoint_image sub_left_injective).2 (hUd hij)
  obtain ⟨hUsq, hUc, hUt, ⟨u, hu, y, hy, huy⟩, ⟨u', hu', y', hy', hy't, hu'y'⟩,
    ⟨u'', hu'', y'', hy'', hy''t, hu''y''⟩⟩ := hU i
  refine ⟨himg _ hUsq, zconnected_image_sub hUc z, ?_,
    ⟨u - z, mem_image_of_mem _ hu, y - z, mem_image_of_mem _ hy, hadj huy⟩,
    ⟨u' - z, mem_image_of_mem _ hu', y' - z, (hbox y').1 hy', by simpa using hy't, hadj hu'y'⟩,
    ⟨u'' - z, mem_image_of_mem _ hu'', y'' - z, (hbox y'').1 hy'', by simpa using hy''t,
      hadj hu''y''⟩⟩
  intro x hx
  obtain ⟨s, hs, rfl⟩ := mem_image.1 hx
  refine ⟨by simpa using (hUt s hs).1, fun hsK => ?_⟩
  obtain ⟨k, hk, hks⟩ := mem_image.1 hsK
  rw [sub_left_inj] at hks
  exact (hUt s hs).2 (hks ▸ hk)

theorem sqConfig_shift (f : Pt 2 → ℝ) (t : ℝ) (ℓ : ℕ) (z : Pt 2) :
    SqConfig f t ℓ z ↔ SqConfig (fun x => f (x + z)) t ℓ 0 := by
  constructor
  · intro hS
    simpa using sqConfig_shift_aux z hS
  · intro hS
    simpa using sqConfig_shift_aux (-z) hS

theorem measurableSet_sqConfig (t : ℝ) (ℓ : ℕ) :
    MeasurableSet {f : Pt 2 → ℝ | SqConfig f t ℓ 0} := by
  have habs : ∀ x : Pt 2, Measurable fun f : Pt 2 → ℝ => |f x| ≤ t := fun x =>
    measurableSet_setOf.1 (measurableSet_le
      (continuous_abs.measurable.comp (measurable_pi_apply x)) measurable_const)
  have hgt : ∀ x : Pt 2, Measurable fun f : Pt 2 → ℝ => t < f x := fun x =>
    measurableSet_setOf.1 (measurableSet_lt measurable_const (measurable_pi_apply x))
  have hlt : ∀ x : Pt 2, Measurable fun f : Pt 2 → ℝ => f x < -t := fun x =>
    measurableSet_setOf.1 (measurableSet_lt (measurable_pi_apply x) measurable_const)
  unfold SqConfig
  refine measurableSet_setOf.2 (Measurable.exists fun K => Measurable.exists fun U => ?_)
  refine measurable_const.and (measurable_const.and ((Measurable.forall fun x =>
    measurable_const.imp (habs x)).and (measurable_const.and (Measurable.forall fun i => ?_))))
  refine measurable_const.and (measurable_const.and ((Measurable.forall fun x =>
    measurable_const.imp ((habs x).and measurable_const)).and (measurable_const.and
      (Measurable.and ?_ ?_))))
  · exact Measurable.exists fun u => measurable_const.and (Measurable.exists fun y =>
      measurable_const.and ((hgt y).and measurable_const))
  · exact Measurable.exists fun u => measurable_const.and (Measurable.exists fun y =>
      measurable_const.and ((hlt y).and measurable_const))

theorem measurableSet_sqConfig_omega {Ω : Type*} [MeasurableSpace Ω] (h : Ω → Pt 2 → ℝ)
    (hmeas : ∀ x, Measurable fun ω => h ω x) (t : ℝ) (ℓ : ℕ) (z : Pt 2) :
    MeasurableSet {ω | SqConfig (h ω) t ℓ z} := by
  have hsh : Measurable fun ω x => h ω (x + z) := measurable_pi_lambda _ fun x => hmeas (x + z)
  have e1 : {ω | SqConfig (h ω) t ℓ z} =
      (fun ω x => h ω (x + z)) ⁻¹' {f | SqConfig f t ℓ 0} := by
    ext ω; exact sqConfig_shift (h ω) t ℓ z
  rw [e1]
  exact hsh (measurableSet_sqConfig t ℓ)

theorem prob_sqConfig_shift {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → Pt 2 → ℝ)
    (hmeas : ∀ x, Measurable fun ω => h ω x)
    (hstat : ∀ y : Pt 2, P.map (fun ω x => h ω (x + y)) = P.map h) (t : ℝ) (ℓ : ℕ) (z : Pt 2) :
    P {ω | SqConfig (h ω) t ℓ z} = P {ω | SqConfig (h ω) t ℓ 0} := by
  have hE := measurableSet_sqConfig t ℓ
  have hsh : Measurable fun ω x => h ω (x + z) := measurable_pi_lambda _ fun x => hmeas (x + z)
  have hh : Measurable h := measurable_pi_lambda _ hmeas
  have e1 : {ω | SqConfig (h ω) t ℓ z} =
      (fun ω x => h ω (x + z)) ⁻¹' {f | SqConfig f t ℓ 0} := by
    ext ω; exact sqConfig_shift (h ω) t ℓ z
  rw [e1, ← Measure.map_apply hsh hE, hstat z, Measure.map_apply hh hE]
  rfl

/-- A family in a square is a family in every larger square. -/
theorem familyIn_mono {h : Pt 2 → ℝ} {t : ℝ} {Q Q' B : Finset (Pt 2)} {U : Fin 3 → Finset (Pt 2)}
    (hQ : Q ⊆ Q') (hF : FamilyIn h t Q B U) : FamilyIn h t Q' B U := by
  obtain ⟨hB, hc, hBt, hd, hU⟩ := hF
  refine ⟨hB.trans hQ, hc, hBt, hd, fun i => ?_⟩
  obtain ⟨hUQ, hUc, hUt, hUB, ⟨u, hu, y, hy, hyt, huy⟩, ⟨u', hu', y', hy', hyt', huy'⟩⟩ := hU i
  exact ⟨hUQ.trans hQ, hUc, hUt, hUB, ⟨u, hu, y, hQ hy, hyt, huy⟩,
    ⟨u', hu', y', hQ hy', hyt', huy'⟩⟩

/-- `Q_ℓ = [-ℓ, ℓ]²` is the square `(-(ℓ+1)) + {1, …, 2ℓ+1}²`. -/
theorem cube_eq_sqBox (ℓ : ℕ) : cube 2 ℓ = sqBox (fun _ => -((ℓ : ℤ) + 1)) (2 * ℓ + 1) := by
  ext x
  simp only [cube, sqBox, Fintype.mem_piFinset, Finset.mem_Icc]
  refine forall_congr' fun i => ?_
  push_cast
  omega

/-- The bound of Step 1 for a realization `f` and level `t`: every `ι`-indexed family of disjoint
families in `Q_n`, `n ≥ 1`, has at most `16n` members. -/
def FamilyBound (f : Pt 2 → ℝ) (t : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ (ι : Type) [Fintype ι] (B : ι → Finset (Pt 2)) (U : ι → Fin 3 → Finset (Pt 2)),
    (∀ a, FamilyIn f t (cube 2 n) (B a) (U a)) →
    (Pairwise fun a b => Disjoint (familySet (B a) (U a)) (familySet (B b) (U b))) →
    Fintype.card ι ≤ 16 * n

/-- The corner `z_a = ℓa - (kℓ + 1)` of the `a`-th of the `k²` translates of `{1, …, ℓ}²` tiling
`Q_{kℓ}`. -/
def tileCorner (k ℓ : ℕ) (a : Fin 2 → ℕ) : Pt 2 := fun i => (ℓ : ℤ) * (a i : ℤ) - ((k * ℓ : ℕ) + 1)

/-- The tiles lie in `Q_{kℓ}`. -/
theorem sqBox_tileCorner_subset (k ℓ : ℕ) (a : Fin 2 → ℕ)
    (ha : a ∈ Fintype.piFinset fun _ : Fin 2 => range k) :
    sqBox (tileCorner k ℓ a) ℓ ⊆ cube 2 (k * ℓ) := by
  intro x hx
  simp only [sqBox, tileCorner, cube, Fintype.mem_piFinset, Finset.mem_Icc, Finset.mem_range]
    at hx ha ⊢
  intro i
  obtain ⟨h1, h1'⟩ := hx i
  have h2 : (a i : ℤ) + 1 ≤ k := by exact_mod_cast ha i
  have h3 : (ℓ : ℤ) * (a i + 1) ≤ ℓ * k := mul_le_mul_of_nonneg_left h2 (by positivity)
  have h4 : (0 : ℤ) ≤ ℓ * a i := by positivity
  push_cast at h1 h1' ⊢
  constructor <;> nlinarith

/-- The tiles are disjoint. -/
theorem sqBox_tileCorner_disjoint (k ℓ : ℕ) {a b : Fin 2 → ℕ} (hab : a ≠ b) :
    Disjoint (sqBox (tileCorner k ℓ a) ℓ) (sqBox (tileCorner k ℓ b) ℓ) := by
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ b i := by
    by_contra hne; push Not at hne; exact hab (funext hne)
  rw [Finset.disjoint_left]
  intro x hxa hxb
  simp only [sqBox, tileCorner, Fintype.mem_piFinset, Finset.mem_Icc] at hxa hxb
  obtain ⟨h1, h1'⟩ := hxa i
  obtain ⟨h2, h2'⟩ := hxb i
  have hℓ : (0 : ℤ) ≤ ℓ := by positivity
  rcases lt_or_gt_of_ne hi with h | h
  · have : (a i : ℤ) + 1 ≤ b i := by exact_mod_cast h
    nlinarith
  · have : (b i : ℤ) + 1 ≤ a i := by exact_mod_cast h
    nlinarith

open Classical in
/-- Deterministic count: if `f` satisfies the bound of Step 1, at most `16kℓ` of the `k²` tiles of
`Q_{kℓ}` contain a family. -/
theorem card_tiles_le {f : Pt 2 → ℝ} {t : ℝ} (hb : FamilyBound f t) (k ℓ : ℕ) (hk : 1 ≤ k)
    (hℓ : 1 ≤ ℓ) :
    (((Fintype.piFinset fun _ : Fin 2 => range k).filter fun a =>
      SqConfig f t ℓ (tileCorner k ℓ a)).card) ≤ 16 * (k * ℓ) := by
  set Wf := (Fintype.piFinset fun _ : Fin 2 => range k).filter fun a =>
    SqConfig f t ℓ (tileCorner k ℓ a)
  have hch : ∀ a : {a // a ∈ Wf}, SqConfig f t ℓ (tileCorner k ℓ a.1) := fun a =>
    (mem_filter.1 a.2).2
  unfold SqConfig at hch
  choose B U hF using hch
  have hcard := hb (k * ℓ) (Nat.mul_pos hk hℓ) {a // a ∈ Wf} B U
    (fun a => familyIn_mono (sqBox_tileCorner_subset k ℓ a.1 (mem_filter.1 a.2).1) (hF a))
    (by
      intro a b hab
      have hsub : ∀ c, familySet (B c) (U c) ⊆ sqBox (tileCorner k ℓ c.1) ℓ := by
        intro c x hx
        obtain ⟨hBc, -, -, -, hUc⟩ := hF c
        unfold familySet at hx
        simp only [mem_union] at hx
        rcases hx with hx | (hx | hx) | hx
        · exact hBc hx
        · exact (hUc 0).1 hx
        · exact (hUc 1).1 hx
        · exact (hUc 2).1 hx
      exact (sqBox_tileCorner_disjoint k ℓ fun h' => hab (Subtype.ext h')).mono (hsub a) (hsub b))
  simpa using hcard

/-- The expectation step of Step 2 of the proof of Lemma 5.1: if almost every realization satisfies
the bound of Step 1, then `p = P{Q_ℓ contains a family} = 0`, since `k²p ≤ 16kℓ` for every `k`
(`E m = k²p` by stationarity, and `m ≤ 16kℓ` by the bound). -/
theorem prob_sqConfig_eq_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (h : Ω → Pt 2 → ℝ) (hmeas : ∀ x, Measurable fun ω => h ω x)
    (hstat : ∀ y : Pt 2, P.map (fun ω x => h ω (x + y)) = P.map h) (t : ℝ)
    (hb : ∀ᵐ ω ∂P, FamilyBound (h ω) t) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    P {ω | SqConfig (h ω) t ℓ 0} = 0 := by
  classical
  set p := P {ω | SqConfig (h ω) t ℓ 0} with hp
  refine LevelSetsAux.eq_zero_of_le_div p (measure_ne_top P _) (2 * ℓ) fun k hk => ?_
  set T := Fintype.piFinset fun _ : Fin 2 => range k
  set E : (Fin 2 → ℕ) → Set Ω := fun a => {ω | SqConfig (h ω) t ℓ (tileCorner k ℓ a)}
  have hEm : ∀ a, MeasurableSet (E a) := fun a => measurableSet_sqConfig_omega h hmeas t ℓ _
  -- by stationarity, each of the `k²` translates has the same probability
  have hEp : ∀ a, P (E a) = p := fun a => prob_sqConfig_shift P h hmeas hstat t ℓ _
  have hcount : ∀ ω, ((T.filter fun a => SqConfig (h ω) t ℓ (tileCorner k ℓ a)).card : ENNReal) =
      ∑ a ∈ T, (E a).indicator 1 ω := by
    intro ω
    rw [card_filter, Nat.cast_sum]
    refine sum_congr rfl fun a _ => ?_
    simp only [Set.indicator_apply, E, Set.mem_setOf_eq, Pi.one_apply]
    split_ifs <;> simp
  have hsum : ∑ a ∈ T, P (E a) =
      ∫⁻ ω, ((T.filter fun a => SqConfig (h ω) t ℓ (tileCorner k ℓ a)).card : ENNReal) ∂P := by
    simp_rw [hcount]
    rw [lintegral_finsetSum _ fun a _ => measurable_one.indicator (hEm a)]
    exact sum_congr rfl fun a _ => (lintegral_indicator_one (hEm a)).symm
  -- `m ≤ 16kℓ` almost surely
  have hle : ∫⁻ ω, ((T.filter fun a => SqConfig (h ω) t ℓ (tileCorner k ℓ a)).card : ENNReal) ∂P ≤
      ((16 * (k * ℓ) : ℕ) : ENNReal) := by
    calc _ ≤ ∫⁻ _, ((16 * (k * ℓ) : ℕ) : ENNReal) ∂P := lintegral_mono_ae (by
          filter_upwards [hb] with ω hω
          exact_mod_cast card_tiles_le hω k ℓ hk hℓ)
      _ = _ := by simp
  have hT : T.card = k * k := by simp [T, sq]
  rw [sum_congr rfl fun a _ => hEp a, sum_const, hT, nsmul_eq_mul] at hsum
  have hk0 : (k : ENNReal) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hkt : (k : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top k
  have key : (k : ENNReal) * (k * p) ≤ k * (16 * ℓ) := by
    have := hsum ▸ hle
    push_cast at this
    calc (k : ENNReal) * (k * p) = (k * k) * p := by ring
      _ ≤ 16 * (k * ℓ) := this
      _ = k * (16 * ℓ) := by ring
  have key2 : (k : ENNReal) * p ≤ 16 * ℓ := (ENNReal.mul_le_mul_iff_right hk0 hkt).1 key
  have hof : ENNReal.ofReal (8 * ((2 * ℓ : ℕ) : ℝ) / k) = 16 * ℓ / k := by
    rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast (show 0 < k by omega)),
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
      ENNReal.ofReal_ofNat]
    push_cast
    rw [← mul_assoc]
    norm_num
  rw [hof, ENNReal.le_div_iff_mul_le (Or.inl hk0) (Or.inl hkt), mul_comm]
  exact key2

/-- The probability of a family in a translate of `Q_ℓ` does not depend on the translate. -/
theorem prob_cube_shift {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → Pt 2 → ℝ)
    (hmeas : ∀ x, Measurable fun ω => h ω x)
    (hstat : ∀ y : Pt 2, P.map (fun ω x => h ω (x + y)) = P.map h) (t : ℝ) (ℓ : ℕ) (z : Pt 2) :
    P {ω | SqConfig (h ω) t (2 * ℓ + 1) z} =
      P {ω | ∃ (B : Finset (Pt 2)) (U : Fin 3 → Finset (Pt 2)), FamilyIn (h ω) t (cube 2 ℓ) B U} := by
  rw [prob_sqConfig_shift P h hmeas hstat t _ z, ← prob_sqConfig_shift P h hmeas hstat t _
    (fun _ => -((ℓ : ℤ) + 1))]
  simp only [SqConfig, cube_eq_sqBox]

end StationaryHarmonic.Elliptic.PlanarAux
