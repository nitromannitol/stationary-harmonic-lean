import StationaryHarmonic.Lattice.Growth
import StationaryHarmonic.Lattice.ExtraDim
import StationaryHarmonic.Homogenization.Periodic

/-!
# Section 4: Theorem 1.3 and Corollary 1.4

Paper: Section 1.2 (Theorem 1.3, Corollary 1.4 and its proof)
and Section 4 (the proof of Theorem 1.3).

The vertex `o` of Theorem 1.3 is `(o.1, o.2)` and `τ_x o = (o.1 + x, o.2)`, as in Homogenization. "We repeat the
proof of Theorem 1.2 for `u_i`, with `S` in place of `Δ` and Lemma 4.2 in place of Lemma 2.2": the
proof applies `growth_of_approx` (`Lattice/Growth.lean`) to `S = G.D` with `lemma_4_2`
(`Lattice/ExtraDim.lean`), and `S u_i = 0` (`Network.D_apply_eq_zero`).

| Lean | Paper |
| --- | --- |
| `theorem_1_3` | **Theorem 1.3** (same statement as `Homogenization.theorem_1_3_edges`) |
| `corollary_1_4` | **Corollary 1.4** (same statement as `Homogenization.corollary_1_4`), from Theorem 1.3 by the proof of Theorem 1.1 (`deduction_edges`) and Levin–Peres, Lemma 1.16 (`LSA.harmonic_const_of_irreducible`) |
-/

noncomputable section

open Finset MeasureTheory

namespace StationaryHarmonic.Lattice

open StationaryHarmonic.Homogenization (allEdgesIn)

variable {d : ℕ}

namespace PeriodicAux

/-- A function with `Δu = 0` (the normalized Laplacian) satisfies `Σ_w c(v, w)(u(w) - u(v)) = 0`
at every vertex `v` (at a vertex of weight zero all conductances vanish). -/
private theorem lap_eq_zero {ι : Type} [Fintype ι] (G : Network d ι) {u : Pt d × ι → ℝ}
    (hu : ∀ v, G.normLap u v = 0) (v : Pt d × ι) : G.lap u v = 0 := by
  have h := hu v
  rw [Network.normLap] at h
  rcases mul_eq_zero.mp h with h0 | h0
  · have hw : G.weight v.2 = 0 := inv_eq_zero.mp h0
    have hzero : ∀ k, ∀ b ∈ cube d G.R, G.c v.2 k b = 0 := by
      intro k b hb
      have hsum := (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
        Finset.sum_nonneg fun b _ => G.nonneg v.2 k b).mp hw k (Finset.mem_univ k)
      exact (Finset.sum_eq_zero_iff_of_nonneg fun b _ => G.nonneg v.2 k b).mp hsum b hb
    simp only [Network.lap]
    exact Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun b hb => by
      rw [hzero k b hb, zero_mul]
  · exact h0

end PeriodicAux

/-- **Theorem 1.3.** -/
theorem theorem_1_3 (hd : 1 ≤ d) {ι : Type} [Fintype ι] (G : Network d ι)
    (hG : G.Connected) (o : Pt d × ι) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ b : ℝ, 0 < b ∧ ∀ p : ℝ, 0 < p → p ≤ 1 →
      ∃ κ : ℝ, 0 < κ ∧ ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
        ∀ u : Pt d × ι → ℝ, (∀ v, G.normLap u v = 0) →
          AtLeastFraction (allEdgesIn (cube d ⌊ρ * N⌋₊))
            (fun e => SignPair (fun x => u (o.1 + x, o.2)) e.2 e.1) p →
          AtLeastFraction (cube d ⌊3 * N⌋₊) (fun x => Real.exp (b * p * N) < |u (o.1 + x, o.2)|)
            κ := by
  classical
  haveI : Nonempty ι := ⟨o.2⟩
  -- Lemma 4.2 for `S = det H`, with `ρ ≤ 1`
  obtain ⟨ρ₀, hρ₀, N₀, hA⟩ := lemma_4_2 hd G hG
  set ρ := min ρ₀ 1 with hρ
  have hρ0 : 0 < ρ := lt_min hρ₀ one_pos
  have hA' := GrowthAux.polyApprox_mono hA (min_le_left ρ₀ 1)
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨ρ, hρ0, ρ * Real.log 2 / 8, by positivity, fun p hp hp1 => ?_⟩
  obtain ⟨κ, hκ, N₁, H⟩ := growth_of_approx hd G.D hρ0 (min_le_right _ _) hA' p hp hp1
  refine ⟨κ, hκ, N₁, fun N hN u hu hfrac => H N hN (fun x => u (o.1 + x, o.2)) (fun x => ?_) hfrac⟩
  -- `u` is harmonic, so `S u_i = 0`, and `S` commutes with translations
  have hS : G.D.apply (fun y => u (y, o.2)) = 0 :=
    G.D_apply_eq_zero (PeriodicAux.lap_eq_zero G hu) o.2
  calc G.D.apply (fun x => u (o.1 + x, o.2)) x = G.D.apply (fun y => u (y + o.1, o.2)) x := by
        congr 1; funext y; rw [add_comm]
    _ = G.D.apply (fun z => u (z, o.2)) (x + o.1) := Op.apply_shift G.D (fun z => u (z, o.2)) o.1 x
    _ = 0 := by rw [hS, Pi.zero_apply]

/-- **Corollary 1.4.** A stationary random harmonic function on a connected periodic network is
almost surely constant. -/
theorem corollary_1_4 (hd : 1 ≤ d) {ι : Type} [Fintype ι] [Nonempty ι] (G : Network d ι)
    (hG : G.Connected)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → Pt d × ι → ℝ) (hmeas : ∀ v, Measurable fun ω => h ω v)
    (hstat : ∀ a : Pt d, P.map (fun ω v => h ω (v.1 + a, v.2)) = P.map h)
    (hharm : ∀ᵐ ω ∂P, ∀ v, G.normLap (h ω) v = 0) :
    ∀ᵐ ω ∂P, ∀ v w, h ω v = h ω w := by
  -- every orbit has positive weight, since `(0, i)` and `(e_1, i)` are joined by a path
  have hw : ∀ i, 0 < G.weight i := by
    intro i
    set j : Fin d := ⟨0, hd⟩
    have hne : ((0 : Pt d), i) ≠ (unitVec j, i) := by
      intro he
      have := congrFun (congrArg Prod.fst he) j
      simp [unitVec] at this
    rcases (hG (0, i) (unitVec j, i)).cases_head with he | ⟨w, hadj, -⟩
    · exact absurd he hne
    · have hb : w.1 - 0 ∈ cube d G.R := G.finiteRange _ _ _ hadj.ne'
      calc 0 < G.c i w.2 (w.1 - 0) := hadj
        _ ≤ ∑ b ∈ cube d G.R, G.c i w.2 b :=
            Finset.single_le_sum (fun b _ => G.nonneg i w.2 b) hb
        _ ≤ G.weight i := Finset.single_le_sum (f := fun k => ∑ b ∈ cube d G.R, G.c i k b)
            (fun k _ => Finset.sum_nonneg fun b _ => G.nonneg i k b) (Finset.mem_univ w.2)
  -- each orbit function `h_i` is almost surely constant, by the proof of Theorem 1.1
  -- with Theorem 1.3 in place of Theorem 1.2
  have horbit : ∀ i, ∀ᵐ ω ∂P, ∀ x, h ω (x, i) = h ω (0, i) := by
    intro i
    set 𝒰 : Set (Pt d → ℝ) :=
      {f | ∃ u : Pt d × ι → ℝ, (∀ v, G.normLap u v = 0) ∧ f = fun x => u (x, i)} with h𝒰def
    have h𝒰 : ∀ f ∈ 𝒰, ∀ t a : ℝ, 0 < a → (fun x => (f x - t) / a) ∈ 𝒰 := by
      rintro f ⟨u, hu, rfl⟩ t a ha
      refine ⟨fun v => (u v - t) / a, fun v => ?_, rfl⟩
      have hu' := hu v
      simp only [Network.normLap, Network.lap] at hu' ⊢
      have : ∑ k, ∑ b ∈ cube d G.R, G.c v.2 k b * ((u (v.1 + b, k) - t) / a - (u v - t) / a) =
          (∑ k, ∑ b ∈ cube d G.R, G.c v.2 k b * (u (v.1 + b, k) - u v)) / a := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun b _ => ?_
        field_simp
        ring
      rw [this, mul_div_assoc', hu', zero_div]
    obtain ⟨ρ, hρ, b, hb, hT⟩ := theorem_1_3 hd G hG ((0 : Pt d), i)
    have hgrowth : ∀ p : ℝ, 0 < p → p ≤ 1 → ∃ κ : ℝ, 0 < κ ∧ ∃ g : ℝ → ℝ,
        Filter.Tendsto g Filter.atTop Filter.atTop ∧ ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → ∀ f ∈ 𝒰,
          AtLeastFraction (allEdgesIn (cube d ⌊ρ * N⌋₊)) (fun e => SignPair f e.2 e.1) p →
            AtLeastFraction (cube d ⌊3 * N⌋₊) (fun x => g N < |f x|) κ := by
      intro p hp hp1
      obtain ⟨κ, hκ, N₀, hN₀⟩ := hT p hp hp1
      refine ⟨κ, hκ, fun N => Real.exp (b * p * N), ?_, N₀, ?_⟩
      · exact Real.tendsto_exp_atTop.comp
          (Filter.tendsto_id.const_mul_atTop (by positivity : 0 < b * p))
      · rintro N hN f ⟨u, hu, rfl⟩ hfrac
        have := hN₀ N hN u hu (by simpa only [zero_add] using hfrac)
        simpa only [zero_add] using this
    have hhm : Measurable h := measurable_pi_lambda _ hmeas
    have hpair : ∀ (j : Fin d) (x : Pt d),
        P.map (fun ω => (h ω (x, i), h ω (x + unitVec j, i))) =
          P.map (fun ω => (h ω (0, i), h ω (unitVec j, i))) := by
      intro j x
      set π : (Pt d × ι → ℝ) → ℝ × ℝ := fun F => (F (0, i), F (unitVec j, i)) with hπ
      have hπm : Measurable π := (measurable_pi_apply _).prodMk (measurable_pi_apply _)
      have hsm : Measurable fun ω => fun v : Pt d × ι => h ω (v.1 + x, v.2) :=
        measurable_pi_lambda _ fun v => hmeas _
      have e1 : (fun ω => (h ω (x, i), h ω (x + unitVec j, i))) =
          π ∘ fun ω => fun v : Pt d × ι => h ω (v.1 + x, v.2) := by
        funext ω; simp [hπ, add_comm]
      have e2 : (fun ω => (h ω (0, i), h ω (unitVec j, i))) = π ∘ h := rfl
      rw [e1, e2, ← Measure.map_map hπm hsm, hstat x, Measure.map_map hπm hhm]
    exact deduction_edges 𝒰 h𝒰 hρ hgrowth P (fun ω x => h ω (x, i)) (fun x => hmeas (x, i)) hpair
      (hharm.mono fun ω hω => ⟨h ω, hω, rfl⟩)
  -- the orbit values are harmonic for the irreducible chain on the orbits (Levin–Peres 1.16)
  have hall : ∀ᵐ ω ∂P, ∀ i, ∀ x, h ω (x, i) = h ω (0, i) := ae_all_iff.mpr horbit
  filter_upwards [hall, hharm] with ω hω hωh
  obtain ⟨hnn, hsum, hirr⟩ := LSA.orbitTransition_irreducible G hG hw
  have hf : ∀ i, ∑ k, G.orbitTransition i k * h ω (0, k) = h ω (0, i) := by
    intro i
    have hlap : G.lap (h ω) ((0 : Pt d), i) = 0 := PeriodicAux.lap_eq_zero G hωh _
    simp only [Network.lap, zero_add] at hlap
    simp only [hω] at hlap
    have hlap' : ∑ k, (∑ b ∈ cube d G.R, G.c i k b) * h ω (0, k) = G.weight i * h ω (0, i) := by
      have : ∑ k, ∑ b ∈ cube d G.R, G.c i k b * (h ω (0, k) - h ω (0, i)) =
          ∑ k, (∑ b ∈ cube d G.R, G.c i k b) * h ω (0, k) - G.weight i * h ω (0, i) := by
        simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul, Network.weight]
      linarith
    simp only [Network.orbitTransition, mul_assoc, ← Finset.mul_sum]
    rw [hlap', ← mul_assoc, inv_mul_cancel₀ (hw i).ne', one_mul]
  have hconst := LSA.harmonic_const_of_irreducible _ hnn hsum hirr (fun i => h ω (0, i)) hf
  rintro ⟨x, i⟩ ⟨y, k⟩
  rw [hω i x, hω k y]
  exact hconst i k

end StationaryHarmonic.Lattice
