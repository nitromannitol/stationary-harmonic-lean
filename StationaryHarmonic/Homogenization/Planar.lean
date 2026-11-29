import StationaryHarmonic.Homogenization.Defs

/-!
# Section 6.1: counting sign changes, Lemma 6.1

Paper: Section 6.1: conditions (6.1) and (6.2) and Lemma 6.1. The numbers in this file (Section 6.1, Lemma 6.1, (6.1), (6.2)) are those of the text this proof was first written from, not of the paper.

Conductances on `ℤ²` are `c x j` on the edge `{x, x + e_j}`. "Harmonic at the interior sites for some
positive conductances" only involves the conductances of edges of `Γ_n`; positivity is assumed on
all edges, which is equivalent (extend by `1`).

| Lean | Paper |
| --- | --- |
| `lemma_6_1_count` | Lemma 6.1, first statement: at most `2n - 1` sites and faces with (6.1), (6.2) |
| `lemma_6_1_stationary` | Lemma 6.1, second statement: stationary increments exclude (6.1) and (6.2) |
-/

noncomputable section

open Finset MeasureTheory

namespace StationaryHarmonic.Homogenization

namespace PlanarCount

lemma fv0 (z : Pt 2) : faceVertex z 0 = z := rfl
lemma fv1 (z : Pt 2) : faceVertex z 1 = z + e₁ := rfl
lemma fv2 (z : Pt 2) : faceVertex z 2 = z + e₁ + e₂ := rfl
lemma fv3 (z : Pt 2) : faceVertex z 3 = z + e₂ := rfl

lemma fin4 : ((0:Fin 4) - 1 = 3) ∧ ((0:Fin 4) + 1 = 1) ∧ ((1:Fin 4) - 1 = 0) ∧ ((1:Fin 4) + 1 = 2) ∧
    ((2:Fin 4) - 1 = 1) ∧ ((2:Fin 4) + 1 = 3) ∧ ((3:Fin 4) - 1 = 2) ∧ ((3:Fin 4) + 1 = 0) := by
  decide

/-- Cyclic sign changes of four nonzero reals. -/
lemma cyc (a0 a1 a2 a3 : ℝ) (h0 : a0 ≠ 0) (h1 : a1 ≠ 0) (h2 : a2 ≠ 0) (h3 : a3 ≠ 0)
    (hp : ¬ (0 < a0 ∧ 0 < a1 ∧ 0 < a2 ∧ 0 < a3)) (hn : ¬ (a0 < 0 ∧ a1 < 0 ∧ a2 < 0 ∧ a3 < 0)) :
    2 ≤ (if a0 * a1 < 0 then 1 else 0) + (if a1 * a2 < 0 then 1 else 0) +
      (if a2 * a3 < 0 then 1 else 0) + (if a3 * a0 < 0 then (1:ℕ) else 0) := by
  rcases lt_or_gt_of_ne h0 with h0 | h0 <;> rcases lt_or_gt_of_ne h1 with h1 | h1 <;>
    rcases lt_or_gt_of_ne h2 with h2 | h2 <;> rcases lt_or_gt_of_ne h3 with h3 | h3 <;>
    simp [mul_neg_iff, h0, h1, h2, h3, h0.not_gt, h1.not_gt, h2.not_gt, h3.not_gt] at hp hn ⊢

lemma cyc4 (a0 a1 a2 a3 : ℝ) (h01 : a0 * a1 < 0) (h12 : a1 * a2 < 0) (h23 : a2 * a3 < 0) :
    4 ≤ (if a0 * a1 < 0 then 1 else 0) + (if a1 * a2 < 0 then 1 else 0) +
      (if a2 * a3 < 0 then 1 else 0) + (if a3 * a0 < 0 then (1:ℕ) else 0) := by
  have h0 : a0 ≠ 0 := by rintro rfl; simp at h01
  have h1 : a1 ≠ 0 := by rintro rfl; simp at h01
  have h2 : a2 ≠ 0 := by rintro rfl; simp at h12
  have h3 : a3 ≠ 0 := by rintro rfl; simp at h23
  rcases lt_or_gt_of_ne h0 with h0 | h0 <;> rcases lt_or_gt_of_ne h1 with h1 | h1 <;>
    rcases lt_or_gt_of_ne h2 with h2 | h2 <;> rcases lt_or_gt_of_ne h3 with h3 | h3 <;>
    simp [mul_neg_iff, h0, h1, h2, h3, h0.not_gt, h1.not_gt, h2.not_gt, h3.not_gt] at h01 h12 h23 ⊢

/-- A sign change of the site list at the corner `(z, l)`: the differences from the vertex `l` of
the face `z` to its two neighbours on the face have opposite signs. -/
abbrev siteCh (w : Pt 2 → ℝ) (z : Pt 2) (l : Fin 4) : Prop :=
  (w (faceVertex z (l - 1)) - w (faceVertex z l)) * (w (faceVertex z (l + 1)) - w (faceVertex z l)) < 0

/-- A sign change of the face list at the corner `(z, l)`: the increments into and out of the
vertex `l` along the boundary of the face `z` have opposite signs. -/
abbrev faceCh (w : Pt 2 → ℝ) (z : Pt 2) (l : Fin 4) : Prop :=
  (w (faceVertex z l) - w (faceVertex z (l - 1))) * (w (faceVertex z (l + 1)) - w (faceVertex z l)) < 0

lemma corner_le_one (w : Pt 2 → ℝ) (z : Pt 2) (l : Fin 4) :
    (if siteCh w z l then 1 else 0) + (if faceCh w z l then 1 else 0) ≤ 1 := by
  by_cases h1 : siteCh w z l
  · have h2 : ¬ faceCh w z l := by
      simp only [siteCh, faceCh] at h1 ⊢
      intro h2; nlinarith
    simp [h1, h2]
  · simp only [h1, if_false, zero_add]; split_ifs <;> simp

/-- The offsets of the four faces at a site, so that `x` is the vertex `l` of the face `x - soff l`. -/
def soff : Fin 4 → Pt 2 := ![0, e₁, e₁ + e₂, e₂]

lemma face_count (w : Pt 2 → ℝ) (z : Pt 2) (h1 : w (z + e₁) - w z ≠ 0)
    (h2 : w (z + e₁ + e₂) - w (z + e₁) ≠ 0) (h3 : w (z + e₂) - w (z + e₁ + e₂) ≠ 0)
    (h4 : w z - w (z + e₂) ≠ 0) :
    2 ≤ ∑ l, (if faceCh w z l then 1 else 0) ∧ (AltFace w z → 4 ≤ ∑ l, (if faceCh w z l then 1 else 0)) := by
  have hsum : ∑ l, (if faceCh w z l then 1 else 0) =
      (if (w (z + e₁) - w z) * (w (z + e₁ + e₂) - w (z + e₁)) < 0 then 1 else 0) +
      (if (w (z + e₁ + e₂) - w (z + e₁)) * (w (z + e₂) - w (z + e₁ + e₂)) < 0 then 1 else 0) +
      (if (w (z + e₂) - w (z + e₁ + e₂)) * (w z - w (z + e₂)) < 0 then 1 else 0) +
      (if (w z - w (z + e₂)) * (w (z + e₁) - w z) < 0 then (1:ℕ) else 0) := by
    simp only [Fin.sum_univ_four, faceCh, fin4, fv0, fv1, fv2, fv3]
    omega
  rw [hsum]
  refine ⟨cyc _ _ _ _ h1 h2 h3 h4 ?_ ?_, fun h => cyc4 _ _ _ _ h.1 h.2.1 h.2.2⟩
  · rintro ⟨a, b, c, d⟩; linarith
  · rintro ⟨a, b, c, d⟩; linarith

lemma site_count (w : Pt 2 → ℝ) (x : Pt 2) (h1 : w (x + e₁) - w x ≠ 0) (h2 : w (x + e₂) - w x ≠ 0)
    (h3 : w (x - e₁) - w x ≠ 0) (h4 : w (x - e₂) - w x ≠ 0)
    (hp : ¬ (0 < w (x + e₁) - w x ∧ 0 < w (x + e₂) - w x ∧ 0 < w (x - e₁) - w x ∧
      0 < w (x - e₂) - w x))
    (hn : ¬ (w (x + e₁) - w x < 0 ∧ w (x + e₂) - w x < 0 ∧ w (x - e₁) - w x < 0 ∧
      w (x - e₂) - w x < 0)) :
    2 ≤ ∑ l, (if siteCh w (x - soff l) l then 1 else 0) ∧
      (AltSite w x → 4 ≤ ∑ l, (if siteCh w (x - soff l) l then 1 else 0)) := by
  have e0 : x - soff 0 = x := by simp [soff]
  have e1a : x - soff 1 = x - e₁ := by simp [soff]
  have e1b : x - e₁ + e₁ = x := by abel
  have e2a : x - soff 2 = x - (e₁ + e₂) := by simp [soff]
  have e2b : x - (e₁ + e₂) + e₁ = x - e₂ := by abel
  have e2d : x - (e₁ + e₂) + e₂ = x - e₁ := by abel
  have e3a : x - soff 3 = x - e₂ := by simp [soff]
  have e3b : x - e₂ + e₁ + e₂ = x + e₁ := by abel
  have e3c : x - e₂ + e₂ = x := by abel
  have hsum : ∑ l, (if siteCh w (x - soff l) l then 1 else 0) =
      (if (w (x + e₁) - w x) * (w (x + e₂) - w x) < 0 then 1 else 0) +
      (if (w (x + e₂) - w x) * (w (x - e₁) - w x) < 0 then 1 else 0) +
      (if (w (x - e₁) - w x) * (w (x - e₂) - w x) < 0 then 1 else 0) +
      (if (w (x - e₂) - w x) * (w (x + e₁) - w x) < 0 then (1:ℕ) else 0) := by
    simp only [Fin.sum_univ_four, siteCh, fin4, fv0, fv1, fv2, fv3, e0, e1a, e1b, e2a, e2b,
      e2d, e3a, e3b, e3c]
    simp only [mul_comm (w (x + e₂) - w x) (w (x + e₁) - w x),
      mul_comm (w (x - e₁) - w x) (w (x + e₂) - w x),
      mul_comm (w (x - e₂) - w x) (w (x - e₁) - w x),
      mul_comm (w (x + e₁) - w x) (w (x - e₂) - w x)]
  rw [hsum]
  exact ⟨cyc _ _ _ _ h1 h2 h3 h4 hp hn, fun h => cyc4 _ _ _ _ h.1 h.2.1 h.2.2⟩

lemma sum_ge_of_filter {α : Type*} (s : Finset α) (f : α → ℕ) (P : α → Prop) [DecidablePred P]
    (h2 : ∀ x ∈ s, 2 ≤ f x) (h4 : ∀ x ∈ s, P x → 4 ≤ f x) :
    2 * s.card + 2 * (s.filter P).card ≤ ∑ x ∈ s, f x := by
  have hA : (s.filter P).card • 4 ≤ ∑ x ∈ s.filter P, f x :=
    Finset.card_nsmul_le_sum _ f 4 fun x hx => h4 x (mem_filter.1 hx).1 (mem_filter.1 hx).2
  have hB : (s.filter fun x => ¬ P x).card • 2 ≤ ∑ x ∈ s.filter (fun x => ¬ P x), f x :=
    Finset.card_nsmul_le_sum _ f 2 fun x hx => h2 x (mem_filter.1 hx).1
  have hc := Finset.card_filter_add_card_filter_not (s := s) P
  simp only [smul_eq_mul] at hA hB
  calc 2 * s.card + 2 * (s.filter P).card
      = (s.filter P).card * 4 + (s.filter fun x => ¬ P x).card * 2 := by rw [← hc]; ring
    _ ≤ ∑ x ∈ s.filter P, f x + ∑ x ∈ s.filter (fun x => ¬ P x), f x := add_le_add hA hB
    _ = ∑ x ∈ s, f x := Finset.sum_filter_add_sum_filter_not s P f

lemma soff_bounds : ∀ (l : Fin 4) (i : Fin 2), 0 ≤ soff l i ∧ soff l i ≤ 1 := by decide

open Classical in
/-- The corner count: for `w` whose differences at interior sites are nonzero and take both signs,
and whose increments around faces are nonzero, `I + A + B ≤ F`, where `I`, `F` are the numbers of
interior sites and faces, and `A`, `B` those where (6.1), (6.2) hold. -/
lemma count_core (n : ℕ) (w : Pt 2 → ℝ)
    (hsite : ∀ x ∈ interiorSites n, w (x + e₁) - w x ≠ 0 ∧ w (x + e₂) - w x ≠ 0 ∧
      w (x - e₁) - w x ≠ 0 ∧ w (x - e₂) - w x ≠ 0 ∧
      ¬ (0 < w (x + e₁) - w x ∧ 0 < w (x + e₂) - w x ∧ 0 < w (x - e₁) - w x ∧
        0 < w (x - e₂) - w x) ∧
      ¬ (w (x + e₁) - w x < 0 ∧ w (x + e₂) - w x < 0 ∧ w (x - e₁) - w x < 0 ∧
        w (x - e₂) - w x < 0))
    (hface : ∀ z ∈ faces n, w (z + e₁) - w z ≠ 0 ∧ w (z + e₁ + e₂) - w (z + e₁) ≠ 0 ∧
      w (z + e₂) - w (z + e₁ + e₂) ≠ 0 ∧ w z - w (z + e₂) ≠ 0) :
    (interiorSites n).card + ((interiorSites n).filter (AltSite w)).card +
      ((faces n).filter (AltFace w)).card ≤ (faces n).card := by
  set I := interiorSites n
  set F := faces n
  have h1 : ∑ z ∈ F, ∑ l, (if siteCh w z l then 1 else 0) +
      ∑ z ∈ F, ∑ l, (if faceCh w z l then 1 else 0) ≤ 4 * F.card := by
    rw [← Finset.sum_add_distrib]
    calc ∑ z ∈ F, (∑ l, (if siteCh w z l then 1 else 0) + ∑ l, (if faceCh w z l then 1 else 0))
        = ∑ z ∈ F, ∑ l, ((if siteCh w z l then 1 else 0) + (if faceCh w z l then 1 else 0)) := by
          simp only [Finset.sum_add_distrib]
      _ ≤ ∑ z ∈ F, ∑ _l : Fin 4, 1 :=
          Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun l _ => corner_le_one w z l
      _ = 4 * F.card := by simp [mul_comm]
  have h2 : 2 * F.card + 2 * (F.filter (AltFace w)).card ≤
      ∑ z ∈ F, ∑ l, (if faceCh w z l then 1 else 0) := by
    refine sum_ge_of_filter F _ _ (fun z hz => ?_) (fun z hz h => ?_)
    · obtain ⟨a, b, c, d⟩ := hface z hz
      exact (face_count w z a b c d).1
    · obtain ⟨a, b, c, d⟩ := hface z hz
      exact (face_count w z a b c d).2 h
  have h3 : 2 * I.card + 2 * (I.filter (AltSite w)).card ≤
      ∑ z ∈ F, ∑ l, (if siteCh w z l then 1 else 0) := by
    refine (sum_ge_of_filter I (fun x => ∑ l, (if siteCh w (x - soff l) l then 1 else 0)) _
      (fun x hx => ?_) (fun x hx h => ?_)).trans ?_
    · obtain ⟨a, b, c, d, e, f⟩ := hsite x hx
      exact (site_count w x a b c d e f).1
    · obtain ⟨a, b, c, d, e, f⟩ := hsite x hx
      exact (site_count w x a b c d e f).2 h
    calc ∑ x ∈ I, ∑ l, (if siteCh w (x - soff l) l then 1 else 0)
        = ∑ l, ∑ x ∈ I, (if siteCh w (x - soff l) l then 1 else 0) := Finset.sum_comm
      _ ≤ ∑ l, ∑ z ∈ F, (if siteCh w z l then 1 else 0) := by
          refine Finset.sum_le_sum fun l _ => ?_
          rw [← Finset.sum_image (f := fun z => if siteCh w z l then 1 else 0)
            (g := fun x => x - soff l) (by intro a _ b _ h; simpa using h)]
          refine Finset.sum_le_sum_of_subset ?_
          intro z hz
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
          simp only [I, interiorSites, F, faces, Fintype.mem_piFinset, Finset.mem_Icc] at hx ⊢
          intro i
          have := soff_bounds l i
          have := hx i
          simp only [Pi.sub_apply]
          omega
      _ = ∑ z ∈ F, ∑ l, (if siteCh w z l then 1 else 0) := Finset.sum_comm
  omega

lemma pert {a δ ε : ℝ} (hδ : 0 < δ) (hδε : δ ≤ 2 * ε) (h : a ≠ 0 → 2 * ε < |a|) :
    (0 ≤ a → 0 < a + δ) ∧ (a < 0 → a + δ < 0) := by
  refine ⟨fun ha => by linarith, fun ha => ?_⟩
  have := h ha.ne
  rw [abs_of_neg ha] at this
  linarith

lemma transfer {U V d e : ℝ} (hU : 0 < U → 0 < d) (hU' : U < 0 → d < 0) (hV : 0 < V → 0 < e)
    (hV' : V < 0 → e < 0) (h : U * V < 0) : d * e < 0 := by
  rcases mul_neg_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact mul_neg_of_pos_of_neg (hU h1) (hV' h2)
  · exact mul_neg_of_neg_of_pos (hU' h1) (hV h2)

/-- A small `ε > 0` below half of every nonzero increment of `u` on the edges at the sites of `B`. -/
lemma exists_eps (u : Pt 2 → ℝ) (B : Finset (Pt 2)) :
    ∃ ε : ℝ, (∀ y ∈ B, ∀ j : Fin 2, u (y + unitVec j) - u y ≠ 0 →
      2 * ε < |u (y + unitVec j) - u y|) ∧ 0 < ε := by
  have hev : ∀ᶠ ε in nhdsWithin (0:ℝ) (Set.Ioi 0), ∀ p ∈ B ×ˢ (univ : Finset (Fin 2)),
      u (p.1 + unitVec p.2) - u p.1 ≠ 0 → 2 * ε < |u (p.1 + unitVec p.2) - u p.1| := by
    rw [Filter.eventually_all_finset]
    intro p _
    by_cases hp : u (p.1 + unitVec p.2) - u p.1 = 0
    · exact Filter.Eventually.of_forall fun _ h => absurd hp h
    · filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds (half_pos (abs_pos.2 hp)))]
        with ε hε _
      linarith
  obtain ⟨ε, h1, h2⟩ := (hev.and self_mem_nhdsWithin).exists
  exact ⟨ε, fun y hy j => h1 (y, j) (mem_product.2 ⟨hy, mem_univ _⟩), h2⟩

end PlanarCount

open PlanarCount

open Classical in
/-- **Lemma 6.1**, first statement. Let `u : Γ_n → ℝ` be harmonic at the interior sites for some
positive conductances. Then the number of interior sites where (6.1) holds plus the number of faces
where (6.2) holds is at most `2n - 1`. -/
theorem lemma_6_1_count (n : ℕ) (hn : 1 ≤ n) (c : Pt 2 → Fin 2 → ℝ) (hc : ∀ x j, 0 < c x j)
    (u : Pt 2 → ℝ) (hu : ∀ x ∈ interiorSites n, condLap c u x = 0) :
    ((interiorSites n).filter (AltSite u)).card + ((faces n).filter (AltFace u)).card ≤ 2 * n - 1 := by
  set B : Finset (Pt 2) := Fintype.piFinset fun _ => Finset.Icc (0:ℤ) n with hB
  obtain ⟨ε, hε, hεpos⟩ := exists_eps u B
  set w : Pt 2 → ℝ := fun x => u x + ε * ((x 0 : ℝ) + 2 * (x 1 : ℝ)) with hw
  have hw1 : ∀ y, w (y + e₁) - w y = (u (y + e₁) - u y) + ε := by
    intro y; simp [hw, unitVec]; ring
  have hw2 : ∀ y, w (y + e₂) - w y = (u (y + e₂) - u y) + 2 * ε := by
    intro y; simp [hw, unitVec]; ring
  have hs1 : ∀ y ∈ B, (0 ≤ u (y + e₁) - u y → 0 < w (y + e₁) - w y) ∧
      (u (y + e₁) - u y < 0 → w (y + e₁) - w y < 0) := fun y hy => by
    rw [hw1]; exact pert hεpos (by linarith) (hε y hy 0)
  have hs2 : ∀ y ∈ B, (0 ≤ u (y + e₂) - u y → 0 < w (y + e₂) - w y) ∧
      (u (y + e₂) - u y < 0 → w (y + e₂) - w y < 0) := fun y hy => by
    rw [hw2]; exact pert (by linarith) le_rfl (hε y hy 1)
  have memB : ∀ y : Pt 2, y ∈ B ↔ 0 ≤ y 0 ∧ y 0 ≤ n ∧ 0 ≤ y 1 ∧ y 1 ≤ n := by
    intro y; simp [hB, Fintype.mem_piFinset, Fin.forall_fin_two, and_assoc]
  have hIB : ∀ x ∈ interiorSites n, x ∈ B ∧ x - e₁ ∈ B ∧ x - e₂ ∈ B := by
    intro x hx
    simp only [interiorSites, Fintype.mem_piFinset, Fin.forall_fin_two, Finset.mem_Icc] at hx
    simp only [memB, Pi.sub_apply, unitVec]
    simp
    omega
  have hFB : ∀ z ∈ faces n, z ∈ B ∧ z + e₁ ∈ B ∧ z + e₂ ∈ B := by
    intro z hz
    simp only [faces, Fintype.mem_piFinset, Fin.forall_fin_two, Finset.mem_Icc] at hz
    simp only [memB, Pi.add_apply, unitVec]
    simp
    omega
  -- signs of the perturbed differences at an interior site
  have hsite : ∀ x ∈ interiorSites n,
      ((0 ≤ u (x + e₁) - u x → 0 < w (x + e₁) - w x) ∧ (u (x + e₁) - u x < 0 → w (x + e₁) - w x < 0)) ∧
      ((0 ≤ u (x + e₂) - u x → 0 < w (x + e₂) - w x) ∧ (u (x + e₂) - u x < 0 → w (x + e₂) - w x < 0)) ∧
      ((0 < u (x - e₁) - u x → 0 < w (x - e₁) - w x) ∧ (u (x - e₁) - u x ≤ 0 → w (x - e₁) - w x < 0)) ∧
      ((0 < u (x - e₂) - u x → 0 < w (x - e₂) - w x) ∧ (u (x - e₂) - u x ≤ 0 → w (x - e₂) - w x < 0)) := by
    intro x hx
    obtain ⟨h0, h1, h2⟩ := hIB x hx
    obtain ⟨a1, a2⟩ := hs1 x h0
    obtain ⟨b1, b2⟩ := hs2 x h0
    obtain ⟨c1, c2⟩ := hs1 (x - e₁) h1
    obtain ⟨d1, d2⟩ := hs2 (x - e₂) h2
    rw [sub_add_cancel] at c1 c2 d1 d2
    refine ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
    · linarith [c2 (by linarith)]
    · linarith [c1 (by linarith)]
    · linarith [d2 (by linarith)]
    · linarith [d1 (by linarith)]
  -- signs of the perturbed increments around a face
  have hface : ∀ z ∈ faces n,
      ((0 ≤ u (z + e₁) - u z → 0 < w (z + e₁) - w z) ∧ (u (z + e₁) - u z < 0 → w (z + e₁) - w z < 0)) ∧
      ((0 ≤ u (z + e₁ + e₂) - u (z + e₁) → 0 < w (z + e₁ + e₂) - w (z + e₁)) ∧
        (u (z + e₁ + e₂) - u (z + e₁) < 0 → w (z + e₁ + e₂) - w (z + e₁) < 0)) ∧
      ((0 < u (z + e₂) - u (z + e₁ + e₂) → 0 < w (z + e₂) - w (z + e₁ + e₂)) ∧
        (u (z + e₂) - u (z + e₁ + e₂) ≤ 0 → w (z + e₂) - w (z + e₁ + e₂) < 0)) ∧
      ((0 < u z - u (z + e₂) → 0 < w z - w (z + e₂)) ∧
        (u z - u (z + e₂) ≤ 0 → w z - w (z + e₂) < 0)) := by
    intro z hz
    obtain ⟨h0, h1, h2⟩ := hFB z hz
    obtain ⟨a1, a2⟩ := hs1 z h0
    obtain ⟨b1, b2⟩ := hs2 (z + e₁) h1
    obtain ⟨c1, c2⟩ := hs1 (z + e₂) h2
    obtain ⟨d1, d2⟩ := hs2 z h0
    rw [add_right_comm z e₂ e₁] at c1 c2
    refine ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
    · linarith [c2 (by linarith)]
    · linarith [c1 (by linarith)]
    · linarith [d2 (by linarith)]
    · linarith [d1 (by linarith)]
  have hcore := count_core n w (fun x hx => by
      obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨d1, d2⟩⟩ := hsite x hx
      have hh := hu x hx
      simp only [condLap, Fin.sum_univ_two] at hh
      have p0 := hc x 0
      have p1 := hc x 1
      have p2 := hc (x - e₁) 0
      have p3 := hc (x - e₂) 1
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rcases le_or_gt 0 (u (x + e₁) - u x) with h | h
        · exact (a1 h).ne'
        · exact (a2 h).ne
      · rcases le_or_gt 0 (u (x + e₂) - u x) with h | h
        · exact (b1 h).ne'
        · exact (b2 h).ne
      · rcases lt_or_ge 0 (u (x - e₁) - u x) with h | h
        · exact (c1 h).ne'
        · exact (c2 h).ne
      · rcases lt_or_ge 0 (u (x - e₂) - u x) with h | h
        · exact (d1 h).ne'
        · exact (d2 h).ne
      · rintro ⟨q0, q1, q2, q3⟩
        have r0 : 0 ≤ u (x + e₁) - u x := by
          by_contra h; push Not at h; linarith [a2 h]
        have r1 : 0 ≤ u (x + e₂) - u x := by
          by_contra h; push Not at h; linarith [b2 h]
        have r2 : 0 < u (x - e₁) - u x := by
          by_contra h; push Not at h; linarith [c2 h]
        have r3 : 0 < u (x - e₂) - u x := by
          by_contra h; push Not at h; linarith [d2 h]
        nlinarith [mul_nonneg p0.le r0, mul_nonneg p1.le r1, mul_pos p2 r2, mul_pos p3 r3]
      · rintro ⟨q0, q1, q2, q3⟩
        have r0 : u (x + e₁) - u x < 0 := by
          by_contra h; push Not at h; linarith [a1 h]
        have r1 : u (x + e₂) - u x < 0 := by
          by_contra h; push Not at h; linarith [b1 h]
        have r2 : u (x - e₁) - u x ≤ 0 := by
          by_contra h; push Not at h; linarith [c1 h]
        have r3 : u (x - e₂) - u x ≤ 0 := by
          by_contra h; push Not at h; linarith [d1 h]
        nlinarith [mul_neg_of_pos_of_neg p0 r0, mul_neg_of_pos_of_neg p1 r1,
          mul_nonpos_of_nonneg_of_nonpos p2.le r2, mul_nonpos_of_nonneg_of_nonpos p3.le r3])
    (fun z hz => by
      obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨d1, d2⟩⟩ := hface z hz
      refine ⟨?_, ?_, ?_, ?_⟩
      · rcases le_or_gt 0 (u (z + e₁) - u z) with h | h
        · exact (a1 h).ne'
        · exact (a2 h).ne
      · rcases le_or_gt 0 (u (z + e₁ + e₂) - u (z + e₁)) with h | h
        · exact (b1 h).ne'
        · exact (b2 h).ne
      · rcases lt_or_ge 0 (u (z + e₂) - u (z + e₁ + e₂)) with h | h
        · exact (c1 h).ne'
        · exact (c2 h).ne
      · rcases lt_or_ge 0 (u z - u (z + e₂)) with h | h
        · exact (d1 h).ne'
        · exact (d2 h).ne)
  have hA : ((interiorSites n).filter (AltSite u)).card ≤
      ((interiorSites n).filter (AltSite w)).card := by
    apply Finset.card_le_card
    intro x hx
    rw [mem_filter] at hx ⊢
    obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨d1, d2⟩⟩ := hsite x hx.1
    obtain ⟨h1, h2, h3⟩ := hx.2
    exact ⟨hx.1, transfer (fun h => a1 h.le) a2 (fun h => b1 h.le) b2 h1,
      transfer (fun h => b1 h.le) b2 c1 (fun h => c2 h.le) h2,
      transfer c1 (fun h => c2 h.le) d1 (fun h => d2 h.le) h3⟩
  have hB' : ((faces n).filter (AltFace u)).card ≤ ((faces n).filter (AltFace w)).card := by
    apply Finset.card_le_card
    intro z hz
    rw [mem_filter] at hz ⊢
    obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨d1, d2⟩⟩ := hface z hz.1
    obtain ⟨h1, h2, h3⟩ := hz.2
    exact ⟨hz.1, transfer (fun h => a1 h.le) a2 (fun h => b1 h.le) b2 h1,
      transfer (fun h => b1 h.le) b2 c1 (fun h => c2 h.le) h2,
      transfer c1 (fun h => c2 h.le) d1 (fun h => d2 h.le) h3⟩
  have hIc : (interiorSites n).card = (n - 1) ^ 2 := by
    simp only [interiorSites, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    congr 1
    omega
  have hFc : (faces n).card = n ^ 2 := by
    simp only [faces, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    congr 1
    omega
  rw [hIc, hFc] at hcore
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hcore
  have h2m : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
  rw [h2m]
  nlinarith

namespace PlanarCount

lemma nat_sq_bound {p : ℝ} (hp0 : 0 ≤ p) (h : ∀ m : ℕ, 1 ≤ m → (m : ℝ) ^ 2 * p ≤ 2 * m + 1) :
    p = 0 := by
  by_contra hne
  have hp : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hne)
  obtain ⟨m, hm⟩ := exists_nat_gt (max (3 / p) 1)
  have hm1 : (1:ℝ) < m := lt_of_le_of_lt (le_max_right _ _) hm
  have hm3 : 3 / p < m := lt_of_le_of_lt (le_max_left _ _) hm
  have hmp : 3 < m * p := by rwa [div_lt_iff₀ hp] at hm3
  have := h m (Nat.one_le_cast.1 hm1.le)
  nlinarith

end PlanarCount

/-- **Lemma 6.1**, second statement. If a random function `u` on `ℤ²` with stationary increments
(the law of `(u(x + z) - u(z))_x` does not depend on `z`) is almost surely harmonic for some
positive conductances, then almost surely (6.1) holds at no site and (6.2) at no face. -/
theorem lemma_6_1_stationary {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (u : Ω → Pt 2 → ℝ) (hmeas : ∀ x, Measurable fun ω => u ω x)
    (hinc : ∀ z : Pt 2,
      P.map (fun ω x => u ω (x + z) - u ω z) = P.map (fun ω x => u ω x - u ω 0))
    (hharm : ∀ᵐ ω ∂P, ∃ c : Pt 2 → Fin 2 → ℝ, (∀ x j, 0 < c x j) ∧ CHarmonic c (u ω)) :
    ∀ᵐ ω ∂P, (∀ x, ¬ AltSite (u ω) x) ∧ ∀ z, ¬ AltFace (u ω) z := by
  classical
  have hIncm : ∀ z : Pt 2, Measurable fun ω (x : Pt 2) => u ω (x + z) - u ω z := fun z =>
    measurable_pi_lambda _ fun x => (hmeas _).sub (hmeas _)
  have hInc0m : Measurable fun ω (x : Pt 2) => u ω x - u ω 0 :=
    measurable_pi_lambda _ fun x => (hmeas _).sub (hmeas _)
  have hev : ∀ y : Pt 2, Measurable fun v : Pt 2 → ℝ => v y := fun y => measurable_pi_apply y
  set SA : Set (Pt 2 → ℝ) := {v | AltSite v 0} with hSAdef
  set SF : Set (Pt 2 → ℝ) := {v | AltFace v 0} with hSFdef
  have hSA : MeasurableSet SA := by
    simp only [hSAdef, AltSite, Set.setOf_and]
    refine (measurableSet_lt ?_ measurable_const).inter
      ((measurableSet_lt ?_ measurable_const).inter (measurableSet_lt ?_ measurable_const)) <;>
    exact ((hev _).sub (hev _)).mul ((hev _).sub (hev _))
  have hSF : MeasurableSet SF := by
    simp only [hSFdef, AltFace, Set.setOf_and]
    refine (measurableSet_lt ?_ measurable_const).inter
      ((measurableSet_lt ?_ measurable_const).inter (measurableSet_lt ?_ measurable_const)) <;>
    exact ((hev _).sub (hev _)).mul ((hev _).sub (hev _))
  have hAx : ∀ x, {ω | AltSite (u ω) x} = (fun ω (y : Pt 2) => u ω (y + x) - u ω x) ⁻¹' SA := by
    intro x; ext ω
    simp only [hSAdef, AltSite, Set.mem_setOf_eq, Set.mem_preimage, zero_add, zero_sub,
      sub_sub_sub_cancel_right]
    rw [add_comm e₁ x, add_comm e₂ x, ← sub_eq_neg_add, ← sub_eq_neg_add]
  have hFx : ∀ z, {ω | AltFace (u ω) z} = (fun ω (y : Pt 2) => u ω (y + z) - u ω z) ⁻¹' SF := by
    intro z; ext ω
    simp only [hSFdef, AltFace, Set.mem_setOf_eq, Set.mem_preimage, zero_add,
      sub_sub_sub_cancel_right]
    rw [add_comm e₁ z, add_comm e₂ z, add_comm (e₁ + e₂) z, ← add_assoc]
  have hA0 : {ω | AltSite (u ω) 0} = (fun ω (x : Pt 2) => u ω x - u ω 0) ⁻¹' SA := by
    rw [hAx]; simp only [add_zero]
  have hF0 : {ω | AltFace (u ω) 0} = (fun ω (x : Pt 2) => u ω x - u ω 0) ⁻¹' SF := by
    rw [hFx]; simp only [add_zero]
  have hPA : ∀ x, P {ω | AltSite (u ω) x} = P {ω | AltSite (u ω) 0} := by
    intro x
    rw [hAx, hA0, ← Measure.map_apply (hIncm x) hSA, hinc x, Measure.map_apply hInc0m hSA]
  have hPF : ∀ z, P {ω | AltFace (u ω) z} = P {ω | AltFace (u ω) 0} := by
    intro z
    rw [hFx, hF0, ← Measure.map_apply (hIncm z) hSF, hinc z, Measure.map_apply hInc0m hSF]
  have hAm : ∀ x, MeasurableSet {ω | AltSite (u ω) x} := fun x => by rw [hAx]; exact hIncm x hSA
  have hFm : ∀ z, MeasurableSet {ω | AltFace (u ω) z} := fun z => by rw [hFx]; exact hIncm z hSF
  set p := P.real {ω | AltSite (u ω) 0} with hp
  set q := P.real {ω | AltFace (u ω) 0} with hq
  have hbound : ∀ n : ℕ, 1 ≤ n → ((n:ℝ) - 1) ^ 2 * p + (n:ℝ) ^ 2 * q ≤ 2 * n - 1 := by
    intro n hn
    have hae : ∀ᵐ ω ∂P, (∑ x ∈ interiorSites n, {ω | AltSite (u ω) x}.indicator (1 : Ω → ℝ) ω +
        ∑ z ∈ faces n, {ω | AltFace (u ω) z}.indicator (1 : Ω → ℝ) ω) ≤ 2 * n - 1 := by
      filter_upwards [hharm] with ω ⟨c, hc, hh⟩
      have := lemma_6_1_count n hn c hc (u ω) (fun x _ => hh x)
      simp only [Set.indicator_apply, Set.mem_setOf_eq, Pi.one_apply, Finset.sum_boole]
      have h2 : ((2 * n - 1 : ℕ) : ℝ) = 2 * n - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * n)]; push_cast; ring
      rw [← h2]; exact_mod_cast this
    have hiA : ∀ x, Integrable ({ω | AltSite (u ω) x}.indicator (1 : Ω → ℝ)) P :=
      fun x => (integrable_const (1:ℝ)).indicator (hAm x)
    have hiF : ∀ z, Integrable ({ω | AltFace (u ω) z}.indicator (1 : Ω → ℝ)) P :=
      fun z => (integrable_const (1:ℝ)).indicator (hFm z)
    have hint := integral_mono_ae ((integrable_finsetSum _ fun x _ => hiA x).add
      (integrable_finsetSum _ fun z _ => hiF z)) (integrable_const _) hae
    simp only [Pi.add_apply] at hint
    rw [integral_add (integrable_finsetSum _ fun x _ => hiA x)
      (integrable_finsetSum _ fun z _ => hiF z), integral_finsetSum _ fun x _ => hiA x,
      integral_finsetSum _ fun z _ => hiF z] at hint
    simp only [integral_indicator_one (hAm _), integral_indicator_one (hFm _), integral_const,
      probReal_univ, smul_eq_mul, one_mul] at hint
    have eA : ∀ x, P.real {ω | AltSite (u ω) x} = p := fun x => by
      simp only [hp, measureReal_def, hPA x]
    have eF : ∀ z, P.real {ω | AltFace (u ω) z} = q := fun z => by
      simp only [hq, measureReal_def, hPF z]
    simp only [eA, eF, Finset.sum_const, nsmul_eq_mul] at hint
    have hIc : ((interiorSites n).card : ℝ) = ((n:ℝ) - 1) ^ 2 := by
      have : (interiorSites n).card = (n - 1) ^ 2 := by
        simp only [interiorSites, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin]
        congr 1
        omega
      rw [this]; push_cast [Nat.cast_sub hn]; ring
    have hFc : ((faces n).card : ℝ) = (n:ℝ) ^ 2 := by
      have : (faces n).card = n ^ 2 := by
        simp only [faces, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin]
        congr 1
        omega
      rw [this]; push_cast; ring
    rw [hIc, hFc] at hint
    exact hint
  have hp0 : 0 ≤ p := measureReal_nonneg
  have hq0 : 0 ≤ q := measureReal_nonneg
  have hpz : p = 0 := by
    refine PlanarCount.nat_sq_bound hp0 fun m hm => ?_
    have := hbound (m + 1) (by omega)
    push_cast at this
    nlinarith
  have hqz : q = 0 := by
    refine PlanarCount.nat_sq_bound hq0 fun m hm => ?_
    have := hbound m hm
    nlinarith
  have hA0' : P {ω | AltSite (u ω) 0} = 0 := (measureReal_eq_zero_iff).1 hpz
  have hF0' : P {ω | AltFace (u ω) 0} = 0 := (measureReal_eq_zero_iff).1 hqz
  refine (ae_all_iff.2 fun x => ?_).and (ae_all_iff.2 fun z => ?_)
  · rw [ae_iff]; simp only [not_not]; rw [hPA x]; exact hA0'
  · rw [ae_iff]; simp only [not_not]; rw [hPF z]; exact hF0'

end StationaryHarmonic.Homogenization
