import StationaryHarmonic.Lattice.Nonplanar.Strip
import StationaryHarmonic.Lattice.Nonplanar.Correct
import StationaryHarmonic.Lattice.Nonplanar.Adic

/-!
# Formalization, second extension: the 2-adic gluing

The 2-adic gluing. A phase is `ξ ∈ ℤ_[2]²`; the phase of the site `x` is `ξ_f(x) = U_f + n_f · x`.
Family `f` has strips `{0 ≤ n_f · x − a < W_f}` at the anchors `a` with `ν₂(a + U_f) ≥ N`; such a
strip has level `ν₂(a + U_f)` and priority `2·level + f`. In terms of the phase of `x`:

* `pos f ξ = [ξ_f + H_f]_{2^N} − H_f ∈ [−H_f, 2^N − H_f)` is `n_f · x − a` for the nearest anchor;
  `x` is in the strip if `pos ∈ [0, W_f)` (`inS`) and in its closure (strip and collar) if
  `pos < W_f + H_f` (`inC`);
* `lev f ξ = ν₂(ξ_f − pos)` is the level, `prio f ξ` the priority;
* `rho f ξ = [ξ_{f+1}]_{2^{lev + f}}` is the position of `x` after the last cutter (the strips of
  family `f + 1` of level `≥ lev + f`, the ones of higher priority);
* `Ymod f ξ` is the model point: the lattice point `Y` with `n_f · Y = pos` and
  `n_{f+1} · Y ∈ (rho − D_f, rho]` (the covariant slab coordinate).

The value is `h = s_f(Y) B^{E 2^q + L_f(Y)}` on the top strip (priority `q`), `0` off the strips.

| Lean | Statement |
| --- | --- |
| `GlueData`, `Hyp` | the data and constants of the 2-adic gluing |
| `pos`, `lev`, `prio`, `rho`, `Ymod` | anchors, levels, priorities, cutters, the covariant slab coordinate |
| `hv` | the glued function |
| `parOff`, `Gp`, `c0p` | rank parents, scales and base conductances |
| `Hyp.corrHyp` | the hypotheses of the recursion for `J` hold for the glued configuration |
-/

noncomputable section

open Finset

namespace StationaryHarmonic.Lattice.NonplanarAux

/-- A phase: one `2`-adic integer per family. -/
abbrev Ph := Fin 2 → ℤ_[2]

/-- The phase has no integer coordinate. -/
def PhGood (ξ : Ph) : Prop := ∀ f, NotInt (ξ f)

/-- The data of the gluing. -/
structure GlueData (T : Finset (Pt 2)) where
  /-- The two normals. -/
  nn : Fin 2 → Pt 2
  /-- The strip data of the two families. -/
  sd : (f : Fin 2) → StripData T (nn f) (nn (f + 1))
  /-- The smallest level. -/
  N : ℕ
  /-- The base. -/
  B : ℕ
  /-- The amplitude coefficient. -/
  E : ℤ
  /-- The conductance of same-sign edges inside the top strip. -/
  η : ℝ
  /-- A lower bound `−Klo` for the exponents `L` on the slabs. -/
  Klo : ℤ
  /-- The exponents `L` on a slab of priority `q` are at most `Lhi 2^q`. -/
  Lhi : ℤ
  /-- The exponents `L` at two strip neighbours of a site differ by at most `C`. -/
  C : ℤ
  /-- The amplitude gap `B^M` between priorities. -/
  M : ℤ

namespace GlueData

variable {T : Finset (Pt 2)} (g : GlueData T)

/-- The top height `H_f = n_f · v₁`. -/
def H (f : Fin 2) : ℤ := dot (g.nn f) (g.sd f).v₁

/-- The width `W_f`. -/
def W (f : Fin 2) : ℤ := (g.sd f).W

/-- The phase increment of a lattice vector. -/
def nu (v : Pt 2) : Ph := fun f => ((dot (g.nn f) v : ℤ) : ℤ_[2])

/-- The position relative to the nearest anchor. -/
def pos (f : Fin 2) (ξ : Ph) : ℤ := res g.N (ξ f + (g.H f : ℤ_[2])) - g.H f

/-- The level of the strip. -/
def lev (f : Fin 2) (ξ : Ph) : ℕ := (ξ f - (g.pos f ξ : ℤ_[2])).valuation

/-- The priority `2·level + f`. -/
def prio (f : Fin 2) (ξ : Ph) : ℕ := 2 * g.lev f ξ + f.val

/-- In a strip of family `f`. -/
def inS (f : Fin 2) (ξ : Ph) : Prop := 0 ≤ g.pos f ξ ∧ g.pos f ξ < g.W f

/-- In the closure (strip and collar) of a strip of family `f`. -/
def inC (f : Fin 2) (ξ : Ph) : Prop := g.pos f ξ < g.W f + g.H f

/-- The position after the last cutter. -/
def rho (f : Fin 2) (ξ : Ph) : ℤ := res (g.lev f ξ + f.val) (ξ (f + 1))

/-- `c_f = n_{f+1} · σ_f`. -/
def cc (f : Fin 2) : ℤ := dot (g.nn (f + 1)) (g.sd f).σ

/-- `D_f = n_{f+1} · τ_f > 0`. -/
def DD (f : Fin 2) : ℤ := dot (g.nn (f + 1)) (g.sd f).τ

/-- The lattice point `Y` with `n_f · Y = r` and `n_{f+1} · Y ∈ (ρ − D_f, ρ]`. -/
def Ypt (f : Fin 2) (r ρ : ℤ) : Pt 2 :=
  r • (g.sd f).σ + ((ρ - r * g.cc f) / g.DD f) • (g.sd f).τ

/-- The model point of a site. -/
def Ymod (f : Fin 2) (ξ : Ph) : Pt 2 := g.Ypt f (g.pos f ξ) (g.rho f ξ)

/-- The top strip is of family `f`. -/
def TopS (f : Fin 2) (ξ : Ph) : Prop :=
  g.inS f ξ ∧ (g.inS (f + 1) ξ → g.prio (f + 1) ξ < g.prio f ξ)

/-- The top closure is of family `f`. -/
def TopC (f : Fin 2) (ξ : Ph) : Prop :=
  g.inC f ξ ∧ (g.inC (f + 1) ξ → g.prio (f + 1) ξ < g.prio f ξ)

/-- The amplitude exponent of priority `q`. -/
def amp (q : ℕ) : ℤ := g.E * 2 ^ q

/-- The value of the model of family `f`. -/
def model (f : Fin 2) (ξ : Ph) : ℝ :=
  ((g.sd f).s (g.Ymod f ξ) : ℝ) * (g.B : ℝ) ^ (g.amp (g.prio f ξ) + (g.sd f).L (g.Ymod f ξ))

open Classical in
/-- The glued value. -/
def hv (ξ : Ph) : ℝ := if g.TopS 0 ξ then g.model 0 ξ else if g.TopS 1 ξ then g.model 1 ξ else 0

/-! ### Positions and levels -/

lemma W_pos (f : Fin 2) : 0 < g.W f := (g.sd f).hW1

lemma pos_ge (f : Fin 2) (ξ : Ph) : -g.H f ≤ g.pos f ξ := by
  have := res_nonneg g.N (ξ f + (g.H f : ℤ_[2])); unfold pos; linarith

lemma pos_lt (f : Fin 2) (ξ : Ph) : g.pos f ξ < 2 ^ g.N - g.H f := by
  have := res_lt g.N (ξ f + (g.H f : ℤ_[2])); unfold pos; linarith

lemma pos_mod (f : Fin 2) (ξ : Ph) : res g.N (ξ f) = g.pos f ξ % 2 ^ g.N := by
  have h1 : res g.N (ξ f + (g.H f : ℤ_[2])) = (res g.N (ξ f) + g.H f) % 2 ^ g.N :=
    res_add_int _ _ _
  have h2 : g.pos f ξ + g.H f = (res g.N (ξ f) + g.H f) % 2 ^ g.N := by
    rw [← h1]; unfold pos; ring
  have h3 := res_nonneg g.N (ξ f)
  have h4 := res_lt g.N (ξ f)
  have h5 : g.pos f ξ = (res g.N (ξ f) + g.H f) % 2 ^ g.N - g.H f := by linarith
  rw [h5, Int.sub_emod, Int.emod_emod_of_dvd _ (dvd_refl _), ← Int.sub_emod]
  simp only [add_sub_cancel_right]
  exact (Int.emod_eq_of_lt h3 h4).symm

lemma lev_ge {ξ : Ph} (hξ : PhGood ξ) (f : Fin 2) : g.N ≤ g.lev f ξ := by
  unfold lev
  rw [le_valuation_iff _ _ _ ((hξ f).sub_ne _)]
  exact g.pos_mod f ξ

/-- Two integers congruent modulo `P` in a window of length `P` are equal. -/
lemma eq_of_emod_eq {P a b : ℤ} (hP : 0 < P) (h : a % P = b % P) (h1 : a - b < P)
    (h2 : -P < a - b) : a = b := by
  have hd : P ∣ a - b := Int.ModEq.dvd h.symm
  obtain ⟨t, ht⟩ := hd
  have : t = 0 := by
    rcases lt_trichotomy t 0 with h' | h' | h'
    · nlinarith
    · exact h'
    · nlinarith
  rw [this, mul_zero, sub_eq_zero] at ht
  exact ht

/-- Shifting the phase of family `f` by `a` shifts the position by `a`, or by `a ± 2^N`. -/
lemma pos_shift {ξ ξ' : Ph} {f : Fin 2} {a : ℤ} (h : ξ' f = ξ f + (a : ℤ_[2])) :
    g.pos f ξ' = g.pos f ξ + a ∨ g.pos f ξ' + 2 ^ g.N ≤ g.pos f ξ + a ∨
      g.pos f ξ + a + 2 ^ g.N ≤ g.pos f ξ' := by
  have hm : g.pos f ξ' % 2 ^ g.N = (g.pos f ξ + a) % 2 ^ g.N := by
    rw [← g.pos_mod, h, res_add_int, g.pos_mod, Int.add_emod, Int.emod_emod_of_dvd _ (dvd_refl _),
      ← Int.add_emod]
  have hd : (2 : ℤ) ^ g.N ∣ g.pos f ξ' - (g.pos f ξ + a) := Int.ModEq.dvd hm.symm
  obtain ⟨t, ht⟩ := hd
  have hP := two_pow_pos' g.N
  rcases lt_trichotomy t 0 with h' | h' | h'
  · right; left; nlinarith
  · left; rw [h', mul_zero, sub_eq_zero] at ht; exact ht
  · right; right; nlinarith

/-- The exact shift of the position, inside the window. -/
lemma pos_shift_eq {ξ ξ' : Ph} {f : Fin 2} {a : ℤ} (h : ξ' f = ξ f + (a : ℤ_[2]))
    (h1 : -g.H f ≤ g.pos f ξ + a) (h2 : g.pos f ξ + a < 2 ^ g.N - g.H f) :
    g.pos f ξ' = g.pos f ξ + a := by
  have := g.pos_ge f ξ'
  have := g.pos_lt f ξ'
  rcases g.pos_shift h with h3 | h3 | h3
  · exact h3
  · exfalso; linarith
  · exfalso; linarith

lemma lev_shift_eq {ξ ξ' : Ph} {f : Fin 2} {a : ℤ} (h : ξ' f = ξ f + (a : ℤ_[2]))
    (hp : g.pos f ξ' = g.pos f ξ + a) : g.lev f ξ' = g.lev f ξ := by
  unfold lev
  rw [hp, h]
  congr 1
  push_cast
  ring

/-! ### Priorities and cutters -/

lemma fin2_succ_val (f : Fin 2) : (f + 1).val = 1 - f.val := by
  fin_cases f <;> rfl

lemma fin2_succ_succ (f : Fin 2) : f + 1 + 1 = f := by
  fin_cases f <;> rfl

lemma prio_lt_iff (f : Fin 2) (ξ ξ' : Ph) :
    g.prio f ξ < g.prio (f + 1) ξ' ↔ g.lev f ξ + f.val ≤ g.lev (f + 1) ξ' := by
  unfold prio
  rw [fin2_succ_val]
  have := f.isLt
  omega

lemma prio_ne (f : Fin 2) (ξ ξ' : Ph) : g.prio f ξ ≠ g.prio (f + 1) ξ' := by
  unfold prio
  rw [fin2_succ_val]
  have := f.isLt
  omega

lemma H_nonneg (hsymm : ∀ v ∈ T, -v ∈ T) (f : Fin 2) : 0 ≤ g.H f := by
  have h1 := (g.sd f).htop _ (hsymm _ (g.sd f).hv₁)
  rw [dot_neg] at h1
  unfold H; linarith

lemma rho_nonneg (f : Fin 2) (ξ : Ph) : 0 ≤ g.rho f ξ := res_nonneg _ _

lemma rho_lt (f : Fin 2) (ξ : Ph) : g.rho f ξ < 2 ^ (g.lev f ξ + f.val) := res_lt _ _

lemma two_pow_le {m n : ℕ} (h : m ≤ n) : (2 : ℤ) ^ m ≤ 2 ^ n :=
  pow_le_pow_right₀ (by norm_num) h

lemma two_pow_dvd {m n : ℕ} (h : m ≤ n) : (2 : ℤ) ^ m ∣ 2 ^ n := pow_dvd_pow 2 h

/-- The cutters: `x` is in a strip of family `f + 1` of higher priority iff `rho < W_{f+1}`. -/
lemma cut_strip {ξ : Ph} (hξ : PhGood ξ) (f : Fin 2) (hH : 0 ≤ g.H (f + 1))
    (hN : g.W (f + 1) + 3 * g.H (f + 1) ≤ 2 ^ g.N) :
    (g.inS (f + 1) ξ ∧ g.prio f ξ < g.prio (f + 1) ξ) ↔ g.rho f ξ < g.W (f + 1) := by
  have hm : g.N ≤ g.lev f ξ + f.val := le_trans (g.lev_ge hξ f) (Nat.le_add_right _ _)
  have hPm := two_pow_le (n := g.lev f ξ + f.val) hm
  have hP := two_pow_pos' g.N
  have hval := le_valuation_iff (g.lev f ξ + f.val) (ξ (f + 1)) (g.pos (f + 1) ξ)
    ((hξ (f + 1)).sub_ne _)
  have hge := g.pos_ge (f + 1) ξ
  have hlt := g.pos_lt (f + 1) ξ
  have h0 := g.rho_nonneg f ξ
  rw [prio_lt_iff]
  constructor
  · rintro ⟨⟨h0', h1⟩, h2⟩
    have h3 : g.rho f ξ = g.pos (f + 1) ξ % 2 ^ (g.lev f ξ + f.val) := hval.1 h2
    rw [h3, Int.emod_eq_of_lt h0' (by linarith)]
    exact h1
  · intro h
    have e1 : res g.N (ξ (f + 1)) = g.rho f ξ % 2 ^ g.N := res_mod_of_le hm _
    rw [Int.emod_eq_of_lt h0 (by linarith)] at e1
    have e2 : g.pos (f + 1) ξ = g.rho f ξ := by
      have := g.pos_mod (f + 1) ξ
      rw [e1] at this
      refine eq_of_emod_eq hP ?_ (by linarith) (by linarith)
      rw [← this, Int.emod_eq_of_lt h0 (by linarith)]
    refine ⟨⟨by rw [e2]; exact h0, by rw [e2]; exact h⟩, hval.2 ?_⟩
    show g.rho f ξ = _
    rw [e2]; exact (Int.emod_eq_of_lt h0 (by linarith)).symm

/-- The cutters' closures: `x` is in the closure of a strip of family `f + 1` of higher priority
iff `rho < W_{f+1} + H_{f+1}` or `rho ≥ 2^{lev + f} − H_{f+1}`. -/
lemma cut_clos {ξ : Ph} (hξ : PhGood ξ) (f : Fin 2) (hH : 0 ≤ g.H (f + 1))
    (hN : g.W (f + 1) + 3 * g.H (f + 1) ≤ 2 ^ g.N) :
    (g.inC (f + 1) ξ ∧ g.prio f ξ < g.prio (f + 1) ξ) ↔
      (g.rho f ξ < g.W (f + 1) + g.H (f + 1) ∨
        2 ^ (g.lev f ξ + f.val) - g.H (f + 1) ≤ g.rho f ξ) := by
  have hm : g.N ≤ g.lev f ξ + f.val := le_trans (g.lev_ge hξ f) (Nat.le_add_right _ _)
  have hPm := two_pow_le (n := g.lev f ξ + f.val) hm
  have hP := two_pow_pos' g.N
  have hval := le_valuation_iff (g.lev f ξ + f.val) (ξ (f + 1)) (g.pos (f + 1) ξ)
    ((hξ (f + 1)).sub_ne _)
  have hW : 0 < g.W (f + 1) := g.W_pos (f + 1)
  have hge := g.pos_ge (f + 1) ξ
  have hlt := g.pos_lt (f + 1) ξ
  have h0 := g.rho_nonneg f ξ
  have hr := g.rho_lt f ξ
  rw [prio_lt_iff]
  constructor
  · rintro ⟨h1, h2⟩
    unfold inC at h1
    have h3 : g.rho f ξ = g.pos (f + 1) ξ % 2 ^ (g.lev f ξ + f.val) := hval.1 h2
    by_cases hp : 0 ≤ g.pos (f + 1) ξ
    · left; rw [h3, Int.emod_eq_of_lt hp (by linarith)]; exact h1
    · right
      have : g.pos (f + 1) ξ % 2 ^ (g.lev f ξ + f.val) =
          g.pos (f + 1) ξ + 2 ^ (g.lev f ξ + f.val) := by
        rw [← Int.add_emod_right]
        exact Int.emod_eq_of_lt (by linarith) (by linarith)
      rw [h3, this]; linarith
  · intro h
    have e1 : res g.N (ξ (f + 1)) = g.rho f ξ % 2 ^ g.N := res_mod_of_le hm _
    rcases h with h | h
    · rw [Int.emod_eq_of_lt h0 (by linarith)] at e1
      have e2 : g.pos (f + 1) ξ = g.rho f ξ := by
        have := g.pos_mod (f + 1) ξ
        rw [e1] at this
        refine eq_of_emod_eq hP ?_ (by linarith) (by linarith)
        rw [← this, Int.emod_eq_of_lt h0 (by linarith)]
      refine ⟨by unfold inC; rw [e2]; exact h, hval.2 ?_⟩
      show g.rho f ξ = _
      rw [e2]; exact (Int.emod_eq_of_lt h0 hr).symm
    · set p' := g.rho f ξ - 2 ^ (g.lev f ξ + f.val) with hp'
      have e3 : g.rho f ξ % 2 ^ g.N = p' % 2 ^ g.N := by
        rw [hp', Int.sub_emod, Int.emod_eq_zero_of_dvd (two_pow_dvd hm), sub_zero,
          Int.emod_emod_of_dvd _ (dvd_refl _)]
      have e2 : g.pos (f + 1) ξ = p' := by
        have := g.pos_mod (f + 1) ξ
        rw [e1, e3] at this
        refine eq_of_emod_eq hP this.symm (by linarith) (by linarith)
      refine ⟨by unfold inC; rw [e2]; linarith, hval.2 ?_⟩
      show g.rho f ξ = _
      rw [e2, hp', ← Int.add_emod_right, sub_add_cancel]
      exact (Int.emod_eq_of_lt h0 hr).symm

/-! ### The model point -/

lemma DD_pos (f : Fin 2) : 0 < g.DD f := (g.sd f).hmτ

lemma dot_Ypt (f : Fin 2) (r ρ : ℤ) : dot (g.nn f) (g.Ypt f r ρ) = r := by
  unfold Ypt
  rw [dot_add, dot_smul, dot_smul, (g.sd f).hσ, (g.sd f).hτ]; ring

lemma dot_Ypt' (f : Fin 2) (r ρ : ℤ) :
    dot (g.nn (f + 1)) (g.Ypt f r ρ) = r * g.cc f + (ρ - r * g.cc f) / g.DD f * g.DD f := by
  unfold Ypt
  rw [dot_add, dot_smul, dot_smul]; rfl

lemma dot_Ypt'_le (f : Fin 2) (r ρ : ℤ) : dot (g.nn (f + 1)) (g.Ypt f r ρ) ≤ ρ := by
  rw [dot_Ypt']
  have := Int.ediv_mul_le (ρ - r * g.cc f) (g.DD_pos f).ne'
  linarith

lemma lt_dot_Ypt' (f : Fin 2) (r ρ : ℤ) : ρ - g.DD f < dot (g.nn (f + 1)) (g.Ypt f r ρ) := by
  rw [dot_Ypt']
  have h1 := Int.emod_add_ediv_mul (ρ - r * g.cc f) (g.DD f)
  have h2 := Int.emod_lt_of_pos (ρ - r * g.cc f) (g.DD_pos f)
  linarith

/-- The covariance of the model point: `Y(r + n_f · v, ρ + n_{f+1} · v) = Y(r, ρ) + v`. -/
lemma Ypt_add (f : Fin 2) (r ρ : ℤ) (v : Pt 2) :
    g.Ypt f (r + dot (g.nn f) v) (ρ + dot (g.nn (f + 1)) v) = g.Ypt f r ρ + v := by
  obtain ⟨b, hb⟩ := (g.sd f).basis v
  have hv' : dot (g.nn (f + 1)) v = dot (g.nn f) v * g.cc f + b * g.DD f := by
    conv_lhs => rw [hb]
    rw [dot_add, dot_smul, dot_smul]; rfl
  have e : ρ + dot (g.nn (f + 1)) v - (r + dot (g.nn f) v) * g.cc f =
      (ρ - r * g.cc f) + b * g.DD f := by rw [hv']; ring
  unfold Ypt
  rw [e, Int.add_mul_ediv_right _ _ (g.DD_pos f).ne']
  conv_rhs => rw [hb]
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-! ### Steps -/

lemma step_le {f : Fin 2} {v : Pt 2} (hv : v ∈ T) : dot (g.nn f) v ≤ g.H f :=
  (g.sd f).htop v hv

lemma step_ge (hsymm : ∀ v ∈ T, -v ∈ T) {f : Fin 2} {v : Pt 2} (hv : v ∈ T) :
    -g.H f ≤ dot (g.nn f) v := by
  have := (g.sd f).htop _ (hsymm v hv)
  rw [dot_neg] at this
  unfold H; linarith

lemma nu_add (v w : Pt 2) : g.nu (v + w) = g.nu v + g.nu w := by
  funext f; simp [nu, dot_add]

lemma nu_apply (ξ : Ph) (v : Pt 2) (f : Fin 2) :
    (ξ + g.nu v) f = ξ f + ((dot (g.nn f) v : ℤ) : ℤ_[2]) := rfl

lemma phGood_add {ξ : Ph} (hξ : PhGood ξ) (v : Pt 2) : PhGood (ξ + g.nu v) :=
  fun f => (hξ f).add_int _

/-! ### The hypotheses on the parameters -/

/-- `B^C`. -/
def BC : ℝ := (g.B : ℝ) ^ g.C

/-- The upper bound `λ_c` of the corrected conductances. -/
def lamc : ℝ := 2 * T.card * (1 + g.BC) + 1

/-- The lower bound of the corrected conductances at collar sites. -/
def kcoll : ℝ := g.BC⁻¹ / 4

/-- The lower bound of the corrected conductances at interior sites. -/
def kint : ℝ := g.kcoll / (4 * g.BC)

/-- The hypotheses of the gluing. -/
structure Hyp : Prop where
  symm : ∀ v ∈ T, -v ∈ T
  zero : (0 : Pt 2) ∉ T
  hN : ∀ f, g.W f + 3 * g.H f ≤ 2 ^ g.N
  klo : ∀ f, (g.sd f).lam * g.DD f + (g.sd f).K ≤ g.Klo
  lhi : ∀ f, (g.sd f).lam + (g.sd f).K ≤ g.Lhi
  cC : ∀ f, 2 * (g.sd f).lam * g.H (f + 1) + 2 * (g.sd f).K ≤ g.C
  hM : 2 ≤ g.M
  hE : g.Lhi + g.M + g.Klo + 1 ≤ g.E
  hB : 4 ≤ g.B
  hdeg : 4 * (T.card : ℝ) + 4 ≤ g.B
  hη0 : 0 < g.η
  hη : g.η * (16 * ((T.card : ℝ) + 1) * g.BC ^ 2) ≤ 1
  hM2 : 2 * ((T.card : ℝ) + 1) * (1 + 2 * g.lamc) * g.BC ≤ (g.B : ℝ) ^ g.M

variable {g}

/-! ### The local picture -/

/-- A site next to a strip site is in the closure of that strip, at the same level. -/
lemma Hyp.clos_of_nb (hg : g.Hyp) {ξ : Ph} (f : Fin 2) {v : Pt 2} (hv : v ∈ T)
    (hs : g.inS f (ξ + g.nu v)) :
    g.pos f ξ = g.pos f (ξ + g.nu v) - dot (g.nn f) v ∧
      g.lev f ξ = g.lev f (ξ + g.nu v) ∧ g.inC f ξ := by
  have h1 := g.step_le (f := f) hv
  have h2 := g.step_ge hg.symm (f := f) hv
  have hN := hg.hN f
  have hW := g.W_pos f
  have hH := g.H_nonneg hg.symm f
  have e : ξ f = (ξ + g.nu v) f + ((-dot (g.nn f) v : ℤ) : ℤ_[2]) := by
    rw [nu_apply]; push_cast; ring
  obtain ⟨hs1, hs2⟩ := hs
  have hp := g.pos_shift_eq e (by linarith) (by linarith)
  refine ⟨by rw [hp]; ring, g.lev_shift_eq e hp, ?_⟩
  unfold inC; rw [hp]; linarith

/-- The neighbour `x + v` of a site `x` of a closure of family `f` is in the strip iff
`pos + n_f · v ∈ [0, W_f)`, and then at the same position plus `n_f · v` and the same level. -/
lemma Hyp.nb_strip (hg : g.Hyp) {ξ : Ph} (f : Fin 2) (hc : g.inC f ξ) {v : Pt 2} (hv : v ∈ T) :
    (0 ≤ g.pos f ξ + dot (g.nn f) v ∧ g.pos f ξ + dot (g.nn f) v < g.W f →
      g.inS f (ξ + g.nu v) ∧ g.pos f (ξ + g.nu v) = g.pos f ξ + dot (g.nn f) v ∧
        g.lev f (ξ + g.nu v) = g.lev f ξ) ∧
    (¬ (0 ≤ g.pos f ξ + dot (g.nn f) v ∧ g.pos f ξ + dot (g.nn f) v < g.W f) →
      ¬ g.inS f (ξ + g.nu v)) := by
  have h1 := g.step_le (f := f) hv
  have h2 := g.step_ge hg.symm (f := f) hv
  have hN := hg.hN f
  have hH := g.H_nonneg hg.symm f
  have hge := g.pos_ge f ξ
  have e : (ξ + g.nu v) f = ξ f + ((dot (g.nn f) v : ℤ) : ℤ_[2]) := rfl
  unfold inC at hc
  constructor
  · rintro ⟨h3, h4⟩
    have hp := g.pos_shift_eq e (by linarith) (by linarith)
    exact ⟨⟨by rw [hp]; exact h3, by rw [hp]; exact h4⟩, hp, g.lev_shift_eq e hp⟩
  · intro h ⟨h3, h4⟩
    rcases g.pos_shift e with h5 | h5 | h5
    · rw [h5] at h3 h4; exact h ⟨h3, h4⟩
    · have := g.pos_ge f ξ; linarith
    · linarith

/-- A neighbour of a site whose top closure is of family `f` is in no strip of family `f + 1` of
higher priority. -/
lemma Hyp.nb_not_higher (hg : g.Hyp) {ξ : Ph} (f : Fin 2) (htc : g.TopC f ξ) {v : Pt 2}
    (hv : v ∈ T) : ¬ (g.inS (f + 1) (ξ + g.nu v) ∧ g.prio f ξ < g.prio (f + 1) (ξ + g.nu v)) := by
  rintro ⟨h1, h2⟩
  obtain ⟨-, hl, hc⟩ := hg.clos_of_nb (f + 1) hv h1
  have h3 := htc.2 hc
  have : g.prio (f + 1) ξ = g.prio (f + 1) (ξ + g.nu v) := by unfold prio; rw [hl]
  omega

lemma not_TopS_both (ξ : Ph) : ¬ (g.TopS 0 ξ ∧ g.TopS 1 ξ) := by
  rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
  have a := h2 h3
  have b := h4 h1
  simp only [show (0 : Fin 2) + 1 = 1 from rfl, show (1 : Fin 2) + 1 = 0 from rfl] at a b
  omega

lemma fin2_cases (f : Fin 2) : f = 0 ∨ f = 1 := by fin_cases f <;> simp

lemma hv_of_TopS {ξ : Ph} {f : Fin 2} (h : g.TopS f ξ) : g.hv ξ = g.model f ξ := by
  unfold hv
  rcases fin2_cases f with rfl | rfl
  · rw [if_pos h]
  · have : ¬ g.TopS 0 ξ := fun h0 => not_TopS_both ξ ⟨h0, h⟩
    rw [if_neg this, if_pos h]

lemma hv_of_not {ξ : Ph} (h0 : ¬ g.inS 0 ξ) (h1 : ¬ g.inS 1 ξ) : g.hv ξ = 0 := by
  unfold hv
  rw [if_neg (fun h => h0 h.1), if_neg (fun h => h1 h.1)]

/-- The position after the cutter of a site of a top closure of family `f`. -/
lemma Hyp.rho_range (hg : g.Hyp) {ξ : Ph} (hξ : PhGood ξ) (f : Fin 2) (htc : g.TopC f ξ) :
    g.W (f + 1) + g.H (f + 1) ≤ g.rho f ξ ∧
      g.rho f ξ < 2 ^ (g.lev f ξ + f.val) - g.H (f + 1) := by
  have h := g.cut_clos hξ f (g.H_nonneg hg.symm _) (hg.hN _)
  have h' : ¬ (g.inC (f + 1) ξ ∧ g.prio f ξ < g.prio (f + 1) ξ) := by
    rintro ⟨h1, h2⟩
    have := htc.2 h1
    omega
  rw [h, not_or, not_lt, not_le] at h'
  exact ⟨h'.1, h'.2⟩

/-- **The local picture at a strip neighbour.** If the top closure of `x` is of family `f` and
`x + v` is in the strip, then the top strip of `x + v` is of family `f`, at the same priority, with
model point `Y(x) + v`. -/
lemma Hyp.nb_in (hg : g.Hyp) {ξ : Ph} (hξ : PhGood ξ) (f : Fin 2) (htc : g.TopC f ξ) {v : Pt 2}
    (hv : v ∈ T) (hin : 0 ≤ g.pos f ξ + dot (g.nn f) v ∧ g.pos f ξ + dot (g.nn f) v < g.W f) :
    g.TopS f (ξ + g.nu v) ∧ g.prio f (ξ + g.nu v) = g.prio f ξ ∧
      g.Ymod f (ξ + g.nu v) = g.Ymod f ξ + v ∧ g.hv (ξ + g.nu v) = g.model f (ξ + g.nu v) := by
  obtain ⟨hs, hp, hl⟩ := (hg.nb_strip f htc.1 hv).1 hin
  have hpr : g.prio f (ξ + g.nu v) = g.prio f ξ := by unfold prio; rw [hl]
  have hts : g.TopS f (ξ + g.nu v) := by
    refine ⟨hs, fun h => ?_⟩
    have h' : ¬ g.prio f ξ < g.prio (f + 1) (ξ + g.nu v) :=
      fun hl => hg.nb_not_higher f htc hv ⟨h, hl⟩
    have hne := g.prio_ne f ξ (ξ + g.nu v)
    rw [hpr]
    omega
  refine ⟨hts, hpr, ?_, hv_of_TopS hts⟩
  -- the cutter position shifts without wrapping
  obtain ⟨hr1, hr2⟩ := hg.rho_range hξ f htc
  have h1 := g.step_le (f := f + 1) hv
  have h2 := g.step_ge hg.symm (f := f + 1) hv
  have hW := g.W_pos (f + 1)
  have hrho : g.rho f (ξ + g.nu v) = g.rho f ξ + dot (g.nn (f + 1)) v := by
    unfold rho at hr1 hr2 ⊢
    rw [hl, nu_apply, res_add_int]
    exact Int.emod_eq_of_lt (by linarith) (by linarith)
  unfold Ymod
  rw [hp, hrho, Ypt_add]

lemma inC_of_inS {ξ : Ph} {f : Fin 2} (hs : g.inS f ξ) (hH : 0 ≤ g.H f) : g.inC f ξ := by
  unfold inC; unfold inS at hs; linarith

lemma Hyp.TopS_of_TopC (hg : g.Hyp) {ξ : Ph} {f : Fin 2} (htc : g.TopC f ξ) (hs : g.inS f ξ) :
    g.TopS f ξ :=
  ⟨hs, fun h => htc.2 (g.inC_of_inS h (g.H_nonneg hg.symm _))⟩

lemma not_TopC_both (ξ : Ph) : ¬ (g.TopC 0 ξ ∧ g.TopC 1 ξ) := by
  rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
  have a := h2 h3
  have b := h4 h1
  simp only [show (0 : Fin 2) + 1 = 1 from rfl, show (1 : Fin 2) + 1 = 0 from rfl] at a b
  omega

lemma TopC_of_inC {ξ : Ph} {f : Fin 2} (hc : g.inC f ξ) : g.TopC f ξ ∨ g.TopC (f + 1) ξ := by
  by_cases h : g.inC (f + 1) ξ
  · rcases lt_or_gt_of_ne (g.prio_ne f ξ ξ) with h' | h'
    · right; refine ⟨h, fun _ => ?_⟩; rw [fin2_succ_succ]; exact h'
    · left; exact ⟨hc, fun _ => h'⟩
  · left; exact ⟨hc, fun h' => absurd h' h⟩

/-- The value at a site whose top closure is of family `f` but which is not in that strip. -/
lemma Hyp.hv_collar (hg : g.Hyp) {ξ : Ph} {f : Fin 2} (htc : g.TopC f ξ) (hs : ¬ g.inS f ξ) :
    g.hv ξ = 0 ∨ (g.TopS (f + 1) ξ ∧ g.prio (f + 1) ξ < g.prio f ξ ∧
      g.hv ξ = g.model (f + 1) ξ) := by
  by_cases h : g.inS (f + 1) ξ
  · right
    have hlt := htc.2 (g.inC_of_inS h (g.H_nonneg hg.symm _))
    have hts : g.TopS (f + 1) ξ := ⟨h, fun h' => by rw [fin2_succ_succ] at h' ⊢; exact absurd h' hs⟩
    exact ⟨hts, hlt, hv_of_TopS hts⟩
  · left
    rcases fin2_cases f with rfl | rfl
    · exact hv_of_not hs h
    · exact hv_of_not h hs

/-- **The local picture off the strip**: a neighbour of a site whose top closure is of family `f`,
outside the strip, has value `0` or a value of lower priority. -/
lemma Hyp.nb_out (hg : g.Hyp) {ξ : Ph} (f : Fin 2) (htc : g.TopC f ξ) {v : Pt 2} (hv : v ∈ T)
    (hout : ¬ (0 ≤ g.pos f ξ + dot (g.nn f) v ∧ g.pos f ξ + dot (g.nn f) v < g.W f)) :
    g.hv (ξ + g.nu v) = 0 ∨ (g.TopS (f + 1) (ξ + g.nu v) ∧
      g.prio (f + 1) (ξ + g.nu v) < g.prio f ξ ∧
      g.hv (ξ + g.nu v) = g.model (f + 1) (ξ + g.nu v)) := by
  have hs := (hg.nb_strip f htc.1 hv).2 hout
  by_cases h : g.inS (f + 1) (ξ + g.nu v)
  · right
    have h' : ¬ g.prio f ξ < g.prio (f + 1) (ξ + g.nu v) :=
      fun hl => hg.nb_not_higher f htc hv ⟨h, hl⟩
    have hne := g.prio_ne f ξ (ξ + g.nu v)
    have hts : g.TopS (f + 1) (ξ + g.nu v) :=
      ⟨h, fun h'' => by rw [fin2_succ_succ] at h'' ⊢; exact absurd h'' hs⟩
    exact ⟨hts, by omega, hv_of_TopS hts⟩
  · left
    rcases fin2_cases f with rfl | rfl
    · exact hv_of_not hs h
    · exact hv_of_not h hs

/-! ### Parents, scales and base conductances -/

/-- `−1` above the strip, `1` below: the extreme strip neighbours of a collar site are
`x + ε v₁` and `x + ε v₂`. -/
def eps (f : Fin 2) (ξ : Ph) : ℤ := if g.W f ≤ g.pos f ξ then -1 else 1

/-- The first extreme step. -/
def ex1 (f : Fin 2) (ξ : Ph) : Pt 2 := g.eps f ξ • (g.sd f).v₁

/-- The second extreme step. -/
def ex2 (f : Fin 2) (ξ : Ph) : Pt 2 := g.eps f ξ • ((g.sd f).v₁ + (g.sd f).k • (g.sd f).τ)

/-- The strip neighbours other than the two extremes. -/
def InO (f : Fin 2) (ξ : Ph) (v : Pt 2) : Prop :=
  (0 ≤ g.pos f ξ + dot (g.nn f) v ∧ g.pos f ξ + dot (g.nn f) v < g.W f) ∧ v ≠ g.ex1 f ξ ∧
    v ≠ g.ex2 f ξ

open Classical in
/-- The sum of the values at the other strip neighbours. -/
def Sother (f : Fin 2) (ξ : Ph) : ℝ := ∑ v ∈ T, if g.InO f ξ v then g.hv (ξ + g.nu v) else 0

open Classical in
/-- The step to the parent, for a site whose top closure is of family `f`: the model parent inside
the strip; at a collar site, the extreme neighbour whose sign is opposite to `Sother`. -/
def parOffF (f : Fin 2) (ξ : Ph) : Pt 2 :=
  if g.inS f ξ then (g.sd f).par (g.Ymod f ξ) - g.Ymod f ξ
  else if 0 ≤ g.hv (ξ + g.nu (g.ex1 f ξ)) * g.Sother f ξ then g.ex2 f ξ else g.ex1 f ξ

open Classical in
/-- The step to the parent. -/
def parOff (ξ : Ph) : Pt 2 :=
  if g.TopC 0 ξ then g.parOffF 0 ξ else if g.TopC 1 ξ then g.parOffF 1 ξ else 0

/-- Active sites: in some closure. -/
def Act (ξ : Ph) : Prop := g.TopC 0 ξ ∨ g.TopC 1 ξ

/-- Interior sites: in the strip of their top closure. -/
def Interior (ξ : Ph) : Prop := (g.TopC 0 ξ ∧ g.inS 0 ξ) ∨ (g.TopC 1 ξ ∧ g.inS 1 ξ)

open Classical in
/-- The scale `G`: `|h|` at interior sites, `|h(π)|/2` at collar sites. -/
def Gp (ξ : Ph) : ℝ := if g.Interior ξ then |g.hv ξ| else |g.hv (ξ + g.nu (g.parOff ξ))| / 2

/-- The two sites have the same top strip. -/
def SameTop (ξ ξ' : Ph) : Prop := ∃ f, g.TopS f ξ ∧ g.TopS f ξ' ∧ g.prio f ξ = g.prio f ξ'

open Classical in
/-- The base conductances: `η` between sites of the same top strip with the same sign, `1`
otherwise. -/
def c0p (ξ ξ' : Ph) : ℝ := if g.SameTop ξ ξ' ∧ 0 < g.hv ξ * g.hv ξ' then g.η else 1

lemma parOff_of_TopC {ξ : Ph} {f : Fin 2} (h : g.TopC f ξ) : g.parOff ξ = g.parOffF f ξ := by
  unfold parOff
  rcases fin2_cases f with rfl | rfl
  · rw [if_pos h]
  · have : ¬ g.TopC 0 ξ := fun h0 => not_TopC_both ξ ⟨h0, h⟩
    rw [if_neg this, if_pos h]

lemma Interior_iff {ξ : Ph} {f : Fin 2} (h : g.TopC f ξ) : g.Interior ξ ↔ g.inS f ξ := by
  unfold Interior
  rcases fin2_cases f with rfl | rfl
  · have : ¬ g.TopC 1 ξ := fun h1 => not_TopC_both ξ ⟨h, h1⟩
    simp only [h, this, true_and, false_and, or_false]
  · have : ¬ g.TopC 0 ξ := fun h0 => not_TopC_both ξ ⟨h0, h⟩
    simp only [h, this, true_and, false_and, false_or]

lemma SameTop_comm (ξ ξ' : Ph) : g.SameTop ξ ξ' ↔ g.SameTop ξ' ξ := by
  unfold SameTop
  constructor <;> rintro ⟨f, h1, h2, h3⟩ <;> exact ⟨f, h2, h1, h3.symm⟩

lemma c0p_comm (ξ ξ' : Ph) : g.c0p ξ ξ' = g.c0p ξ' ξ := by
  unfold c0p
  rw [SameTop_comm, mul_comm]

/-! ### Exponents and amplitudes -/

/-- The lowest exponent on a slab of priority `q`. -/
def lo (q : ℕ) : ℤ := g.amp q - g.Klo

/-- The highest exponent on a slab of priority `q`. -/
def hi (q : ℕ) : ℤ := g.amp q + g.Lhi * 2 ^ q

/-- The exponent of the model value. -/
def ex (f : Fin 2) (ξ : Ph) : ℤ := g.amp (g.prio f ξ) + (g.sd f).L (g.Ymod f ξ)

lemma Hyp.K_nonneg (_hg : g.Hyp) (f : Fin 2) : 0 ≤ (g.sd f).K := by
  have h := (g.sd f).hlin 0 (by rw [dot_zero]) (by rw [dot_zero]; exact g.W_pos f)
  exact le_trans (abs_nonneg _) h

lemma Hyp.Klo_nonneg (hg : g.Hyp) : 0 ≤ g.Klo := by
  have h1 := hg.klo 0
  have h2 := hg.K_nonneg 0
  have h3 := (g.sd 0).hlam
  have h4 := g.DD_pos 0
  nlinarith

lemma Hyp.Lhi_nonneg (hg : g.Hyp) : 0 ≤ g.Lhi := by
  have h1 := hg.lhi 0
  have h2 := hg.K_nonneg 0
  have h3 := (g.sd 0).hlam
  linarith

lemma Ymod_strip (f : Fin 2) {ξ : Ph} (hs : g.inS f ξ) :
    0 ≤ dot (g.nn f) (g.Ymod f ξ) ∧ dot (g.nn f) (g.Ymod f ξ) < (g.sd f).W := by
  unfold Ymod; rw [dot_Ypt]; exact hs

/-- The bounds on the exponent `L` at a model point of a top strip. -/
lemma Hyp.L_bounds (hg : g.Hyp) {ξ : Ph} (hξ : PhGood ξ) {f : Fin 2} (hts : g.TopS f ξ) :
    -g.Klo ≤ (g.sd f).L (g.Ymod f ξ) ∧
      (g.sd f).L (g.Ymod f ξ) ≤ g.Lhi * 2 ^ g.prio f ξ := by
  have hrho : g.W (f + 1) ≤ g.rho f ξ := by
    have h := g.cut_strip hξ f (g.H_nonneg hg.symm _) (hg.hN _)
    have h' : ¬ (g.inS (f + 1) ξ ∧ g.prio f ξ < g.prio (f + 1) ξ) := by
      rintro ⟨h1, h2⟩; have := hts.2 h1; omega
    rw [h] at h'; exact not_lt.1 h'
  have hr2 := g.rho_lt f ξ
  have hy1 := g.dot_Ypt'_le f (g.pos f ξ) (g.rho f ξ)
  have hy2 := g.lt_dot_Ypt' f (g.pos f ξ) (g.rho f ξ)
  have hlin := (g.sd f).hlin (g.Ymod f ξ) (g.Ymod_strip f hts.1).1 (g.Ymod_strip f hts.1).2
  rw [abs_le] at hlin
  have hk := (g.sd f).hk
  have hD := g.DD_pos f
  have hlam := (g.sd f).hlam
  have hK := hg.K_nonneg f
  have hW := g.W_pos (f + 1)
  have hkl := hg.klo f
  have hlh := hg.lhi f
  have hmq : (2 : ℤ) ^ (g.lev f ξ + f.val) ≤ 2 ^ g.prio f ξ := by
    apply two_pow_le; unfold prio; omega
  have hp : (1 : ℤ) ≤ 2 ^ g.prio f ξ := one_le_pow₀ (by norm_num)
  set L := (g.sd f).L (g.Ymod f ξ) with hL
  set y := dot (g.nn (f + 1)) (g.Ymod f ξ) with hy
  have hDD : dot (g.nn (f + 1)) (g.sd f).τ = g.DD f := rfl
  rw [hDD] at hlin
  have hkD : 1 ≤ (g.sd f).k * g.DD f := by nlinarith
  unfold Ymod at hy
  rw [← hy] at hy1 hy2
  constructor
  · -- `kD L ≥ λ y − K ≥ −λD − K`
    have h1 : -((g.sd f).lam * g.DD f) - (g.sd f).K ≤ (g.sd f).k * g.DD f * L := by
      have : (g.sd f).lam * (g.rho f ξ - g.DD f) ≤ (g.sd f).lam * y :=
        mul_le_mul_of_nonneg_left (by linarith) hlam
      nlinarith
    by_contra hcon
    have hcon' := not_le.1 hcon
    have hK0 : 0 ≤ g.Klo := by nlinarith
    have : ((g.sd f).k * g.DD f - 1) * L ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    linarith
  · have h1 : (g.sd f).k * g.DD f * L ≤ (g.sd f).lam * 2 ^ g.prio f ξ + (g.sd f).K := by
      have : (g.sd f).lam * y ≤ (g.sd f).lam * 2 ^ g.prio f ξ :=
        mul_le_mul_of_nonneg_left (by linarith) hlam
      linarith
    have h2 : (g.sd f).lam * 2 ^ g.prio f ξ + (g.sd f).K ≤ g.Lhi * 2 ^ g.prio f ξ := by nlinarith
    by_cases hL0 : 0 ≤ L
    · have : L ≤ (g.sd f).k * g.DD f * L := by nlinarith
      linarith
    · have := hg.Lhi_nonneg; nlinarith

lemma Hyp.ex_bounds (hg : g.Hyp) {ξ : Ph} (hξ : PhGood ξ) {f : Fin 2} (hts : g.TopS f ξ) :
    g.lo (g.prio f ξ) ≤ g.ex f ξ ∧ g.ex f ξ ≤ g.hi (g.prio f ξ) := by
  obtain ⟨h1, h2⟩ := hg.L_bounds hξ hts
  unfold lo hi ex; constructor <;> linarith

/-- The amplitude gap: everything of priority `q' < q` is `B^M` below priority `q`. -/
lemma Hyp.gap (hg : g.Hyp) {q' q : ℕ} (h : q' < q) : g.hi q' + g.M ≤ g.lo q := by
  unfold hi lo amp
  have h2 : (2 : ℤ) * 2 ^ q' ≤ 2 ^ q := by
    rw [← pow_succ']; exact two_pow_le h
  have h1 : (1 : ℤ) ≤ 2 ^ q' := one_le_pow₀ (by norm_num)
  have hE := hg.hE
  have hK := hg.Klo_nonneg
  have hL := hg.Lhi_nonneg
  have hM := hg.hM
  have hE0 : 0 ≤ g.E := by linarith
  nlinarith

lemma Hyp.lo_pos (hg : g.Hyp) (q : ℕ) : 1 ≤ g.lo q := by
  unfold lo amp
  have h1 : (1 : ℤ) ≤ 2 ^ q := one_le_pow₀ (by norm_num)
  have hE := hg.hE
  have hK := hg.Klo_nonneg
  have hL := hg.Lhi_nonneg
  have hM := hg.hM
  nlinarith

lemma Hyp.B_real (hg : g.Hyp) : (4 : ℝ) ≤ g.B := by exact_mod_cast hg.hB

lemma Hyp.B_pos (hg : g.Hyp) : (0 : ℝ) < g.B := by have := hg.B_real; linarith

lemma Hyp.B_one (hg : g.Hyp) : (1 : ℝ) ≤ g.B := by have := hg.B_real; linarith

lemma s_abs (f : Fin 2) (y : Pt 2) : |((g.sd f).s y : ℝ)| = 1 := by
  rcases (g.sd f).hs y with h | h <;> rw [h] <;> norm_num

lemma Hyp.model_abs (hg : g.Hyp) (f : Fin 2) (ξ : Ph) :
    |g.model f ξ| = (g.B : ℝ) ^ g.ex f ξ := by
  unfold model ex
  rw [abs_mul, s_abs, one_mul, abs_of_pos (zpow_pos hg.B_pos _)]

/-! ### The parent -/

lemma v₂_dot (f : Fin 2) :
    dot (g.nn f) ((g.sd f).v₁ + (g.sd f).k • (g.sd f).τ) = g.H f := by
  rw [dot_add, dot_smul, (g.sd f).hτ, mul_zero, add_zero]; rfl

lemma eps_cases (f : Fin 2) (ξ : Ph) : g.eps f ξ = 1 ∨ g.eps f ξ = -1 := by
  unfold eps; split_ifs <;> simp

lemma Hyp.smul_eps_mem (hg : g.Hyp) (f : Fin 2) (ξ : Ph) {v : Pt 2} (hv : v ∈ T) :
    g.eps f ξ • v ∈ T := by
  rcases g.eps_cases f ξ with h | h <;> rw [h]
  · rw [one_smul]; exact hv
  · rw [neg_smul, one_smul]; exact hg.symm v hv

lemma Hyp.ex1_mem (hg : g.Hyp) (f : Fin 2) (ξ : Ph) : g.ex1 f ξ ∈ T :=
  hg.smul_eps_mem f ξ (g.sd f).hv₁

lemma Hyp.ex2_mem (hg : g.Hyp) (f : Fin 2) (ξ : Ph) : g.ex2 f ξ ∈ T :=
  hg.smul_eps_mem f ξ (g.sd f).hv₂

lemma ex1_dot (f : Fin 2) (ξ : Ph) : dot (g.nn f) (g.ex1 f ξ) = g.eps f ξ * g.H f := by
  unfold ex1; rw [dot_smul]; rfl

lemma ex2_dot (f : Fin 2) (ξ : Ph) : dot (g.nn f) (g.ex2 f ξ) = g.eps f ξ * g.H f := by
  unfold ex2; rw [dot_smul, v₂_dot]

/-- At a collar site the extreme neighbours are in the strip. -/
lemma Hyp.ex_in (hg : g.Hyp) {ξ : Ph} {f : Fin 2} (hc : g.inC f ξ) (hs : ¬ g.inS f ξ) :
    0 ≤ g.pos f ξ + g.eps f ξ * g.H f ∧ g.pos f ξ + g.eps f ξ * g.H f < g.W f := by
  have hge := g.pos_ge f ξ
  have hW := (g.sd f).hW
  have hH := g.H_nonneg hg.symm f
  unfold inC at hc; unfold inS at hs
  unfold eps
  split_ifs with h
  · constructor <;> unfold H at * <;> unfold W at * <;> linarith
  · push Not at h
    have : g.pos f ξ < 0 := by
      by_contra h'; exact hs ⟨not_lt.1 h', h⟩
    constructor <;> unfold H at * <;> unfold W at * <;> linarith

/-- The parent of an active site is a neighbour in the strip of its top closure. -/
lemma Hyp.par_strip (hg : g.Hyp) {ξ : Ph} {f : Fin 2} (htc : g.TopC f ξ) :
    g.parOff ξ ∈ T ∧ 0 ≤ g.pos f ξ + dot (g.nn f) (g.parOff ξ) ∧
      g.pos f ξ + dot (g.nn f) (g.parOff ξ) < g.W f := by
  rw [g.parOff_of_TopC htc]
  unfold parOffF
  split_ifs with hs h
  · have hY := g.Ymod_strip f hs
    obtain ⟨h1, h2, h3, -, -⟩ := (g.sd f).hpar _ hY.1 hY.2
    have e : dot (g.nn f) (g.Ymod f ξ) = g.pos f ξ := by unfold Ymod; rw [dot_Ypt]
    have hW' : (g.sd f).W = g.W f := rfl
    refine ⟨h1, ?_, ?_⟩
    · rw [dot_sub, e]; linarith
    · rw [dot_sub, e]; linarith
  · exact ⟨hg.ex2_mem f ξ, by rw [ex2_dot]; exact (hg.ex_in htc.1 hs).1,
      by rw [ex2_dot]; exact (hg.ex_in htc.1 hs).2⟩
  · exact ⟨hg.ex1_mem f ξ, by rw [ex1_dot]; exact (hg.ex_in htc.1 hs).1,
      by rw [ex1_dot]; exact (hg.ex_in htc.1 hs).2⟩

/-- The model point of the parent of an interior site is the model parent. -/
lemma Hyp.par_interior (hg : g.Hyp) {ξ : Ph} (hξ : PhGood ξ) {f : Fin 2} (htc : g.TopC f ξ)
    (hs : g.inS f ξ) :
    g.TopS f (ξ + g.nu (g.parOff ξ)) ∧ g.prio f (ξ + g.nu (g.parOff ξ)) = g.prio f ξ ∧
      g.Ymod f (ξ + g.nu (g.parOff ξ)) = (g.sd f).par (g.Ymod f ξ) ∧
      g.hv (ξ + g.nu (g.parOff ξ)) = g.model f (ξ + g.nu (g.parOff ξ)) := by
  obtain ⟨hm, h1, h2⟩ := hg.par_strip htc
  obtain ⟨a, b, c, d⟩ := hg.nb_in hξ f htc hm ⟨h1, h2⟩
  refine ⟨a, b, ?_, d⟩
  rw [c, g.parOff_of_TopC htc]
  unfold parOffF; rw [if_pos hs]; abel

lemma Hyp.TopC_parent (hg : g.Hyp) {ξ : Ph} {f : Fin 2} (hts : g.TopS f ξ) :
    g.TopC f ξ ∨ (g.TopC (f + 1) ξ ∧ ¬ g.inS (f + 1) ξ ∧ g.prio f ξ < g.prio (f + 1) ξ) := by
  rcases g.TopC_of_inC (g.inC_of_inS hts.1 (g.H_nonneg hg.symm f)) with h | h
  · left; exact h
  · right
    have h1 := h.2 (by rw [fin2_succ_succ]; exact g.inC_of_inS hts.1 (g.H_nonneg hg.symm f))
    rw [fin2_succ_succ] at h1
    refine ⟨h, fun h' => ?_, h1⟩
    have := hts.2 h'
    omega

/-! ### Scales -/

lemma Hyp.zpow_mono (hg : g.Hyp) {a b : ℤ} (h : a ≤ b) : (g.B : ℝ) ^ a ≤ (g.B : ℝ) ^ b :=
  zpow_le_zpow_right₀ hg.B_one h

lemma Hyp.zpos (hg : g.Hyp) (a : ℤ) : (0 : ℝ) < (g.B : ℝ) ^ a := _root_.zpow_pos hg.B_pos a

lemma Hyp.zpow_add (hg : g.Hyp) (a b : ℤ) :
    (g.B : ℝ) ^ (a + b) = (g.B : ℝ) ^ a * (g.B : ℝ) ^ b := zpow_add₀ hg.B_pos.ne' a b

/-- `|L(y') − L(y)| ≤ C` for model points whose `n_{f+1}`-coordinates differ by at most
`2H_{f+1}`. -/
lemma Hyp.L_diff (hg : g.Hyp) (f : Fin 2) {y y' : Pt 2}
    (hy : 0 ≤ dot (g.nn f) y ∧ dot (g.nn f) y < (g.sd f).W)
    (hy' : 0 ≤ dot (g.nn f) y' ∧ dot (g.nn f) y' < (g.sd f).W)
    (hd : |dot (g.nn (f + 1)) y' - dot (g.nn (f + 1)) y| ≤ 2 * g.H (f + 1)) :
    |(g.sd f).L y' - (g.sd f).L y| ≤ g.C := by
  have h1 := (g.sd f).hlin y hy.1 hy.2
  have h2 := (g.sd f).hlin y' hy'.1 hy'.2
  have hk := (g.sd f).hk
  have hD := g.DD_pos f
  have hlam := (g.sd f).hlam
  have hC := hg.cC f
  have hDD : dot (g.nn (f + 1)) (g.sd f).τ = g.DD f := rfl
  rw [hDD] at h1 h2
  have hkD : 1 ≤ (g.sd f).k * g.DD f := by nlinarith
  have e : |(g.sd f).k * g.DD f * ((g.sd f).L y' - (g.sd f).L y)| ≤ g.C := by
    have : (g.sd f).k * g.DD f * ((g.sd f).L y' - (g.sd f).L y) =
        ((g.sd f).k * g.DD f * (g.sd f).L y' - (g.sd f).lam * dot (g.nn (f + 1)) y') -
        ((g.sd f).k * g.DD f * (g.sd f).L y - (g.sd f).lam * dot (g.nn (f + 1)) y) +
        (g.sd f).lam * (dot (g.nn (f + 1)) y' - dot (g.nn (f + 1)) y) := by ring
    rw [this]
    calc _ ≤ |(g.sd f).k * g.DD f * (g.sd f).L y' - (g.sd f).lam * dot (g.nn (f + 1)) y'| +
          |(g.sd f).k * g.DD f * (g.sd f).L y - (g.sd f).lam * dot (g.nn (f + 1)) y| +
          |(g.sd f).lam * (dot (g.nn (f + 1)) y' - dot (g.nn (f + 1)) y)| := by
            refine le_trans (abs_add_le _ _) ?_
            gcongr
            exact abs_sub _ _
      _ ≤ (g.sd f).K + (g.sd f).K + (g.sd f).lam * (2 * g.H (f + 1)) := by
            rw [abs_mul, abs_of_nonneg hlam]
            gcongr
      _ ≤ g.C := by linarith
  rw [abs_mul, abs_of_pos (by linarith : (0 : ℤ) < (g.sd f).k * g.DD f)] at e
  have := abs_nonneg ((g.sd f).L y' - (g.sd f).L y)
  nlinarith

/-- Two strip neighbours of a site of a top closure of family `f` have exponents within `C`. -/
lemma Hyp.ex_nb_diff (hg : g.Hyp) {ξ : Ph} (hξ : PhGood ξ) {f : Fin 2} (htc : g.TopC f ξ)
    {v v' : Pt 2} (hv : v ∈ T) (hv' : v' ∈ T)
    (hin : 0 ≤ g.pos f ξ + dot (g.nn f) v ∧ g.pos f ξ + dot (g.nn f) v < g.W f)
    (hin' : 0 ≤ g.pos f ξ + dot (g.nn f) v' ∧ g.pos f ξ + dot (g.nn f) v' < g.W f) :
    |g.ex f (ξ + g.nu v') - g.ex f (ξ + g.nu v)| ≤ g.C := by
  obtain ⟨-, hp, hY, -⟩ := hg.nb_in hξ f htc hv hin
  obtain ⟨-, hp', hY', -⟩ := hg.nb_in hξ f htc hv' hin'
  unfold ex
  rw [hp, hp', hY, hY', add_sub_add_left_eq_sub]
  have e : dot (g.nn f) (g.Ymod f ξ) = g.pos f ξ := by unfold Ymod; rw [dot_Ypt]
  apply hg.L_diff f
  · rw [dot_add, e]; exact hin
  · rw [dot_add, e]; exact hin'
  · rw [dot_add, dot_add]
    have := g.step_le (f := f + 1) hv
    have := g.step_le (f := f + 1) hv'
    have := g.step_ge hg.symm (f := f + 1) hv
    have := g.step_ge hg.symm (f := f + 1) hv'
    rw [abs_le]; constructor <;> linarith

/-- A value of priority below `q` is at most `B^{lo q − M}`. -/
lemma Hyp.abs_low (hg : g.Hyp) {ξ' : Ph} (hξ' : PhGood ξ') {f' : Fin 2} {q : ℕ}
    (h : g.hv ξ' = 0 ∨ (g.TopS f' ξ' ∧ g.prio f' ξ' < q ∧ g.hv ξ' = g.model f' ξ')) :
    |g.hv ξ'| ≤ (g.B : ℝ) ^ (g.lo q - g.M) := by
  rcases h with h | ⟨hts, hq, h⟩
  · rw [h, abs_zero]; exact (hg.zpos _).le
  · rw [h, hg.model_abs]
    apply hg.zpow_mono
    have := (hg.ex_bounds hξ' hts).2
    have := hg.gap hq
    linarith

/-- At an interior site `h` is the model value. -/
lemma Hyp.hv_int (hg : g.Hyp) {ξ : Ph} {f : Fin 2} (htc : g.TopC f ξ) (hs : g.inS f ξ) :
    g.hv ξ = g.model f ξ ∧ |g.hv ξ| = (g.B : ℝ) ^ g.ex f ξ := by
  have h := hv_of_TopS (hg.TopS_of_TopC htc hs)
  exact ⟨h, by rw [h, hg.model_abs]⟩

/-- At a collar site `|h| ≤ B^{lo q − M}`. -/
lemma Hyp.hv_col (hg : g.Hyp) {ξ : Ph} (hξ : PhGood ξ) {f : Fin 2} (htc : g.TopC f ξ)
    (hs : ¬ g.inS f ξ) : |g.hv ξ| ≤ (g.B : ℝ) ^ (g.lo (g.prio f ξ) - g.M) := by
  rcases hg.hv_collar htc hs with h | ⟨a, b, c⟩
  · exact hg.abs_low hξ (f' := f) (Or.inl h)
  · exact hg.abs_low hξ (Or.inr ⟨a, b, c⟩)

/-- The value at the parent, in the top strip: `|h(π(x))| = B^{ex}` with `ex ≥ lo q`. -/
lemma Hyp.hv_par (hg : g.Hyp) {ξ : Ph} (hξ : PhGood ξ) {f : Fin 2} (htc : g.TopC f ξ) :
    g.TopS f (ξ + g.nu (g.parOff ξ)) ∧ g.prio f (ξ + g.nu (g.parOff ξ)) = g.prio f ξ ∧
      |g.hv (ξ + g.nu (g.parOff ξ))| = (g.B : ℝ) ^ g.ex f (ξ + g.nu (g.parOff ξ)) ∧
      g.lo (g.prio f ξ) ≤ g.ex f (ξ + g.nu (g.parOff ξ)) ∧
      g.ex f (ξ + g.nu (g.parOff ξ)) ≤ g.hi (g.prio f ξ) := by
  obtain ⟨hm, h1, h2⟩ := hg.par_strip htc
  obtain ⟨a, b, -, d⟩ := hg.nb_in hξ f htc hm ⟨h1, h2⟩
  have hb := hg.ex_bounds (g.phGood_add hξ _) a
  rw [b] at hb
  exact ⟨a, b, by rw [d, hg.model_abs], hb.1, hb.2⟩

/-- Growth along the parent at an interior site: `ex(π(x)) ∈ [ex(x) + 1, ex(x) + C]`, with the same
sign. -/
lemma Hyp.ex_par_int (hg : g.Hyp) {ξ : Ph} (hξ : PhGood ξ) {f : Fin 2} (htc : g.TopC f ξ)
    (hs : g.inS f ξ) :
    g.ex f ξ + 1 ≤ g.ex f (ξ + g.nu (g.parOff ξ)) ∧
      g.ex f (ξ + g.nu (g.parOff ξ)) ≤ g.ex f ξ + g.C ∧
      (g.sd f).s (g.Ymod f (ξ + g.nu (g.parOff ξ))) = (g.sd f).s (g.Ymod f ξ) := by
  obtain ⟨-, hp, hY, -⟩ := hg.par_interior hξ htc hs
  have hYs := g.Ymod_strip f hs
  obtain ⟨hm, -, -, hsgn, hL⟩ := (g.sd f).hpar _ hYs.1 hYs.2
  obtain ⟨hm', h1, h2⟩ := hg.par_strip htc
  unfold ex
  rw [hp, hY]
  refine ⟨by linarith, ?_, hsgn⟩
  -- the parent step is a step of `T`
  have e : dot (g.nn f) (g.Ymod f ξ) = g.pos f ξ := by unfold Ymod; rw [dot_Ypt]
  have hpY := (g.sd f).hpar _ hYs.1 hYs.2
  have hd := hg.L_diff f hYs ⟨hpY.2.1, hpY.2.2.1⟩ (by
    rw [← dot_sub]
    have := g.step_le (f := f + 1) hm
    have := g.step_ge hg.symm (f := f + 1) hm
    have := g.H_nonneg hg.symm (f + 1)
    rw [abs_le]; constructor <;> linarith)
  rw [abs_le] at hd
  linarith

/-! ### The hypotheses of the correction -/

lemma Hyp.BM (hg : g.Hyp) : (16 : ℝ) ≤ (g.B : ℝ) ^ g.M := by
  have h1 : (g.B : ℝ) ^ (2 : ℤ) ≤ (g.B : ℝ) ^ g.M := hg.zpow_mono hg.hM
  have h2 : (16 : ℝ) ≤ (g.B : ℝ) ^ (2 : ℤ) := by
    rw [zpow_two]; have := hg.B_real; nlinarith
  linarith

lemma Hyp.zpow_sub_M (hg : g.Hyp) (a : ℤ) :
    (g.B : ℝ) ^ (a - g.M) * (g.B : ℝ) ^ g.M = (g.B : ℝ) ^ a := by
  rw [← hg.zpow_add, sub_add_cancel]

lemma Hyp.lo_ge (hg : g.Hyp) (q : ℕ) : (4 : ℝ) ≤ (g.B : ℝ) ^ g.lo q := by
  have h1 : (g.B : ℝ) ^ (1 : ℤ) ≤ (g.B : ℝ) ^ g.lo q := hg.zpow_mono (hg.lo_pos q)
  rw [zpow_one] at h1
  linarith [hg.B_real]

lemma Hyp.act_of_inC (_hg : g.Hyp) {ξ : Ph} {f : Fin 2} (hc : g.inC f ξ) : g.Act ξ := by
  rcases g.TopC_of_inC hc with h | h <;> rcases fin2_cases f with rfl | rfl
  · exact Or.inl h
  · exact Or.inr h
  · exact Or.inr h
  · exact Or.inl h

lemma Act_cases {ξ : Ph} (h : g.Act ξ) : ∃ f, g.TopC f ξ := by
  rcases h with h | h
  · exact ⟨0, h⟩
  · exact ⟨1, h⟩

lemma Hyp.par_act (hg : g.Hyp) {ξ : Ph} (hξ : PhGood ξ) (hact : g.Act ξ) :
    g.Act (ξ + g.nu (g.parOff ξ)) := by
  obtain ⟨f, htc⟩ := Act_cases hact
  obtain ⟨a, -⟩ := hg.hv_par hξ htc
  exact hg.act_of_inC (g.inC_of_inS a.1 (g.H_nonneg hg.symm f))

lemma Hyp.par_lt (hg : g.Hyp) {ξ : Ph} (hξ : PhGood ξ) (hact : g.Act ξ) :
    |g.hv ξ| < |g.hv (ξ + g.nu (g.parOff ξ))| := by
  obtain ⟨f, htc⟩ := Act_cases hact
  by_cases hs : g.inS f ξ
  · rw [(hg.hv_int htc hs).2, (hg.par_interior hξ htc hs).2.2.2, hg.model_abs]
    have := (hg.ex_par_int hξ htc hs).1
    have h1 : (g.B : ℝ) ^ (g.ex f ξ + 1) ≤ (g.B : ℝ) ^ g.ex f (ξ + g.nu (g.parOff ξ)) :=
      hg.zpow_mono this
    rw [hg.zpow_add, zpow_one] at h1
    have := hg.zpos (g.ex f ξ)
    have := hg.B_real
    nlinarith
  · have h1 := hg.hv_col hξ htc hs
    obtain ⟨-, -, h2, h3, -⟩ := hg.hv_par hξ htc
    rw [h2]
    have h4 : (g.B : ℝ) ^ g.lo (g.prio f ξ) ≤ (g.B : ℝ) ^ g.ex f (ξ + g.nu (g.parOff ξ)) :=
      hg.zpow_mono h3
    have h5 := hg.zpow_sub_M (g.lo (g.prio f ξ))
    have := hg.BM
    have := hg.zpos (g.lo (g.prio f ξ) - g.M)
    nlinarith

lemma Hyp.par_ne (hg : g.Hyp) {ξ : Ph} (hξ : PhGood ξ) (hact : g.Act ξ) :
    g.hv (ξ + g.nu (g.parOff ξ)) ≠ g.hv ξ := by
  intro h
  have := hg.par_lt hξ hact
  rw [h] at this
  exact lt_irrefl _ this

lemma Hyp.Gp_int (_hg : g.Hyp) {ξ : Ph} {f : Fin 2} (htc : g.TopC f ξ) (hs : g.inS f ξ) :
    g.Gp ξ = |g.hv ξ| := by
  unfold Gp; rw [if_pos ((g.Interior_iff htc).2 hs)]

lemma Hyp.Gp_col (_hg : g.Hyp) {ξ : Ph} {f : Fin 2} (htc : g.TopC f ξ) (hs : ¬ g.inS f ξ) :
    g.Gp ξ = |g.hv (ξ + g.nu (g.parOff ξ))| / 2 := by
  unfold Gp; rw [if_neg (fun h => hs ((g.Interior_iff htc).1 h))]

lemma Hyp.G_one (hg : g.Hyp) {ξ : Ph} (hξ : PhGood ξ) (hact : g.Act ξ) : 1 ≤ g.Gp ξ := by
  obtain ⟨f, htc⟩ := Act_cases hact
  by_cases hs : g.inS f ξ
  · rw [hg.Gp_int htc hs, (hg.hv_int htc hs).2]
    have := (hg.ex_bounds hξ (hg.TopS_of_TopC htc hs)).1
    have := hg.zpow_mono this
    have := hg.lo_ge (g.prio f ξ)
    linarith
  · rw [hg.Gp_col htc hs]
    obtain ⟨-, -, h2, h3, -⟩ := hg.hv_par hξ htc
    rw [h2]
    have := hg.zpow_mono h3
    have := hg.lo_ge (g.prio f ξ)
    linarith

lemma Hyp.G_two (hg : g.Hyp) {ξ : Ph} (hξ : PhGood ξ) (hact : g.Act ξ) :
    2 * g.Gp ξ ≤ g.Gp (ξ + g.nu (g.parOff ξ)) := by
  obtain ⟨f, htc⟩ := Act_cases hact
  have hpg : PhGood (ξ + g.nu (g.parOff ξ)) := g.phGood_add hξ _
  obtain ⟨hts, hpr, habs, hlo, hhi⟩ := hg.hv_par hξ htc
  have hlt := hg.par_lt hξ hact
  have hint : g.inS f ξ → g.ex f ξ + 1 ≤ g.ex f (ξ + g.nu (g.parOff ξ)) := fun hs =>
    (hg.ex_par_int hξ htc hs).1
  have hGi : g.inS f ξ → g.Gp ξ = |g.hv ξ| := fun hs => hg.Gp_int htc hs
  have hGc : ¬ g.inS f ξ → g.Gp ξ = |g.hv (ξ + g.nu (g.parOff ξ))| / 2 := fun hs =>
    hg.Gp_col htc hs
  have hvi : g.inS f ξ → |g.hv ξ| = (g.B : ℝ) ^ g.ex f ξ := fun hs => (hg.hv_int htc hs).2
  generalize ξ + g.nu (g.parOff ξ) = p at *
  -- `2 G(x) ≤ |h(p)|`
  have hx : 2 * g.Gp ξ ≤ |g.hv p| := by
    by_cases hs : g.inS f ξ
    · rw [hGi hs, hvi hs, habs]
      have h3 : (g.B : ℝ) ^ (g.ex f ξ + 1) ≤ (g.B : ℝ) ^ g.ex f p := hg.zpow_mono (hint hs)
      rw [hg.zpow_add, zpow_one] at h3
      have := hg.zpos (g.ex f ξ)
      have := hg.B_real
      nlinarith
    · rw [hGc hs]; linarith
  rcases hg.TopC_parent hts with h | ⟨h, hns, hq⟩
  · rw [hg.Gp_int h hts.1]; exact hx
  · rw [hg.Gp_col h hns]
    obtain ⟨-, -, h2, h3, -⟩ := hg.hv_par hpg h
    rw [h2]
    have hgap := hg.gap (q' := g.prio f p) (q := g.prio (f + 1) p) hq
    have h4 : (g.B : ℝ) ^ g.ex f p ≤ (g.B : ℝ) ^ (g.lo (g.prio (f + 1) p) - g.M) :=
      hg.zpow_mono (by rw [hpr] at hgap; linarith)
    have h5 : (g.B : ℝ) ^ g.lo (g.prio (f + 1) p) ≤
        (g.B : ℝ) ^ g.ex (f + 1) (p + g.nu (g.parOff p)) := hg.zpow_mono h3
    have h6 := hg.zpow_sub_M (g.lo (g.prio (f + 1) p))
    have := hg.BM
    have := hg.zpos (g.lo (g.prio (f + 1) p) - g.M)
    rw [habs] at hx
    nlinarith

lemma Hyp.inact (hg : g.Hyp) {ξ : Ph} (hact : ¬ g.Act ξ) {v : Pt 2} (hv : v ∈ T) :
    g.hv (ξ + g.nu v) = g.hv ξ := by
  have hc : ∀ f, ¬ g.inC f ξ := fun f hc => hact (hg.act_of_inC hc)
  have hs : ∀ f, ¬ g.inS f ξ := fun f h => hc f (g.inC_of_inS h (g.H_nonneg hg.symm f))
  have hs' : ∀ f, ¬ g.inS f (ξ + g.nu v) := fun f h => hc f (hg.clos_of_nb f hv h).2.2
  rw [hv_of_not (hs 0) (hs 1), hv_of_not (hs' 0) (hs' 1)]

/-! ### Sites -/

/-- The phase of the site `x`. -/
def ph (U : Ph) (x : Pt 2) : Ph := U + g.nu x

lemma ph_add (U : Ph) (x v : Pt 2) : g.ph U (x + v) = g.ph U x + g.nu v := by
  unfold ph; rw [g.nu_add, add_assoc]

/-- `h(x)`. -/
def hU (U : Ph) (x : Pt 2) : ℝ := g.hv (g.ph U x)

/-- `x` is active. -/
def actU (U : Ph) (x : Pt 2) : Prop := g.Act (g.ph U x)

/-- The parent of `x`. -/
def parU (U : Ph) (x : Pt 2) : Pt 2 := x + g.parOff (g.ph U x)

/-- The base conductance of `{x, y}`. -/
def c0U (U : Ph) (x y : Pt 2) : ℝ := g.c0p (g.ph U x) (g.ph U y)

/-- The scale at `x`. -/
def GU (U : Ph) (x : Pt 2) : ℝ := g.Gp (g.ph U x)

/-- The corrected conductances. -/
def condU (U : Ph) : Pt 2 → Pt 2 → ℝ :=
  cCorr T (g.actU U) (g.parU U) (g.hU U) (g.c0U U) (g.GU U)

lemma ph_par (U : Ph) (x : Pt 2) : g.ph U (g.parU U x) = g.ph U x + g.nu (g.parOff (g.ph U x)) :=
  g.ph_add U x _

/-- **The glued configuration satisfies the hypotheses of the correction.** -/
theorem Hyp.corrHyp (hg : g.Hyp) {U : Ph} (hUg : PhGood U) :
    CorrHyp T (g.actU U) (g.parU U) (g.hU U) (g.c0U U) (g.GU U) where
  symm := hg.symm
  par_mem x hx := by
    obtain ⟨f, htc⟩ := Act_cases hx
    unfold parU; rw [add_sub_cancel_left]; exact (hg.par_strip htc).1
  par_act x hx := by
    unfold actU; rw [ph_par]; exact hg.par_act (g.phGood_add hUg x) hx
  par_ne x hx := by
    unfold hU; rw [ph_par]; exact hg.par_ne (g.phGood_add hUg x) hx
  G_one x hx := hg.G_one (g.phGood_add hUg x) hx
  G_two x hx := by
    unfold GU; rw [ph_par]; exact hg.G_two (g.phGood_add hUg x) hx
  inact x hx v hv := by
    unfold hU; rw [ph_add]; exact hg.inact hx hv
  c0_symm x y := g.c0p_comm _ _

end GlueData

end StationaryHarmonic.Lattice.NonplanarAux
