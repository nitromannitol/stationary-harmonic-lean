import StationaryHarmonic.Lattice.Nonplanar.Basic

/-!
# Formalization, second extension: residues of 2-adic integers

Helpers for the 2-adic gluing: the least nonnegative
residue `[a]_{2^n} ∈ [0, 2^n)` of `a ∈ ℤ_[2]` as an integer (`res`), its behaviour under adding an
integer, and `n ≤ ν₂(a − k) ↔ [a]_{2^n} = k mod 2^n` for `a − k ≠ 0`.
-/

noncomputable section

namespace StationaryHarmonic.Lattice.NonplanarAux

/-- The residue `[a]_{2^n} ∈ [0, 2^n)` of a `2`-adic integer, as an integer. -/
def res (n : ℕ) (a : ℤ_[2]) : ℤ := ((PadicInt.toZModPow n a).val : ℤ)

lemma res_nonneg (n : ℕ) (a : ℤ_[2]) : 0 ≤ res n a := Int.natCast_nonneg _

lemma res_lt (n : ℕ) (a : ℤ_[2]) : res n a < 2 ^ n := by
  unfold res
  have := ZMod.val_lt (PadicInt.toZModPow n a)
  exact_mod_cast this

lemma two_pow_pos' (n : ℕ) : (0 : ℤ) < 2 ^ n := pow_pos (by norm_num) n

lemma toZModPow_eq_res (n : ℕ) (a : ℤ_[2]) :
    PadicInt.toZModPow n a = ((res n a : ℤ) : ZMod (2 ^ n)) := by
  unfold res
  rw [Int.cast_natCast, ZMod.natCast_zmod_val]

lemma two_pow_cast (n : ℕ) : (((2 ^ n : ℕ) : ℤ)) = (2 : ℤ) ^ n := by push_cast; ring

lemma res_eq_iff (n : ℕ) (a : ℤ_[2]) (k : ℤ) :
    res n a = k % 2 ^ n ↔ PadicInt.toZModPow n a = ((k : ℤ) : ZMod (2 ^ n)) := by
  rw [toZModPow_eq_res]
  constructor
  · intro h
    rw [h, ← two_pow_cast, ZMod.intCast_mod]
  · intro h
    have h1 := congrArg (fun z : ZMod (2 ^ n) => (z.val : ℤ)) h
    rw [ZMod.val_intCast, ZMod.val_intCast, two_pow_cast] at h1
    rw [← h1, Int.emod_eq_of_lt (res_nonneg n a) (res_lt n a)]

lemma res_add_int (n : ℕ) (a : ℤ_[2]) (k : ℤ) : res n (a + k) = (res n a + k) % 2 ^ n := by
  rw [res_eq_iff, map_add, map_intCast, toZModPow_eq_res, Int.cast_add]

lemma res_int (n : ℕ) (k : ℤ) : res n (k : ℤ_[2]) = k % 2 ^ n := by
  rw [res_eq_iff, map_intCast]

lemma toZModPow_sub_eq_zero_iff (n : ℕ) (a : ℤ_[2]) (k : ℤ) :
    PadicInt.toZModPow n (a - (k : ℤ_[2])) = 0 ↔ res n a = k % 2 ^ n := by
  rw [res_eq_iff, map_sub, map_intCast, sub_eq_zero]

/-- `n ≤ ν₂(a − k) ↔ [a]_{2^n} = k mod 2^n`, for `a ≠ k`. -/
lemma le_valuation_iff (n : ℕ) (a : ℤ_[2]) (k : ℤ) (h : a - (k : ℤ_[2]) ≠ 0) :
    n ≤ (a - (k : ℤ_[2])).valuation ↔ res n a = k % 2 ^ n := by
  rw [← PadicInt.mem_span_pow_iff_le_valuation _ h, ← toZModPow_sub_eq_zero_iff]
  have := PadicInt.ker_toZModPow (p := 2) n
  rw [← RingHom.mem_ker, this]

/-- A residue modulo a smaller power of two. -/
lemma res_mod_of_le {m n : ℕ} (hmn : m ≤ n) (a : ℤ_[2]) : res m a = res n a % 2 ^ m := by
  rw [res_eq_iff, ← PadicInt.cast_toZModPow m n hmn a, toZModPow_eq_res n a]
  rw [ZMod.cast_intCast (pow_dvd_pow 2 hmn)]

/-- An element of `ℤ_[2]` that is not an integer. -/
def NotInt (a : ℤ_[2]) : Prop := ∀ k : ℤ, a ≠ k

lemma NotInt.sub_ne {a : ℤ_[2]} (ha : NotInt a) (k : ℤ) : a - (k : ℤ_[2]) ≠ 0 :=
  sub_ne_zero.2 (ha k)

lemma NotInt.add_int {a : ℤ_[2]} (ha : NotInt a) (k : ℤ) : NotInt (a + (k : ℤ_[2])) := by
  intro j hj
  apply ha (j - k)
  rw [Int.cast_sub, ← hj]
  ring

end StationaryHarmonic.Lattice.NonplanarAux
