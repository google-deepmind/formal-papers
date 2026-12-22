module

public import PaperLib.NumericalAnalysis.FloatingPoint.IEEEFormat

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bit-Level IEEE-754 Unsigned Integer Encoding, Field Extraction, and Exponent Arithmetic

Bit-level unsigned integer packing (`ieee754Bits`), field extraction (`ieee754SignBit`,
`ieee754ExpField`, `ieee754FracField`, `ieee754MaskExp`), real-value decoding (`ieee754Value`),
finite-float realization (`exists_ieee754Bits_of_isFiniteBinaryFloat`), and exponent-field
increment arithmetic (`ieee754MaskExp_add_mul_exp_lsb`, `ieee754MaskExp_add_exp_lsb`,
`ieee754MaskExp_add_two_pow_prec`, `ieee754Value_maskExp_add_mul_exp_lsb`,
`ieee754Value_maskExp_add_exp_lsb`, `ieee754Value_maskExp_add_two_pow_prec`) for IEEE-754 binary
interchange formats (`BinaryFormat`).

## References

* Ahmad Abdelfattah, Jack Dongarra, Massimiliano Fasi, Mantas Mikaitis, Françoise Tisseur,
  *Analysis of Floating-Point Matrix Multiplication Computed via Integer Arithmetic*,
  arXiv:2506.11277 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace FloatingPoint

/-! ### Unsigned integer bit packing and field extraction -/

section BitPacking

/-- Pack sign bit `s : Fin 2`, biased exponent field `expField`, and trailing significand
field `fracField` into an unsigned integer for exponent width `bE` and precision `p`. -/
def ieee754Bits (bE p : ℕ) (s : Fin 2) (expField fracField : ℕ) : ℕ :=
  s.val * 2 ^ (bE + (p - 1)) + expField * 2 ^ (p - 1) + fracField

theorem ieee754Bits_def (bE p : ℕ) (s : Fin 2) (expField fracField : ℕ) :
    ieee754Bits bE p s expField fracField =
      s.val * 2 ^ (bE + (p - 1)) + expField * 2 ^ (p - 1) + fracField := by rfl

/-- Extract the sign bit `bits / 2 ^ (bE + (p - 1))` from an IEEE-754 bit pattern. -/
def ieee754SignBit (bE p bits : ℕ) : ℕ := bits / 2 ^ (bE + (p - 1))

theorem ieee754SignBit_def (bE p bits : ℕ) :
    ieee754SignBit bE p bits = bits / 2 ^ (bE + (p - 1)) := by rfl

/-- Extract the `bE`-bit biased exponent field `(bits / 2 ^ (p - 1)) % 2 ^ bE`. -/
def ieee754ExpField (bE p bits : ℕ) : ℕ := (bits / 2 ^ (p - 1)) % 2 ^ bE

theorem ieee754ExpField_def (bE p bits : ℕ) :
    ieee754ExpField bE p bits = (bits / 2 ^ (p - 1)) % 2 ^ bE := by rfl

/-- Extract the `(p - 1)`-bit trailing significand field `bits % 2 ^ (p - 1)`. -/
def ieee754FracField (p bits : ℕ) : ℕ := bits % 2 ^ (p - 1)

theorem ieee754FracField_def (p bits : ℕ) :
    ieee754FracField p bits = bits % 2 ^ (p - 1) := by rfl

/-- Mask `bits` to its shifted exponent field `ieee754ExpField bE p bits * 2 ^ (p - 1)`. -/
def ieee754MaskExp (bE p bits : ℕ) : ℕ := ieee754ExpField bE p bits * 2 ^ (p - 1)

theorem ieee754MaskExp_def (bE p bits : ℕ) :
    ieee754MaskExp bE p bits = ieee754ExpField bE p bits * 2 ^ (p - 1) := by rfl

/-- The extracted exponent field always satisfies `ieee754ExpField bE p bits < 2 ^ bE`. -/
theorem ieee754ExpField_lt (bE p bits : ℕ) : ieee754ExpField bE p bits < 2 ^ bE :=
  Nat.mod_lt _ (by positivity)

/-- The extracted fraction field always satisfies `ieee754FracField p bits < 2 ^ (p - 1)`. -/
theorem ieee754FracField_lt (p bits : ℕ) : ieee754FracField p bits < 2 ^ (p - 1) :=
  Nat.mod_lt _ (by positivity)

/-- Any `(1 + bE + (p - 1))`-bit integer has extracted sign bit strictly less than `2`. -/
theorem ieee754SignBit_lt_two {bE p bits : ℕ} (hbits : bits < 2 ^ (1 + bE + (p - 1))) :
    ieee754SignBit bE p bits < 2 := by
  rw [ieee754SignBit_def, Nat.div_lt_iff_lt_mul (by positivity)]
  have hpow : 2 ^ (1 + bE + (p - 1)) = 2 * 2 ^ (bE + (p - 1)) := by
    rw [show 1 + bE + (p - 1) = 1 + (bE + (p - 1)) by ring, pow_add, pow_one]
  omega

/-- Reassembling the extracted sign, exponent, and fraction fields recovers `bits`. -/
theorem ieee754Bits_decompose {bE p bits : ℕ} (hbits : bits < 2 ^ (1 + bE + (p - 1))) :
    ieee754Bits bE p ⟨ieee754SignBit bE p bits, ieee754SignBit_lt_two hbits⟩
      (ieee754ExpField bE p bits) (ieee754FracField p bits) = bits := by
  rw [ieee754Bits_def]; dsimp only
  rw [ieee754SignBit_def, ieee754ExpField_def, ieee754FracField_def]
  have hdiv : bits / 2 ^ (bE + (p - 1)) = (bits / 2 ^ (p - 1)) / 2 ^ bE := by
    rw [Nat.div_div_eq_div_mul, mul_comm, ← pow_add]
  have hmod1 : (bits / 2 ^ (p - 1)) / 2 ^ bE * 2 ^ bE + (bits / 2 ^ (p - 1)) % 2 ^ bE =
      bits / 2 ^ (p - 1) := by rw [mul_comm]; exact Nat.div_add_mod _ _
  have hmod2 : (bits / 2 ^ (p - 1)) * 2 ^ (p - 1) + bits % 2 ^ (p - 1) = bits := by
    rw [mul_comm]; exact Nat.div_add_mod _ _
  rw [hdiv]
  calc (bits / 2 ^ (p - 1)) / 2 ^ bE * 2 ^ (bE + (p - 1)) +
        (bits / 2 ^ (p - 1)) % 2 ^ bE * 2 ^ (p - 1) + bits % 2 ^ (p - 1)
      = ((bits / 2 ^ (p - 1)) / 2 ^ bE * 2 ^ bE + (bits / 2 ^ (p - 1)) % 2 ^ bE) *
          2 ^ (p - 1) + bits % 2 ^ (p - 1) := by rw [pow_add]; ring
    _ = bits := by rw [hmod1, hmod2]

/-- Packed IEEE-754 bits fit strictly below `2 ^ (1 + bE + (p - 1))`. -/
theorem ieee754Bits_lt_two_pow {bE p : ℕ} (s : Fin 2) {expField fracField : ℕ}
    (hexp : expField < 2 ^ bE) (hfrac : fracField < 2 ^ (p - 1)) :
    ieee754Bits bE p s expField fracField < 2 ^ (1 + bE + (p - 1)) := by
  rw [ieee754Bits_def]
  have hs : s.val ≤ 1 := Nat.lt_succ_iff.mp s.isLt
  have hpow1 : 2 ^ (bE + (p - 1)) = 2 ^ bE * 2 ^ (p - 1) := pow_add 2 bE (p - 1)
  have hpow2 : 2 ^ (1 + bE + (p - 1)) = (2 ^ bE + 2 ^ bE) * 2 ^ (p - 1) := by
    rw [show 1 + bE + (p - 1) = 1 + (bE + (p - 1)) by ring, pow_add, pow_one, two_mul, hpow1,
      add_mul]
  have hmul_s : s.val * 2 ^ (bE + (p - 1)) ≤ 1 * 2 ^ (bE + (p - 1)) := Nat.mul_le_mul_right _ hs
  have hmul_e : (expField + 1) * 2 ^ (p - 1) ≤ 2 ^ bE * 2 ^ (p - 1) :=
    Nat.mul_le_mul_right _ hexp
  rw [hpow2, hpow1] at *
  linarith [show (expField + 1) * 2 ^ (p - 1) = expField * 2 ^ (p - 1) + 2 ^ (p - 1) by ring]

/-- Round-trip extraction of the fraction field from `ieee754Bits`. -/
@[simp, grind =] theorem ieee754FracField_bits (bE p : ℕ) (s : Fin 2) (expField : ℕ) {fracField : ℕ}
    (hfrac : fracField < 2 ^ (p - 1)) :
    ieee754FracField p (ieee754Bits bE p s expField fracField) = fracField := by
  rw [ieee754FracField_def, ieee754Bits_def]
  have hrew : s.val * 2 ^ (bE + (p - 1)) + expField * 2 ^ (p - 1) + fracField =
      fracField + 2 ^ (p - 1) * (s.val * 2 ^ bE + expField) := by rw [pow_add]; ring
  rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hfrac]

/-- Round-trip extraction of the biased exponent field from `ieee754Bits`. -/
@[simp, grind =] theorem ieee754ExpField_bits (bE p : ℕ) (s : Fin 2) {expField fracField : ℕ}
    (hexp : expField < 2 ^ bE) (hfrac : fracField < 2 ^ (p - 1)) :
    ieee754ExpField bE p (ieee754Bits bE p s expField fracField) = expField := by
  rw [ieee754ExpField_def, ieee754Bits_def]
  have hrew : s.val * 2 ^ (bE + (p - 1)) + expField * 2 ^ (p - 1) + fracField =
      fracField + 2 ^ (p - 1) * (expField + 2 ^ bE * s.val) := by rw [pow_add]; ring
  rw [hrew, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hfrac, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hexp]

/-- Round-trip extraction of the sign bit from `ieee754Bits`. -/
@[simp, grind =] theorem ieee754SignBit_bits (bE p : ℕ) (s : Fin 2) {expField fracField : ℕ}
    (hexp : expField < 2 ^ bE) (hfrac : fracField < 2 ^ (p - 1)) :
    ieee754SignBit bE p (ieee754Bits bE p s expField fracField) = s.val := by
  rw [ieee754SignBit_def, ieee754Bits_def]
  have hrem : expField * 2 ^ (p - 1) + fracField < 2 ^ (bE + (p - 1)) := by
    have hmul : (expField + 1) * 2 ^ (p - 1) ≤ 2 ^ bE * 2 ^ (p - 1) :=
      Nat.mul_le_mul_right _ hexp
    rw [pow_add]
    linarith [show (expField + 1) * 2 ^ (p - 1) = expField * 2 ^ (p - 1) + 2 ^ (p - 1) by ring]
  have hrew : s.val * 2 ^ (bE + (p - 1)) + expField * 2 ^ (p - 1) + fracField =
      (expField * 2 ^ (p - 1) + fracField) + 2 ^ (bE + (p - 1)) * s.val := by ring
  rw [hrew, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hrem, zero_add]

/-- Round-trip extraction of the masked exponent field from `ieee754Bits`. -/
@[simp, grind =] theorem ieee754MaskExp_bits (bE p : ℕ) (s : Fin 2) {expField fracField : ℕ}
    (hexp : expField < 2 ^ bE) (hfrac : fracField < 2 ^ (p - 1)) :
    ieee754MaskExp bE p (ieee754Bits bE p s expField fracField) = expField * 2 ^ (p - 1) := by
  rw [ieee754MaskExp_def, ieee754ExpField_bits bE p s hexp hfrac]

end BitPacking

/-! ### Real-value decoding and representation of finite IEEE-754 floats -/

section ValueDecoding

/-- Real value decoded from an unsigned IEEE-754 bit pattern `bits` in format `fmt`.
Subnormal and zero patterns (`expField = 0`) decode to
`(-1)^s * fracField * 2^(minNormalExponent - fracBits)`; normal patterns
(`1 ≤ expField < 2^expBits - 1`) decode to
`(-1)^s * (2^fracBits + fracField) * 2^(expField - exponentBias - fracBits)`;
all-ones exponent patterns (`expField = 2^expBits - 1`, for `1 ≤ expBits`) decode to `0`. -/
noncomputable def ieee754Value (fmt : BinaryFormat) (bits : ℕ) : ℝ :=
  let s := ieee754SignBit fmt.expBits fmt.precision bits
  let expField := ieee754ExpField fmt.expBits fmt.precision bits
  let fracField := ieee754FracField fmt.precision bits
  if expField = 0 then
    (-1 : ℝ) ^ s * (fracField : ℝ) * (2 : ℝ) ^ (fmt.minNormalExponent - (fmt.fracBits : ℤ))
  else if expField < 2 ^ fmt.expBits - 1 then
    (-1 : ℝ) ^ s * ((2 ^ fmt.fracBits + fracField : ℕ) : ℝ) *
      (2 : ℝ) ^ ((expField : ℤ) - fmt.exponentBias - (fmt.fracBits : ℤ))
  else 0

theorem ieee754Value_def (fmt : BinaryFormat) (bits : ℕ) :
    ieee754Value fmt bits =
      let s := ieee754SignBit fmt.expBits fmt.precision bits
      let expField := ieee754ExpField fmt.expBits fmt.precision bits
      let fracField := ieee754FracField fmt.precision bits
      if expField = 0 then
        (-1 : ℝ) ^ s * (fracField : ℝ) * (2 : ℝ) ^ (fmt.minNormalExponent - (fmt.fracBits : ℤ))
      else if expField < 2 ^ fmt.expBits - 1 then
        (-1 : ℝ) ^ s * ((2 ^ fmt.fracBits + fracField : ℕ) : ℝ) *
          (2 : ℝ) ^ ((expField : ℤ) - fmt.exponentBias - (fmt.fracBits : ℤ))
      else 0 := by rfl

/-- Decoding formula when `ieee754ExpField fmt.expBits fmt.precision bits = 0`. -/
theorem ieee754Value_of_expField_eq_zero {fmt : BinaryFormat} {bits : ℕ}
    (h0 : ieee754ExpField fmt.expBits fmt.precision bits = 0) :
    ieee754Value fmt bits =
      (-1 : ℝ) ^ ieee754SignBit fmt.expBits fmt.precision bits *
        (ieee754FracField fmt.precision bits : ℝ) *
        (2 : ℝ) ^ (fmt.minNormalExponent - (fmt.fracBits : ℤ)) := by
  rw [ieee754Value_def]; dsimp only
  rw [ite_eq_left_iff.mpr fun hne ↦ absurd h0 hne]

/-- Decoding formula when `1 ≤ expField` and `expField < 2 ^ fmt.expBits - 1`. -/
theorem ieee754Value_of_normal_expField {fmt : BinaryFormat} {bits : ℕ}
    (hlo : 1 ≤ ieee754ExpField fmt.expBits fmt.precision bits)
    (hhi : ieee754ExpField fmt.expBits fmt.precision bits < 2 ^ fmt.expBits - 1) :
    ieee754Value fmt bits =
      (-1 : ℝ) ^ ieee754SignBit fmt.expBits fmt.precision bits *
        ((2 ^ fmt.fracBits + ieee754FracField fmt.precision bits : ℕ) : ℝ) *
        (2 : ℝ) ^ ((ieee754ExpField fmt.expBits fmt.precision bits : ℤ) -
          fmt.exponentBias - (fmt.fracBits : ℤ)) := by
  have hne : ieee754ExpField fmt.expBits fmt.precision bits ≠ 0 := by omega
  rw [ieee754Value_def]; dsimp only
  rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hne, ite_eq_left_iff.mpr fun hge ↦ absurd hhi hge]

/-- Decoding formula when `1 ≤ fmt.expBits` and
`ieee754ExpField fmt.expBits fmt.precision bits = 2 ^ fmt.expBits - 1`. -/
theorem ieee754Value_of_expField_eq_allOnes {fmt : BinaryFormat} (hexpBits : 1 ≤ fmt.expBits)
    {bits : ℕ} (hall : ieee754ExpField fmt.expBits fmt.precision bits = 2 ^ fmt.expBits - 1) :
    ieee754Value fmt bits = 0 := by
  have hpow : 2 ^ 1 ≤ 2 ^ fmt.expBits := Nat.pow_le_pow_right (by norm_num) hexpBits
  have hne : ieee754ExpField fmt.expBits fmt.precision bits ≠ 0 := by omega
  rw [ieee754Value_def]; dsimp only
  rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hne, ite_eq_right_iff.mpr fun _ ↦ by omega]

private lemma fracField_lt_two_pow_fracBits (fmt : BinaryFormat) (bits : ℕ) :
    ieee754FracField fmt.precision bits < 2 ^ fmt.fracBits := by
  have hlt := ieee754FracField_lt fmt.precision bits
  rwa [BinaryFormat.precision_def, Nat.add_sub_cancel] at hlt

private lemma two_pow_expBits_split {w : ℕ} (hw : 2 ≤ w) :
    (2 : ℤ) ^ w = 2 * (2 : ℤ) ^ (w - 1) := by
  have hnat : 2 ^ w = 2 * 2 ^ (w - 1) := by
    conv_lhs => rw [show w = (w - 1) + 1 by omega, pow_succ, mul_comm]
  have hcast : ((2 ^ w : ℕ) : ℤ) = ((2 * 2 ^ (w - 1) : ℕ) : ℤ) := by exact_mod_cast hnat
  push_cast at hcast; exact hcast

private lemma normal_expField_bounds (fmt : BinaryFormat) {expField : ℕ}
    (hlo : 1 ≤ expField) (hhi : expField < 2 ^ fmt.expBits - 1) :
    fmt.minNormalExponent ≤ (expField : ℤ) - fmt.exponentBias ∧
      (expField : ℤ) - fmt.exponentBias ≤ fmt.maxNormalExponent := by
  have hexpBits2 : 2 ≤ fmt.expBits := by
    by_contra hlt
    have : 2 ^ fmt.expBits ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hpow_split := two_pow_expBits_split hexpBits2
  have h1 : 1 ≤ 2 ^ fmt.expBits := by omega
  have hcast : ((expField : ℕ) : ℤ) < ((2 ^ fmt.expBits - 1 : ℕ) : ℤ) := by exact_mod_cast hhi
  rw [Nat.cast_sub h1] at hcast; push_cast at hcast
  rw [BinaryFormat.minNormalExponent_def, BinaryFormat.maxNormalExponent_def,
    BinaryFormat.exponentBias_def]
  omega

private lemma expField_lt_allOnes_of_le_maxNormal (fmt : BinaryFormat) {e : ℤ}
    (helo : fmt.minNormalExponent ≤ e) (hehi : e ≤ fmt.maxNormalExponent) :
    1 ≤ (e + fmt.exponentBias).toNat ∧
      (e + fmt.exponentBias).toNat < 2 ^ fmt.expBits - 1 := by
  rw [BinaryFormat.minNormalExponent_def, BinaryFormat.maxNormalExponent_def,
    BinaryFormat.exponentBias_def] at *
  have hexpBits2 : 2 ≤ fmt.expBits := by
    by_contra hlt
    have hpow1 : 2 ^ (fmt.expBits - 1) = 1 := by
      have : fmt.expBits - 1 = 0 := by omega
      simp [this]
    have h1 : (2 ^ (fmt.expBits - 1) : ℤ) = 1 := by exact_mod_cast hpow1
    omega
  have hpow_split := two_pow_expBits_split hexpBits2
  set expField : ℕ := (e + ((2 ^ (fmt.expBits - 1) : ℤ) - 1)).toNat
  have hexp_cast : (expField : ℤ) = e + ((2 ^ (fmt.expBits - 1) : ℤ) - 1) :=
    Int.toNat_of_nonneg (by omega)
  have h1 : 1 ≤ 2 ^ fmt.expBits := Nat.one_le_two_pow
  have hcast : ((expField : ℕ) : ℤ) < ((2 ^ fmt.expBits - 1 : ℕ) : ℤ) := by
    simp only [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    omega
  exact ⟨by omega, by exact_mod_cast hcast⟩

/-- Every decoded IEEE-754 word represents a finite value in `IsFiniteBinaryFloat fmt`. -/
theorem isFiniteBinaryFloat_ieee754Value (fmt : BinaryFormat) (bits : ℕ) :
    IsFiniteBinaryFloat fmt (ieee754Value fmt bits) := by
  have hfrac_lt := fracField_lt_two_pow_fracBits fmt bits
  by_cases h0 : ieee754ExpField fmt.expBits fmt.precision bits = 0
  · rw [ieee754Value_of_expField_eq_zero h0]
    by_cases hf0 : ieee754FracField fmt.precision bits = 0
    · simp [hf0]
    · refine Or.inr (Or.inr ⟨(-1 : ℤ) ^ ieee754SignBit fmt.expBits fmt.precision bits *
        (ieee754FracField fmt.precision bits : ℤ), ?_, ?_, ?_⟩)
      · simp only [Int.natAbs_mul, Int.natAbs_pow, Int.reduceAbs, one_pow, one_mul,
          Int.natAbs_natCast]; omega
      · simpa only [Int.natAbs_mul, Int.natAbs_pow, Int.reduceAbs, one_pow, one_mul,
          Int.natAbs_natCast] using hfrac_lt
      · push_cast; rfl
  · by_cases hhi : ieee754ExpField fmt.expBits fmt.precision bits < 2 ^ fmt.expBits - 1
    · rw [ieee754Value_of_normal_expField (by omega) hhi]
      obtain ⟨helo, hehi⟩ := normal_expField_bounds fmt (by omega) hhi
      refine Or.inr (Or.inl ⟨(ieee754ExpField fmt.expBits fmt.precision bits : ℤ) -
          fmt.exponentBias,
        (-1 : ℤ) ^ ieee754SignBit fmt.expBits fmt.precision bits *
          ((2 ^ fmt.fracBits + ieee754FracField fmt.precision bits : ℕ) : ℤ),
        helo, hehi, ?_, ?_, ?_⟩)
      · simp only [Int.natAbs_mul, Int.natAbs_pow, Int.reduceAbs, one_pow, one_mul,
          Int.natAbs_natCast]; omega
      · simp only [Int.natAbs_mul, Int.natAbs_pow, Int.reduceAbs, one_pow, one_mul,
          Int.natAbs_natCast, pow_succ]; omega
      · simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
    · have hval0 : ieee754Value fmt bits = 0 := by
        rw [ieee754Value_def]; dsimp only
        rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h0,
          ite_eq_right_iff.mpr fun h' ↦ absurd h' hhi]
      rw [hval0]; exact isFiniteBinaryFloat_zero fmt

private lemma sign_neg_one_pow_mul_natAbs (m : ℤ) :
    ((-1 : ℝ) ^ (if 0 ≤ m then (0 : Fin 2) else 1).val) * (m.natAbs : ℝ) = (m : ℝ) := by
  by_cases hm : 0 ≤ m
  · simp [hm]
  · have habs : ((m.natAbs : ℤ) : ℝ) = -(m : ℝ) := by
      rw [Int.ofNat_natAbs_of_nonpos (by omega), Int.cast_neg]
    simp only [hm, ↓reduceIte, Fin.val_one, pow_one, neg_one_mul]
    exact neg_eq_iff_eq_neg.mpr habs

/-- Every finite IEEE-754 floating-point number `x` in format `fmt` (`1 ≤ fmt.expBits`) is
encoded by an unsigned bit pattern `bits < 2 ^ (1 + fmt.expBits + fmt.fracBits)` with
`ieee754ExpField fmt.expBits fmt.precision bits < 2 ^ fmt.expBits - 1`. -/
theorem exists_ieee754Bits_of_isFiniteBinaryFloat {fmt : BinaryFormat}
    (hexpBits : 1 ≤ fmt.expBits) {x : ℝ} (hx : IsFiniteBinaryFloat fmt x) :
    ∃ bits : ℕ, bits < 2 ^ (1 + fmt.expBits + fmt.fracBits) ∧
      ieee754ExpField fmt.expBits fmt.precision bits < 2 ^ fmt.expBits - 1 ∧
      ieee754Value fmt bits = x := by
  have hp_sub : fmt.precision - 1 = fmt.fracBits := by simp [BinaryFormat.precision_def]
  have hpow_ge : 2 ≤ 2 ^ fmt.expBits := by
    have : 2 ^ 1 ≤ 2 ^ fmt.expBits := Nat.pow_le_pow_right (by norm_num) hexpBits; omega
  rcases hx with rfl | ⟨e, m, helo, hehi, hmlo, hmhi, rfl⟩ | ⟨m, _, hmhi, rfl⟩
  · refine ⟨ieee754Bits fmt.expBits fmt.precision 0 0 0, ?_, ?_, ?_⟩
    · simpa [hp_sub] using
        ieee754Bits_lt_two_pow (bE := fmt.expBits) (p := fmt.precision) 0
          (by positivity) (by positivity)
    · rw [ieee754ExpField_bits fmt.expBits fmt.precision 0 (by positivity) (by positivity)]
      omega
    · have h0 : ieee754ExpField fmt.expBits fmt.precision
          (ieee754Bits fmt.expBits fmt.precision 0 0 0) = 0 :=
        ieee754ExpField_bits fmt.expBits fmt.precision 0 (by positivity) (by positivity)
      rw [ieee754Value_of_expField_eq_zero h0,
        ieee754FracField_bits fmt.expBits fmt.precision 0 0 (by positivity)]
      simp
  · obtain ⟨hexp_lo, hexp_hi⟩ := expField_lt_allOnes_of_le_maxNormal fmt helo hehi
    set expField : ℕ := (e + fmt.exponentBias).toNat
    have hexp_cast : (expField : ℤ) = e + fmt.exponentBias := by
      rw [BinaryFormat.minNormalExponent_def] at helo
      rw [BinaryFormat.exponentBias_def]; exact Int.toNat_of_nonneg (by omega)
    have hexp_lt : expField < 2 ^ fmt.expBits := by omega
    set fracField : ℕ := m.natAbs - 2 ^ fmt.fracBits
    have hfrac_lt : fracField < 2 ^ (fmt.precision - 1) := by
      rw [hp_sub]; rw [pow_succ] at hmhi; omega
    set s : Fin 2 := if 0 ≤ m then 0 else 1
    set bits := ieee754Bits fmt.expBits fmt.precision s expField fracField
    have hbits_exp := ieee754ExpField_bits fmt.expBits fmt.precision s hexp_lt hfrac_lt
    have hbits_frac := ieee754FracField_bits fmt.expBits fmt.precision s expField hfrac_lt
    have hbits_sign := ieee754SignBit_bits fmt.expBits fmt.precision s hexp_lt hfrac_lt
    refine ⟨bits, ?_, ?_, ?_⟩
    · simpa [hp_sub] using ieee754Bits_lt_two_pow s hexp_lt hfrac_lt
    · rwa [hbits_exp]
    · rw [ieee754Value_of_normal_expField (by rw [hbits_exp]; omega) (by rw [hbits_exp]; omega),
        hbits_sign, hbits_exp, hbits_frac,
        show 2 ^ fmt.fracBits + fracField = m.natAbs by omega, sign_neg_one_pow_mul_natAbs]
      congr 2; omega
  · set fracField : ℕ := m.natAbs
    have hfrac_lt : fracField < 2 ^ (fmt.precision - 1) := by rwa [hp_sub]
    set s : Fin 2 := if 0 ≤ m then 0 else 1
    set bits := ieee754Bits fmt.expBits fmt.precision s 0 fracField
    have hbits_exp := ieee754ExpField_bits fmt.expBits fmt.precision s (by positivity) hfrac_lt
    have hbits_frac := ieee754FracField_bits fmt.expBits fmt.precision s 0 hfrac_lt
    have hbits_sign := ieee754SignBit_bits fmt.expBits fmt.precision s (by positivity) hfrac_lt
    refine ⟨bits, ?_, ?_, ?_⟩
    · simpa [hp_sub] using ieee754Bits_lt_two_pow s (by positivity) hfrac_lt
    · rw [hbits_exp]; omega
    · rw [ieee754Value_of_expField_eq_zero hbits_exp, hbits_sign, hbits_frac,
        sign_neg_one_pow_mul_natAbs]

end ValueDecoding

/-! ### Bit-level exponent masking and exponent-increment arithmetic -/

section ExponentIncrement

/-- Masking `bits` to its exponent field and adding `k * 2 ^ (p - 1)` produces
`ieee754Bits bE p 0 (ieee754ExpField bE p bits + k) 0`. -/
theorem ieee754MaskExp_add_mul_exp_lsb (bE p bits k : ℕ) :
    ieee754MaskExp bE p bits + k * 2 ^ (p - 1) =
      ieee754Bits bE p 0 (ieee754ExpField bE p bits + k) 0 := by
  rw [ieee754MaskExp_def, ieee754Bits_def]
  simp only [Fin.val_zero, zero_mul, zero_add, add_zero]; ring

/-- Masking `bits` to its exponent field and adding the exponent-field LSB `2 ^ (p - 1)`
produces `ieee754Bits bE p 0 (ieee754ExpField bE p bits + 1) 0`. -/
@[simp, grind =] theorem ieee754MaskExp_add_exp_lsb (bE p bits : ℕ) :
    ieee754MaskExp bE p bits + 2 ^ (p - 1) =
      ieee754Bits bE p 0 (ieee754ExpField bE p bits + 1) 0 := by
  simpa only [one_mul] using ieee754MaskExp_add_mul_exp_lsb bE p bits 1

/-- Adding `2 ^ p` (for `1 ≤ p`) to the masked exponent field increments the biased exponent
field by `2`, producing `ieee754Bits bE p 0 (ieee754ExpField bE p bits + 2) 0`. -/
theorem ieee754MaskExp_add_two_pow_prec (bE : ℕ) {p : ℕ} (hp : 1 ≤ p) (bits : ℕ) :
    ieee754MaskExp bE p bits + 2 ^ p =
      ieee754Bits bE p 0 (ieee754ExpField bE p bits + 2) 0 := by
  have hpow : 2 ^ p = 2 * 2 ^ (p - 1) := by
    conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ, mul_comm]
  rw [hpow]
  exact ieee754MaskExp_add_mul_exp_lsb bE p bits 2

/-- Any IEEE-754 word whose decoded magnitude is at least `smallestNormal fmt` has a normal
biased exponent field `1 ≤ expField < 2 ^ fmt.expBits - 1`. -/
theorem normal_expField_of_smallestNormal_le {fmt : BinaryFormat} {bits : ℕ}
    (hnorm : smallestNormal fmt ≤ |ieee754Value fmt bits|) :
    1 ≤ ieee754ExpField fmt.expBits fmt.precision bits ∧
      ieee754ExpField fmt.expBits fmt.precision bits < 2 ^ fmt.expBits - 1 := by
  have hne0 : ieee754ExpField fmt.expBits fmt.precision bits ≠ 0 := by
    intro h0
    rw [ieee754Value_of_expField_eq_zero h0, abs_mul, abs_mul, abs_pow, abs_neg, abs_one,
      one_pow, one_mul, Nat.abs_cast,
      abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (fmt.minNormalExponent - (fmt.fracBits : ℤ)))]
      at hnorm
    have hfrac_real : (ieee754FracField fmt.precision bits : ℝ) < (2 : ℝ) ^ fmt.fracBits := by
      exact_mod_cast fracField_lt_two_pow_fracBits fmt bits
    have hlt : (ieee754FracField fmt.precision bits : ℝ) *
        (2 : ℝ) ^ (fmt.minNormalExponent - (fmt.fracBits : ℤ)) < smallestNormal fmt := by
      calc (ieee754FracField fmt.precision bits : ℝ) *
            (2 : ℝ) ^ (fmt.minNormalExponent - (fmt.fracBits : ℤ))
          < (2 : ℝ) ^ fmt.fracBits *
              (2 : ℝ) ^ (fmt.minNormalExponent - (fmt.fracBits : ℤ)) :=
            mul_lt_mul_of_pos_right hfrac_real (by positivity)
        _ = smallestNormal fmt := by
            rw [smallestNormal_def, ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
            congr 1; ring
    linarith
  have hlt_all : ieee754ExpField fmt.expBits fmt.precision bits < 2 ^ fmt.expBits - 1 := by
    by_contra hge
    have hval0 : ieee754Value fmt bits = 0 := by
      rw [ieee754Value_def]; dsimp only
      rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' hne0,
        ite_eq_right_iff.mpr fun h' ↦ absurd h' hge]
    rw [hval0, abs_zero] at hnorm
    linarith [smallestNormal_pos fmt]
  exact ⟨by omega, hlt_all⟩

/-- For any normal IEEE-754 word (`1 ≤ expField < 2 ^ fmt.expBits - 1`), the binade exponent of
`ieee754Value fmt bits` equals the unbiased exponent `expField - fmt.exponentBias`. -/
theorem binadeExponent_ieee754Value_of_normal {fmt : BinaryFormat} {bits : ℕ}
    (hlo : 1 ≤ ieee754ExpField fmt.expBits fmt.precision bits)
    (hhi : ieee754ExpField fmt.expBits fmt.precision bits < 2 ^ fmt.expBits - 1) :
    binadeExponent (ieee754Value fmt bits) =
      (ieee754ExpField fmt.expBits fmt.precision bits : ℤ) - fmt.exponentBias := by
  set expField := ieee754ExpField fmt.expBits fmt.precision bits
  set fracField := ieee754FracField fmt.precision bits
  set e₀ : ℤ := (expField : ℤ) - fmt.exponentBias
  have hfrac_lt := fracField_lt_two_pow_fracBits fmt bits
  have habs : |ieee754Value fmt bits| =
      ((2 ^ fmt.fracBits + fracField : ℕ) : ℝ) * (2 : ℝ) ^ (e₀ - (fmt.fracBits : ℤ)) := by
    rw [ieee754Value_of_normal_expField hlo hhi, abs_mul, abs_mul, abs_pow, abs_neg, abs_one,
      one_pow, one_mul, Nat.abs_cast,
      abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (e₀ - (fmt.fracBits : ℤ)))]
  have hm_lo : (2 : ℝ) ^ fmt.fracBits ≤ ((2 ^ fmt.fracBits + fracField : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_add_right (2 ^ fmt.fracBits) fracField
  have hm_hi : ((2 ^ fmt.fracBits + fracField : ℕ) : ℝ) < (2 : ℝ) ^ (fmt.fracBits + 1) := by
    have hnat : 2 ^ fmt.fracBits + fracField < 2 ^ (fmt.fracBits + 1) := by rw [pow_succ]; omega
    exact_mod_cast hnat
  have hlo_bound : (2 : ℝ) ^ e₀ ≤ |ieee754Value fmt bits| := by
    rw [habs]
    calc (2 : ℝ) ^ e₀
        = (2 : ℝ) ^ fmt.fracBits * (2 : ℝ) ^ (e₀ - (fmt.fracBits : ℤ)) := by
          rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; ring
      _ ≤ ((2 ^ fmt.fracBits + fracField : ℕ) : ℝ) * (2 : ℝ) ^ (e₀ - (fmt.fracBits : ℤ)) :=
          mul_le_mul_of_nonneg_right hm_lo (by positivity)
  have hhi_bound : |ieee754Value fmt bits| < (2 : ℝ) ^ (e₀ + 1) := by
    rw [habs]
    calc ((2 ^ fmt.fracBits + fracField : ℕ) : ℝ) * (2 : ℝ) ^ (e₀ - (fmt.fracBits : ℤ))
        < (2 : ℝ) ^ (fmt.fracBits + 1) * (2 : ℝ) ^ (e₀ - (fmt.fracBits : ℤ)) :=
          mul_lt_mul_of_pos_right hm_hi (by positivity)
      _ = (2 : ℝ) ^ (e₀ + 1) := by
          rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; push_cast; ring
  have hne : ieee754Value fmt bits ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hlo_bound
    linarith [show (0 : ℝ) < (2 : ℝ) ^ e₀ by positivity]
  exact (binadeExponent_eq_iff hne).mpr ⟨hlo_bound, hhi_bound⟩

/-- Masking a normal IEEE-754 word `bits` (decoding to `x` in binade `e < fmt.maxNormalExponent`)
to its exponent field and adding `2 ^ fmt.fracBits` yields the exact power of two `2 ^ (e + 1)`. -/
theorem ieee754Value_maskExp_add_exp_lsb {fmt : BinaryFormat} {bits : ℕ} {x : ℝ} {e : ℤ}
    (hval : ieee754Value fmt bits = x) (hnorm : smallestNormal fmt ≤ |x|)
    (he : binadeExponent x = e) (he_lt : e < fmt.maxNormalExponent) :
    ieee754Value fmt (ieee754MaskExp fmt.expBits fmt.precision bits + 2 ^ fmt.fracBits) =
      (2 : ℝ) ^ (e + 1) := by
  subst hval
  obtain ⟨hlo, hhi⟩ := normal_expField_of_smallestNormal_le hnorm
  have he_eq : e = (ieee754ExpField fmt.expBits fmt.precision bits : ℤ) - fmt.exponentBias := by
    rw [← he, binadeExponent_ieee754Value_of_normal hlo hhi]
  obtain ⟨helo_norm, _⟩ := normal_expField_bounds fmt hlo hhi
  obtain ⟨_, hexp1_hi'⟩ := expField_lt_allOnes_of_le_maxNormal fmt
    (e := e + 1) (by omega) (by omega)
  set expField := ieee754ExpField fmt.expBits fmt.precision bits
  have hcast_eq : (e + 1 + fmt.exponentBias).toNat = expField + 1 := by
    have : ((e + 1 + fmt.exponentBias).toNat : ℤ) = ((expField + 1 : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg (by omega)]; push_cast; omega
    exact_mod_cast this
  have hexp1_hi : expField + 1 < 2 ^ fmt.expBits - 1 := by rwa [hcast_eq] at hexp1_hi'
  have hexp1_lt : expField + 1 < 2 ^ fmt.expBits := by omega
  have hp_sub : fmt.precision - 1 = fmt.fracBits := by simp [BinaryFormat.precision_def]
  have hbits_eq : ieee754MaskExp fmt.expBits fmt.precision bits + 2 ^ fmt.fracBits =
      ieee754Bits fmt.expBits fmt.precision 0 (expField + 1) 0 := by
    rw [← hp_sub, ieee754MaskExp_add_exp_lsb]
  rw [hbits_eq]
  have h0_lt : 0 < 2 ^ (fmt.precision - 1) := by positivity
  rw [ieee754Value_of_normal_expField
      (by rw [ieee754ExpField_bits fmt.expBits fmt.precision 0 hexp1_lt h0_lt]; omega)
      (by rw [ieee754ExpField_bits fmt.expBits fmt.precision 0 hexp1_lt h0_lt]; omega),
    ieee754SignBit_bits fmt.expBits fmt.precision 0 hexp1_lt h0_lt,
    ieee754ExpField_bits fmt.expBits fmt.precision 0 hexp1_lt h0_lt,
    ieee754FracField_bits fmt.expBits fmt.precision 0 (expField + 1) h0_lt]
  simp only [Fin.val_zero, pow_zero, one_mul, add_zero, Nat.cast_pow, Nat.cast_ofNat,
    Nat.cast_add, Nat.cast_one]
  rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  congr 1; omega

/-- Masking a normal IEEE-754 word `bits` (decoding to `x` in binade `e` with
`e + 1 < fmt.maxNormalExponent`) to its exponent field and adding `2 ^ fmt.precision` yields
`2 ^ (e + 2)` rather than `2 ^ (e + 1)`. -/
theorem ieee754Value_maskExp_add_two_pow_prec {fmt : BinaryFormat} {bits : ℕ} {x : ℝ} {e : ℤ}
    (hval : ieee754Value fmt bits = x) (hnorm : smallestNormal fmt ≤ |x|)
    (he : binadeExponent x = e) (he_lt : e + 1 < fmt.maxNormalExponent) :
    ieee754Value fmt (ieee754MaskExp fmt.expBits fmt.precision bits + 2 ^ fmt.precision) =
      (2 : ℝ) ^ (e + 2) := by
  subst hval
  obtain ⟨hlo, hhi⟩ := normal_expField_of_smallestNormal_le hnorm
  have he_eq : e = (ieee754ExpField fmt.expBits fmt.precision bits : ℤ) - fmt.exponentBias := by
    rw [← he, binadeExponent_ieee754Value_of_normal hlo hhi]
  obtain ⟨helo_norm, _⟩ := normal_expField_bounds fmt hlo hhi
  obtain ⟨_, hexp2_hi'⟩ := expField_lt_allOnes_of_le_maxNormal fmt
    (e := e + 2) (by omega) (by omega)
  set expField := ieee754ExpField fmt.expBits fmt.precision bits
  have hcast_eq : (e + 2 + fmt.exponentBias).toNat = expField + 2 := by
    have : ((e + 2 + fmt.exponentBias).toNat : ℤ) = ((expField + 2 : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg (by omega)]; push_cast; omega
    exact_mod_cast this
  have hexp2_hi : expField + 2 < 2 ^ fmt.expBits - 1 := by rwa [hcast_eq] at hexp2_hi'
  have hexp2_lt : expField + 2 < 2 ^ fmt.expBits := by omega
  have hbits_eq : ieee754MaskExp fmt.expBits fmt.precision bits + 2 ^ fmt.precision =
      ieee754Bits fmt.expBits fmt.precision 0 (expField + 2) 0 :=
    ieee754MaskExp_add_two_pow_prec fmt.expBits fmt.one_le_precision bits
  rw [hbits_eq]
  have h0_lt : 0 < 2 ^ (fmt.precision - 1) := by positivity
  rw [ieee754Value_of_normal_expField
      (by rw [ieee754ExpField_bits fmt.expBits fmt.precision 0 hexp2_lt h0_lt]; omega)
      (by rw [ieee754ExpField_bits fmt.expBits fmt.precision 0 hexp2_lt h0_lt]; omega),
    ieee754SignBit_bits fmt.expBits fmt.precision 0 hexp2_lt h0_lt,
    ieee754ExpField_bits fmt.expBits fmt.precision 0 hexp2_lt h0_lt,
    ieee754FracField_bits fmt.expBits fmt.precision 0 (expField + 2) h0_lt]
  simp only [Fin.val_zero, pow_zero, one_mul, add_zero, Nat.cast_pow, Nat.cast_ofNat,
    Nat.cast_add, Nat.cast_ofNat]
  rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  congr 1; omega

/-- At the maximum normal binade `binadeExponent x = fmt.maxNormalExponent` (`2 ≤ fmt.expBits`),
masking `bits` to its exponent field and adding `2 ^ fmt.fracBits` produces the all-ones special
exponent field `2 ^ fmt.expBits - 1` (representing `±∞` in IEEE-754). -/
theorem ieee754ExpField_maskExp_add_exp_lsb_of_maxNormal {fmt : BinaryFormat}
    (hb : 2 ≤ fmt.expBits) {bits : ℕ} {x : ℝ} (hval : ieee754Value fmt bits = x)
    (hnorm : smallestNormal fmt ≤ |x|) (he : binadeExponent x = fmt.maxNormalExponent) :
    ieee754ExpField fmt.expBits fmt.precision
        (ieee754MaskExp fmt.expBits fmt.precision bits + 2 ^ fmt.fracBits) =
      2 ^ fmt.expBits - 1 := by
  subst hval
  obtain ⟨hlo, hhi⟩ := normal_expField_of_smallestNormal_le hnorm
  have he_eq : fmt.maxNormalExponent =
      (ieee754ExpField fmt.expBits fmt.precision bits : ℤ) - fmt.exponentBias := by
    rw [← he, binadeExponent_ieee754Value_of_normal hlo hhi]
  have hp_sub : fmt.precision - 1 = fmt.fracBits := by simp [BinaryFormat.precision_def]
  have hpow_split := two_pow_expBits_split hb
  have hexp_eq : ieee754ExpField fmt.expBits fmt.precision bits + 1 = 2 ^ fmt.expBits - 1 := by
    have h1 : 1 ≤ 2 ^ fmt.expBits := Nat.one_le_two_pow
    have hcast : ((ieee754ExpField fmt.expBits fmt.precision bits + 1 : ℕ) : ℤ) =
        ((2 ^ fmt.expBits - 1 : ℕ) : ℤ) := by
      simp only [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
      rw [BinaryFormat.maxNormalExponent_def, BinaryFormat.exponentBias_def] at he_eq
      omega
    exact_mod_cast hcast
  rw [← hp_sub, ieee754MaskExp_add_exp_lsb,
    ieee754ExpField_bits fmt.expBits fmt.precision 0 (by omega) (by positivity), hexp_eq]

end ExponentIncrement

end FloatingPoint
