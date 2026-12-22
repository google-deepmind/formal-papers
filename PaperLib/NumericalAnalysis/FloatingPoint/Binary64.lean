module

public import PaperLib.NumericalAnalysis.FloatingPoint.IEEEBitEncoding

import Mathlib.Data.Int.Log
import Mathlib.Data.Rat.Floor

/-!
# IEEE-754 Binary64 Bit-Vector Representation and Computable Rational Rounding

This module develops the exact 64-bit IEEE-754 `Binary64` floating-point bit-vector carrier
bridged to `FloatingPoint.binary64Format` (`IEEEFormat`) and `FloatingPoint.ieee754Value`
(`IEEEBitEncoding`), proves its structural equivalence with `FloatingPoint.IsFiniteBinaryFloat`
and `FloatingPoint.IsBinaryFloat 53`, establishes the unsigned integer bit-level shift-and-subtract
and parity exponent-halving decompositions underlying fast reciprocal square root initial guesses,
and constructs computable exact rational rounding `roundEvenRat`, `binadeExponentRat`,
`rnBinadeRat`, `rnFmaRat`, and `rnDivRat` bridged to their real counterparts.

## Main declarations

- `FloatingPoint.Binary64`, `FloatingPoint.Binary64.ofBits`, `FloatingPoint.Binary64.toInt64`,
  `FloatingPoint.Binary64.ofInt64`, `FloatingPoint.Binary64.sign`,
  `FloatingPoint.Binary64.biasedExp`, `FloatingPoint.Binary64.mantissa`,
  `FloatingPoint.Binary64.isNormal`, `FloatingPoint.Binary64.isPosNormal`,
  `FloatingPoint.Binary64.toReal`, `FloatingPoint.Binary64.neg`.
- `FloatingPoint.Binary64.sign_toNat_eq_ieee754SignBit`,
  `FloatingPoint.Binary64.biasedExp_eq_ieee754ExpField`,
  `FloatingPoint.Binary64.mantissa_eq_ieee754FracField`,
  `FloatingPoint.Binary64.toReal_eq_ieee754Value`,
  `FloatingPoint.Binary64.isFiniteBinaryFloat_toReal`,
  `FloatingPoint.Binary64.isBinaryFloat_toReal`,
  `FloatingPoint.Binary64.toNat_eq`, `FloatingPoint.Binary64.isBinaryFloat_toReal_of_isNormal`,
  `FloatingPoint.Binary64.binadeExponent_toReal_of_isNormal`,
  `FloatingPoint.Binary64.toReal_bounds_of_isPosNormal`, `FloatingPoint.Binary64.ofPosNormal`,
  `FloatingPoint.Binary64.rn`, `FloatingPoint.Binary64.rnFma`, `FloatingPoint.Binary64.rnMul`,
  `FloatingPoint.Binary64.rnDiv`, `FloatingPoint.Binary64.rnAdd`, `FloatingPoint.Binary64.rnSub`,
  `FloatingPoint.Binary64.toReal_rn_eq_rnBinade`,
  `FloatingPoint.Binary64.sign_shiftRight_one_of_isPosNormal`,
  `FloatingPoint.Binary64.biasedExp_shiftRight_one_of_isPosNormal`,
  `FloatingPoint.Binary64.mantissa_shiftRight_one_of_isPosNormal`,
  `FloatingPoint.Binary64.toReal_shiftRight_one_of_isPosNormal`,
  `FloatingPoint.Binary64.toReal_sub_shiftRight_one`,
  `FloatingPoint.Binary64.exists_isPosNormal_toReal`.
- `FloatingPoint.roundEvenRat`, `FloatingPoint.roundEvenRat_eq_roundEven`,
  `FloatingPoint.binadeExponentRat`, `FloatingPoint.binadeExponentRat_eq`,
  `FloatingPoint.binadeUlpRat`, `FloatingPoint.rnBinadeRat`,
  `FloatingPoint.rnBinadeRat_cast_eq`, `FloatingPoint.rnFmaRat`,
  `FloatingPoint.rnFmaRat_cast_eq`, `FloatingPoint.rnDivRat`,
  `FloatingPoint.rnDivRat_cast_eq`,
  `FloatingPoint.rnBinadeRat_binary64_one_add_two_zpow_neg_53`.

## Formalization notes

None.

## References

* Carlos F. Borges, *A Correctly Rounded Newton Step for the Reciprocal Square Root*,
  arXiv:2112.14321 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace FloatingPoint

/-! ### IEEE-754 `Binary64` bit-vector carrier -/

section Carrier

/-- Exact 64-bit IEEE-754 double-precision (`binary64`) bit-vector representation, packing a
1-bit sign (bit 63), an 11-bit biased exponent (bits 52..62), and a 52-bit trailing significand
(bits 0..51). -/
@[ext]
structure Binary64 where
  /-- Underlying 64-bit IEEE-754 word. -/
  bits : BitVec 64
  deriving DecidableEq

/-- Construct a `Binary64` value from its raw 64-bit word. -/
def Binary64.ofBits (b : BitVec 64) : Binary64 := ⟨b⟩

theorem Binary64.ofBits_def (b : BitVec 64) : Binary64.ofBits b = ⟨b⟩ := by rfl

@[simp, grind =]
theorem Binary64.bits_ofBits (b : BitVec 64) : (Binary64.ofBits b).bits = b := by rfl

@[simp, grind =]
theorem Binary64.ofBits_bits (x : Binary64) : Binary64.ofBits x.bits = x := by rfl

instance : Inhabited Binary64 := ⟨Binary64.ofBits 0⟩

/-- Reinterpret the 64-bit IEEE-754 word of `x` as a signed 64-bit two's-complement integer
`Int64` (`reinterpret(Int64, x)`). -/
def Binary64.toInt64 (x : Binary64) : Int64 := Int64.ofBitVec x.bits

theorem Binary64.toInt64_def (x : Binary64) : x.toInt64 = Int64.ofBitVec x.bits := by rfl

/-- Reinterpret a signed 64-bit integer `Int64` as a `Binary64` word (`reinterpret(Float64, i)`). -/
def Binary64.ofInt64 (i : Int64) : Binary64 := ⟨i.toBitVec⟩

theorem Binary64.ofInt64_def (i : Int64) : Binary64.ofInt64 i = ⟨i.toBitVec⟩ := by rfl

@[simp, grind =]
theorem Binary64.bits_ofInt64 (i : Int64) : (Binary64.ofInt64 i).bits = i.toBitVec := by rfl

@[simp, grind =]
theorem Binary64.toBitVec_toInt64 (x : Binary64) : x.toInt64.toBitVec = x.bits := by rfl

@[simp, grind =]
theorem Binary64.ofInt64_toInt64 (x : Binary64) : Binary64.ofInt64 x.toInt64 = x := by rfl

@[simp, grind =]
theorem Binary64.toInt64_ofInt64 (i : Int64) : (Binary64.ofInt64 i).toInt64 = i := by rfl

/-- Sign bit (bit 63) of a `Binary64` word (`true` for negative, `false` for nonnegative). -/
def Binary64.sign (x : Binary64) : Bool := x.bits.getLsbD 63

theorem Binary64.sign_def (x : Binary64) : x.sign = x.bits.getLsbD 63 := by rfl

/-- Biased 11-bit exponent field `(bits >>> 52) % 2048` in `{0, …, 2047}`. -/
def Binary64.biasedExp (x : Binary64) : ℕ := (x.bits.toNat >>> 52) % 2048

theorem Binary64.biasedExp_def (x : Binary64) :
    x.biasedExp = (x.bits.toNat >>> 52) % 2048 := by rfl

/-- 52-bit trailing significand (mantissa) field `bits % 2 ^ 52` in `{0, …, 2 ^ 52 - 1}`. -/
def Binary64.mantissa (x : Binary64) : ℕ := x.bits.toNat % 2 ^ 52

theorem Binary64.mantissa_def (x : Binary64) : x.mantissa = x.bits.toNat % 2 ^ 52 := by rfl

/-- Predicate asserting that `x` is a normal IEEE-754 `Binary64` number (`1 ≤ biasedExp < 2047`). -/
def Binary64.isNormal (x : Binary64) : Prop := 1 ≤ x.biasedExp ∧ x.biasedExp < 2047

theorem Binary64.isNormal_def (x : Binary64) :
    x.isNormal = (1 ≤ x.biasedExp ∧ x.biasedExp < 2047) := by rfl

@[simp, grind =]
theorem Binary64.isNormal_iff (x : Binary64) :
    x.isNormal ↔ 1 ≤ x.biasedExp ∧ x.biasedExp < 2047 := by rfl

instance (x : Binary64) : Decidable x.isNormal :=
  inferInstanceAs (Decidable (1 ≤ x.biasedExp ∧ x.biasedExp < 2047))

/-- Predicate asserting that `x` is a strictly positive normal IEEE-754 `Binary64` number
(`sign = false` and `1 ≤ biasedExp < 2047`). -/
def Binary64.isPosNormal (x : Binary64) : Prop := x.sign = false ∧ x.isNormal

theorem Binary64.isPosNormal_def (x : Binary64) :
    x.isPosNormal = (x.sign = false ∧ x.isNormal) := by rfl

@[simp, grind =]
theorem Binary64.isPosNormal_iff (x : Binary64) :
    x.isPosNormal ↔ x.sign = false ∧ x.isNormal := by rfl

instance (x : Binary64) : Decidable x.isPosNormal :=
  inferInstanceAs (Decidable (x.sign = false ∧ x.isNormal))

/-- Real mathematical value decoded from an IEEE-754 `Binary64` word (mapping non-finite words with
`biasedExp = 2047` to `0`, subnormals with `biasedExp = 0` to `± mantissa * 2 ^ (-1074)`, and
normals with `1 ≤ biasedExp < 2047` to `± (2 ^ 52 + mantissa) * 2 ^ (biasedExp - 1075)`). -/
noncomputable def Binary64.toReal (x : Binary64) : ℝ :=
  if x.biasedExp = 2047 then 0
  else if x.biasedExp = 0 then
    (if x.sign then -1 else 1) * (x.mantissa : ℝ) * (2 : ℝ) ^ (-1074 : ℤ)
  else
    (if x.sign then -1 else 1) * ((2 ^ 52 + x.mantissa : ℕ) : ℝ) *
      (2 : ℝ) ^ ((x.biasedExp : ℤ) - 1075)

theorem Binary64.toReal_def (x : Binary64) :
    x.toReal =
      if x.biasedExp = 2047 then 0
      else if x.biasedExp = 0 then
        (if x.sign then -1 else 1) * (x.mantissa : ℝ) * (2 : ℝ) ^ (-1074 : ℤ)
      else
        (if x.sign then -1 else 1) * ((2 ^ 52 + x.mantissa : ℕ) : ℝ) *
          (2 : ℝ) ^ ((x.biasedExp : ℤ) - 1075) := by rfl

/-- Bitwise IEEE-754 sign-bit negation flipping bit 63 (`x.bits ^^^ (1 <<< 63)`). -/
def Binary64.neg (x : Binary64) : Binary64 := ⟨x.bits ^^^ (1 <<< 63)⟩

theorem Binary64.neg_def (x : Binary64) : x.neg = ⟨x.bits ^^^ (1 <<< 63)⟩ := by rfl

@[simp, grind =]
theorem Binary64.bits_neg (x : Binary64) : x.neg.bits = x.bits ^^^ (1 <<< 63) := by rfl

@[simp, grind =]
theorem Binary64.sign_ofBits_zero : (Binary64.ofBits 0#64).sign = false := by rfl

@[simp, grind =]
theorem Binary64.biasedExp_ofBits_zero : (Binary64.ofBits 0#64).biasedExp = 0 := by rfl

@[simp, grind =]
theorem Binary64.mantissa_ofBits_zero : (Binary64.ofBits 0#64).mantissa = 0 := by rfl

@[simp, grind =]
theorem Binary64.toReal_ofBits_zero : (Binary64.ofBits 0#64).toReal = 0 := by
  rw [Binary64.toReal_def, Binary64.biasedExp_ofBits_zero, Binary64.mantissa_ofBits_zero]
  norm_num

/-- Evaluation of `Binary64.toReal` on any normal `Binary64` word. -/
theorem Binary64.toReal_of_isNormal {x : Binary64} (hx : x.isNormal) :
    x.toReal =
      (if x.sign then -1 else 1) * ((2 ^ 52 + x.mantissa : ℕ) : ℝ) *
        (2 : ℝ) ^ ((x.biasedExp : ℤ) - 1075) := by
  obtain ⟨hlo, hhi⟩ := hx
  rw [Binary64.toReal_def, ite_eq_right (by omega), ite_eq_right (by omega)]

/-- Evaluation of `Binary64.toReal` on any positive normal `Binary64` word. -/
theorem Binary64.toReal_of_isPosNormal {x : Binary64} (hx : x.isPosNormal) :
    x.toReal = ((2 ^ 52 + x.mantissa : ℕ) : ℝ) * (2 : ℝ) ^ ((x.biasedExp : ℤ) - 1075) := by
  rw [Binary64.toReal_of_isNormal hx.2, hx.1]
  simp

end Carrier

/-! ### Bit-field bounds, `IsBinaryFloat 53` grid equivalence, and normal rounding -/

section GridAndBits

/-- The biased exponent field is strictly less than `2048 = 2 ^ 11`. -/
theorem Binary64.biasedExp_lt (x : Binary64) : x.biasedExp < 2048 := by
  rw [Binary64.biasedExp_def]
  exact Nat.mod_lt _ (by omega)

/-- The 52-bit trailing significand field is strictly less than `2 ^ 52`. -/
theorem Binary64.mantissa_lt (x : Binary64) : x.mantissa < 2 ^ 52 := by
  rw [Binary64.mantissa_def]
  exact Nat.mod_lt _ (by positivity)

/-- Characterization of the sign bit via the unsigned integer value `< 2 ^ 63`. -/
theorem Binary64.sign_eq_false_iff (x : Binary64) :
    x.sign = false ↔ x.bits.toNat < 2 ^ 63 := by
  have hlt : x.bits.toNat < 2 ^ 64 := x.bits.isLt
  rw [Binary64.sign_def, BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat,
    Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not]
  omega

/-- Characterization of negative sign bit via `2 ^ 63 ≤ x.bits.toNat`. -/
theorem Binary64.sign_eq_true_iff (x : Binary64) :
    x.sign = true ↔ 2 ^ 63 ≤ x.bits.toNat := by
  rw [← Bool.not_eq_false, Binary64.sign_eq_false_iff]
  omega

/-- Exact unsigned integer bit-packing decomposition of a 64-bit `Binary64` word into its sign,
biased exponent, and 52-bit mantissa fields. -/
theorem Binary64.toNat_eq (x : Binary64) :
    x.bits.toNat = (if x.sign then 2 ^ 63 else 0) + x.biasedExp * 2 ^ 52 + x.mantissa := by
  have hlt : x.bits.toNat < 2 ^ 64 := x.bits.isLt
  rw [Binary64.biasedExp_def, Binary64.mantissa_def, Nat.shiftRight_eq_div_pow]
  cases hs : x.sign
  · have h63 : x.bits.toNat < 2 ^ 63 := (Binary64.sign_eq_false_iff x).mp hs
    simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
    omega
  · have h63 : 2 ^ 63 ≤ x.bits.toNat := (Binary64.sign_eq_true_iff x).mp hs
    simp only [↓reduceIte]
    omega

/-- For a positive normal `Binary64` word, its unsigned integer value equals
`biasedExp * 2 ^ 52 + mantissa`. -/
theorem Binary64.bits_toNat_of_isPosNormal {x : Binary64} (hx : x.isPosNormal) :
    x.bits.toNat = x.biasedExp * 2 ^ 52 + x.mantissa := by
  rw [Binary64.toNat_eq, hx.1]
  simp

/-- Right-shifting a positive normal `Binary64` word by `1` bit divides its unsigned integer value
`biasedExp * 2 ^ 52 + mantissa` by `2`. -/
theorem Binary64.shiftRight_one_toNat_of_isPosNormal {x : Binary64} (hx : x.isPosNormal) :
    (x.bits >>> 1).toNat = (x.biasedExp * 2 ^ 52 + x.mantissa) / 2 := by
  rw [BitVec.toNat_ushiftRight, Binary64.bits_toNat_of_isPosNormal hx, Nat.shiftRight_eq_div_pow,
    pow_one]

/-- The shifted word `Binary64.ofBits (x.bits >>> 1)` has non-negative sign (`false`) whenever
`x` is positive normal. -/
theorem Binary64.sign_shiftRight_one_of_isPosNormal {x : Binary64} (hx : x.isPosNormal) :
    (Binary64.ofBits (x.bits >>> 1)).sign = false := by
  have hexp : x.biasedExp < 2047 := hx.2.2
  have hm : x.mantissa < 2 ^ 52 := x.mantissa_lt
  rw [Binary64.sign_eq_false_iff, Binary64.bits_ofBits,
    Binary64.shiftRight_one_toNat_of_isPosNormal hx]
  omega

/-- Exponent halving under `1`-bit right shift: for any positive normal `x`,
`(Binary64.ofBits (x.bits >>> 1)).biasedExp = x.biasedExp / 2`. -/
theorem Binary64.biasedExp_shiftRight_one_of_isPosNormal {x : Binary64} (hx : x.isPosNormal) :
    (Binary64.ofBits (x.bits >>> 1)).biasedExp = x.biasedExp / 2 := by
  have hexp : x.biasedExp < 2047 := hx.2.2
  have hm : x.mantissa < 2 ^ 52 := x.mantissa_lt
  rw [Binary64.biasedExp_def, Binary64.bits_ofBits,
    Binary64.shiftRight_one_toNat_of_isPosNormal hx, Nat.shiftRight_eq_div_pow]
  omega

/-- Mantissa carry decomposition under `1`-bit right shift: for any positive normal `x`,
`(Binary64.ofBits (x.bits >>> 1)).mantissa =
  (if x.biasedExp % 2 = 1 then 2 ^ 51 else 0) + x.mantissa / 2`. -/
theorem Binary64.mantissa_shiftRight_one_of_isPosNormal {x : Binary64} (hx : x.isPosNormal) :
    (Binary64.ofBits (x.bits >>> 1)).mantissa =
      (if x.biasedExp % 2 = 1 then 2 ^ 51 else 0) + x.mantissa / 2 := by
  have hm : x.mantissa < 2 ^ 52 := x.mantissa_lt
  rw [Binary64.mantissa_def, Binary64.bits_ofBits,
    Binary64.shiftRight_one_toNat_of_isPosNormal hx]
  rcases Nat.mod_two_eq_zero_or_one x.biasedExp with he | he
  · have ⟨k, hk⟩ : ∃ k, x.biasedExp = 2 * k := ⟨x.biasedExp / 2, by omega⟩
    rw [hk, show 2 * k * 2 ^ 52 + x.mantissa = x.mantissa + 2 * (k * 2 ^ 52) by ring]
    simp
    omega
  · have ⟨k, hk⟩ : ∃ k, x.biasedExp = 2 * k + 1 := ⟨x.biasedExp / 2, by omega⟩
    have hsum : (2 * k + 1) * 2 ^ 52 + x.mantissa =
        (2 ^ 52 + x.mantissa) + 2 * (k * 2 ^ 52) := by ring
    rw [hk, hsum]
    simp
    omega

/-- Real-value decoding of `Binary64.ofBits (x.bits >>> 1)` across even and odd biased exponents
(covering both normal `2 ≤ x.biasedExp` and the subnormal boundary `x.biasedExp = 1`). -/
theorem Binary64.toReal_shiftRight_one_of_isPosNormal {x : Binary64} (hx : x.isPosNormal) :
    (Binary64.ofBits (x.bits >>> 1)).toReal =
      if 2 ≤ x.biasedExp then
        ((2 ^ 52 + (if x.biasedExp % 2 = 1 then 2 ^ 51 else 0) + x.mantissa / 2 : ℕ) : ℝ) *
          (2 : ℝ) ^ (((x.biasedExp / 2 : ℕ) : ℤ) - 1075)
      else
        ((2 ^ 51 + x.mantissa / 2 : ℕ) : ℝ) * (2 : ℝ) ^ (-1074 : ℤ) := by
  have hs := Binary64.sign_shiftRight_one_of_isPosNormal hx
  have he := Binary64.biasedExp_shiftRight_one_of_isPosNormal hx
  have hm := Binary64.mantissa_shiftRight_one_of_isPosNormal hx
  have hexp_lo : 1 ≤ x.biasedExp := hx.2.1
  have hexp_hi : x.biasedExp < 2047 := hx.2.2
  rw [Binary64.toReal_def, hs, he, hm]
  by_cases h2 : 2 ≤ x.biasedExp
  · have hne2047 : x.biasedExp / 2 ≠ 2047 := by omega
    have hne0 : x.biasedExp / 2 ≠ 0 := by omega
    simp only [h2, ↓reduceIte, hne2047, hne0, Bool.false_eq_true]
    rw [one_mul, add_assoc]
  · have hx1 : x.biasedExp = 1 := by omega
    simp only [h2, ↓reduceIte]
    rw [hx1]
    norm_num

/-- Bridge between `Binary64.sign` and `FloatingPoint.ieee754SignBit 11 53`. -/
theorem Binary64.sign_toNat_eq_ieee754SignBit (x : Binary64) :
    (if x.sign then 1 else 0) = ieee754SignBit 11 53 x.bits.toNat := by
  have hb : x.bits.toNat < 2 ^ 64 := x.bits.isLt
  rw [ieee754SignBit_def]
  cases hs : x.sign
  · have hlt : x.bits.toNat < 2 ^ 63 := (Binary64.sign_eq_false_iff x).mp hs
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact (Nat.div_eq_of_lt (by simpa using hlt)).symm
  · have hge : 2 ^ 63 ≤ x.bits.toNat := (Binary64.sign_eq_true_iff x).mp hs
    simp only [↓reduceIte]
    have hdiv : x.bits.toNat / 2 ^ (11 + (53 - 1)) = 1 := by
      rw [show 11 + (53 - 1) = 63 by norm_num]
      omega
    exact hdiv.symm

/-- Bridge between `Binary64.biasedExp` and `FloatingPoint.ieee754ExpField 11 53`. -/
theorem Binary64.biasedExp_eq_ieee754ExpField (x : Binary64) :
    x.biasedExp = ieee754ExpField 11 53 x.bits.toNat := by
  rw [Binary64.biasedExp_def, ieee754ExpField_def, Nat.shiftRight_eq_div_pow]
  norm_num

/-- Bridge between `Binary64.mantissa` and `FloatingPoint.ieee754FracField 53`. -/
theorem Binary64.mantissa_eq_ieee754FracField (x : Binary64) :
    x.mantissa = ieee754FracField 53 x.bits.toNat := by
  rw [Binary64.mantissa_def, ieee754FracField_def]

/-- Exact semantic bridge: `Binary64.toReal x` equals `ieee754Value binary64Format x.bits.toNat`.
-/
theorem Binary64.toReal_eq_ieee754Value (x : Binary64) :
    x.toReal = ieee754Value binary64Format x.bits.toNat := by
  have hfmt := binary64Format_params
  have hexp_f : binary64Format.expBits = 11 := by rw [binary64Format_def]
  have hfrac_f : binary64Format.fracBits = 52 := by rw [binary64Format_def]
  have hprec_f : binary64Format.precision = 53 := hfmt.1
  have hbias_f : binary64Format.exponentBias = 1023 := hfmt.2.1
  have hmin_f : binary64Format.minNormalExponent = -1022 := hfmt.2.2.1
  have hs_eq : (if x.sign then (-1 : ℝ) else 1) =
      (-1 : ℝ) ^ ieee754SignBit 11 53 x.bits.toNat := by
    have hs := Binary64.sign_toNat_eq_ieee754SignBit x
    cases h : x.sign
    · simp only [h, Bool.false_eq_true, ↓reduceIte] at hs ⊢
      rw [← hs]; norm_num
    · simp only [h, ↓reduceIte] at hs ⊢
      rw [← hs]; norm_num
  have he_eq := Binary64.biasedExp_eq_ieee754ExpField x
  have hm_eq := Binary64.mantissa_eq_ieee754FracField x
  have hlt := x.biasedExp_lt
  rw [Binary64.toReal_def, ieee754Value_def]
  dsimp only
  rw [hexp_f, hfrac_f, hprec_f, hbias_f, hmin_f, ← hs_eq, ← he_eq, ← hm_eq]
  by_cases h2047 : x.biasedExp = 2047
  · simp [h2047]
  · by_cases h0 : x.biasedExp = 0
    · simp [h0, show ((-1022 : ℤ) - (52 : ℤ)) = -1074 by ring]
    · have hlt2047 : x.biasedExp < 2 ^ 11 - 1 := by omega
      simp only [h2047, h0, hlt2047, ↓reduceIte]
      congr 2
      ring

/-- Every `Binary64` word decodes to an element of `IsFiniteBinaryFloat binary64Format`. -/
theorem Binary64.isFiniteBinaryFloat_toReal (x : Binary64) :
    IsFiniteBinaryFloat binary64Format x.toReal := by
  rw [Binary64.toReal_eq_ieee754Value]
  exact isFiniteBinaryFloat_ieee754Value binary64Format x.bits.toNat

/-- Every `Binary64` word decodes to an exact element of `IsBinaryFloat 53`. -/
theorem Binary64.isBinaryFloat_toReal (x : Binary64) :
    IsBinaryFloat 53 x.toReal := by
  simpa [binary64Format_params.1] using
    isBinaryFloat_of_isFiniteBinaryFloat (Binary64.isFiniteBinaryFloat_toReal x)

/-- Every normal `Binary64` word decodes to an exact element of `IsBinaryFloat 53`. -/
theorem Binary64.isBinaryFloat_toReal_of_isNormal {x : Binary64} (_hx : x.isNormal) :
    IsBinaryFloat 53 x.toReal :=
  Binary64.isBinaryFloat_toReal x

/-- Lower and upper dyadic binade bounds for any positive normal `Binary64` word:
`2 ^ (biasedExp - 1023) ≤ x.toReal < 2 ^ (biasedExp - 1022)`. -/
theorem Binary64.toReal_bounds_of_isPosNormal {x : Binary64} (hx : x.isPosNormal) :
    (2 : ℝ) ^ ((x.biasedExp : ℤ) - 1023) ≤ x.toReal ∧
      x.toReal < (2 : ℝ) ^ ((x.biasedExp : ℤ) - 1022) := by
  have hm_lt : x.mantissa < 2 ^ 52 := x.mantissa_lt
  have h2ne : (2 : ℝ) ≠ 0 := by norm_num
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ ((x.biasedExp : ℤ) - 1075) := by positivity
  rw [Binary64.toReal_of_isPosNormal hx]
  refine ⟨?_, ?_⟩
  · have h1 : (2 : ℝ) ^ ((x.biasedExp : ℤ) - 1023) =
        ((2 ^ 52 : ℕ) : ℝ) * (2 : ℝ) ^ ((x.biasedExp : ℤ) - 1075) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, ← zpow_add₀ h2ne]
      congr 1
      omega
    rw [h1]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 2 ^ 52 ≤ 2 ^ 52 + x.mantissa))
      hpow_pos.le
  · have h2 : (2 : ℝ) ^ ((x.biasedExp : ℤ) - 1022) =
        ((2 ^ 53 : ℕ) : ℝ) * (2 : ℝ) ^ ((x.biasedExp : ℤ) - 1075) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, ← zpow_add₀ h2ne]
      congr 1
      omega
    rw [h2]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast (by omega : 2 ^ 52 + x.mantissa < 2 ^ 53))
      hpow_pos

/-- Every normal `Binary64` word has dyadic binade exponent
`binadeExponent x.toReal = biasedExp - 1023`. -/
theorem Binary64.binadeExponent_toReal_of_isNormal {x : Binary64} (hx : x.isNormal) :
    binadeExponent x.toReal = (x.biasedExp : ℤ) - 1023 := by
  rw [Binary64.toReal_eq_ieee754Value]
  have hfmt := binary64Format_params
  have hexp_f : binary64Format.expBits = 11 := by rw [binary64Format_def]
  have hprec_f : binary64Format.precision = 53 := hfmt.1
  have hbias_f : binary64Format.exponentBias = 1023 := hfmt.2.1
  have he_eq := Binary64.biasedExp_eq_ieee754ExpField x
  have hlo : 1 ≤ ieee754ExpField binary64Format.expBits binary64Format.precision x.bits.toNat := by
    rw [hexp_f, hprec_f, ← he_eq]; exact hx.1
  have hhi : ieee754ExpField binary64Format.expBits binary64Format.precision x.bits.toNat <
      2 ^ binary64Format.expBits - 1 := by
    rw [hexp_f, hprec_f, ← he_eq]; norm_num; exact hx.2
  simpa [hexp_f, hprec_f, hbias_f, ← he_eq] using
    binadeExponent_ieee754Value_of_normal hlo hhi

/-- If a 64-bit word has unsigned value `< 2 ^ 63` with biased exponent `(b.toNat / 2 ^ 52)` in
`[1, 2046]`, then `Binary64.ofBits b` is a positive normal `Binary64` word. -/
theorem Binary64.isPosNormal_ofBits_ofNat_lt {b : BitVec 64} (hb : b.toNat < 2 ^ 63)
    (hlo : 1 ≤ b.toNat / 2 ^ 52) (hhi : b.toNat / 2 ^ 52 < 2047) :
    (Binary64.ofBits b).isPosNormal := by
  have hexp : (Binary64.ofBits b).biasedExp = b.toNat / 2 ^ 52 := by
    rw [Binary64.biasedExp_def, Binary64.bits_ofBits, Nat.shiftRight_eq_div_pow]
    omega
  refine ⟨?_, ?_⟩
  · rw [Binary64.sign_eq_false_iff, Binary64.bits_ofBits]
    exact hb
  · rw [Binary64.isNormal_iff, hexp]
    exact ⟨hlo, hhi⟩

/-- Decoding formula for `Binary64.ofBits b` when `b.toNat < 2 ^ 63` and `b.toNat / 2 ^ 52` lies
in `[1, 2046]`. -/
theorem Binary64.toReal_ofBits_ofNat_lt {b : BitVec 64} (hb : b.toNat < 2 ^ 63)
    (hlo : 1 ≤ b.toNat / 2 ^ 52) (hhi : b.toNat / 2 ^ 52 < 2047) :
    (Binary64.ofBits b).toReal =
      ((2 ^ 52 + b.toNat % 2 ^ 52 : ℕ) : ℝ) *
        (2 : ℝ) ^ (((b.toNat / 2 ^ 52 : ℕ) : ℤ) - 1075) := by
  have hpn := Binary64.isPosNormal_ofBits_ofNat_lt hb hlo hhi
  have hexp : (Binary64.ofBits b).biasedExp = b.toNat / 2 ^ 52 := by
    rw [Binary64.biasedExp_def, Binary64.bits_ofBits, Nat.shiftRight_eq_div_pow]
    omega
  rw [Binary64.toReal_of_isPosNormal hpn, hexp, Binary64.mantissa_def, Binary64.bits_ofBits]

/-- Bit-level shift-and-subtract decomposition for Quake/Moroz-style fast reciprocal square root
magic-constant initial guesses: if `x` is a positive normal `Binary64` word, `c.toNat < 2 ^ 63`,
`(x.bits >>> 1).toNat ≤ c.toNat`, and the resulting word `d = c.toNat - (x.bits >>> 1).toNat` has
biased exponent `d / 2 ^ 52 ∈ [1, 2046]`, then `Binary64.ofBits (c - (x.bits >>> 1))` is positive
normal and decodes to `(2 ^ 52 + d % 2 ^ 52) * 2 ^ (d / 2 ^ 52 - 1075)` where
`d = c.toNat - (x.biasedExp * 2 ^ 52 + x.mantissa) / 2`. -/
theorem Binary64.toReal_sub_shiftRight_one {x : Binary64} (hx : x.isPosNormal)
    (c : BitVec 64) (hc : c.toNat < 2 ^ 63)
    (hle : (x.biasedExp * 2 ^ 52 + x.mantissa) / 2 ≤ c.toNat)
    (hlo : 1 ≤ (c.toNat - (x.biasedExp * 2 ^ 52 + x.mantissa) / 2) / 2 ^ 52)
    (hhi : (c.toNat - (x.biasedExp * 2 ^ 52 + x.mantissa) / 2) / 2 ^ 52 < 2047) :
    (Binary64.ofBits (c - (x.bits >>> 1))).isPosNormal ∧
      (Binary64.ofBits (c - (x.bits >>> 1))).toReal =
        ((2 ^ 52 + (c.toNat - (x.biasedExp * 2 ^ 52 + x.mantissa) / 2) % 2 ^ 52 : ℕ) : ℝ) *
          (2 : ℝ) ^
            ((((c.toNat - (x.biasedExp * 2 ^ 52 + x.mantissa) / 2) / 2 ^ 52 : ℕ) : ℤ) - 1075) := by
  have hsh := Binary64.shiftRight_one_toNat_of_isPosNormal hx
  have hsub : (c - (x.bits >>> 1)).toNat =
      c.toNat - (x.biasedExp * 2 ^ 52 + x.mantissa) / 2 := by
    rw [BitVec.toNat_sub_of_le, hsh]
    rw [BitVec.le_def, hsh]
    exact hle
  have hlt63 : (c - (x.bits >>> 1)).toNat < 2 ^ 63 :=
    lt_of_le_of_lt (by rw [hsub]; exact Nat.sub_le _ _) hc
  have hlo' : 1 ≤ (c - (x.bits >>> 1)).toNat / 2 ^ 52 := by rwa [hsub]
  have hhi' : (c - (x.bits >>> 1)).toNat / 2 ^ 52 < 2047 := by rwa [hsub]
  refine ⟨Binary64.isPosNormal_ofBits_ofNat_lt hlt63 hlo' hhi', ?_⟩
  rw [Binary64.toReal_ofBits_ofNat_lt hlt63 hlo' hhi', hsub]

/-- Pack an unbiased normal exponent `e ∈ [-1022, 1023]` and integer significand
`m ∈ [2 ^ 52, 2 ^ 53)` into a positive normal `Binary64` word. -/
def Binary64.ofPosNormal (e : ℤ) (m : ℕ) (_he : -1022 ≤ e ∧ e ≤ 1023)
    (_hm : 2 ^ 52 ≤ m ∧ m < 2 ^ 53) : Binary64 :=
  Binary64.ofBits (BitVec.ofNat 64 ((e + 1023).toNat * 2 ^ 52 + (m - 2 ^ 52)))

theorem Binary64.ofPosNormal_def (e : ℤ) (m : ℕ) (he : -1022 ≤ e ∧ e ≤ 1023)
    (hm : 2 ^ 52 ≤ m ∧ m < 2 ^ 53) :
    Binary64.ofPosNormal e m he hm =
      Binary64.ofBits (BitVec.ofNat 64 ((e + 1023).toNat * 2 ^ 52 + (m - 2 ^ 52))) := by rfl

private lemma ofPosNormal_word_lt (e : ℤ) (m : ℕ) (he : -1022 ≤ e ∧ e ≤ 1023)
    (hm : 2 ^ 52 ≤ m ∧ m < 2 ^ 53) :
    (e + 1023).toNat * 2 ^ 52 + (m - 2 ^ 52) < 2 ^ 63 := by
  omega

/-- `Binary64.ofPosNormal` produces a positive normal `Binary64` word. -/
theorem Binary64.isPosNormal_ofPosNormal (e : ℤ) (m : ℕ) (he : -1022 ≤ e ∧ e ≤ 1023)
    (hm : 2 ^ 52 ≤ m ∧ m < 2 ^ 53) :
    (Binary64.ofPosNormal e m he hm).isPosNormal := by
  have hw := ofPosNormal_word_lt e m he hm
  have hlt64 : (e + 1023).toNat * 2 ^ 52 + (m - 2 ^ 52) < 2 ^ 64 := by omega
  have hmod := Nat.mod_eq_of_lt hlt64
  rw [Binary64.ofPosNormal_def]
  refine Binary64.isPosNormal_ofBits_ofNat_lt ?_ ?_ ?_
  · rw [BitVec.toNat_ofNat, hmod]; exact hw
  · rw [BitVec.toNat_ofNat, hmod]; omega
  · rw [BitVec.toNat_ofNat, hmod]; omega

@[simp, grind =]
theorem Binary64.biasedExp_ofPosNormal (e : ℤ) (m : ℕ) (he : -1022 ≤ e ∧ e ≤ 1023)
    (hm : 2 ^ 52 ≤ m ∧ m < 2 ^ 53) :
    (Binary64.ofPosNormal e m he hm).biasedExp = (e + 1023).toNat := by
  have hlt64 : (e + 1023).toNat * 2 ^ 52 + (m - 2 ^ 52) < 2 ^ 64 :=
    lt_trans (ofPosNormal_word_lt e m he hm) (by decide)
  rw [Binary64.ofPosNormal_def, Binary64.biasedExp_def, Binary64.bits_ofBits, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hlt64, Nat.shiftRight_eq_div_pow]
  omega

@[simp, grind =]
theorem Binary64.mantissa_ofPosNormal (e : ℤ) (m : ℕ) (he : -1022 ≤ e ∧ e ≤ 1023)
    (hm : 2 ^ 52 ≤ m ∧ m < 2 ^ 53) :
    (Binary64.ofPosNormal e m he hm).mantissa = m - 2 ^ 52 := by
  have hlt64 : (e + 1023).toNat * 2 ^ 52 + (m - 2 ^ 52) < 2 ^ 64 :=
    lt_trans (ofPosNormal_word_lt e m he hm) (by decide)
  rw [Binary64.ofPosNormal_def, Binary64.mantissa_def, Binary64.bits_ofBits, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hlt64]
  omega

/-- Exact decoding identity `(Binary64.ofPosNormal e m he hm).toReal = m * 2 ^ (e - 52)`. -/
@[simp, grind =]
theorem Binary64.toReal_ofPosNormal (e : ℤ) (m : ℕ) (he : -1022 ≤ e ∧ e ≤ 1023)
    (hm : 2 ^ 52 ≤ m ∧ m < 2 ^ 53) :
    (Binary64.ofPosNormal e m he hm).toReal = (m : ℝ) * (2 : ℝ) ^ (e - 52) := by
  have hpn := Binary64.isPosNormal_ofPosNormal e m he hm
  rw [Binary64.toReal_of_isPosNormal hpn, Binary64.biasedExp_ofPosNormal,
    Binary64.mantissa_ofPosNormal, Nat.add_sub_of_le hm.1]
  have hexp : (((e + 1023).toNat : ℤ) - 1075) = e - 52 := by omega
  rw [hexp]

private lemma neg_xor_toNat (b : BitVec 64) :
    (b ^^^ (1 <<< 63)).toNat =
      if b.toNat < 2 ^ 63 then b.toNat + 2 ^ 63 else b.toNat - 2 ^ 63 := by
  have hb : b.toNat < 2 ^ 64 := b.isLt
  have h1 : ((1 : BitVec 64) <<< 63).toNat = 2 ^ 63 := by decide
  apply Nat.eq_of_testBit_eq
  intro i
  rw [BitVec.toNat_xor, Nat.testBit_xor]
  change (b.toNat.testBit i ^^ ((1 : BitVec 64) <<< 63).toNat.testBit i) = _
  rw [h1]
  by_cases hlt : b.toNat < 2 ^ 63
  · rw [ite_eq_left hlt]
    by_cases hi : i < 63
    · have htb_2 : (2 ^ 63).testBit i = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [htb_2, Bool.xor_false, Nat.testBit_eq_decide_div_mod_eq,
        Nat.testBit_eq_decide_div_mod_eq]
      have hdiv : (b.toNat + 2 ^ 63) / 2 ^ i = b.toNat / 2 ^ i + 2 ^ (63 - i) := by
        have hpow : 2 ^ 63 = 2 ^ (63 - i) * 2 ^ i := by rw [← pow_add]; congr 1; omega
        rw [hpow, Nat.add_mul_div_right _ _ (by positivity)]
      have heven : (2 ^ (63 - i)) % 2 = 0 := by
        obtain ⟨t, ht⟩ : ∃ t, 63 - i = t + 1 := ⟨62 - i, by omega⟩
        rw [ht, pow_succ]
        omega
      rw [hdiv]
      have hmod_eq : (b.toNat / 2 ^ i + 2 ^ (63 - i)) % 2 = b.toNat / 2 ^ i % 2 := by omega
      rw [hmod_eq]
    · rcases eq_or_lt_of_le (not_lt.mp hi) with rfl | hgt
      · have htb_2 : (2 ^ 63).testBit 63 = true := Nat.testBit_two_pow_self
        have htb_b : b.toNat.testBit 63 = false := Nat.testBit_lt_two_pow hlt
        have htb_sum : (b.toNat + 2 ^ 63).testBit 63 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_iff]
          omega
        rw [htb_b, htb_2, htb_sum]; rfl
      · have hge64 : 64 ≤ i := by omega
        have h1' : b.toNat < 2 ^ i := lt_of_lt_of_le hb (Nat.pow_le_pow_right (by norm_num) hge64)
        have h2' : 2 ^ 63 < 2 ^ i := Nat.pow_lt_pow_right (by norm_num) (by omega)
        have h3' : b.toNat + 2 ^ 63 < 2 ^ i :=
          lt_of_lt_of_le (by omega) (Nat.pow_le_pow_right (by norm_num) hge64)
        rw [Nat.testBit_lt_two_pow h1', Nat.testBit_lt_two_pow h2', Nat.testBit_lt_two_pow h3']
        rfl
  · rw [ite_eq_right hlt]
    have hge : 2 ^ 63 ≤ b.toNat := not_lt.mp hlt
    by_cases hi : i < 63
    · have htb_2 : (2 ^ 63).testBit i = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [htb_2, Bool.xor_false, Nat.testBit_eq_decide_div_mod_eq,
        Nat.testBit_eq_decide_div_mod_eq]
      have hpow : 2 ^ 63 = 2 ^ (63 - i) * 2 ^ i := by rw [← pow_add]; congr 1; omega
      have hdecomp : b.toNat = (b.toNat - 2 ^ 63) + 2 ^ (63 - i) * 2 ^ i := by omega
      conv_lhs => rw [hdecomp]
      rw [Nat.add_mul_div_right _ _ (by positivity)]
      have heven : (2 ^ (63 - i)) % 2 = 0 := by
        obtain ⟨t, ht⟩ : ∃ t, 63 - i = t + 1 := ⟨62 - i, by omega⟩
        rw [ht, pow_succ]; omega
      have hmod_eq : ((b.toNat - 2 ^ 63) / 2 ^ i + 2 ^ (63 - i)) % 2 =
          (b.toNat - 2 ^ 63) / 2 ^ i % 2 := by omega
      rw [hmod_eq]
    · rcases eq_or_lt_of_le (not_lt.mp hi) with rfl | hgt
      · have htb_2 : (2 ^ 63).testBit 63 = true := Nat.testBit_two_pow_self
        have htb_b : b.toNat.testBit 63 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_iff]; omega
        have htb_diff : (b.toNat - 2 ^ 63).testBit 63 = false :=
          Nat.testBit_lt_two_pow (by omega)
        rw [htb_b, htb_2, htb_diff]; rfl
      · have hge64 : 64 ≤ i := by omega
        have h1' : b.toNat < 2 ^ i := lt_of_lt_of_le hb (Nat.pow_le_pow_right (by norm_num) hge64)
        have h2' : 2 ^ 63 < 2 ^ i := Nat.pow_lt_pow_right (by norm_num) (by omega)
        have h3' : b.toNat - 2 ^ 63 < 2 ^ i := lt_of_le_of_lt (Nat.sub_le _ _) h1'
        rw [Nat.testBit_lt_two_pow h1', Nat.testBit_lt_two_pow h2', Nat.testBit_lt_two_pow h3']
        rfl

@[simp, grind =]
theorem Binary64.sign_neg (x : Binary64) : x.neg.sign = !x.sign := by
  have hb : x.bits.toNat < 2 ^ 64 := x.bits.isLt
  have hxor := neg_xor_toNat x.bits
  cases hs : x.sign
  · have hlt : x.bits.toNat < 2 ^ 63 := (Binary64.sign_eq_false_iff x).mp hs
    rw [Bool.not_false, Binary64.sign_eq_true_iff, Binary64.bits_neg, hxor, ite_eq_left hlt]
    omega
  · have hge : 2 ^ 63 ≤ x.bits.toNat := (Binary64.sign_eq_true_iff x).mp hs
    rw [Bool.not_true, Binary64.sign_eq_false_iff, Binary64.bits_neg, hxor,
      ite_eq_right (by omega)]
    omega

@[simp, grind =]
theorem Binary64.biasedExp_neg (x : Binary64) : x.neg.biasedExp = x.biasedExp := by
  have hb : x.bits.toNat < 2 ^ 64 := x.bits.isLt
  rw [Binary64.biasedExp_def, Binary64.biasedExp_def, Binary64.bits_neg, neg_xor_toNat,
    Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  split_ifs <;> omega

@[simp, grind =]
theorem Binary64.mantissa_neg (x : Binary64) : x.neg.mantissa = x.mantissa := by
  have hb : x.bits.toNat < 2 ^ 64 := x.bits.isLt
  rw [Binary64.mantissa_def, Binary64.mantissa_def, Binary64.bits_neg, neg_xor_toNat]
  split_ifs <;> omega

/-- Sign-bit negation preserves normality of a `Binary64` word. -/
@[grind =]
theorem Binary64.isNormal_neg (x : Binary64) : x.neg.isNormal ↔ x.isNormal := by
  simp

@[simp, grind =]
theorem Binary64.toReal_neg (x : Binary64) : x.neg.toReal = -x.toReal := by
  have hsign : (if !x.sign then (-1 : ℝ) else 1) = -(if x.sign then (-1 : ℝ) else 1) := by
    cases x.sign <;> norm_num
  rw [Binary64.toReal_def, Binary64.toReal_def, Binary64.biasedExp_neg, Binary64.mantissa_neg,
    Binary64.sign_neg, hsign]
  split_ifs <;> ring

end GridAndBits

/-! ### IEEE-754 `Binary64` round-to-nearest-even and elementary operations -/

section Rounding

/-- IEEE-754 `Binary64` round-to-nearest-even projection on the normal range: maps `r` to
`Binary64.ofBits 0` when `rnBinade 53 r = 0` or `|rnBinade 53 r|` lies outside the normal
`Binary64` range `[2 ^ (-1022), 2 ^ 1024)`, and otherwise packs the exact sign, biased exponent,
and 52-bit trailing significand of `rnBinade 53 r`. -/
noncomputable def Binary64.rn (r : ℝ) : Binary64 :=
  let y := rnBinade 53 r
  if y = 0 then Binary64.ofBits 0
  else if he : -1022 ≤ binadeExponent y ∧ binadeExponent y ≤ 1023 then
    let e := binadeExponent y
    let m := (roundEven (|y| / (2 : ℝ) ^ (e - 52))).natAbs
    if hm : 2 ^ 52 ≤ m ∧ m < 2 ^ 53 then
      if 0 < y then Binary64.ofPosNormal e m he hm
      else (Binary64.ofPosNormal e m he hm).neg
    else Binary64.ofBits 0
  else Binary64.ofBits 0

theorem Binary64.rn_def (r : ℝ) :
    Binary64.rn r =
      let y := rnBinade 53 r
      if y = 0 then Binary64.ofBits 0
      else if he : -1022 ≤ binadeExponent y ∧ binadeExponent y ≤ 1023 then
        let e := binadeExponent y
        let m := (roundEven (|y| / (2 : ℝ) ^ (e - 52))).natAbs
        if hm : 2 ^ 52 ≤ m ∧ m < 2 ^ 53 then
          if 0 < y then Binary64.ofPosNormal e m he hm
          else (Binary64.ofPosNormal e m he hm).neg
        else Binary64.ofBits 0
      else Binary64.ofBits 0 := by rfl

@[simp, grind =]
theorem Binary64.rn_zero : Binary64.rn 0 = Binary64.ofBits 0 := by
  simp [Binary64.rn_def]

/-- IEEE-754 `Binary64` fused multiply-add `fma(a, b, c) = rn(a * b + c)` with a single rounding. -/
noncomputable def Binary64.rnFma (a b c : Binary64) : Binary64 :=
  Binary64.rn (a.toReal * b.toReal + c.toReal)

theorem Binary64.rnFma_def (a b c : Binary64) :
    Binary64.rnFma a b c = Binary64.rn (a.toReal * b.toReal + c.toReal) := by rfl

/-- IEEE-754 `Binary64` rounded multiplication `rn(a * b)`. -/
noncomputable def Binary64.rnMul (a b : Binary64) : Binary64 :=
  Binary64.rn (a.toReal * b.toReal)

theorem Binary64.rnMul_def (a b : Binary64) :
    Binary64.rnMul a b = Binary64.rn (a.toReal * b.toReal) := by rfl

/-- IEEE-754 `Binary64` rounded division `rn(a / b)`. -/
noncomputable def Binary64.rnDiv (a b : Binary64) : Binary64 :=
  Binary64.rn (a.toReal / b.toReal)

theorem Binary64.rnDiv_def (a b : Binary64) :
    Binary64.rnDiv a b = Binary64.rn (a.toReal / b.toReal) := by rfl

/-- IEEE-754 `Binary64` rounded addition `rn(a + b)`. -/
noncomputable def Binary64.rnAdd (a b : Binary64) : Binary64 :=
  Binary64.rn (a.toReal + b.toReal)

theorem Binary64.rnAdd_def (a b : Binary64) :
    Binary64.rnAdd a b = Binary64.rn (a.toReal + b.toReal) := by rfl

/-- IEEE-754 `Binary64` rounded subtraction `rn(a - b)`. -/
noncomputable def Binary64.rnSub (a b : Binary64) : Binary64 :=
  Binary64.rn (a.toReal - b.toReal)

theorem Binary64.rnSub_def (a b : Binary64) :
    Binary64.rnSub a b = Binary64.rn (a.toReal - b.toReal) := by rfl

private lemma binadeExponent_bounds_of_abs_in_normal_range {y : ℝ}
    (hlo : (2 : ℝ) ^ (-1022 : ℤ) ≤ |y|) (hhi : |y| < (2 : ℝ) ^ (1024 : ℤ)) :
    -1022 ≤ binadeExponent y ∧ binadeExponent y ≤ 1023 := by
  have hy_pos : 0 < |y| := lt_of_lt_of_le (by positivity) hlo
  have hy_ne : y ≠ 0 := abs_ne_zero.mp hy_pos.ne'
  have hlt1 := abs_lt_zpow_binadeExponent_add_one hy_ne
  have hle1 := zpow_binadeExponent_le_abs hy_ne
  have he_lo : (-1022 : ℤ) < binadeExponent y + 1 :=
    (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp (lt_of_le_of_lt hlo hlt1)
  have he_hi : binadeExponent y < (1024 : ℤ) :=
    (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp (lt_of_le_of_lt hle1 hhi)
  omega

/-- Whenever `rnBinade 53 r` is `0` or lies in the normal `Binary64` magnitude range
`[2 ^ (-1022), 2 ^ 1024)`, `(Binary64.rn r).toReal = rnBinade 53 r`, and when nonzero in that
range `(Binary64.rn r).isNormal` holds. -/
theorem Binary64.toReal_rn_eq_rnBinade {r : ℝ}
    (hr : rnBinade 53 r = 0 ∨
      ((2 : ℝ) ^ (-1022 : ℤ) ≤ |rnBinade 53 r| ∧ |rnBinade 53 r| < (2 : ℝ) ^ (1024 : ℤ))) :
    (Binary64.rn r).toReal = rnBinade 53 r ∧
      (rnBinade 53 r ≠ 0 → (Binary64.rn r).isNormal) := by
  set y := rnBinade 53 r with hy_def
  rcases hr with hy0 | ⟨hlo, hhi⟩
  · refine ⟨?_, fun hne ↦ absurd hy0 hne⟩
    simp [Binary64.rn_def, ← hy_def, hy0]
  · have hy_pos : 0 < |y| := lt_of_lt_of_le (by positivity) hlo
    have hy_ne : y ≠ 0 := abs_ne_zero.mp hy_pos.ne'
    have he : -1022 ≤ binadeExponent y ∧ binadeExponent y ≤ 1023 :=
      binadeExponent_bounds_of_abs_in_normal_range hlo hhi
    have hy_bf : IsBinaryFloat 53 y := isBinaryFloat_rnBinade (by omega) r
    have habs_bf : IsBinaryFloat 53 |y| := by
      rcases le_or_gt 0 y with hnn | hneg
      · rwa [abs_of_nonneg hnn]
      · rw [abs_of_neg hneg]; exact hy_bf.neg
    have hfix : rnBinade 53 |y| = |y| := rnBinade_eq_self_of_isBinaryFloat (by omega) habs_bf
    set e := binadeExponent y
    have hexp_abs : binadeExponent |y| = e := binadeExponent_abs y
    have hul_eq : binadeUlp 53 |y| = (2 : ℝ) ^ (e - 52) := by
      rw [binadeUlp_of_ne_zero 53 hy_pos.ne', hexp_abs]
      congr 1; omega
    rw [rnBinade_of_ne_zero 53 hy_pos.ne', hul_eq] at hfix
    set z : ℤ := roundEven (|y| / (2 : ℝ) ^ (e - 52))
    have hu_pos : (0 : ℝ) < (2 : ℝ) ^ (e - 52) := by positivity
    have h2ne : (2 : ℝ) ≠ 0 := by norm_num
    have hz_pos : 0 < z := by
      have : (0 : ℝ) < (z : ℝ) := by
        refine pos_of_mul_pos_left (by rwa [hfix]) hu_pos.le
      exact_mod_cast this
    set m : ℕ := z.natAbs
    have hm_cast : (m : ℝ) = (z : ℝ) := by
      have : (m : ℤ) = z := Int.natAbs_of_nonneg hz_pos.le
      exact_mod_cast this
    have hm : 2 ^ 52 ≤ m ∧ m < 2 ^ 53 := by
      have hlo_e : (2 : ℝ) ^ e ≤ |y| := zpow_binadeExponent_le_abs hy_ne
      have hhi_e : |y| < (2 : ℝ) ^ (e + 1) := abs_lt_zpow_binadeExponent_add_one hy_ne
      have h1 : ((2 ^ 52 : ℕ) : ℝ) * (2 : ℝ) ^ (e - 52) = (2 : ℝ) ^ e := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, ← zpow_add₀ h2ne]; congr 1; omega
      have h2 : ((2 ^ 53 : ℕ) : ℝ) * (2 : ℝ) ^ (e - 52) = (2 : ℝ) ^ (e + 1) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, ← zpow_add₀ h2ne]; congr 1; omega
      have hm_lo_r : ((2 ^ 52 : ℕ) : ℝ) ≤ (m : ℝ) :=
        le_of_mul_le_mul_right (by rw [h1, hm_cast, hfix]; exact hlo_e) hu_pos
      have hm_hi_r : (m : ℝ) < ((2 ^ 53 : ℕ) : ℝ) :=
        lt_of_mul_lt_mul_right (by rw [h2, hm_cast, hfix]; exact hhi_e) hu_pos.le
      exact ⟨by exact_mod_cast hm_lo_r, by exact_mod_cast hm_hi_r⟩
    have hrn_eq : Binary64.rn r =
        if 0 < y then Binary64.ofPosNormal e m he hm
        else (Binary64.ofPosNormal e m he hm).neg := by
      rw [Binary64.rn_def]
      dsimp only
      rw [← hy_def, ite_eq_right hy_ne, dite_eq_left he]
      change (if hm' : 2 ^ 52 ≤ m ∧ m < 2 ^ 53 then
          if 0 < y then Binary64.ofPosNormal e m he hm'
          else (Binary64.ofPosNormal e m he hm').neg
        else Binary64.ofBits 0) = _
      rw [dite_eq_left hm]
    rw [hrn_eq]
    by_cases hy_gt : 0 < y
    · rw [ite_eq_left hy_gt]
      refine ⟨?_, fun _ ↦ (Binary64.isPosNormal_ofPosNormal e m he hm).2⟩
      rw [Binary64.toReal_ofPosNormal, hm_cast, hfix, abs_of_pos hy_gt]
    · rw [ite_eq_right hy_gt]
      have hy_lt : y < 0 := lt_of_le_of_ne (not_lt.mp hy_gt) hy_ne
      refine ⟨?_, fun _ ↦ ?_⟩
      · rw [Binary64.toReal_neg, Binary64.toReal_ofPosNormal, hm_cast, hfix, abs_of_neg hy_lt,
          neg_neg]
      · rw [Binary64.isNormal_neg]
        exact (Binary64.isPosNormal_ofPosNormal e m he hm).2

/-- Non-vacuity witness: there exists a positive normal `Binary64` word with nontrivial mantissa
decoding to `3 / 2`. -/
theorem Binary64.exists_isPosNormal_toReal :
    ∃ x : Binary64, x.isPosNormal ∧ x.mantissa ≠ 0 ∧ x.toReal = 3 / 2 := by
  have he : (-1022 : ℤ) ≤ 0 ∧ (0 : ℤ) ≤ 1023 := by omega
  have hm : 2 ^ 52 ≤ 3 * 2 ^ 51 ∧ 3 * 2 ^ 51 < 2 ^ 53 := by omega
  refine ⟨Binary64.ofPosNormal 0 (3 * 2 ^ 51) he hm,
    Binary64.isPosNormal_ofPosNormal 0 (3 * 2 ^ 51) he hm, ?_, ?_⟩
  · rw [Binary64.mantissa_ofPosNormal]
    omega
  · rw [Binary64.toReal_ofPosNormal]
    norm_num

end Rounding

/-! ### Computable exact rational rounding and bridge to `ℝ` -/

section RationalRounding

/-- Computable IEEE-754 round-to-nearest-even from `ℚ` to `ℤ`, breaking half-integer ties toward
the even integer. -/
def roundEvenRat (q : ℚ) : ℤ :=
  if Int.fract q < 1 / 2 then ⌊q⌋
  else if 1 / 2 < Int.fract q then ⌊q⌋ + 1
  else if ⌊q⌋ % 2 = 0 then ⌊q⌋ else ⌊q⌋ + 1

theorem roundEvenRat_def (q : ℚ) :
    roundEvenRat q =
      if Int.fract q < 1 / 2 then ⌊q⌋
      else if 1 / 2 < Int.fract q then ⌊q⌋ + 1
      else if ⌊q⌋ % 2 = 0 then ⌊q⌋ else ⌊q⌋ + 1 := by rfl

/-- `roundEvenRat q` agrees identically with `roundEven (q : ℝ)` for every `q : ℚ`. -/
@[simp, grind =]
theorem roundEvenRat_eq_roundEven (q : ℚ) : roundEvenRat q = roundEven (q : ℝ) := by
  have hhalf : ((1 / 2 : ℚ) : ℝ) = (1 / 2 : ℝ) := by norm_num
  have hlt1 : Int.fract (q : ℝ) < 1 / 2 ↔ Int.fract q < 1 / 2 := by
    rw [← Rat.cast_fract (α := ℝ), ← hhalf, Rat.cast_lt]
  have hlt2 : 1 / 2 < Int.fract (q : ℝ) ↔ 1 / 2 < Int.fract q := by
    rw [← Rat.cast_fract (α := ℝ), ← hhalf, Rat.cast_lt]
  rw [roundEvenRat_def, roundEven_def, Rat.floor_cast]
  by_cases h1 : Int.fract q < 1 / 2
  · rw [ite_eq_left h1, ite_eq_left (hlt1.mpr h1)]
  · rw [ite_eq_right h1, ite_eq_right (mt hlt1.mp h1)]
    by_cases h2 : 1 / 2 < Int.fract q
    · rw [ite_eq_left h2, ite_eq_left (hlt2.mpr h2)]
    · rw [ite_eq_right h2, ite_eq_right (mt hlt2.mp h2)]

/-- Computable dyadic binade exponent `⌊log₂ |q|⌋` on `ℚ` (returning `0` at `q = 0`). -/
def binadeExponentRat (q : ℚ) : ℤ := Int.log 2 |q|

theorem binadeExponentRat_def (q : ℚ) : binadeExponentRat q = Int.log 2 |q| := by rfl

@[simp, grind =]
theorem binadeExponentRat_zero : binadeExponentRat 0 = 0 := by
  simp [binadeExponentRat_def]

@[simp, grind =]
theorem binadeExponentRat_neg (q : ℚ) : binadeExponentRat (-q) = binadeExponentRat q := by
  simp [binadeExponentRat_def]

@[simp, grind =]
theorem binadeExponentRat_abs (q : ℚ) : binadeExponentRat |q| = binadeExponentRat q := by
  simp [binadeExponentRat_def]

/-- For every nonzero rational `q ≠ 0`, `binadeExponentRat q = binadeExponent (q : ℝ)`. -/
theorem binadeExponentRat_eq {q : ℚ} (hq : q ≠ 0) :
    binadeExponentRat q = binadeExponent (q : ℝ) := by
  have hq_pos : (0 : ℚ) < |q| := abs_pos.mpr hq
  have hr_ne : (q : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hq
  have h1lt2 : 1 < 2 := by decide
  have hlo_q : (2 : ℚ) ^ Int.log 2 |q| ≤ |q| := Int.zpow_log_le_self h1lt2 hq_pos
  have hhi_q : |q| < (2 : ℚ) ^ (Int.log 2 |q| + 1) := Int.lt_zpow_succ_log_self h1lt2 |q|
  have hlo_r : (2 : ℝ) ^ Int.log 2 |q| ≤ |(q : ℝ)| := by
    have : (((2 : ℚ) ^ Int.log 2 |q| : ℚ) : ℝ) ≤ ((|q| : ℚ) : ℝ) := Rat.cast_le.mpr hlo_q
    simpa using this
  have hhi_r : |(q : ℝ)| < (2 : ℝ) ^ (Int.log 2 |q| + 1) := by
    have : ((|q| : ℚ) : ℝ) < (((2 : ℚ) ^ (Int.log 2 |q| + 1) : ℚ) : ℝ) := Rat.cast_lt.mpr hhi_q
    simpa using this
  symm
  rw [binadeExponent_eq_iff hr_ne, binadeExponentRat_def]
  exact ⟨hlo_r, hhi_r⟩

/-- `binadeExponentRat q` agrees with `binadeExponent (q : ℝ)` for every `q : ℚ`. -/
@[grind =]
theorem binadeExponentRat_eq_all (q : ℚ) : binadeExponentRat q = binadeExponent (q : ℝ) := by
  by_cases hq : q = 0
  · subst hq; simp
  · exact binadeExponentRat_eq hq

/-- Computable rational ULP spacing `2 ^ (binadeExponentRat q + 1 - p)`
(returning `0` at `q = 0`). -/
def binadeUlpRat (p : ℕ) (q : ℚ) : ℚ :=
  if q = 0 then 0 else (2 : ℚ) ^ (binadeExponentRat q + 1 - (p : ℤ))

theorem binadeUlpRat_def (p : ℕ) (q : ℚ) :
    binadeUlpRat p q = if q = 0 then 0 else (2 : ℚ) ^ (binadeExponentRat q + 1 - (p : ℤ)) := by
  rfl

@[simp, grind =]
theorem binadeUlpRat_cast_eq (p : ℕ) (q : ℚ) :
    ((binadeUlpRat p q : ℚ) : ℝ) = binadeUlp p (q : ℝ) := by
  by_cases hq : q = 0
  · subst hq; simp [binadeUlpRat_def]
  · have hr : (q : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hq
    rw [binadeUlpRat_def, ite_eq_right hq, binadeUlp_of_ne_zero p hr, binadeExponentRat_eq hq]
    push_cast
    rfl

/-- Computable exact IEEE-754 round-to-nearest-even projection on `ℚ` at radix-2 precision `p`. -/
def rnBinadeRat (p : ℕ) (q : ℚ) : ℚ :=
  if q = 0 then 0 else (roundEvenRat (q / binadeUlpRat p q) : ℚ) * binadeUlpRat p q

theorem rnBinadeRat_def (p : ℕ) (q : ℚ) :
    rnBinadeRat p q =
      if q = 0 then 0 else (roundEvenRat (q / binadeUlpRat p q) : ℚ) * binadeUlpRat p q := by rfl

@[simp, grind =]
theorem rnBinadeRat_zero (p : ℕ) : rnBinadeRat p 0 = 0 := by
  simp [rnBinadeRat_def]

/-- Exact cast bridge between computable rational rounding `rnBinadeRat` and real rounding
`rnBinade` for every precision `p : ℕ` and rational `q : ℚ`. -/
@[simp, grind =]
theorem rnBinadeRat_cast_eq (p : ℕ) (q : ℚ) :
    ((rnBinadeRat p q : ℚ) : ℝ) = rnBinade p (q : ℝ) := by
  by_cases hq : q = 0
  · subst hq; simp
  · have hr : (q : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hq
    rw [rnBinadeRat_def, ite_eq_right hq, rnBinade_of_ne_zero p hr]
    push_cast
    rw [roundEvenRat_eq_roundEven, Rat.cast_div, binadeUlpRat_cast_eq]

/-- Computable rational fused multiply-add `rnBinadeRat p (a * b + c)`. -/
def rnFmaRat (p : ℕ) (a b c : ℚ) : ℚ := rnBinadeRat p (a * b + c)

theorem rnFmaRat_def (p : ℕ) (a b c : ℚ) : rnFmaRat p a b c = rnBinadeRat p (a * b + c) := by rfl

/-- Exact cast bridge for computable rational fused multiply-add `rnFmaRat`. -/
@[simp, grind =]
theorem rnFmaRat_cast_eq (p : ℕ) (a b c : ℚ) :
    ((rnFmaRat p a b c : ℚ) : ℝ) = rnBinade p ((a : ℝ) * (b : ℝ) + (c : ℝ)) := by
  rw [rnFmaRat_def, rnBinadeRat_cast_eq]
  push_cast
  rfl

/-- Computable rational rounded division `rnBinadeRat p (a / b)`. -/
def rnDivRat (p : ℕ) (a b : ℚ) : ℚ := rnBinadeRat p (a / b)

theorem rnDivRat_def (p : ℕ) (a b : ℚ) : rnDivRat p a b = rnBinadeRat p (a / b) := by rfl

/-- Exact cast bridge for computable rational rounded division `rnDivRat`. -/
@[simp, grind =]
theorem rnDivRat_cast_eq (p : ℕ) (a b : ℚ) :
    ((rnDivRat p a b : ℚ) : ℝ) = rnBinade p ((a : ℝ) / (b : ℝ)) := by
  rw [rnDivRat_def, rnBinadeRat_cast_eq]
  push_cast
  rfl

/-- Concrete IEEE-754 binary64 ties-to-even sanity witness on `ℚ`:
`rnBinadeRat 53 (1 + 2 ^ (-53)) = 1`. -/
theorem rnBinadeRat_binary64_one_add_two_zpow_neg_53 :
    rnBinadeRat 53 (1 + (2 : ℚ) ^ (-53 : ℤ)) = 1 := by
  apply Rat.cast_injective (α := ℝ)
  rw [rnBinadeRat_cast_eq]
  push_cast
  rw [← binary64UnitRoundoff_eq, binary64UnitRoundoff_def]
  exact rnBinade_one_add_eq_one_of_le (by omega) (unitRoundoff_pos 53).le le_rfl

end RationalRounding

end FloatingPoint
