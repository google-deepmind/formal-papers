module

public import PaperLib.Analysis.Calculus.SignedDigit.Basic

import Mathlib.Data.Stream.Init

/-!
# Constructive Signed-Digit Arithmetic on `PaperLib.Real.CoI`

This module implements constructive stream-level arithmetic operations on binary signed-digit
representations (`Stream' PaperLib.Real.SignedDigit`) and proves both their exact denotational
correctness with respect to `PaperLib.Real.evalSignedDigit` and closure of the coinductive interval
`PaperLib.Real.CoI`:

1. **Constants, negation, and digit scaling**: constant streams `PaperLib.Real.coIZeroStream`,
   `PaperLib.Real.coIOneStream`, `PaperLib.Real.coINegOneStream`, digitwise negation
   `PaperLib.Real.coINegStream`, and signed-digit scaling `PaperLib.Real.coISdMulStream`, yielding
   `PaperLib.Real.coI_neg` and `PaperLib.Real.coI_sdMul`.
2. **Unit-shift and doubling transformers**: corecursive unit shifts
   `PaperLib.Real.coIShiftPlusOneStream` (on `[-1, 0]`) and
   `PaperLib.Real.coIShiftMinusOneStream` (on `[0, 1]`), and the doubling stream transformer
   `PaperLib.Real.coIDoubleStream` (on `[-1 / 2, 1 / 2]`).
3. **Constructive signed-digit average**: carry-propagating online average
   `PaperLib.Real.coIAvgStream` (using integer carries in `[-2, 2]`), proved via
   `PaperLib.Real.evalSignedDigit_strCoRec_of_abs_le_one`, yielding `PaperLib.Real.coI_average`.
4. **Constructive signed-digit division**: 4-digit lookahead division
   `PaperLib.Real.coIDivStream` (computing `x / y` on `|x| ≤ y` and `1 / 4 ≤ y`), yielding
   `PaperLib.Real.coI_div`.
5. **Non-vacuity and sharpness witnesses**: concrete stream evaluations for
   `PaperLib.Real.coIAvgStream` and `PaperLib.Real.coIDivStream`, together with counterexamples
   demonstrating necessity of `|x| ≤ y`, `0 < y`, and the `1 / 4 ≤ evalSignedDigit v` denominator
   lower bound.

## Main definitions

- `PaperLib.Real.coIZeroStream`, `PaperLib.Real.coIOneStream`, `PaperLib.Real.coINegOneStream`,
  `PaperLib.Real.coINegStream`, `PaperLib.Real.coISdMulStream`: constant streams, digitwise
  negation, and signed-digit scaling.
- `PaperLib.Real.coIShiftPlusOneStep`, `PaperLib.Real.coIShiftPlusOneStream`,
  `PaperLib.Real.coIShiftMinusOneStep`, `PaperLib.Real.coIShiftMinusOneStream`,
  `PaperLib.Real.coIDoubleStream`: corecursive unit-shift and doubling transformers.
- `PaperLib.Real.coIAvgStep`, `PaperLib.Real.coIAvgStream`: carry-propagating online average.
- `PaperLib.Real.coIDivStep`, `PaperLib.Real.coIDivStream`: 4-digit lookahead division.

## Main results

- `PaperLib.Real.coI_neg`, `PaperLib.Real.coI_sdMul`: closure of `PaperLib.Real.CoI` under negation
  and signed-digit scaling.
- `PaperLib.Real.evalSignedDigit_coIShiftPlusOneStream`, `PaperLib.Real.coI_shiftPlusOne`,
  `PaperLib.Real.evalSignedDigit_coIShiftMinusOneStream`, `PaperLib.Real.coI_shiftMinusOne`,
  `PaperLib.Real.evalSignedDigit_coIDoubleStream`, `PaperLib.Real.coI_double`: correctness and
  closure for unit shifts and doubling.
- `PaperLib.Real.evalSignedDigit_coIAvgStream`, `PaperLib.Real.coI_average`: correctness and
  midpoint closure for constructive averaging.
- `PaperLib.Real.evalSignedDigit_coIDivStream`, `PaperLib.Real.coI_div`: correctness and guarded
  quotient closure for constructive division.
- `PaperLib.Real.evalSignedDigit_coIAvgStream_one_zero`,
  `PaperLib.Real.evalSignedDigit_coIDivStream_half_three_quarters`,
  `PaperLib.Real.not_div_mem_coI_of_not_abs_le`,
  `PaperLib.Real.not_div_mem_coI_of_not_abs_le_neg`,
  `PaperLib.Real.exists_coIDivStream_ne_of_zero_denom`,
  `PaperLib.Real.exists_coIDivStream_ne_of_pos_lt_quarter`: concrete evaluations and sharpness
  counterexamples.

## References

- U. Berger, *From coinductive proofs to exact real arithmetic: theory and applications*,
  Logical Methods in Computer Science **7** (2011), no. 1, DOI: `10.2168/lmcs-7(1:8)2011`.
- R. M. Dudley, *Real Analysis and Probability*, Cambridge University Press, 2002,
  DOI: `10.1017/cbo9780511755347`.
* Franziskus Wiesnet, Nils Köpp, *Limits of real numbers in the binary signed digit
  representation*, arXiv:2103.15702 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Real

open scoped Stream'

/-! ### Constants, negation, and digit scaling -/

section ConstantsAndScaling

/-- Constant signed-digit stream representing `0`. -/
@[expose] def coIZeroStream : Stream' SignedDigit :=
  Stream'.const .zero

/-- Definitional expansion of `PaperLib.Real.coIZeroStream`. -/
lemma coIZeroStream_def : coIZeroStream = Stream'.const .zero :=
  rfl

/-- Head digit of `PaperLib.Real.coIZeroStream` is `0`. -/
@[simp]
lemma head_coIZeroStream : coIZeroStream.head = .zero :=
  rfl

/-- Tail of `PaperLib.Real.coIZeroStream` is `PaperLib.Real.coIZeroStream`. -/
@[simp]
lemma tail_coIZeroStream : coIZeroStream.tail = coIZeroStream :=
  rfl

/-- `PaperLib.Real.coIZeroStream` evaluates to `0`. -/
@[simp]
lemma evalSignedDigit_coIZeroStream : evalSignedDigit coIZeroStream = 0 := by
  simp [coIZeroStream_def]

/-- Constant signed-digit stream representing `1`. -/
@[expose] def coIOneStream : Stream' SignedDigit :=
  Stream'.const .one

/-- Definitional expansion of `PaperLib.Real.coIOneStream`. -/
lemma coIOneStream_def : coIOneStream = Stream'.const .one :=
  rfl

/-- Head digit of `PaperLib.Real.coIOneStream` is `1`. -/
@[simp]
lemma head_coIOneStream : coIOneStream.head = .one :=
  rfl

/-- Tail of `PaperLib.Real.coIOneStream` is `PaperLib.Real.coIOneStream`. -/
@[simp]
lemma tail_coIOneStream : coIOneStream.tail = coIOneStream :=
  rfl

/-- `PaperLib.Real.coIOneStream` evaluates to `1`. -/
@[simp]
lemma evalSignedDigit_coIOneStream : evalSignedDigit coIOneStream = 1 := by
  simp [coIOneStream_def]

/-- Constant signed-digit stream representing `-1`. -/
@[expose] def coINegOneStream : Stream' SignedDigit :=
  Stream'.const .negOne

/-- Definitional expansion of `PaperLib.Real.coINegOneStream`. -/
lemma coINegOneStream_def : coINegOneStream = Stream'.const .negOne :=
  rfl

/-- Head digit of `PaperLib.Real.coINegOneStream` is `-1`. -/
@[simp]
lemma head_coINegOneStream : coINegOneStream.head = .negOne :=
  rfl

/-- Tail of `PaperLib.Real.coINegOneStream` is `PaperLib.Real.coINegOneStream`. -/
@[simp]
lemma tail_coINegOneStream : coINegOneStream.tail = coINegOneStream :=
  rfl

/-- `PaperLib.Real.coINegOneStream` evaluates to `-1`. -/
@[simp]
lemma evalSignedDigit_coINegOneStream : evalSignedDigit coINegOneStream = -1 := by
  simp [coINegOneStream_def]

/-- Digitwise negation of a signed-digit stream. -/
@[expose] def coINegStream (u : Stream' SignedDigit) : Stream' SignedDigit :=
  u.map SignedDigit.neg

/-- Definitional expansion of `PaperLib.Real.coINegStream`. -/
lemma coINegStream_def (u : Stream' SignedDigit) : coINegStream u = u.map SignedDigit.neg :=
  rfl

/-- Head digit of `PaperLib.Real.coINegStream u`. -/
@[simp]
lemma head_coINegStream (u : Stream' SignedDigit) : (coINegStream u).head = u.head.neg :=
  rfl

/-- Tail stream of `PaperLib.Real.coINegStream u`. -/
@[simp]
lemma tail_coINegStream (u : Stream' SignedDigit) : (coINegStream u).tail = coINegStream u.tail :=
  rfl

/-- Prepending a digit commutes with `PaperLib.Real.coINegStream`. -/
@[simp]
lemma coINegStream_cons (d : SignedDigit) (u : Stream' SignedDigit) :
    coINegStream (d :: u) = d.neg :: coINegStream u := by
  ext n
  cases n <;> rfl

/-- `PaperLib.Real.coINegStream` is an involution. -/
@[simp]
lemma coINegStream_coINegStream (u : Stream' SignedDigit) :
    coINegStream (coINegStream u) = u := by
  ext n
  simp [coINegStream_def]

/-- `PaperLib.Real.coINegStream` negates the evaluated real number. -/
@[simp]
lemma evalSignedDigit_coINegStream (u : Stream' SignedDigit) :
    evalSignedDigit (coINegStream u) = -evalSignedDigit u :=
  evalSignedDigit_map_neg u

/-- `PaperLib.Real.CoI` is closed under negation. -/
theorem coI_neg {x : ℝ} (hx : x ∈ CoI) : -x ∈ CoI := by
  obtain ⟨u, rfl⟩ := mem_coI_iff_exists_evalSignedDigit.mp hx
  rw [← evalSignedDigit_coINegStream u]
  exact evalSignedDigit_mem_coI _

/-- Multiplication of a signed-digit stream by a single signed digit. -/
@[expose] def coISdMulStream (d : SignedDigit) (u : Stream' SignedDigit) : Stream' SignedDigit :=
  match d with
  | .negOne => coINegStream u
  | .zero => coIZeroStream
  | .one => u

/-- Scaling a stream by `-1` yields `PaperLib.Real.coINegStream`. -/
@[simp]
lemma coISdMulStream_negOne (u : Stream' SignedDigit) :
    coISdMulStream .negOne u = coINegStream u :=
  rfl

/-- Scaling a stream by `0` yields `PaperLib.Real.coIZeroStream`. -/
@[simp]
lemma coISdMulStream_zero (u : Stream' SignedDigit) :
    coISdMulStream .zero u = coIZeroStream :=
  rfl

/-- Scaling a stream by `1` is the identity. -/
@[simp]
lemma coISdMulStream_one (u : Stream' SignedDigit) : coISdMulStream .one u = u :=
  rfl

/-- `PaperLib.Real.coISdMulStream d u` evaluates to
`d.toReal * PaperLib.Real.evalSignedDigit u`. -/
@[simp]
lemma evalSignedDigit_coISdMulStream (d : SignedDigit) (u : Stream' SignedDigit) :
    evalSignedDigit (coISdMulStream d u) = d.toReal * evalSignedDigit u := by
  cases d <;> simp

/-- `PaperLib.Real.CoI` is closed under multiplication by any signed digit. -/
theorem coI_sdMul {x : ℝ} (hx : x ∈ CoI) (d : SignedDigit) : d.toReal * x ∈ CoI := by
  obtain ⟨u, rfl⟩ := mem_coI_iff_exists_evalSignedDigit.mp hx
  rw [← evalSignedDigit_coISdMulStream d u]
  exact evalSignedDigit_mem_coI _

end ConstantsAndScaling

/-! ### Unit-shift and doubling stream transformers -/

section ShiftAndDouble

/-- Corecursive step coalgebra for adding `1` to a signed-digit stream representing a value in
`[-1, 0]`. -/
@[expose] def coIShiftPlusOneStep (u : Stream' SignedDigit) :
    SignedDigit × (Stream' SignedDigit ⊕ Stream' SignedDigit) :=
  match u.head with
  | .negOne => (.one, .inl u.tail)
  | .zero => (.one, .inr u.tail)
  | .one => (.one, .inl coIOneStream)

/-- Definitional expansion of `PaperLib.Real.coIShiftPlusOneStep`. -/
lemma coIShiftPlusOneStep_def (u : Stream' SignedDigit) :
    coIShiftPlusOneStep u =
      match u.head with
      | .negOne => (.one, .inl u.tail)
      | .zero => (.one, .inr u.tail)
      | .one => (.one, .inl coIOneStream) :=
  rfl

/-- Stream transformer adding `1` to a signed-digit stream whose evaluation lies in `[-1, 0]`. -/
@[expose] def coIShiftPlusOneStream (u : Stream' SignedDigit) : Stream' SignedDigit :=
  strCoRec u coIShiftPlusOneStep

/-- Definitional expansion of `PaperLib.Real.coIShiftPlusOneStream`. -/
lemma coIShiftPlusOneStream_def (u : Stream' SignedDigit) :
    coIShiftPlusOneStream u = strCoRec u coIShiftPlusOneStep :=
  rfl

/-- Head digit of `PaperLib.Real.coIShiftPlusOneStream u` is always `1`. -/
@[simp]
lemma head_coIShiftPlusOneStream (u : Stream' SignedDigit) :
    (coIShiftPlusOneStream u).head = .one := by
  rw [coIShiftPlusOneStream_def, head_strCoRec, coIShiftPlusOneStep_def]
  cases u.head <;> rfl

/-- Unfolding of `PaperLib.Real.coIShiftPlusOneStream` on a stream starting with `-1`. -/
@[simp]
lemma coIShiftPlusOneStream_cons_negOne (u : Stream' SignedDigit) :
    coIShiftPlusOneStream (.negOne :: u) = .one :: u := by
  rw [coIShiftPlusOneStream_def, strCoRec_eq, coIShiftPlusOneStep_def]
  simp

/-- Unfolding of `PaperLib.Real.coIShiftPlusOneStream` on a stream starting with `0`. -/
@[simp]
lemma coIShiftPlusOneStream_cons_zero (u : Stream' SignedDigit) :
    coIShiftPlusOneStream (.zero :: u) = .one :: coIShiftPlusOneStream u := by
  rw [coIShiftPlusOneStream_def, strCoRec_eq, coIShiftPlusOneStep_def]
  simp [coIShiftPlusOneStream_def]

/-- Unfolding of `PaperLib.Real.coIShiftPlusOneStream` on a stream starting with `1`. -/
@[simp]
lemma coIShiftPlusOneStream_cons_one (u : Stream' SignedDigit) :
    coIShiftPlusOneStream (.one :: u) = .one :: coIOneStream := by
  rw [coIShiftPlusOneStream_def, strCoRec_eq, coIShiftPlusOneStep_def]
  simp

/-- Correctness of `PaperLib.Real.coIShiftPlusOneStream`: when `evalSignedDigit u ≤ 0`,
`evalSignedDigit (coIShiftPlusOneStream u) = evalSignedDigit u + 1`. -/
theorem evalSignedDigit_coIShiftPlusOneStream {u : Stream' SignedDigit}
    (hu : evalSignedDigit u ≤ 0) :
    evalSignedDigit (coIShiftPlusOneStream u) = evalSignedDigit u + 1 := by
  let R : Stream' SignedDigit → ℝ → Prop :=
    fun v x ↦ evalSignedDigit v ≤ 0 ∧ x = evalSignedDigit v + 1
  refine evalSignedDigit_strCoRec_of_abs_le_one R ?_ ?_ ⟨hu, rfl⟩
  · intro v x ⟨hv0, hx⟩
    have hv1 : -1 ≤ evalSignedDigit v := (abs_le.mp (abs_evalSignedDigit_le_one v)).1
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro v x ⟨hv0, hx⟩
    have hv_tail : evalSignedDigit v = (v.head.toReal + evalSignedDigit v.tail) / 2 :=
      evalSignedDigit_tail v
    have htail_le : -1 ≤ evalSignedDigit v.tail :=
      (abs_le.mp (abs_evalSignedDigit_le_one v.tail)).1
    rw [coIShiftPlusOneStep_def]
    cases hd : v.head with
    | negOne =>
      simp only [hd, SignedDigit.toReal_negOne] at hv_tail
      simp only [SignedDigit.toReal_one]
      linarith
    | zero =>
      simp only [hd, SignedDigit.toReal_zero, zero_add] at hv_tail
      refine ⟨evalSignedDigit v.tail + 1, ⟨by linarith, rfl⟩, ?_⟩
      simp only [SignedDigit.toReal_one]
      linarith
    | one =>
      simp only [hd, SignedDigit.toReal_one] at hv_tail
      simp only [SignedDigit.toReal_one, evalSignedDigit_coIOneStream]
      linarith

/-- Closure of `PaperLib.Real.CoI` under `+ 1` on `[-1, 0]`. -/
theorem coI_shiftPlusOne {x : ℝ} (hx : x ∈ CoI) (hx_le : x ≤ 0) : x + 1 ∈ CoI := by
  obtain ⟨u, rfl⟩ := mem_coI_iff_exists_evalSignedDigit.mp hx
  rw [← evalSignedDigit_coIShiftPlusOneStream hx_le]
  exact evalSignedDigit_mem_coI _

/-- Corecursive step coalgebra for subtracting `1` from a signed-digit stream representing a value
in `[0, 1]`. -/
@[expose] def coIShiftMinusOneStep (u : Stream' SignedDigit) :
    SignedDigit × (Stream' SignedDigit ⊕ Stream' SignedDigit) :=
  match u.head with
  | .negOne => (.negOne, .inl coINegOneStream)
  | .zero => (.negOne, .inr u.tail)
  | .one => (.negOne, .inl u.tail)

/-- Definitional expansion of `PaperLib.Real.coIShiftMinusOneStep`. -/
lemma coIShiftMinusOneStep_def (u : Stream' SignedDigit) :
    coIShiftMinusOneStep u =
      match u.head with
      | .negOne => (.negOne, .inl coINegOneStream)
      | .zero => (.negOne, .inr u.tail)
      | .one => (.negOne, .inl u.tail) :=
  rfl

/-- Stream transformer subtracting `1` from a signed-digit stream whose evaluation lies in
`[0, 1]`. -/
@[expose] def coIShiftMinusOneStream (u : Stream' SignedDigit) : Stream' SignedDigit :=
  strCoRec u coIShiftMinusOneStep

/-- Definitional expansion of `PaperLib.Real.coIShiftMinusOneStream`. -/
lemma coIShiftMinusOneStream_def (u : Stream' SignedDigit) :
    coIShiftMinusOneStream u = strCoRec u coIShiftMinusOneStep :=
  rfl

/-- Head digit of `PaperLib.Real.coIShiftMinusOneStream u` is always `-1`. -/
@[simp]
lemma head_coIShiftMinusOneStream (u : Stream' SignedDigit) :
    (coIShiftMinusOneStream u).head = .negOne := by
  rw [coIShiftMinusOneStream_def, head_strCoRec, coIShiftMinusOneStep_def]
  cases u.head <;> rfl

/-- Unfolding of `PaperLib.Real.coIShiftMinusOneStream` on a stream starting with `-1`. -/
@[simp]
lemma coIShiftMinusOneStream_cons_negOne (u : Stream' SignedDigit) :
    coIShiftMinusOneStream (.negOne :: u) = .negOne :: coINegOneStream := by
  rw [coIShiftMinusOneStream_def, strCoRec_eq, coIShiftMinusOneStep_def]
  simp

/-- Unfolding of `PaperLib.Real.coIShiftMinusOneStream` on a stream starting with `0`. -/
@[simp]
lemma coIShiftMinusOneStream_cons_zero (u : Stream' SignedDigit) :
    coIShiftMinusOneStream (.zero :: u) = .negOne :: coIShiftMinusOneStream u := by
  rw [coIShiftMinusOneStream_def, strCoRec_eq, coIShiftMinusOneStep_def]
  simp [coIShiftMinusOneStream_def]

/-- Unfolding of `PaperLib.Real.coIShiftMinusOneStream` on a stream starting with `1`. -/
@[simp]
lemma coIShiftMinusOneStream_cons_one (u : Stream' SignedDigit) :
    coIShiftMinusOneStream (.one :: u) = .negOne :: u := by
  rw [coIShiftMinusOneStream_def, strCoRec_eq, coIShiftMinusOneStep_def]
  simp

/-- Correctness of `PaperLib.Real.coIShiftMinusOneStream`: when `0 ≤ evalSignedDigit u`,
`evalSignedDigit (coIShiftMinusOneStream u) = evalSignedDigit u - 1`. -/
theorem evalSignedDigit_coIShiftMinusOneStream {u : Stream' SignedDigit}
    (hu : 0 ≤ evalSignedDigit u) :
    evalSignedDigit (coIShiftMinusOneStream u) = evalSignedDigit u - 1 := by
  let R : Stream' SignedDigit → ℝ → Prop :=
    fun v x ↦ 0 ≤ evalSignedDigit v ∧ x = evalSignedDigit v - 1
  refine evalSignedDigit_strCoRec_of_abs_le_one R ?_ ?_ ⟨hu, rfl⟩
  · intro v x ⟨hv0, hx⟩
    have hv1 : evalSignedDigit v ≤ 1 := (abs_le.mp (abs_evalSignedDigit_le_one v)).2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro v x ⟨hv0, hx⟩
    have hv_tail : evalSignedDigit v = (v.head.toReal + evalSignedDigit v.tail) / 2 :=
      evalSignedDigit_tail v
    have htail_le : evalSignedDigit v.tail ≤ 1 :=
      (abs_le.mp (abs_evalSignedDigit_le_one v.tail)).2
    rw [coIShiftMinusOneStep_def]
    cases hd : v.head with
    | negOne =>
      simp only [hd, SignedDigit.toReal_negOne] at hv_tail
      simp only [SignedDigit.toReal_negOne, evalSignedDigit_coINegOneStream]
      linarith
    | zero =>
      simp only [hd, SignedDigit.toReal_zero, zero_add] at hv_tail
      refine ⟨evalSignedDigit v.tail - 1, ⟨by linarith, rfl⟩, ?_⟩
      simp only [SignedDigit.toReal_negOne]
      linarith
    | one =>
      simp only [hd, SignedDigit.toReal_one] at hv_tail
      simp only [SignedDigit.toReal_negOne]
      linarith

/-- Closure of `PaperLib.Real.CoI` under `- 1` on `[0, 1]`. -/
theorem coI_shiftMinusOne {x : ℝ} (hx : x ∈ CoI) (hx_ge : 0 ≤ x) : x - 1 ∈ CoI := by
  obtain ⟨u, rfl⟩ := mem_coI_iff_exists_evalSignedDigit.mp hx
  rw [← evalSignedDigit_coIShiftMinusOneStream hx_ge]
  exact evalSignedDigit_mem_coI _

/-- Doubling transformer on signed-digit streams whose evaluation lies in `[-1 / 2, 1 / 2]`. -/
@[expose] def coIDoubleStream (u : Stream' SignedDigit) : Stream' SignedDigit :=
  match u.head with
  | .one => coIShiftPlusOneStream u.tail
  | .zero => u.tail
  | .negOne => coIShiftMinusOneStream u.tail

/-- Definitional expansion of `PaperLib.Real.coIDoubleStream`. -/
lemma coIDoubleStream_def (u : Stream' SignedDigit) :
    coIDoubleStream u =
      match u.head with
      | .one => coIShiftPlusOneStream u.tail
      | .zero => u.tail
      | .negOne => coIShiftMinusOneStream u.tail :=
  rfl

/-- Doubling a stream whose head is `1`. -/
@[simp]
lemma coIDoubleStream_cons_one (u : Stream' SignedDigit) :
    coIDoubleStream (.one :: u) = coIShiftPlusOneStream u :=
  rfl

/-- Doubling a stream whose head is `0`. -/
@[simp]
lemma coIDoubleStream_cons_zero (u : Stream' SignedDigit) :
    coIDoubleStream (.zero :: u) = u :=
  rfl

/-- Doubling a stream whose head is `-1`. -/
@[simp]
lemma coIDoubleStream_cons_negOne (u : Stream' SignedDigit) :
    coIDoubleStream (.negOne :: u) = coIShiftMinusOneStream u :=
  rfl

/-- Correctness of `PaperLib.Real.coIDoubleStream`: when `|evalSignedDigit u| ≤ 1 / 2`,
`evalSignedDigit (coIDoubleStream u) = 2 * evalSignedDigit u`. -/
theorem evalSignedDigit_coIDoubleStream {u : Stream' SignedDigit}
    (hu : |evalSignedDigit u| ≤ 1 / 2) :
    evalSignedDigit (coIDoubleStream u) = 2 * evalSignedDigit u := by
  have htail : evalSignedDigit u = (u.head.toReal + evalSignedDigit u.tail) / 2 :=
    evalSignedDigit_tail u
  obtain ⟨hu_lo, hu_hi⟩ := abs_le.mp hu
  rw [coIDoubleStream_def]
  cases hd : u.head with
  | one =>
    simp only [hd, SignedDigit.toReal_one] at htail
    rw [evalSignedDigit_coIShiftPlusOneStream (by linarith)]
    linarith
  | zero =>
    simp only [hd, SignedDigit.toReal_zero, zero_add] at htail
    linarith
  | negOne =>
    simp only [hd, SignedDigit.toReal_negOne] at htail
    rw [evalSignedDigit_coIShiftMinusOneStream (by linarith)]
    linarith

/-- Closure of `PaperLib.Real.CoI` under doubling on `[-1 / 2, 1 / 2]`. -/
theorem coI_double {x : ℝ} (hx : x ∈ CoI) (hx_half : |x| ≤ 1 / 2) : 2 * x ∈ CoI := by
  obtain ⟨u, rfl⟩ := mem_coI_iff_exists_evalSignedDigit.mp hx
  rw [← evalSignedDigit_coIDoubleStream hx_half]
  exact evalSignedDigit_mem_coI _

end ShiftAndDouble

/-! ### Constructive signed-digit average -/

section Average

/-- Corecursive carry-propagating step coalgebra for computing `(x + y) / 2` from signed-digit
streams, with integer carry `c ∈ [-2, 2]`. -/
@[expose] def coIAvgStep (st : ℤ × Stream' SignedDigit × Stream' SignedDigit) :
    SignedDigit × (Stream' SignedDigit ⊕ (ℤ × Stream' SignedDigit × Stream' SignedDigit)) :=
  let (c, u, v) := st
  let k := 2 * c + u.head.toInt + v.head.toInt
  if k ≤ -2 then
    (.negOne, .inr (k + 4, u.tail, v.tail))
  else if k ≤ 2 then
    (.zero, .inr (k, u.tail, v.tail))
  else
    (.one, .inr (k - 4, u.tail, v.tail))

/-- Definitional expansion of `PaperLib.Real.coIAvgStep`. -/
lemma coIAvgStep_def (c : ℤ) (u v : Stream' SignedDigit) :
    coIAvgStep (c, u, v) =
      let k := 2 * c + u.head.toInt + v.head.toInt
      if k ≤ -2 then
        (.negOne, .inr (k + 4, u.tail, v.tail))
      else if k ≤ 2 then
        (.zero, .inr (k, u.tail, v.tail))
      else
        (.one, .inr (k - 4, u.tail, v.tail)) :=
  rfl

/-- Constructive online average of two signed-digit streams `u` and `v`. -/
@[expose] def coIAvgStream (u v : Stream' SignedDigit) : Stream' SignedDigit :=
  strCoRec ((u.head.toInt + v.head.toInt), u.tail, v.tail) coIAvgStep

/-- Definitional expansion of `PaperLib.Real.coIAvgStream`. -/
lemma coIAvgStream_def (u v : Stream' SignedDigit) :
    coIAvgStream u v = strCoRec ((u.head.toInt + v.head.toInt), u.tail, v.tail) coIAvgStep :=
  rfl

/-- Correctness of `PaperLib.Real.coIAvgStream`: for all signed-digit streams `u` and `v`,
`evalSignedDigit (coIAvgStream u v) = (evalSignedDigit u + evalSignedDigit v) / 2`. -/
@[simp]
theorem evalSignedDigit_coIAvgStream (u v : Stream' SignedDigit) :
    evalSignedDigit (coIAvgStream u v) = (evalSignedDigit u + evalSignedDigit v) / 2 := by
  let R : ℤ × Stream' SignedDigit × Stream' SignedDigit → ℝ → Prop :=
    fun (c, s, t) x ↦
      (-2 ≤ c ∧ c ≤ 2) ∧ x = ((c : ℝ) + evalSignedDigit s + evalSignedDigit t) / 4
  have hu_bdd : |u.head.toInt| ≤ 1 := SignedDigit.abs_toInt_le_one u.head
  have hv_bdd : |v.head.toInt| ≤ 1 := SignedDigit.abs_toInt_le_one v.head
  have hc0 : -2 ≤ u.head.toInt + v.head.toInt ∧ u.head.toInt + v.head.toInt ≤ 2 := by
    obtain ⟨hu1, hu2⟩ := abs_le.mp hu_bdd
    obtain ⟨hv1, hv2⟩ := abs_le.mp hv_bdd
    omega
  have hx0 :
      (evalSignedDigit u + evalSignedDigit v) / 2 =
        (((u.head.toInt + v.head.toInt : ℤ) : ℝ) + evalSignedDigit u.tail +
          evalSignedDigit v.tail) / 4 := by
    rw [evalSignedDigit_tail u, evalSignedDigit_tail v, SignedDigit.toReal_eq_intCast,
      SignedDigit.toReal_eq_intCast]
    push_cast
    ring
  rw [coIAvgStream_def]
  refine evalSignedDigit_strCoRec_of_abs_le_one R ?_ ?_ ⟨hc0, hx0⟩
  · rintro ⟨c, s, t⟩ x ⟨⟨hc1, hc2⟩, hx⟩
    have hs := abs_le.mp (abs_evalSignedDigit_le_one s)
    have ht := abs_le.mp (abs_evalSignedDigit_le_one t)
    have hc1r : (-2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc1
    have hc2r : (c : ℝ) ≤ 2 := by exact_mod_cast hc2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rintro ⟨c, s, t⟩ x ⟨⟨hc1, hc2⟩, hx⟩
    have hs_bdd := abs_le.mp (SignedDigit.abs_toInt_le_one s.head)
    have ht_bdd := abs_le.mp (SignedDigit.abs_toInt_le_one t.head)
    have hx_expand :
        x =
          (((2 * c + s.head.toInt + t.head.toInt : ℤ) : ℝ) + evalSignedDigit s.tail +
            evalSignedDigit t.tail) / 8 := by
      rw [hx, evalSignedDigit_tail s, evalSignedDigit_tail t, SignedDigit.toReal_eq_intCast,
        SignedDigit.toReal_eq_intCast]
      push_cast
      ring
    set k : ℤ := 2 * c + s.head.toInt + t.head.toInt
    rw [coIAvgStep_def]
    dsimp only
    split_ifs with hk1 hk2
    · refine ⟨((k + 4 : ℝ) + evalSignedDigit s.tail + evalSignedDigit t.tail) / 4, ?_, ?_⟩
      · refine ⟨⟨by omega, by omega⟩, ?_⟩
        simp only [k]
        push_cast
        ring
      · simp only [SignedDigit.toReal_negOne]
        rw [hx_expand]
        simp only [k]
        push_cast
        ring
    · refine ⟨((k : ℝ) + evalSignedDigit s.tail + evalSignedDigit t.tail) / 4,
        ⟨⟨by omega, by omega⟩, rfl⟩, ?_⟩
      simp only [SignedDigit.toReal_zero]
      rw [hx_expand]
      ring
    · refine ⟨((k - 4 : ℝ) + evalSignedDigit s.tail + evalSignedDigit t.tail) / 4, ?_, ?_⟩
      · refine ⟨⟨by omega, by omega⟩, ?_⟩
        simp only [k]
        push_cast
        ring
      · simp only [SignedDigit.toReal_one]
        rw [hx_expand]
        simp only [k]
        push_cast
        ring

/-- `PaperLib.Real.CoI` is closed under midpoint averaging `(x + y) / 2`. -/
theorem coI_average {x y : ℝ} (hx : x ∈ CoI) (hy : y ∈ CoI) : (x + y) / 2 ∈ CoI := by
  obtain ⟨u, rfl⟩ := mem_coI_iff_exists_evalSignedDigit.mp hx
  obtain ⟨v, rfl⟩ := mem_coI_iff_exists_evalSignedDigit.mp hy
  rw [← evalSignedDigit_coIAvgStream u v]
  exact evalSignedDigit_mem_coI _

end Average

/-! ### Constructive signed-digit division -/

section Division

/-- Corecursive step coalgebra for constructive division `u / v` using a 4-digit rational prefix
lookahead on `u`. -/
@[expose] def coIDivStep (st : Stream' SignedDigit × Stream' SignedDigit) :
    SignedDigit × (Stream' SignedDigit ⊕ (Stream' SignedDigit × Stream' SignedDigit)) :=
  let (u, v) := st
  let a := ratPartialSumSignedDigit u 4
  if a ≤ -1 / 16 then
    (.negOne, .inr (coIDoubleStream (coIDoubleStream (coIAvgStream u (.zero :: v))), v))
  else if 1 / 16 ≤ a then
    (.one,
      .inr (coIDoubleStream (coIDoubleStream (coIAvgStream u (.zero :: coINegStream v))), v))
  else
    (.zero, .inr (coIDoubleStream u, v))

/-- Definitional expansion of `PaperLib.Real.coIDivStep`. -/
lemma coIDivStep_def (u v : Stream' SignedDigit) :
    coIDivStep (u, v) =
      let a := ratPartialSumSignedDigit u 4
      if a ≤ -1 / 16 then
        (.negOne, .inr (coIDoubleStream (coIDoubleStream (coIAvgStream u (.zero :: v))), v))
      else if 1 / 16 ≤ a then
        (.one,
          .inr (coIDoubleStream (coIDoubleStream (coIAvgStream u (.zero :: coINegStream v))), v))
      else
        (.zero, .inr (coIDoubleStream u, v)) :=
  rfl

/-- Constructive division of two signed-digit streams `u` and `v`. -/
@[expose] def coIDivStream (u v : Stream' SignedDigit) : Stream' SignedDigit :=
  strCoRec (u, v) coIDivStep

/-- Definitional expansion of `PaperLib.Real.coIDivStream`. -/
lemma coIDivStream_def (u v : Stream' SignedDigit) :
    coIDivStream u v = strCoRec (u, v) coIDivStep :=
  rfl

/-- Head digit of `PaperLib.Real.coIDivStream u v`. -/
lemma head_coIDivStream (u v : Stream' SignedDigit) :
    (coIDivStream u v).head = (coIDivStep (u, v)).1 := by
  rw [coIDivStream_def, head_strCoRec]

private lemma evalSignedDigit_double_double_avg_zero {s t : Stream' SignedDigit}
    (h : |evalSignedDigit s + evalSignedDigit t / 2| ≤ 1 / 2) :
    evalSignedDigit (coIDoubleStream (coIDoubleStream (coIAvgStream s (.zero :: t)))) =
      2 * evalSignedDigit s + evalSignedDigit t := by
  let s₁ := coIAvgStream s (.zero :: t)
  have hs₁_val : evalSignedDigit s₁ = (evalSignedDigit s + evalSignedDigit t / 2) / 2 := by
    simp [s₁]
  have hs₁_abs : |evalSignedDigit s₁| ≤ 1 / 2 := by
    rw [hs₁_val, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hs₂_val : evalSignedDigit (coIDoubleStream s₁) =
      evalSignedDigit s + evalSignedDigit t / 2 := by
    rw [evalSignedDigit_coIDoubleStream hs₁_abs, hs₁_val]
    ring
  have hs₂_abs : |evalSignedDigit (coIDoubleStream s₁)| ≤ 1 / 2 := by
    rw [hs₂_val]
    exact h
  rw [evalSignedDigit_coIDoubleStream hs₂_abs, hs₂_val]
  ring

/-- Correctness of `PaperLib.Real.coIDivStream`: whenever
`|evalSignedDigit u| ≤ evalSignedDigit v` and `1 / 4 ≤ evalSignedDigit v`,
`evalSignedDigit (coIDivStream u v) = evalSignedDigit u / evalSignedDigit v`. -/
theorem evalSignedDigit_coIDivStream {u v : Stream' SignedDigit}
    (huv : |evalSignedDigit u| ≤ evalSignedDigit v) (hv : 1 / 4 ≤ evalSignedDigit v) :
    evalSignedDigit (coIDivStream u v) = evalSignedDigit u / evalSignedDigit v := by
  let R : Stream' SignedDigit × Stream' SignedDigit → ℝ → Prop :=
    fun (s, t) r ↦
      |evalSignedDigit s| ≤ evalSignedDigit t ∧
        1 / 4 ≤ evalSignedDigit t ∧
        r = evalSignedDigit s / evalSignedDigit t
  rw [coIDivStream_def]
  refine evalSignedDigit_strCoRec_of_abs_le_one R ?_ ?_ ⟨huv, hv, rfl⟩
  · rintro ⟨s, t⟩ r ⟨hst, ht, hr⟩
    have ht_pos : 0 < evalSignedDigit t := by linarith
    rw [hr, abs_div, abs_of_pos ht_pos]
    exact (div_le_one ht_pos).mpr hst
  · rintro ⟨s, t⟩ r ⟨hst, ht, hr⟩
    set x : ℝ := evalSignedDigit s
    set y : ℝ := evalSignedDigit t
    have hy_pos : 0 < y := by linarith
    have hy_ne : y ≠ 0 := hy_pos.ne'
    have hy_le : y ≤ 1 := (abs_le.mp (abs_evalSignedDigit_le_one t)).2
    have hx_bounds : -y ≤ x ∧ x ≤ y := abs_le.mp hst
    have herr : |x - partialSumSignedDigit s 4| ≤ 1 / 16 := by
      simpa [x] using (abs_evalSignedDigit_sub_partialSum_le s 4).trans_eq (by norm_num)
    obtain ⟨herr_lo, herr_hi⟩ := abs_le.mp herr
    rw [coIDivStep_def]
    dsimp only
    split_ifs with ha1 ha2
    · have ha1r : partialSumSignedDigit s 4 ≤ -1 / 16 := by
        rw [← ratCast_ratPartialSumSignedDigit]
        simpa only [Rat.cast_div, Rat.cast_neg, Rat.cast_one, Rat.cast_ofNat] using
          Rat.cast_le (K := ℝ).mpr ha1
      have hs'_val :
          evalSignedDigit (coIDoubleStream (coIDoubleStream (coIAvgStream s (.zero :: t)))) =
            2 * x + y :=
        evalSignedDigit_double_double_avg_zero (abs_le.mpr ⟨by linarith, by linarith⟩)
      have hs'_abs :
          |evalSignedDigit (coIDoubleStream (coIDoubleStream (coIAvgStream s (.zero :: t))))| ≤
            y := by
        rw [hs'_val]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      refine ⟨(2 * x + y) / y, ⟨hs'_abs, ht, congrArg (· / y) hs'_val.symm⟩, ?_⟩
      simp only [SignedDigit.toReal_negOne]
      rw [hr]
      field_simp [hy_ne]
      ring
    · have ha2r : (1 / 16 : ℝ) ≤ partialSumSignedDigit s 4 := by
        rw [← ratCast_ratPartialSumSignedDigit]
        simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
          Rat.cast_le (K := ℝ).mpr ha2
      have hs'_val :
          evalSignedDigit
              (coIDoubleStream (coIDoubleStream (coIAvgStream s (.zero :: coINegStream t)))) =
            2 * x - y := by
        have h := evalSignedDigit_double_double_avg_zero (s := s) (t := coINegStream t) (by
          rw [evalSignedDigit_coINegStream]
          exact abs_le.mpr ⟨by linarith, by linarith⟩)
        rw [evalSignedDigit_coINegStream] at h
        linarith
      have hs'_abs :
          |evalSignedDigit
              (coIDoubleStream (coIDoubleStream (coIAvgStream s (.zero :: coINegStream t))))| ≤
            y := by
        rw [hs'_val]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      refine ⟨(2 * x - y) / y, ⟨hs'_abs, ht, congrArg (· / y) hs'_val.symm⟩, ?_⟩
      simp only [SignedDigit.toReal_one]
      rw [hr]
      field_simp [hy_ne]
      ring
    · have ha1_lt : (-1 / 16 : ℝ) < partialSumSignedDigit s 4 := by
        rw [← ratCast_ratPartialSumSignedDigit]
        simpa only [Rat.cast_div, Rat.cast_neg, Rat.cast_one, Rat.cast_ofNat] using
          Rat.cast_lt (K := ℝ).mpr (lt_of_not_ge ha1)
      have ha2_lt : partialSumSignedDigit s 4 < 1 / 16 := by
        rw [← ratCast_ratPartialSumSignedDigit]
        simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
          Rat.cast_lt (K := ℝ).mpr (lt_of_not_ge ha2)
      have hx_abs : |x| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hs'_val : evalSignedDigit (coIDoubleStream s) = 2 * x :=
        evalSignedDigit_coIDoubleStream hx_abs
      have hs'_abs : |evalSignedDigit (coIDoubleStream s)| ≤ y := by
        rw [hs'_val]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      refine ⟨2 * x / y, ⟨hs'_abs, ht, congrArg (· / y) hs'_val.symm⟩, ?_⟩
      simp only [SignedDigit.toReal_zero, zero_add]
      rw [hr]
      ring

/-- Closure of `PaperLib.Real.CoI` under division `x / y` for `|x| ≤ y` and `1 / 4 ≤ y`. -/
theorem coI_div {x y : ℝ} (hx : x ∈ CoI) (hy : y ∈ CoI) (hxy : |x| ≤ y) (hy_lb : 1 / 4 ≤ y) :
    x / y ∈ CoI := by
  obtain ⟨u, rfl⟩ := mem_coI_iff_exists_evalSignedDigit.mp hx
  obtain ⟨v, rfl⟩ := mem_coI_iff_exists_evalSignedDigit.mp hy
  rw [← evalSignedDigit_coIDivStream hxy hy_lb]
  exact evalSignedDigit_mem_coI _

end Division

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma ratPartialSumSignedDigit_four (s : Stream' SignedDigit) :
    ratPartialSumSignedDigit s 4 =
      ((s.get 0).toInt : ℚ) / 2 + ((s.get 1).toInt : ℚ) / 4 +
        ((s.get 2).toInt : ℚ) / 8 + ((s.get 3).toInt : ℚ) / 16 := by
  simp only [ratPartialSumSignedDigit_succ, ratPartialSumSignedDigit_zero]
  norm_num
  ring

/-- Non-vacuity check: `coIAvgStream coIOneStream coIZeroStream` evaluates to `1 / 2`. -/
theorem evalSignedDigit_coIAvgStream_one_zero :
    evalSignedDigit (coIAvgStream coIOneStream coIZeroStream) = 1 / 2 := by
  rw [evalSignedDigit_coIAvgStream, evalSignedDigit_coIOneStream, evalSignedDigit_coIZeroStream]
  norm_num

/-- Non-vacuity check: `coIDivStream coIZeroStream coIOneStream` evaluates to `0`. -/
theorem evalSignedDigit_coIDivStream_zero_one :
    evalSignedDigit (coIDivStream coIZeroStream coIOneStream) = 0 := by
  rw [evalSignedDigit_coIDivStream]
  · simp
  · simp
  · norm_num

/-- Non-vacuity check: `coIDivStream (.zero :: coIOneStream) coIOneStream` evaluates to `1 / 2`. -/
theorem evalSignedDigit_coIDivStream_half_one :
    evalSignedDigit (coIDivStream (.zero :: coIOneStream) coIOneStream) = 1 / 2 := by
  rw [evalSignedDigit_coIDivStream]
  · simp
  · simp
    norm_num
  · simp
    norm_num

/-- Non-vacuity check: `coIDivStream (.zero :: coIOneStream) (.one :: .zero :: coIOneStream)`
computes the non-dyadic rational `2 / 3`. -/
theorem evalSignedDigit_coIDivStream_half_three_quarters :
    evalSignedDigit (coIDivStream (.zero :: coIOneStream) (.one :: .zero :: coIOneStream)) =
      2 / 3 := by
  have hu : evalSignedDigit (.zero :: coIOneStream) = 1 / 2 := by simp
  have hv : evalSignedDigit (.one :: .zero :: coIOneStream) = 3 / 4 := by
    simp
    norm_num
  rw [evalSignedDigit_coIDivStream]
  · rw [hu, hv]
    norm_num
  · rw [hu, hv]
    norm_num
  · rw [hv]
    norm_num

/-- Sharpness witness: dropping `|x| ≤ y` in `PaperLib.Real.coI_div` fails even when
`x, y ∈ CoI` and `1 / 4 ≤ y` (at `x = 1`, `y = 1 / 2`). -/
theorem not_div_mem_coI_of_not_abs_le :
    (1 : ℝ) ∈ CoI ∧ (1 / 2 : ℝ) ∈ CoI ∧ (1 / 4 : ℝ) ≤ 1 / 2 ∧ ¬ (1 : ℝ) / (1 / 2) ∈ CoI := by
  refine ⟨one_mem_coI, half_mem_coI, by norm_num, ?_⟩
  norm_num [mem_coI_iff]

/-- Sharpness witness: weakening `|x| ≤ y` to `x ≤ y` in `PaperLib.Real.coI_div` fails (at
`x = -1`, `y = 1 / 2`). -/
theorem not_div_mem_coI_of_not_abs_le_neg :
    (-1 : ℝ) ∈ CoI ∧ (1 / 2 : ℝ) ∈ CoI ∧ (-1 : ℝ) ≤ 1 / 2 ∧ (1 / 4 : ℝ) ≤ 1 / 2 ∧
      ¬ (-1 : ℝ) / (1 / 2) ∈ CoI := by
  refine ⟨neg_one_mem_coI, half_mem_coI, by norm_num, by norm_num, ?_⟩
  norm_num [mem_coI_iff]

/-- Sharpness witness showing `0 < evalSignedDigit v` is required for
`PaperLib.Real.coIDivStream`: for `u = .negOne :: coIOneStream` and `v = coIZeroStream`, both
streams evaluate to `0` (so `|evalSignedDigit u| ≤ evalSignedDigit v`), yet `coIDivStream u v`
evaluates to `-1 / 2 ≠ 0`. -/
theorem exists_coIDivStream_ne_of_zero_denom :
    ∃ u v : Stream' SignedDigit,
      |evalSignedDigit u| ≤ evalSignedDigit v ∧
      evalSignedDigit (coIDivStream u v) ≠ evalSignedDigit u / evalSignedDigit v := by
  let u : Stream' SignedDigit := .negOne :: coIOneStream
  let v : Stream' SignedDigit := coIZeroStream
  refine ⟨u, v, ?_, ?_⟩
  · have hu : evalSignedDigit u = 0 := by simp [u]
    have hv : evalSignedDigit v = 0 := by simp [v]
    rw [hu, hv]
    norm_num
  · have ha : ratPartialSumSignedDigit u 4 = -1 / 16 := by
      rw [ratPartialSumSignedDigit_four]
      have h0 : u.get 0 = .negOne := rfl
      have h1 : u.get 1 = .one := rfl
      have h2 : u.get 2 = .one := rfl
      have h3 : u.get 3 = .one := rfl
      rw [h0, h1, h2, h3]
      norm_num
    have havg : coIAvgStream u (.zero :: v) = coIZeroStream := by
      ext n
      rw [coIAvgStream_def, coIZeroStream_def, Stream'.get_const]
      have htail_u : u.tail = coIOneStream := rfl
      have hhead_u : u.head = .negOne := rfl
      have htail_v : (.zero :: v).tail = coIZeroStream := rfl
      have hhead_v : (.zero :: v).head = .zero := rfl
      have hstep_const : ∀ m : ℕ,
          (strCoRec ((-1 : ℤ), coIOneStream, coIZeroStream) coIAvgStep).get m = .zero := by
        intro m
        induction m with
        | zero =>
          change (strCoRec ((-1 : ℤ), coIOneStream, coIZeroStream) coIAvgStep).head = .zero
          rw [head_strCoRec, coIAvgStep_def]
          simp [head_coIOneStream, head_coIZeroStream]
        | succ m ih =>
          change ((strCoRec ((-1 : ℤ), coIOneStream, coIZeroStream) coIAvgStep).tail).get m =
            .zero
          rw [tail_strCoRec, coIAvgStep_def]
          simpa [head_coIOneStream, head_coIZeroStream, tail_coIOneStream, tail_coIZeroStream]
            using ih
      simpa [hhead_u, hhead_v, htail_u, htail_v] using hstep_const n
    have hhead : (coIDivStream u v).head = .negOne := by
      rw [head_coIDivStream, coIDivStep_def]
      dsimp only
      rw [ha]
      norm_num
    have htail_zero : (coIDivStream u v).tail = coIDivStream coIZeroStream coIZeroStream := by
      rw [coIDivStream_def, tail_strCoRec, coIDivStep_def]
      dsimp only
      rw [ha]
      norm_num
      simp only [havg, coIDoubleStream_def, head_coIZeroStream, tail_coIZeroStream,
        coIDivStream_def]
      rfl
    have hdiv_zero : coIDivStream coIZeroStream coIZeroStream = coIZeroStream := by
      ext n
      rw [coIDivStream_def, coIZeroStream_def, Stream'.get_const]
      induction n with
      | zero =>
        change (strCoRec (coIZeroStream, coIZeroStream) coIDivStep).head = .zero
        rw [head_strCoRec, coIDivStep_def]
        have hz : ratPartialSumSignedDigit coIZeroStream 4 = 0 := by
          rw [ratPartialSumSignedDigit_four]
          simp [coIZeroStream_def]
        dsimp only
        rw [hz]
        norm_num
      | succ n ih =>
        change ((strCoRec (coIZeroStream, coIZeroStream) coIDivStep).tail).get n = .zero
        rw [tail_strCoRec, coIDivStep_def]
        have hz : ratPartialSumSignedDigit coIZeroStream 4 = 0 := by
          rw [ratPartialSumSignedDigit_four]
          simp [coIZeroStream_def]
        dsimp only
        have hco : coIDoubleStream coIZeroStream = coIZeroStream := by
          rw [coIDoubleStream_def, head_coIZeroStream, tail_coIZeroStream]
        rw [hz]
        norm_num
        rw [hco]
        exact ih
    have heval : evalSignedDigit (coIDivStream u v) = -1 / 2 := by
      rw [evalSignedDigit_tail, hhead, htail_zero, hdiv_zero, evalSignedDigit_coIZeroStream,
        SignedDigit.toReal_negOne]
      norm_num
    have hu : evalSignedDigit u = 0 := by simp [u]
    have hv : evalSignedDigit v = 0 := by simp [v]
    rw [heval, hu, hv]
    norm_num

/-- Sharpness witness showing that `0 < evalSignedDigit v` alone does not suffice for
`PaperLib.Real.evalSignedDigit_coIDivStream` (the `1 / 4 ≤ evalSignedDigit v` lower bound is
genuine): for `u = .zero :: .zero :: .zero :: .zero :: coIOneStream`, we have
`evalSignedDigit u = 1 / 16 > 0` and `|evalSignedDigit u| ≤ evalSignedDigit u`, yet
`(coIDivStream u u).head = .zero`, so
`evalSignedDigit (coIDivStream u u) ≤ 1 / 2 < 1 = evalSignedDigit u / evalSignedDigit u`. -/
theorem exists_coIDivStream_ne_of_pos_lt_quarter :
    ∃ u v : Stream' SignedDigit,
      |evalSignedDigit u| ≤ evalSignedDigit v ∧
      0 < evalSignedDigit v ∧
      evalSignedDigit (coIDivStream u v) ≠ evalSignedDigit u / evalSignedDigit v := by
  let u : Stream' SignedDigit := .zero :: .zero :: .zero :: .zero :: coIOneStream
  refine ⟨u, u, ?_, ?_, ?_⟩
  · exact le_of_eq (abs_of_pos (by simp [u]))
  · simp [u]
  · have ha : ratPartialSumSignedDigit u 4 = 0 := by
      rw [ratPartialSumSignedDigit_four]
      have h0 : u.get 0 = .zero := rfl
      have h1 : u.get 1 = .zero := rfl
      have h2 : u.get 2 = .zero := rfl
      have h3 : u.get 3 = .zero := rfl
      rw [h0, h1, h2, h3]
      norm_num
    have hhead : (coIDivStream u u).head = .zero := by
      rw [head_coIDivStream, coIDivStep_def]
      dsimp only
      rw [ha]
      norm_num
    have hle : evalSignedDigit (coIDivStream u u) ≤ 1 / 2 := by
      rw [evalSignedDigit_tail, hhead, SignedDigit.toReal_zero, zero_add]
      have htail : evalSignedDigit (coIDivStream u u).tail ≤ 1 :=
        (abs_le.mp (abs_evalSignedDigit_le_one _)).2
      linarith
    have hu_pos : evalSignedDigit u ≠ 0 := by
      simp [u]
    rw [div_self hu_pos]
    linarith

end Witnesses

end PaperLib.Real
