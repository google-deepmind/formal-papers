module

public import PaperLib.InformationTheory.Coding.CyclicIdempotent
public import PaperLib.InformationTheory.Coding.DoubleCyclic
public import PaperLib.InformationTheory.Coding.LCD
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Polynomial.UniqueFactorization

import Mathlib.Algebra.Field.ZMod

/-!
# Self-Reciprocal Polynomials, Reversible Cyclic Codes, and Yang–Massey LCD Codes

Algebraic theory of self-reciprocal polynomials, reversible linear and cyclic codes, and linear
complementary dual (LCD) cyclic codes built on `PaperLib.InformationTheory.Coding.CyclicCode`,
`PaperLib.InformationTheory.Coding.CyclicIdempotent`,
`PaperLib.InformationTheory.Coding.DoubleCyclic`, and `PaperLib.InformationTheory.Coding.LCD`:

1. **Coding-theoretic self-reciprocal polynomials** (`Polynomial.IsSelfReciprocalPoly`):
   defined over any semiring `R` by
   `g.coeff 0 ≠ 0 ∧ C g.leadingCoeff * g.reverse = C (g.coeff 0) * g` (i.e. nonzero constant
   term and `g.reverse` a scalar multiple of `g`, which for monic polynomials means
   `g.reverse = C (g.coeff 0) * g`), with evaluation and normalization lemmas, multiplicative
   closure over integral domains, divisibility characterizations `g ∣ g.reverse` and `g.reverse ∣ g`
   over fields, and complement preservation under `f * g = X ^ n - 1`.
2. **Quotient ideals and unique monic generators**: quotient-ring ideal correspondence
   `TauCeti.LinearCode.isCyclicCode_iff_exists_ideal` over commutative rings, divisibility order
   `InformationTheory.cyclicCodeOfGenPoly_le_iff_dvd`, intersection-to-LCM identity
   `InformationTheory.cyclicCodeOfGenPoly_inf_eq_lcm`, and existence and uniqueness of the monic
   generator polynomial dividing `X ^ n - 1` for every cyclic code over a field
   (`TauCeti.LinearCode.existsUnique_monic_dvd_cyclicCodeOfGenPoly`).
3. **Reversible codes** (`CodingTheory.wordReverse`, `CodingTheory.hammingNorm_wordReverse`,
   `CodingTheory.dotProduct_wordReverse`, `TauCeti.LinearCode.IsReversibleCode`,
   `TauCeti.LinearCode.IsReversibleCyclicCode`): coordinate-reversal invariance, Euclidean dual
   invariance, polynomial reflection identity `InformationTheory.codewordToPoly_wordReverse`, and
   Massey's 1964 characterization `InformationTheory.isReversibleCode_cyclicCodeOfGenPoly_iff`
   showing that for `g ∣ X ^ n - 1`, `cyclicCodeOfGenPoly n g` is reversible if and only if
   `g.IsSelfReciprocalPoly`.
4. **Yang–Massey (1994) LCD cyclic code characterizations**:
   - General field criterion (`InformationTheory.isLCD_cyclicCodeOfGenPoly_iff` and
     `InformationTheory.isLCD_cyclicCodeOfGenPoly_iff_monic`): for `g ∣ X ^ n - 1`,
     `cyclicCodeOfGenPoly n g` is LCD if and only if `g` is self-reciprocal and every (monic)
     irreducible factor `p` of `g` has the same multiplicity in `g` and in `X ^ n - 1`
     (equivalently `IsCoprime g ((X ^ n - 1) / g)`).
   - Coprime finite-field criterion (`TauCeti.LinearCode.isLCD_iff_isReversibleCode_of_isCyclicCode`
     and `InformationTheory.isLCD_cyclicCodeOfGenPoly_iff_isSelfReciprocalPoly_of_coprime`): when
     `Nat.Coprime n (Fintype.card F)`, a cyclic code over `F` is LCD if and only if it is
     reversible (and for `g ∣ X ^ n - 1`, if and only if `g` is self-reciprocal).
5. **Concrete examples and sharpness counterexamples over `ZMod 5` and `ZMod 2`**: a reversible
   LCD cyclic code of length `6` over `ZMod 5`, a non-reversible non-LCD cyclic code of length `4`
   over `ZMod 5`, and a repeated-root reversible non-LCD cyclic code of length `2` over `ZMod 2`
   demonstrating sharpness of the coprimality hypothesis.

## Main declarations

* `Polynomial.IsSelfReciprocalPoly`, `Polynomial.isSelfReciprocalPoly_def`,
  `Polynomial.isSelfReciprocalPoly_iff`,
  `Polynomial.IsSelfReciprocalPoly.coeff_zero_ne_zero`,
  `Polynomial.IsSelfReciprocalPoly.ne_zero`,
  `Polynomial.IsSelfReciprocalPoly.natDegree_reverse`,
  `Polynomial.IsSelfReciprocalPoly.reverse_eq`,
  `Polynomial.IsSelfReciprocalPoly.reverse_eq_of_monic`,
  `Polynomial.isSelfReciprocalPoly_one`,
  `Polynomial.isSelfReciprocalPoly_X_pow_sub_one`,
  `Polynomial.IsSelfReciprocalPoly.mul`,
  `Polynomial.isSelfReciprocalPoly_of_reverse_dvd`,
  `Polynomial.isSelfReciprocalPoly_iff_dvd_reverse`,
  `Polynomial.IsSelfReciprocalPoly.div_of_mul_eq`.
* `TauCeti.LinearCode.isCyclicCode_iff_exists_ideal`,
  `InformationTheory.cyclicCodeOfGenPoly_le_iff_dvd`,
  `InformationTheory.cyclicCodeOfGenPoly_eq_iff_of_monic`,
  `InformationTheory.cyclicCodeOfGenPoly_inf_eq_lcm`,
  `TauCeti.LinearCode.existsUnique_monic_dvd_cyclicCodeOfGenPoly`.
* `CodingTheory.hammingNorm_wordReverse`, `CodingTheory.dotProduct_wordReverse`,
  `TauCeti.LinearCode.IsReversibleCode`, `TauCeti.LinearCode.isReversibleCode_def`,
  `TauCeti.LinearCode.isReversibleCode_iff`, `TauCeti.LinearCode.isReversibleCode_iff_map_le`,
  `TauCeti.LinearCode.isReversibleCode_iff_map_eq`, `TauCeti.LinearCode.IsReversibleCyclicCode`,
  `TauCeti.LinearCode.isReversibleCyclicCode_def`,
  `TauCeti.LinearCode.isReversibleCyclicCode_iff`,
  `TauCeti.LinearCode.IsReversibleCode.euclideanDual`,
  `InformationTheory.codewordToPoly_wordReverse`,
  `InformationTheory.isReversibleCode_cyclicCodeOfGenPoly_iff`.
* `InformationTheory.isLCD_cyclicCodeOfGenPoly_iff_isSelfReciprocalPoly_and_isCoprime`,
  `InformationTheory.isLCD_cyclicCodeOfGenPoly_iff`,
  `InformationTheory.isLCD_cyclicCodeOfGenPoly_iff_monic`,
  `InformationTheory.separable_X_pow_sub_one_of_coprime`,
  `InformationTheory.isLCD_cyclicCodeOfGenPoly_iff_isSelfReciprocalPoly_of_coprime`,
  `TauCeti.LinearCode.isLCD_iff_isReversibleCode_of_isCyclicCode`.
* `InformationTheory.isLCD_cyclicCodeOfGenPoly_zmod_five`,
  `InformationTheory.not_isLCD_cyclicCodeOfGenPoly_zmod_five`,
  `InformationTheory.isReversible_and_not_isLCD_cyclicCodeOfGenPoly_zmod_two`.

## References

* Habibul Islam, Edgar Martínez-Moro, Om Prakash, *Cyclic codes over a non-chain ring $R_{e,q}$
  and their application to LCD codes*, arXiv:2106.07962 (2021) (source licensed under CC BY
  4.0).
-/

public section

open Finset Polynomial

/-! ### Self-reciprocal polynomials -/

namespace Polynomial

section Semiring

variable {R : Type*} [Semiring R]

/-- A polynomial `g ∈ R[X]` is **coding-theoretic self-reciprocal** if `g.coeff 0 ≠ 0` and
`C g.leadingCoeff * g.reverse = C (g.coeff 0) * g`. Over a field, this means `g(0) ≠ 0` and the
reciprocal polynomial `g.reverse` is a scalar multiple of `g` (equivalently
`g.reverse = C (g.coeff 0) * g` when `g` is monic). -/
def IsSelfReciprocalPoly (g : R[X]) : Prop :=
  g.coeff 0 ≠ 0 ∧ C g.leadingCoeff * g.reverse = C (g.coeff 0) * g

/-- Defining equation for `Polynomial.IsSelfReciprocalPoly`. -/
theorem isSelfReciprocalPoly_def (g : R[X]) :
    g.IsSelfReciprocalPoly ↔ g.coeff 0 ≠ 0 ∧ C g.leadingCoeff * g.reverse = C (g.coeff 0) * g :=
  Iff.rfl

/-- Unfolding `Polynomial.IsSelfReciprocalPoly` into constant-term nonvanishing and
reciprocal scaling. -/
theorem isSelfReciprocalPoly_iff {g : R[X]} :
    g.IsSelfReciprocalPoly ↔ g.coeff 0 ≠ 0 ∧ C g.leadingCoeff * g.reverse = C (g.coeff 0) * g :=
  Iff.rfl

/-- A self-reciprocal polynomial has nonzero constant term. -/
theorem IsSelfReciprocalPoly.coeff_zero_ne_zero {g : R[X]} (hg : g.IsSelfReciprocalPoly) :
    g.coeff 0 ≠ 0 :=
  hg.1

/-- A self-reciprocal polynomial is nonzero. -/
theorem IsSelfReciprocalPoly.ne_zero {g : R[X]} (hg : g.IsSelfReciprocalPoly) : g ≠ 0 := fun h ↦
  hg.coeff_zero_ne_zero (by simp [h])

/-- A self-reciprocal polynomial has nonzero leading coefficient. -/
theorem IsSelfReciprocalPoly.leadingCoeff_ne_zero {g : R[X]} (hg : g.IsSelfReciprocalPoly) :
    g.leadingCoeff ≠ 0 :=
  Polynomial.leadingCoeff_ne_zero.mpr hg.ne_zero

/-- The reciprocal of a self-reciprocal polynomial has the same `natDegree` as `g`. -/
theorem IsSelfReciprocalPoly.natDegree_reverse {g : R[X]} (hg : g.IsSelfReciprocalPoly) :
    g.reverse.natDegree = g.natDegree := by
  rw [Polynomial.reverse_natDegree,
    Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr hg.coeff_zero_ne_zero), Nat.sub_zero]

/-- For a monic self-reciprocal polynomial `g`, `g.reverse = C (g.coeff 0) * g`. -/
theorem IsSelfReciprocalPoly.reverse_eq_of_monic {g : R[X]} (hg : g.IsSelfReciprocalPoly)
    (hm : g.Monic) : g.reverse = C (g.coeff 0) * g := by
  have h := hg.2
  rwa [hm.leadingCoeff, map_one, one_mul] at h

/-- A monic polynomial `g` is self-reciprocal iff `g.coeff 0 ≠ 0` and
`g.reverse = C (g.coeff 0) * g`. -/
theorem isSelfReciprocalPoly_iff_reverse_eq_of_monic {g : R[X]} (hm : g.Monic) :
    g.IsSelfReciprocalPoly ↔ g.coeff 0 ≠ 0 ∧ g.reverse = C (g.coeff 0) * g := by
  rw [isSelfReciprocalPoly_iff, hm.leadingCoeff, map_one, one_mul]

/-- The constant polynomial `1` is self-reciprocal over any nontrivial semiring. -/
theorem isSelfReciprocalPoly_one [Nontrivial R] : (1 : R[X]).IsSelfReciprocalPoly := by
  rw [isSelfReciprocalPoly_iff, ← C_1, reverse_C]
  simp

end Semiring

section CommRing

variable {R : Type*} [CommRing R]

/-- Over any nontrivial commutative ring, `X ^ n - 1` (`n ≠ 0`) is self-reciprocal. -/
theorem isSelfReciprocalPoly_X_pow_sub_one [Nontrivial R] (n : ℕ) [NeZero n] :
    (X ^ n - 1 : R[X]).IsSelfReciprocalPoly := by
  rw [isSelfReciprocalPoly_iff, TauCeti.reverse_X_pow_sub_one]
  have hmon : (X ^ n - 1 : R[X]).Monic := by
    simpa only [C_1] using monic_X_pow_sub_C (1 : R) (NeZero.ne n)
  have hc0 : (X ^ n - 1 : R[X]).coeff 0 = -1 := by
    simp [NeZero.ne' n]
  refine ⟨by rw [hc0]; exact neg_ne_zero.mpr one_ne_zero, ?_⟩
  rw [hmon.leadingCoeff, hc0, map_one, map_neg, map_one, one_mul, neg_one_mul]

section Domain

variable [IsDomain R]

/-- Over an integral domain, the product of two self-reciprocal polynomials is self-reciprocal. -/
theorem IsSelfReciprocalPoly.mul {f g : R[X]} (hf : f.IsSelfReciprocalPoly)
    (hg : g.IsSelfReciprocalPoly) : (f * g).IsSelfReciprocalPoly := by
  rw [isSelfReciprocalPoly_iff, mul_coeff_zero, leadingCoeff_mul, reverse_mul_of_domain, map_mul,
    map_mul]
  refine ⟨mul_ne_zero hf.coeff_zero_ne_zero hg.coeff_zero_ne_zero, ?_⟩
  calc
    C f.leadingCoeff * C g.leadingCoeff * (f.reverse * g.reverse)
        = (C f.leadingCoeff * f.reverse) * (C g.leadingCoeff * g.reverse) := by ring
    _ = (C (f.coeff 0) * f) * (C (g.coeff 0) * g) := by rw [hf.2, hg.2]
    _ = C (f.coeff 0) * C (g.coeff 0) * (f * g) := by ring

/-- Rescaling a polynomial by a unit constant preserves `IsSelfReciprocalPoly` over an integral
domain. -/
theorem isSelfReciprocalPoly_C_mul_unit (u : Rˣ) (g : R[X]) :
    (C (u : R) * g).IsSelfReciprocalPoly ↔ g.IsSelfReciprocalPoly := by
  rw [isSelfReciprocalPoly_iff, isSelfReciprocalPoly_iff, mul_coeff_zero, coeff_C_zero,
    leadingCoeff_mul, leadingCoeff_C, reverse_mul_of_domain, reverse_C]
  have hu : (u : R) ≠ 0 := u.ne_zero
  refine and_congr ⟨fun h ↦ right_ne_zero_of_mul h, fun h ↦ mul_ne_zero hu h⟩
    ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' : C (u : R) * C (u : R) * (C g.leadingCoeff * g.reverse) =
        C (u : R) * C (u : R) * (C (g.coeff 0) * g) := by
      calc
        C (u : R) * C (u : R) * (C g.leadingCoeff * g.reverse)
            = C ((u : R) * g.leadingCoeff) * (C (u : R) * g.reverse) := by simp only [map_mul]; ring
        _ = C ((u : R) * g.coeff 0) * (C (u : R) * g) := h
        _ = C (u : R) * C (u : R) * (C (g.coeff 0) * g) := by simp only [map_mul]; ring
    exact mul_left_cancel₀ (mul_ne_zero (C_ne_zero.mpr hu) (C_ne_zero.mpr hu)) h'
  · calc
      C ((u : R) * g.leadingCoeff) * (C (u : R) * g.reverse)
          = C (u : R) * C (u : R) * (C g.leadingCoeff * g.reverse) := by simp only [map_mul]; ring
      _ = C (u : R) * C (u : R) * (C (g.coeff 0) * g) := by rw [h]
      _ = C ((u : R) * g.coeff 0) * (C (u : R) * g) := by simp only [map_mul]; ring

/-- Over an integral domain (`n ≠ 0`), if `f * g = X ^ n - 1` and `g` is self-reciprocal, then
`f` is also self-reciprocal. -/
theorem IsSelfReciprocalPoly.div_of_mul_eq {n : ℕ} [NeZero n] {f g : R[X]}
    (hfg : f * g = X ^ n - 1) (hg : g.IsSelfReciprocalPoly) : f.IsSelfReciprocalPoly := by
  have hXn0 : (X ^ n - 1 : R[X]) ≠ 0 :=
    TauCeti.ne_zero_of_dvd_X_pow_sub_one (dvd_refl (X ^ n - 1 : R[X]))
  have hf0 : f ≠ 0 := fun h ↦ hXn0 (by rw [h, zero_mul] at hfg; exact hfg.symm)
  have hg0 : g ≠ 0 := hg.ne_zero
  have h0 : f.coeff 0 * g.coeff 0 = -1 := by
    have h := congrArg (fun p : R[X] ↦ p.coeff 0) hfg
    simpa [mul_coeff_zero, NeZero.ne' n] using h
  have hf_c0 : f.coeff 0 ≠ 0 := fun h ↦
    one_ne_zero (neg_eq_zero.mp (by rw [h, zero_mul] at h0; exact h0.symm))
  have hlc : f.leadingCoeff * g.leadingCoeff = 1 := by
    have hmon : (X ^ n - 1 : R[X]).Monic := by
      simpa only [C_1] using monic_X_pow_sub_C (1 : R) (NeZero.ne n)
    have h := congrArg leadingCoeff hfg
    rwa [leadingCoeff_mul, hmon.leadingCoeff] at h
  have hrev : f.reverse * g.reverse = -(f * g) := by
    rw [← reverse_mul_of_domain, hfg, TauCeti.reverse_X_pow_sub_one]
  have hscaled : (C f.leadingCoeff * f.reverse) * (C g.leadingCoeff * g.reverse) =
      (C (f.coeff 0) * f) * (C (g.coeff 0) * g) := by
    calc
      (C f.leadingCoeff * f.reverse) * (C g.leadingCoeff * g.reverse)
          = C (f.leadingCoeff * g.leadingCoeff) * (f.reverse * g.reverse) := by
            simp only [map_mul]; ring
      _ = -(f * g) := by rw [hlc, map_one, one_mul, hrev]
      _ = C (-1 : R) * (f * g) := by simp
      _ = C (f.coeff 0 * g.coeff 0) * (f * g) := by rw [h0]
      _ = (C (f.coeff 0) * f) * (C (g.coeff 0) * g) := by simp only [map_mul]; ring
  rw [hg.2] at hscaled
  have hcg0 : C (g.coeff 0) * g ≠ 0 :=
    mul_ne_zero (C_ne_zero.mpr hg.coeff_zero_ne_zero) hg0
  exact ⟨hf_c0, mul_right_cancel₀ hcg0 hscaled⟩

end Domain

end CommRing

section Field

variable {F : Type*} [Field F]

/-- Over a field `F`, a self-reciprocal polynomial `g` satisfies
`g.reverse = C (g.coeff 0 * g.leadingCoeff⁻¹) * g`. -/
theorem IsSelfReciprocalPoly.reverse_eq {g : F[X]} (hg : g.IsSelfReciprocalPoly) :
    g.reverse = C (g.coeff 0 * g.leadingCoeff⁻¹) * g := by
  have hlc : C g.leadingCoeff ≠ 0 := C_ne_zero.mpr hg.leadingCoeff_ne_zero
  apply mul_left_cancel₀ hlc
  rw [hg.2, ← mul_assoc, ← map_mul, mul_comm g.leadingCoeff (g.coeff 0 * g.leadingCoeff⁻¹),
    mul_assoc, inv_mul_cancel₀ hg.leadingCoeff_ne_zero, mul_one]

/-- Over a field `F`, if `g.coeff 0 ≠ 0` and `g.reverse ∣ g`, then `g` is self-reciprocal. -/
theorem isSelfReciprocalPoly_of_reverse_dvd {g : F[X]} (hc0 : g.coeff 0 ≠ 0)
    (hdvd : g.reverse ∣ g) : g.IsSelfReciprocalPoly := by
  have hg0 : g ≠ 0 := fun h ↦ hc0 (by simp [h])
  have hrev_deg : g.reverse.natDegree = g.natDegree := by
    rw [Polynomial.reverse_natDegree, Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr hc0),
      Nat.sub_zero]
  obtain ⟨q, hq⟩ := hdvd
  have hq0 : q ≠ 0 := fun h ↦ hg0 (by rw [hq, h, mul_zero])
  have hrev0 : g.reverse ≠ 0 := fun h ↦ hg0 (by rw [hq, h, zero_mul])
  have hdeg_q : q.natDegree = 0 := by
    have hd := congrArg natDegree hq
    rw [natDegree_mul hrev0 hq0, hrev_deg] at hd
    omega
  have hqC : q = C (q.coeff 0) := eq_C_of_natDegree_eq_zero hdeg_q
  have hgc : g = C (q.coeff 0) * g.reverse := by
    nth_rw 1 [hq, hqC]
    ring
  have hlc : g.leadingCoeff = q.coeff 0 * g.reverse.leadingCoeff := by
    have h := congrArg leadingCoeff hgc
    simpa [leadingCoeff_mul] using h
  have hrev_lc : g.reverse.leadingCoeff = g.coeff 0 := by
    rw [Polynomial.leadingCoeff, hrev_deg, coeff_reverse, revAt_le le_rfl, Nat.sub_self]
  refine ⟨hc0, ?_⟩
  calc
    C g.leadingCoeff * g.reverse
        = C (q.coeff 0 * g.coeff 0) * g.reverse := by rw [hlc, hrev_lc]
    _ = C (g.coeff 0) * (C (q.coeff 0) * g.reverse) := by simp only [map_mul]; ring
    _ = C (g.coeff 0) * g := by rw [← hgc]

/-- Over a field `F`, a polynomial `g` with `g.coeff 0 ≠ 0` is self-reciprocal if and only if
`g ∣ g.reverse`. -/
theorem isSelfReciprocalPoly_iff_dvd_reverse {g : F[X]} (hc0 : g.coeff 0 ≠ 0) :
    g.IsSelfReciprocalPoly ↔ g ∣ g.reverse := by
  refine ⟨fun hg ↦ ⟨C (g.coeff 0 * g.leadingCoeff⁻¹), by rw [hg.reverse_eq, mul_comm]⟩,
    fun hdvd ↦ ?_⟩
  have hg0 : g ≠ 0 := fun h ↦ hc0 (by simp [h])
  have hrev_deg : g.reverse.natDegree = g.natDegree := by
    rw [Polynomial.reverse_natDegree, Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr hc0),
      Nat.sub_zero]
  obtain ⟨q, hq⟩ := hdvd
  have hq0 : q ≠ 0 := fun h ↦ by
    have hrev0 : g.reverse = 0 := by rw [hq, h, mul_zero]
    have hrev_lc : g.reverse.leadingCoeff = g.coeff 0 := by
      rw [Polynomial.leadingCoeff, hrev_deg, coeff_reverse, revAt_le le_rfl, Nat.sub_self]
    exact hc0 (by rw [hrev0, leadingCoeff_zero] at hrev_lc; exact hrev_lc.symm)
  have hdeg_q : q.natDegree = 0 := by
    have hd := congrArg natDegree hq
    rw [natDegree_mul hg0 hq0, hrev_deg] at hd
    omega
  obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp hdeg_q
  have hrevc : g.reverse = C c * g := by rw [hq, ← hc, mul_comm]
  have hc_ne : c ≠ 0 := fun h ↦ hq0 (by rw [← hc, h, map_zero])
  exact isSelfReciprocalPoly_of_reverse_dvd hc0 ⟨C c⁻¹, by
    rw [hrevc, mul_comm (C c), mul_assoc, ← map_mul, mul_inv_cancel₀ hc_ne, map_one, mul_one]⟩

/-- Over a field `F`, a polynomial `g` with `g.coeff 0 ≠ 0` is self-reciprocal if and only if
`g.reverse ∣ g`. -/
theorem isSelfReciprocalPoly_iff_reverse_dvd {g : F[X]} (hc0 : g.coeff 0 ≠ 0) :
    g.IsSelfReciprocalPoly ↔ g.reverse ∣ g :=
  ⟨fun hg ↦ ⟨C (g.leadingCoeff * (g.coeff 0)⁻¹), by
    calc
      g = C (1 : F) * g := by simp
      _ = C ((g.coeff 0)⁻¹ * g.coeff 0) * g := by rw [inv_mul_cancel₀ hc0]
      _ = C (g.coeff 0)⁻¹ * (C (g.coeff 0) * g) := by rw [map_mul, mul_assoc]
      _ = C (g.coeff 0)⁻¹ * (C g.leadingCoeff * g.reverse) := by rw [hg.2]
      _ = g.reverse * C (g.leadingCoeff * (g.coeff 0)⁻¹) := by rw [map_mul]; ring⟩,
    isSelfReciprocalPoly_of_reverse_dvd hc0⟩

end Field

end Polynomial

namespace CodingTheory

/-! ### Coordinate reversal weight and inner-product properties -/

section ReverseWeight

variable {R : Type*} [Semiring R]

/-- Coordinate reversal preserves Hamming weight. -/
@[simp]
theorem hammingNorm_wordReverse [DecidableEq R] (n : ℕ) (v : Fin n → R) :
    hammingNorm (wordReverse R n v) = hammingNorm v :=
  Equiv.hammingNorm_comp Fin.revPerm v

end ReverseWeight

section ReverseDotProduct

variable {R : Type*} [CommSemiring R]

/-- Coordinate reversal preserves the Euclidean dot product on `Fin n → R`. -/
@[simp]
theorem dotProduct_wordReverse (n : ℕ) (u v : Fin n → R) :
    wordReverse R n u ⬝ᵥ wordReverse R n v = u ⬝ᵥ v := by
  simp only [dotProduct, wordReverse_apply]
  exact Equiv.sum_comp Fin.revPerm (fun i ↦ u i * v i)

end ReverseDotProduct

end CodingTheory

/-! ### Quotient ideals, unique monic generators, and reversible predicates on `LinearCode` -/

namespace TauCeti.LinearCode

open TauCeti CodingTheory

section ReversiblePredicates

section Semiring

variable {R : Type*} [Semiring R]

/-- A linear code `C : LinearCode R (Fin n)` is **reversible** if it is closed under coordinate
reversal (`CodingTheory.wordReverse R n`). -/
def IsReversibleCode {n : ℕ} (C : LinearCode R (Fin n)) : Prop :=
  ∀ v ∈ C, wordReverse R n v ∈ C

/-- Defining equation for `IsReversibleCode`. -/
theorem isReversibleCode_def {n : ℕ} (C : LinearCode R (Fin n)) :
    IsReversibleCode C ↔ ∀ v ∈ C, wordReverse R n v ∈ C := Iff.rfl

/-- Unfolding `IsReversibleCode` to pointwise closure under `CodingTheory.wordReverse R n`. -/
theorem isReversibleCode_iff {n : ℕ} {C : LinearCode R (Fin n)} :
    IsReversibleCode C ↔ ∀ v ∈ C, wordReverse R n v ∈ C := Iff.rfl

/-- A linear code is reversible if and only if `C.map (wordReverse R n).toLinearMap ≤ C`. -/
theorem isReversibleCode_iff_map_le {n : ℕ} {C : LinearCode R (Fin n)} :
    IsReversibleCode C ↔ C.map (wordReverse R n).toLinearMap ≤ C := by
  rw [isReversibleCode_iff, Submodule.map_le_iff_le_comap]
  rfl

/-- A linear code is reversible if and only if `C.map (wordReverse R n).toLinearMap = C`. -/
theorem isReversibleCode_iff_map_eq {n : ℕ} {C : LinearCode R (Fin n)} :
    IsReversibleCode C ↔ C.map (wordReverse R n).toLinearMap = C := by
  refine ⟨fun h ↦ le_antisymm (isReversibleCode_iff_map_le.mp h) fun v hv ↦
    ⟨wordReverse R n v, h v hv, wordReverse_wordReverse n v⟩,
    fun h ↦ isReversibleCode_iff_map_le.mpr h.le⟩

/-- A linear code `C : LinearCode R (Fin n)` is a **reversible cyclic code** if it is both cyclic
and reversible. -/
def IsReversibleCyclicCode {n : ℕ} (C : LinearCode R (Fin n)) : Prop :=
  IsCyclicCode C ∧ IsReversibleCode C

/-- Defining equation for `IsReversibleCyclicCode`. -/
theorem isReversibleCyclicCode_def {n : ℕ} (C : LinearCode R (Fin n)) :
    IsReversibleCyclicCode C ↔ IsCyclicCode C ∧ IsReversibleCode C := Iff.rfl

/-- Unfolding `IsReversibleCyclicCode` into `IsCyclicCode C ∧ IsReversibleCode C`. -/
theorem isReversibleCyclicCode_iff {n : ℕ} {C : LinearCode R (Fin n)} :
    IsReversibleCyclicCode C ↔ IsCyclicCode C ∧ IsReversibleCode C := Iff.rfl

end Semiring

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- The Euclidean dual of a reversible code over any commutative semiring is reversible. -/
theorem IsReversibleCode.euclideanDual {n : ℕ} {C : LinearCode R (Fin n)}
    (hC : IsReversibleCode C) : IsReversibleCode (Submodule.euclideanDual C) := by
  intro y hy
  rw [Submodule.mem_euclideanDual] at hy ⊢
  intro x hx
  have hxrev : wordReverse R n x ∈ C := hC x hx
  have hdot := hy (wordReverse R n x) hxrev
  nth_rw 1 [← wordReverse_wordReverse n y] at hdot
  rwa [dotProduct_wordReverse] at hdot

end CommSemiring

end ReversiblePredicates

section QuotientIdeal

/-- Over any commutative ring `R` (`n ≠ 0`), a linear code `C : LinearCode R (Fin n)` is cyclic if
and only if its image under `cyclicQuotLinearEquiv R n` is an ideal of
`R[X] ⧸ Ideal.span {X ^ n - 1}`. -/
theorem isCyclicCode_iff_exists_ideal {R : Type*} [CommRing R] {n : ℕ} [NeZero n]
    (C : LinearCode R (Fin n)) :
    IsCyclicCode C ↔
      ∃ I : Ideal (R[X] ⧸ Ideal.span ({X ^ n - 1} : Set R[X])),
        C.map (cyclicQuotLinearEquiv R n).toLinearMap = I.restrictScalars R := by
  set Q := R[X] ⧸ Ideal.span ({X ^ n - 1} : Set R[X])
  set e := cyclicQuotLinearEquiv R n
  constructor
  · intro hC
    have hmulX : ∀ y ∈ C.map e.toLinearMap, Ideal.Quotient.mk _ X * y ∈ C.map e.toLinearMap := by
      rintro y ⟨v, hv, rfl⟩
      exact ⟨cyclicShift R n v, hC v hv, cyclicQuotLinearEquiv_cyclicShift v⟩
    have hmulXpow : ∀ (k : ℕ) (y : Q),
        y ∈ C.map e.toLinearMap → Ideal.Quotient.mk _ (X ^ k) * y ∈ C.map e.toLinearMap := by
      intro k y hy
      induction k with
      | zero => simpa using hy
      | succ k ih =>
        rw [pow_succ', map_mul, mul_assoc]
        exact hmulX _ ih
    have hmul : ∀ (q y : Q), y ∈ C.map e.toLinearMap → q * y ∈ C.map e.toLinearMap := by
      intro q y hy
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
      induction f using Polynomial.induction_on' with
      | add f₁ f₂ ih₁ ih₂ =>
        rw [map_add, add_mul]
        exact (C.map e.toLinearMap).add_mem ih₁ ih₂
      | monomial k a =>
        rw [← C_mul_X_pow_eq_monomial, map_mul, mul_assoc]
        have hsmul : Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set R[X])) (Polynomial.C a) *
            (Ideal.Quotient.mk _ (X ^ k) * y) =
            a • (Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set R[X])) (X ^ k) * y) := by
          rw [Algebra.smul_def]
          rfl
        rw [hsmul]
        exact (C.map e.toLinearMap).smul_mem a (hmulXpow k y hy)
    refine ⟨{
      carrier := C.map e.toLinearMap
      zero_mem' := (C.map e.toLinearMap).zero_mem
      add_mem' := (C.map e.toLinearMap).add_mem
      smul_mem' := fun q y hy ↦ hmul q y hy }, rfl⟩
  · rintro ⟨I, hI⟩ v hv
    have hv' : e v ∈ I := by
      have : e v ∈ C.map e.toLinearMap := Submodule.mem_map_of_mem hv
      rwa [hI] at this
    have hxv : e (cyclicShift R n v) ∈ C.map e.toLinearMap := by
      rw [hI, Submodule.restrictScalars_mem, cyclicQuotLinearEquiv_cyclicShift]
      exact I.mul_mem_left _ hv'
    obtain ⟨w, hw, hwe⟩ := hxv
    exact (e.injective hwe) ▸ hw

end QuotientIdeal

end TauCeti.LinearCode

namespace InformationTheory

open TauCeti TauCeti.LinearCode

section QuotientAndMonic

private lemma monic_X_pow_sub_one_aux {R : Type*} [Ring R] (n : ℕ) [NeZero n] :
    (X ^ n - 1 : R[X]).Monic := by
  simpa only [C_1] using monic_X_pow_sub_C (1 : R) (NeZero.ne n)

private lemma natDegree_X_pow_sub_one_aux {R : Type*} [Ring R] [Nontrivial R] (n : ℕ) :
    (X ^ n - 1 : R[X]).natDegree = n := by
  rw [← C_1, natDegree_X_pow_sub_C]

section FieldMonic

variable {F : Type*} [Field F]

/-- Over a field `F` (`n ≠ 0`), for divisors `g₁, g₂ ∣ X ^ n - 1`,
`cyclicCodeOfGenPoly n g₂ ≤ cyclicCodeOfGenPoly n g₁` if and only if `g₁ ∣ g₂`. -/
theorem cyclicCodeOfGenPoly_le_iff_dvd {n : ℕ} [NeZero n] {g₁ g₂ : F[X]}
    (hd₁ : g₁ ∣ X ^ n - 1) (hd₂ : g₂ ∣ X ^ n - 1) :
    cyclicCodeOfGenPoly n g₂ ≤ cyclicCodeOfGenPoly n g₁ ↔ g₁ ∣ g₂ := by
  refine ⟨fun hle ↦ ?_, fun hdvd ↦ cyclicCodeOfGenPoly_antitone hdvd⟩
  have hXn0 : (X ^ n - 1 : F[X]) ≠ 0 := ne_zero_of_dvd_X_pow_sub_one (dvd_refl (X ^ n - 1 : F[X]))
  have hg₂_deg : g₂.natDegree ≤ n := natDegree_le_of_dvd_X_pow_sub_one hd₂
  rcases eq_or_lt_of_le hg₂_deg with heq | hlt
  · have hassoc : Associated g₂ (X ^ n - 1) :=
      Polynomial.associated_of_dvd_of_natDegree_le hd₂ hXn0
        (by rw [natDegree_X_pow_sub_one_aux n, heq])
    exact dvd_trans hd₁ hassoc.symm.dvd
  · have hg₂0 : g₂ ≠ 0 := ne_zero_of_dvd_X_pow_sub_one hd₂
    have hmem : polyToCodeword n g₂ ∈ cyclicCodeOfGenPoly n g₁ :=
      hle (polyToCodeword_mem_cyclicCodeOfGenPoly_of_degree_lt
        ((Polynomial.natDegree_lt_iff_degree_lt hg₂0).mp hlt) (dvd_refl g₂))
    rwa [mem_cyclicCodeOfGenPoly, codewordToPoly_polyToCodeword_of_natDegree_lt hlt] at hmem

/-- Over a field `F` (`n ≠ 0`), two monic divisors `g₁, g₂ ∣ X ^ n - 1` generate the same cyclic
code if and only if `g₁ = g₂`. -/
theorem cyclicCodeOfGenPoly_eq_iff_of_monic {n : ℕ} [NeZero n] {g₁ g₂ : F[X]}
    (hm₁ : g₁.Monic) (hd₁ : g₁ ∣ X ^ n - 1) (hm₂ : g₂.Monic) (hd₂ : g₂ ∣ X ^ n - 1) :
    cyclicCodeOfGenPoly n g₁ = cyclicCodeOfGenPoly n g₂ ↔ g₁ = g₂ := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  have h12 : g₁ ∣ g₂ := (cyclicCodeOfGenPoly_le_iff_dvd hd₁ hd₂).mp heq.ge
  have h21 : g₂ ∣ g₁ := (cyclicCodeOfGenPoly_le_iff_dvd hd₂ hd₁).mp heq.le
  exact Polynomial.eq_of_monic_of_associated hm₁ hm₂ (associated_of_dvd_dvd h12 h21)

/-- Over a field `F`, the intersection of `cyclicCodeOfGenPoly n g₁` and
`cyclicCodeOfGenPoly n g₂` is generated by `EuclideanDomain.lcm g₁ g₂`. -/
theorem cyclicCodeOfGenPoly_inf_eq_lcm [DecidableEq F] (n : ℕ) (g₁ g₂ : F[X]) :
    cyclicCodeOfGenPoly n g₁ ⊓ cyclicCodeOfGenPoly n g₂ =
      cyclicCodeOfGenPoly n (EuclideanDomain.lcm g₁ g₂) := by
  ext v
  simp only [Submodule.mem_inf, mem_cyclicCodeOfGenPoly]
  exact EuclideanDomain.lcm_dvd_iff.symm

end FieldMonic

end QuotientAndMonic

end InformationTheory

namespace TauCeti.LinearCode

open TauCeti InformationTheory

/-- **Unique monic generator polynomial of a cyclic code over a field**: for every field `F`,
`n ≠ 0`, and cyclic code `C : LinearCode F (Fin n)`, there exists a unique monic polynomial
`g ∈ F[X]` such that `g ∣ X ^ n - 1` and `C = cyclicCodeOfGenPoly n g`. -/
theorem existsUnique_monic_dvd_cyclicCodeOfGenPoly {F : Type*} [Field F] {n : ℕ} [NeZero n]
    (C : LinearCode F (Fin n)) (hC : IsCyclicCode C) :
    ∃! g : F[X], g.Monic ∧ g ∣ X ^ n - 1 ∧ C = cyclicCodeOfGenPoly n g := by
  refine existsUnique_of_exists_of_unique ?_ ?_
  · by_cases hbot : C = ⊥
    · subst hbot
      exact ⟨X ^ n - 1, by simpa only [C_1] using monic_X_pow_sub_C (1 : F) (NeZero.ne n),
        dvd_refl _, (cyclicCodeOfGenPoly_X_pow_sub_one (R := F) (n := n)).symm⟩
    · obtain ⟨I, hI⟩ := (isCyclicCode_iff_exists_ideal C).mp hC
      set e := cyclicQuotLinearEquiv F n
      have hmem_iff : ∀ v : Fin n → F,
          v ∈ C ↔ Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set F[X])) (codewordToPoly v) ∈ I :=
        fun v ↦ by
          have h1 : v ∈ C ↔ e v ∈ C.map e.toLinearMap :=
            ⟨fun hv ↦ Submodule.mem_map_of_mem hv, fun ⟨w, hw, hwe⟩ ↦ e.injective hwe ▸ hw⟩
          rw [h1, hI, Submodule.restrictScalars_mem, cyclicQuotLinearEquiv_apply]
      let S : Set ℕ := {d : ℕ | ∃ v ∈ C, v ≠ 0 ∧ (codewordToPoly v).natDegree = d}
      obtain ⟨v₀, hv₀C, hv₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      have hSne : S.Nonempty := ⟨(codewordToPoly v₀).natDegree, v₀, hv₀C, hv₀ne, rfl⟩
      obtain ⟨v, hvC, hvne, hvmin⟩ := Nat.sInf_mem hSne
      have hmin : ∀ w ∈ C, w ≠ 0 → (codewordToPoly v).natDegree ≤ (codewordToPoly w).natDegree :=
        fun w hwC hwne ↦ hvmin ▸ Nat.sInf_le ⟨w, hwC, hwne, rfl⟩
      set p := codewordToPoly v
      have hp0 : p ≠ 0 := fun h ↦ hvne (codewordToPoly_injective (by simpa [p] using h))
      have hpn : p.natDegree < n := natDegree_codewordToPoly_lt v
      set g : F[X] := Polynomial.C p.leadingCoeff⁻¹ * p
      have hg_mon : g.Monic := by
        rw [show g = p * Polynomial.C p.leadingCoeff⁻¹ by ring]
        exact monic_mul_leadingCoeff_inv hp0
      have hg_deg : g.natDegree = p.natDegree := natDegree_C_mul_of_mul_ne_zero (by
        rw [inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hp0)]; exact one_ne_zero)
      have hgI : Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set F[X])) g ∈ I := by
        have hvI := (hmem_iff v).mp hvC
        rw [show g = Polynomial.C p.leadingCoeff⁻¹ * p from rfl, map_mul]
        exact I.mul_mem_left _ hvI
      have hrem_zero : ∀ f : F[X],
          Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set F[X])) f ∈ I → f %ₘ g = 0 := by
        intro f hfI
        by_contra hr0
        have hr_deg_lt : (f %ₘ g).natDegree < p.natDegree := by
          rw [← hg_deg, natDegree_lt_iff_degree_lt hr0, ← degree_eq_natDegree hg_mon.ne_zero]
          exact degree_modByMonic_lt f hg_mon
        have hrn : (f %ₘ g).natDegree < n := lt_trans hr_deg_lt hpn
        set w := polyToCodeword n (f %ₘ g)
        have hcw : codewordToPoly w = f %ₘ g := codewordToPoly_polyToCodeword_of_natDegree_lt hrn
        have hwne : w ≠ 0 := fun h ↦ hr0 (by simpa [w, h] using hcw.symm)
        have hrI : Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set F[X])) (f %ₘ g) ∈ I := by
          have hdiv : f %ₘ g = f - g * (f /ₘ g) := eq_sub_of_add_eq (modByMonic_add_div f g)
          rw [hdiv, map_sub, map_mul]
          exact I.sub_mem hfI (I.mul_mem_right _ hgI)
        have hwC : w ∈ C := (hmem_iff w).mpr (by rwa [hcw])
        have hle := hmin w hwC hwne
        rw [hcw] at hle
        omega
      have hgdvd : g ∣ X ^ n - 1 := by
        rw [← modByMonic_eq_zero_iff_dvd hg_mon]
        refine hrem_zero (X ^ n - 1) ?_
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)]
        exact I.zero_mem
      refine ⟨g, hg_mon, hgdvd, ?_⟩
      ext w
      rw [hmem_iff w, mem_cyclicCodeOfGenPoly]
      refine ⟨fun hwI ↦ ?_, fun ⟨q, hq⟩ ↦ ?_⟩
      · rw [← modByMonic_eq_zero_iff_dvd hg_mon]
        exact hrem_zero (codewordToPoly w) hwI
      · rw [hq, map_mul]
        exact I.mul_mem_right _ hgI
  · rintro g₁ g₂ ⟨hm₁, hd₁, hC₁⟩ ⟨hm₂, hd₂, hC₂⟩
    exact (cyclicCodeOfGenPoly_eq_iff_of_monic hm₁ hd₁ hm₂ hd₂).mp (hC₁.symm.trans hC₂)

end TauCeti.LinearCode

namespace InformationTheory

open TauCeti TauCeti.LinearCode CodingTheory

section BasicReversibleExamples

variable {R : Type*} [Semiring R]

/-- The zero code `⊥` is reversible. -/
theorem isReversibleCode_bot (n : ℕ) : IsReversibleCode (⊥ : LinearCode R (Fin n)) := by
  intro v hv
  rw [Submodule.mem_bot] at hv ⊢
  rw [hv, map_zero]

/-- The full word space `⊤` is reversible. -/
theorem isReversibleCode_top (n : ℕ) : IsReversibleCode (⊤ : LinearCode R (Fin n)) :=
  fun _ _ ↦ Submodule.mem_top

/-- The repetition code `repetitionCode R (Fin n)` is reversible. -/
theorem isReversibleCode_repetitionCode (n : ℕ) :
    IsReversibleCode (repetitionCode R (Fin n)) := by
  intro v hv
  obtain ⟨a, rfl⟩ := (mem_repetitionCode R (Fin n)).mp hv
  exact (mem_repetitionCode R (Fin n)).mpr ⟨a, funext fun _ ↦ rfl⟩

/-- The single-parity-check code `singleParityCheckCode R (Fin n)` is reversible. -/
theorem isReversibleCode_singleParityCheckCode (n : ℕ) :
    IsReversibleCode (singleParityCheckCode R (Fin n)) := by
  intro v hv
  rw [mem_singleParityCheckCode] at hv ⊢
  change (∑ i : Fin n, v (Fin.revPerm i)) = 0
  rw [Equiv.sum_comp Fin.revPerm v, hv]

end BasicReversibleExamples

section PolyReverse

variable {R : Type*} [CommSemiring R]

private lemma coeff_codewordToPoly_eq_ite_aux {n : ℕ} (v : Fin n → R) (k : ℕ) :
    (codewordToPoly v).coeff k = if h : k < n then v ⟨k, h⟩ else 0 := by
  classical
  change (Polynomial.lcoeff R k) (∑ i : Fin n, Polynomial.monomial (i : ℕ) (v i)) = _
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨k, h⟩]
    · simp
    · intro i _ hi
      have hne : (i : ℕ) ≠ k := fun hval ↦ hi (Fin.ext hval)
      simp [hne]
    · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
  · refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hne : (i : ℕ) ≠ k := fun hval ↦ h (hval ▸ i.isLt)
    simp [hne]

/-- For any word `v : Fin n → R` (`n ≠ 0`), `codewordToPoly (wordReverse R n v)` equals
`Polynomial.reflect (n - 1) (codewordToPoly v)`. -/
theorem codewordToPoly_wordReverse {n : ℕ} [NeZero n] (v : Fin n → R) :
    codewordToPoly (wordReverse R n v) = Polynomial.reflect (n - 1) (codewordToPoly v) := by
  have hpos : 0 < n := NeZero.pos n
  ext m
  rw [coeff_codewordToPoly_eq_ite_aux, coeff_reflect, coeff_codewordToPoly_eq_ite_aux]
  by_cases hm : m < n <;> by_cases hrev : revAt (n - 1) m < n
  · simp only [hm, hrev, ↓reduceDIte, wordReverse_apply]
    congr 1
    refine Fin.ext ?_
    simp only [Fin.val_rev]
    rw [revAt_le (by omega)]
    omega
  · rw [revAt_le (by omega)] at hrev
    omega
  · have hmN : n - 1 < m := by omega
    rw [revAt_eq_self_of_lt hmN] at hrev
    omega
  · simp [hm, hrev]

end PolyReverse

section MasseyReversible

private lemma reflect_eq_reverse_mul_X_pow_aux {R : Type*} [Semiring R] {N : ℕ} {p : R[X]}
    (hp : p.natDegree ≤ N) :
    Polynomial.reflect N p = p.reverse * X ^ (N - p.natDegree) := by
  ext m
  rw [coeff_reflect, coeff_mul_X_pow']
  split_ifs with hm
  · rw [coeff_reverse]
    by_cases hmN : m ≤ N
    · rw [revAt_le hmN, revAt_le (by omega)]
      congr 1
      omega
    · rw [revAt_eq_self_of_lt (Nat.lt_of_not_ge hmN), revAt_eq_self_of_lt (by omega),
        coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]
  · have hmN : m ≤ N := by omega
    rw [revAt_le hmN, coeff_eq_zero_of_natDegree_lt (by omega)]

private lemma dvd_mul_X_pow_of_coeff_zero_ne_zero {F : Type*} [Field F] {g f : F[X]}
    (hc0 : g.coeff 0 ≠ 0) (k : ℕ) (hdvd : g ∣ f * X ^ k) : g ∣ f := by
  have hcopX : IsCoprime g X := by
    refine EuclideanDomain.isCoprime_of_dvd (fun ⟨_, hX0⟩ ↦ X_ne_zero hX0)
      fun p hp _ hpg hpX ↦ ?_
    obtain ⟨q, hq⟩ := hpX
    rcases irreducible_X.isUnit_or_isUnit hq with hpu | hqu
    · exact absurd hpu hp
    · obtain ⟨u, rfl⟩ := hqu
      have hXp : X ∣ g := dvd_trans ⟨↑u⁻¹, by rw [hq, mul_assoc, Units.mul_inv, mul_one]⟩ hpg
      exact hc0 (Polynomial.X_dvd_iff.mp hXp)
  exact (hcopX.pow_right (n := k)).dvd_of_dvd_mul_right hdvd

/-- **Massey's (1964) characterization of reversible cyclic codes**: over any field `F` (`n ≠ 0`),
for `g ∣ X ^ n - 1`, the cyclic code `cyclicCodeOfGenPoly n g` is reversible if and only if
`g` is self-reciprocal. -/
theorem isReversibleCode_cyclicCodeOfGenPoly_iff {F : Type*} [Field F] {n : ℕ} [NeZero n]
    {g : F[X]} (hg : g ∣ X ^ n - 1) :
    IsReversibleCode (cyclicCodeOfGenPoly n g) ↔ g.IsSelfReciprocalPoly := by
  have hXn0 : (X ^ n - 1 : F[X]) ≠ 0 := ne_zero_of_dvd_X_pow_sub_one (dvd_refl (X ^ n - 1 : F[X]))
  have hg0 : g ≠ 0 := ne_zero_of_dvd_X_pow_sub_one hg
  have hc0 : g.coeff 0 ≠ 0 := by
    simpa only [coeff_zero_eq_eval_zero] using eval_zero_ne_zero_of_dvd_X_pow_sub_one hg
  have hgn : g.natDegree ≤ n := natDegree_le_of_dvd_X_pow_sub_one hg
  constructor
  · intro hrev
    rcases eq_or_lt_of_le hgn with heq | hlt
    · have hassoc : Associated (X ^ n - 1) g :=
        (Polynomial.associated_of_dvd_of_natDegree_le hg hXn0
          (by rw [natDegree_X_pow_sub_one_aux n, heq])).symm
      obtain ⟨u, hu⟩ := hassoc
      have hgu : g = Polynomial.C (u : F[X]).leadingCoeff * (X ^ n - 1) := by
        have hu_deg : (u : F[X]).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit u.isUnit
        have hC : (u : F[X]) = Polynomial.C (u : F[X]).leadingCoeff := by
          simpa [Polynomial.leadingCoeff, hu_deg] using Polynomial.eq_C_of_natDegree_eq_zero hu_deg
        rw [← hu, mul_comm, ← hC]
      have hu_unit : IsUnit (u : F[X]).leadingCoeff := by
        rw [isUnit_iff_ne_zero]
        exact Polynomial.leadingCoeff_ne_zero.mpr u.ne_zero
      obtain ⟨c, hc⟩ := hu_unit
      rw [hgu, ← hc, isSelfReciprocalPoly_C_mul_unit]
      exact isSelfReciprocalPoly_X_pow_sub_one n
    · have hv : polyToCodeword n g ∈ cyclicCodeOfGenPoly n g :=
        polyToCodeword_mem_cyclicCodeOfGenPoly_of_degree_lt
          ((Polynomial.natDegree_lt_iff_degree_lt hg0).mp hlt) (dvd_refl g)
      have hvrev := hrev _ hv
      rw [mem_cyclicCodeOfGenPoly, codewordToPoly_wordReverse,
        codewordToPoly_polyToCodeword_of_natDegree_lt hlt,
        reflect_eq_reverse_mul_X_pow_aux (by omega)] at hvrev
      exact (isSelfReciprocalPoly_iff_dvd_reverse hc0).mpr
        (dvd_mul_X_pow_of_coeff_zero_ne_zero hc0 _ hvrev)
  · intro hself v hv
    rw [mem_cyclicCodeOfGenPoly] at hv ⊢
    obtain ⟨q, hq⟩ := hv
    have hv_deg : (codewordToPoly v).natDegree ≤ n - 1 :=
      Nat.le_sub_one_of_lt (natDegree_codewordToPoly_lt v)
    rw [codewordToPoly_wordReverse, reflect_eq_reverse_mul_X_pow_aux hv_deg, hq,
      reverse_mul_of_domain, hself.reverse_eq]
    exact ⟨Polynomial.C (g.coeff 0 * g.leadingCoeff⁻¹) * q.reverse *
      X ^ (n - 1 - (g * q).natDegree), by ring⟩

/-- Over any field `F` (`n ≠ 0`), for `g ∣ X ^ n - 1`, `cyclicCodeOfGenPoly n g` is a reversible
cyclic code if and only if `g` is self-reciprocal. -/
theorem isReversibleCyclicCode_cyclicCodeOfGenPoly_iff {F : Type*} [Field F] {n : ℕ} [NeZero n]
    {g : F[X]} (hg : g ∣ X ^ n - 1) :
    IsReversibleCyclicCode (cyclicCodeOfGenPoly n g) ↔ g.IsSelfReciprocalPoly := by
  rw [isReversibleCyclicCode_iff, isReversibleCode_cyclicCodeOfGenPoly_iff hg,
    and_iff_right (isCyclicCode_cyclicCodeOfGenPoly hg)]

end MasseyReversible

/-! ### Yang–Massey (1994) LCD cyclic code characterizations -/

section YangMasseyLCD

variable {F : Type*} [Field F]

private lemma multiplicity_le_of_mul_le_max {a b c d : ℕ} (hsum : a + b = d + c)
    (hmax : a + b ≤ max a c) : d ≤ a := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [zero_add, max_eq_right (Nat.zero_le c)] at hmax
    omega
  · rcases Nat.eq_zero_or_pos b with rfl | hb
    · omega
    · have hlt : a < a + b := Nat.lt_add_of_pos_right hb
      have hle : a + b ≤ c := by
        rcases max_cases a c with ⟨hm, _⟩ | ⟨hm, _⟩
        · omega
        · rwa [hm] at hmax
      omega

private lemma min_eq_zero_of_add_le_max {a b : ℕ} (hmax : a + b ≤ max a b) :
    a = 0 ∨ b = 0 := by
  rcases max_cases a b with ⟨hm, _⟩ | ⟨hm, _⟩ <;> omega

private lemma isCoprime_of_forall_irreducible_not_dvd {g h : F[X]} (hg0 : g ≠ 0)
    (hdiv : ∀ p : F[X], Irreducible p → p ∣ g → ¬ p ∣ h) : IsCoprime g h := by
  classical
  by_contra hnot
  set d := EuclideanDomain.gcd g h
  have hdg : d ∣ g := EuclideanDomain.gcd_dvd_left g h
  have hdh : d ∣ h := EuclideanDomain.gcd_dvd_right g h
  have hd0 : d ≠ 0 := fun h0 ↦ hg0 (zero_dvd_iff.mp (h0 ▸ hdg))
  have hd_not_unit : ¬ IsUnit d := by
    intro hu
    have hab := EuclideanDomain.gcd_eq_gcd_ab g h
    obtain ⟨u, hu_eq⟩ := hu
    refine hnot ⟨EuclideanDomain.gcdA g h * ↑u⁻¹, EuclideanDomain.gcdB g h * ↑u⁻¹, ?_⟩
    calc
      EuclideanDomain.gcdA g h * ↑u⁻¹ * g + EuclideanDomain.gcdB g h * ↑u⁻¹ * h
          = (g * EuclideanDomain.gcdA g h + h * EuclideanDomain.gcdB g h) * ↑u⁻¹ := by ring
      _ = d * ↑u⁻¹ := by rw [← hab]
      _ = 1 := by rw [← hu_eq, Units.mul_inv]
  obtain ⟨p, hp, hpd⟩ := WfDvdMonoid.exists_irreducible_factor hd_not_unit hd0
  exact hdiv p hp (dvd_trans hpd hdg) (dvd_trans hpd hdh)

private lemma enat_natCast_le_max {a b c : ℕ}
    (h : (a : ENat) + b ≤ max (a : ENat) c) : a + b ≤ max a c := by
  rcases le_total a c with hac | hca
  · rw [max_eq_right (Nat.cast_le.mpr hac)] at h
    exact le_trans (Nat.cast_le.mp h) (le_max_right a c)
  · rw [max_eq_left (Nat.cast_le.mpr hca)] at h
    exact le_trans (Nat.cast_le.mp h) (le_max_left a c)

private lemma enat_natCast_add_eq {a b c d : ℕ}
    (h : (a : ENat) + b = c + d) : a + b = c + d :=
  Nat.cast_inj.mp (by simpa only [Nat.cast_add] using h)

private lemma emultiplicity_lcm_eq_max [DecidableEq F[X]] {p a b : F[X]}
    (hp : Prime p) (ha : a ≠ 0) :
    emultiplicity p (EuclideanDomain.lcm a b) = max (emultiplicity p a) (emultiplicity p b) := by
  have h1 : emultiplicity p a ≤ emultiplicity p (EuclideanDomain.lcm a b) :=
    emultiplicity_le_emultiplicity_of_dvd_right (EuclideanDomain.dvd_lcm_left a b)
  have h2 : emultiplicity p b ≤ emultiplicity p (EuclideanDomain.lcm a b) :=
    emultiplicity_le_emultiplicity_of_dvd_right (EuclideanDomain.dvd_lcm_right a b)
  refine le_antisymm ?_ (max_le h1 h2)
  obtain ⟨a₁, ha₁⟩ := EuclideanDomain.gcd_dvd_left a b
  obtain ⟨b₁, hb₁⟩ := EuclideanDomain.gcd_dvd_right a b
  set d := EuclideanDomain.gcd a b
  have hd0 : d ≠ 0 := fun h0 ↦ ha (by rw [ha₁, h0, zero_mul])
  have hlcm_dvd : EuclideanDomain.lcm a b ∣ d * a₁ * b₁ :=
    EuclideanDomain.lcm_dvd ⟨b₁, by rw [ha₁]⟩ ⟨a₁, by rw [hb₁]; ring⟩
  have hle_sum : emultiplicity p (EuclideanDomain.lcm a b) ≤
      emultiplicity p d + (emultiplicity p a₁ + emultiplicity p b₁) := by
    have h : emultiplicity p (EuclideanDomain.lcm a b) ≤ emultiplicity p (d * a₁ * b₁) :=
      emultiplicity_le_emultiplicity_of_dvd_right hlcm_dvd
    rwa [mul_assoc, emultiplicity_mul hp, emultiplicity_mul hp] at h
  have hnot_both : ¬ p ∣ a₁ ∨ ¬ p ∣ b₁ := by
    by_contra hboth
    push Not at hboth
    have hdp : d * p ∣ d :=
      EuclideanDomain.dvd_gcd (ha₁ ▸ mul_dvd_mul_left d hboth.1)
        (hb₁ ▸ mul_dvd_mul_left d hboth.2)
    obtain ⟨q, hq⟩ := hdp
    have hpq : p * q = 1 := mul_left_cancel₀ hd0 (by linear_combination -hq)
    exact hp.not_isUnit (isUnit_iff_dvd_one.mpr ⟨q, hpq.symm⟩)
  have ha_eq : emultiplicity p a = emultiplicity p d + emultiplicity p a₁ :=
    ha₁ ▸ emultiplicity_mul hp
  have hb_eq : emultiplicity p b = emultiplicity p d + emultiplicity p b₁ :=
    hb₁ ▸ emultiplicity_mul hp
  rcases hnot_both with hna | hnb
  · rw [emultiplicity_eq_zero.mpr hna, zero_add] at hle_sum
    exact le_trans hle_sum (hb_eq ▸ le_max_right _ _)
  · rw [emultiplicity_eq_zero.mpr hnb, add_zero] at hle_sum
    exact le_trans hle_sum (ha_eq ▸ le_max_left _ _)

private lemma multiplicity_eq_of_associated_left {p q a : F[X]}
    (hp : Prime p) (ha : a ≠ 0) (hpq : Associated p q) :
    multiplicity p a = multiplicity q a := by
  have hq : Prime q := hpq.prime hp
  obtain ⟨u, rfl⟩ := hpq
  have hfin_p := FiniteMultiplicity.of_prime_left hp ha
  have hfin_q := FiniteMultiplicity.of_prime_left hq ha
  have heq : emultiplicity p a = emultiplicity (p * ↑u) a := by
    refine le_antisymm ?_ ?_
    · rw [hfin_p.emultiplicity_eq_multiplicity, ← pow_dvd_iff_le_emultiplicity]
      exact dvd_trans ⟨(↑u⁻¹ : F[X]) ^ multiplicity p a, by
        rw [mul_pow, mul_assoc, ← mul_pow, Units.mul_inv, one_pow, mul_one]⟩
        (pow_multiplicity_dvd p a)
    · rw [hfin_q.emultiplicity_eq_multiplicity, ← pow_dvd_iff_le_emultiplicity]
      exact dvd_trans ⟨(↑u : F[X]) ^ multiplicity (p * ↑u) a, by
        rw [mul_pow]⟩ (pow_multiplicity_dvd (p * ↑u) a)
  rw [hfin_p.emultiplicity_eq_multiplicity, hfin_q.emultiplicity_eq_multiplicity] at heq
  exact Nat.cast_inj.mp heq

/-- **Yang–Massey coprimality criterion for LCD cyclic codes**: over any field `F` (`n ≠ 0`), for
`g ∣ X ^ n - 1`, `cyclicCodeOfGenPoly n g` is LCD if and only if `g` is self-reciprocal and
`IsCoprime g ((X ^ n - 1) / g)`. -/
theorem isLCD_cyclicCodeOfGenPoly_iff_isSelfReciprocalPoly_and_isCoprime {n : ℕ} [NeZero n]
    {g : F[X]} (hg : g ∣ X ^ n - 1) :
    Submodule.IsLCD (cyclicCodeOfGenPoly n g) ↔
      g.IsSelfReciprocalPoly ∧ IsCoprime g ((X ^ n - 1) / g) := by
  classical
  set h : F[X] := (X ^ n - 1) / g
  have hg0 : g ≠ 0 := ne_zero_of_dvd_X_pow_sub_one hg
  have hXn0 : (X ^ n - 1 : F[X]) ≠ 0 := ne_zero_of_dvd_X_pow_sub_one (dvd_refl (X ^ n - 1 : F[X]))
  have hmul : g * h = X ^ n - 1 := EuclideanDomain.mul_div_cancel' hg0 hg
  have hdvd_h : h ∣ X ^ n - 1 := ⟨g, by rw [← hmul, mul_comm]⟩
  have hh0 : h ≠ 0 := ne_zero_of_dvd_X_pow_sub_one hdvd_h
  have hdvd_hrev : h.reverse ∣ X ^ n - 1 := reverse_dvd_X_pow_sub_one (by rw [← hmul, mul_comm])
  have hhrev0 : h.reverse ≠ 0 := ne_zero_of_dvd_X_pow_sub_one hdvd_hrev
  have hc0 : g.coeff 0 ≠ 0 := by
    simpa only [coeff_zero_eq_eval_zero] using eval_zero_ne_zero_of_dvd_X_pow_sub_one hg
  have hgrev0 : g.reverse ≠ 0 := fun h0 ↦ by
    have hdeg := natDegree_reverse_of_dvd_X_pow_sub_one hg
    have hlc : g.reverse.leadingCoeff = g.coeff 0 := by
      rw [Polynomial.leadingCoeff, hdeg, coeff_reverse, revAt_le le_rfl, Nat.sub_self]
    exact hc0 (by simpa [h0] using hlc.symm)
  have hrev_mul : g.reverse * h.reverse = -(X ^ n - 1) := by
    rw [← reverse_mul_of_domain, hmul, reverse_X_pow_sub_one]
  rw [Submodule.isLCD_iff_inf_eq_bot,
    euclideanDual_cyclicCodeOfGenPoly_of_mul_eq (by rw [← hmul, mul_comm]),
    cyclicCodeOfGenPoly_inf_eq_lcm]
  set L : F[X] := EuclideanDomain.lcm g h.reverse
  have hL_dvd : L ∣ X ^ n - 1 := EuclideanDomain.lcm_dvd hg hdvd_hrev
  have hbot_iff : cyclicCodeOfGenPoly n L = ⊥ ↔ (X ^ n - 1 : F[X]) ∣ L := by
    refine ⟨fun hbot ↦ ?_, fun hdvd ↦ ?_⟩
    · have hfin := finrank_cyclicCodeOfGenPoly hL_dvd
      rw [hbot, finrank_bot] at hfin
      have hLn : L.natDegree ≤ n := natDegree_le_of_dvd_X_pow_sub_one hL_dvd
      have hLeq : (X ^ n - 1 : F[X]).natDegree ≤ L.natDegree := by
        rw [natDegree_X_pow_sub_one_aux n]; omega
      exact (Polynomial.associated_of_dvd_of_natDegree_le hL_dvd hXn0 hLeq).symm.dvd
    · refine le_antisymm ?_ bot_le
      rw [← cyclicCodeOfGenPoly_X_pow_sub_one (R := F) (n := n)]
      exact cyclicCodeOfGenPoly_antitone hdvd
  rw [hbot_iff]
  constructor
  · intro hXnL
    have hmul_dvd_L : g * h ∣ L := hmul.symm ▸ hXnL
    have hmult_grev_le :
        ∀ p : F[X], Prime p → emultiplicity p g.reverse ≤ emultiplicity p g := by
      intro p hp
      have hle_L :=
        (UniqueFactorizationMonoid.dvd_iff_emultiplicity_le (mul_ne_zero hg0 hh0)).mp
          hmul_dvd_L p hp
      have hfin_g := FiniteMultiplicity.of_prime_left hp hg0
      have hfin_h := FiniteMultiplicity.of_prime_left hp hh0
      have hfin_grev := FiniteMultiplicity.of_prime_left hp hgrev0
      have hfin_hrev := FiniteMultiplicity.of_prime_left hp hhrev0
      rw [emultiplicity_mul hp, emultiplicity_lcm_eq_max hp hg0,
        hfin_g.emultiplicity_eq_multiplicity, hfin_h.emultiplicity_eq_multiplicity,
        hfin_hrev.emultiplicity_eq_multiplicity] at hle_L
      have hsum_e : emultiplicity p g + emultiplicity p h =
          emultiplicity p g.reverse + emultiplicity p h.reverse := by
        rw [← emultiplicity_mul hp, ← emultiplicity_mul hp, hmul, hrev_mul, emultiplicity_neg]
      rw [hfin_g.emultiplicity_eq_multiplicity, hfin_h.emultiplicity_eq_multiplicity,
        hfin_grev.emultiplicity_eq_multiplicity, hfin_hrev.emultiplicity_eq_multiplicity] at hsum_e
      have hle_nat := multiplicity_le_of_mul_le_max (enat_natCast_add_eq hsum_e)
        (enat_natCast_le_max hle_L)
      rw [hfin_grev.emultiplicity_eq_multiplicity, hfin_g.emultiplicity_eq_multiplicity,
        Nat.cast_le]
      exact hle_nat
    have hgrev_dvd : g.reverse ∣ g :=
      (UniqueFactorizationMonoid.dvd_iff_emultiplicity_le hgrev0).mpr hmult_grev_le
    have hself : g.IsSelfReciprocalPoly := isSelfReciprocalPoly_of_reverse_dvd hc0 hgrev_dvd
    have hassoc_g : Associated g g.reverse :=
      associated_of_dvd_dvd ((isSelfReciprocalPoly_iff_dvd_reverse hc0).mp hself) hgrev_dvd
    refine ⟨hself, isCoprime_of_forall_irreducible_not_dvd hg0 fun p hp hpg hph ↦ ?_⟩
    have hprime := hp.prime
    have hfin_g := FiniteMultiplicity.of_prime_left hprime hg0
    have hfin_h := FiniteMultiplicity.of_prime_left hprime hh0
    have hfin_grev := FiniteMultiplicity.of_prime_left hprime hgrev0
    have hfin_hrev := FiniteMultiplicity.of_prime_left hprime hhrev0
    have hle_L :=
      (UniqueFactorizationMonoid.dvd_iff_emultiplicity_le (mul_ne_zero hg0 hh0)).mp
        hmul_dvd_L p hprime
    rw [emultiplicity_mul hprime, emultiplicity_lcm_eq_max hprime hg0,
      hfin_g.emultiplicity_eq_multiplicity, hfin_h.emultiplicity_eq_multiplicity,
      hfin_hrev.emultiplicity_eq_multiplicity] at hle_L
    obtain ⟨u, hu⟩ := hassoc_g
    have hmult_ge : emultiplicity p g = emultiplicity p g.reverse := by
      have hnpu : ¬ p ∣ (u : F[X]) := fun hpu ↦ hp.not_isUnit (isUnit_of_dvd_unit hpu u.isUnit)
      rw [← hu, emultiplicity_mul hprime, emultiplicity_eq_zero.mpr hnpu, add_zero]
    have hsum_e : emultiplicity p g + emultiplicity p h =
        emultiplicity p g.reverse + emultiplicity p h.reverse := by
      rw [← emultiplicity_mul hprime, ← emultiplicity_mul hprime, hmul, hrev_mul, emultiplicity_neg]
    rw [hmult_ge] at hsum_e
    have hmult_he : emultiplicity p h = emultiplicity p h.reverse :=
      WithTop.add_left_cancel (hfin_grev.emultiplicity_eq_multiplicity ▸ ENat.natCast_ne_top _)
        hsum_e
    have hmult_he_nat : multiplicity p h = multiplicity p h.reverse := by
      rw [← Nat.cast_inj (R := ENat), ← hfin_h.emultiplicity_eq_multiplicity,
        ← hfin_hrev.emultiplicity_eq_multiplicity]
      exact hmult_he
    rw [← hmult_he_nat] at hle_L
    have hmax_gh := enat_natCast_le_max hle_L
    have hpos_g : 0 < multiplicity p g := by
      refine Nat.pos_of_ne_zero fun h0 ↦ (emultiplicity_eq_zero.not.mpr (not_not.mpr hpg)) ?_
      rw [hfin_g.emultiplicity_eq_multiplicity, h0, Nat.cast_zero]
    have hpos_h : 0 < multiplicity p h := by
      refine Nat.pos_of_ne_zero fun h0 ↦ (emultiplicity_eq_zero.not.mpr (not_not.mpr hph)) ?_
      rw [hfin_h.emultiplicity_eq_multiplicity, h0, Nat.cast_zero]
    rcases min_eq_zero_of_add_le_max hmax_gh with h0 | h0 <;> omega
  · rintro ⟨hself, hcop⟩
    have hassoc_g : Associated g g.reverse :=
      associated_of_dvd_dvd ((isSelfReciprocalPoly_iff_dvd_reverse hc0).mp hself)
        ((isSelfReciprocalPoly_iff_reverse_dvd hc0).mp hself)
    have hassoc_h : Associated h h.reverse := by
      have hmul_assoc : Associated (g * h) (g * h.reverse) := by
        have h1 : Associated (g * h) (X ^ n - 1) := hmul ▸ Associated.refl _
        have h2 : Associated (X ^ n - 1) (g.reverse * h.reverse) := by
          rw [hrev_mul]
          exact ⟨-1, by simp⟩
        have h3 : Associated (g.reverse * h.reverse) (g * h.reverse) :=
          hassoc_g.symm.mul_right h.reverse
        exact h1.trans (h2.trans h3)
      exact Associated.of_mul_left hmul_assoc (Associated.refl g) hg0
    obtain ⟨u, hu⟩ := hassoc_h
    have hcop_rev : IsCoprime g h.reverse :=
      hu ▸ hcop.mul_right ⟨0, ↑u⁻¹, by simp⟩
    have hgh_dvd_L : g * h.reverse ∣ L := hcop_rev.mul_dvd
      (EuclideanDomain.dvd_lcm_left _ _) (EuclideanDomain.dvd_lcm_right _ _)
    have hXn_dvd_gh : (X ^ n - 1 : F[X]) ∣ g * h.reverse := by
      have h1 : g * h.reverse =
          Polynomial.C (g.leadingCoeff * (g.coeff 0)⁻¹) * (g.reverse * h.reverse) := by
        calc
          g * h.reverse = (Polynomial.C ((g.coeff 0)⁻¹ * g.coeff 0) * g) * h.reverse := by
            rw [inv_mul_cancel₀ hc0, map_one, one_mul]
          _ = (Polynomial.C (g.coeff 0)⁻¹ * (Polynomial.C (g.coeff 0) * g)) * h.reverse := by
            simp only [map_mul, mul_assoc]
          _ = (Polynomial.C (g.coeff 0)⁻¹ * (Polynomial.C g.leadingCoeff * g.reverse)) *
              h.reverse := by rw [hself.2]
          _ = Polynomial.C (g.leadingCoeff * (g.coeff 0)⁻¹) * (g.reverse * h.reverse) := by
            simp only [map_mul]; ring
      rw [hrev_mul] at h1
      exact ⟨-Polynomial.C (g.leadingCoeff * (g.coeff 0)⁻¹), by rw [h1]; ring⟩
    exact dvd_trans hXn_dvd_gh hgh_dvd_L

/-- **Yang–Massey (1994) general characterization of LCD cyclic codes**: over any field `F`
(`n ≠ 0`), for `g ∣ X ^ n - 1`, `cyclicCodeOfGenPoly n g` is LCD if and only if `g` is
self-reciprocal and every irreducible factor `p` of `g` has the same multiplicity in `g` and in
`X ^ n - 1`. -/
theorem isLCD_cyclicCodeOfGenPoly_iff {n : ℕ} [NeZero n] {g : F[X]} (hg : g ∣ X ^ n - 1) :
    Submodule.IsLCD (cyclicCodeOfGenPoly n g) ↔
      g.IsSelfReciprocalPoly ∧
        ∀ p : F[X], Irreducible p → p ∣ g → multiplicity p g = multiplicity p (X ^ n - 1) := by
  rw [isLCD_cyclicCodeOfGenPoly_iff_isSelfReciprocalPoly_and_isCoprime hg]
  refine and_congr_right fun _ ↦ ?_
  have hg0 : g ≠ 0 := ne_zero_of_dvd_X_pow_sub_one hg
  have hXn0 : (X ^ n - 1 : F[X]) ≠ 0 := ne_zero_of_dvd_X_pow_sub_one (dvd_refl (X ^ n - 1 : F[X]))
  set h : F[X] := (X ^ n - 1) / g
  have hmul : g * h = X ^ n - 1 := EuclideanDomain.mul_div_cancel' hg0 hg
  have hh0 : h ≠ 0 := ne_zero_of_dvd_X_pow_sub_one ⟨g, by rw [← hmul, mul_comm]⟩
  constructor
  · intro hcop p hp hpg
    have hprime := hp.prime
    have hfin_g := FiniteMultiplicity.of_prime_left hprime hg0
    have hfin_Xn := FiniteMultiplicity.of_prime_left hprime hXn0
    have hnph : ¬ p ∣ h := fun hph ↦ hp.not_isUnit (hcop.isUnit_of_dvd' hpg hph)
    have heq : emultiplicity p g = emultiplicity p (X ^ n - 1) := by
      rw [← hmul, emultiplicity_mul hprime, emultiplicity_eq_zero.mpr hnph, add_zero]
    rw [hfin_g.emultiplicity_eq_multiplicity, hfin_Xn.emultiplicity_eq_multiplicity,
      Nat.cast_inj] at heq
    exact heq
  · intro hmult
    refine isCoprime_of_forall_irreducible_not_dvd hg0 fun p hp hpg hph ↦ ?_
    have hprime := hp.prime
    have hfin_g := FiniteMultiplicity.of_prime_left hprime hg0
    have hfin_h := FiniteMultiplicity.of_prime_left hprime hh0
    have hfin_Xn := FiniteMultiplicity.of_prime_left hprime hXn0
    have heq := hmult p hp hpg
    have heq_e : emultiplicity p g + emultiplicity p h = emultiplicity p (X ^ n - 1) := by
      rw [← hmul, emultiplicity_mul hprime]
    rw [hfin_g.emultiplicity_eq_multiplicity, hfin_h.emultiplicity_eq_multiplicity,
      hfin_Xn.emultiplicity_eq_multiplicity, heq] at heq_e
    have hsum : multiplicity p (X ^ n - 1) + multiplicity p h = multiplicity p (X ^ n - 1) := by
      rw [← Nat.cast_inj (R := ENat)]
      simpa only [Nat.cast_add] using heq_e
    have hpos_h : 0 < multiplicity p h := by
      refine Nat.pos_of_ne_zero fun h0 ↦ (emultiplicity_eq_zero.not.mpr (not_not.mpr hph)) ?_
      rw [hfin_h.emultiplicity_eq_multiplicity, h0, Nat.cast_zero]
    omega

/-- **Yang–Massey (1994) monic-factor characterization of LCD cyclic codes**: over any field `F`
(`n ≠ 0`), for `g ∣ X ^ n - 1`, `cyclicCodeOfGenPoly n g` is LCD if and only if `g` is
self-reciprocal and every monic irreducible factor `p` of `g` has the same multiplicity in `g`
and in `X ^ n - 1`. -/
theorem isLCD_cyclicCodeOfGenPoly_iff_monic {n : ℕ} [NeZero n] {g : F[X]}
    (hg : g ∣ X ^ n - 1) :
    Submodule.IsLCD (cyclicCodeOfGenPoly n g) ↔
      g.IsSelfReciprocalPoly ∧
        ∀ p : F[X], p.Monic → Irreducible p → p ∣ g →
          multiplicity p g = multiplicity p (X ^ n - 1) := by
  rw [isLCD_cyclicCodeOfGenPoly_iff hg]
  refine and_congr_right fun _ ↦ ⟨fun h p _ hp hpg ↦ h p hp hpg, fun h p hp hpg ↦ ?_⟩
  have hp0 : p ≠ 0 := hp.ne_zero
  have hg0 : g ≠ 0 := ne_zero_of_dvd_X_pow_sub_one hg
  have hXn0 : (X ^ n - 1 : F[X]) ≠ 0 := ne_zero_of_dvd_X_pow_sub_one (dvd_refl (X ^ n - 1 : F[X]))
  set pm : F[X] := Polynomial.C p.leadingCoeff⁻¹ * p
  have hpm_mon : pm.Monic := by
    rw [show pm = p * Polynomial.C p.leadingCoeff⁻¹ by ring]
    exact monic_mul_leadingCoeff_inv hp0
  have hassoc : Associated p pm :=
    ⟨⟨Polynomial.C p.leadingCoeff⁻¹, Polynomial.C p.leadingCoeff,
      by rw [← map_mul, inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hp0), map_one],
      by rw [← map_mul, mul_inv_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hp0), map_one]⟩,
      by change p * Polynomial.C p.leadingCoeff⁻¹ = pm; simp [pm, mul_comm]⟩
  have hpm_irr : Irreducible pm := hassoc.irreducible hp
  have hpm_dvd : pm ∣ g := dvd_trans hassoc.symm.dvd hpg
  have hmult_pm := h pm hpm_mon hpm_irr hpm_dvd
  rw [multiplicity_eq_of_associated_left hp.prime hg0 hassoc,
    multiplicity_eq_of_associated_left hp.prime hXn0 hassoc]
  exact hmult_pm

/-- Over a finite field `F` with `Nat.Coprime n (Fintype.card F)`, `X ^ n - 1` is separable over
`F`. -/
theorem separable_X_pow_sub_one_of_coprime [Fintype F] {n : ℕ}
    (hnq : Nat.Coprime n (Fintype.card F)) : Separable (X ^ n - 1 : F[X]) := by
  have hchar_dvd : ringChar F ∣ Fintype.card F := ringChar.dvd (by simp)
  have hnF : (n : F) ≠ 0 := by
    intro hn0
    have hn_dvd : ringChar F ∣ n := ringChar.dvd hn0
    have hgcd : ringChar F ∣ Nat.gcd n (Fintype.card F) := Nat.dvd_gcd hn_dvd hchar_dvd
    rw [hnq.gcd_eq_one, Nat.dvd_one] at hgcd
    exact (CharP.char_ne_one F (ringChar F)) hgcd
  simpa only [Units.val_one, map_one] using separable_X_pow_sub_C_unit (1 : Fˣ) hnF.isUnit

/-- Whenever `X ^ n - 1 : F[X]` is separable (`n ≠ 0`), `cyclicCodeOfGenPoly n g` (`g ∣ X ^ n - 1`)
is LCD if and only if `g` is self-reciprocal. -/
theorem isLCD_cyclicCodeOfGenPoly_iff_isSelfReciprocalPoly_of_separable {n : ℕ} [NeZero n]
    (hsep : Separable (X ^ n - 1 : F[X])) {g : F[X]} (hg : g ∣ X ^ n - 1) :
    Submodule.IsLCD (cyclicCodeOfGenPoly n g) ↔ g.IsSelfReciprocalPoly := by
  rw [isLCD_cyclicCodeOfGenPoly_iff_isSelfReciprocalPoly_and_isCoprime hg, and_iff_left_iff_imp]
  intro _
  have hmul : g * ((X ^ n - 1) / g) = X ^ n - 1 :=
    EuclideanDomain.mul_div_cancel' (ne_zero_of_dvd_X_pow_sub_one hg) hg
  exact (hmul ▸ hsep).isCoprime

/-- **Yang–Massey (1994) coprime finite-field criterion**: over a finite field `F` (`n ≠ 0`) with
`Nat.Coprime n (Fintype.card F)`, for `g ∣ X ^ n - 1`, `cyclicCodeOfGenPoly n g` is LCD if and
only if `g` is self-reciprocal. -/
theorem isLCD_cyclicCodeOfGenPoly_iff_isSelfReciprocalPoly_of_coprime [Fintype F] {n : ℕ} [NeZero n]
    (hnq : Nat.Coprime n (Fintype.card F)) {g : F[X]} (hg : g ∣ X ^ n - 1) :
    Submodule.IsLCD (cyclicCodeOfGenPoly n g) ↔ g.IsSelfReciprocalPoly :=
  isLCD_cyclicCodeOfGenPoly_iff_isSelfReciprocalPoly_of_separable
    (separable_X_pow_sub_one_of_coprime hnq) hg

end YangMasseyLCD

end InformationTheory

namespace TauCeti.LinearCode

open TauCeti InformationTheory

/-- **Yang–Massey (1994) equivalence of LCD and reversible cyclic codes**: over a finite field `F`
(`n ≠ 0`) with `Nat.Coprime n (Fintype.card F)`, a cyclic code `C : LinearCode F (Fin n)` is LCD
if and only if it is reversible. -/
theorem isLCD_iff_isReversibleCode_of_isCyclicCode {F : Type*} [Field F] [Fintype F]
    {n : ℕ} [NeZero n] (hnq : Nat.Coprime n (Fintype.card F)) {C : LinearCode F (Fin n)}
    (hC : IsCyclicCode C) :
    Submodule.IsLCD C ↔ IsReversibleCode C := by
  obtain ⟨g, _, hgdvd, rfl⟩ := (existsUnique_monic_dvd_cyclicCodeOfGenPoly C hC).exists
  rw [isLCD_cyclicCodeOfGenPoly_iff_isSelfReciprocalPoly_of_coprime hnq hgdvd,
    isReversibleCode_cyclicCodeOfGenPoly_iff hgdvd]

end TauCeti.LinearCode

namespace InformationTheory

open TauCeti TauCeti.LinearCode

/-! ### Concrete `[Nontrivial]` witnesses over `ZMod 5` and `ZMod 2` -/

section ConcreteWitnesses

local instance instFactPrimeFiveReversible : Fact (Nat.Prime 5) := ⟨by decide⟩

local instance instFactPrimeTwoReversible : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private lemma zmod5_five_eq_zero : (5 : (ZMod 5)[X]) = 0 := by
  rw [← map_ofNat Polynomial.C 5, (by decide : (5 : ZMod 5) = 0), map_zero]

private lemma zmod2_two_eq_zero : (2 : (ZMod 2)[X]) = 0 := by
  rw [← map_ofNat Polynomial.C 2, (by decide : (2 : ZMod 2) = 0), map_zero]

private lemma isSelfReciprocalPoly_X_add_C_aux {R : Type*} [CommRing R] [Nontrivial R] {c : R}
    (hc0 : c ≠ 0) (hcsq : c * c = 1) : (X + C c).IsSelfReciprocalPoly := by
  have hmon : (X + C c).Monic := monic_X_add_C c
  have h0 : (X + C c).coeff 0 = c := by simp
  have hdeg : (X + C c).natDegree = 1 := natDegree_X_add_C c
  rw [Polynomial.isSelfReciprocalPoly_iff_reverse_eq_of_monic hmon, h0]
  refine ⟨hc0, ?_⟩
  change Polynomial.reflect (X + C c).natDegree (X + C c) = C c * (X + C c)
  rw [hdeg, reflect_add, show (X : R[X]) = X ^ 1 from (pow_one X).symm, reflect_monomial,
    reflect_C]
  simp only [revAt_le le_rfl, Nat.sub_self, pow_zero, pow_one]
  calc
    1 + C c * X = C c * X + C (c * c) := by rw [hcsq, map_one, add_comm]
    _ = C c * (X + C c) := by rw [map_mul, mul_add]

/-- Positive witness: over `ZMod 5` at length `6`, `cyclicCodeOfGenPoly 6 (X + 4)` is reversible
and LCD. -/
theorem isLCD_cyclicCodeOfGenPoly_zmod_five :
    IsReversibleCyclicCode (cyclicCodeOfGenPoly 6 (X + 4 : (ZMod 5)[X])) ∧
      Submodule.IsLCD (cyclicCodeOfGenPoly 6 (X + 4 : (ZMod 5)[X])) := by
  have hdvd : (X + 4 : (ZMod 5)[X]) ∣ X ^ 6 - 1 := by
    refine ⟨X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X + 1, ?_⟩
    have hmul : (X + 4 : (ZMod 5)[X]) * (X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X + 1) - (X ^ 6 - 1) =
        5 * (X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X + 1) := by ring
    rw [zmod5_five_eq_zero, zero_mul] at hmul
    exact (sub_eq_zero.mp hmul).symm
  have hself : (X + 4 : (ZMod 5)[X]).IsSelfReciprocalPoly := by
    simpa only [map_ofNat] using
      isSelfReciprocalPoly_X_add_C_aux (by decide : (4 : ZMod 5) ≠ 0)
        (by decide : (4 : ZMod 5) * 4 = 1)
  have hrev : IsReversibleCyclicCode (cyclicCodeOfGenPoly 6 (X + 4 : (ZMod 5)[X])) :=
    (isReversibleCyclicCode_cyclicCodeOfGenPoly_iff hdvd).mpr hself
  have hlcd : Submodule.IsLCD (cyclicCodeOfGenPoly 6 (X + 4 : (ZMod 5)[X])) :=
    (isLCD_cyclicCodeOfGenPoly_iff_isSelfReciprocalPoly_of_coprime
      (by decide : Nat.Coprime 6 (Fintype.card (ZMod 5))) hdvd).mpr hself
  exact ⟨hrev, hlcd⟩

/-- Negative witness: over `ZMod 5` at length `4`, `cyclicCodeOfGenPoly 4 (X + 2)` is cyclic,
yet neither reversible nor LCD. -/
theorem not_isLCD_cyclicCodeOfGenPoly_zmod_five :
    IsCyclicCode (cyclicCodeOfGenPoly 4 (X + 2 : (ZMod 5)[X])) ∧
      ¬ IsReversibleCode (cyclicCodeOfGenPoly 4 (X + 2 : (ZMod 5)[X])) ∧
      ¬ Submodule.IsLCD (cyclicCodeOfGenPoly 4 (X + 2 : (ZMod 5)[X])) := by
  have hdvd : (X + 2 : (ZMod 5)[X]) ∣ X ^ 4 - 1 := by
    refine ⟨X ^ 3 + 3 * X ^ 2 + 4 * X + 2, ?_⟩
    have hmul : (X + 2 : (ZMod 5)[X]) * (X ^ 3 + 3 * X ^ 2 + 4 * X + 2) - (X ^ 4 - 1) =
        5 * (X ^ 3 + 2 * X ^ 2 + 2 * X + 1) := by ring
    rw [zmod5_five_eq_zero, zero_mul] at hmul
    exact (sub_eq_zero.mp hmul).symm
  have hnot_self : ¬ (X + 2 : (ZMod 5)[X]).IsSelfReciprocalPoly := by
    rw [Polynomial.isSelfReciprocalPoly_iff]
    rintro ⟨_, heq⟩
    have hmon : (X + 2 : (ZMod 5)[X]).Monic := monic_X_add_C 2
    have h0 : (X + 2 : (ZMod 5)[X]).coeff 0 = 2 := by simp
    rw [hmon.leadingCoeff, h0, map_one, one_mul] at heq
    have hcoeff0 := congrArg (fun p : (ZMod 5)[X] ↦ p.coeff 0) heq
    rw [Polynomial.coeff_zero_reverse, hmon.leadingCoeff, coeff_C_mul, h0] at hcoeff0
    exact (by decide : (1 : ZMod 5) ≠ 2 * 2) hcoeff0
  refine ⟨isCyclicCode_cyclicCodeOfGenPoly hdvd, ?_, ?_⟩
  · rwa [isReversibleCode_cyclicCodeOfGenPoly_iff hdvd]
  · rwa [isLCD_cyclicCodeOfGenPoly_iff_isSelfReciprocalPoly_of_coprime
      (by decide : Nat.Coprime 4 (Fintype.card (ZMod 5))) hdvd]

/-- Sharpness witness for the coprimality hypothesis: over `ZMod 2` at length `2` (where
`¬ Nat.Coprime 2 2`), `cyclicCodeOfGenPoly 2 (X + 1)` is a reversible cyclic code whose generator
`X + 1` is self-reciprocal, yet it is not LCD because `X + 1` has multiplicity `1` in `X + 1` and
multiplicity `2` in `X ^ 2 - 1`. -/
theorem isReversible_and_not_isLCD_cyclicCodeOfGenPoly_zmod_two :
    IsReversibleCyclicCode (cyclicCodeOfGenPoly 2 (X + 1 : (ZMod 2)[X])) ∧
      ¬ Submodule.IsLCD (cyclicCodeOfGenPoly 2 (X + 1 : (ZMod 2)[X])) := by
  have hsq : (X ^ 2 - 1 : (ZMod 2)[X]) = (X + 1) * (X + 1) := by
    have hsub : (X + 1 : (ZMod 2)[X]) * (X + 1) - (X ^ 2 - 1) = 2 * (X + 1) := by ring
    rw [zmod2_two_eq_zero, zero_mul] at hsub
    exact (sub_eq_zero.mp hsub).symm
  have hdvd : (X + 1 : (ZMod 2)[X]) ∣ X ^ 2 - 1 := ⟨X + 1, hsq⟩
  have hself : (X + 1 : (ZMod 2)[X]).IsSelfReciprocalPoly := by
    simpa only [C_1, map_one] using
      isSelfReciprocalPoly_X_add_C_aux (one_ne_zero : (1 : ZMod 2) ≠ 0) (mul_one 1)
  have hnot_lcd : ¬ Submodule.IsLCD (cyclicCodeOfGenPoly 2 (X + 1 : (ZMod 2)[X])) := by
    rw [isLCD_cyclicCodeOfGenPoly_iff_isSelfReciprocalPoly_and_isCoprime hdvd]
    rintro ⟨_, hcop⟩
    have hne : (X + 1 : (ZMod 2)[X]) ≠ 0 := by
      simpa only [C_1] using (monic_X_add_C (1 : ZMod 2)).ne_zero
    have hdiv : (X ^ 2 - 1 : (ZMod 2)[X]) / (X + 1) = X + 1 := by
      rw [hsq, mul_div_cancel_left₀ _ hne]
    rw [hdiv, isCoprime_self] at hcop
    exact (not_isUnit_X_add_C (1 : ZMod 2)) hcop
  exact ⟨(isReversibleCyclicCode_cyclicCodeOfGenPoly_iff hdvd).mpr hself, hnot_lcd⟩

end ConcreteWitnesses

end InformationTheory
