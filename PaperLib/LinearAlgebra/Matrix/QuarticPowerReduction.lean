module

public import PaperLib.LinearAlgebra.Charpoly.PrincipalMinor
public import Mathlib.Algebra.CharP.Invertible
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.Separable
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import PaperLib.LinearAlgebra.Charpoly.FaddeevLeVerrier
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Charpoly.Newton

/-!
# Quartic Newton Trace Invariants, Inverse Characteristic Polynomials, and Power Reduction

This module develops the Newton power-trace invariants of `4 × 4` matrices over a commutative ring
`R`, the resulting Newton-trace forms of the `4 × 4` characteristic polynomial, Cayley–Hamilton
equation, inverse characteristic polynomial, adjugate/inverse trace formulas, even (biquadratic)
quartic spectra, and the coupled tetranacci linear-recurrence power-reduction theorem for any
quartic-annihilated element of an `R`-algebra:

1. **Newton trace invariants and `4 × 4` Cayley–Hamilton**:
   `Matrix.quarticEta`, `Matrix.quarticZeta`, `Matrix.quarticTau`, and `Matrix.quarticDelta0`,
   Newton's identities `Matrix.two_mul_principalMinorSum_two` and
   `Matrix.six_mul_principalMinorSum_three`, identification with `Matrix.principalMinorSum` and
   `Matrix.adjugate.trace`, `Matrix.charpoly_fin_four_eq_newton`, and
   `Matrix.cayleyHamilton_fin_four`.
2. **Inverse characteristic polynomials and trace duality**:
   `Matrix.charpolyRev_fin_four`, `Matrix.charpoly_inv_fin_four`,
   `Matrix.inv_charpoly_fin_four`, `Matrix.inv_charpoly_fin_four_of_det_eq_one`,
   `Matrix.trace_inv_eq_invOf_det_mul_quarticTau`, `Matrix.trace_inv_eq_quarticTau_of_det_eq_one`,
   and `Matrix.trace_eq_trace_inv_iff_quarticEta_eq_quarticTau`.
3. **Even (biquadratic) characteristic polynomials**:
   `Matrix.even_charpoly_fin_four_iff`, `Matrix.charpoly_fin_four_of_trace_eq_zero`,
   `Matrix.cayleyHamilton_fin_four_of_trace_eq_zero`,
   `Matrix.separable_charpoly_fin_four_iff_of_trace_eq_zero`, and
   `Matrix.exists_even_charpoly_roots_of_trace_eq_zero` characterizing paired roots `±p₁, ±p₂` and
   distinctness `M.det ≠ 0 ∧ ((M ^ 2).trace) ^ 2 ≠ 16 * M.det`.
4. **Coupled tetranacci recurrence and quartic power reduction**:
   `LinearRecurrence.tetranacciAlpha`, `LinearRecurrence.tetranacciBeta`,
   `LinearRecurrence.tetranacciGamma`, `LinearRecurrence.tetranacciDelta`, the coupled recurrence
   system `LinearRecurrence.tetranacci_coupled_recurrence`, general `R`-algebra power reduction
   `LinearRecurrence.pow_eq_tetranacci_linearComb` (for `4 ≤ N` and `1 ≤ N`), matrix power and
   inverse-power specializations, and concrete non-diagonal `4 × 4` rational witnesses.

## Main declarations

* `Matrix.quarticEta`, `Matrix.quarticZeta`, `Matrix.quarticTau`, `Matrix.quarticDelta0`.
* `Matrix.charpoly_fin_four_eq_newton`, `Matrix.cayleyHamilton_fin_four`.
* `Matrix.charpoly_inv_fin_four`, `Matrix.inv_charpoly_fin_four`,
  `Matrix.inv_charpoly_fin_four_of_det_eq_one`,
  `Matrix.trace_inv_eq_invOf_det_mul_quarticTau`, `Matrix.trace_inv_eq_quarticTau_of_det_eq_one`,
  `Matrix.trace_eq_trace_inv_iff_quarticEta_eq_quarticTau`.
* `Matrix.even_charpoly_fin_four_iff`, `Matrix.charpoly_fin_four_of_trace_eq_zero`,
  `Matrix.separable_charpoly_fin_four_iff_of_trace_eq_zero`,
  `Matrix.exists_even_charpoly_roots_of_trace_eq_zero`.
* `LinearRecurrence.tetranacciAlpha`, `LinearRecurrence.tetranacciBeta`,
  `LinearRecurrence.tetranacciGamma`, `LinearRecurrence.tetranacciDelta`,
  `LinearRecurrence.tetranacci_coupled_recurrence`,
  `LinearRecurrence.pow_eq_tetranacci_linearComb`,
  `LinearRecurrence.matrix_pow_eq_tetranacci_linearComb`,
  `LinearRecurrence.quarticPowerReduction_fin_four_witness`,
  `LinearRecurrence.quarticPowerReduction_non_symm_det_ne_one_witness`.

## References

* José Concepción Torres-Guzmán, Alfredo Díaz-de-Anda, Jesús Arriaga, *Exact closed forms for
  the transmittance of electromagnetic waves in one-dimensional anisotropic periodic media*,
  arXiv:2403.00150 (2024) (source licensed under CC BY 4.0).
-/

public section

open Polynomial
open scoped Matrix Ring

namespace Matrix

/-! ### 1. Newton Trace Invariants and `4 × 4` Characteristic Polynomials -/

section QuarticInvariants

variable {R : Type*} [CommRing R]

/-- First quartic characteristic invariant `η(M) = tr(M)` of a `4 × 4` matrix `M`. -/
def quarticEta (M : Matrix (Fin 4) (Fin 4) R) : R :=
  M.trace

/-- Definitional formula `M.quarticEta = M.trace`. -/
@[simp]
theorem quarticEta_def (M : Matrix (Fin 4) (Fin 4) R) : quarticEta M = M.trace := by
  rfl

/-- Second quartic characteristic invariant `ζ(M) = (tr(M)^2 - tr(M^2)) / 2` of a `4 × 4`
matrix `M`, defined when `2` is invertible in `R`. -/
def quarticZeta [Invertible (2 : R)] (M : Matrix (Fin 4) (Fin 4) R) : R :=
  ⅟(2 : R) * (M.trace ^ 2 - (M ^ 2).trace)

/-- Definitional formula for `Matrix.quarticZeta`. -/
theorem quarticZeta_def [Invertible (2 : R)] (M : Matrix (Fin 4) (Fin 4) R) :
    quarticZeta M = ⅟(2 : R) * (M.trace ^ 2 - (M ^ 2).trace) := by
  rfl

/-- Third quartic characteristic invariant
`τ(M) = (tr(M)^3 - 3 tr(M) tr(M^2) + 2 tr(M^3)) / 6` of a `4 × 4` matrix `M`, defined when
`2` and `3` are invertible in `R`. -/
def quarticTau [Invertible (2 : R)] [Invertible (3 : R)] (M : Matrix (Fin 4) (Fin 4) R) : R :=
  ⅟(2 : R) * ⅟(3 : R) * (M.trace ^ 3 - 3 * M.trace * (M ^ 2).trace + 2 * (M ^ 3).trace)

/-- Definitional formula for `Matrix.quarticTau`. -/
theorem quarticTau_def [Invertible (2 : R)] [Invertible (3 : R)] (M : Matrix (Fin 4) (Fin 4) R) :
    quarticTau M =
      ⅟(2 : R) * ⅟(3 : R) * (M.trace ^ 3 - 3 * M.trace * (M ^ 2).trace + 2 * (M ^ 3).trace) := by
  rfl

/-- Fourth quartic characteristic invariant `δ₀(M) = det(M)` of a `4 × 4` matrix `M`. -/
def quarticDelta0 (M : Matrix (Fin 4) (Fin 4) R) : R :=
  M.det

/-- Definitional formula `M.quarticDelta0 = M.det`. -/
@[simp]
theorem quarticDelta0_def (M : Matrix (Fin 4) (Fin 4) R) : quarticDelta0 M = M.det := by
  rfl

/-- Integral Newton identity of degree `2` for any finite square matrix `M`:
`2 * principalMinorSum M 2 = M.trace ^ 2 - (M ^ 2).trace`. -/
theorem two_mul_principalMinorSum_two {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι R) :
    (2 : R) * M.principalMinorSum 2 = M.trace ^ 2 - (M ^ 2).trace := by
  have h := M.mul_coeff_charpolyRev_eq_neg_sum 2
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h
  norm_num at h
  have hc2 : M.charpolyRev.coeff 2 = M.principalMinorSum 2 := by
    rw [coeff_charpolyRev_eq_neg_one_pow_mul_principalMinorSum]
    norm_num
  rw [hc2] at h
  linear_combination h

/-- Integral Newton identity of degree `3` for any finite square matrix `M`:
`6 * principalMinorSum M 3 = M.trace ^ 3 - 3 * M.trace * (M ^ 2).trace + 2 * (M ^ 3).trace`. -/
theorem six_mul_principalMinorSum_three {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι R) :
    (6 : R) * M.principalMinorSum 3 =
      M.trace ^ 3 - 3 * M.trace * (M ^ 2).trace + 2 * (M ^ 3).trace := by
  have h := M.mul_coeff_charpolyRev_eq_neg_sum 3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
  norm_num at h
  have hc2 : M.charpolyRev.coeff 2 = M.principalMinorSum 2 := by
    rw [coeff_charpolyRev_eq_neg_one_pow_mul_principalMinorSum]
    norm_num
  have hc3 : M.charpolyRev.coeff 3 = -M.principalMinorSum 3 := by
    rw [coeff_charpolyRev_eq_neg_one_pow_mul_principalMinorSum]
    norm_num
  rw [hc2, hc3] at h
  have h2 := two_mul_principalMinorSum_two M
  linear_combination -2 * h + M.trace * h2

/-- Identification of `M.quarticZeta` with the order-`2` principal minor sum
`M.principalMinorSum 2` when `2` is invertible in `R`. -/
theorem quarticZeta_eq_principalMinorSum [Invertible (2 : R)] (M : Matrix (Fin 4) (Fin 4) R) :
    quarticZeta M = M.principalMinorSum 2 := by
  rw [quarticZeta_def, ← two_mul_principalMinorSum_two, ← mul_assoc, invOf_mul_self, one_mul]

/-- Identification of `M.quarticTau` with the order-`3` principal minor sum
`M.principalMinorSum 3` when `2` and `3` are invertible in `R`. -/
theorem quarticTau_eq_principalMinorSum [Invertible (2 : R)] [Invertible (3 : R)]
    (M : Matrix (Fin 4) (Fin 4) R) :
    quarticTau M = M.principalMinorSum 3 := by
  rw [quarticTau_def, ← six_mul_principalMinorSum_three]
  calc
    ⅟(2 : R) * ⅟(3 : R) * ((6 : R) * M.principalMinorSum 3)
        = (⅟(2 : R) * 2) * (⅟(3 : R) * 3) * M.principalMinorSum 3 := by ring
    _ = M.principalMinorSum 3 := by rw [invOf_mul_self, invOf_mul_self, one_mul, one_mul]

/-- Over any commutative ring `R`, the trace of the adjugate of a `4 × 4` matrix equals its
order-`3` principal minor sum. -/
theorem trace_adjugate_fin_four (M : Matrix (Fin 4) (Fin 4) R) :
    M.adjugate.trace = M.principalMinorSum 3 := by
  have h1 := M.coeff_charpoly_one_of_card_eq_succ (m := 3) (by simp)
  have h2 := M.coeff_charpoly_sub_eq_neg_one_pow_mul_principalMinorSum (k := 3) (by simp)
  rw [Fintype.card_fin] at h2
  change M.charpoly.coeff 1 = (-1 : R) ^ 3 * M.principalMinorSum 3 at h2
  have hm1 : (-1 : R) ^ 3 = -1 := by ring
  rw [hm1, neg_one_mul] at h1 h2
  rw [← neg_inj, ← h1, h2]

/-- Over any commutative ring with `2` and `3` invertible, `M.adjugate.trace = M.quarticTau`. -/
theorem trace_adjugate_eq_quarticTau [Invertible (2 : R)] [Invertible (3 : R)]
    (M : Matrix (Fin 4) (Fin 4) R) :
    M.adjugate.trace = quarticTau M := by
  rw [trace_adjugate_fin_four, quarticTau_eq_principalMinorSum]

/-- **Newton-trace form of the `4 × 4` characteristic polynomial**: over any commutative ring `R`
with `2` and `3` invertible,
`M.charpoly = X ^ 4 - C (quarticEta M) * X ^ 3 + C (quarticZeta M) * X ^ 2 -`
`C (quarticTau M) * X + C (quarticDelta0 M)`. -/
theorem charpoly_fin_four_eq_newton [Invertible (2 : R)] [Invertible (3 : R)]
    (M : Matrix (Fin 4) (Fin 4) R) :
    M.charpoly =
      X ^ 4 - C (quarticEta M) * X ^ 3 + C (quarticZeta M) * X ^ 2 - C (quarticTau M) * X +
        C (quarticDelta0 M) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim _ _
  ext k
  have hdeg : M.charpoly.natDegree = 4 := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hcard : M.principalMinorSum 4 = M.det := by
    simpa [Fintype.card_fin] using M.principalMinorSum_card
  have h0 : M.charpoly.coeff 0 = quarticDelta0 M := by
    have h := M.coeff_charpoly_sub_eq_neg_one_pow_mul_principalMinorSum (k := 4) (by simp)
    rw [Fintype.card_fin] at h
    have hm1 : (-1 : R) ^ 4 = 1 := by ring
    change M.charpoly.coeff 0 = (-1 : R) ^ 4 * M.principalMinorSum 4 at h
    rw [hm1, one_mul, hcard, ← quarticDelta0_def] at h
    exact h
  have h1 : M.charpoly.coeff 1 = -quarticTau M := by
    have h := M.coeff_charpoly_sub_eq_neg_one_pow_mul_principalMinorSum (k := 3) (by simp)
    rw [Fintype.card_fin] at h
    have hm1 : (-1 : R) ^ 3 = -1 := by ring
    change M.charpoly.coeff 1 = (-1 : R) ^ 3 * M.principalMinorSum 3 at h
    rw [hm1, neg_one_mul, ← quarticTau_eq_principalMinorSum] at h
    exact h
  have h2 : M.charpoly.coeff 2 = quarticZeta M := by
    have h := M.coeff_charpoly_sub_eq_neg_one_pow_mul_principalMinorSum (k := 2) (by simp)
    rw [Fintype.card_fin] at h
    have hm1 : (-1 : R) ^ 2 = 1 := by ring
    change M.charpoly.coeff 2 = (-1 : R) ^ 2 * M.principalMinorSum 2 at h
    rw [hm1, one_mul, ← quarticZeta_eq_principalMinorSum] at h
    exact h
  have h3 : M.charpoly.coeff 3 = -quarticEta M := by
    have h := M.coeff_charpoly_sub_eq_neg_one_pow_mul_principalMinorSum (k := 1) (by simp)
    rw [Fintype.card_fin] at h
    have hm1 : (-1 : R) ^ 1 = -1 := by ring
    change M.charpoly.coeff 3 = (-1 : R) ^ 1 * M.principalMinorSum 1 at h
    rw [hm1, neg_one_mul, principalMinorSum_one, ← quarticEta_def] at h
    exact h
  have h4 : M.charpoly.coeff 4 = 1 := by
    have hl := M.charpoly_monic.leadingCoeff
    rw [Polynomial.leadingCoeff, hdeg] at hl
    exact hl
  rcases k with _ | _ | _ | _ | _ | k
  · simp [coeff_X_pow, h0]
  · simp [coeff_X_pow, h1]
  · simp [coeff_X_pow, h2]
  · simp [coeff_X_pow, h3]
  · simp [coeff_X_pow, h4]
  · have hlt : M.charpoly.natDegree < k + 5 := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
    simp [coeff_X_pow]

/-- **Newton-trace `4 × 4` Cayley–Hamilton identity**:
`M ^ 4 - quarticEta M • M ^ 3 + quarticZeta M • M ^ 2 - quarticTau M • M +`
`quarticDelta0 M • 1 = 0`. -/
theorem cayleyHamilton_fin_four [Invertible (2 : R)] [Invertible (3 : R)]
    (M : Matrix (Fin 4) (Fin 4) R) :
    M ^ 4 - quarticEta M • M ^ 3 + quarticZeta M • M ^ 2 - quarticTau M • M +
        quarticDelta0 M • (1 : Matrix (Fin 4) (Fin 4) R) = 0 := by
  have h := M.aeval_self_charpoly
  rw [charpoly_fin_four_eq_newton] at h
  simpa only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] using h

end QuarticInvariants

/-! ### 2. Inverse Characteristic Polynomials and Trace Formulas -/

section InverseQuartic

variable {R : Type*} [CommRing R]

/-- Reversed characteristic polynomial `det (1 - X • M)` of a `4 × 4` matrix in terms of its
Newton trace invariants. -/
theorem charpolyRev_fin_four [Invertible (2 : R)] [Invertible (3 : R)]
    (M : Matrix (Fin 4) (Fin 4) R) :
    M.charpolyRev =
      C (quarticDelta0 M) * X ^ 4 - C (quarticTau M) * X ^ 3 + C (quarticZeta M) * X ^ 2 -
        C (quarticEta M) * X + 1 := by
  ext k
  rw [coeff_charpolyRev_eq_neg_one_pow_mul_principalMinorSum]
  have hcard : M.principalMinorSum 4 = quarticDelta0 M := by
    simpa [Fintype.card_fin, quarticDelta0_def] using M.principalMinorSum_card
  have hm3 : (-1 : R) ^ 3 = -1 := by ring
  have hm4 : (-1 : R) ^ 4 = 1 := by ring
  rcases k with _ | _ | _ | _ | _ | k
  · simp [coeff_X_pow, principalMinorSum_zero]
  · simp [coeff_one, coeff_X_pow, quarticEta_def, principalMinorSum_one]
  · simp [coeff_one, coeff_X_pow, quarticZeta_eq_principalMinorSum]
  · simp [coeff_one, coeff_X_pow, hm3, quarticTau_eq_principalMinorSum]
  · simp [coeff_one, coeff_X_pow, hm4, hcard]
  · have hlt : Fintype.card (Fin 4) < k + 5 := by simp
    rw [principalMinorSum_eq_zero_of_card_lt M hlt, mul_zero]
    simp [coeff_one]

/-- Characteristic polynomial of `M⁻¹` for a `4 × 4` matrix with invertible determinant. -/
theorem charpoly_inv_fin_four [Invertible (2 : R)] [Invertible (3 : R)]
    (M : Matrix (Fin 4) (Fin 4) R) [Invertible M.det] :
    M⁻¹.charpoly =
      X ^ 4 - C (⅟M.det * quarticTau M) * X ^ 3 + C (⅟M.det * quarticZeta M) * X ^ 2 -
        C (⅟M.det * quarticEta M) * X + C ⅟M.det := by
  have hu : IsUnit M := (M.isUnit_iff_isUnit_det).mpr (isUnit_of_invertible M.det)
  rw [M.charpoly_inv hu, Fintype.card_fin, Ring.inverse_invertible, charpolyRev_fin_four]
  have hsign : (-1 : R[X]) ^ 4 = 1 := by ring
  rw [hsign, one_mul]
  simp only [mul_add, mul_sub, mul_one, ← mul_assoc, ← C_mul]
  have hdet : ⅟M.det * quarticDelta0 M = 1 := by
    rw [quarticDelta0_def, invOf_mul_self]
  rw [hdet, C_1, one_mul]

/-- Characteristic polynomial of `M⁻¹` when `M.det = 1`. -/
theorem charpoly_inv_fin_four_of_det_eq_one [Invertible (2 : R)] [Invertible (3 : R)]
    {M : Matrix (Fin 4) (Fin 4) R} (hdet : M.det = 1) :
    M⁻¹.charpoly =
      X ^ 4 - C (quarticTau M) * X ^ 3 + C (quarticZeta M) * X ^ 2 -
        C (quarticEta M) * X + 1 := by
  have : Invertible M.det := ⟨1, by rw [hdet, mul_one], by rw [hdet, one_mul]⟩
  have h := charpoly_inv_fin_four M
  have hinv : ⅟M.det = 1 := by
    calc
      ⅟M.det = 1 * ⅟M.det := (one_mul _).symm
      _ = M.det * ⅟M.det := congrArg (· * ⅟M.det) hdet.symm
      _ = 1 := mul_invOf_self M.det
  simpa [hinv] using h

/-- **Inverse quartic Cayley–Hamilton identity**: for any `4 × 4` matrix `M` with
`[Invertible M.det]`,
`M⁻¹ ^ 4 - (⅟M.det * quarticTau M) • M⁻¹ ^ 3 + (⅟M.det * quarticZeta M) • M⁻¹ ^ 2 -`
`(⅟M.det * quarticEta M) • M⁻¹ + ⅟M.det • 1 = 0`. -/
theorem inv_charpoly_fin_four [Invertible (2 : R)] [Invertible (3 : R)]
    (M : Matrix (Fin 4) (Fin 4) R) [Invertible M.det] :
    M⁻¹ ^ 4 - (⅟M.det * quarticTau M) • M⁻¹ ^ 3 + (⅟M.det * quarticZeta M) • M⁻¹ ^ 2 -
        (⅟M.det * quarticEta M) • M⁻¹ + ⅟M.det • (1 : Matrix (Fin 4) (Fin 4) R) = 0 := by
  have h := M⁻¹.aeval_self_charpoly
  rw [charpoly_inv_fin_four] at h
  simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] at h
  simpa only [← mul_smul] using h

/-- Unimodular (`det = 1`) specialization of `Matrix.inv_charpoly_fin_four`:
`M⁻¹ ^ 4 - quarticTau M • M⁻¹ ^ 3 + quarticZeta M • M⁻¹ ^ 2 - quarticEta M • M⁻¹ + 1 = 0`. -/
theorem inv_charpoly_fin_four_of_det_eq_one [Invertible (2 : R)] [Invertible (3 : R)]
    {M : Matrix (Fin 4) (Fin 4) R} (hdet : M.det = 1) :
    M⁻¹ ^ 4 - quarticTau M • M⁻¹ ^ 3 + quarticZeta M • M⁻¹ ^ 2 - quarticEta M • M⁻¹ +
        (1 : Matrix (Fin 4) (Fin 4) R) = 0 := by
  have : Invertible M.det := ⟨1, by rw [hdet, mul_one], by rw [hdet, one_mul]⟩
  have h := inv_charpoly_fin_four M
  have hinv : ⅟M.det = 1 := by
    calc
      ⅟M.det = 1 * ⅟M.det := (one_mul _).symm
      _ = M.det * ⅟M.det := congrArg (· * ⅟M.det) hdet.symm
      _ = 1 := mul_invOf_self M.det
  simpa [hinv] using h

/-- Field specialization of `Matrix.inv_charpoly_fin_four` for `M.det ≠ 0`. -/
theorem inv_charpoly_fin_four_of_det_ne_zero {F : Type*} [Field F] [Invertible (2 : F)]
    [Invertible (3 : F)] {M : Matrix (Fin 4) (Fin 4) F} (hdet : M.det ≠ 0) :
    M⁻¹ ^ 4 - (M.det⁻¹ * quarticTau M) • M⁻¹ ^ 3 + (M.det⁻¹ * quarticZeta M) • M⁻¹ ^ 2 -
        (M.det⁻¹ * quarticEta M) • M⁻¹ + M.det⁻¹ • (1 : Matrix (Fin 4) (Fin 4) F) = 0 := by
  have : Invertible M.det := invertibleOfNonzero hdet
  have h := inv_charpoly_fin_four M
  simpa [invOf_eq_inv] using h

/-- Over any commutative ring `R`, `M⁻¹.trace = M.det⁻¹ʳ * M.principalMinorSum 3` (including the
singular case where both sides vanish). -/
theorem trace_inv_fin_four (M : Matrix (Fin 4) (Fin 4) R) :
    M⁻¹.trace = M.det⁻¹ʳ * M.principalMinorSum 3 := by
  rw [Matrix.inv_def, trace_smul, smul_eq_mul, trace_adjugate_fin_four]

/-- Trace of the inverse of a `4 × 4` matrix with invertible determinant:
`M⁻¹.trace = ⅟M.det * quarticTau M`. -/
theorem trace_inv_eq_invOf_det_mul_quarticTau [Invertible (2 : R)] [Invertible (3 : R)]
    (M : Matrix (Fin 4) (Fin 4) R) [Invertible M.det] :
    M⁻¹.trace = ⅟M.det * quarticTau M := by
  rw [trace_inv_fin_four, Ring.inverse_invertible, quarticTau_eq_principalMinorSum]

/-- Trace of the inverse of a unimodular (`M.det = 1`) `4 × 4` matrix:
`M⁻¹.trace = quarticTau M`. -/
theorem trace_inv_eq_quarticTau_of_det_eq_one [Invertible (2 : R)] [Invertible (3 : R)]
    {M : Matrix (Fin 4) (Fin 4) R} (hdet : M.det = 1) :
    M⁻¹.trace = quarticTau M := by
  rw [trace_inv_fin_four, hdet, Ring.inverse_one, one_mul, quarticTau_eq_principalMinorSum]

/-- Equivalence between `M.trace = M⁻¹.trace` and `quarticEta M = ⅟M.det * quarticTau M` when
`M.det` is invertible. -/
theorem trace_eq_trace_inv_iff [Invertible (2 : R)] [Invertible (3 : R)]
    (M : Matrix (Fin 4) (Fin 4) R) [Invertible M.det] :
    M.trace = M⁻¹.trace ↔ quarticEta M = ⅟M.det * quarticTau M := by
  rw [quarticEta_def, trace_inv_eq_invOf_det_mul_quarticTau]

/-- For a unimodular (`M.det = 1`) `4 × 4` matrix `M`, `quarticEta M = quarticTau M` holds if and
only if `M.trace = M⁻¹.trace`. -/
theorem trace_eq_trace_inv_iff_quarticEta_eq_quarticTau [Invertible (2 : R)] [Invertible (3 : R)]
    {M : Matrix (Fin 4) (Fin 4) R} (hdet : M.det = 1) :
    quarticEta M = quarticTau M ↔ M.trace = M⁻¹.trace := by
  rw [quarticEta_def, trace_inv_eq_quarticTau_of_det_eq_one hdet]

end InverseQuartic

/-! ### 3. Even (Biquadratic) Characteristic Polynomials and Spectral Distinctness -/

section EvenQuartic

variable {R : Type*} [CommRing R]

/-- A `4 × 4` matrix has vanishing odd power traces `M.trace = 0` and `(M ^ 3).trace = 0` if and
only if its odd Newton invariants vanish (`quarticEta M = 0 ∧ quarticTau M = 0`). -/
theorem even_charpoly_fin_four_iff [Invertible (2 : R)] [Invertible (3 : R)]
    (M : Matrix (Fin 4) (Fin 4) R) :
    M.trace = 0 ∧ (M ^ 3).trace = 0 ↔ quarticEta M = 0 ∧ quarticTau M = 0 := by
  constructor
  · rintro ⟨h1, h3⟩
    refine ⟨by simpa [quarticEta_def] using h1, ?_⟩
    rw [quarticTau_def, h1, h3]
    ring
  · rintro ⟨hη, hτ⟩
    have h1 : M.trace = 0 := by simpa [quarticEta_def] using hη
    refine ⟨h1, ?_⟩
    have hmul : (3 : R) * quarticTau M = (M ^ 3).trace := by
      rw [quarticTau_def, h1]
      have hsimp :
          (3 : R) * (⅟(2 : R) * ⅟(3 : R) *
            (0 ^ 3 - 3 * 0 * (M ^ 2).trace + 2 * (M ^ 3).trace)) =
            (3 * ⅟(3 : R)) * ((2 * ⅟(2 : R)) * (M ^ 3).trace) := by
        ring
      rw [hsimp, mul_invOf_self, mul_invOf_self, one_mul, one_mul]
    rw [← hmul, hτ, mul_zero]

/-- Even (biquadratic) characteristic polynomial of a `4 × 4` matrix satisfying `M.trace = 0` and
`(M ^ 3).trace = 0`:
`M.charpoly = X ^ 4 - C (⅟(2 : R) * (M ^ 2).trace) * X ^ 2 + C M.det`. -/
theorem charpoly_fin_four_of_trace_eq_zero [Invertible (2 : R)] [Invertible (3 : R)]
    {M : Matrix (Fin 4) (Fin 4) R} (htr1 : M.trace = 0) (htr3 : (M ^ 3).trace = 0) :
    M.charpoly = X ^ 4 - C (⅟(2 : R) * (M ^ 2).trace) * X ^ 2 + C M.det := by
  obtain ⟨hη, hτ⟩ := (even_charpoly_fin_four_iff M).mp ⟨htr1, htr3⟩
  have hζ : quarticZeta M = -(⅟(2 : R) * (M ^ 2).trace) := by
    rw [quarticZeta_def, htr1]
    ring
  rw [charpoly_fin_four_eq_newton, hη, hτ, hζ, quarticDelta0_def]
  simp only [C_0, zero_mul, sub_zero, C_neg, neg_mul]
  ring

/-- Even (biquadratic) Cayley–Hamilton identity for a `4 × 4` matrix satisfying `M.trace = 0` and
`(M ^ 3).trace = 0`:
`M ^ 4 - (⅟(2 : R) * (M ^ 2).trace) • M ^ 2 + M.det • 1 = 0`. -/
theorem cayleyHamilton_fin_four_of_trace_eq_zero [Invertible (2 : R)] [Invertible (3 : R)]
    {M : Matrix (Fin 4) (Fin 4) R} (htr1 : M.trace = 0) (htr3 : (M ^ 3).trace = 0) :
    M ^ 4 - (⅟(2 : R) * (M ^ 2).trace) • M ^ 2 +
        M.det • (1 : Matrix (Fin 4) (Fin 4) R) = 0 := by
  have h := M.aeval_self_charpoly
  rw [charpoly_fin_four_of_trace_eq_zero htr1 htr3] at h
  simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] at h
  simpa only [← mul_smul] using h

private lemma separable_biquadratic_iff {F : Type*} [Field F] [Invertible (2 : F)] (a b : F) :
    (X ^ 4 - C a * X ^ 2 + C b).Separable ↔ b ≠ 0 ∧ a ^ 2 - 4 * b ≠ 0 := by
  set p : F[X] := X ^ 4 - C a * X ^ 2 + C b
  have h2ne : (2 : F) ≠ 0 := Invertible.ne_zero (2 : F)
  have h4ne : (4 : F) ≠ 0 := by
    have : (4 : F) = 2 * 2 := by norm_num
    rw [this]
    exact mul_ne_zero h2ne h2ne
  have hderiv : p.derivative = C 2 * X * (C 2 * X ^ 2 - C a) := by
    dsimp [p]
    simp only [derivative_add, derivative_sub, derivative_X_pow, derivative_mul, derivative_C,
      zero_mul, add_zero, zero_add, Nat.cast_ofNat, map_ofNat]
    ring
  constructor
  · intro hsep
    refine ⟨?_, ?_⟩
    · intro hb
      have hp0 : p.eval₂ (RingHom.id F) 0 = 0 := by simp [p, hb]
      have hd0 : p.derivative.eval₂ (RingHom.id F) 0 = 0 := by simp [hderiv]
      exact hsep.eval₂_derivative_ne_zero (RingHom.id F) hp0 hd0
    · intro hdisc
      have hb_eq : 4 * b = a ^ 2 := by linear_combination -hdisc
      let q : F[X] := C 2 * X ^ 2 - C a
      have hq_sq : q * q = C 4 * p := by
        dsimp [q, p]
        calc
          (C 2 * X ^ 2 - C a) * (C 2 * X ^ 2 - C a)
              = C 4 * X ^ 4 - C 4 * C a * X ^ 2 + C (a ^ 2) := by
            simp only [map_ofNat, map_pow]; ring
          _ = C 4 * (X ^ 4 - C a * X ^ 2 + C b) := by
            rw [← hb_eq]; simp only [map_ofNat, map_mul]; ring
      have hdvd : q * q ∣ p := ⟨C (4 : F)⁻¹, by
        rw [hq_sq, mul_right_comm, ← map_mul, mul_inv_cancel₀ h4ne, C_1, one_mul]⟩
      have hunit := isUnit_of_self_mul_dvd_separable hsep hdvd
      have hdeg0 : q.natDegree = 0 := natDegree_eq_zero_of_isUnit hunit
      have hdeg2 : q.natDegree = 2 := by
        dsimp [q]
        compute_degree!
      omega
  · rintro ⟨hb, hdisc⟩
    rw [Polynomial.separable_def, hderiv]
    have hc2 : IsCoprime p (C (2 : F)) :=
      ⟨0, C ⅟(2 : F), by rw [zero_mul, zero_add, ← C_mul, invOf_mul_self, C_1]⟩
    have hcx : IsCoprime p X := by
      refine ⟨C b⁻¹, C b⁻¹ * (-X ^ 3 + C a * X), ?_⟩
      dsimp [p]
      calc
        C b⁻¹ * (X ^ 4 - C a * X ^ 2 + C b) + C b⁻¹ * (-X ^ 3 + C a * X) * X
            = C (b⁻¹ * b) := by rw [map_mul]; ring
        _ = 1 := by rw [inv_mul_cancel₀ hb, C_1]
    have hc4ne : 4 * b - a ^ 2 ≠ 0 := by
      intro h0
      exact hdisc (by linear_combination -h0)
    have hcq : IsCoprime p (C 2 * X ^ 2 - C a) := by
      refine ⟨C (4 * b - a ^ 2)⁻¹ * C 4, -(C (4 * b - a ^ 2)⁻¹ * (C 2 * X ^ 2 - C a)), ?_⟩
      dsimp [p]
      calc
        C (4 * b - a ^ 2)⁻¹ * C 4 * (X ^ 4 - C a * X ^ 2 + C b) +
            -(C (4 * b - a ^ 2)⁻¹ * (C 2 * X ^ 2 - C a)) * (C 2 * X ^ 2 - C a)
            = C ((4 * b - a ^ 2)⁻¹ * (4 * b - a ^ 2)) := by
          simp only [map_ofNat, map_mul, map_sub, map_pow]; ring
        _ = 1 := by rw [inv_mul_cancel₀ hc4ne, C_1]
    exact (hc2.mul_right hcx).mul_right hcq

/-- Over any field `F` where `2` and `3` are invertible, a `4 × 4` matrix with `M.trace = 0` and
`(M ^ 3).trace = 0` has a separable characteristic polynomial if and only if `M.det ≠ 0` and
`((M ^ 2).trace) ^ 2 ≠ 16 * M.det`. -/
theorem separable_charpoly_fin_four_iff_of_trace_eq_zero {F : Type*} [Field F]
    [Invertible (2 : F)] [Invertible (3 : F)] {M : Matrix (Fin 4) (Fin 4) F}
    (htr1 : M.trace = 0) (htr3 : (M ^ 3).trace = 0) :
    M.charpoly.Separable ↔ M.det ≠ 0 ∧ ((M ^ 2).trace) ^ 2 ≠ 16 * M.det := by
  rw [charpoly_fin_four_of_trace_eq_zero htr1 htr3, separable_biquadratic_iff]
  have h2ne : (2 : F) ≠ 0 := Invertible.ne_zero (2 : F)
  have hid : (⅟(2 : F) * (M ^ 2).trace) ^ 2 - 4 * M.det =
      ⅟(2 : F) ^ 2 * (((M ^ 2).trace) ^ 2 - 16 * M.det) := by
    rw [invOf_eq_inv]
    field_simp
    ring
  have hinv_sq_ne : ⅟(2 : F) ^ 2 ≠ 0 := pow_ne_zero 2 (Invertible.ne_zero (⅟(2 : F)))
  constructor
  · rintro ⟨hdet, hdiff⟩
    refine ⟨hdet, ?_⟩
    rw [hid, mul_ne_zero_iff] at hdiff
    intro heq
    apply hdiff.2
    rw [heq, sub_self]
  · rintro ⟨hdet, hne⟩
    refine ⟨hdet, ?_⟩
    rw [hid]
    refine mul_ne_zero hinv_sq_ne ?_
    exact sub_ne_zero.mpr hne

/-- Over an algebraically closed field `F` with `2` and `3` invertible, a `4 × 4` matrix `M` with
`M.trace = 0` and `(M ^ 3).trace = 0` has characteristic polynomial
`(X - C p₁) * (X + C p₁) * (X - C p₂) * (X + C p₂)` for some `p₁, p₂ : F` satisfying
`(M ^ 2).trace = 2 * (p₁ ^ 2 + p₂ ^ 2)` and `M.det = p₁ ^ 2 * p₂ ^ 2`; moreover the four roots
`[p₁, -p₁, p₂, -p₂]` are pairwise distinct if and only if `M.det ≠ 0` and
`((M ^ 2).trace) ^ 2 ≠ 16 * M.det`. -/
theorem exists_even_charpoly_roots_of_trace_eq_zero {F : Type*} [Field F] [IsAlgClosed F]
    [Invertible (2 : F)] [Invertible (3 : F)] {M : Matrix (Fin 4) (Fin 4) F}
    (htr1 : M.trace = 0) (htr3 : (M ^ 3).trace = 0) :
    ∃ p₁ p₂ : F,
      M.charpoly = (X - C p₁) * (X + C p₁) * (X - C p₂) * (X + C p₂) ∧
        (M ^ 2).trace = 2 * (p₁ ^ 2 + p₂ ^ 2) ∧ M.det = p₁ ^ 2 * p₂ ^ 2 ∧
        (([p₁, -p₁, p₂, -p₂] : List F).Nodup ↔
          M.det ≠ 0 ∧ ((M ^ 2).trace) ^ 2 ≠ 16 * M.det) := by
  let a : F := ⅟(2 : F) * (M ^ 2).trace
  let q : F[X] := X ^ 2 - C a * X + C M.det
  have hdeg_q : q.degree ≠ 0 := by
    have hnat : q.natDegree = 2 := by dsimp [q]; compute_degree!
    intro h0
    have : q.natDegree = 0 := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr h0.le
    omega
  obtain ⟨r₁, hr₁⟩ := IsAlgClosed.exists_root q hdeg_q
  let r₂ : F := a - r₁
  have hr₁_eq : r₁ ^ 2 - a * r₁ + M.det = 0 := by
    simpa [q, IsRoot.def] using hr₁
  obtain ⟨p₁, hp₁⟩ := IsAlgClosed.isSquare r₁
  obtain ⟨p₂, hp₂⟩ := IsAlgClosed.isSquare r₂
  have hp₁' : p₁ ^ 2 = r₁ := by linear_combination -hp₁
  have hp₂' : p₂ ^ 2 = r₂ := by linear_combination -hp₂
  have hcp : M.charpoly = (X - C p₁) * (X + C p₁) * (X - C p₂) * (X + C p₂) := by
    rw [charpoly_fin_four_of_trace_eq_zero htr1 htr3]
    have hcomp : X ^ 4 - C a * X ^ 2 + C M.det = (X ^ 2 - C r₁) * (X ^ 2 - C r₂) := by
      have ha : r₁ + r₂ = a := by dsimp [r₂]; ring
      have hb : r₁ * r₂ = M.det := by dsimp [r₂]; linear_combination -hr₁_eq
      calc
        X ^ 4 - C a * X ^ 2 + C M.det = X ^ 4 - C (r₁ + r₂) * X ^ 2 + C (r₁ * r₂) := by
          rw [ha, hb]
        _ = (X ^ 2 - C r₁) * (X ^ 2 - C r₂) := by simp only [map_add, map_mul]; ring
    change X ^ 4 - C a * X ^ 2 + C M.det = _
    rw [hcomp, ← hp₁', ← hp₂']
    simp only [map_pow]
    ring
  have htr2 : (M ^ 2).trace = 2 * (p₁ ^ 2 + p₂ ^ 2) := by
    rw [hp₁', hp₂']
    have ha : r₁ + r₂ = a := by dsimp [r₂]; ring
    rw [ha]
    dsimp [a]
    rw [← mul_assoc, mul_invOf_self, one_mul]
  have hdet : M.det = p₁ ^ 2 * p₂ ^ 2 := by
    rw [hp₁', hp₂']
    dsimp [r₂]
    linear_combination hr₁_eq
  have h2ne : (2 : F) ≠ 0 := Invertible.ne_zero (2 : F)
  have h4ne : (4 : F) ≠ 0 := by
    have : (4 : F) = 2 * 2 := by norm_num
    rw [this]
    exact mul_ne_zero h2ne h2ne
  have hnodup :
      ([p₁, -p₁, p₂, -p₂] : List F).Nodup ↔ M.det ≠ 0 ∧ ((M ^ 2).trace) ^ 2 ≠ 16 * M.det := by
    have hlist : ([p₁, -p₁, p₂, -p₂] : List F).Nodup ↔
        p₁ ≠ 0 ∧ p₂ ≠ 0 ∧ p₁ ^ 2 ≠ p₂ ^ 2 := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      constructor
      · rintro ⟨⟨h1, h2, h3⟩, ⟨h4, h5⟩, h6⟩
        refine ⟨fun h ↦ h1 (by simp [h]), fun h ↦ h6 (by simp [h]), fun hsq ↦ ?_⟩
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | rfl
        · exact h2 rfl
        · exact h3 rfl
      · rintro ⟨hp1, hp2, hsq⟩
        refine ⟨⟨fun h ↦ hp1 ?_, fun h ↦ hsq (by rw [h]), fun h ↦ hsq (by rw [h, neg_sq])⟩,
          ⟨fun h ↦ hsq (by rw [← neg_sq p₁, h]), fun h ↦ hsq (by rw [← neg_sq p₁, h, neg_sq])⟩,
          fun h ↦ hp2 ?_⟩
        · have : 2 * p₁ = 0 := by linear_combination h
          exact (mul_eq_zero.mp this).resolve_left h2ne
        · have : 2 * p₂ = 0 := by linear_combination h
          exact (mul_eq_zero.mp this).resolve_left h2ne
    rw [hlist, hdet, htr2]
    have hdisc_id : (2 * (p₁ ^ 2 + p₂ ^ 2)) ^ 2 - 16 * (p₁ ^ 2 * p₂ ^ 2) =
        4 * (p₁ ^ 2 - p₂ ^ 2) ^ 2 := by ring
    constructor
    · rintro ⟨hp1, hp2, hsq⟩
      refine ⟨mul_ne_zero (pow_ne_zero 2 hp1) (pow_ne_zero 2 hp2), ?_⟩
      intro heq
      have h0 : (2 * (p₁ ^ 2 + p₂ ^ 2)) ^ 2 - 16 * (p₁ ^ 2 * p₂ ^ 2) = 0 := sub_eq_zero.mpr heq
      rw [hdisc_id] at h0
      have hsq0 : p₁ ^ 2 - p₂ ^ 2 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp h0).resolve_left h4ne)
      exact hsq (sub_eq_zero.mp hsq0)
    · rintro ⟨hmul, hdisc⟩
      have hp1 : p₁ ≠ 0 := fun h ↦ hmul (by simp [h])
      have hp2 : p₂ ≠ 0 := fun h ↦ hmul (by simp [h])
      refine ⟨hp1, hp2, fun hsq ↦ hdisc ?_⟩
      apply sub_eq_zero.mp
      rw [hdisc_id, hsq, sub_self]
      ring
  exact ⟨p₁, p₂, hcp, htr2, hdet, hnodup⟩

end EvenQuartic

end Matrix

namespace LinearRecurrence

/-! ### 4. Coupled Tetranacci Recurrence Sequences -/

section Tetranacci

variable {R : Type*} [CommRing R]

/-- Fundamental fourth-order linear recurrence sequence `α_k` associated with quartic polynomial
`X ^ 4 - η X ^ 3 + ζ X ^ 2 - τ X + δ₀`:
`α_0 = 0`, `α_1 = 0`, `α_2 = 1`, `α_3 = η`, and
`α_{n+4} = η α_{n+3} - ζ α_{n+2} + τ α_{n+1} - δ₀ α_n`. -/
def tetranacciAlpha (η ζ τ δ₀ : R) : ℕ → R
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => η
  | n + 4 =>
    η * tetranacciAlpha η ζ τ δ₀ (n + 3) - ζ * tetranacciAlpha η ζ τ δ₀ (n + 2) +
      τ * tetranacciAlpha η ζ τ δ₀ (n + 1) - δ₀ * tetranacciAlpha η ζ τ δ₀ n

/-- Base case `tetranacciAlpha η ζ τ δ₀ 0 = 0`. -/
@[simp]
theorem tetranacciAlpha_zero (η ζ τ δ₀ : R) : tetranacciAlpha η ζ τ δ₀ 0 = 0 := by
  rfl

/-- Base case `tetranacciAlpha η ζ τ δ₀ 1 = 0`. -/
@[simp]
theorem tetranacciAlpha_one (η ζ τ δ₀ : R) : tetranacciAlpha η ζ τ δ₀ 1 = 0 := by
  rfl

/-- Base case `tetranacciAlpha η ζ τ δ₀ 2 = 1`. -/
@[simp]
theorem tetranacciAlpha_two (η ζ τ δ₀ : R) : tetranacciAlpha η ζ τ δ₀ 2 = 1 := by
  rfl

/-- Initial nontrivial value `tetranacciAlpha η ζ τ δ₀ 3 = η`. -/
@[simp]
theorem tetranacciAlpha_three (η ζ τ δ₀ : R) : tetranacciAlpha η ζ τ δ₀ 3 = η := by
  rfl

/-- Fourth-order linear recurrence satisfied by `LinearRecurrence.tetranacciAlpha` for `n + 4`. -/
theorem tetranacciAlpha_add_four (η ζ τ δ₀ : R) (n : ℕ) :
    tetranacciAlpha η ζ τ δ₀ (n + 4) =
      η * tetranacciAlpha η ζ τ δ₀ (n + 3) - ζ * tetranacciAlpha η ζ τ δ₀ (n + 2) +
        τ * tetranacciAlpha η ζ τ δ₀ (n + 1) - δ₀ * tetranacciAlpha η ζ τ δ₀ n := by
  rfl

/-- Constant-term coefficient sequence `δ_k = δ₀ α_{k+2}` in the quartic power-reduction
representation. -/
def tetranacciDelta (η ζ τ δ₀ : R) (k : ℕ) : R :=
  δ₀ * tetranacciAlpha η ζ τ δ₀ (k + 2)

/-- Definitional formula for `LinearRecurrence.tetranacciDelta`. -/
theorem tetranacciDelta_def (η ζ τ δ₀ : R) (k : ℕ) :
    tetranacciDelta η ζ τ δ₀ k = δ₀ * tetranacciAlpha η ζ τ δ₀ (k + 2) := by
  rfl

/-- Initial value `tetranacciDelta η ζ τ δ₀ 0 = δ₀`. -/
@[simp]
theorem tetranacciDelta_zero (η ζ τ δ₀ : R) : tetranacciDelta η ζ τ δ₀ 0 = δ₀ := by
  simp [tetranacciDelta_def]

/-- Recurrence step `tetranacciDelta η ζ τ δ₀ (k + 1) = δ₀ * tetranacciAlpha η ζ τ δ₀ (k + 3)`. -/
theorem tetranacciDelta_succ (η ζ τ δ₀ : R) (k : ℕ) :
    tetranacciDelta η ζ τ δ₀ (k + 1) = δ₀ * tetranacciAlpha η ζ τ δ₀ (k + 3) := by
  rfl

/-- Linear-term coefficient sequence `γ_k = τ α_{k+1} - δ₀ α_k` in the quartic power-reduction
representation. -/
def tetranacciGamma (η ζ τ δ₀ : R) (k : ℕ) : R :=
  τ * tetranacciAlpha η ζ τ δ₀ (k + 1) - δ₀ * tetranacciAlpha η ζ τ δ₀ k

/-- Definitional formula for `LinearRecurrence.tetranacciGamma`. -/
theorem tetranacciGamma_def (η ζ τ δ₀ : R) (k : ℕ) :
    tetranacciGamma η ζ τ δ₀ k =
      τ * tetranacciAlpha η ζ τ δ₀ (k + 1) - δ₀ * tetranacciAlpha η ζ τ δ₀ k := by
  rfl

/-- Base case `tetranacciGamma η ζ τ δ₀ 0 = 0`. -/
@[simp]
theorem tetranacciGamma_zero (η ζ τ δ₀ : R) : tetranacciGamma η ζ τ δ₀ 0 = 0 := by
  simp [tetranacciGamma_def]

/-- Initial nontrivial value `tetranacciGamma η ζ τ δ₀ 1 = τ`. -/
@[simp]
theorem tetranacciGamma_one (η ζ τ δ₀ : R) : tetranacciGamma η ζ τ δ₀ 1 = τ := by
  simp [tetranacciGamma_def]

/-- Coupled recurrence relation `γ_{k+2} = τ α_{k+3} - δ_k`. -/
theorem tetranacciGamma_add_two (η ζ τ δ₀ : R) (k : ℕ) :
    tetranacciGamma η ζ τ δ₀ (k + 2) =
      τ * tetranacciAlpha η ζ τ δ₀ (k + 3) - tetranacciDelta η ζ τ δ₀ k := by
  rfl

/-- Quadratic-term coefficient sequence `β_k` in the quartic power-reduction representation, with
`β_0 = -1`, `β_1 = 0`, and `β_{k+2} = ζ α_{k+2} - γ_k`. -/
def tetranacciBeta (η ζ τ δ₀ : R) : ℕ → R
  | 0 => -1
  | 1 => 0
  | k + 2 => ζ * tetranacciAlpha η ζ τ δ₀ (k + 2) - tetranacciGamma η ζ τ δ₀ k

/-- Base case `tetranacciBeta η ζ τ δ₀ 0 = -1`. -/
@[simp]
theorem tetranacciBeta_zero (η ζ τ δ₀ : R) : tetranacciBeta η ζ τ δ₀ 0 = -1 := by
  rfl

/-- Base case `tetranacciBeta η ζ τ δ₀ 1 = 0`. -/
@[simp]
theorem tetranacciBeta_one (η ζ τ δ₀ : R) : tetranacciBeta η ζ τ δ₀ 1 = 0 := by
  rfl

/-- Coupled recurrence relation `β_{k+2} = ζ α_{k+2} - γ_k`. -/
theorem tetranacciBeta_add_two (η ζ τ δ₀ : R) (k : ℕ) :
    tetranacciBeta η ζ τ δ₀ (k + 2) =
      ζ * tetranacciAlpha η ζ τ δ₀ (k + 2) - tetranacciGamma η ζ τ δ₀ k := by
  rfl

/-- Initial nontrivial value `tetranacciBeta η ζ τ δ₀ 2 = ζ`. -/
@[simp]
theorem tetranacciBeta_two (η ζ τ δ₀ : R) : tetranacciBeta η ζ τ δ₀ 2 = ζ := by
  simp [tetranacciBeta_add_two]

/-- Coupled step identity `α_{k+2} = η α_{k+1} - β_k` valid for all `k : ℕ`. -/
theorem tetranacciAlpha_add_two_eq (η ζ τ δ₀ : R) (k : ℕ) :
    tetranacciAlpha η ζ τ δ₀ (k + 2) =
      η * tetranacciAlpha η ζ τ δ₀ (k + 1) - tetranacciBeta η ζ τ δ₀ k := by
  rcases k with _ | _ | k
  · simp
  · simp
  · rw [tetranacciAlpha_add_four, tetranacciBeta_add_two, tetranacciGamma_def]
    ring

/-- **Coupled four-sequence tetranacci system** in shifted form for all `n : ℕ`:
`α_{n+4} = η α_{n+3} - β_{n+2}`, `β_{n+3} = ζ α_{n+3} - γ_{n+1}`,
`γ_{n+2} = τ α_{n+3} - δ_n`, and `δ_{n+1} = δ₀ α_{n+3}`. -/
theorem tetranacci_coupled_recurrence (η ζ τ δ₀ : R) (n : ℕ) :
    tetranacciAlpha η ζ τ δ₀ (n + 4) =
        η * tetranacciAlpha η ζ τ δ₀ (n + 3) - tetranacciBeta η ζ τ δ₀ (n + 2) ∧
      tetranacciBeta η ζ τ δ₀ (n + 3) =
        ζ * tetranacciAlpha η ζ τ δ₀ (n + 3) - tetranacciGamma η ζ τ δ₀ (n + 1) ∧
      tetranacciGamma η ζ τ δ₀ (n + 2) =
        τ * tetranacciAlpha η ζ τ δ₀ (n + 3) - tetranacciDelta η ζ τ δ₀ n ∧
      tetranacciDelta η ζ τ δ₀ (n + 1) =
        δ₀ * tetranacciAlpha η ζ τ δ₀ (n + 3) :=
  ⟨tetranacciAlpha_add_two_eq η ζ τ δ₀ (n + 2),
    tetranacciBeta_add_two η ζ τ δ₀ (n + 1),
    tetranacciGamma_add_two η ζ τ δ₀ n,
    tetranacciDelta_succ η ζ τ δ₀ n⟩

/-- **Coupled four-sequence tetranacci system** indexed by `n ≥ 4`: expresses
`(α_n, β_{n-1}, γ_{n-2}, δ_{n-3})` from `(α_{n-1}, β_{n-2}, γ_{n-3}, δ_{n-4})`. -/
theorem tetranacci_coupled_recurrence_of_four_le (η ζ τ δ₀ : R) {n : ℕ} (hn : 4 ≤ n) :
    tetranacciAlpha η ζ τ δ₀ n =
        η * tetranacciAlpha η ζ τ δ₀ (n - 1) - tetranacciBeta η ζ τ δ₀ (n - 2) ∧
      tetranacciBeta η ζ τ δ₀ (n - 1) =
        ζ * tetranacciAlpha η ζ τ δ₀ (n - 1) - tetranacciGamma η ζ τ δ₀ (n - 3) ∧
      tetranacciGamma η ζ τ δ₀ (n - 2) =
        τ * tetranacciAlpha η ζ τ δ₀ (n - 1) - tetranacciDelta η ζ τ δ₀ (n - 4) ∧
      tetranacciDelta η ζ τ δ₀ (n - 3) =
        δ₀ * tetranacciAlpha η ζ τ δ₀ (n - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  simpa only [Nat.add_sub_cancel, show k + 4 - 1 = k + 3 by omega,
    show k + 4 - 2 = k + 2 by omega, show k + 4 - 3 = k + 1 by omega] using
    tetranacci_coupled_recurrence η ζ τ δ₀ k

end Tetranacci

/-! ### 5. Quartic Power Reduction in `R`-Algebras and `4 × 4` Matrices -/

section PowerReduction

variable {R : Type*} [CommRing R]

/-- **Quartic power reduction** in shifted form `n + 4` for any element `T` of an `R`-algebra `A`
satisfying `T ^ 4 - η • T ^ 3 + ζ • T ^ 2 - τ • T + δ₀ • 1 = 0`. -/
theorem pow_add_four_eq_tetranacci_linearComb {A : Type*} [Ring A] [Algebra R A]
    {η ζ τ δ₀ : R} {T : A}
    (hT : T ^ 4 - η • T ^ 3 + ζ • T ^ 2 - τ • T + δ₀ • (1 : A) = 0) (n : ℕ) :
    T ^ (n + 4) =
      tetranacciAlpha η ζ τ δ₀ (n + 3) • T ^ 3 -
        tetranacciBeta η ζ τ δ₀ (n + 2) • T ^ 2 +
        tetranacciGamma η ζ τ δ₀ (n + 1) • T -
        tetranacciDelta η ζ τ δ₀ n • (1 : A) := by
  have hT4 : T ^ 4 = η • T ^ 3 - ζ • T ^ 2 + τ • T - δ₀ • (1 : A) := by
    calc
      T ^ 4 = (T ^ 4 - η • T ^ 3 + ζ • T ^ 2 - τ • T + δ₀ • (1 : A)) +
          (η • T ^ 3 - ζ • T ^ 2 + τ • T - δ₀ • (1 : A)) := by abel
      _ = η • T ^ 3 - ζ • T ^ 2 + τ • T - δ₀ • (1 : A) := by rw [hT, zero_add]
  induction n with
  | zero => simpa using hT4
  | succ n ih =>
    obtain ⟨hα, hβ, hγ, hδ⟩ := tetranacci_coupled_recurrence η ζ τ δ₀ n
    have hstep : T ^ (n + 5) = T ^ (n + 4) * T := pow_succ T (n + 4)
    rw [hstep, ih]
    simp only [sub_mul, add_mul, smul_mul_assoc, one_mul]
    have hp3 : T ^ 3 * T = T ^ 4 := (pow_succ T 3).symm
    have hp2 : T ^ 2 * T = T ^ 3 := (pow_succ T 2).symm
    have hp1 : T * T = T ^ 2 := (sq T).symm
    rw [hp3, hp2, hp1, hT4]
    simp only [smul_sub, smul_add, smul_smul]
    rw [show n + 1 + 3 = n + 4 by omega, show n + 1 + 2 = n + 3 by omega,
      show n + 1 + 1 = n + 2 by omega, hα, hβ, hγ, hδ]
    simp only [sub_smul, mul_comm]
    abel

/-- **Quartic power reduction** for all `N ≥ 4` in any `R`-algebra `A`:
if `T ^ 4 - η • T ^ 3 + ζ • T ^ 2 - τ • T + δ₀ • 1 = 0`, then
`T ^ N = α_{N-1} • T ^ 3 - β_{N-2} • T ^ 2 + γ_{N-3} • T - δ_{N-4} • 1`. -/
theorem pow_eq_tetranacci_linearComb {A : Type*} [Ring A] [Algebra R A]
    {η ζ τ δ₀ : R} {T : A}
    (hT : T ^ 4 - η • T ^ 3 + ζ • T ^ 2 - τ • T + δ₀ • (1 : A) = 0)
    {N : ℕ} (hN : 4 ≤ N) :
    T ^ N =
      tetranacciAlpha η ζ τ δ₀ (N - 1) • T ^ 3 -
        tetranacciBeta η ζ τ δ₀ (N - 2) • T ^ 2 +
        tetranacciGamma η ζ τ δ₀ (N - 3) • T -
        tetranacciDelta η ζ τ δ₀ (N - 4) • (1 : A) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 4 := ⟨N - 4, by omega⟩
  simpa only [Nat.add_sub_cancel, show n + 4 - 1 = n + 3 by omega,
    show n + 4 - 2 = n + 2 by omega, show n + 4 - 3 = n + 1 by omega] using
    pow_add_four_eq_tetranacci_linearComb hT n

/-- **Quartic power reduction** extended to all `N ≥ 1` in any `R`-algebra `A`, guarding the
negative-index boundary cases `N = 1, 2, 3` where natural-number subtraction truncates. -/
theorem pow_eq_tetranacci_linearComb_of_one_le {A : Type*} [Ring A] [Algebra R A]
    {η ζ τ δ₀ : R} {T : A}
    (hT : T ^ 4 - η • T ^ 3 + ζ • T ^ 2 - τ • T + δ₀ • (1 : A) = 0)
    {N : ℕ} (hN : 1 ≤ N) :
    T ^ N =
      tetranacciAlpha η ζ τ δ₀ (N - 1) • T ^ 3 -
        (if 2 ≤ N then tetranacciBeta η ζ τ δ₀ (N - 2) else 0) • T ^ 2 +
        (if N = 1 then (1 : R) else tetranacciGamma η ζ τ δ₀ (N - 3)) • T -
        (if 4 ≤ N then tetranacciDelta η ζ τ δ₀ (N - 4) else 0) • (1 : A) := by
  rcases eq_or_lt_of_le hN with rfl | h2
  · simp
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt h2) with rfl | h3
  · simp
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt h3) with rfl | h4
  · simp
  have hN4 : 4 ≤ N := Nat.succ_le_of_lt h4
  have hN2 : 2 ≤ N := by omega
  have hN1 : N ≠ 1 := by omega
  simp only [hN2, hN1, hN4, ↓reduceIte]
  exact pow_eq_tetranacci_linearComb hT hN4

/-- **Matrix quartic power reduction**: for any `M : Matrix (Fin 4) (Fin 4) R` over a commutative
ring with `2` and `3` invertible, every power `M ^ N` (`N ≥ 4`) reduces to a linear combination of
`M ^ 3`, `M ^ 2`, `M`, and `1` with coefficients given by the coupled tetranacci sequences for
`(M.quarticEta, M.quarticZeta, M.quarticTau, M.quarticDelta0)`. -/
theorem matrix_pow_eq_tetranacci_linearComb [Invertible (2 : R)] [Invertible (3 : R)]
    (M : Matrix (Fin 4) (Fin 4) R) {N : ℕ} (hN : 4 ≤ N) :
    M ^ N =
      tetranacciAlpha M.quarticEta M.quarticZeta M.quarticTau M.quarticDelta0 (N - 1) • M ^ 3 -
        tetranacciBeta M.quarticEta M.quarticZeta M.quarticTau M.quarticDelta0 (N - 2) • M ^ 2 +
        tetranacciGamma M.quarticEta M.quarticZeta M.quarticTau M.quarticDelta0 (N - 3) • M -
        tetranacciDelta M.quarticEta M.quarticZeta M.quarticTau M.quarticDelta0 (N - 4) •
          (1 : Matrix (Fin 4) (Fin 4) R) :=
  pow_eq_tetranacci_linearComb (M.cayleyHamilton_fin_four) hN

/-- **Inverse matrix quartic power reduction**: when `[Invertible M.det]`, every power `(M⁻¹) ^ N`
(`N ≥ 4`) reduces to a linear combination of `M⁻¹ ^ 3`, `M⁻¹ ^ 2`, `M⁻¹`, and `1` using the
dualized Newton invariants `(⅟M.det * τ, ⅟M.det * ζ, ⅟M.det * η, ⅟M.det)`. -/
theorem matrix_inv_pow_eq_tetranacci_linearComb [Invertible (2 : R)] [Invertible (3 : R)]
    (M : Matrix (Fin 4) (Fin 4) R) [Invertible M.det] {N : ℕ} (hN : 4 ≤ N) :
    M⁻¹ ^ N =
      tetranacciAlpha (⅟M.det * M.quarticTau) (⅟M.det * M.quarticZeta)
          (⅟M.det * M.quarticEta) ⅟M.det (N - 1) • M⁻¹ ^ 3 -
        tetranacciBeta (⅟M.det * M.quarticTau) (⅟M.det * M.quarticZeta)
          (⅟M.det * M.quarticEta) ⅟M.det (N - 2) • M⁻¹ ^ 2 +
        tetranacciGamma (⅟M.det * M.quarticTau) (⅟M.det * M.quarticZeta)
          (⅟M.det * M.quarticEta) ⅟M.det (N - 3) • M⁻¹ -
        tetranacciDelta (⅟M.det * M.quarticTau) (⅟M.det * M.quarticZeta)
          (⅟M.det * M.quarticEta) ⅟M.det (N - 4) • (1 : Matrix (Fin 4) (Fin 4) R) :=
  pow_eq_tetranacci_linearComb (M.inv_charpoly_fin_four) hN

/-- Unimodular (`M.det = 1`) specialization of
`LinearRecurrence.matrix_inv_pow_eq_tetranacci_linearComb`. -/
theorem matrix_inv_pow_eq_tetranacci_linearComb_of_det_eq_one [Invertible (2 : R)]
    [Invertible (3 : R)] {M : Matrix (Fin 4) (Fin 4) R} (hdet : M.det = 1)
    {N : ℕ} (hN : 4 ≤ N) :
    M⁻¹ ^ N =
      tetranacciAlpha M.quarticTau M.quarticZeta M.quarticEta 1 (N - 1) • M⁻¹ ^ 3 -
        tetranacciBeta M.quarticTau M.quarticZeta M.quarticEta 1 (N - 2) • M⁻¹ ^ 2 +
        tetranacciGamma M.quarticTau M.quarticZeta M.quarticEta 1 (N - 3) • M⁻¹ -
        tetranacciDelta M.quarticTau M.quarticZeta M.quarticEta 1 (N - 4) •
          (1 : Matrix (Fin 4) (Fin 4) R) := by
  have h := M.inv_charpoly_fin_four_of_det_eq_one hdet
  rw [← one_smul R (1 : Matrix (Fin 4) (Fin 4) R)] at h
  exact pow_eq_tetranacci_linearComb h hN

end PowerReduction

/-! ### 6. Concrete `4 × 4` Rational Witnesses -/

section Witnesses

private lemma trace_fin_four_eq (M : Matrix (Fin 4) (Fin 4) ℚ) :
    M.trace = M 0 0 + M 1 1 + M 2 2 + M 3 3 := by
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_four, add_assoc]

private lemma det_fin_four_eq (A : Matrix (Fin 4) (Fin 4) ℚ) :
    A.det =
      A 0 0 * (A 1 1 * A 2 2 * A 3 3 - A 1 1 * A 2 3 * A 3 2
        - A 1 2 * A 2 1 * A 3 3 + A 1 2 * A 2 3 * A 3 1
        + A 1 3 * A 2 1 * A 3 2 - A 1 3 * A 2 2 * A 3 1) -
      A 0 1 * (A 1 0 * A 2 2 * A 3 3 - A 1 0 * A 2 3 * A 3 2
        - A 1 2 * A 2 0 * A 3 3 + A 1 2 * A 2 3 * A 3 0
        + A 1 3 * A 2 0 * A 3 2 - A 1 3 * A 2 2 * A 3 0) +
      A 0 2 * (A 1 0 * A 2 1 * A 3 3 - A 1 0 * A 2 3 * A 3 1
        - A 1 1 * A 2 0 * A 3 3 + A 1 1 * A 2 3 * A 3 0
        + A 1 3 * A 2 0 * A 3 1 - A 1 3 * A 2 1 * A 3 0) -
      A 0 3 * (A 1 0 * A 2 1 * A 3 2 - A 1 0 * A 2 2 * A 3 1
        - A 1 1 * A 2 0 * A 3 2 + A 1 1 * A 2 2 * A 3 0
        + A 1 2 * A 2 0 * A 3 1 - A 1 2 * A 2 1 * A 3 0) := by
  have hs2 : Fin.succ (2 : Fin 3) = (3 : Fin 4) := rfl
  have hsa10 : (1 : Fin 4).succAbove 0 = 0 := rfl
  have hsa11 : (1 : Fin 4).succAbove 1 = 2 := rfl
  have hsa12 : (1 : Fin 4).succAbove 2 = 3 := rfl
  have hsa20 : (2 : Fin 4).succAbove 0 = 0 := rfl
  have hsa21 : (2 : Fin 4).succAbove 1 = 1 := rfl
  have hsa22 : (2 : Fin 4).succAbove 2 = 3 := rfl
  have hsa30 : (3 : Fin 4).succAbove 0 = 0 := rfl
  have hsa31 : (3 : Fin 4).succAbove 1 = 1 := rfl
  have hsa32 : (3 : Fin 4).succAbove 2 = 2 := rfl
  have hp3 : (-1 : ℚ) ^ ((3 : Fin 4) : ℕ) = -1 := by norm_num
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.succAbove_zero,
    pow_zero, one_mul]
  rw [hs2, hsa10, hsa11, hsa12, hsa20, hsa21, hsa22, hsa30, hsa31, hsa32, hp3]
  ring

private lemma trace_pow_two_fin_four (M : Matrix (Fin 4) (Fin 4) ℚ) :
    (M ^ 2).trace = ∑ i : Fin 4, ∑ j : Fin 4, M i j * M j i := by
  rw [Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, sq, Matrix.mul_apply]

private lemma trace_pow_three_fin_four (M : Matrix (Fin 4) (Fin 4) ℚ) :
    (M ^ 3).trace = ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, M i j * M j k * M k i := by
  rw [Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, pow_succ', sq, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Non-diagonal, non-triangular, non-symmetric unimodular (`det = 1`) `4 × 4` witness over `ℚ`
with characteristic polynomial `X ^ 4 - 3 X ^ 3 + 3 X ^ 2 - X + 1`, verifying the Newton
characteristic polynomial, inverse trace identity `M⁻¹.trace = M.quarticTau = 1`, inverse
Cayley–Hamilton equation, and fifth-power tetranacci reduction at `N = 5`. -/
theorem quarticPowerReduction_fin_four_witness :
    ∃ M : Matrix (Fin 4) (Fin 4) ℚ,
      M ≠ Mᵀ ∧ M.det = 1 ∧
      M.quarticEta = 3 ∧ M.quarticZeta = 3 ∧ M.quarticTau = 1 ∧ M.quarticDelta0 = 1 ∧
      M.charpoly = X ^ 4 - C 3 * X ^ 3 + C 3 * X ^ 2 - X + 1 ∧
      M⁻¹.trace = 1 ∧
      M⁻¹ ^ 4 - M⁻¹ ^ 3 + (3 : ℚ) • M⁻¹ ^ 2 - (3 : ℚ) • M⁻¹ + 1 = 0 ∧
      M ^ 5 = (6 : ℚ) • M ^ 3 - (8 : ℚ) • M ^ 2 + (2 : ℚ) • M - (3 : ℚ) • 1 := by
  let M : Matrix (Fin 4) (Fin 4) ℚ :=
    Matrix.of fun i j ↦
      match i, j with
      | 0, 1 => 1
      | 1, 1 => 1 | 1, 2 => 1
      | 2, 2 => 1 | 2, 3 => 1
      | 3, 0 => -1 | 3, 3 => 1
      | _, _ => 0
  have hnsymm : M ≠ Mᵀ := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    norm_num [M] at h01
  have htr1 : M.trace = 3 := by rw [trace_fin_four_eq]; norm_num [M]
  have htr2 : (M ^ 2).trace = 3 := by
    rw [trace_pow_two_fin_four, Fin.sum_univ_four]
    simp only [Fin.sum_univ_four]
    norm_num [M]
  have htr3 : (M ^ 3).trace = 3 := by
    rw [trace_pow_three_fin_four, Fin.sum_univ_four]
    simp only [Fin.sum_univ_four]
    norm_num [M]
  have hdet : M.det = 1 := by rw [det_fin_four_eq]; norm_num [M]
  have hη : M.quarticEta = 3 := by rw [Matrix.quarticEta_def, htr1]
  have hζ : M.quarticZeta = 3 := by rw [Matrix.quarticZeta_def, htr1, htr2]; norm_num
  have hτ : M.quarticTau = 1 := by rw [Matrix.quarticTau_def, htr1, htr2, htr3]; norm_num
  have hδ : M.quarticDelta0 = 1 := by rw [Matrix.quarticDelta0_def, hdet]
  have hcp : M.charpoly = X ^ 4 - C 3 * X ^ 3 + C 3 * X ^ 2 - X + 1 := by
    rw [Matrix.charpoly_fin_four_eq_newton, hη, hζ, hτ, hδ]
    simp
  have htr_inv : M⁻¹.trace = 1 := by
    rw [Matrix.trace_inv_eq_quarticTau_of_det_eq_one hdet, hτ]
  have hinv_ch : M⁻¹ ^ 4 - M⁻¹ ^ 3 + (3 : ℚ) • M⁻¹ ^ 2 - (3 : ℚ) • M⁻¹ + 1 = 0 := by
    have h := M.inv_charpoly_fin_four_of_det_eq_one hdet
    rw [hη, hζ, hτ, one_smul] at h
    exact h
  have hpow5 : M ^ 5 = (6 : ℚ) • M ^ 3 - (8 : ℚ) • M ^ 2 + (2 : ℚ) • M - (3 : ℚ) • 1 := by
    have h := matrix_pow_eq_tetranacci_linearComb M (N := 5) (by norm_num)
    rw [hη, hζ, hτ, hδ] at h
    have hα4 : tetranacciAlpha (3 : ℚ) 3 1 1 4 = 6 := by
      rw [tetranacciAlpha_add_four]; simp; norm_num
    have hβ3 : tetranacciBeta (3 : ℚ) 3 1 1 3 = 8 := by
      rw [tetranacciBeta_add_two, tetranacciGamma_one]; simp; norm_num
    have hγ2 : tetranacciGamma (3 : ℚ) 3 1 1 2 = 2 := by
      rw [tetranacciGamma_add_two, tetranacciDelta_zero]; simp; norm_num
    have hδ1 : tetranacciDelta (3 : ℚ) 3 1 1 1 = 3 := by
      rw [tetranacciDelta_succ]; simp
    simpa [hα4, hβ3, hγ2, hδ1] using h
  exact ⟨M, hnsymm, hdet, hη, hζ, hτ, hδ, hcp, htr_inv, hinv_ch, hpow5⟩

/-- Non-diagonal, non-symmetric `4 × 4` witness over `ℚ` with non-unit determinant `M.det = 3`,
verifying `M.quarticEta = 5`, `M.quarticZeta = 9`, `M.quarticTau = 7`, `M.quarticDelta0 = 3`,
`M⁻¹.trace = 7 / 3`, the general inverse Cayley–Hamilton identity, and `N = 5` power
reduction. -/
theorem quarticPowerReduction_non_symm_det_ne_one_witness :
    ∃ M : Matrix (Fin 4) (Fin 4) ℚ,
      M ≠ Mᵀ ∧ M.det = 3 ∧
      M.quarticEta = 5 ∧ M.quarticZeta = 9 ∧ M.quarticTau = 7 ∧ M.quarticDelta0 = 3 ∧
      M⁻¹.trace = 7 / 3 ∧
      M⁻¹ ^ 4 - (7 / 3 : ℚ) • M⁻¹ ^ 3 + (3 : ℚ) • M⁻¹ ^ 2 - (5 / 3 : ℚ) • M⁻¹ +
          (1 / 3 : ℚ) • 1 = 0 ∧
      M ^ 5 = (16 : ℚ) • M ^ 3 - (38 : ℚ) • M ^ 2 + (32 : ℚ) • M - (15 : ℚ) • 1 := by
  let M : Matrix (Fin 4) (Fin 4) ℚ :=
    Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => 2 | 0, 1 => 1
      | 1, 1 => 1 | 1, 2 => 1
      | 2, 2 => 1 | 2, 3 => 1
      | 3, 0 => -1 | 3, 3 => 1
      | _, _ => 0
  have hnsymm : M ≠ Mᵀ := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    norm_num [M] at h01
  have htr1 : M.trace = 5 := by rw [trace_fin_four_eq]; norm_num [M]
  have htr2 : (M ^ 2).trace = 7 := by
    rw [trace_pow_two_fin_four, Fin.sum_univ_four]
    simp only [Fin.sum_univ_four]
    norm_num [M]
  have htr3 : (M ^ 3).trace = 11 := by
    rw [trace_pow_three_fin_four, Fin.sum_univ_four]
    simp only [Fin.sum_univ_four]
    norm_num [M]
  have hdet : M.det = 3 := by rw [det_fin_four_eq]; norm_num [M]
  have hη : M.quarticEta = 5 := by rw [Matrix.quarticEta_def, htr1]
  have hζ : M.quarticZeta = 9 := by rw [Matrix.quarticZeta_def, htr1, htr2]; norm_num
  have hτ : M.quarticTau = 7 := by rw [Matrix.quarticTau_def, htr1, htr2, htr3]; norm_num
  have hδ : M.quarticDelta0 = 3 := by rw [Matrix.quarticDelta0_def, hdet]
  have : Invertible M.det := invertibleOfNonzero (by rw [hdet]; norm_num)
  have hinv_det : ⅟M.det = (1 / 3 : ℚ) := by
    rw [invOf_eq_inv, hdet]
    norm_num
  have htr_inv : M⁻¹.trace = 7 / 3 := by
    rw [Matrix.trace_inv_eq_invOf_det_mul_quarticTau, hinv_det, hτ]
    norm_num
  have hinv_ch :
      M⁻¹ ^ 4 - (7 / 3 : ℚ) • M⁻¹ ^ 3 + (3 : ℚ) • M⁻¹ ^ 2 - (5 / 3 : ℚ) • M⁻¹ +
        (1 / 3 : ℚ) • 1 = 0 := by
    have h := M.inv_charpoly_fin_four
    rw [hη, hζ, hτ, hinv_det] at h
    norm_num only at h
    exact h
  have hpow5 :
      M ^ 5 = (16 : ℚ) • M ^ 3 - (38 : ℚ) • M ^ 2 + (32 : ℚ) • M - (15 : ℚ) • 1 := by
    have h := matrix_pow_eq_tetranacci_linearComb M (N := 5) (by norm_num)
    rw [hη, hζ, hτ, hδ] at h
    have hα4 : tetranacciAlpha (5 : ℚ) 9 7 3 4 = 16 := by
      rw [tetranacciAlpha_add_four]; simp; norm_num
    have hβ3 : tetranacciBeta (5 : ℚ) 9 7 3 3 = 38 := by
      rw [tetranacciBeta_add_two, tetranacciGamma_one]; simp; norm_num
    have hγ2 : tetranacciGamma (5 : ℚ) 9 7 3 2 = 32 := by
      rw [tetranacciGamma_add_two, tetranacciDelta_zero]; simp; norm_num
    have hδ1 : tetranacciDelta (5 : ℚ) 9 7 3 1 = 15 := by
      rw [tetranacciDelta_succ]; simp; norm_num
    simpa [hα4, hβ3, hγ2, hδ1] using h
  exact ⟨M, hnsymm, hdet, hη, hζ, hτ, hδ, htr_inv, hinv_ch, hpow5⟩

/-- Non-diagonal, non-symmetric `4 × 4` witness over `ℚ` with vanishing odd power traces
`M.trace = 0` and `(M ^ 3).trace = 0`, verifying `M.quarticEta = 0`, `M.quarticTau = 0`,
biquadratic characteristic polynomial `X ^ 4 + 3 X ^ 2 + 2`, and spectral distinctness
`((M ^ 2).trace) ^ 2 ≠ 16 * M.det` (`36 ≠ 32`) implying `M.charpoly.Separable`. -/
theorem quarticPowerReduction_even_charpoly_witness :
    ∃ M : Matrix (Fin 4) (Fin 4) ℚ,
      M ≠ Mᵀ ∧ M.trace = 0 ∧ (M ^ 3).trace = 0 ∧
      (M ^ 2).trace = -6 ∧ M.det = 2 ∧
      M.quarticEta = 0 ∧ M.quarticTau = 0 ∧
      M.charpoly = X ^ 4 + C 3 * X ^ 2 + C 2 ∧
      ((M ^ 2).trace) ^ 2 ≠ 16 * M.det ∧ M.charpoly.Separable := by
  let M : Matrix (Fin 4) (Fin 4) ℚ :=
    Matrix.of fun i j ↦
      match i, j with
      | 0, 1 => 1
      | 1, 0 => -1 | 1, 2 => 1
      | 2, 3 => 1
      | 3, 2 => -2
      | _, _ => 0
  have hnsymm : M ≠ Mᵀ := by
    intro h
    have h12 := congrFun (congrFun h 1) 2
    norm_num [M] at h12
  have htr1 : M.trace = 0 := by rw [trace_fin_four_eq]; norm_num [M]
  have htr2 : (M ^ 2).trace = -6 := by
    rw [trace_pow_two_fin_four, Fin.sum_univ_four]
    simp only [Fin.sum_univ_four]
    norm_num [M]
  have htr3 : (M ^ 3).trace = 0 := by
    rw [trace_pow_three_fin_four, Fin.sum_univ_four]
    simp only [Fin.sum_univ_four]
    norm_num [M]
  have hdet : M.det = 2 := by rw [det_fin_four_eq]; norm_num [M]
  obtain ⟨hη, hτ⟩ := (Matrix.even_charpoly_fin_four_iff M).mp ⟨htr1, htr3⟩
  have hcp : M.charpoly = X ^ 4 + C 3 * X ^ 2 + C 2 := by
    rw [Matrix.charpoly_fin_four_of_trace_eq_zero htr1 htr3, htr2, hdet]
    have hinv2 : ⅟(2 : ℚ) * (-6 : ℚ) = -3 := by norm_num
    rw [hinv2, C_neg, neg_mul, sub_neg_eq_add]
  have hdisc : ((M ^ 2).trace) ^ 2 ≠ 16 * M.det := by
    rw [htr2, hdet]
    norm_num
  have hsep : M.charpoly.Separable :=
    (Matrix.separable_charpoly_fin_four_iff_of_trace_eq_zero htr1 htr3).mpr
      ⟨by rw [hdet]; norm_num, hdisc⟩
  exact ⟨M, hnsymm, htr1, htr3, htr2, hdet, hη, hτ, hcp, hdisc, hsep⟩

end Witnesses

end LinearRecurrence
