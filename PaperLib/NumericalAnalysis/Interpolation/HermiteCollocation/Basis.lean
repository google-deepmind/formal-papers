module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.RingTheory.Polynomial.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Septic Hermite Basis Polynomials on `[0, 1]` and `[a, b]`

Reusable degree-$7$ (septic) two-point Hermite finite-element / collocation basis polynomials on
the reference interval `[0, 1]` and scaled element intervals `[a, a + h]`, together with closed-form
first and second derivative polynomials, all $64$ Hermite Kronecker-delta conditions through order
$3$, Hermite coordinate unisolvency and `Polynomial.degreeLE ℝ 7` basis equivalence, element
pullback differentiation rules, and strict `(0, 1)` interior partition bounds.

## Main definitions

* `PaperLib.NumericalAnalysis.HermiteCollocation.septicScalePow`,
  `PaperLib.NumericalAnalysis.HermiteCollocation.septicRefBasis`,
  `PaperLib.NumericalAnalysis.HermiteCollocation.septicBasis`,
  `PaperLib.NumericalAnalysis.HermiteCollocation.septicRefBasisDeriv`,
  `PaperLib.NumericalAnalysis.HermiteCollocation.septicBasisDeriv`,
  `PaperLib.NumericalAnalysis.HermiteCollocation.septicRefBasisSecondDeriv`,
  `PaperLib.NumericalAnalysis.HermiteCollocation.septicBasisSecondDeriv`: scaling powers
  `![0, 1, 2, 3, 3, 2, 0, 1]`, reference degree-$7$ Hermite polynomials on `[0, 1]`,
  `h`-scaled basis polynomials, and explicit closed-form first and second derivative polynomials.
* `PaperLib.NumericalAnalysis.HermiteCollocation.septicRefHermiteCoords`,
  `PaperLib.NumericalAnalysis.HermiteCollocation.septicRefHermiteCoordsLM`,
  `PaperLib.NumericalAnalysis.HermiteCollocation.septicRefHermiteEquiv`: endpoint Hermite
  coordinate functional on `ℝ[X]` and linear equivalence between `Polynomial.degreeLE ℝ 7` and
  `Fin 8 → ℝ`.

## Main results

* `PaperLib.NumericalAnalysis.HermiteCollocation.derivative_septicBasis`,
  `PaperLib.NumericalAnalysis.HermiteCollocation.derivative_septicBasisDeriv`,
  `PaperLib.NumericalAnalysis.HermiteCollocation.septicBasisSecondDeriv_eq_iterate`: exact
  polynomial derivative identities.
* `PaperLib.NumericalAnalysis.HermiteCollocation.coeff_seven_septicRefBasis`,
  `PaperLib.NumericalAnalysis.HermiteCollocation.natDegree_septicRefBasis`,
  `PaperLib.NumericalAnalysis.HermiteCollocation.natDegree_septicBasis_le`,
  `PaperLib.NumericalAnalysis.HermiteCollocation.septicRefBasis_zero_add_six`,
  `PaperLib.NumericalAnalysis.HermiteCollocation.septicBasis_zero_add_six`: degree bounds and
  partition of unity.
* `PaperLib.NumericalAnalysis.HermiteCollocation.septicRefBasis_eval_zero`,
  `PaperLib.NumericalAnalysis.HermiteCollocation.septicRefBasis_deriv_eval_zero`,
  `PaperLib.NumericalAnalysis.HermiteCollocation.septicRefBasis_deriv2_eval_zero`,
  `PaperLib.NumericalAnalysis.HermiteCollocation.septicRefBasis_deriv3_eval_zero`,
  `PaperLib.NumericalAnalysis.HermiteCollocation.septicRefBasis_eval_one`,
  `PaperLib.NumericalAnalysis.HermiteCollocation.septicRefBasis_deriv_eval_one`,
  `PaperLib.NumericalAnalysis.HermiteCollocation.septicRefBasis_deriv2_eval_one`,
  `PaperLib.NumericalAnalysis.HermiteCollocation.septicRefBasis_deriv3_eval_one`,
  `PaperLib.NumericalAnalysis.HermiteCollocation.septicBasis_eval_zero`,
  `PaperLib.NumericalAnalysis.HermiteCollocation.septicBasis_deriv_eval_zero`,
  `PaperLib.NumericalAnalysis.HermiteCollocation.septicBasis_eval_one`,
  `PaperLib.NumericalAnalysis.HermiteCollocation.septicBasis_deriv_eval_one`: all $64$ reference
  and scaled endpoint Hermite Kronecker-delta relations.
* `PaperLib.NumericalAnalysis.HermiteCollocation.sum_septicRefHermiteCoords_smul_septicRefBasis`,
  `PaperLib.NumericalAnalysis.HermiteCollocation.linearIndependent_septicRefBasis`,
  `PaperLib.NumericalAnalysis.HermiteCollocation.linearIndependent_septicBasis`,
  `PaperLib.NumericalAnalysis.HermiteCollocation.span_septicRefBasis_eq_degreeLE`,
  `PaperLib.NumericalAnalysis.HermiteCollocation.span_septicBasis_eq_degreeLE`: polynomial
  reproduction (`natDegree ≤ 7`), linear independence, and span characterization.
* Local pullback differentiation identities on element intervals:
  `PaperLib.NumericalAnalysis.HermiteCollocation.hasDerivAt_sum_septicBasis_pullback`,
  `PaperLib.NumericalAnalysis.HermiteCollocation.sq_mul_deriv_deriv_sum_septicBasis_pullback`, and
  `PaperLib.NumericalAnalysis.HermiteCollocation.sq_mul_iteratedDeriv_two_sum_septicBasis_pullback`
  for first- and second-order element pullback derivatives.
* `PaperLib.NumericalAnalysis.HermiteCollocation.septicRefBasis_six_pos_of_mem_Ioo`,
  `PaperLib.NumericalAnalysis.HermiteCollocation.septicRefBasis_six_lt_one_of_mem_Ioo`,
  `PaperLib.NumericalAnalysis.HermiteCollocation.septicRefBasis_zero_pos_of_mem_Ioo`,
  `PaperLib.NumericalAnalysis.HermiteCollocation.septicRefBasis_zero_lt_one_of_mem_Ioo`: strict
  `(0, 1)` interior positivity and unit-interval bounds.

## References

* Garrett Birkhoff, Martin H. Schultz, and Richard S. Varga, *Piecewise Hermite interpolation in
  one and two variables with applications to partial differential equations*, Numer. Math. **11**
  (1968), `doi:10.1007/bf02161845`.
* Jim Douglas and Todd Dupont, *Collocation Methods for Parabolic Equations in a Single Space
  Variable*, Lecture Notes in Mathematics **385**, Springer, 1974, `doi:10.1007/bfb0057337`.
* Carl de Boor, *A Practical Guide to Splines*, Applied Mathematical Sciences **27**, Springer,
  1978, `doi:10.1007/978-1-4612-6333-3`.
* Selçuk Kutluay, Nuri Murat Yağmurlu, Ali Sercan Karakaş, *A Robust Septic Hermite Collocation
  technique for Dirichlet Boundary Condition Heat Conduction Equation*, arXiv:2312.05042 (2023)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Polynomial
open scoped Polynomial

namespace PaperLib.NumericalAnalysis.HermiteCollocation

/-! ### Reference Scaling Exponents, Basis Polynomials, and Explicit Derivatives -/

/-- Derivative-order scaling powers `![0, 1, 2, 3, 3, 2, 0, 1]` for the eight septic Hermite
degrees of freedom `(u(a), u'(a), u''(a), u'''(a), u'''(b), u''(b), u(b), u'(b))`. -/
def septicScalePow : Fin 8 → ℕ := ![0, 1, 2, 3, 3, 2, 0, 1]

theorem septicScalePow_def : septicScalePow = ![0, 1, 2, 3, 3, 2, 0, 1] := by rfl

@[simp, grind =] theorem septicScalePow_zero : septicScalePow 0 = 0 := by rfl

@[simp, grind =] theorem septicScalePow_one : septicScalePow 1 = 1 := by rfl

@[simp, grind =] theorem septicScalePow_two : septicScalePow 2 = 2 := by rfl

@[simp, grind =] theorem septicScalePow_three : septicScalePow 3 = 3 := by rfl

@[simp, grind =] theorem septicScalePow_four : septicScalePow 4 = 3 := by rfl

@[simp, grind =] theorem septicScalePow_five : septicScalePow 5 = 2 := by rfl

@[simp, grind =] theorem septicScalePow_six : septicScalePow 6 = 0 := by rfl

@[simp, grind =] theorem septicScalePow_seven : septicScalePow 7 = 1 := by rfl

/-- The eight reference degree-$7$ Hermite interpolation basis polynomials on `[0, 1]`
corresponding to `(p(0), p'(0), p''(0), p'''(0), p'''(1), p''(1), p(1), p'(1))`. -/
def septicRefBasis (m : Fin 8) : ℝ[X] :=
  match m with
  | ⟨0, _⟩ => 1 - 35 * X ^ 4 + 84 * X ^ 5 - 70 * X ^ 6 + 20 * X ^ 7
  | ⟨1, _⟩ => X - 20 * X ^ 4 + 45 * X ^ 5 - 36 * X ^ 6 + 10 * X ^ 7
  | ⟨2, _⟩ => C (1 / 2) * X ^ 2 - 5 * X ^ 4 + 10 * X ^ 5 - C (15 / 2) * X ^ 6 + 2 * X ^ 7
  | ⟨3, _⟩ => C (1 / 6) * X ^ 3 - C (2 / 3) * X ^ 4 + X ^ 5 - C (2 / 3) * X ^ 6 +
      C (1 / 6) * X ^ 7
  | ⟨4, _⟩ => C (-1 / 6) * X ^ 4 + C (1 / 2) * X ^ 5 - C (1 / 2) * X ^ 6 + C (1 / 6) * X ^ 7
  | ⟨5, _⟩ => C (5 / 2) * X ^ 4 - 7 * X ^ 5 + C (13 / 2) * X ^ 6 - 2 * X ^ 7
  | ⟨6, _⟩ => 35 * X ^ 4 - 84 * X ^ 5 + 70 * X ^ 6 - 20 * X ^ 7
  | ⟨7, _⟩ => -15 * X ^ 4 + 39 * X ^ 5 - 34 * X ^ 6 + 10 * X ^ 7

theorem septicRefBasis_def (m : Fin 8) :
    septicRefBasis m =
      match m with
      | ⟨0, _⟩ => 1 - 35 * X ^ 4 + 84 * X ^ 5 - 70 * X ^ 6 + 20 * X ^ 7
      | ⟨1, _⟩ => X - 20 * X ^ 4 + 45 * X ^ 5 - 36 * X ^ 6 + 10 * X ^ 7
      | ⟨2, _⟩ => C (1 / 2) * X ^ 2 - 5 * X ^ 4 + 10 * X ^ 5 - C (15 / 2) * X ^ 6 + 2 * X ^ 7
      | ⟨3, _⟩ => C (1 / 6) * X ^ 3 - C (2 / 3) * X ^ 4 + X ^ 5 - C (2 / 3) * X ^ 6 +
          C (1 / 6) * X ^ 7
      | ⟨4, _⟩ => C (-1 / 6) * X ^ 4 + C (1 / 2) * X ^ 5 - C (1 / 2) * X ^ 6 + C (1 / 6) * X ^ 7
      | ⟨5, _⟩ => C (5 / 2) * X ^ 4 - 7 * X ^ 5 + C (13 / 2) * X ^ 6 - 2 * X ^ 7
      | ⟨6, _⟩ => 35 * X ^ 4 - 84 * X ^ 5 + 70 * X ^ 6 - 20 * X ^ 7
      | ⟨7, _⟩ => -15 * X ^ 4 + 39 * X ^ 5 - 34 * X ^ 6 + 10 * X ^ 7 := by rfl

theorem septicRefBasis_zero :
    septicRefBasis 0 = 1 - 35 * X ^ 4 + 84 * X ^ 5 - 70 * X ^ 6 + 20 * X ^ 7 := by rfl

theorem septicRefBasis_one :
    septicRefBasis 1 = X - 20 * X ^ 4 + 45 * X ^ 5 - 36 * X ^ 6 + 10 * X ^ 7 := by rfl

theorem septicRefBasis_two :
    septicRefBasis 2 = C (1 / 2) * X ^ 2 - 5 * X ^ 4 + 10 * X ^ 5 - C (15 / 2) * X ^ 6 +
      2 * X ^ 7 := by rfl

theorem septicRefBasis_three :
    septicRefBasis 3 = C (1 / 6) * X ^ 3 - C (2 / 3) * X ^ 4 + X ^ 5 - C (2 / 3) * X ^ 6 +
      C (1 / 6) * X ^ 7 := by rfl

theorem septicRefBasis_four :
    septicRefBasis 4 = C (-1 / 6) * X ^ 4 + C (1 / 2) * X ^ 5 - C (1 / 2) * X ^ 6 +
      C (1 / 6) * X ^ 7 := by rfl

theorem septicRefBasis_five :
    septicRefBasis 5 = C (5 / 2) * X ^ 4 - 7 * X ^ 5 + C (13 / 2) * X ^ 6 - 2 * X ^ 7 := by rfl

theorem septicRefBasis_six :
    septicRefBasis 6 = 35 * X ^ 4 - 84 * X ^ 5 + 70 * X ^ 6 - 20 * X ^ 7 := by rfl

theorem septicRefBasis_seven :
    septicRefBasis 7 = -15 * X ^ 4 + 39 * X ^ 5 - 34 * X ^ 6 + 10 * X ^ 7 := by rfl

/-- The $h$-scaled septic Hermite basis polynomials `C (h ^ septicScalePow m) * septicRefBasis m`
on an interval of step size `h`. -/
def septicBasis (h : ℝ) (m : Fin 8) : ℝ[X] :=
  C (h ^ septicScalePow m) * septicRefBasis m

theorem septicBasis_def (h : ℝ) (m : Fin 8) :
    septicBasis h m = C (h ^ septicScalePow m) * septicRefBasis m := by rfl

@[simp]
theorem septicBasis_one_left (m : Fin 8) : septicBasis 1 m = septicRefBasis m := by
  simp [septicBasis]

/-- Explicit closed-form first derivatives `A_1..A_8` of `septicRefBasis`. -/
def septicRefBasisDeriv (m : Fin 8) : ℝ[X] :=
  match m with
  | ⟨0, _⟩ => -140 * X ^ 3 + 420 * X ^ 4 - 420 * X ^ 5 + 140 * X ^ 6
  | ⟨1, _⟩ => 1 - 80 * X ^ 3 + 225 * X ^ 4 - 216 * X ^ 5 + 70 * X ^ 6
  | ⟨2, _⟩ => X - 20 * X ^ 3 + 50 * X ^ 4 - 45 * X ^ 5 + 14 * X ^ 6
  | ⟨3, _⟩ => C (1 / 2) * X ^ 2 - C (8 / 3) * X ^ 3 + 5 * X ^ 4 - 4 * X ^ 5 + C (7 / 6) * X ^ 6
  | ⟨4, _⟩ => C (-2 / 3) * X ^ 3 + C (5 / 2) * X ^ 4 - 3 * X ^ 5 + C (7 / 6) * X ^ 6
  | ⟨5, _⟩ => 10 * X ^ 3 - 35 * X ^ 4 + 39 * X ^ 5 - 14 * X ^ 6
  | ⟨6, _⟩ => 140 * X ^ 3 - 420 * X ^ 4 + 420 * X ^ 5 - 140 * X ^ 6
  | ⟨7, _⟩ => -60 * X ^ 3 + 195 * X ^ 4 - 204 * X ^ 5 + 70 * X ^ 6

theorem septicRefBasisDeriv_def (m : Fin 8) :
    septicRefBasisDeriv m =
      match m with
      | ⟨0, _⟩ => -140 * X ^ 3 + 420 * X ^ 4 - 420 * X ^ 5 + 140 * X ^ 6
      | ⟨1, _⟩ => 1 - 80 * X ^ 3 + 225 * X ^ 4 - 216 * X ^ 5 + 70 * X ^ 6
      | ⟨2, _⟩ => X - 20 * X ^ 3 + 50 * X ^ 4 - 45 * X ^ 5 + 14 * X ^ 6
      | ⟨3, _⟩ => C (1 / 2) * X ^ 2 - C (8 / 3) * X ^ 3 + 5 * X ^ 4 - 4 * X ^ 5 +
          C (7 / 6) * X ^ 6
      | ⟨4, _⟩ => C (-2 / 3) * X ^ 3 + C (5 / 2) * X ^ 4 - 3 * X ^ 5 + C (7 / 6) * X ^ 6
      | ⟨5, _⟩ => 10 * X ^ 3 - 35 * X ^ 4 + 39 * X ^ 5 - 14 * X ^ 6
      | ⟨6, _⟩ => 140 * X ^ 3 - 420 * X ^ 4 + 420 * X ^ 5 - 140 * X ^ 6
      | ⟨7, _⟩ => -60 * X ^ 3 + 195 * X ^ 4 - 204 * X ^ 5 + 70 * X ^ 6 := by rfl

/-- Explicit closed-form first derivatives of the $h$-scaled septic Hermite basis polynomials. -/
def septicBasisDeriv (h : ℝ) (m : Fin 8) : ℝ[X] :=
  C (h ^ septicScalePow m) * septicRefBasisDeriv m

theorem septicBasisDeriv_def (h : ℝ) (m : Fin 8) :
    septicBasisDeriv h m = C (h ^ septicScalePow m) * septicRefBasisDeriv m := by rfl

@[simp]
theorem septicBasisDeriv_one_left (m : Fin 8) :
    septicBasisDeriv 1 m = septicRefBasisDeriv m := by
  simp [septicBasisDeriv]

/-- Explicit closed-form second derivatives `B_1..B_8` of `septicRefBasis`, where `B_2` carries
`- 1080 * X ^ 4`. -/
def septicRefBasisSecondDeriv (m : Fin 8) : ℝ[X] :=
  match m with
  | ⟨0, _⟩ => -420 * X ^ 2 + 1680 * X ^ 3 - 2100 * X ^ 4 + 840 * X ^ 5
  | ⟨1, _⟩ => -240 * X ^ 2 + 900 * X ^ 3 - 1080 * X ^ 4 + 420 * X ^ 5
  | ⟨2, _⟩ => 1 - 60 * X ^ 2 + 200 * X ^ 3 - 225 * X ^ 4 + 84 * X ^ 5
  | ⟨3, _⟩ => X - 8 * X ^ 2 + 20 * X ^ 3 - 20 * X ^ 4 + 7 * X ^ 5
  | ⟨4, _⟩ => -2 * X ^ 2 + 10 * X ^ 3 - 15 * X ^ 4 + 7 * X ^ 5
  | ⟨5, _⟩ => 30 * X ^ 2 - 140 * X ^ 3 + 195 * X ^ 4 - 84 * X ^ 5
  | ⟨6, _⟩ => 420 * X ^ 2 - 1680 * X ^ 3 + 2100 * X ^ 4 - 840 * X ^ 5
  | ⟨7, _⟩ => -180 * X ^ 2 + 780 * X ^ 3 - 1020 * X ^ 4 + 420 * X ^ 5

theorem septicRefBasisSecondDeriv_def (m : Fin 8) :
    septicRefBasisSecondDeriv m =
      match m with
      | ⟨0, _⟩ => -420 * X ^ 2 + 1680 * X ^ 3 - 2100 * X ^ 4 + 840 * X ^ 5
      | ⟨1, _⟩ => -240 * X ^ 2 + 900 * X ^ 3 - 1080 * X ^ 4 + 420 * X ^ 5
      | ⟨2, _⟩ => 1 - 60 * X ^ 2 + 200 * X ^ 3 - 225 * X ^ 4 + 84 * X ^ 5
      | ⟨3, _⟩ => X - 8 * X ^ 2 + 20 * X ^ 3 - 20 * X ^ 4 + 7 * X ^ 5
      | ⟨4, _⟩ => -2 * X ^ 2 + 10 * X ^ 3 - 15 * X ^ 4 + 7 * X ^ 5
      | ⟨5, _⟩ => 30 * X ^ 2 - 140 * X ^ 3 + 195 * X ^ 4 - 84 * X ^ 5
      | ⟨6, _⟩ => 420 * X ^ 2 - 1680 * X ^ 3 + 2100 * X ^ 4 - 840 * X ^ 5
      | ⟨7, _⟩ => -180 * X ^ 2 + 780 * X ^ 3 - 1020 * X ^ 4 + 420 * X ^ 5 := by rfl

/-- Explicit closed-form second derivatives of the $h$-scaled septic Hermite basis polynomials. -/
def septicBasisSecondDeriv (h : ℝ) (m : Fin 8) : ℝ[X] :=
  C (h ^ septicScalePow m) * septicRefBasisSecondDeriv m

theorem septicBasisSecondDeriv_def (h : ℝ) (m : Fin 8) :
    septicBasisSecondDeriv h m = C (h ^ septicScalePow m) * septicRefBasisSecondDeriv m := by rfl

@[simp]
theorem septicBasisSecondDeriv_one_left (m : Fin 8) :
    septicBasisSecondDeriv 1 m = septicRefBasisSecondDeriv m := by
  simp [septicBasisSecondDeriv]

/-- The formal polynomial derivative of `septicRefBasis m` equals `septicRefBasisDeriv m`. -/
theorem derivative_septicRefBasis (m : Fin 8) :
    (septicRefBasis m).derivative = septicRefBasisDeriv m := by
  fin_cases m <;>
    simp only [septicRefBasis, septicRefBasisDeriv, ← C_ofNat, ← C_neg, derivative_add,
      derivative_sub, derivative_X, derivative_one, derivative_X_pow,
      derivative_C_mul_X_pow, Nat.cast_ofNat] <;>
    norm_num

/-- The formal polynomial derivative of `septicRefBasisDeriv m` equals
`septicRefBasisSecondDeriv m`. -/
theorem derivative_septicRefBasisDeriv (m : Fin 8) :
    (septicRefBasisDeriv m).derivative = septicRefBasisSecondDeriv m := by
  fin_cases m <;>
    simp only [septicRefBasisDeriv, septicRefBasisSecondDeriv, ← C_ofNat, ← C_neg, derivative_add,
      derivative_sub, derivative_X, derivative_one, derivative_C_mul_X_pow,
      Nat.cast_ofNat] <;>
    norm_num

/-- The formal polynomial derivative of `septicBasis h m` equals `septicBasisDeriv h m`. -/
theorem derivative_septicBasis (h : ℝ) (m : Fin 8) :
    (septicBasis h m).derivative = septicBasisDeriv h m := by
  rw [septicBasis_def, derivative_C_mul, derivative_septicRefBasis, septicBasisDeriv_def]

/-- The formal polynomial derivative of `septicBasisDeriv h m` equals
`septicBasisSecondDeriv h m`. -/
theorem derivative_septicBasisDeriv (h : ℝ) (m : Fin 8) :
    (septicBasisDeriv h m).derivative = septicBasisSecondDeriv h m := by
  rw [septicBasisDeriv_def, derivative_C_mul, derivative_septicRefBasisDeriv,
    septicBasisSecondDeriv_def]

/-- The closed-form second derivative `septicBasisSecondDeriv h m` coincides with the second
iterated polynomial derivative `Polynomial.derivative^[2] (septicBasis h m)`. -/
theorem septicBasisSecondDeriv_eq_iterate (h : ℝ) (m : Fin 8) :
    septicBasisSecondDeriv h m = Polynomial.derivative^[2] (septicBasis h m) := by
  rw [Function.iterate_succ_apply', Function.iterate_one, derivative_septicBasis,
    derivative_septicBasisDeriv]

/-! ### Degree Bounds, Leading Coefficients, and Partition of Unity -/

/-- Exact degree-$7$ coefficients of the eight reference septic Hermite basis polynomials. -/
theorem coeff_seven_septicRefBasis (m : Fin 8) :
    (septicRefBasis m).coeff 7 = ![20, 10, 2, 1 / 6, 1 / 6, -2, -20, 10] m := by
  fin_cases m <;>
    · simp only [septicRefBasis, ← C_ofNat, ← C_neg, ← C_1]
      simp only [coeff_add, coeff_sub, coeff_C_mul_X_pow, coeff_X_pow, coeff_C, coeff_X]
      norm_num

private lemma natDegree_septicRefBasis_le (m : Fin 8) : (septicRefBasis m).natDegree ≤ 7 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro n hn
  fin_cases m <;>
    · simp only [septicRefBasis, ← C_ofNat, ← C_neg, ← C_1]
      simp only [coeff_add, coeff_sub, coeff_C_mul_X_pow, coeff_X_pow, coeff_C, coeff_X]
      split_ifs <;> first | omega | norm_num

/-- Every reference septic Hermite basis polynomial has exact degree `7`. -/
@[simp]
theorem natDegree_septicRefBasis (m : Fin 8) : (septicRefBasis m).natDegree = 7 := by
  refine le_antisymm (natDegree_septicRefBasis_le m) ?_
  refine Polynomial.le_natDegree_of_ne_zero ?_
  rw [coeff_seven_septicRefBasis]
  fin_cases m <;> norm_num

/-- Every $h$-scaled septic Hermite basis polynomial has degree at most `7`. -/
theorem natDegree_septicBasis_le (h : ℝ) (m : Fin 8) : (septicBasis h m).natDegree ≤ 7 := by
  rw [septicBasis_def]
  exact (natDegree_C_mul_le _ _).trans (natDegree_septicRefBasis m).le

/-- When `h ≠ 0`, every $h$-scaled septic Hermite basis polynomial has exact degree `7`. -/
theorem natDegree_septicBasis {h : ℝ} (hh : h ≠ 0) (m : Fin 8) :
    (septicBasis h m).natDegree = 7 := by
  rw [septicBasis_def, natDegree_C_mul (pow_ne_zero _ hh), natDegree_septicRefBasis]

/-- Every reference septic Hermite basis polynomial lies in `Polynomial.degreeLE ℝ 7`. -/
theorem septicRefBasis_mem_degreeLE (m : Fin 8) : septicRefBasis m ∈ Polynomial.degreeLE ℝ 7 :=
  mem_degreeLE.mpr (degree_le_of_natDegree_le (natDegree_septicRefBasis m).le)

/-- Every $h$-scaled septic Hermite basis polynomial lies in `Polynomial.degreeLE ℝ 7`. -/
theorem septicBasis_mem_degreeLE (h : ℝ) (m : Fin 8) : septicBasis h m ∈ Polynomial.degreeLE ℝ 7 :=
  mem_degreeLE.mpr (degree_le_of_natDegree_le (natDegree_septicBasis_le h m))

/-- Partition of unity for the value-type reference basis polynomials `0` and `6`. -/
@[simp]
theorem septicRefBasis_zero_add_six : septicRefBasis 0 + septicRefBasis 6 = 1 := by
  rw [septicRefBasis_zero, septicRefBasis_six]
  ring

/-- Partition of unity for the scaled value-type basis polynomials `0` and `6`. -/
@[simp]
theorem septicBasis_zero_add_six (h : ℝ) : septicBasis h 0 + septicBasis h 6 = 1 := by
  rw [septicBasis_def, septicBasis_def, septicScalePow_zero, septicScalePow_six, pow_zero, map_one,
    one_mul, one_mul, septicRefBasis_zero_add_six]

/-! ### Sixty-Four Hermite Kronecker-Delta Relations at `0` and `1` -/

private lemma derivative_derivative_septicRefBasis (m : Fin 8) :
    (septicRefBasis m).derivative.derivative = septicRefBasisSecondDeriv m := by
  rw [derivative_septicRefBasis, derivative_septicRefBasisDeriv]

/-- Reference Hermite order-$0$ Kronecker-delta evaluations at `0`. -/
@[simp, grind =]
theorem septicRefBasis_eval_zero (m : Fin 8) :
    (septicRefBasis m).eval 0 = if m = 0 then 1 else 0 := by
  fin_cases m <;> simp [septicRefBasis]

/-- Reference Hermite order-$1$ Kronecker-delta evaluations at `0`. -/
@[simp, grind =]
theorem septicRefBasis_deriv_eval_zero (m : Fin 8) :
    (septicRefBasis m).derivative.eval 0 = if m = 1 then 1 else 0 := by
  rw [derivative_septicRefBasis]
  fin_cases m <;> simp [septicRefBasisDeriv]

/-- Reference Hermite order-$2$ Kronecker-delta evaluations at `0`. -/
@[simp, grind =]
theorem septicRefBasis_deriv2_eval_zero (m : Fin 8) :
    (septicRefBasis m).derivative.derivative.eval 0 = if m = 2 then 1 else 0 := by
  rw [derivative_derivative_septicRefBasis]
  fin_cases m <;> simp [septicRefBasisSecondDeriv]

/-- Reference Hermite order-$3$ Kronecker-delta evaluations at `0`. -/
@[simp, grind =]
theorem septicRefBasis_deriv3_eval_zero (m : Fin 8) :
    (septicRefBasis m).derivative.derivative.derivative.eval 0 = if m = 3 then 1 else 0 := by
  rw [derivative_derivative_septicRefBasis]
  fin_cases m <;> simp [septicRefBasisSecondDeriv, derivative_ofNat]

/-- Reference Hermite order-$0$ Kronecker-delta evaluations at `1`. -/
@[simp, grind =]
theorem septicRefBasis_eval_one (m : Fin 8) :
    (septicRefBasis m).eval 1 = if m = 6 then 1 else 0 := by
  fin_cases m <;> simp [septicRefBasis] <;> norm_num

/-- Reference Hermite order-$1$ Kronecker-delta evaluations at `1`. -/
@[simp, grind =]
theorem septicRefBasis_deriv_eval_one (m : Fin 8) :
    (septicRefBasis m).derivative.eval 1 = if m = 7 then 1 else 0 := by
  rw [derivative_septicRefBasis]
  fin_cases m <;> simp [septicRefBasisDeriv] <;> norm_num

/-- Reference Hermite order-$2$ Kronecker-delta evaluations at `1`. -/
@[simp, grind =]
theorem septicRefBasis_deriv2_eval_one (m : Fin 8) :
    (septicRefBasis m).derivative.derivative.eval 1 = if m = 5 then 1 else 0 := by
  rw [derivative_derivative_septicRefBasis]
  fin_cases m <;> simp [septicRefBasisSecondDeriv] <;> norm_num

/-- Reference Hermite order-$3$ Kronecker-delta evaluations at `1`. -/
@[simp, grind =]
theorem septicRefBasis_deriv3_eval_one (m : Fin 8) :
    (septicRefBasis m).derivative.derivative.derivative.eval 1 = if m = 4 then 1 else 0 := by
  rw [derivative_derivative_septicRefBasis]
  fin_cases m <;>
    simp [septicRefBasisSecondDeriv, derivative_ofNat] <;>
    norm_num

/-- Scaled Hermite order-$0$ endpoint evaluations at `0`. -/
@[simp, grind =]
theorem septicBasis_eval_zero (h : ℝ) (m : Fin 8) :
    (septicBasis h m).eval 0 = if m = 0 then 1 else 0 := by
  rw [septicBasis_def, eval_mul, eval_C, septicRefBasis_eval_zero]
  split_ifs with hm
  · subst hm; simp
  · simp

/-- Scaled Hermite order-$1$ endpoint evaluations at `0`. -/
@[simp, grind =]
theorem septicBasis_deriv_eval_zero (h : ℝ) (m : Fin 8) :
    (septicBasis h m).derivative.eval 0 = if m = 1 then h else 0 := by
  rw [septicBasis_def, derivative_C_mul, eval_mul, eval_C, septicRefBasis_deriv_eval_zero]
  split_ifs with hm
  · subst hm; simp
  · simp

/-- Scaled Hermite order-$2$ endpoint evaluations at `0`. -/
@[simp, grind =]
theorem septicBasis_deriv2_eval_zero (h : ℝ) (m : Fin 8) :
    (septicBasis h m).derivative.derivative.eval 0 = if m = 2 then h ^ 2 else 0 := by
  rw [septicBasis_def, derivative_C_mul, derivative_C_mul, eval_mul, eval_C,
    septicRefBasis_deriv2_eval_zero]
  split_ifs with hm
  · subst hm; simp
  · simp

/-- Scaled Hermite order-$3$ endpoint evaluations at `0`. -/
@[simp, grind =]
theorem septicBasis_deriv3_eval_zero (h : ℝ) (m : Fin 8) :
    (septicBasis h m).derivative.derivative.derivative.eval 0 = if m = 3 then h ^ 3 else 0 := by
  rw [septicBasis_def, derivative_C_mul, derivative_C_mul, derivative_C_mul, eval_mul, eval_C,
    septicRefBasis_deriv3_eval_zero]
  split_ifs with hm
  · subst hm; simp
  · simp

/-- Scaled Hermite order-$0$ endpoint evaluations at `1`. -/
@[simp, grind =]
theorem septicBasis_eval_one (h : ℝ) (m : Fin 8) :
    (septicBasis h m).eval 1 = if m = 6 then 1 else 0 := by
  rw [septicBasis_def, eval_mul, eval_C, septicRefBasis_eval_one]
  split_ifs with hm
  · subst hm; simp
  · simp

/-- Scaled Hermite order-$1$ endpoint evaluations at `1`. -/
@[simp, grind =]
theorem septicBasis_deriv_eval_one (h : ℝ) (m : Fin 8) :
    (septicBasis h m).derivative.eval 1 = if m = 7 then h else 0 := by
  rw [septicBasis_def, derivative_C_mul, eval_mul, eval_C, septicRefBasis_deriv_eval_one]
  split_ifs with hm
  · subst hm; simp
  · simp

/-- Scaled Hermite order-$2$ endpoint evaluations at `1`. -/
@[simp, grind =]
theorem septicBasis_deriv2_eval_one (h : ℝ) (m : Fin 8) :
    (septicBasis h m).derivative.derivative.eval 1 = if m = 5 then h ^ 2 else 0 := by
  rw [septicBasis_def, derivative_C_mul, derivative_C_mul, eval_mul, eval_C,
    septicRefBasis_deriv2_eval_one]
  split_ifs with hm
  · subst hm; simp
  · simp

/-- Scaled Hermite order-$3$ endpoint evaluations at `1`. -/
@[simp, grind =]
theorem septicBasis_deriv3_eval_one (h : ℝ) (m : Fin 8) :
    (septicBasis h m).derivative.derivative.derivative.eval 1 = if m = 4 then h ^ 3 else 0 := by
  rw [septicBasis_def, derivative_C_mul, derivative_C_mul, derivative_C_mul, eval_mul, eval_C,
    septicRefBasis_deriv3_eval_one]
  split_ifs with hm
  · subst hm; simp
  · simp

/-! ### Hermite Coordinates, Reproduction, Equivalence, and Basis Span -/

/-- Reference septic Hermite coordinate vector
`(p(0), p'(0), p''(0), p'''(0), p'''(1), p''(1), p(1), p'(1))` of a polynomial `p : ℝ[X]`. -/
def septicRefHermiteCoords (p : ℝ[X]) : Fin 8 → ℝ :=
  ![p.eval 0, p.derivative.eval 0, p.derivative.derivative.eval 0,
    p.derivative.derivative.derivative.eval 0, p.derivative.derivative.derivative.eval 1,
    p.derivative.derivative.eval 1, p.eval 1, p.derivative.eval 1]

theorem septicRefHermiteCoords_def (p : ℝ[X]) :
    septicRefHermiteCoords p =
      ![p.eval 0, p.derivative.eval 0, p.derivative.derivative.eval 0,
        p.derivative.derivative.derivative.eval 0, p.derivative.derivative.derivative.eval 1,
        p.derivative.derivative.eval 1, p.eval 1, p.derivative.eval 1] := by rfl

@[simp, grind =]
theorem septicRefHermiteCoords_zero (p : ℝ[X]) : septicRefHermiteCoords p 0 = p.eval 0 := by rfl

@[simp, grind =]
theorem septicRefHermiteCoords_one (p : ℝ[X]) :
    septicRefHermiteCoords p 1 = p.derivative.eval 0 := by rfl

@[simp, grind =]
theorem septicRefHermiteCoords_two (p : ℝ[X]) :
    septicRefHermiteCoords p 2 = p.derivative.derivative.eval 0 := by rfl

@[simp, grind =]
theorem septicRefHermiteCoords_three (p : ℝ[X]) :
    septicRefHermiteCoords p 3 = p.derivative.derivative.derivative.eval 0 := by rfl

@[simp, grind =]
theorem septicRefHermiteCoords_four (p : ℝ[X]) :
    septicRefHermiteCoords p 4 = p.derivative.derivative.derivative.eval 1 := by rfl

@[simp, grind =]
theorem septicRefHermiteCoords_five (p : ℝ[X]) :
    septicRefHermiteCoords p 5 = p.derivative.derivative.eval 1 := by rfl

@[simp, grind =]
theorem septicRefHermiteCoords_six (p : ℝ[X]) : septicRefHermiteCoords p 6 = p.eval 1 := by rfl

@[simp, grind =]
theorem septicRefHermiteCoords_seven (p : ℝ[X]) :
    septicRefHermiteCoords p 7 = p.derivative.eval 1 := by rfl

/-- Bundled `ℝ`-linear map version of `septicRefHermiteCoords`. -/
def septicRefHermiteCoordsLM : ℝ[X] →ₗ[ℝ] (Fin 8 → ℝ) where
  toFun := septicRefHermiteCoords
  map_add' p q := by
    ext m
    fin_cases m <;> simp [septicRefHermiteCoords, derivative_add, eval_add]
  map_smul' c p := by
    ext m
    fin_cases m <;> simp [septicRefHermiteCoords, smul_eq_C_mul]

@[simp, grind =]
theorem septicRefHermiteCoordsLM_apply (p : ℝ[X]) :
    septicRefHermiteCoordsLM p = septicRefHermiteCoords p := by rfl

/-- Evaluation of `septicRefHermiteCoords` on the reference basis gives the Kronecker delta. -/
@[simp, grind =]
theorem septicRefHermiteCoords_septicRefBasis (m j : Fin 8) :
    septicRefHermiteCoords (septicRefBasis m) j = if m = j then 1 else 0 := by
  fin_cases j <;> simp [septicRefHermiteCoords]

private lemma eq_zero_of_septicRefHermiteCoords_eq_zero {p : ℝ[X]} (hp : p.natDegree ≤ 7)
    (hc : septicRefHermiteCoords p = 0) : p = 0 := by
  have h0 : p.coeff 0 = 0 := by
    simpa [coeff_zero_eq_eval_zero] using congrFun hc 0
  have h1 : p.coeff 1 = 0 := by
    have := congrFun hc 1
    simpa [septicRefHermiteCoords_one, ← coeff_zero_eq_eval_zero, coeff_derivative] using this
  have h2 : p.coeff 2 = 0 := by
    have := congrFun hc 2
    rw [septicRefHermiteCoords_two, ← coeff_zero_eq_eval_zero, coeff_derivative,
      coeff_derivative] at this
    norm_num at this
    linarith
  have h3 : p.coeff 3 = 0 := by
    have := congrFun hc 3
    rw [septicRefHermiteCoords_three, ← coeff_zero_eq_eval_zero, coeff_derivative, coeff_derivative,
      coeff_derivative] at this
    norm_num at this
    linarith
  set a4 : ℝ := p.coeff 4
  set a5 : ℝ := p.coeff 5
  set a6 : ℝ := p.coeff 6
  set a7 : ℝ := p.coeff 7
  have hp_eq : p = C a4 * X ^ 4 + C a5 * X ^ 5 + C a6 * X ^ 6 + C a7 * X ^ 7 := by
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hp)]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp only [h0, h1, h2, h3, map_zero, zero_mul, add_zero, zero_add]
    ring
  have hp1 : p.derivative = C (4 * a4) * X ^ 3 + C (5 * a5) * X ^ 4 +
      C (6 * a6) * X ^ 5 + C (7 * a7) * X ^ 6 := by
    conv_lhs => rw [hp_eq]
    simp only [derivative_add, derivative_C_mul_X_pow, Nat.cast_ofNat, C_mul, C_ofNat]
    ring
  have hp2 : p.derivative.derivative = C (12 * a4) * X ^ 2 +
      C (20 * a5) * X ^ 3 + C (30 * a6) * X ^ 4 + C (42 * a7) * X ^ 5 := by
    conv_lhs => rw [hp1]
    simp only [derivative_add, derivative_C_mul_X_pow, Nat.cast_ofNat]
    simp only [C_mul, C_ofNat]
    ring
  have hp3 : p.derivative.derivative.derivative = C (24 * a4) * X + C (60 * a5) * X ^ 2 +
      C (120 * a6) * X ^ 3 + C (210 * a7) * X ^ 4 := by
    conv_lhs => rw [hp2]
    simp only [derivative_add, derivative_C_mul_X_pow, Nat.cast_ofNat]
    simp only [C_mul, C_ofNat]
    ring
  have e6 : a4 + a5 + a6 + a7 = 0 := by
    have := congrFun hc 6
    simpa [septicRefHermiteCoords_six, hp_eq] using this
  have e7 : 4 * a4 + 5 * a5 + 6 * a6 + 7 * a7 = 0 := by
    have := congrFun hc 7
    simpa [septicRefHermiteCoords_seven, hp1] using this
  have e5 : 12 * a4 + 20 * a5 + 30 * a6 + 42 * a7 = 0 := by
    have := congrFun hc 5
    simpa [septicRefHermiteCoords_five, hp2] using this
  have e4 : 24 * a4 + 60 * a5 + 120 * a6 + 210 * a7 = 0 := by
    have := congrFun hc 4
    simpa [septicRefHermiteCoords_four, hp3] using this
  have c4 : a4 = 0 := by linarith
  have c5 : a5 = 0 := by linarith
  have c6 : a6 = 0 := by linarith
  have c7 : a7 = 0 := by linarith
  rw [hp_eq, c4, c5, c6, c7]
  simp

/-- Exact septic Hermite interpolation reproduction for every real polynomial of degree `≤ 7`. -/
theorem sum_septicRefHermiteCoords_smul_septicRefBasis {p : ℝ[X]} (hp : p.natDegree ≤ 7) :
    ∑ m : Fin 8, septicRefHermiteCoords p m • septicRefBasis m = p := by
  let q : ℝ[X] := ∑ m : Fin 8, septicRefHermiteCoords p m • septicRefBasis m
  have hq_deg : q.natDegree ≤ 7 := by
    refine natDegree_sum_le_of_forall_le _ _ fun m _ ↦ ?_
    exact (natDegree_smul_le _ _).trans (natDegree_septicRefBasis m).le
  have hdiff_deg : (q - p).natDegree ≤ 7 := (natDegree_sub_le q p).trans (max_le hq_deg hp)
  have hdiff_coords : septicRefHermiteCoords (q - p) = 0 := by
    ext j
    change (septicRefHermiteCoordsLM (q - p)) j = 0
    rw [map_sub, Pi.sub_apply, sub_eq_zero]
    simp only [q, septicRefHermiteCoordsLM_apply, map_sum, map_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, septicRefHermiteCoords_septicRefBasis, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact sub_eq_zero.mp (eq_zero_of_septicRefHermiteCoords_eq_zero hdiff_deg hdiff_coords)

/-- Linear equivalence between `Polynomial.degreeLE ℝ 7` and `Fin 8 → ℝ` via the septic Hermite
endpoint coordinates `(p(0), p'(0), p''(0), p'''(0), p'''(1), p''(1), p(1), p'(1))`. -/
def septicRefHermiteEquiv : Polynomial.degreeLE ℝ 7 ≃ₗ[ℝ] (Fin 8 → ℝ) where
  toFun p := septicRefHermiteCoords (p : ℝ[X])
  invFun c := ⟨∑ m : Fin 8, c m • septicRefBasis m,
    Submodule.sum_mem _ fun m _ ↦ Submodule.smul_mem _ _ (septicRefBasis_mem_degreeLE m)⟩
  map_add' p q := by
    change septicRefHermiteCoords ((p : ℝ[X]) + q) =
      septicRefHermiteCoords (p : ℝ[X]) + septicRefHermiteCoords (q : ℝ[X])
    exact septicRefHermiteCoordsLM.map_add (p : ℝ[X]) q
  map_smul' a p := by
    change septicRefHermiteCoords (a • (p : ℝ[X])) = a • septicRefHermiteCoords (p : ℝ[X])
    exact septicRefHermiteCoordsLM.map_smul a (p : ℝ[X])
  left_inv p := by
    ext1
    exact sum_septicRefHermiteCoords_smul_septicRefBasis
      (natDegree_le_of_degree_le (mem_degreeLE.mp p.property))
  right_inv c := by
    ext j
    change septicRefHermiteCoordsLM (∑ m : Fin 8, c m • septicRefBasis m) j = c j
    simp only [map_sum, map_smul, septicRefHermiteCoordsLM_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, septicRefHermiteCoords_septicRefBasis, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

@[simp]
theorem septicRefHermiteEquiv_apply (p : Polynomial.degreeLE ℝ 7) :
    septicRefHermiteEquiv p = septicRefHermiteCoords (p : ℝ[X]) := by rfl

@[simp]
theorem septicRefHermiteEquiv_symm_apply (c : Fin 8 → ℝ) :
    (septicRefHermiteEquiv.symm c : ℝ[X]) = ∑ m : Fin 8, c m • septicRefBasis m := by rfl

/-- The eight reference septic Hermite basis polynomials are `ℝ`-linearly independent. -/
theorem linearIndependent_septicRefBasis : LinearIndependent ℝ septicRefBasis := by
  rw [Fintype.linearIndependent_iff]
  intro c hc m
  have hcoord : septicRefHermiteCoordsLM (∑ i : Fin 8, c i • septicRefBasis i) m = 0 := by
    rw [hc, map_zero, Pi.zero_apply]
  simpa [septicRefHermiteCoordsLM_apply] using hcoord

/-- For any nonzero step `h ≠ 0`, the eight scaled septic Hermite basis polynomials are
`ℝ`-linearly independent. -/
theorem linearIndependent_septicBasis {h : ℝ} (hh : h ≠ 0) :
    LinearIndependent ℝ (septicBasis h) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc m
  have hc_ref : ∑ i : Fin 8, (c i * h ^ septicScalePow i) • septicRefBasis i = 0 := by
    simpa only [septicBasis_def, ← smul_eq_C_mul, smul_smul] using hc
  have hmul := (Fintype.linearIndependent_iff.mp linearIndependent_septicRefBasis) _ hc_ref m
  exact (mul_eq_zero.mp hmul).resolve_right (pow_ne_zero _ hh)

/-- The reference septic Hermite basis spans `Polynomial.degreeLE ℝ 7` over `ℝ`. -/
theorem span_septicRefBasis_eq_degreeLE :
    Submodule.span ℝ (Set.range septicRefBasis) = Polynomial.degreeLE ℝ 7 := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨m, rfl⟩
    exact septicRefBasis_mem_degreeLE m
  · intro p hp
    rw [← sum_septicRefHermiteCoords_smul_septicRefBasis
      (natDegree_le_of_degree_le (mem_degreeLE.mp hp))]
    exact Submodule.sum_mem _ fun m _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)

/-- For any nonzero step `h ≠ 0`, the scaled septic Hermite basis spans `Polynomial.degreeLE ℝ 7`
over `ℝ`. -/
theorem span_septicBasis_eq_degreeLE {h : ℝ} (hh : h ≠ 0) :
    Submodule.span ℝ (Set.range (septicBasis h)) = Polynomial.degreeLE ℝ 7 := by
  rw [← span_septicRefBasis_eq_degreeLE]
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨m, rfl⟩
    rw [septicBasis_def, ← smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨m, rfl⟩
    have hm : septicRefBasis m = (h ^ septicScalePow m)⁻¹ • septicBasis h m := by
      rw [septicBasis_def, ← smul_eq_C_mul, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hh),
        one_smul]
    rw [hm]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)

/-! ### Local Pullback Differentiation Formulas on Element Intervals -/

private lemma hasDerivAt_eval_pullback (p : ℝ[X]) (a h x : ℝ) :
    HasDerivAt (fun t ↦ p.eval ((t - a) / h)) (p.derivative.eval ((x - a) / h) / h) x := by
  have haff : HasDerivAt (fun t ↦ (t - a) / h) (1 / h) x :=
    ((hasDerivAt_id x).sub_const a).div_const h
  have hcomp := (p.hasDerivAt ((x - a) / h)).comp x haff
  refine hcomp.congr_deriv ?_
  ring

/-- Pointwise differentiability of the element pullback `t ↦ (septicBasis h m).eval ((t - a) / h)`
in terms of `septicBasisDeriv h m`. -/
theorem hasDerivAt_septicBasis_pullback (a h : ℝ) (m : Fin 8) (x : ℝ) :
    HasDerivAt (fun t ↦ (septicBasis h m).eval ((t - a) / h))
      ((septicBasisDeriv h m).eval ((x - a) / h) / h) x := by
  simpa only [derivative_septicBasis] using hasDerivAt_eval_pullback (septicBasis h m) a h x

/-- Pointwise differentiability of a linear combination of element-pullback septic Hermite basis
functions `u(t) = ∑ m, c m * (septicBasis h m).eval ((t - a) / h)`. -/
theorem hasDerivAt_sum_septicBasis_pullback (a h : ℝ) (c : Fin 8 → ℝ) (x : ℝ) :
    HasDerivAt (fun t ↦ ∑ m : Fin 8, c m * (septicBasis h m).eval ((t - a) / h))
      ((∑ m : Fin 8, c m * (septicBasisDeriv h m).eval ((x - a) / h)) / h) x := by
  have hsum :
      HasDerivAt (fun t ↦ ∑ m : Fin 8, c m * (septicBasis h m).eval ((t - a) / h))
        (∑ m : Fin 8, c m * ((septicBasisDeriv h m).eval ((x - a) / h) / h)) x :=
    HasDerivAt.fun_sum fun m _ ↦ (hasDerivAt_septicBasis_pullback a h m x).const_mul (c m)
  refine hsum.congr_deriv ?_
  simp_rw [div_eq_mul_inv, ← mul_assoc]
  rw [← Finset.sum_mul]

/-- Explicit pointwise `deriv` formula for an element-pullback septic Hermite combination. -/
theorem deriv_sum_septicBasis_pullback (a h : ℝ) (c : Fin 8 → ℝ) (x : ℝ) :
    deriv (fun t ↦ ∑ m : Fin 8, c m * (septicBasis h m).eval ((t - a) / h)) x =
      (∑ m : Fin 8, c m * (septicBasisDeriv h m).eval ((x - a) / h)) / h :=
  (hasDerivAt_sum_septicBasis_pullback a h c x).deriv

/-- Pointwise differentiability of the first derivative function of an element-pullback septic
Hermite combination, yielding the second derivative in terms of `septicBasisSecondDeriv`. -/
theorem hasDerivAt_deriv_sum_septicBasis_pullback (a h : ℝ) (c : Fin 8 → ℝ) (x : ℝ) :
    HasDerivAt
      (deriv fun t ↦ ∑ m : Fin 8, c m * (septicBasis h m).eval ((t - a) / h))
      ((∑ m : Fin 8, c m * (septicBasisSecondDeriv h m).eval ((x - a) / h)) / h ^ 2) x := by
  have hfun :
      (deriv fun t ↦ ∑ m : Fin 8, c m * (septicBasis h m).eval ((t - a) / h)) =
        fun t ↦ (∑ m : Fin 8, c m * (septicBasisDeriv h m).eval ((t - a) / h)) / h :=
    funext (deriv_sum_septicBasis_pullback a h c)
  rw [hfun]
  have hsum :
      HasDerivAt (fun t ↦ ∑ m : Fin 8, c m * (septicBasisDeriv h m).eval ((t - a) / h))
        (∑ m : Fin 8, c m * ((septicBasisSecondDeriv h m).eval ((x - a) / h) / h)) x :=
    HasDerivAt.fun_sum fun m _ ↦ by
      simpa only [derivative_septicBasisDeriv] using
        (hasDerivAt_eval_pullback (septicBasisDeriv h m) a h x).const_mul (c m)
  refine (hsum.div_const h).congr_deriv ?_
  simp_rw [div_eq_mul_inv, ← mul_assoc]
  rw [← Finset.sum_mul, mul_assoc, ← mul_inv, ← sq]

/-- Explicit pointwise second `deriv` formula for an element-pullback septic Hermite combination. -/
theorem deriv_deriv_sum_septicBasis_pullback (a h : ℝ) (c : Fin 8 → ℝ) (x : ℝ) :
    deriv (deriv fun t ↦ ∑ m : Fin 8, c m * (septicBasis h m).eval ((t - a) / h)) x =
      (∑ m : Fin 8, c m * (septicBasisSecondDeriv h m).eval ((x - a) / h)) / h ^ 2 :=
  (hasDerivAt_deriv_sum_septicBasis_pullback a h c x).deriv

/-- Scaled second derivative formula `h ^ 2 * u''(x) = ∑ m, c m * B_m^h ((x - a) / h)` for
`h ≠ 0`. -/
theorem sq_mul_deriv_deriv_sum_septicBasis_pullback {a h : ℝ} (hh : h ≠ 0) (c : Fin 8 → ℝ)
    (x : ℝ) :
    h ^ 2 * deriv (deriv fun t ↦ ∑ m : Fin 8, c m * (septicBasis h m).eval ((t - a) / h)) x =
      ∑ m : Fin 8, c m * (septicBasisSecondDeriv h m).eval ((x - a) / h) := by
  rw [deriv_deriv_sum_septicBasis_pullback, mul_div_cancel₀ _ (pow_ne_zero 2 hh)]

/-- Scaled `iteratedDeriv 2` formula `h ^ 2 * iteratedDeriv 2 u x = ∑ m, c m * B_m^h ((x - a) / h)`
for `h ≠ 0`. -/
theorem sq_mul_iteratedDeriv_two_sum_septicBasis_pullback {a h : ℝ} (hh : h ≠ 0) (c : Fin 8 → ℝ)
    (x : ℝ) :
    h ^ 2 * iteratedDeriv 2
        (fun t ↦ ∑ m : Fin 8, c m * (septicBasis h m).eval ((t - a) / h)) x =
      ∑ m : Fin 8, c m * (septicBasisSecondDeriv h m).eval ((x - a) / h) := by
  rw [iteratedDeriv_eq_iterate, Function.iterate_succ_apply', Function.iterate_one]
  exact sq_mul_deriv_deriv_sum_septicBasis_pullback hh c x

/-- Left-endpoint value recovery `u(a) = c 0` for the local pullback expansion. -/
theorem eval_sum_septicBasis_pullback_left (a h : ℝ) (c : Fin 8 → ℝ) :
    (∑ m : Fin 8, c m * (septicBasis h m).eval ((a - a) / h)) = c 0 := by
  simp

/-- Left-endpoint first-derivative recovery `u'(a) = c 1` for `h ≠ 0`. -/
theorem deriv_sum_septicBasis_pullback_left {a h : ℝ} (hh : h ≠ 0) (c : Fin 8 → ℝ) :
    deriv (fun t ↦ ∑ m : Fin 8, c m * (septicBasis h m).eval ((t - a) / h)) a = c 1 := by
  rw [deriv_sum_septicBasis_pullback]
  simp [← derivative_septicBasis, mul_div_cancel_right₀ _ hh]

/-- Right-endpoint value recovery `u(b) = c 6` for `[a, b]` with `a ≠ b` and `h = b - a`. -/
theorem eval_sum_septicBasis_pullback_right {a b : ℝ} (hab : a ≠ b) (c : Fin 8 → ℝ) :
    (∑ m : Fin 8, c m * (septicBasis (b - a) m).eval ((b - a) / (b - a))) = c 6 := by
  rw [div_self (sub_ne_zero.mpr hab.symm)]
  simp

/-- Right-endpoint first-derivative recovery `u'(b) = c 7` for `[a, b]` with `a ≠ b` and
`h = b - a`. -/
theorem deriv_sum_septicBasis_pullback_right {a b : ℝ} (hab : a ≠ b) (c : Fin 8 → ℝ) :
    deriv (fun t ↦ ∑ m : Fin 8, c m * (septicBasis (b - a) m).eval ((t - a) / (b - a))) b =
      c 7 := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  rw [deriv_sum_septicBasis_pullback, div_self hba]
  simp [← derivative_septicBasis, mul_div_cancel_right₀ _ hba]

/-! ### Strict `(0, 1)` Interior Positivity and Unit-Interval Bounds -/

/-- Strict interior positivity `(septicRefBasis 6).eval ξ > 0` for `ξ ∈ (0, 1)`. -/
theorem septicRefBasis_six_pos_of_mem_Ioo {ξ : ℝ} (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1) :
    0 < (septicRefBasis 6).eval ξ := by
  have h0 : 0 < ξ := hξ.1
  have h1 : 0 < 1 - ξ := sub_pos.mpr hξ.2
  have heq : (septicRefBasis 6).eval ξ =
      ξ ^ 7 + 7 * ξ ^ 6 * (1 - ξ) + 21 * ξ ^ 5 * (1 - ξ) ^ 2 +
        35 * ξ ^ 4 * (1 - ξ) ^ 3 := by
    rw [septicRefBasis_six]
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_ofNat, eval_X]
    ring
  rw [heq]
  positivity

/-- Strict interior positivity `(septicRefBasis 0).eval ξ > 0` for `ξ ∈ (0, 1)`. -/
theorem septicRefBasis_zero_pos_of_mem_Ioo {ξ : ℝ} (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1) :
    0 < (septicRefBasis 0).eval ξ := by
  have h0 : 0 < ξ := hξ.1
  have h1 : 0 < 1 - ξ := sub_pos.mpr hξ.2
  have heq : (septicRefBasis 0).eval ξ =
      (1 - ξ) ^ 7 + 7 * ξ * (1 - ξ) ^ 6 + 21 * ξ ^ 2 * (1 - ξ) ^ 5 +
        35 * ξ ^ 3 * (1 - ξ) ^ 4 := by
    rw [septicRefBasis_zero]
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_one, eval_ofNat, eval_X]
    ring
  rw [heq]
  positivity

/-- Strict upper bound `(septicRefBasis 6).eval ξ < 1` for `ξ ∈ (0, 1)`. -/
theorem septicRefBasis_six_lt_one_of_mem_Ioo {ξ : ℝ} (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1) :
    (septicRefBasis 6).eval ξ < 1 := by
  have hsum : (septicRefBasis 0).eval ξ + (septicRefBasis 6).eval ξ = 1 := by
    rw [← eval_add, septicRefBasis_zero_add_six, eval_one]
  linarith [septicRefBasis_zero_pos_of_mem_Ioo hξ]

/-- Strict upper bound `(septicRefBasis 0).eval ξ < 1` for `ξ ∈ (0, 1)`. -/
theorem septicRefBasis_zero_lt_one_of_mem_Ioo {ξ : ℝ} (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1) :
    (septicRefBasis 0).eval ξ < 1 := by
  have hsum : (septicRefBasis 0).eval ξ + (septicRefBasis 6).eval ξ = 1 := by
    rw [← eval_add, septicRefBasis_zero_add_six, eval_one]
  linarith [septicRefBasis_six_pos_of_mem_Ioo hξ]

end PaperLib.NumericalAnalysis.HermiteCollocation
