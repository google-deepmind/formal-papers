module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Matrix.Basic
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Thiele Inverse Differences and Interpolating Continued Fractions

This module develops the classical algebraic theory of univariate Thiele inverse differences and
Thiele interpolating continued fractions over an arbitrary field $K$ under standard Lean axioms.

Given interpolation nodes $(x_k)_{k \ge 0}$ and values $(f_k)_{k \ge 0}$ in $K$, the Thiele
inverse differences $\varphi_i[x_0, \dots, x_{i-1}, x_k]$ take values in the projective line
$\widehat{K} = K \cup \{\infty\}$ (represented as `Option K`, with `some c` for finite values
$c \in K$ and `none` for $\infty$), while the Wallis numerators $A_m(X)$ and denominators $B_m(X)$
in $K[X]$ satisfy the standard three-term recurrence
$$
\begin{pmatrix} A_m(X) \\ B_m(X) \end{pmatrix}
= \varphi_m \begin{pmatrix} A_{m-1}(X) \\ B_{m-1}(X) \end{pmatrix}
  + (X - x_{m-1}) \begin{pmatrix} A_{m-2}(X) \\ B_{m-2}(X) \end{pmatrix}.
$$

## Main declarations

* `PaperLib.NumericalAnalysis.thieleInvDiff`: projective Thiele inverse-difference table
  $\varphi_i[x_0, \dots, x_{i-1}, x_k] \in \mathrm{Option}\; K$.
* `PaperLib.NumericalAnalysis.thieleDiagInvDiff`: diagonal inverse differences
  $\varphi_i[x_0, \dots, x_i] \in \mathrm{Option}\; K$.
* `PaperLib.NumericalAnalysis.thieleFieldInvDiff`: standard non-projective field inverse-difference
  recursion in $K$.
* `PaperLib.NumericalAnalysis.thieleNumPoly`, `PaperLib.NumericalAnalysis.thieleDenPoly`: Wallis
  numerator and denominator polynomials $A_m(X), B_m(X) \in K[X]$ for $m \ge 0$.
* `PaperLib.NumericalAnalysis.thieleExtNumPoly`, `PaperLib.NumericalAnalysis.thieleExtDenPoly`:
  shifted Wallis polynomials $A_{s-2}(X), B_{s-2}(X)$ starting at index $-2$ ($A_{-2}=0, B_{-2}=1,
  A_{-1}=1, B_{-1}=0$).
* `PaperLib.NumericalAnalysis.thieleStepMatrix`, `PaperLib.NumericalAnalysis.thieleInvStepMatrix`:
  the $2 \times 2$ Wallis transfer matrix and its explicit inverse at $z \neq x_k$.
* `PaperLib.NumericalAnalysis.thielePolyQuot`, `PaperLib.NumericalAnalysis.thieleConvergentEval`,
  `PaperLib.NumericalAnalysis.thieleRatFunc`: projective, field-valued, and rational-function Thiele
  convergents $C_m$.
* `PaperLib.NumericalAnalysis.thieleHomNumPoly`, `PaperLib.NumericalAnalysis.thieleHomDenPoly`,
  `PaperLib.NumericalAnalysis.thieleHomRatFunc`: homogeneous Wallis convergents accepting projective
  inverse differences in $\mathrm{Option}\; K$.
* `PaperLib.NumericalAnalysis.thieleNumPoly_mul_denPoly_sub`: the Euler–Wallis determinant identity
  $A_j(X) B_{j+1}(X) - A_{j+1}(X) B_j(X) = (-1)^{j+1} \prod_{k=0}^j (X - x_k)$.
* `PaperLib.NumericalAnalysis.thieleMatrixProd_mul_vec`: the Wallis matrix product representation.
* `PaperLib.NumericalAnalysis.thieleNumPoly_denPoly_not_both_zero`: non-simultaneous vanishing of
  $A_m(z)$ and $B_m(z)$ for $z \notin \{x_0, \dots, x_{m-1}\}$.
* `PaperLib.NumericalAnalysis.thieleInvDiff_succ_eq_residual_ratio`: exact projective linearized
  residual formula for $\varphi_{m+1}[x_0, \dots, x_m, x_k]$ in terms of $R_{m-1}$ and $R_m$.
* `PaperLib.NumericalAnalysis.thieleConvergent_interpolates`: vanishing of the linearized residuals
  $R_m(x_i, f_i) = 0$ ($0 \le i \le m$), unconditional nonvanishing $B_m(x_m) \ne 0$, and exact
  interpolation $A_m(x_i) / B_m(x_i) = f_i$ whenever $B_m(x_i) \ne 0$ (for $i < m$, and
  unconditionally at $i = m$).

## References

* Oliver Salazar Celis, *Adaptive Thiele interpolation*, arXiv:2303.10957 (2023) (source
  licensed under CC BY 4.0).
-/

public section

open scoped Polynomial Matrix

namespace PaperLib.NumericalAnalysis

section InverseDifferences

variable {K : Type*} [Field K]

/-- Projective Thiele inverse differences
$\varphi_i[x_0, \dots, x_{i-1}, x_k] \in K \cup \{\infty\}$,
represented in `Option K` with `none` denoting $\infty$. -/
def thieleInvDiff [DecidableEq K] (x f : ℕ → K) : ℕ → ℕ → Option K
  | 0, k => some (f k)
  | i + 1, k =>
    match thieleInvDiff x f i i, thieleInvDiff x f i k with
    | some a, some b => if b = a then none else some ((x k - x i) / (b - a))
    | some _, none => some 0
    | none, _ => none

@[simp]
theorem thieleInvDiff_zero [DecidableEq K] (x f : ℕ → K) (k : ℕ) :
    thieleInvDiff x f 0 k = some (f k) := by
  simp [thieleInvDiff]

theorem thieleInvDiff_succ_of_some_some [DecidableEq K] (x f : ℕ → K) (i k : ℕ) {a b : K}
    (ha : thieleInvDiff x f i i = some a) (hb : thieleInvDiff x f i k = some b) :
    thieleInvDiff x f (i + 1) k =
      if b = a then none else some ((x k - x i) / (b - a)) := by
  simp [thieleInvDiff, ha, hb]

theorem thieleInvDiff_succ_of_some_none [DecidableEq K] (x f : ℕ → K) (i k : ℕ) {a : K}
    (ha : thieleInvDiff x f i i = some a) (hb : thieleInvDiff x f i k = none) :
    thieleInvDiff x f (i + 1) k = some 0 := by
  simp [thieleInvDiff, ha, hb]

theorem thieleInvDiff_succ_of_none [DecidableEq K] (x f : ℕ → K) (i k : ℕ)
    (ha : thieleInvDiff x f i i = none) :
    thieleInvDiff x f (i + 1) k = none := by
  simp [thieleInvDiff, ha]

/-- The $i$-th diagonal Thiele inverse difference
$\varphi_i[x_0, \dots, x_i] \in K \cup \{\infty\}$. -/
def thieleDiagInvDiff [DecidableEq K] (x f : ℕ → K) (i : ℕ) : Option K :=
  thieleInvDiff x f i i

theorem thieleDiagInvDiff_def [DecidableEq K] (x f : ℕ → K) (i : ℕ) :
    thieleDiagInvDiff x f i = thieleInvDiff x f i i := by
  simp [thieleDiagInvDiff]

@[simp]
theorem thieleDiagInvDiff_zero [DecidableEq K] (x f : ℕ → K) :
    thieleDiagInvDiff x f 0 = some (f 0) := by
  simp [thieleDiagInvDiff]

/-- Standard non-projective field Thiele inverse-difference recursion in $K$, using totalized
field division directly without an adjoined point at infinity. -/
def thieleFieldInvDiff (x f : ℕ → K) : ℕ → ℕ → K
  | 0, k => f k
  | i + 1, k => (x k - x i) / (thieleFieldInvDiff x f i k - thieleFieldInvDiff x f i i)

@[simp]
theorem thieleFieldInvDiff_zero (x f : ℕ → K) (k : ℕ) :
    thieleFieldInvDiff x f 0 k = f k := by
  simp [thieleFieldInvDiff]

theorem thieleFieldInvDiff_succ (x f : ℕ → K) (i k : ℕ) :
    thieleFieldInvDiff x f (i + 1) k =
      (x k - x i) / (thieleFieldInvDiff x f i k - thieleFieldInvDiff x f i i) := by
  simp [thieleFieldInvDiff]

/-- When no strictly upper-triangular division by zero occurs before row $m$, the projective
Thiele inverse differences agree with the standard field recursion for all $k \ge m$. -/
theorem thieleInvDiff_eq_some_fieldInvDiff [DecidableEq K] (x f : ℕ → K) :
    ∀ m : ℕ,
      (∀ r j : ℕ, r < m → r < j → thieleFieldInvDiff x f r j ≠ thieleFieldInvDiff x f r r) →
      ∀ k : ℕ, m ≤ k → thieleInvDiff x f m k = some (thieleFieldInvDiff x f m k)
  | 0, _, k, _ => by simp
  | m + 1, hne, k, hk => by
    have hrow : ∀ r j : ℕ, r < m → r < j →
        thieleFieldInvDiff x f r j ≠ thieleFieldInvDiff x f r r :=
      fun r j hr hrj ↦ hne r j (Nat.lt_succ_of_lt hr) hrj
    have ha : thieleInvDiff x f m m = some (thieleFieldInvDiff x f m m) :=
      thieleInvDiff_eq_some_fieldInvDiff x f m hrow m le_rfl
    have hb : thieleInvDiff x f m k = some (thieleFieldInvDiff x f m k) :=
      thieleInvDiff_eq_some_fieldInvDiff x f m hrow k (Nat.le_of_succ_le hk)
    have hdiff : thieleFieldInvDiff x f m k ≠ thieleFieldInvDiff x f m m :=
      hne m k (Nat.lt_succ_self m) hk
    rw [thieleInvDiff_succ_of_some_some x f m k ha hb, thieleFieldInvDiff_succ]
    simp [hdiff]

end InverseDifferences

section WallisPolynomials

variable {K : Type*} [Field K]

/-- Shifted Wallis numerator polynomial $A_{s-2}(X) \in K[X]$, where $s = 0, 1, 2, \dots$ indexes
$A_{-2} = 0$, $A_{-1} = 1$, $A_0 = a_0$, and $A_m = a_m A_{m-1} + (X - x_{m-1}) A_{m-2}$ for
$m \ge 1$. -/
noncomputable def thieleExtNumPoly (x a : ℕ → K) : ℕ → K[X]
  | 0 => 0
  | 1 => 1
  | 2 => Polynomial.C (a 0)
  | m + 3 =>
    Polynomial.C (a (m + 1)) * thieleExtNumPoly x a (m + 2) +
      (Polynomial.X - Polynomial.C (x m)) * thieleExtNumPoly x a (m + 1)

/-- Shifted Wallis denominator polynomial $B_{s-2}(X) \in K[X]$, where $s = 0, 1, 2, \dots$ indexes
$B_{-2} = 1$, $B_{-1} = 0$, $B_0 = 1$, and $B_m = a_m B_{m-1} + (X - x_{m-1}) B_{m-2}$ for
$m \ge 1$. -/
noncomputable def thieleExtDenPoly (x a : ℕ → K) : ℕ → K[X]
  | 0 => 1
  | 1 => 0
  | 2 => 1
  | m + 3 =>
    Polynomial.C (a (m + 1)) * thieleExtDenPoly x a (m + 2) +
      (Polynomial.X - Polynomial.C (x m)) * thieleExtDenPoly x a (m + 1)

/-- Wallis numerator polynomial $A_m(X) \in K[X]$ ($m \ge 0$) of the $m$-th Thiele convergent. -/
noncomputable def thieleNumPoly (x a : ℕ → K) (m : ℕ) : K[X] :=
  thieleExtNumPoly x a (m + 2)

/-- Wallis denominator polynomial $B_m(X) \in K[X]$ ($m \ge 0$) of the $m$-th Thiele convergent. -/
noncomputable def thieleDenPoly (x a : ℕ → K) (m : ℕ) : K[X] :=
  thieleExtDenPoly x a (m + 2)

theorem thieleNumPoly_def (x a : ℕ → K) (m : ℕ) :
    thieleNumPoly x a m = thieleExtNumPoly x a (m + 2) := by
  simp [thieleNumPoly]

theorem thieleDenPoly_def (x a : ℕ → K) (m : ℕ) :
    thieleDenPoly x a m = thieleExtDenPoly x a (m + 2) := by
  simp [thieleDenPoly]

@[simp]
theorem thieleExtNumPoly_zero (x a : ℕ → K) : thieleExtNumPoly x a 0 = 0 := by
  simp [thieleExtNumPoly]

@[simp]
theorem thieleExtNumPoly_one (x a : ℕ → K) : thieleExtNumPoly x a 1 = 1 := by
  simp [thieleExtNumPoly]

@[simp]
theorem thieleExtDenPoly_zero (x a : ℕ → K) : thieleExtDenPoly x a 0 = 1 := by
  simp [thieleExtDenPoly]

@[simp]
theorem thieleExtDenPoly_one (x a : ℕ → K) : thieleExtDenPoly x a 1 = 0 := by
  simp [thieleExtDenPoly]

@[simp]
theorem thieleNumPoly_zero (x a : ℕ → K) :
    thieleNumPoly x a 0 = Polynomial.C (a 0) := by
  simp [thieleNumPoly, thieleExtNumPoly]

@[simp]
theorem thieleDenPoly_zero (x a : ℕ → K) :
    thieleDenPoly x a 0 = 1 := by
  simp [thieleDenPoly, thieleExtDenPoly]

@[simp]
theorem thieleNumPoly_one (x a : ℕ → K) :
    thieleNumPoly x a 1 =
      Polynomial.C (a 1) * Polynomial.C (a 0) + (Polynomial.X - Polynomial.C (x 0)) := by
  simp [thieleNumPoly, thieleExtNumPoly]

@[simp]
theorem thieleDenPoly_one (x a : ℕ → K) :
    thieleDenPoly x a 1 = Polynomial.C (a 1) := by
  simp [thieleDenPoly, thieleExtDenPoly]

theorem thieleNumPoly_succ_succ (x a : ℕ → K) (m : ℕ) :
    thieleNumPoly x a (m + 2) =
      Polynomial.C (a (m + 2)) * thieleNumPoly x a (m + 1) +
        (Polynomial.X - Polynomial.C (x (m + 1))) * thieleNumPoly x a m := by
  simp [thieleNumPoly, thieleExtNumPoly]

theorem thieleDenPoly_succ_succ (x a : ℕ → K) (m : ℕ) :
    thieleDenPoly x a (m + 2) =
      Polynomial.C (a (m + 2)) * thieleDenPoly x a (m + 1) +
        (Polynomial.X - Polynomial.C (x (m + 1))) * thieleDenPoly x a m := by
  simp [thieleDenPoly, thieleExtDenPoly]

theorem thieleNumPoly_succ (x a : ℕ → K) (m : ℕ) :
    thieleNumPoly x a (m + 1) =
      Polynomial.C (a (m + 1)) * thieleExtNumPoly x a (m + 2) +
        (Polynomial.X - Polynomial.C (x m)) * thieleExtNumPoly x a (m + 1) := by
  simp [thieleNumPoly, thieleExtNumPoly]

theorem thieleDenPoly_succ (x a : ℕ → K) (m : ℕ) :
    thieleDenPoly x a (m + 1) =
      Polynomial.C (a (m + 1)) * thieleExtDenPoly x a (m + 2) +
        (Polynomial.X - Polynomial.C (x m)) * thieleExtDenPoly x a (m + 1) := by
  simp [thieleDenPoly, thieleExtDenPoly]

/-- Projective value $C_m(z) = A_m(z) / B_m(z) \in K \cup \{\infty\}$ of the $m$-th Thiele
convergent at $z \in K$. -/
noncomputable def thielePolyQuot [DecidableEq K] (x a : ℕ → K) (m : ℕ) (z : K) : Option K :=
  if (thieleDenPoly x a m).eval z = 0 then none
  else some ((thieleNumPoly x a m).eval z / (thieleDenPoly x a m).eval z)

theorem thielePolyQuot_def [DecidableEq K] (x a : ℕ → K) (m : ℕ) (z : K) :
    thielePolyQuot x a m z =
      if (thieleDenPoly x a m).eval z = 0 then none
      else some ((thieleNumPoly x a m).eval z / (thieleDenPoly x a m).eval z) := by
  simp [thielePolyQuot]

/-- Field-valued evaluation $A_m(z) / B_m(z) \in K$ of the $m$-th Thiele convergent at $z$. -/
noncomputable def thieleConvergentEval (x a : ℕ → K) (m : ℕ) (z : K) : K :=
  (thieleNumPoly x a m).eval z / (thieleDenPoly x a m).eval z

theorem thieleConvergentEval_def (x a : ℕ → K) (m : ℕ) (z : K) :
    thieleConvergentEval x a m z =
      (thieleNumPoly x a m).eval z / (thieleDenPoly x a m).eval z := by
  simp [thieleConvergentEval]

/-- The $m$-th Thiele convergent as a rational function $A_m(X) / B_m(X) \in K(X)$. -/
noncomputable def thieleRatFunc (x a : ℕ → K) (m : ℕ) : RatFunc K :=
  algebraMap K[X] (RatFunc K) (thieleNumPoly x a m) /
    algebraMap K[X] (RatFunc K) (thieleDenPoly x a m)

theorem thieleRatFunc_def (x a : ℕ → K) (m : ℕ) :
    thieleRatFunc x a m =
      algebraMap K[X] (RatFunc K) (thieleNumPoly x a m) /
        algebraMap K[X] (RatFunc K) (thieleDenPoly x a m) := by
  simp [thieleRatFunc]

/-- Homogeneous Wallis numerator polynomial accepting projective inverse differences
$\varphi_i \in \mathrm{Option}\; K$, where `none` ($\infty$) represents projective coordinates
$[1 : 0]$ and leaves the convergent unchanged. -/
noncomputable def thieleHomNumPoly (x : ℕ → K) (φ : ℕ → Option K) : ℕ → K[X]
  | 0 => match φ 0 with | some c => Polynomial.C c | none => 1
  | 1 =>
    match φ 1 with
    | some c => Polynomial.C c * thieleHomNumPoly x φ 0 + (Polynomial.X - Polynomial.C (x 0))
    | none => thieleHomNumPoly x φ 0
  | m + 2 =>
    match φ (m + 2) with
    | some c =>
      Polynomial.C c * thieleHomNumPoly x φ (m + 1) +
        (Polynomial.X - Polynomial.C (x (m + 1))) * thieleHomNumPoly x φ m
    | none => thieleHomNumPoly x φ (m + 1)

/-- Homogeneous Wallis denominator polynomial accepting projective inverse differences
$\varphi_i \in \mathrm{Option}\; K$. -/
noncomputable def thieleHomDenPoly (x : ℕ → K) (φ : ℕ → Option K) : ℕ → K[X]
  | 0 => match φ 0 with | some _ => 1 | none => 0
  | 1 =>
    match φ 1 with
    | some c => Polynomial.C c * thieleHomDenPoly x φ 0
    | none => thieleHomDenPoly x φ 0
  | m + 2 =>
    match φ (m + 2) with
    | some c =>
      Polynomial.C c * thieleHomDenPoly x φ (m + 1) +
        (Polynomial.X - Polynomial.C (x (m + 1))) * thieleHomDenPoly x φ m
    | none => thieleHomDenPoly x φ (m + 1)

/-- Homogeneous $m$-th Thiele convergent in $K(X)$ for projective inverse differences
$\varphi : \mathbb{N} \to \mathrm{Option}\; K$. -/
noncomputable def thieleHomRatFunc (x : ℕ → K) (φ : ℕ → Option K) (m : ℕ) : RatFunc K :=
  algebraMap K[X] (RatFunc K) (thieleHomNumPoly x φ m) /
    algebraMap K[X] (RatFunc K) (thieleHomDenPoly x φ m)

theorem thieleHomRatFunc_def (x : ℕ → K) (φ : ℕ → Option K) (m : ℕ) :
    thieleHomRatFunc x φ m =
      algebraMap K[X] (RatFunc K) (thieleHomNumPoly x φ m) /
        algebraMap K[X] (RatFunc K) (thieleHomDenPoly x φ m) := by
  simp [thieleHomRatFunc]

theorem thieleHomRatFunc_succ_of_none (x : ℕ → K) (φ : ℕ → Option K) (j : ℕ)
    (hnone : φ (j + 1) = none) :
    thieleHomRatFunc x φ (j + 1) = thieleHomRatFunc x φ j := by
  cases j with
  | zero =>
    simp [thieleHomRatFunc, thieleHomNumPoly, thieleHomDenPoly, hnone]
  | succ k =>
    simp [thieleHomRatFunc, thieleHomNumPoly, thieleHomDenPoly, hnone]

theorem thieleHomNumPoly_eq_thieleNumPoly (x a : ℕ → K) (φ : ℕ → Option K) :
    ∀ m : ℕ, (∀ i ≤ m, φ i = some (a i)) → thieleHomNumPoly x φ m = thieleNumPoly x a m
  | 0, h => by simp [thieleHomNumPoly, h 0 le_rfl]
  | 1, h => by
    have h0 := h 0 (by omega)
    have h1 := h 1 le_rfl
    simp [thieleHomNumPoly, h0, h1]
  | m + 2, h => by
    have hm2 := h (m + 2) le_rfl
    have ih1 := thieleHomNumPoly_eq_thieleNumPoly x a φ (m + 1) (fun i hi ↦ h i (by omega))
    have ih0 := thieleHomNumPoly_eq_thieleNumPoly x a φ m (fun i hi ↦ h i (by omega))
    simp [thieleHomNumPoly, thieleNumPoly_succ_succ, hm2, ih1, ih0]

theorem thieleHomDenPoly_eq_thieleDenPoly (x a : ℕ → K) (φ : ℕ → Option K) :
    ∀ m : ℕ, (∀ i ≤ m, φ i = some (a i)) → thieleHomDenPoly x φ m = thieleDenPoly x a m
  | 0, h => by simp [thieleHomDenPoly, h 0 le_rfl]
  | 1, h => by
    have h0 := h 0 (by omega)
    have h1 := h 1 le_rfl
    simp [thieleHomDenPoly, h0, h1]
  | m + 2, h => by
    have hm2 := h (m + 2) le_rfl
    have ih1 := thieleHomDenPoly_eq_thieleDenPoly x a φ (m + 1) (fun i hi ↦ h i (by omega))
    have ih0 := thieleHomDenPoly_eq_thieleDenPoly x a φ m (fun i hi ↦ h i (by omega))
    simp [thieleHomDenPoly, thieleDenPoly_succ_succ, hm2, ih1, ih0]

/-- The Euler–Wallis determinant identity for Thiele convergents:
$A_j(X) B_{j+1}(X) - A_{j+1}(X) B_j(X) = (-1)^{j+1} \prod_{k=0}^j (X - x_k)$. -/
theorem thieleNumPoly_mul_denPoly_sub (x a : ℕ → K) :
    ∀ j : ℕ,
      thieleNumPoly x a j * thieleDenPoly x a (j + 1) -
        thieleNumPoly x a (j + 1) * thieleDenPoly x a j =
      (-1 : K[X]) ^ (j + 1) * ∏ k ∈ Finset.range (j + 1), (Polynomial.X - Polynomial.C (x k))
  | 0 => by
    simp only [thieleNumPoly_zero, thieleDenPoly_zero, thieleNumPoly_one, thieleDenPoly_one,
      Finset.range_one, Finset.prod_singleton, zero_add, pow_one]
    ring
  | j + 1 => by
    rw [thieleNumPoly_succ_succ, thieleDenPoly_succ_succ]
    have hstep :
        thieleNumPoly x a (j + 1) *
            (Polynomial.C (a (j + 2)) * thieleDenPoly x a (j + 1) +
              (Polynomial.X - Polynomial.C (x (j + 1))) * thieleDenPoly x a j) -
          (Polynomial.C (a (j + 2)) * thieleNumPoly x a (j + 1) +
              (Polynomial.X - Polynomial.C (x (j + 1))) * thieleNumPoly x a j) *
            thieleDenPoly x a (j + 1) =
        -(Polynomial.X - Polynomial.C (x (j + 1))) *
          (thieleNumPoly x a j * thieleDenPoly x a (j + 1) -
            thieleNumPoly x a (j + 1) * thieleDenPoly x a j) := by
      ring
    rw [hstep, thieleNumPoly_mul_denPoly_sub x a j,
      Finset.prod_range_succ (fun k ↦ Polynomial.X - Polynomial.C (x k)) (j + 1), pow_succ]
    ring

theorem thieleNumPoly_mul_denPoly_sub_ne_zero (x a : ℕ → K) (j : ℕ) :
    thieleNumPoly x a j * thieleDenPoly x a (j + 1) -
      thieleNumPoly x a (j + 1) * thieleDenPoly x a j ≠ 0 := by
  rw [thieleNumPoly_mul_denPoly_sub]
  refine mul_ne_zero (pow_ne_zero _ (by norm_num)) ?_
  exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ Polynomial.X_sub_C_ne_zero (x k)

theorem thieleDenPoly_ne_zero_or_succ_ne_zero (x a : ℕ → K) (j : ℕ) :
    thieleDenPoly x a j ≠ 0 ∨ thieleDenPoly x a (j + 1) ≠ 0 := by
  by_contra! h
  have hzero :
      thieleNumPoly x a j * thieleDenPoly x a (j + 1) -
        thieleNumPoly x a (j + 1) * thieleDenPoly x a j = 0 := by
    simp [h.1, h.2]
  exact thieleNumPoly_mul_denPoly_sub_ne_zero x a j hzero

/-- Consecutive Thiele convergents with finite inverse differences are distinct in $K(X)$ whenever
their denominators are nonzero. -/
theorem thieleRatFunc_ne_succ (x a : ℕ → K) (j : ℕ)
    (hb0 : thieleDenPoly x a j ≠ 0) (hb1 : thieleDenPoly x a (j + 1) ≠ 0) :
    thieleRatFunc x a j ≠ thieleRatFunc x a (j + 1) := by
  intro heq
  rw [thieleRatFunc_def, thieleRatFunc_def] at heq
  have hb0' : algebraMap K[X] (RatFunc K) (thieleDenPoly x a j) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).mpr hb0
  have hb1' : algebraMap K[X] (RatFunc K) (thieleDenPoly x a (j + 1)) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).mpr hb1
  rw [div_eq_div_iff hb0' hb1'] at heq
  have hpoly :
      thieleNumPoly x a j * thieleDenPoly x a (j + 1) =
        thieleNumPoly x a (j + 1) * thieleDenPoly x a j := by
    apply IsFractionRing.injective K[X] (RatFunc K)
    simpa only [map_mul] using heq
  exact thieleNumPoly_mul_denPoly_sub_ne_zero x a j (sub_eq_zero.mpr hpoly)

/-- At every evaluation point $z \notin \{x_0, \dots, x_j\}$, consecutive projective Thiele
convergents take distinct values in $K \cup \{\infty\}$. -/
theorem thielePolyQuot_ne_succ [DecidableEq K] (x a : ℕ → K) (j : ℕ) (z : K)
    (hz : ∀ k ≤ j, z ≠ x k) :
    thielePolyQuot x a j z ≠ thielePolyQuot x a (j + 1) z := by
  have hdet := congr_arg (Polynomial.eval z) (thieleNumPoly_mul_denPoly_sub x a j)
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_neg,
    Polynomial.eval_one, Polynomial.eval_prod, Polynomial.eval_X, Polynomial.eval_C] at hdet
  have hdet_ne :
      (thieleNumPoly x a j).eval z * (thieleDenPoly x a (j + 1)).eval z -
        (thieleNumPoly x a (j + 1)).eval z * (thieleDenPoly x a j).eval z ≠ 0 := by
    rw [hdet]
    refine mul_ne_zero (pow_ne_zero _ (by norm_num)) ?_
    refine Finset.prod_ne_zero_iff.mpr fun k hk ↦ ?_
    exact sub_ne_zero.mpr (hz k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))
  unfold thielePolyQuot
  by_cases h0 : (thieleDenPoly x a j).eval z = 0 <;>
    by_cases h1 : (thieleDenPoly x a (j + 1)).eval z = 0
  · simp [h0, h1] at hdet_ne
  · simp [h0, h1]
  · simp [h0, h1]
  · simp only [h0, h1, ↓reduceIte]
    intro heq
    have heq' :
        (thieleNumPoly x a j).eval z / (thieleDenPoly x a j).eval z =
          (thieleNumPoly x a (j + 1)).eval z / (thieleDenPoly x a (j + 1)).eval z :=
      Option.some.inj heq
    rw [div_eq_div_iff h0 h1] at heq'
    exact hdet_ne (sub_eq_zero.mpr heq')

end WallisPolynomials

section MatrixRepresentation

variable {K : Type*} [Field K]

/-- The $2 \times 2$ Wallis transfer matrix
$\begin{pmatrix} a & z - x_0 \\ 1 & 0 \end{pmatrix}$. -/
def thieleStepMatrix (a x₀ z : K) : Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => a
    | 0, 1 => z - x₀
    | 1, 0 => 1
    | 1, 1 => 0

@[simp]
theorem thieleStepMatrix_apply_zero_zero (a x₀ z : K) :
    thieleStepMatrix a x₀ z 0 0 = a := by
  simp [thieleStepMatrix]

@[simp]
theorem thieleStepMatrix_apply_zero_one (a x₀ z : K) :
    thieleStepMatrix a x₀ z 0 1 = z - x₀ := by
  simp [thieleStepMatrix]

@[simp]
theorem thieleStepMatrix_apply_one_zero (a x₀ z : K) :
    thieleStepMatrix a x₀ z 1 0 = 1 := by
  simp [thieleStepMatrix]

@[simp]
theorem thieleStepMatrix_apply_one_one (a x₀ z : K) :
    thieleStepMatrix a x₀ z 1 1 = 0 := by
  simp [thieleStepMatrix]

/-- Explicit inverse of `thieleStepMatrix a x₀ z` when $z \neq x_0$:
$\begin{pmatrix} 0 & 1 \\ (z - x_0)^{-1} & -a (z - x_0)^{-1} \end{pmatrix}$. -/
def thieleInvStepMatrix (a x₀ z : K) : Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 0
    | 0, 1 => 1
    | 1, 0 => (z - x₀)⁻¹
    | 1, 1 => -a * (z - x₀)⁻¹

@[simp]
theorem thieleInvStepMatrix_apply_zero_zero (a x₀ z : K) :
    thieleInvStepMatrix a x₀ z 0 0 = 0 := by
  simp [thieleInvStepMatrix]

@[simp]
theorem thieleInvStepMatrix_apply_zero_one (a x₀ z : K) :
    thieleInvStepMatrix a x₀ z 0 1 = 1 := by
  simp [thieleInvStepMatrix]

@[simp]
theorem thieleInvStepMatrix_apply_one_zero (a x₀ z : K) :
    thieleInvStepMatrix a x₀ z 1 0 = (z - x₀)⁻¹ := by
  simp [thieleInvStepMatrix]

@[simp]
theorem thieleInvStepMatrix_apply_one_one (a x₀ z : K) :
    thieleInvStepMatrix a x₀ z 1 1 = -a * (z - x₀)⁻¹ := by
  simp [thieleInvStepMatrix]

theorem thieleInvStepMatrix_mul_self (a x₀ z : K) (hz : z ≠ x₀) :
    thieleInvStepMatrix a x₀ z * thieleStepMatrix a x₀ z = 1 := by
  have hne : z - x₀ ≠ 0 := sub_ne_zero.mpr hz
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply,
      thieleInvStepMatrix_apply_zero_zero, thieleInvStepMatrix_apply_zero_one,
      thieleInvStepMatrix_apply_one_zero, thieleInvStepMatrix_apply_one_one,
      thieleStepMatrix_apply_zero_zero, thieleStepMatrix_apply_zero_one,
      thieleStepMatrix_apply_one_zero, thieleStepMatrix_apply_one_one,
      zero_mul, one_mul, mul_zero, zero_add, add_zero, neg_mul,
      Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero]
  · rw [mul_one, mul_comm _ a, add_neg_cancel]
  · exact inv_mul_cancel₀ hne

theorem thieleStepMatrix_mul_inv (a x₀ z : K) (hz : z ≠ x₀) :
    thieleStepMatrix a x₀ z * thieleInvStepMatrix a x₀ z = 1 := by
  have hne : z - x₀ ≠ 0 := sub_ne_zero.mpr hz
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply,
      thieleInvStepMatrix_apply_zero_zero, thieleInvStepMatrix_apply_zero_one,
      thieleInvStepMatrix_apply_one_zero, thieleInvStepMatrix_apply_one_one,
      thieleStepMatrix_apply_zero_zero, thieleStepMatrix_apply_zero_one,
      thieleStepMatrix_apply_one_zero, thieleStepMatrix_apply_one_one,
      zero_mul, one_mul, mul_zero, zero_add, add_zero,
      Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero]
  · exact mul_inv_cancel₀ hne
  · rw [mul_one, mul_comm (-a), ← mul_assoc, mul_inv_cancel₀ hne, one_mul, add_neg_cancel]

/-- Product $\prod_{k=0}^{m-1} M_k(z)$ of Wallis transfer matrices from left ($k=0$) to right
($k=m-1$). -/
def thieleMatrixProd (x a : ℕ → K) (z : K) : ℕ → Matrix (Fin 2) (Fin 2) K
  | 0 => 1
  | m + 1 => thieleMatrixProd x a z m * thieleStepMatrix (a m) (x m) z

@[simp]
theorem thieleMatrixProd_zero (x a : ℕ → K) (z : K) :
    thieleMatrixProd x a z 0 = 1 := by
  simp [thieleMatrixProd]

theorem thieleMatrixProd_succ (x a : ℕ → K) (z : K) (m : ℕ) :
    thieleMatrixProd x a z (m + 1) =
      thieleMatrixProd x a z m * thieleStepMatrix (a m) (x m) z := by
  simp [thieleMatrixProd]

/-- Reverse product $\prod_{k=m-1}^{0} M_k(z)^{-1}$ inverting `thieleMatrixProd`. -/
def thieleInvMatrixProd (x a : ℕ → K) (z : K) : ℕ → Matrix (Fin 2) (Fin 2) K
  | 0 => 1
  | m + 1 => thieleInvStepMatrix (a m) (x m) z * thieleInvMatrixProd x a z m

@[simp]
theorem thieleInvMatrixProd_zero (x a : ℕ → K) (z : K) :
    thieleInvMatrixProd x a z 0 = 1 := by
  simp [thieleInvMatrixProd]

theorem thieleInvMatrixProd_succ (x a : ℕ → K) (z : K) (m : ℕ) :
    thieleInvMatrixProd x a z (m + 1) =
      thieleInvStepMatrix (a m) (x m) z * thieleInvMatrixProd x a z m := by
  simp [thieleInvMatrixProd]

theorem thieleInvMatrixProd_mul_self (x a : ℕ → K) (z : K) :
    ∀ m : ℕ, (∀ k < m, z ≠ x k) →
      thieleInvMatrixProd x a z m * thieleMatrixProd x a z m = 1
  | 0, _ => by simp
  | m + 1, hz => by
    rw [thieleInvMatrixProd_succ, thieleMatrixProd_succ, ← Matrix.mul_assoc,
      Matrix.mul_assoc (thieleInvStepMatrix _ _ _),
      thieleInvMatrixProd_mul_self x a z m (fun k hk ↦ hz k (Nat.lt_succ_of_lt hk)),
      Matrix.mul_one]
    exact thieleInvStepMatrix_mul_self _ _ _ (hz m (Nat.lt_succ_self m))

/-- Explicit entries of the nonempty Wallis transfer matrix product $\prod_{k=0}^m M_k(z)$:
$\begin{pmatrix} A_m(z) & (z - x_m) A_{m-1}(z) \\ B_m(z) & (z - x_m) B_{m-1}(z) \end{pmatrix}$. -/
theorem thieleMatrixProd_succ_eq (x a : ℕ → K) (z : K) :
    ∀ m : ℕ,
      thieleMatrixProd x a z (m + 1) =
        Matrix.of fun i j ↦
          match i, j with
          | 0, 0 => (thieleExtNumPoly x a (m + 2)).eval z
          | 0, 1 => (z - x m) * (thieleExtNumPoly x a (m + 1)).eval z
          | 1, 0 => (thieleExtDenPoly x a (m + 2)).eval z
          | 1, 1 => (z - x m) * (thieleExtDenPoly x a (m + 1)).eval z
  | 0 => by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [thieleMatrixProd, thieleExtNumPoly, thieleExtDenPoly]
  | m + 1 => by
    rw [thieleMatrixProd_succ, thieleMatrixProd_succ_eq x a z m]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, thieleExtNumPoly, thieleExtDenPoly,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C] <;>
      ring

/-- The Wallis matrix product representation:
$\bigl(\prod_{k=0}^{m} M_k(z)\bigr) \binom{c}{1} = \binom{c A_{m}(z) + (z - x_{m}) A_{m-1}(z)}
{c B_{m}(z) + (z - x_{m}) B_{m-1}(z)}$. -/
theorem thieleMatrixProd_mul_vec (x a : ℕ → K) (z : K) (m : ℕ) (c : K) :
    thieleMatrixProd x a z (m + 1) *ᵥ ![c, 1] =
      ![c * (thieleExtNumPoly x a (m + 2)).eval z +
          (z - x m) * (thieleExtNumPoly x a (m + 1)).eval z,
        c * (thieleExtDenPoly x a (m + 2)).eval z +
          (z - x m) * (thieleExtDenPoly x a (m + 1)).eval z] := by
  rw [thieleMatrixProd_succ_eq]
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]

theorem thieleMatrixProd_mul_vec_eq_num_den (x a : ℕ → K) (z : K) (m : ℕ) :
    thieleMatrixProd x a z (m + 1) *ᵥ ![a (m + 1), 1] =
      ![(thieleNumPoly x a (m + 1)).eval z, (thieleDenPoly x a (m + 1)).eval z] := by
  rw [thieleMatrixProd_mul_vec, thieleNumPoly_succ, thieleDenPoly_succ]
  simp

/-- For any evaluation point $z \notin \{x_0, \dots, x_{m-1}\}$, the Wallis numerator $A_m(z)$ and
denominator $B_m(z)$ cannot both vanish. -/
theorem thieleNumPoly_denPoly_not_both_zero (x a : ℕ → K) (m : ℕ) (z : K)
    (hz : ∀ k < m, z ≠ x k) :
    (thieleNumPoly x a m).eval z ≠ 0 ∨ (thieleDenPoly x a m).eval z ≠ 0 := by
  cases m with
  | zero =>
    right
    simp
  | succ k =>
    by_contra! hboth
    have hprod := thieleMatrixProd_mul_vec_eq_num_den x a z k
    rw [hboth.1, hboth.2] at hprod
    have hinv := congr_arg (thieleInvMatrixProd x a z (k + 1) *ᵥ ·) hprod
    rw [Matrix.mulVec_mulVec, thieleInvMatrixProd_mul_self x a z (k + 1) hz,
      Matrix.one_mulVec] at hinv
    have h1 := congr_fun hinv 1
    simp [Matrix.mulVec, dotProduct] at h1

theorem thieleDenPoly_eval_ne_zero_of_not_both (x a : ℕ → K) (m : ℕ) (z : K)
    (hz : ∀ k < m, z ≠ x k)
    (himp : (thieleDenPoly x a m).eval z = 0 → (thieleNumPoly x a m).eval z = 0) :
    (thieleDenPoly x a m).eval z ≠ 0 := by
  intro hb
  rcases thieleNumPoly_denPoly_not_both_zero x a m z hz with ha | hb'
  · exact ha (himp hb)
  · exact hb' hb

end MatrixRepresentation

section LinearizedResiduals

variable {K : Type*} [Field K]

/-- Shifted linearized residual $R_{s-2}(z, y) = y B_{s-2}(z) - A_{s-2}(z)$. -/
noncomputable def thieleExtResidual (x a : ℕ → K) (s : ℕ) (z y : K) : K :=
  y * (thieleExtDenPoly x a s).eval z - (thieleExtNumPoly x a s).eval z

/-- Linearized residual $R_m(z, y) = y B_m(z) - A_m(z)$ ($m \ge 0$). -/
noncomputable def thieleResidual (x a : ℕ → K) (m : ℕ) (z y : K) : K :=
  y * (thieleDenPoly x a m).eval z - (thieleNumPoly x a m).eval z

theorem thieleResidual_def (x a : ℕ → K) (m : ℕ) (z y : K) :
    thieleResidual x a m z y =
      y * (thieleDenPoly x a m).eval z - (thieleNumPoly x a m).eval z := by
  simp [thieleResidual]

@[simp]
theorem thieleExtResidual_zero (x a : ℕ → K) (z y : K) :
    thieleExtResidual x a 0 z y = y := by
  simp [thieleExtResidual]

@[simp]
theorem thieleExtResidual_one (x a : ℕ → K) (z y : K) :
    thieleExtResidual x a 1 z y = -1 := by
  simp [thieleExtResidual]

@[simp]
theorem thieleExtResidual_add_two (x a : ℕ → K) (m : ℕ) (z y : K) :
    thieleExtResidual x a (m + 2) z y = thieleResidual x a m z y := by
  simp [thieleExtResidual, thieleResidual, thieleDenPoly, thieleNumPoly]

theorem thieleExtResidual_add_three (x a : ℕ → K) (m : ℕ) (z y : K) :
    thieleExtResidual x a (m + 3) z y =
      a (m + 1) * thieleExtResidual x a (m + 2) z y +
        (z - x m) * thieleExtResidual x a (m + 1) z y := by
  simp only [thieleExtResidual, thieleExtDenPoly, thieleExtNumPoly, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  ring

theorem thieleResidual_succ (x a : ℕ → K) (m : ℕ) (z y : K) :
    thieleResidual x a (m + 1) z y =
      a (m + 1) * thieleResidual x a m z y +
        (z - x m) * thieleExtResidual x a (m + 1) z y := by
  rw [← thieleExtResidual_add_two x a (m + 1), ← thieleExtResidual_add_two x a m]
  exact thieleExtResidual_add_three x a m z y

/-- Projective representation of row $m + 1$ of the inverse-difference table in terms of
linearized residuals: $\varphi_{m+1}[x_0, \dots, x_m, x_k]$ equals
$-(x_k - x_m) R_{m-1}(x_k, f_k) / R_m(x_k, f_k)$ in $K \cup \{\infty\}$. -/
theorem thieleInvDiff_succ_eq_extResidual_ratio [DecidableEq K] (x f a : ℕ → K) :
    ∀ m : ℕ,
      (∀ r ≤ m, thieleDiagInvDiff x f r = some (a r)) →
      ∀ k : ℕ, (∀ r ≤ m, x k ≠ x r) →
        thieleInvDiff x f (m + 1) k =
          if thieleResidual x a m (x k) (f k) = 0 then none
          else some (-(x k - x m) *
            thieleExtResidual x a (m + 1) (x k) (f k) /
              thieleResidual x a m (x k) (f k))
  | 0, hdiag, k, _ => by
    have h0 : thieleInvDiff x f 0 0 = some (a 0) := hdiag 0 le_rfl
    rw [thieleInvDiff_succ_of_some_some x f 0 k h0 (thieleInvDiff_zero x f k)]
    have hres0 : thieleResidual x a 0 (x k) (f k) = f k - a 0 := by
      simp [thieleResidual]
    have hres_m1 : thieleExtResidual x a 1 (x k) (f k) = -1 := thieleExtResidual_one x a _ _
    rw [hres0, hres_m1]
    by_cases hfk : f k = a 0
    · simp [hfk]
    · have hsub : f k - a 0 ≠ 0 := sub_ne_zero.mpr hfk
      simp only [hfk, hsub, ↓reduceIte, Option.some.injEq]
      ring
  | m + 1, hdiag, k, hx => by
    have hdiag' : ∀ r ≤ m, thieleDiagInvDiff x f r = some (a r) :=
      fun r hr ↦ hdiag r (Nat.le_succ_of_le hr)
    have hx' : ∀ r ≤ m, x k ≠ x r := fun r hr ↦ hx r (Nat.le_succ_of_le hr)
    have hrow_k := thieleInvDiff_succ_eq_extResidual_ratio x f a m hdiag' k hx'
    have ha_m1 : thieleInvDiff x f (m + 1) (m + 1) = some (a (m + 1)) :=
      hdiag (m + 1) le_rfl
    by_cases hden : thieleResidual x a m (x k) (f k) = 0
    · simp only [hden, ↓reduceIte] at hrow_k
      rw [thieleInvDiff_succ_of_some_none x f (m + 1) k ha_m1 hrow_k]
      have hnum_ne : thieleResidual x a (m + 1) (x k) (f k) ≠ 0 := by
        have hrec := thieleResidual_succ x a m (x k) (f k)
        rw [hden, mul_zero, zero_add] at hrec
        rw [hrec]
        refine mul_ne_zero (sub_ne_zero.mpr (hx m (Nat.le_succ m))) ?_
        intro hprev
        have hd0 : f k * (thieleDenPoly x a m).eval (x k) -
            (thieleNumPoly x a m).eval (x k) = 0 := by
          simpa [thieleResidual_def] using hden
        cases m with
        | zero =>
          rw [thieleExtResidual_one] at hprev
          norm_num at hprev
        | succ d =>
          rw [thieleExtResidual_add_two] at hprev
          have hd_prev : f k * (thieleDenPoly x a d).eval (x k) -
              (thieleNumPoly x a d).eval (x k) = 0 := by
            simpa [thieleResidual_def] using hprev
          have hdet_d := congr_arg (Polynomial.eval (x k)) (thieleNumPoly_mul_denPoly_sub x a d)
          simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
            Polynomial.eval_neg, Polynomial.eval_one, Polynomial.eval_prod, Polynomial.eval_X,
            Polynomial.eval_C] at hdet_d
          have hdet_d_ne :
              (thieleNumPoly x a d).eval (x k) * (thieleDenPoly x a (d + 1)).eval (x k) -
                (thieleNumPoly x a (d + 1)).eval (x k) * (thieleDenPoly x a d).eval (x k) ≠ 0 := by
            rw [hdet_d]
            refine mul_ne_zero (pow_ne_zero _ (by norm_num)) ?_
            refine Finset.prod_ne_zero_iff.mpr fun r hr ↦ ?_
            exact sub_ne_zero.mpr (hx r (by have := Finset.mem_range.mp hr; omega))
          have hboth :
              (thieleNumPoly x a d).eval (x k) = 0 ∧
                (thieleDenPoly x a d).eval (x k) = 0 := by
            by_cases hbd : (thieleDenPoly x a d).eval (x k) = 0
            · exact ⟨by linear_combination -hd_prev + f k * hbd, hbd⟩
            · exfalso
              apply hdet_d_ne
              linear_combination -(thieleDenPoly x a (d + 1)).eval (x k) * hd_prev +
                (thieleDenPoly x a d).eval (x k) * hd0
          rcases thieleNumPoly_denPoly_not_both_zero x a d (x k)
            (fun r hr ↦ hx r (by omega)) with hna | hnb
          · exact hna hboth.1
          · exact hnb hboth.2
      simp only [hnum_ne, ↓reduceIte, thieleExtResidual_add_two, hden, mul_zero, zero_div]
    · simp only [hden, ↓reduceIte] at hrow_k
      rw [thieleInvDiff_succ_of_some_some x f (m + 1) k ha_m1 hrow_k]
      have hrec := thieleResidual_succ x a m (x k) (f k)
      have hdiff_eq :
          -(x k - x m) * thieleExtResidual x a (m + 1) (x k) (f k) /
              thieleResidual x a m (x k) (f k) - a (m + 1) =
            -(thieleResidual x a (m + 1) (x k) (f k) /
              thieleResidual x a m (x k) (f k)) := by
        rw [hrec]
        field_simp [hden]
        ring
      by_cases hnum : thieleResidual x a (m + 1) (x k) (f k) = 0
      · have hb_eq :
            -(x k - x m) * thieleExtResidual x a (m + 1) (x k) (f k) /
              thieleResidual x a m (x k) (f k) = a (m + 1) := by
          rw [sub_eq_zero.mp (hdiff_eq.trans (by simp [hnum]))]
        simp only [hb_eq, hnum, ↓reduceIte]
      · have hb_ne :
            -(x k - x m) * thieleExtResidual x a (m + 1) (x k) (f k) /
              thieleResidual x a m (x k) (f k) ≠ a (m + 1) := by
          intro heq
          have h0 := hdiff_eq.symm.trans (sub_eq_zero.mpr heq)
          rcases div_eq_zero_iff.mp (neg_eq_zero.mp h0) with h1 | h2
          · exact hnum h1
          · exact hden h2
        simp only [hb_ne, hnum, ↓reduceIte, Option.some.injEq, thieleExtResidual_add_two]
        rw [hdiff_eq]
        field_simp [hden, hnum]

/-- Exact formula for $\varphi_{m+1}[x_0, \dots, x_m, x_k]$ ($m \ge 1$) in terms of consecutive
linearized residuals $R_{m-1}(x_k, f_k)$ and $R_m(x_k, f_k)$. -/
theorem thieleInvDiff_succ_eq_residual_ratio [DecidableEq K] (x f a : ℕ → K) (m : ℕ)
    (hm : 1 ≤ m) (hdiag : ∀ r ≤ m, thieleDiagInvDiff x f r = some (a r))
    (k : ℕ) (hx : ∀ r ≤ m, x k ≠ x r) :
    thieleInvDiff x f (m + 1) k =
      if thieleResidual x a m (x k) (f k) = 0 then none
      else some (-(x k - x m) *
        thieleResidual x a (m - 1) (x k) (f k) / thieleResidual x a m (x k) (f k)) := by
  have h := thieleInvDiff_succ_eq_extResidual_ratio x f a m hdiag k hx
  obtain ⟨d, rfl⟩ : ∃ d, m = d + 1 := ⟨m - 1, by omega⟩
  simpa only [Nat.add_sub_cancel, thieleExtResidual_add_two] using h

/-- When $\varphi_0[x_0], \dots, \varphi_m[x_0, \dots, x_m]$ are all finite and $x_0, \dots, x_m$
are pairwise distinct, the linearized residual $R_m(x_i, f_i) = f_i B_m(x_i) - A_m(x_i)$ vanishes
for every $i \le m$; consequently $A_m(x_i) / B_m(x_i) = f_i$ at every node $x_i$ ($i \le m$)
where $B_m(x_i) \neq 0$, and in particular at $i = m$ unconditionally. -/
theorem thieleConvergent_interpolates [DecidableEq K] (x f a : ℕ → K) (m : ℕ)
    (hx : ∀ i j, i ≤ m → j ≤ m → i ≠ j → x i ≠ x j)
    (hdiag : ∀ r ≤ m, thieleDiagInvDiff x f r = some (a r)) :
    (∀ i ≤ m, thieleResidual x a m (x i) (f i) = 0) ∧
    (thieleDenPoly x a m).eval (x m) ≠ 0 ∧
    (∀ i ≤ m, (thieleDenPoly x a m).eval (x i) ≠ 0 →
      thieleConvergentEval x a m (x i) = f i) := by
  have hres_all : ∀ n : ℕ,
      (∀ i j, i ≤ n → j ≤ n → i ≠ j → x i ≠ x j) →
      (∀ r ≤ n, thieleDiagInvDiff x f r = some (a r)) →
      ∀ i ≤ n, thieleResidual x a n (x i) (f i) = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hxn hdiagn i hi
      cases n with
      | zero =>
        have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
        subst hi0
        have ha0 : a 0 = f 0 := Option.some.inj (hdiagn 0 le_rfl).symm
        simp [thieleResidual, ha0]
      | succ m =>
        have hdiag_m : ∀ r ≤ m, thieleDiagInvDiff x f r = some (a r) :=
          fun r hr ↦ hdiagn r (Nat.le_succ_of_le hr)
        have hx_m : ∀ i j, i ≤ m → j ≤ m → i ≠ j → x i ≠ x j :=
          fun i j hi hj hij ↦ hxn i j (Nat.le_succ_of_le hi) (Nat.le_succ_of_le hj) hij
        rcases Nat.of_le_succ hi with him | rfl
        · have hrec := thieleResidual_succ x a m (x i) (f i)
          rw [ih m (Nat.lt_succ_self m) hx_m hdiag_m i him, mul_zero, zero_add] at hrec
          rw [hrec]
          rcases Nat.eq_or_lt_of_le him with rfl | hilt
          · simp
          · cases m with
            | zero => omega
            | succ d =>
              have hilt' : i ≤ d := Nat.lt_succ_iff.mp hilt
              have hx_d : ∀ i j, i ≤ d → j ≤ d → i ≠ j → x i ≠ x j :=
                fun i j hi hj hij ↦ hx_m i j (Nat.le_succ_of_le hi) (Nat.le_succ_of_le hj) hij
              have hdiag_d : ∀ r ≤ d, thieleDiagInvDiff x f r = some (a r) :=
                fun r hr ↦ hdiag_m r (Nat.le_succ_of_le hr)
              rw [thieleExtResidual_add_two, ih d (by omega) hx_d hdiag_d i hilt', mul_zero]
        · have ha_m1 : thieleInvDiff x f (m + 1) (m + 1) = some (a (m + 1)) :=
            hdiagn (m + 1) le_rfl
          cases m with
          | zero =>
            have h0 : thieleInvDiff x f 0 0 = some (a 0) := hdiagn 0 (by omega)
            rw [thieleInvDiff_succ_of_some_some x f 0 1 h0 (thieleInvDiff_zero x f 1)] at ha_m1
            by_cases hfeq : f 1 = a 0
            · simp [hfeq] at ha_m1
            · simp only [hfeq, ↓reduceIte, Option.some.injEq] at ha_m1
              rw [zero_add]
              simp only [thieleResidual, thieleDenPoly_one, thieleNumPoly_one, Polynomial.eval_add,
                Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
                ← ha_m1]
              have hsub : f 1 - a 0 ≠ 0 := sub_ne_zero.mpr hfeq
              field_simp [hsub]
              ring
          | succ d =>
            have hratio := thieleInvDiff_succ_eq_residual_ratio x f a (d + 1) (by omega) hdiag_m
              (d + 2) (fun r hr ↦ hxn (d + 2) r le_rfl (by omega) (by omega))
            rw [ha_m1] at hratio
            by_cases hden : thieleResidual x a (d + 1) (x (d + 2)) (f (d + 2)) = 0
            · simp [hden] at hratio
            · simp only [hden, ↓reduceIte, Option.some.injEq, Nat.add_sub_cancel] at hratio
              have hrec := thieleResidual_succ x a (d + 1) (x (d + 2)) (f (d + 2))
              rw [hrec, hratio, thieleExtResidual_add_two]
              field_simp [hden]
              ring
  have hres := hres_all m hx hdiag
  have hden_last : (thieleDenPoly x a m).eval (x m) ≠ 0 := by
    refine thieleDenPoly_eval_ne_zero_of_not_both x a m (x m)
      (fun k hk ↦ hx m k le_rfl (Nat.le_of_lt hk) (by omega)) ?_
    intro hb
    have hr := hres m le_rfl
    simp only [thieleResidual_def, hb, mul_zero, zero_sub, neg_eq_zero] at hr
    exact hr
  refine ⟨hres, hden_last, fun i hi hden_i ↦ ?_⟩
  unfold thieleConvergentEval
  rw [div_eq_iff hden_i]
  exact (sub_eq_zero.mp (hres i hi)).symm

end LinearizedResiduals

end PaperLib.NumericalAnalysis
