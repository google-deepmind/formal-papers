module

public import PaperLib.Analysis.OrthogonalPolynomials.GenLaguerre
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.HilbertBasis
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Associated Laguerre Polynomials, Orthonormality, and Christoffel--Darboux Kernel

This module specializes the generalized Laguerre polynomials `Polynomial.genLaguerre` and
`Polynomial.orthonormalLaguerrePoly` to integer parameter `d : ℕ`, developing the (under standard
Lean axioms) algebraic, differential, integrability, and `L²(0, ∞)` orthonormality theory of the
associated Laguerre polynomials `L_k^{(d)}(x)`, their orthonormal functions `φ_k`, the half-shifted
functions `ψ_k`, and the Christoffel--Darboux kernel `K_N^{(d)}(x, y)`.

## Main declarations

* `ProbabilityTheory.laguerrePoly`, `ProbabilityTheory.laguerrePolynomial`: associated Laguerre
  polynomials `L_k^{(d)}` of degree `k` and leading coefficient `(-1)^k / k!`, defined as
  specializations of `Polynomial.genLaguerre ℝ (d : ℝ) k`.
* `Polynomial.genLaguerre_natCast_eq_laguerrePolynomial`: bridge to `Polynomial.genLaguerre`.
* `ProbabilityTheory.laguerrePhi`, `ProbabilityTheory.laguerrePsi`,
  `ProbabilityTheory.laguerreCDKernel`, `ProbabilityTheory.laguerreRecCoeff`: orthonormal
  Laguerre functions, half-shifted functions, Christoffel--Darboux kernel, and recurrence
  coefficients.
* `ProbabilityTheory.edgeCenter`, `ProbabilityTheory.edgeScale`: soft-edge centering and scaling
  parameters satisfying the exact identity `a_N * σ^3 = μ^2`.
* `ProbabilityTheory.hasDerivAt_mul_laguerrePsi`: exact derivative ladder identity for
  `x * laguerrePsi d k x`.
* `ProbabilityTheory.integral_laguerrePhi_mul_Ioi`: `L²(0, ∞)` orthonormality of `laguerrePhi`.
* `ProbabilityTheory.christoffelDarboux_laguerre`: algebraic Christoffel--Darboux identity.
-/

public section

noncomputable section

open Filter MeasureTheory Polynomial Set
open scoped Topology

namespace ProbabilityTheory


/-! ### Canonical Associated Laguerre Polynomials and Functions -/

/-- Polynomial-ring representation of the associated Laguerre polynomial `L_k^{(d)}`,
defined as `Polynomial.genLaguerre ℝ (d : ℝ) k`. -/
def laguerrePolynomial (d k : ℕ) : Polynomial ℝ :=
  Polynomial.genLaguerre ℝ (d : ℝ) k

/-- Definitional expansion of `ProbabilityTheory.laguerrePolynomial`. -/
theorem laguerrePolynomial_def (d k : ℕ) :
    laguerrePolynomial d k =
      ∑ j ∈ Finset.range (k + 1),
        Polynomial.C ((-1 : ℝ) ^ j * (Nat.choose (k + d) (k - j) : ℝ) / (j.factorial : ℝ)) *
          Polynomial.X ^ j := by
  rw [laguerrePolynomial, Polynomial.genLaguerre_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show (d : ℝ) + (k : ℝ) = ((k + d : ℕ) : ℝ) by push_cast; ring, Ring.choose_natCast]

/-- The zeroth associated Laguerre polynomial in `Polynomial ℝ` is `1`. -/
@[simp]
theorem laguerrePolynomial_zero (d : ℕ) : laguerrePolynomial d 0 = 1 := by
  simp [laguerrePolynomial]

/-- Canonical associated Laguerre polynomial `L_k^{(d)}(x)` evaluated at `x : ℝ`. -/
def laguerrePoly (d k : ℕ) (x : ℝ) : ℝ :=
  (Polynomial.genLaguerre ℝ (d : ℝ) k).eval x

/-- Definitional expansion of `ProbabilityTheory.laguerrePoly`. -/
theorem laguerrePoly_def (d k : ℕ) (x : ℝ) :
    laguerrePoly d k x =
      ∑ j ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ j * (Nat.choose (k + d) (k - j) : ℝ) * x ^ j / (j.factorial : ℝ) := by
  rw [laguerrePoly, ← laguerrePolynomial, laguerrePolynomial_def]
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- The zeroth associated Laguerre polynomial is identically `1`. -/
@[simp]
theorem laguerrePoly_zero (d : ℕ) (x : ℝ) : laguerrePoly d 0 x = 1 := by
  simp [laguerrePoly]

/-- The first associated Laguerre polynomial is `d + 1 - x`. -/
theorem laguerrePoly_one (d : ℕ) (x : ℝ) : laguerrePoly d 1 x = (d : ℝ) + 1 - x := by
  simp [laguerrePoly, Polynomial.genLaguerre_one]

/-- Evaluation of `laguerrePolynomial d k` agrees with `laguerrePoly d k`. -/
@[simp]
theorem eval_laguerrePolynomial (d k : ℕ) (x : ℝ) :
    (laguerrePolynomial d k).eval x = laguerrePoly d k x := by rfl

/-- Exact coefficient formula for `laguerrePolynomial d k`. -/
theorem coeff_laguerrePolynomial (d k j : ℕ) :
    (laguerrePolynomial d k).coeff j =
      if j ≤ k then (-1 : ℝ) ^ j * (Nat.choose (k + d) (k - j) : ℝ) / (j.factorial : ℝ)
      else 0 := by
  rw [laguerrePolynomial, Polynomial.coeff_genLaguerre,
    show (d : ℝ) + (k : ℝ) = ((k + d : ℕ) : ℝ) by push_cast; ring, Ring.choose_natCast]

/-- `laguerrePolynomial d k` has degree `k`. -/
@[simp]
theorem natDegree_laguerrePolynomial (d k : ℕ) : (laguerrePolynomial d k).natDegree = k := by
  simp [laguerrePolynomial]

/-- `laguerrePolynomial d k` has leading coefficient `(-1)^k / k!`. -/
@[simp]
theorem leadingCoeff_laguerrePolynomial (d k : ℕ) :
    (laguerrePolynomial d k).leadingCoeff = (-1 : ℝ) ^ k / (k.factorial : ℝ) := by
  simp [laguerrePolynomial]

/-- Bridge to integer-parameter associated Laguerre polynomials
`ProbabilityTheory.laguerrePolynomial`:
`genLaguerre ℝ (d : ℝ) n = ProbabilityTheory.laguerrePolynomial d n`. -/
theorem _root_.Polynomial.genLaguerre_natCast_eq_laguerrePolynomial (d n : ℕ) :
    Polynomial.genLaguerre ℝ (d : ℝ) n = laguerrePolynomial d n := by
  rfl

/-- Recurrence coefficient `a_k = √(k (k + d))` for associated Laguerre functions. -/
def laguerreRecCoeff (d k : ℕ) : ℝ :=
  Real.sqrt ((k : ℝ) * ((k + d : ℕ) : ℝ))

/-- Definitional expansion of `ProbabilityTheory.laguerreRecCoeff`. -/
theorem laguerreRecCoeff_def (d k : ℕ) :
    laguerreRecCoeff d k = Real.sqrt ((k : ℝ) * ((k + d : ℕ) : ℝ)) := (rfl)

/-- `laguerreRecCoeff d 0 = 0`. -/
@[simp]
theorem laguerreRecCoeff_zero (d : ℕ) : laguerreRecCoeff d 0 = 0 := by
  simp [laguerreRecCoeff_def]

/-- Positivity of `laguerreRecCoeff d k` for `k ≥ 1`. -/
theorem laguerreRecCoeff_pos {d k : ℕ} (hk : 1 ≤ k) : 0 < laguerreRecCoeff d k := by
  rw [laguerreRecCoeff_def]
  have h1 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have h2 : (0 : ℝ) < ((k + d : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + d)
  exact Real.sqrt_pos.mpr (mul_pos h1 h2)

/-- Orthonormal associated Laguerre function `φ_k^{(d)}(x)`. -/
def laguerrePhi (d k : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt ((k.factorial : ℝ) / ((k + d).factorial : ℝ)) *
    x ^ ((d : ℝ) / 2) * Real.exp (-x / 2) * laguerrePoly d k x

/-- Definitional expansion of `ProbabilityTheory.laguerrePhi`. -/
theorem laguerrePhi_def (d k : ℕ) (x : ℝ) :
    laguerrePhi d k x =
      Real.sqrt ((k.factorial : ℝ) / ((k + d).factorial : ℝ)) *
        x ^ ((d : ℝ) / 2) * Real.exp (-x / 2) * laguerrePoly d k x := (rfl)

/-- Half-shifted associated Laguerre function `ψ_k^{(d)}(x) = x^{-1/2} φ_k^{(d)}(x)`. -/
def laguerrePsi (d k : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt ((k.factorial : ℝ) / ((k + d).factorial : ℝ)) *
    x ^ (((d : ℝ) - 1) / 2) * Real.exp (-x / 2) * laguerrePoly d k x

/-- Definitional expansion of `ProbabilityTheory.laguerrePsi`. -/
theorem laguerrePsi_def (d k : ℕ) (x : ℝ) :
    laguerrePsi d k x =
      Real.sqrt ((k.factorial : ℝ) / ((k + d).factorial : ℝ)) *
        x ^ (((d : ℝ) - 1) / 2) * Real.exp (-x / 2) * laguerrePoly d k x := (rfl)

/-- Christoffel--Darboux kernel `K_N^{(d)}(x, y) = ∑_{k < N} φ_k^{(d)}(x) φ_k^{(d)}(y)`. -/
def laguerreCDKernel (d N : ℕ) (x y : ℝ) : ℝ :=
  ∑ k ∈ Finset.range N, laguerrePhi d k x * laguerrePhi d k y

/-- Definitional expansion of `ProbabilityTheory.laguerreCDKernel`. -/
theorem laguerreCDKernel_def (d N : ℕ) (x y : ℝ) :
    laguerreCDKernel d N x y = ∑ k ∈ Finset.range N, laguerrePhi d k x * laguerrePhi d k y := (rfl)

/-- The empty Laguerre Christoffel--Darboux kernel vanishes. -/
@[simp]
theorem laguerreCDKernel_zero (d : ℕ) (x y : ℝ) : laguerreCDKernel d 0 x y = 0 := by
  simp [laguerreCDKernel_def]

/-- Symmetry of the Laguerre Christoffel--Darboux kernel. -/
theorem laguerreCDKernel_symm (d N : ℕ) (x y : ℝ) :
    laguerreCDKernel d N x y = laguerreCDKernel d N y x := by
  simp only [laguerreCDKernel_def]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Soft-edge center `μ_{N, d} = (√(N + d) + √N)^2`. -/
def edgeCenter (N d : ℕ) : ℝ :=
  (Real.sqrt ((N + d : ℕ) : ℝ) + Real.sqrt (N : ℝ)) ^ 2

/-- Definitional expansion of `ProbabilityTheory.edgeCenter`. -/
theorem edgeCenter_def (N d : ℕ) :
    edgeCenter N d = (Real.sqrt ((N + d : ℕ) : ℝ) + Real.sqrt (N : ℝ)) ^ 2 := (rfl)

/-- Positivity of `edgeCenter N d` for `N ≥ 1`. -/
theorem edgeCenter_pos {N d : ℕ} (hN : 1 ≤ N) : 0 < edgeCenter N d := by
  rw [edgeCenter_def]
  have : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hN)
  have : 0 ≤ Real.sqrt ((N + d : ℕ) : ℝ) := Real.sqrt_nonneg _
  positivity

/-- Soft-edge scaling width `σ_{N, d} = (√(N + d) + √N) ((N + d)^{-1/2} + N^{-1/2})^{1/3}`. -/
def edgeScale (N d : ℕ) : ℝ :=
  (Real.sqrt ((N + d : ℕ) : ℝ) + Real.sqrt (N : ℝ)) *
    (((N + d : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) + (N : ℝ) ^ (-(1 / 2 : ℝ))) ^ (1 / 3 : ℝ)

/-- Definitional expansion of `ProbabilityTheory.edgeScale`. -/
theorem edgeScale_def (N d : ℕ) :
    edgeScale N d =
      (Real.sqrt ((N + d : ℕ) : ℝ) + Real.sqrt (N : ℝ)) *
        (((N + d : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) + (N : ℝ) ^ (-(1 / 2 : ℝ))) ^ (1 / 3 : ℝ) := (rfl)

/-- Positivity of `edgeScale N d` for `N ≥ 1`. -/
theorem edgeScale_pos {N d : ℕ} (hN : 1 ≤ N) : 0 < edgeScale N d := by
  rw [edgeScale_def]
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hNdpos : (0 : ℝ) < ((N + d : ℕ) : ℝ) := by exact_mod_cast (show 0 < N + d by omega)
  exact mul_pos (by positivity) (Real.rpow_pos_of_pos (by positivity) _)

/-- Exact scaling identity `a_N * σ_{N, d}^3 = μ_{N, d}^2` for all `N ≥ 1`. -/
theorem edgeScale_cube_mul_recCoeff {N d : ℕ} (hN : 1 ≤ N) :
    laguerreRecCoeff d N * (edgeScale N d) ^ 3 = (edgeCenter N d) ^ 2 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hNdpos : (0 : ℝ) < ((N + d : ℕ) : ℝ) := by exact_mod_cast (show 0 < N + d by omega)
  set a : ℝ := Real.sqrt ((N + d : ℕ) : ℝ)
  set b : ℝ := Real.sqrt (N : ℝ)
  have ha : 0 < a := Real.sqrt_pos.mpr hNdpos
  have hb : 0 < b := Real.sqrt_pos.mpr hNpos
  have hinv_a : ((N + d : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) = a⁻¹ := by
    rw [Real.rpow_neg hNdpos.le, ← Real.sqrt_eq_rpow]
  have hinv_b : (N : ℝ) ^ (-(1 / 2 : ℝ)) = b⁻¹ := by
    rw [Real.rpow_neg hNpos.le, ← Real.sqrt_eq_rpow]
  have hcub : ((a⁻¹ + b⁻¹) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = a⁻¹ + b⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  rw [laguerreRecCoeff_def, Real.sqrt_mul hNpos.le, mul_comm, edgeScale_def, edgeCenter_def,
    hinv_a, hinv_b, mul_pow, hcub]
  field_simp [ha.ne', hb.ne']; ring

/-! ### Exact Algebraic and Differential Identities -/

private lemma mul_rpow_self {x p : ℝ} (hx : 0 < x) : x * x ^ p = x ^ (p + 1) := by
  calc x * x ^ p = x ^ (1 : ℝ) * x ^ p := by rw [Real.rpow_one]
    _ = x ^ (1 + p) := (Real.rpow_add hx 1 p).symm
    _ = x ^ (p + 1) := by congr 1; ring

/-- Exact derivative of the associated Laguerre polynomial:
`d/dx L_k^{(d)}(x) = -L_{k-1}^{(d+1)}(x)` for `k ≥ 1`, and `0` for `k = 0`. -/
theorem hasDerivAt_laguerrePoly (d k : ℕ) (x : ℝ) :
    HasDerivAt (laguerrePoly d k) (if k = 0 then 0 else -laguerrePoly (d + 1) (k - 1) x) x := by
  have hd : HasDerivAt (fun t ↦ (laguerrePolynomial d k).eval t)
      ((laguerrePolynomial d k).derivative.eval x) x :=
    (laguerrePolynomial d k).hasDerivAt x
  have hfun : (fun t ↦ (laguerrePolynomial d k).eval t) = laguerrePoly d k := rfl
  rw [hfun] at hd
  cases k with
  | zero => simpa [laguerrePolynomial_zero] using hd
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, laguerrePoly, Nat.cast_add,
      Nat.cast_one]
    simpa [laguerrePolynomial, Polynomial.derivative_genLaguerre_succ] using hd

/-- Exact differential-shift identity:
`x * (-L_k^{(d+1)}(x)) = (k + 1) L_{k+1}^{(d)}(x) - (k + 1 + d) L_k^{(d)}(x)`. -/
theorem mul_neg_laguerrePoly_succ (d k : ℕ) (x : ℝ) :
    x * (-laguerrePoly (d + 1) k x) =
      ((k + 1 : ℕ) : ℝ) * laguerrePoly d (k + 1) x -
        ((k + 1 + d : ℕ) : ℝ) * laguerrePoly d k x := by
  have h := congrArg (Polynomial.eval x)
    (Polynomial.X_mul_derivative_genLaguerre_succ ℝ (d : ℝ) k)
  rw [Polynomial.derivative_genLaguerre_succ] at h
  simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_neg, Polynomial.eval_sub,
    Polynomial.eval_C] at h
  simp only [laguerrePoly]
  push_cast
  linear_combination h

/-- Exact three-term recurrence for associated Laguerre polynomials `L_k^{(d)}(x)`. -/
theorem laguerrePoly_recurrence (d k : ℕ) (x : ℝ) :
    ((k + 2 : ℕ) : ℝ) * laguerrePoly d (k + 2) x =
      ((2 * (k + 1) + d + 1 : ℕ) : ℝ) * laguerrePoly d (k + 1) x -
        x * laguerrePoly d (k + 1) x -
        ((k + 1 + d : ℕ) : ℝ) * laguerrePoly d k x := by
  have h := congrArg (Polynomial.eval x) (Polynomial.genLaguerre_mul_add_two ℝ (d : ℝ) k)
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X] at h
  simp only [laguerrePoly]
  push_cast
  linear_combination h

private lemma sqrt_fac_ratio_succ (d k : ℕ) :
    laguerreRecCoeff d (k + 1) *
        Real.sqrt (((k + 1).factorial : ℝ) / ((k + 1 + d).factorial : ℝ)) =
      ((k + 1 : ℕ) : ℝ) * Real.sqrt ((k.factorial : ℝ) / ((k + d).factorial : ℝ)) := by
  have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hkd1 : (0 : ℝ) < ((k + 1 + d : ℕ) : ℝ) := by positivity
  rw [laguerreRecCoeff_def, ← Real.sqrt_mul (by positivity), Nat.factorial_succ, Nat.cast_mul,
    show k + 1 + d = (k + d).succ by omega, Nat.factorial_succ, Nat.cast_mul]
  have hrat : ((k + 1 : ℕ) : ℝ) * ((k + d + 1 : ℕ) : ℝ) *
      (((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) / (((k + d + 1 : ℕ) : ℝ) * ((k + d).factorial : ℝ))) =
      ((k + 1 : ℕ) : ℝ) ^ 2 * ((k.factorial : ℝ) / ((k + d).factorial : ℝ)) := by
    field_simp [(by positivity : ((k + d + 1 : ℕ) : ℝ) ≠ 0)]
  rw [hrat, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hk1.le]

private lemma sqrt_fac_ratio_pred (d k : ℕ) :
    laguerreRecCoeff d (k + 1) * Real.sqrt ((k.factorial : ℝ) / ((k + d).factorial : ℝ)) =
      ((k + 1 + d : ℕ) : ℝ) *
        Real.sqrt (((k + 1).factorial : ℝ) / ((k + 1 + d).factorial : ℝ)) := by
  have hkd1 : (0 : ℝ) < ((k + 1 + d : ℕ) : ℝ) := by positivity
  rw [laguerreRecCoeff_def, ← Real.sqrt_mul (by positivity), Nat.factorial_succ, Nat.cast_mul,
    show k + 1 + d = (k + d).succ by omega, Nat.factorial_succ, Nat.cast_mul]
  have hrat : ((k + 1 : ℕ) : ℝ) * ((k + d + 1 : ℕ) : ℝ) *
      ((k.factorial : ℝ) / ((k + d).factorial : ℝ)) =
      ((k + d + 1 : ℕ) : ℝ) ^ 2 *
        (((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) /
          (((k + d + 1 : ℕ) : ℝ) * ((k + d).factorial : ℝ))) := by
    field_simp [(by positivity : ((k + d + 1 : ℕ) : ℝ) ≠ 0)]
  rw [hrat, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

/-- Three-term recurrence for the orthonormal associated Laguerre functions `φ_k^{(d)}(x)`. -/
theorem laguerrePhi_recurrence (d k : ℕ) (x : ℝ) :
    x * laguerrePhi d k x =
      ((2 * k + d + 1 : ℕ) : ℝ) * laguerrePhi d k x -
        laguerreRecCoeff d (k + 1) * laguerrePhi d (k + 1) x -
        laguerreRecCoeff d k * laguerrePhi d (k - 1) x := by
  cases k with
  | zero =>
    simp only [laguerreRecCoeff_zero, zero_mul, sub_zero, mul_zero, zero_add,
      laguerrePhi_def, laguerrePoly_zero, mul_one, laguerrePoly_one]
    have h1 := sqrt_fac_ratio_succ d 0
    simp only [Nat.zero_add, Nat.cast_one, one_mul] at h1
    push_cast
    linear_combination (x ^ ((d : ℝ) / 2) * Real.exp (-x / 2) * ((d : ℝ) + 1 - x)) * h1
  | succ k =>
    simp only [Nat.add_sub_cancel, laguerrePhi_def]
    have h1 := sqrt_fac_ratio_succ d (k + 1)
    have h2 := sqrt_fac_ratio_pred d k
    have hrec := laguerrePoly_recurrence d k x
    set w : ℝ := x ^ ((d : ℝ) / 2) * Real.exp (-x / 2)
    set c1 : ℝ := Real.sqrt (((k + 1).factorial : ℝ) / ((k + 1 + d).factorial : ℝ))
    have hadd1 : k + 1 + 1 = k + 2 := by omega
    rw [hadd1] at h1
    push_cast at h1 h2 hrec ⊢
    linear_combination
      (w * laguerrePoly d (k + 2) x) * h1 + (w * laguerrePoly d k x) * h2 + (c1 * w) * hrec

/-- Exact derivative ladder identity for `x * laguerrePsi d k x` at any `x > 0`. -/
theorem hasDerivAt_mul_laguerrePsi (d k : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t ↦ t * laguerrePsi d k t)
      ((1 / 2 : ℝ) * (laguerreRecCoeff d (k + 1) * laguerrePsi d (k + 1) x -
        laguerreRecCoeff d k * laguerrePsi d (k - 1) x)) x := by
  have hpow_id : ∀ {t : ℝ}, 0 < t → t * t ^ (((d : ℝ) - 1) / 2) = t ^ (((d : ℝ) + 1) / 2) :=
    fun ht ↦ by rw [mul_rpow_self ht]; congr 1; ring
  have heq : (fun t ↦ t * laguerrePsi d k t) =ᶠ[nhds x]
      fun t ↦ Real.sqrt ((k.factorial : ℝ) / ((k + d).factorial : ℝ)) *
        (t ^ (((d : ℝ) + 1) / 2) * Real.exp (-t / 2) * laguerrePoly d k t) := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    rw [laguerrePsi_def]
    linear_combination
      (Real.sqrt ((k.factorial : ℝ) / ((k + d).factorial : ℝ)) *
        Real.exp (-t / 2) * laguerrePoly d k t) * hpow_id ht
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq
  have hd_pow : HasDerivAt (fun t : ℝ ↦ t ^ (((d : ℝ) + 1) / 2))
      ((((d : ℝ) + 1) / 2) * x ^ (((d : ℝ) - 1) / 2)) x := by
    have h := Real.hasDerivAt_rpow_const (p := ((d : ℝ) + 1) / 2) (Or.inl hx.ne')
    convert h using 2; ring_nf
  have hd_exp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t / 2))
      (-(1 / 2 : ℝ) * Real.exp (-x / 2)) x := by
    have h : HasDerivAt (fun t : ℝ ↦ -t / 2) (-(1 / 2 : ℝ)) x := by
      have h0 : HasDerivAt (fun t : ℝ ↦ -t / 2) (-1 / 2 : ℝ) x :=
        (hasDerivAt_id x).neg.div_const (2 : ℝ)
      simpa [neg_div] using h0
    simpa [mul_comm] using h.exp
  have hprod := (((hd_pow.mul hd_exp).mul (hasDerivAt_laguerrePoly d k x)).const_mul
    (Real.sqrt ((k.factorial : ℝ) / ((k + d).factorial : ℝ))))
  convert hprod using 1
  simp only [Pi.mul_apply]
  have hpowx : x ^ (((d : ℝ) + 1) / 2) = x * x ^ (((d : ℝ) - 1) / 2) := (hpow_id hx).symm
  cases k with
  | zero =>
    simp only [laguerreRecCoeff_zero, zero_mul, sub_zero, ↓reduceIte, mul_zero, add_zero,
      laguerrePsi_def, laguerrePoly_zero, laguerrePoly_one, mul_one, Nat.zero_add]
    have h1 := sqrt_fac_ratio_succ d 0
    simp only [Nat.zero_add, Nat.cast_one, one_mul] at h1
    rw [hpowx]
    linear_combination (1 / 2 * x ^ (((d : ℝ) - 1) / 2) * Real.exp (-x / 2) *
      ((d : ℝ) + 1 - x)) * h1
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, laguerrePsi_def]
    have h1 := sqrt_fac_ratio_succ d (k + 1)
    have h2 := sqrt_fac_ratio_pred d k
    have hmul := mul_neg_laguerrePoly_succ d k x
    have hrec := laguerrePoly_recurrence d k x
    have hadd1 : k + 1 + 1 = k + 2 := by omega
    rw [hadd1] at h1
    rw [hpowx]
    set w : ℝ := x ^ (((d : ℝ) - 1) / 2) * Real.exp (-x / 2)
    set c1 : ℝ := Real.sqrt (((k + 1).factorial : ℝ) / ((k + 1 + d).factorial : ℝ))
    push_cast at h1 h2 hmul hrec ⊢
    linear_combination
      (1 / 2 * w * laguerrePoly d (k + 2) x) * h1 -
      (1 / 2 * w * laguerrePoly d k x) * h2 +
      (1 / 2 * c1 * w) * hrec - (c1 * w) * hmul

/-! ### Integrability, Boundary Decay, and `L²(0, ∞)` Orthonormality -/

private lemma integrableOn_rpow_mul_exp_neg_Ioi {p c : ℝ} (hp : -1 < p) (hc : 0 < c) :
    IntegrableOn (fun x : ℝ ↦ x ^ p * Real.exp (-c * x)) (Set.Ioi (0 : ℝ)) volume := by
  have hg : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * u ^ ((p + 1) - 1)) (Set.Ioi 0) volume :=
    Real.GammaIntegral_convergent (by linarith)
  have h1 : IntegrableOn (fun u : ℝ ↦ u ^ p * Real.exp (-u)) (Set.Ioi 0) volume :=
    hg.congr_fun (fun u _ ↦ by rw [add_sub_cancel_right, mul_comm]) measurableSet_Ioi
  have hcomp : IntegrableOn (fun x : ℝ ↦ (c * x) ^ p * Real.exp (-(c * x)))
      (Set.Ioi (0 : ℝ)) volume :=
    (integrableOn_Ioi_comp_mul_left_iff (fun u : ℝ ↦ u ^ p * Real.exp (-u)) 0 hc).mpr
      (by simpa using h1)
  have hmul : IntegrableOn (fun x : ℝ ↦ c ^ (-p) * ((c * x) ^ p * Real.exp (-(c * x))))
      (Set.Ioi (0 : ℝ)) volume := hcomp.const_mul (c ^ (-p))
  refine hmul.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
  dsimp only
  have hx0 : 0 < x := hx
  rw [Real.mul_rpow hc.le hx0.le, ← mul_assoc, ← mul_assoc, ← Real.rpow_add hc, neg_add_cancel,
    Real.rpow_zero, one_mul, neg_mul]

/-- `laguerrePsi d k` is integrable on `(0, ∞)` for every `d ≥ 1` and `k : ℕ`. -/
theorem integrableOn_laguerrePsi_Ioi {d : ℕ} (hd : 1 ≤ d) (k : ℕ) :
    IntegrableOn (laguerrePsi d k) (Set.Ioi (0 : ℝ)) volume := by
  have heq : ∀ x ∈ Set.Ioi (0 : ℝ), laguerrePsi d k x =
      ∑ j ∈ Finset.range (k + 1),
        (Real.sqrt ((k.factorial : ℝ) / ((k + d).factorial : ℝ)) *
          ((-1 : ℝ) ^ j * (Nat.choose (k + d) (k - j) : ℝ) / (j.factorial : ℝ))) *
          (x ^ (((d : ℝ) - 1) / 2 + (j : ℝ)) * Real.exp (-(1 / 2 : ℝ) * x)) := by
    intro x hx
    have hx0 : 0 < x := hx
    simp only [laguerrePsi_def, laguerrePoly_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.rpow_add hx0, Real.rpow_natCast,
      show Real.exp (-x / 2) = Real.exp (-(1 / 2 : ℝ) * x) by congr 1; ring]; ring
  refine IntegrableOn.congr_fun ?_ (fun x hx ↦ (heq x hx).symm) measurableSet_Ioi
  refine integrable_finsetSum _ fun j _ ↦ (integrableOn_rpow_mul_exp_neg_Ioi
    (p := ((d : ℝ) - 1) / 2 + j) (c := 1 / 2) ?_ (by norm_num)).const_mul _
  have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  linarith [Nat.cast_nonneg (α := ℝ) j]

/-- Scaled products `t ^ m * φ_j(t x) * φ_k(t y)` are integrable on `(0, ∞)` for `x, y > 0`. -/
theorem integrableOn_pow_mul_laguerrePhi_mul_scaled_Ioi (d j k m : ℕ) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) :
    IntegrableOn (fun t : ℝ ↦ t ^ m * (laguerrePhi d j (t * x) * laguerrePhi d k (t * y)))
      (Set.Ioi (0 : ℝ)) volume := by
  have hpoly : ∀ t ∈ Set.Ioi (0 : ℝ),
      t ^ m * (laguerrePhi d j (t * x) * laguerrePhi d k (t * y)) =
        ∑ r ∈ Finset.range (j + 1), ∑ l ∈ Finset.range (k + 1),
          (Real.sqrt ((j.factorial : ℝ) / ((j + d).factorial : ℝ)) *
            Real.sqrt ((k.factorial : ℝ) / ((k + d).factorial : ℝ)) *
            x ^ ((d : ℝ) / 2) * y ^ ((d : ℝ) / 2) *
            ((-1 : ℝ) ^ r * (Nat.choose (j + d) (j - r) : ℝ) * x ^ r / (r.factorial : ℝ)) *
            ((-1 : ℝ) ^ l * (Nat.choose (k + d) (k - l) : ℝ) * y ^ l / (l.factorial : ℝ))) *
            (t ^ ((m + d + r + l : ℕ) : ℝ) * Real.exp (-((x + y) / 2) * t)) := by
    intro t ht
    have ht0 : 0 < t := ht
    rw [laguerrePhi_def, laguerrePhi_def, laguerrePoly_def, laguerrePoly_def]
    have hprod :
        t ^ m * (Real.sqrt ((j.factorial : ℝ) / ((j + d).factorial : ℝ)) * (t * x) ^ ((d : ℝ) / 2) *
            Real.exp (-(t * x) / 2) * (∑ r ∈ Finset.range (j + 1),
              (-1 : ℝ) ^ r * (Nat.choose (j + d) (j - r) : ℝ) * (t * x) ^ r / (r.factorial : ℝ)) *
          (Real.sqrt ((k.factorial : ℝ) / ((k + d).factorial : ℝ)) * (t * y) ^ ((d : ℝ) / 2) *
            Real.exp (-(t * y) / 2) * (∑ l ∈ Finset.range (k + 1),
              (-1 : ℝ) ^ l * (Nat.choose (k + d) (k - l) : ℝ) * (t * y) ^ l / (l.factorial : ℝ)))) =
        (t ^ m * Real.sqrt ((j.factorial : ℝ) / ((j + d).factorial : ℝ)) *
          Real.sqrt ((k.factorial : ℝ) / ((k + d).factorial : ℝ)) *
          (t * x) ^ ((d : ℝ) / 2) * (t * y) ^ ((d : ℝ) / 2) *
          (Real.exp (-(t * x) / 2) * Real.exp (-(t * y) / 2))) *
          ((∑ r ∈ Finset.range (j + 1),
              (-1 : ℝ) ^ r * (Nat.choose (j + d) (j - r) : ℝ) * (t * x) ^ r / (r.factorial : ℝ)) *
           (∑ l ∈ Finset.range (k + 1),
              (-1 : ℝ) ^ l * (Nat.choose (k + d) (k - l) : ℝ) * (t * y) ^ l /
                (l.factorial : ℝ))) := by
      ring
    rw [hprod, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Real.mul_rpow ht0.le hx.le, Real.mul_rpow ht0.le hy.le, mul_pow, mul_pow,
      Real.rpow_natCast, pow_add, pow_add, pow_add]
    have htd : t ^ ((d : ℝ) / 2) * t ^ ((d : ℝ) / 2) = t ^ d := by
      rw [← Real.rpow_add ht0, add_halves, Real.rpow_natCast]
    have hexp : Real.exp (-(t * x) / 2) * Real.exp (-(t * y) / 2) =
        Real.exp (-((x + y) / 2) * t) := by rw [← Real.exp_add]; congr 1; ring
    rw [← htd, ← hexp]; ring
  refine IntegrableOn.congr_fun ?_ (fun t ht ↦ (hpoly t ht).symm) measurableSet_Ioi
  refine integrable_finsetSum _ fun r _ ↦ integrable_finsetSum _ fun l _ ↦ ?_
  exact (integrableOn_rpow_mul_exp_neg_Ioi (p := ((m + d + r + l : ℕ) : ℝ)) (c := (x + y) / 2)
    (by linarith [Nat.cast_nonneg (α := ℝ) (m + d + r + l)]) (by positivity)).const_mul _

/-- Products `x ^ m * laguerrePhi d j x * laguerrePhi d k x` are integrable on `(0, ∞)`. -/
theorem integrableOn_pow_mul_laguerrePhi_mul_Ioi (d j k m : ℕ) :
    IntegrableOn (fun x : ℝ ↦ x ^ m * (laguerrePhi d j x * laguerrePhi d k x))
      (Set.Ioi (0 : ℝ)) volume := by
  simpa using integrableOn_pow_mul_laguerrePhi_mul_scaled_Ioi d j k m zero_lt_one zero_lt_one

/-- Integrability of `laguerrePhi d j * laguerrePhi d k` on `(0, ∞)`. -/
theorem integrableOn_laguerrePhi_mul_Ioi (d j k : ℕ) :
    IntegrableOn (fun x : ℝ ↦ laguerrePhi d j x * laguerrePhi d k x) (Set.Ioi (0 : ℝ)) volume := by
  simpa using integrableOn_pow_mul_laguerrePhi_mul_Ioi d j k 0

/-- Vanishing of `x * laguerrePsi d k x` as `x → 0⁺` for `d ≥ 1`. -/
theorem tendsto_mul_laguerrePsi_zero {d : ℕ} (hd : 1 ≤ d) (k : ℕ) :
    Tendsto (fun x : ℝ ↦ x * laguerrePsi d k x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have heq : (fun x : ℝ ↦ x * laguerrePsi d k x) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      fun x ↦ Real.sqrt ((k.factorial : ℝ) / ((k + d).factorial : ℝ)) *
        x ^ (((d : ℝ) + 1) / 2) * Real.exp (-x / 2) * laguerrePoly d k x := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [laguerrePsi_def]
    have hpow : x * x ^ (((d : ℝ) - 1) / 2) = x ^ (((d : ℝ) + 1) / 2) := by
      rw [mul_rpow_self hx]; congr 1; ring
    linear_combination
      (Real.sqrt ((k.factorial : ℝ) / ((k + d).factorial : ℝ)) *
        Real.exp (-x / 2) * laguerrePoly d k x) * hpow
  refine Tendsto.congr' heq.symm ?_
  have hp : (0 : ℝ) < ((d : ℝ) + 1) / 2 := by positivity
  have h1 : Tendsto (fun x : ℝ ↦ x ^ (((d : ℝ) + 1) / 2)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h := (Real.continuous_rpow_const hp.le).continuousAt (x := (0 : ℝ)) |>.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa [Real.zero_rpow hp.ne'] using h
  have h2 : Tendsto (fun x : ℝ ↦ Real.exp (-x / 2)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have hc : Continuous (fun x : ℝ ↦ Real.exp (-x / 2)) := by fun_prop
    simpa using hc.continuousAt (x := (0 : ℝ)) |>.tendsto.mono_left nhdsWithin_le_nhds
  have h3 : Tendsto (laguerrePoly d k) (nhdsWithin 0 (Set.Ioi 0)) (nhds (laguerrePoly d k 0)) := by
    have hc : Continuous (laguerrePoly d k) := by
      rw [show laguerrePoly d k = fun x ↦ (laguerrePolynomial d k).eval x from
        funext fun x ↦ (eval_laguerrePolynomial d k x).symm]
      exact (laguerrePolynomial d k).continuous
    exact hc.continuousAt (x := (0 : ℝ)) |>.tendsto.mono_left nhdsWithin_le_nhds
  simpa using (((tendsto_const_nhds.mul h1).mul h2).mul h3)

/-- Vanishing of `x * laguerrePsi d k x` as `x → +∞`. -/
theorem tendsto_mul_laguerrePsi_atTop (d k : ℕ) :
    Tendsto (fun x : ℝ ↦ x * laguerrePsi d k x) atTop (nhds 0) := by
  have heq : (fun x : ℝ ↦ x * laguerrePsi d k x) =ᶠ[atTop]
      fun x ↦ ∑ j ∈ Finset.range (k + 1),
        (Real.sqrt ((k.factorial : ℝ) / ((k + d).factorial : ℝ)) *
          ((-1 : ℝ) ^ j * (Nat.choose (k + d) (k - j) : ℝ) / (j.factorial : ℝ))) *
          (x ^ (((d : ℝ) + 1) / 2 + (j : ℝ)) * Real.exp (-(1 / 2 : ℝ) * x)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    simp only [laguerrePsi_def, laguerrePoly_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hpow : x * x ^ (((d : ℝ) - 1) / 2) * x ^ j = x ^ (((d : ℝ) + 1) / 2 + (j : ℝ)) := by
      rw [Real.rpow_add hx, Real.rpow_natCast, mul_rpow_self hx]; congr 2; ring
    rw [show Real.exp (-x / 2) = Real.exp (-(1 / 2 : ℝ) * x) by congr 1; ring, ← hpow]; ring
  refine Tendsto.congr' heq.symm ?_
  rw [show (0 : ℝ) = ∑ _j ∈ Finset.range (k + 1), (0 : ℝ) by simp]
  refine tendsto_finsetSum _ fun j _ ↦ ?_
  simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
    (((d : ℝ) + 1) / 2 + (j : ℝ)) (1 / 2) (by norm_num)).const_mul _

/-- **`L²(0, ∞)` orthonormality of the associated Laguerre functions `laguerrePhi`**. -/
theorem integral_laguerrePhi_mul_Ioi (d j k : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ), laguerrePhi d j x * laguerrePhi d k x = if j = k then 1 else 0 := by
  have hr : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hgam := Polynomial.integral_orthonormalLaguerrePoly_mul_gammaMeasure hr one_pos j k
  rw [TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi hr one_pos] at hgam
  have hfac_d : Real.Gamma ((d : ℝ) + 1) = (d.factorial : ℝ) := Real.Gamma_nat_eq_factorial d
  have hcoef (n : ℕ) :
      ((-1 : ℝ) ^ n / Real.sqrt (Ring.choose ((n : ℝ) + ((d : ℝ) + 1) - 1) n)) =
        (-1 : ℝ) ^ n * Real.sqrt (d.factorial : ℝ) *
          Real.sqrt ((n.factorial : ℝ) / ((n + d).factorial : ℝ)) := by
    have hch : Ring.choose ((n : ℝ) + ((d : ℝ) + 1) - 1) n = (Nat.choose (n + d) n : ℝ) := by
      rw [show (n : ℝ) + ((d : ℝ) + 1) - 1 = ((n + d : ℕ) : ℝ) by push_cast; ring,
        Ring.choose_natCast]
    have hbin : (Nat.choose (n + d) n : ℝ) =
        ((n + d).factorial : ℝ) / ((n.factorial : ℝ) * (d.factorial : ℝ)) := by
      have h := Nat.choose_mul_factorial_mul_factorial (show n ≤ n + d by omega)
      rw [show n + d - n = d by omega] at h
      have h' : (Nat.choose (n + d) n : ℝ) * (n.factorial : ℝ) * (d.factorial : ℝ) =
          ((n + d).factorial : ℝ) := by exact_mod_cast h
      have hf1 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have hf2 : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
      field_simp [hf1, hf2]
      linarith
    rw [hch, hbin, Real.sqrt_div (by positivity), Real.sqrt_div (by positivity),
      Real.sqrt_mul (by positivity)]
    have hfd : Real.sqrt (d.factorial : ℝ) ≠ 0 :=
      (Real.sqrt_pos.mpr (by positivity)).ne'
    have hfn : Real.sqrt (n.factorial : ℝ) ≠ 0 :=
      (Real.sqrt_pos.mpr (by positivity)).ne'
    have hfnd : Real.sqrt ((n + d).factorial : ℝ) ≠ 0 :=
      (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hfd, hfn, hfnd]
  have hintegrand : ∀ x ∈ Set.Ioi (0 : ℝ),
      (1 ^ ((d : ℝ) + 1) / Real.Gamma ((d : ℝ) + 1) * x ^ ((d : ℝ) + 1 - 1) *
          Real.exp (-(1 * x))) •
        ((Polynomial.orthonormalLaguerrePoly ((d : ℝ) + 1) 1 j).eval x *
          (Polynomial.orthonormalLaguerrePoly ((d : ℝ) + 1) 1 k).eval x) =
      ((-1 : ℝ) ^ j * (-1 : ℝ) ^ k) * (laguerrePhi d j x * laguerrePhi d k x) := by
    intro x hx
    have hx0 : 0 < x := hx
    simp only [smul_eq_mul, Real.one_rpow, one_div, one_mul, add_sub_cancel_right, hfac_d,
      Polynomial.orthonormalLaguerrePoly_def, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_comp, Polynomial.eval_X, hcoef]
    rw [laguerrePhi_def, laguerrePhi_def, laguerrePoly, laguerrePoly]
    have hxd : x ^ (d : ℝ) = x ^ ((d : ℝ) / 2) * x ^ ((d : ℝ) / 2) := by
      rw [← Real.rpow_add hx0, add_halves]
    have hexp : Real.exp (-x) = Real.exp (-x / 2) * Real.exp (-x / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have hdsq : Real.sqrt (d.factorial : ℝ) * Real.sqrt (d.factorial : ℝ) = (d.factorial : ℝ) :=
      Real.mul_self_sqrt (by positivity)
    have hfd : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
    set pj : ℝ := (Polynomial.genLaguerre ℝ (d : ℝ) j).eval x
    set pk : ℝ := (Polynomial.genLaguerre ℝ (d : ℝ) k).eval x
    calc (d.factorial : ℝ)⁻¹ * x ^ (d : ℝ) * Real.exp (-x) *
          (((-1 : ℝ) ^ j * Real.sqrt (d.factorial : ℝ) *
              Real.sqrt ((j.factorial : ℝ) / ((j + d).factorial : ℝ)) * pj) *
            ((-1 : ℝ) ^ k * Real.sqrt (d.factorial : ℝ) *
              Real.sqrt ((k.factorial : ℝ) / ((k + d).factorial : ℝ)) * pk))
        = ((d.factorial : ℝ)⁻¹ * (Real.sqrt (d.factorial : ℝ) * Real.sqrt (d.factorial : ℝ))) *
            ((-1 : ℝ) ^ j * (-1 : ℝ) ^ k) *
            (Real.sqrt ((j.factorial : ℝ) / ((j + d).factorial : ℝ)) * x ^ ((d : ℝ) / 2) *
              Real.exp (-x / 2) * pj *
            (Real.sqrt ((k.factorial : ℝ) / ((k + d).factorial : ℝ)) * x ^ ((d : ℝ) / 2) *
              Real.exp (-x / 2) * pk)) := by
          rw [hxd, hexp]; ring
      _ = ((-1 : ℝ) ^ j * (-1 : ℝ) ^ k) *
            ((Real.sqrt ((j.factorial : ℝ) / ((j + d).factorial : ℝ)) * x ^ ((d : ℝ) / 2) *
                Real.exp (-x / 2) * pj) *
              (Real.sqrt ((k.factorial : ℝ) / ((k + d).factorial : ℝ)) * x ^ ((d : ℝ) / 2) *
                Real.exp (-x / 2) * pk)) := by
          rw [hdsq, inv_mul_cancel₀ hfd, one_mul]
  rw [setIntegral_congr_fun measurableSet_Ioi hintegrand, integral_const_mul] at hgam
  by_cases hjk : j = k
  · subst hjk
    have hsign : (-1 : ℝ) ^ j * (-1 : ℝ) ^ j = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    simpa [hsign] using hgam
  · simp only [hjk, ↓reduceIte] at hgam ⊢
    exact (mul_eq_zero.mp hgam).resolve_left
      (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num)))

/-! ### Christoffel--Darboux Identities -/

/-- Algebraic Christoffel--Darboux identity for `laguerreCDKernel`. -/
theorem christoffelDarboux_laguerre (d : ℕ) {N : ℕ} (hN : 1 ≤ N) (x y : ℝ) :
    (x - y) * laguerreCDKernel d N x y =
      laguerreRecCoeff d N *
        (laguerrePhi d (N - 1) x * laguerrePhi d N y -
          laguerrePhi d N x * laguerrePhi d (N - 1) y) := by
  have hterm (k : ℕ) :
      (x - y) * (laguerrePhi d k x * laguerrePhi d k y) =
        laguerreRecCoeff d (k + 1) *
            (laguerrePhi d k x * laguerrePhi d (k + 1) y -
              laguerrePhi d (k + 1) x * laguerrePhi d k y) -
          laguerreRecCoeff d k *
            (laguerrePhi d (k - 1) x * laguerrePhi d k y -
              laguerrePhi d k x * laguerrePhi d (k - 1) y) := by
    linear_combination
      laguerrePhi d k y * laguerrePhi_recurrence d k x -
      laguerrePhi d k x * laguerrePhi_recurrence d k y
  rw [laguerreCDKernel_def, Finset.mul_sum]
  induction N with
  | zero => omega
  | succ m ih =>
    rw [Finset.sum_range_succ, hterm m]
    cases m with
    | zero => simp [laguerreRecCoeff_zero]
    | succ m =>
      have hprev := ih (Nat.succ_pos m)
      simp only [Nat.add_sub_cancel] at hprev ⊢
      linarith


end ProbabilityTheory
