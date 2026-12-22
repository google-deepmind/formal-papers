module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.List.TFAE
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.TFAE

/-!
# Continuous $L^2$ Least-Squares Approximation and Orthogonal Bases

Continuous $L^2([a, b])$ least-squares approximation for basis families `φ : Fin m → ℝ → ℝ`
on compact intervals `[a, b]`: error functional and coordinate derivatives, quadratic expansion,
normal equations `TFAE`, positive-definiteness and uniqueness under linear independence, the
`[0, 1]` monomial Hilbert matrix, orthogonal basis diagonalization and `Fin.snoc` / `Fin.castSucc`
incremental updates, and separation witnesses.

## Main declarations

* `MeasureTheory.l2Approx`, `MeasureTheory.l2ApproxError`, `MeasureTheory.IsL2LeastSquaresCoeff`,
  `MeasureTheory.gramMatrix`, `MeasureTheory.momentVec`,
  `MeasureTheory.hasDerivAt_l2ApproxError_update`, `MeasureTheory.deriv_l2ApproxError_update`,
  `MeasureTheory.l2ApproxError_add_sub`, `MeasureTheory.l2ApproxError_eq_add_of_mulVec_eq`,
  `MeasureTheory.isL2LeastSquaresCoeff_tfae`,
  `MeasureTheory.posDef_gramMatrix_iff_linearIndependent`,
  `MeasureTheory.existsUnique_isL2LeastSquaresCoeff`
* `MeasureTheory.monomialBasis`, `MeasureTheory.gramMatrix_monomialBasis`,
  `MeasureTheory.momentVec_id_monomialBasis`, `MeasureTheory.integral_pow_succ_unit`,
  `MeasureTheory.posDef_gramMatrix_monomialBasis`,
  `MeasureTheory.gramMatrix_monomialBasis_zero_zero_ne`
* `MeasureTheory.PairwiseL2OrthogonalOn`,
  `MeasureTheory.PairwiseL2OrthogonalOn.gramMatrix_eq_diagonal`, `MeasureTheory.orthogonalL2Coeff`,
  `MeasureTheory.isL2LeastSquaresCoeff_iff_eq_orthogonalL2Coeff`,
  `MeasureTheory.l2Approx_snoc_orthogonalL2Coeff`,
  `MeasureTheory.l2Approx_fin_succ_orthogonalL2Coeff`,
  `MeasureTheory.l2ApproxError_snoc_orthogonalL2Coeff`
* `MeasureTheory.pairwiseL2OrthogonalOn_shiftedLegendre`,
  `MeasureTheory.gramMatrix_shiftedLegendre_diag`,
  `MeasureTheory.isL2LeastSquaresCoeff_sq_shiftedLegendre`,
  `MeasureTheory.not_pairwiseL2OrthogonalOn_monomialBasis_two`,
  `MeasureTheory.not_isL2LeastSquaresCoeff_monomialBasis_two_zero`
-/

public section

open Filter
open scoped Matrix Polynomial

namespace MeasureTheory

section Defs

variable {m : ℕ}

/-- The linear combination `∑ i, c i * φ i x` of basis functions `φ : Fin m → ℝ → ℝ`. -/
def l2Approx (φ : Fin m → ℝ → ℝ) (c : Fin m → ℝ) (x : ℝ) : ℝ :=
  ∑ i : Fin m, c i * φ i x

/-- Definitional expansion of `MeasureTheory.l2Approx`. -/
theorem l2Approx_def (φ : Fin m → ℝ → ℝ) (c : Fin m → ℝ) (x : ℝ) :
    l2Approx φ c x = ∑ i : Fin m, c i * φ i x := by rfl

@[simp, grind =] theorem l2Approx_zero_coeff (φ : Fin m → ℝ → ℝ) (x : ℝ) :
    l2Approx φ 0 x = 0 := by simp [l2Approx]

@[simp, grind =]
theorem l2Approx_add_coeff (φ : Fin m → ℝ → ℝ) (c d : Fin m → ℝ) (x : ℝ) :
    l2Approx φ (c + d) x = l2Approx φ c x + l2Approx φ d x := by
  simp [l2Approx, add_mul, Finset.sum_add_distrib]

@[simp, grind =]
theorem l2Approx_neg_coeff (φ : Fin m → ℝ → ℝ) (c : Fin m → ℝ) (x : ℝ) :
    l2Approx φ (-c) x = -l2Approx φ c x := by simp [l2Approx, Finset.sum_neg_distrib]

@[simp, grind =]
theorem l2Approx_sub_coeff (φ : Fin m → ℝ → ℝ) (c d : Fin m → ℝ) (x : ℝ) :
    l2Approx φ (c - d) x = l2Approx φ c x - l2Approx φ d x := by simp [sub_eq_add_neg]

@[simp, grind =]
theorem l2Approx_smul_coeff (φ : Fin m → ℝ → ℝ) (r : ℝ) (c : Fin m → ℝ)
    (x : ℝ) : l2Approx φ (r • c) x = r * l2Approx φ c x := by
  simp [l2Approx, mul_assoc, Finset.mul_sum]

/-- Continuity of `l2Approx φ c` on `s` when each `φ i` is continuous on `s`. -/
theorem continuousOn_l2Approx {φ : Fin m → ℝ → ℝ} {s : Set ℝ}
    (hφ : ∀ i, ContinuousOn (φ i) s) (c : Fin m → ℝ) : ContinuousOn (l2Approx φ c) s := by
  have hsum : ContinuousOn (fun x ↦ ∑ i : Fin m, c i * φ i x) s := continuousOn_finsetSum
    (f := fun i x ↦ c i * φ i x) Finset.univ fun i _ ↦ continuousOn_const.mul (hφ i)
  convert hsum using 1; ext x; exact l2Approx_def φ c x

/-- Squared continuous $L^2([a, b])$ error `∫ x in a..b, (f x - l2Approx φ c x) ^ 2`. -/
noncomputable def l2ApproxError (a b : ℝ) (f : ℝ → ℝ) (φ : Fin m → ℝ → ℝ)
    (c : Fin m → ℝ) : ℝ :=
  ∫ x in a..b, (f x - l2Approx φ c x) ^ 2

/-- Definitional formula for `MeasureTheory.l2ApproxError`. -/
theorem l2ApproxError_def (a b : ℝ) (f : ℝ → ℝ) (φ : Fin m → ℝ → ℝ)
    (c : Fin m → ℝ) :
    l2ApproxError a b f φ c = ∫ x in a..b, (f x - l2Approx φ c x) ^ 2 := by rfl

@[simp, grind =] theorem l2ApproxError_self (a : ℝ) (f : ℝ → ℝ) (φ : Fin m → ℝ → ℝ)
    (c : Fin m → ℝ) : l2ApproxError a a f φ c = 0 := by simp [l2ApproxError]

/-- Evaluating `l2ApproxError` at `0` yields `∫ x in a..b, f x ^ 2`. -/
theorem l2ApproxError_zero_coeff (a b : ℝ) (f : ℝ → ℝ) (φ : Fin m → ℝ → ℝ) :
    l2ApproxError a b f φ 0 = ∫ x in a..b, f x ^ 2 := by simp [l2ApproxError]

/-- On `a ≤ b`, `MeasureTheory.l2ApproxError` is nonnegative. -/
theorem l2ApproxError_nonneg {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ)
    (φ : Fin m → ℝ → ℝ) (c : Fin m → ℝ) : 0 ≤ l2ApproxError a b f φ c :=
  intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _

/-- Predicate asserting that `c : Fin m → ℝ` globally minimizes `l2ApproxError a b f φ`. -/
def IsL2LeastSquaresCoeff (a b : ℝ) (f : ℝ → ℝ) (φ : Fin m → ℝ → ℝ)
    (c : Fin m → ℝ) : Prop :=
  ∀ c' : Fin m → ℝ, l2ApproxError a b f φ c ≤ l2ApproxError a b f φ c'

/-- Definitional unfolding of `MeasureTheory.IsL2LeastSquaresCoeff`. -/
theorem isL2LeastSquaresCoeff_def (a b : ℝ) (f : ℝ → ℝ) (φ : Fin m → ℝ → ℝ)
    (c : Fin m → ℝ) :
    IsL2LeastSquaresCoeff a b f φ c ↔
      ∀ c' : Fin m → ℝ, l2ApproxError a b f φ c ≤ l2ApproxError a b f φ c' := Iff.rfl

@[simp, grind =]
theorem isL2LeastSquaresCoeff_iff {a b : ℝ} {f : ℝ → ℝ} {φ : Fin m → ℝ → ℝ}
    {c : Fin m → ℝ} : IsL2LeastSquaresCoeff a b f φ c ↔
      ∀ c' : Fin m → ℝ, l2ApproxError a b f φ c ≤ l2ApproxError a b f φ c' := Iff.rfl

/-- The `m × m` $L^2([a, b])$ Gram matrix `(i, k) ↦ ∫ x in a..b, φ i x * φ k x`. -/
noncomputable def gramMatrix (a b : ℝ) (φ : Fin m → ℝ → ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i k ↦ ∫ x in a..b, φ i x * φ k x

/-- Definitional formula for `MeasureTheory.gramMatrix`. -/
theorem gramMatrix_def (a b : ℝ) (φ : Fin m → ℝ → ℝ) :
    gramMatrix a b φ = Matrix.of fun i k ↦ ∫ x in a..b, φ i x * φ k x := by rfl

@[simp, grind =] theorem gramMatrix_apply (a b : ℝ) (φ : Fin m → ℝ → ℝ) (i k : Fin m) :
    gramMatrix a b φ i k = ∫ x in a..b, φ i x * φ k x := by rfl

@[simp, grind =] theorem gramMatrix_self (a : ℝ) (φ : Fin m → ℝ → ℝ) :
    gramMatrix a a φ = 0 := by ext i k; simp [gramMatrix_apply]

@[simp, grind =] theorem gramMatrix_transpose (a b : ℝ) (φ : Fin m → ℝ → ℝ) :
    (gramMatrix a b φ)ᵀ = gramMatrix a b φ := by ext i k; simp [gramMatrix_apply, mul_comm]

/-- Over `ℝ`, `MeasureTheory.gramMatrix` is Hermitian. -/
theorem gramMatrix_isHermitian (a b : ℝ) (φ : Fin m → ℝ → ℝ) :
    (gramMatrix a b φ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact gramMatrix_transpose a b φ

/-- Diagonal entries of `MeasureTheory.gramMatrix` on `a ≤ b` are nonnegative. -/
theorem gramMatrix_diag_nonneg {a b : ℝ} (hab : a ≤ b) (φ : Fin m → ℝ → ℝ)
    (i : Fin m) : 0 ≤ gramMatrix a b φ i i :=
  intervalIntegral.integral_nonneg hab fun x _ ↦ mul_self_nonneg (φ i x)

/-- The $L^2([a, b])$ moment vector `i ↦ ∫ x in a..b, f x * φ i x`. -/
noncomputable def momentVec (a b : ℝ) (f : ℝ → ℝ) (φ : Fin m → ℝ → ℝ)
    (i : Fin m) : ℝ :=
  ∫ x in a..b, f x * φ i x

/-- Definitional formula for `MeasureTheory.momentVec`. -/
theorem momentVec_def (a b : ℝ) (f : ℝ → ℝ) (φ : Fin m → ℝ → ℝ) :
    momentVec a b f φ = fun i ↦ ∫ x in a..b, f x * φ i x := by rfl

theorem momentVec_apply (a b : ℝ) (f : ℝ → ℝ) (φ : Fin m → ℝ → ℝ) (i : Fin m) :
    momentVec a b f φ i = ∫ x in a..b, f x * φ i x := by rfl

@[simp, grind =] theorem momentVec_self (a : ℝ) (f : ℝ → ℝ) (φ : Fin m → ℝ → ℝ) :
    momentVec a a f φ = 0 := by ext i; simp [momentVec_apply]

@[simp, grind =] theorem momentVec_zero_fun (a b : ℝ) (φ : Fin m → ℝ → ℝ) :
    momentVec a b 0 φ = 0 := by ext i; simp [momentVec_apply]

end Defs

section NormalEquations

variable {a b : ℝ} {f : ℝ → ℝ} {m : ℕ} {φ : Fin m → ℝ → ℝ}

/-- Bilinear evaluation `d ⬝ᵥ (gramMatrix a b φ *ᵥ c)` as an integral of `l2Approx`. -/
theorem dotProduct_gramMatrix_mulVec (hab : a ≤ b)
    (hφ : ∀ i, ContinuousOn (φ i) (Set.Icc a b)) (d c : Fin m → ℝ) :
    dotProduct d (gramMatrix a b φ *ᵥ c) = ∫ x in a..b, l2Approx φ d x * l2Approx φ c x := by
  have hint (i k : Fin m) :
      IntervalIntegrable (fun x ↦ (d i * c k) * (φ i x * φ k x)) volume a b :=
    (continuousOn_const.mul ((hφ i).mul (hφ k))).intervalIntegrable_of_Icc hab
  have hsum (i : Fin m) : IntervalIntegrable
      (fun x ↦ ∑ k : Fin m, (d i * c k) * (φ i x * φ k x)) volume a b :=
    (continuousOn_finsetSum (f := fun k x ↦ (d i * c k) * (φ i x * φ k x)) Finset.univ
      fun k _ ↦ continuousOn_const.mul ((hφ i).mul (hφ k))).intervalIntegrable_of_Icc hab
  have heq : (fun x ↦ l2Approx φ d x * l2Approx φ c x) =
      fun x ↦ ∑ i : Fin m, ∑ k : Fin m, (d i * c k) * (φ i x * φ k x) := by
    ext x; rw [l2Approx_def, l2Approx_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [heq, intervalIntegral.integral_finsetSum fun i _ ↦ hsum i]
  simp only [dotProduct, Matrix.mulVec, gramMatrix_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [intervalIntegral.integral_finsetSum fun k _ ↦ hint i k, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [intervalIntegral.integral_const_mul]; ring

/-- Quadratic form `d ⬝ᵥ (gramMatrix a b φ *ᵥ d) = ∫ x in a..b, (l2Approx φ d x) ^ 2`. -/
theorem dotProduct_gramMatrix_mulVec_self (hab : a ≤ b)
    (hφ : ∀ i, ContinuousOn (φ i) (Set.Icc a b)) (d : Fin m → ℝ) :
    dotProduct d (gramMatrix a b φ *ᵥ d) = ∫ x in a..b, (l2Approx φ d x) ^ 2 := by
  simpa only [sq] using dotProduct_gramMatrix_mulVec hab hφ d d

/-- For `a ≤ b` and continuous basis functions on `Set.Icc a b`, `gramMatrix a b φ` is
positive semidefinite. -/
theorem gramMatrix_posSemidef (hab : a ≤ b) (hφ : ∀ i, ContinuousOn (φ i) (Set.Icc a b)) :
    (gramMatrix a b φ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (gramMatrix_isHermitian a b φ) fun d ↦ ?_
  rw [star_trivial, dotProduct_gramMatrix_mulVec_self hab hφ]
  exact intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _

private lemma dotProduct_momentVec (hab : a ≤ b) (hf : ContinuousOn f (Set.Icc a b))
    (hφ : ∀ i, ContinuousOn (φ i) (Set.Icc a b)) (d : Fin m → ℝ) :
    dotProduct d (momentVec a b f φ) = ∫ x in a..b, f x * l2Approx φ d x := by
  have hint (i : Fin m) : IntervalIntegrable (fun x ↦ d i * (f x * φ i x)) volume a b :=
    (continuousOn_const.mul (hf.mul (hφ i))).intervalIntegrable_of_Icc hab
  have heq : (fun x ↦ f x * l2Approx φ d x) = fun x ↦ ∑ i : Fin m, d i * (f x * φ i x) := by
    ext x; simp only [l2Approx_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [heq, intervalIntegral.integral_finsetSum fun i _ ↦ hint i]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [momentVec_apply, intervalIntegral.integral_const_mul]

/-- **Quadratic difference formula** for `MeasureTheory.l2ApproxError` under `c + d`. -/
theorem l2ApproxError_add_sub (hab : a ≤ b) (hf : ContinuousOn f (Set.Icc a b))
    (hφ : ∀ i, ContinuousOn (φ i) (Set.Icc a b)) (c d : Fin m → ℝ) :
    l2ApproxError a b f φ (c + d) - l2ApproxError a b f φ c =
      2 * dotProduct d (gramMatrix a b φ *ᵥ c - momentVec a b f φ) +
        ∫ x in a..b, (l2Approx φ d x) ^ 2 := by
  have hc_c := continuousOn_l2Approx hφ c
  have hd_c := continuousOn_l2Approx hφ d
  have hfc : IntervalIntegrable (fun x ↦ (f x - l2Approx φ c x) ^ 2) volume a b :=
    ((hf.sub hc_c).pow 2).intervalIntegrable_of_Icc hab
  have hfd : IntervalIntegrable (fun x ↦ (f x - l2Approx φ (c + d) x) ^ 2) volume a b :=
    ((hf.sub (continuousOn_l2Approx hφ (c + d))).pow 2).intervalIntegrable_of_Icc hab
  have hdc : IntervalIntegrable (fun x ↦ l2Approx φ d x * l2Approx φ c x) volume a b :=
    (hd_c.mul hc_c).intervalIntegrable_of_Icc hab
  have hfd' : IntervalIntegrable (fun x ↦ f x * l2Approx φ d x) volume a b :=
    (hf.mul hd_c).intervalIntegrable_of_Icc hab
  have hd2 : IntervalIntegrable (fun x ↦ (l2Approx φ d x) ^ 2) volume a b :=
    (hd_c.pow 2).intervalIntegrable_of_Icc hab
  have hcross : IntervalIntegrable
      (fun x ↦ 2 * (l2Approx φ d x * l2Approx φ c x - f x * l2Approx φ d x)) volume a b :=
    (continuousOn_const.mul ((hd_c.mul hc_c).sub (hf.mul hd_c))).intervalIntegrable_of_Icc hab
  have hid : (fun x ↦ (f x - l2Approx φ (c + d) x) ^ 2 - (f x - l2Approx φ c x) ^ 2) =
      fun x ↦ 2 * (l2Approx φ d x * l2Approx φ c x - f x * l2Approx φ d x) +
        (l2Approx φ d x) ^ 2 := by ext x; rw [l2Approx_add_coeff]; ring
  rw [l2ApproxError_def, l2ApproxError_def, ← intervalIntegral.integral_sub hfd hfc, hid,
    intervalIntegral.integral_add hcross hd2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub hdc hfd', ← dotProduct_gramMatrix_mulVec hab hφ d c,
    ← dotProduct_momentVec hab hf hφ d, ← dotProduct_sub]

/-- Exact quadratic dependence of `l2ApproxError` along a single coordinate update `c i ↦ t`. -/
theorem l2ApproxError_update (hab : a ≤ b) (hf : ContinuousOn f (Set.Icc a b))
    (hφ : ∀ j, ContinuousOn (φ j) (Set.Icc a b)) (c : Fin m → ℝ) (i : Fin m) (t : ℝ) :
    l2ApproxError a b f φ (Function.update c i t) = l2ApproxError a b f φ c +
      2 * ((gramMatrix a b φ *ᵥ c) i - momentVec a b f φ i) * (t - c i) +
      gramMatrix a b φ i i * (t - c i) ^ 2 := by
  let d : Fin m → ℝ := (t - c i) • Pi.single i (1 : ℝ)
  have hupd : Function.update c i t = c + d := by ext j; by_cases hj : j = i <;> simp [d, hj]
  have hdot (v : Fin m → ℝ) : dotProduct d v = (t - c i) * v i := by
    simp [d, dotProduct, Pi.single_apply]
  have hl2 (x : ℝ) : (l2Approx φ d x) ^ 2 = (t - c i) ^ 2 * (φ i x * φ i x) := by
    have hs : l2Approx φ (Pi.single i (1 : ℝ)) x = φ i x := by simp [l2Approx, Pi.single_apply]
    rw [l2Approx_smul_coeff, hs]; ring
  have hdiff := l2ApproxError_add_sub hab hf hφ c d
  rw [← hupd, hdot, Pi.sub_apply] at hdiff
  simp_rw [hl2, intervalIntegral.integral_const_mul, ← gramMatrix_apply] at hdiff; linarith

/-- Coordinate partial derivative of `t ↦ l2ApproxError a b f φ (Function.update c i t)` at
`c i`. -/
theorem hasDerivAt_l2ApproxError_update (hab : a ≤ b) (hf : ContinuousOn f (Set.Icc a b))
    (hφ : ∀ j, ContinuousOn (φ j) (Set.Icc a b)) (c : Fin m → ℝ) (i : Fin m) :
    HasDerivAt (fun t ↦ l2ApproxError a b f φ (Function.update c i t))
      (2 * ((gramMatrix a b φ *ᵥ c) i - momentVec a b f φ i)) (c i) := by
  let B := 2 * ((gramMatrix a b φ *ᵥ c) i - momentVec a b f φ i)
  have hlin : HasDerivAt (fun t ↦ t - c i) 1 (c i) := (hasDerivAt_id (c i)).sub_const (c i)
  have hquad : HasDerivAt (fun t ↦ gramMatrix a b φ i i * (t - c i) ^ 2) 0 (c i) := by
    simpa [sub_self] using (hlin.pow 2).const_mul (gramMatrix a b φ i i)
  have hpoly : HasDerivAt (fun t ↦ l2ApproxError a b f φ c +
      (B * (t - c i) + gramMatrix a b φ i i * (t - c i) ^ 2)) B (c i) := by
    simpa only [mul_one, add_zero] using
      ((hlin.const_mul B).fun_add hquad).const_add (l2ApproxError a b f φ c)
  refine hpoly.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
  dsimp; rw [l2ApproxError_update hab hf hφ c i t]; ring

/-- Exact `deriv` formula for `t ↦ l2ApproxError a b f φ (Function.update c i t)` at `c i`. -/
theorem deriv_l2ApproxError_update (hab : a ≤ b) (hf : ContinuousOn f (Set.Icc a b))
    (hφ : ∀ j, ContinuousOn (φ j) (Set.Icc a b)) (c : Fin m → ℝ) (i : Fin m) :
    deriv (fun t ↦ l2ApproxError a b f φ (Function.update c i t)) (c i) =
      2 * ((gramMatrix a b φ *ᵥ c) i - momentVec a b f φ i) :=
  (hasDerivAt_l2ApproxError_update hab hf hφ c i).deriv

/-- **Pythagorean expansion** at a normal-equation solution. -/
theorem l2ApproxError_eq_add_of_mulVec_eq (hab : a ≤ b) (hf : ContinuousOn f (Set.Icc a b))
    (hφ : ∀ i, ContinuousOn (φ i) (Set.Icc a b)) {c : Fin m → ℝ}
    (hc : gramMatrix a b φ *ᵥ c = momentVec a b f φ) (c' : Fin m → ℝ) :
    l2ApproxError a b f φ c' =
      l2ApproxError a b f φ c + ∫ x in a..b, (l2Approx φ (c' - c) x) ^ 2 := by
  have hsub := l2ApproxError_add_sub hab hf hφ c (c' - c)
  rw [add_sub_cancel, hc, sub_self, dotProduct_zero, mul_zero, zero_add] at hsub; linarith

/-- **Three-way characterization (`List.TFAE`) of continuous $L^2$ least-squares coefficients**. -/
theorem isL2LeastSquaresCoeff_tfae (hab : a ≤ b) (hf : ContinuousOn f (Set.Icc a b))
    (hφ : ∀ i, ContinuousOn (φ i) (Set.Icc a b)) (c : Fin m → ℝ) :
    List.TFAE [IsL2LeastSquaresCoeff a b f φ c, gramMatrix a b φ *ᵥ c = momentVec a b f φ,
      ∀ i : Fin m,
        deriv (fun t ↦ l2ApproxError a b f φ (Function.update c i t)) (c i) = 0] := by
  tfae_have 1 → 3 := fun hmin i ↦ by
    have hloc : IsLocalMin (fun t ↦ l2ApproxError a b f φ (Function.update c i t)) (c i) :=
      Eventually.of_forall fun t ↦ by
        simpa [Function.update_eq_self] using hmin (Function.update c i t)
    exact hloc.deriv_eq_zero
  tfae_have 3 → 2 := fun hderiv ↦ by
    ext i; have hi := hderiv i; rw [deriv_l2ApproxError_update hab hf hφ c i] at hi; linarith
  tfae_have 2 → 1 := fun hc c' ↦ by
    rw [l2ApproxError_eq_add_of_mulVec_eq hab hf hφ hc c']
    exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _)
  tfae_finish

/-- Equivalence between `IsL2LeastSquaresCoeff` and
`gramMatrix a b φ *ᵥ c = momentVec a b f φ`. -/
theorem isL2LeastSquaresCoeff_iff_normalEq (hab : a ≤ b) (hf : ContinuousOn f (Set.Icc a b))
    (hφ : ∀ i, ContinuousOn (φ i) (Set.Icc a b)) (c : Fin m → ℝ) :
    IsL2LeastSquaresCoeff a b f φ c ↔ gramMatrix a b φ *ᵥ c = momentVec a b f φ :=
  (isL2LeastSquaresCoeff_tfae hab hf hφ c).out 1 2

/-- On `a < b` with continuous `φ`, `(gramMatrix a b φ).PosDef` holds iff the restrictions of
`φ` to `Set.Icc a b` are linearly independent over `ℝ`. -/
theorem posDef_gramMatrix_iff_linearIndependent (hab : a < b)
    (hφ : ∀ i, ContinuousOn (φ i) (Set.Icc a b)) :
    (gramMatrix a b φ).PosDef ↔
      LinearIndependent ℝ (fun i (x : Set.Icc a b) ↦ φ i x.val) := by
  have hpsd := gramMatrix_posSemidef hab.le hφ
  rw [Matrix.posDef_iff_dotProduct_mulVec, Fintype.linearIndependent_iff]
  refine ⟨fun ⟨_, hpos⟩ d hd ↦ ?_, fun hli ↦ ⟨hpsd.isHermitian, fun d hd ↦ ?_⟩⟩
  · by_contra hd0
    have h0 : ∫ x in a..b, (l2Approx φ d x) ^ 2 = 0 := by
      refine intervalIntegral.integral_zero_ae (Filter.Eventually.of_forall fun x hx ↦ ?_)
      have hzero : l2Approx φ d x = 0 := by
        simpa [l2Approx_def, Pi.zero_apply] using
          congrFun hd ⟨x, Set.Ioc_subset_Icc_self (Set.uIoc_of_le hab.le ▸ hx)⟩
      simp [hzero]
    have hpos_d := hpos (fun h ↦ hd0 (congrFun h))
    rw [star_trivial, dotProduct_gramMatrix_mulVec_self hab.le hφ] at hpos_d; exact hpos_d.ne' h0
  · have hex : ∃ x ∈ Set.Icc a b, l2Approx φ d x ≠ 0 := by
      by_contra hnone; push Not at hnone
      exact hd (funext (hli d (by
        ext x; simpa [l2Approx_def, smul_eq_mul] using hnone x.val x.property)))
    obtain ⟨x₀, hx₀, hx₀_ne⟩ := hex
    rw [star_trivial, dotProduct_gramMatrix_mulVec_self hab.le hφ]
    exact intervalIntegral.integral_pos hab ((continuousOn_l2Approx hφ d).pow 2)
      (fun _ _ ↦ sq_nonneg _) ⟨x₀, hx₀, sq_pos_of_ne_zero hx₀_ne⟩

/-- Uniqueness of $L^2$ least-squares coefficients when `gramMatrix a b φ` is positive definite. -/
theorem eq_of_isL2LeastSquaresCoeff_of_posDef (hab : a ≤ b) (hf : ContinuousOn f (Set.Icc a b))
    (hφ : ∀ i, ContinuousOn (φ i) (Set.Icc a b)) (hG : (gramMatrix a b φ).PosDef)
    {c₁ c₂ : Fin m → ℝ} (hc₁ : IsL2LeastSquaresCoeff a b f φ c₁)
    (hc₂ : IsL2LeastSquaresCoeff a b f φ c₂) : c₁ = c₂ :=
  hG.mulVec_injective <| ((isL2LeastSquaresCoeff_iff_normalEq hab hf hφ c₁).mp hc₁).trans
    ((isL2LeastSquaresCoeff_iff_normalEq hab hf hφ c₂).mp hc₂).symm

/-- Unique existence of $L^2$ least-squares coefficients when `gramMatrix a b φ` is
positive definite. -/
theorem existsUnique_isL2LeastSquaresCoeff_of_posDef (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) (hφ : ∀ i, ContinuousOn (φ i) (Set.Icc a b))
    (hG : (gramMatrix a b φ).PosDef) :
    ∃! c : Fin m → ℝ, IsL2LeastSquaresCoeff a b f φ c := by
  let c : Fin m → ℝ := (gramMatrix a b φ)⁻¹ *ᵥ momentVec a b f φ
  have hc_norm : gramMatrix a b φ *ᵥ c = momentVec a b f φ := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
      hG.isUnit), Matrix.one_mulVec]
  refine ⟨c, (isL2LeastSquaresCoeff_iff_normalEq hab hf hφ c).mpr hc_norm, fun c' hc' ↦
    eq_of_isL2LeastSquaresCoeff_of_posDef hab hf hφ hG hc'
      ((isL2LeastSquaresCoeff_iff_normalEq hab hf hφ c).mpr hc_norm)⟩

/-- Unique existence of the continuous $L^2([a, b])$ least-squares coefficient vector for any
continuous linearly independent basis family on `Set.Icc a b` (`a < b`). -/
theorem existsUnique_isL2LeastSquaresCoeff (hab : a < b) (hf : ContinuousOn f (Set.Icc a b))
    (hφ : ∀ i, ContinuousOn (φ i) (Set.Icc a b))
    (hli : LinearIndependent ℝ (fun i (x : Set.Icc a b) ↦ φ i x.val)) :
    ∃! c : Fin m → ℝ, IsL2LeastSquaresCoeff a b f φ c :=
  existsUnique_isL2LeastSquaresCoeff_of_posDef hab.le hf hφ
    ((posDef_gramMatrix_iff_linearIndependent hab hφ).mpr hli)

end NormalEquations

section MonomialHilbert

/-- The monomial basis `i ↦ (x ↦ x ^ (i : ℕ))` on `Fin m`. -/
def monomialBasis (m : ℕ) : Fin m → ℝ → ℝ := fun i x ↦ x ^ (i : ℕ)

/-- Definitional formula for `MeasureTheory.monomialBasis`. -/
theorem monomialBasis_def (m : ℕ) :
    monomialBasis m = fun (i : Fin m) (x : ℝ) ↦ x ^ (i : ℕ) := by rfl

@[simp, grind =] theorem monomialBasis_apply (m : ℕ) (i : Fin m) (x : ℝ) :
    monomialBasis m i x = x ^ (i : ℕ) := by rfl

/-- Every monomial basis function is continuous on any `s : Set ℝ`. -/
theorem continuousOn_monomialBasis (m : ℕ) (i : Fin m) (s : Set ℝ) :
    ContinuousOn (monomialBasis m i) s := continuousOn_pow (i : ℕ)

/-- On `Set.Icc a b` (`a < b`), `monomialBasis m` is linearly independent over `ℝ`. -/
theorem linearIndependent_monomialBasis {a b : ℝ} (hab : a < b) (m : ℕ) :
    LinearIndependent ℝ (fun i (x : Set.Icc a b) ↦ monomialBasis m i x.val) := by
  rw [Fintype.linearIndependent_iff]; intro d hd i
  let p : ℝ[X] := ∑ j : Fin m, Polynomial.C (d j) * Polynomial.X ^ (j : ℕ)
  have hinf : {x : ℝ | p.eval x = (0 : ℝ[X]).eval x}.Infinite :=
    (Set.Icc_infinite hab).mono fun x hx ↦ by
      simpa [p, Polynomial.eval_finsetSum, monomialBasis_apply, smul_eq_mul] using
        congrFun hd ⟨x, hx⟩
  simpa [p, Fin.val_inj] using
    congrArg (fun q : ℝ[X] ↦ q.coeff (i : ℕ)) (Polynomial.eq_of_infinite_eval_eq p 0 hinf)

/-- Positive definiteness of the `m × m` Hilbert matrix `gramMatrix 0 1 (monomialBasis m)`. -/
theorem posDef_gramMatrix_monomialBasis (m : ℕ) : (gramMatrix 0 1 (monomialBasis m)).PosDef :=
  (posDef_gramMatrix_iff_linearIndependent zero_lt_one
    fun i ↦ continuousOn_monomialBasis m i _).mpr (linearIndependent_monomialBasis zero_lt_one m)

/-- **Hilbert matrix entry formula**:
`gramMatrix 0 1 (monomialBasis m) i k = 1 / ((i : ℝ) + (k : ℝ) + 1)`. -/
theorem gramMatrix_monomialBasis (m : ℕ) (i k : Fin m) :
    gramMatrix 0 1 (monomialBasis m) i k = 1 / ((i : ℝ) + (k : ℝ) + 1) := by
  rw [gramMatrix_apply]
  have hmul : (fun x : ℝ ↦ monomialBasis m i x * monomialBasis m k x) =
      fun x : ℝ ↦ x ^ ((i : ℕ) + (k : ℕ)) := by ext x; simp [monomialBasis_apply, pow_add]
  rw [hmul, integral_pow, one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]; push_cast; ring_nf

/-- Unit-interval integral `∫ x in (0 : ℝ)..1, x ^ (n + 1) = 1 / ((n : ℝ) + 2)`. -/
theorem integral_pow_succ_unit (n : ℕ) :
    ∫ x in (0 : ℝ)..1, x ^ (n + 1) = 1 / ((n : ℝ) + 2) := by
  rw [integral_pow, one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]; push_cast; ring_nf

/-- Moment vector of `x ↦ x` against `monomialBasis m` on `[0, 1]`. -/
theorem momentVec_id_monomialBasis (m : ℕ) (i : Fin m) :
    momentVec 0 1 (fun x ↦ x) (monomialBasis m) i = 1 / ((i : ℝ) + 2) := by
  rw [momentVec_apply]
  have hmul : (fun x : ℝ ↦ x * monomialBasis m i x) = fun x : ℝ ↦ x ^ ((i : ℕ) + 1) := by
    ext x; simp [monomialBasis_apply, pow_succ']
  rw [hmul, integral_pow_succ_unit]

/-- Explicit separation at `(0, 0)`: `gramMatrix 0 1 (monomialBasis (m + 1)) 0 0 = 1`, which
differs from `∫ x in (0 : ℝ)..1, x ^ ((0 : ℕ) + 1) = 1 / 2`. -/
theorem gramMatrix_monomialBasis_zero_zero_ne (m : ℕ) :
    gramMatrix 0 1 (monomialBasis (m + 1)) 0 0 = 1 ∧
      ∫ x in (0 : ℝ)..1, x ^ ((0 : ℕ) + 1) = (1 / 2 : ℝ) ∧
      gramMatrix 0 1 (monomialBasis (m + 1)) 0 0 ≠
        ∫ x in (0 : ℝ)..1, x ^ ((0 : ℕ) + 1) := by
  have h00 : gramMatrix 0 1 (monomialBasis (m + 1)) 0 0 = 1 := by
    rw [gramMatrix_monomialBasis]; norm_num
  have hpow : ∫ x in (0 : ℝ)..1, x ^ ((0 : ℕ) + 1) = 1 / 2 := by
    rw [integral_pow_succ_unit]; norm_num
  exact ⟨h00, hpow, by rw [h00, hpow]; norm_num⟩

end MonomialHilbert

section OrthogonalBasis

/-- Pairwise $L^2([a, b])$-orthogonality of a basis family `φ : Fin m → ℝ → ℝ`. -/
def PairwiseL2OrthogonalOn (a b : ℝ) {m : ℕ} (φ : Fin m → ℝ → ℝ) : Prop :=
  ∀ i j : Fin m, i ≠ j → ∫ x in a..b, φ i x * φ j x = 0

/-- Definitional unfolding of `MeasureTheory.PairwiseL2OrthogonalOn`. -/
theorem pairwiseL2OrthogonalOn_def (a b : ℝ) {m : ℕ} (φ : Fin m → ℝ → ℝ) :
    PairwiseL2OrthogonalOn a b φ ↔
      ∀ i j : Fin m, i ≠ j → ∫ x in a..b, φ i x * φ j x = 0 :=
  Iff.rfl

@[simp, grind =]
theorem pairwiseL2OrthogonalOn_iff {a b : ℝ} {m : ℕ} {φ : Fin m → ℝ → ℝ} :
    PairwiseL2OrthogonalOn a b φ ↔
      ∀ i j : Fin m, i ≠ j → ∫ x in a..b, φ i x * φ j x = 0 :=
  Iff.rfl

/-- Characterization of `PairwiseL2OrthogonalOn` under `Fin.snoc`. -/
theorem pairwiseL2OrthogonalOn_snoc_iff {a b : ℝ} {m : ℕ} {φ : Fin m → ℝ → ℝ}
    {ψ : ℝ → ℝ} :
    PairwiseL2OrthogonalOn a b (Fin.snoc φ ψ) ↔
      PairwiseL2OrthogonalOn a b φ ∧ ∀ i : Fin m, ∫ x in a..b, φ i x * ψ x = 0 := by
  constructor
  · intro h; refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · simpa using h i.castSucc j.castSucc ((Fin.castSucc_injective m).ne hij)
    · simpa using h i.castSucc (Fin.last m) (Fin.castSucc_lt_last i).ne
  · rintro ⟨hφ, hψ⟩ i j hij
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i', hi⟩ | hi <;>
      rcases Fin.eq_castSucc_or_eq_last j with ⟨j', hj⟩ | hj
    · rw [hi, hj, Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact hφ i' j' fun h ↦ hij (hi.trans (congrArg Fin.castSucc h) |>.trans hj.symm)
    · rw [hi, hj, Fin.snoc_castSucc, Fin.snoc_last]; exact hψ i'
    · rw [hi, hj, Fin.snoc_last, Fin.snoc_castSucc]; simpa [mul_comm] using hψ j'
    · exact absurd (hi.trans hj.symm) hij

/-- For a pairwise $L^2([a, b])$-orthogonal family, `gramMatrix a b φ` is diagonal. -/
theorem PairwiseL2OrthogonalOn.gramMatrix_eq_diagonal {a b : ℝ} {m : ℕ}
    {φ : Fin m → ℝ → ℝ}
    (hφ : PairwiseL2OrthogonalOn a b φ) :
    gramMatrix a b φ = Matrix.diagonal fun i ↦ ∫ x in a..b, φ i x ^ 2 := by
  ext i k; rcases eq_or_ne i k with rfl | hik
  · simp [gramMatrix_apply, sq]
  · simp [gramMatrix_apply, hik, hφ i k hik]

/-- On `a ≤ b`, a pairwise $L^2$-orthogonal family with nonzero diagonal Gram entries has a
positive definite Gram matrix. -/
theorem PairwiseL2OrthogonalOn.posDef_gramMatrix {a b : ℝ} (hab : a ≤ b) {m : ℕ}
    {φ : Fin m → ℝ → ℝ} (hφ : PairwiseL2OrthogonalOn a b φ)
    (hdiag : ∀ i : Fin m, gramMatrix a b φ i i ≠ 0) : (gramMatrix a b φ).PosDef := by
  rw [hφ.gramMatrix_eq_diagonal]
  refine Matrix.PosDef.diagonal fun i ↦ lt_of_le_of_ne
    (intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _)
    (Ne.symm <| by simpa [gramMatrix_apply, sq] using hdiag i)

/-- Closed-form orthogonal $L^2$ coefficients `momentVec a b f φ i / gramMatrix a b φ i i`. -/
noncomputable def orthogonalL2Coeff (a b : ℝ) (f : ℝ → ℝ) {m : ℕ}
    (φ : Fin m → ℝ → ℝ)
    (i : Fin m) : ℝ := momentVec a b f φ i / gramMatrix a b φ i i

/-- Definitional formula for `MeasureTheory.orthogonalL2Coeff`. -/
theorem orthogonalL2Coeff_def (a b : ℝ) (f : ℝ → ℝ) {m : ℕ} (φ : Fin m → ℝ → ℝ) :
    orthogonalL2Coeff a b f φ = fun i ↦ momentVec a b f φ i / gramMatrix a b φ i i := by rfl

theorem orthogonalL2Coeff_apply (a b : ℝ) (f : ℝ → ℝ) {m : ℕ} (φ : Fin m → ℝ → ℝ)
    (i : Fin m) :
    orthogonalL2Coeff a b f φ i = momentVec a b f φ i / gramMatrix a b φ i i := by rfl

/-- Restriction of `orthogonalL2Coeff` to the `Fin.castSucc` prefix. -/
theorem orthogonalL2Coeff_castSucc (a b : ℝ) (f : ℝ → ℝ) {m : ℕ}
    (φ : Fin (m + 1) → ℝ → ℝ)
    (i : Fin m) : orthogonalL2Coeff a b f (fun j : Fin m ↦ φ j.castSucc) i =
      orthogonalL2Coeff a b f φ i.castSucc := by rfl

@[simp, grind =] theorem orthogonalL2Coeff_snoc_castSucc (a b : ℝ) (f : ℝ → ℝ) {m : ℕ}
    (φ : Fin m → ℝ → ℝ) (ψ : ℝ → ℝ) (i : Fin m) :
    orthogonalL2Coeff a b f (Fin.snoc φ ψ) i.castSucc = orthogonalL2Coeff a b f φ i := by
  simp [orthogonalL2Coeff_apply, momentVec_apply, gramMatrix_apply]

@[simp, grind =] theorem orthogonalL2Coeff_snoc_last (a b : ℝ) (f : ℝ → ℝ) {m : ℕ}
    (φ : Fin m → ℝ → ℝ) (ψ : ℝ → ℝ) :
    orthogonalL2Coeff a b f (Fin.snoc φ ψ) (Fin.last m) =
      (∫ x in a..b, f x * ψ x) / ∫ x in a..b, ψ x ^ 2 := by
  simp [orthogonalL2Coeff_apply, momentVec_apply, gramMatrix_apply, sq]

section OrthogonalMinimizer

variable {a b : ℝ} {f : ℝ → ℝ} {m : ℕ} {φ : Fin m → ℝ → ℝ}

/-- When `φ` is pairwise $L^2$-orthogonal with nonzero diagonal entries, `orthogonalL2Coeff`
solves the normal equations `gramMatrix a b φ *ᵥ c = momentVec a b f φ`. -/
theorem gramMatrix_mulVec_orthogonalL2Coeff (hφ : PairwiseL2OrthogonalOn a b φ)
    (hdiag : ∀ i : Fin m, gramMatrix a b φ i i ≠ 0) :
    gramMatrix a b φ *ᵥ orthogonalL2Coeff a b f φ = momentVec a b f φ := by
  ext i; rw [hφ.gramMatrix_eq_diagonal, Matrix.mulVec_diagonal, orthogonalL2Coeff_apply]
  have hdiag_eq : gramMatrix a b φ i i = ∫ x in a..b, φ i x ^ 2 := by
    simp [gramMatrix_apply, sq]
  rw [hdiag_eq, mul_div_cancel₀ _ (by simpa [gramMatrix_apply, sq] using hdiag i)]

/-- For a continuous pairwise $L^2$-orthogonal family with nonzero diagonal Gram entries,
`orthogonalL2Coeff a b f φ` is an $L^2$-least-squares coefficient vector. -/
theorem isL2LeastSquaresCoeff_orthogonalL2Coeff (hab : a ≤ b) (hf : ContinuousOn f (Set.Icc a b))
    (hφ : ∀ i, ContinuousOn (φ i) (Set.Icc a b)) (h_orth : PairwiseL2OrthogonalOn a b φ)
    (hdiag : ∀ i : Fin m, gramMatrix a b φ i i ≠ 0) :
    IsL2LeastSquaresCoeff a b f φ (orthogonalL2Coeff a b f φ) :=
  (isL2LeastSquaresCoeff_iff_normalEq hab hf hφ _).mpr
    (gramMatrix_mulVec_orthogonalL2Coeff h_orth hdiag)

/-- For a continuous pairwise $L^2$-orthogonal family with nonzero diagonal Gram entries,
`c` is an $L^2$-least-squares coefficient vector iff `c = orthogonalL2Coeff a b f φ`. -/
theorem isL2LeastSquaresCoeff_iff_eq_orthogonalL2Coeff (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) (hφ : ∀ i, ContinuousOn (φ i) (Set.Icc a b))
    (h_orth : PairwiseL2OrthogonalOn a b φ) (hdiag : ∀ i : Fin m, gramMatrix a b φ i i ≠ 0)
    (c : Fin m → ℝ) : IsL2LeastSquaresCoeff a b f φ c ↔ c = orthogonalL2Coeff a b f φ :=
  ⟨fun hc ↦ eq_of_isL2LeastSquaresCoeff_of_posDef hab hf hφ
      (h_orth.posDef_gramMatrix hab hdiag) hc
      (isL2LeastSquaresCoeff_orthogonalL2Coeff hab hf hφ h_orth hdiag),
    fun hc ↦ hc ▸ isL2LeastSquaresCoeff_orthogonalL2Coeff hab hf hφ h_orth hdiag⟩

/-- Bessel error identity for pairwise $L^2$-orthogonal bases. -/
theorem l2ApproxError_orthogonalL2Coeff (hab : a ≤ b) (hf : ContinuousOn f (Set.Icc a b))
    (hφ : ∀ i, ContinuousOn (φ i) (Set.Icc a b)) (h_orth : PairwiseL2OrthogonalOn a b φ)
    (hdiag : ∀ i : Fin m, gramMatrix a b φ i i ≠ 0) :
    l2ApproxError a b f φ (orthogonalL2Coeff a b f φ) = (∫ x in a..b, f x ^ 2) -
      ∑ i : Fin m, orthogonalL2Coeff a b f φ i ^ 2 * gramMatrix a b φ i i := by
  let c := orthogonalL2Coeff a b f φ
  have hpyth := l2ApproxError_eq_add_of_mulVec_eq hab hf hφ
    (gramMatrix_mulVec_orthogonalL2Coeff h_orth hdiag) 0
  rw [l2ApproxError_zero_coeff, zero_sub] at hpyth
  have hneg : (fun x ↦ (l2Approx φ (-c) x) ^ 2) = fun x ↦ (l2Approx φ c x) ^ 2 := by
    ext x; rw [l2Approx_neg_coeff, neg_sq]
  have hint : ∫ x in a..b, (l2Approx φ (-c) x) ^ 2 =
      ∑ i : Fin m, c i ^ 2 * gramMatrix a b φ i i := by
    rw [hneg, ← dotProduct_gramMatrix_mulVec_self hab hφ c, h_orth.gramMatrix_eq_diagonal]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [sq]; ring
  linarith

end OrthogonalMinimizer

/-- **Incremental orthogonal update (`Fin.snoc` form)**: appending `ψ` keeps all earlier
`orthogonalL2Coeff` entries unchanged and adds `orthogonalL2Coeff ... (Fin.last m) * ψ x`. -/
theorem l2Approx_snoc_orthogonalL2Coeff (a b : ℝ) (f : ℝ → ℝ) {m : ℕ}
    (φ : Fin m → ℝ → ℝ) (ψ : ℝ → ℝ) (x : ℝ) :
    l2Approx (Fin.snoc φ ψ) (orthogonalL2Coeff a b f (Fin.snoc φ ψ)) x =
      l2Approx φ (orthogonalL2Coeff a b f φ) x +
        orthogonalL2Coeff a b f (Fin.snoc φ ψ) (Fin.last m) * ψ x := by
  simp only [l2Approx, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
    orthogonalL2Coeff_snoc_castSucc]

/-- **Incremental orthogonal update (`Fin.castSucc` form)**: on `Fin (m + 1)`, the optimal
orthogonal approximant splits into the prefix optimal approximant plus the `Fin.last m` term. -/
theorem l2Approx_fin_succ_orthogonalL2Coeff (a b : ℝ) (f : ℝ → ℝ) {m : ℕ}
    (φ : Fin (m + 1) → ℝ → ℝ) (x : ℝ) :
    l2Approx φ (orthogonalL2Coeff a b f φ) x =
      l2Approx (fun i : Fin m ↦ φ i.castSucc)
        (orthogonalL2Coeff a b f (fun i : Fin m ↦ φ i.castSucc)) x +
        orthogonalL2Coeff a b f φ (Fin.last m) * φ (Fin.last m) x := by
  simp only [l2Approx, Fin.sum_univ_castSucc, orthogonalL2Coeff_castSucc]

/-- **Incremental error reduction** when appending a new orthogonal basis function `ψ` to `φ`. -/
theorem l2ApproxError_snoc_orthogonalL2Coeff {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ} {m : ℕ}
    {φ : Fin m → ℝ → ℝ} {ψ : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b))
    (hφ : ∀ i, ContinuousOn (φ i) (Set.Icc a b)) (hψ : ContinuousOn ψ (Set.Icc a b))
    (h_orth : PairwiseL2OrthogonalOn a b (Fin.snoc φ ψ))
    (hdiag_φ : ∀ i : Fin m, gramMatrix a b φ i i ≠ 0)
    (hdiag_ψ : ∫ x in a..b, ψ x ^ 2 ≠ 0) :
    l2ApproxError a b f (Fin.snoc φ ψ) (orthogonalL2Coeff a b f (Fin.snoc φ ψ)) =
      l2ApproxError a b f φ (orthogonalL2Coeff a b f φ) -
        orthogonalL2Coeff a b f (Fin.snoc φ ψ) (Fin.last m) ^ 2 * ∫ x in a..b, ψ x ^ 2 := by
  let φ' : Fin (m + 1) → ℝ → ℝ := Fin.snoc φ ψ
  have hcont_snoc : ∀ j : Fin (m + 1), ContinuousOn (φ' j) (Set.Icc a b) := fun j ↦ by
    rcases Fin.eq_castSucc_or_eq_last j with ⟨i, hi⟩ | hj
    · rw [hi]; simpa [φ'] using hφ i
    · rw [hj]; simpa [φ'] using hψ
  have hdiag_snoc : ∀ j : Fin (m + 1), gramMatrix a b φ' j j ≠ 0 := fun j ↦ by
    rcases Fin.eq_castSucc_or_eq_last j with ⟨i, hi⟩ | hj
    · rw [hi]; simpa [φ', gramMatrix_apply] using hdiag_φ i
    · rw [hj]; simpa [φ', gramMatrix_apply, sq] using hdiag_ψ
  rw [l2ApproxError_orthogonalL2Coeff hab hf hcont_snoc h_orth hdiag_snoc,
    l2ApproxError_orthogonalL2Coeff hab hf hφ
      (pairwiseL2OrthogonalOn_snoc_iff.mp h_orth).1 hdiag_φ,
    Fin.sum_univ_castSucc]
  simp only [φ', orthogonalL2Coeff_snoc_castSucc, gramMatrix_apply, Fin.snoc_castSucc,
    Fin.snoc_last, sq]; ring

end OrthogonalBasis

section SeparationWitnesses

private lemma integral_unit_cubic (a b c d : ℝ) :
    ∫ x in (0 : ℝ)..1, (a * x ^ 3 + b * x ^ 2 + c * x + d) = a / 4 + b / 3 + c / 2 + d := by
  have hint (k : ℕ) (r : ℝ) : IntervalIntegrable (fun x : ℝ ↦ r * x ^ k) volume 0 1 :=
    (continuousOn_const.mul (continuousOn_pow k)).intervalIntegrable_of_Icc zero_le_one
  have heq : (fun x : ℝ ↦ a * x ^ 3 + b * x ^ 2 + c * x + d) =
      fun x ↦ a * x ^ 3 + b * x ^ 2 + c * x ^ 1 + d := by simp only [pow_one]
  rw [heq, intervalIntegral.integral_add (((hint 3 a).add (hint 2 b)).add (hint 1 c))
      intervalIntegrable_const,
    intervalIntegral.integral_add ((hint 3 a).add (hint 2 b)) (hint 1 c),
    intervalIntegral.integral_add (hint 3 a) (hint 2 b), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_pow,
    integral_pow, integral_pow, intervalIntegral.integral_const]
  norm_num; ring

/-- **Positive witness**: the shifted Legendre degree `≤ 1` basis `φ₀ = 1`, `φ₁(x) = 2x - 1`
on `[0, 1]` is pairwise $L^2$-orthogonal. -/
theorem pairwiseL2OrthogonalOn_shiftedLegendre :
    PairwiseL2OrthogonalOn 0 1 ![fun _ ↦ (1 : ℝ), fun x ↦ 2 * x - 1] := by
  intro i j hij
  have hint : ∫ x in (0 : ℝ)..1, (2 * x - 1) = 0 := by
    have heq : (fun x : ℝ ↦ 2 * x - 1) = fun x ↦ 0 * x ^ 3 + 0 * x ^ 2 + 2 * x + (-1) := by
      ext x; ring
    rw [heq, integral_unit_cubic]; norm_num
  fin_cases i <;> fin_cases j <;> simp_all [mul_comm]

/-- Nonzero diagonal Gram entries `1` and `1 / 3` of the shifted Legendre basis on `[0, 1]`. -/
theorem gramMatrix_shiftedLegendre_diag :
    gramMatrix 0 1 ![fun _ ↦ (1 : ℝ), fun x ↦ 2 * x - 1] 0 0 = 1 ∧
      gramMatrix 0 1 ![fun _ ↦ (1 : ℝ), fun x ↦ 2 * x - 1] 1 1 = 1 / 3 := by
  refine ⟨by simp [gramMatrix_apply], ?_⟩
  simp only [gramMatrix_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have heq : (fun x : ℝ ↦ (2 * x - 1) * (2 * x - 1)) =
      fun x ↦ 0 * x ^ 3 + 4 * x ^ 2 + (-4) * x + 1 := by ext x; ring
  rw [heq, integral_unit_cubic]; norm_num

/-- Explicit $L^2([0, 1])$ minimizer `![1 / 3, 1 / 2]` for `x ^ 2` in `![1, 2x - 1]`. -/
theorem isL2LeastSquaresCoeff_sq_shiftedLegendre :
    IsL2LeastSquaresCoeff 0 1 (fun x ↦ x ^ 2)
      ![fun _ ↦ (1 : ℝ), fun x ↦ 2 * x - 1] ![1 / 3, 1 / 2] := by
  let φ : Fin 2 → ℝ → ℝ := ![fun _ ↦ (1 : ℝ), fun x ↦ 2 * x - 1]
  have hcont : ∀ i : Fin 2, ContinuousOn (φ i) (Set.Icc 0 1) := Fin.forall_fin_two.mpr
    ⟨continuousOn_const, (continuousOn_const.mul continuousOn_id).sub continuousOn_const⟩
  have hdiag : ∀ i : Fin 2, gramMatrix 0 1 φ i i ≠ 0 := Fin.forall_fin_two.mpr
    ⟨by rw [gramMatrix_shiftedLegendre_diag.1]; norm_num,
      by rw [gramMatrix_shiftedLegendre_diag.2]; norm_num⟩
  have hm0 : momentVec 0 1 (fun x ↦ x ^ 2) φ 0 = 1 / 3 := by
    rw [momentVec_apply]; simp only [φ, Matrix.cons_val_zero, mul_one, integral_pow]; norm_num
  have hm1 : momentVec 0 1 (fun x ↦ x ^ 2) φ 1 = 1 / 6 := by
    rw [momentVec_apply]
    have heq : (fun x : ℝ ↦ x ^ 2 * φ 1 x) =
        fun x ↦ 2 * x ^ 3 + (-1) * x ^ 2 + 0 * x + 0 := by
      ext x; simp [φ]; ring
    rw [heq, integral_unit_cubic]; norm_num
  have hcoeff : orthogonalL2Coeff 0 1 (fun x ↦ x ^ 2) φ = ![1 / 3, 1 / 2] := by
    ext i; fin_cases i <;> dsimp <;> rw [orthogonalL2Coeff_apply]
    · rw [hm0, gramMatrix_shiftedLegendre_diag.1]; simp
    · rw [hm1, gramMatrix_shiftedLegendre_diag.2]; norm_num
  rw [← hcoeff]
  exact isL2LeastSquaresCoeff_orthogonalL2Coeff zero_le_one (continuousOn_pow 2) hcont
    pairwiseL2OrthogonalOn_shiftedLegendre hdiag

/-- **Negative witness**: `monomialBasis 2` is not pairwise $L^2$-orthogonal on `[0, 1]`. -/
theorem not_pairwiseL2OrthogonalOn_monomialBasis_two :
    ¬ PairwiseL2OrthogonalOn 0 1 (monomialBasis 2) := by
  intro h; have h01 := h 0 1 (by decide)
  have hgram : gramMatrix 0 1 (monomialBasis 2) 0 1 = 1 / 2 := by
    rw [gramMatrix_monomialBasis]; norm_num
  rw [gramMatrix_apply] at hgram; linarith

/-- **Negative witness**: `fun _ ↦ 0` is not an $L^2([0, 1])$ least-squares minimizer for
`f(x) = x` in `monomialBasis 2`. -/
theorem not_isL2LeastSquaresCoeff_monomialBasis_two_zero :
    ¬ IsL2LeastSquaresCoeff 0 1 (fun x ↦ x) (monomialBasis 2) (fun _ ↦ 0) := by
  intro h
  have hcon : ContinuousOn (fun x : ℝ ↦ x) (Set.Icc 0 1) := continuous_id.continuousOn
  have hnorm := (isL2LeastSquaresCoeff_iff_normalEq zero_le_one hcon
    (fun i ↦ continuousOn_monomialBasis 2 i _) _).mp h
  have h0 := congrFun hnorm 0
  have hm0 : momentVec 0 1 (fun x ↦ x) (monomialBasis 2) 0 = 1 / 2 := by
    rw [momentVec_id_monomialBasis]; norm_num
  have hz : (gramMatrix 0 1 (monomialBasis 2) *ᵥ (fun _ ↦ (0 : ℝ))) 0 = 0 := by
    have hzero : (fun _ : Fin 2 ↦ (0 : ℝ)) = 0 := rfl
    rw [hzero, Matrix.mulVec_zero]; rfl
  linarith

end SeparationWitnesses

end MeasureTheory

end
