/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.LinearAlgebra.Matrix.SuperdiagonalShift

import PaperLib.Analysis.Matrix.SchurTriangular
import PaperLib.LinearAlgebra.Matrix.ShiftMatrix.Basic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Power-Series Matrix Functional Calculus for Entire Functions

For an entire function `f : ℂ → ℂ`, the Maclaurin coefficients
`Complex.entireCoeff f m = iteratedDeriv m f 0 / m!` satisfy
`∑' m : ℕ, ‖Complex.entireCoeff f m‖ * |R| ^ m < ∞` for every real radius `R`. Substituting any
square complex matrix `A : Matrix ι ι ℂ` on a finite index type `ι` into the scalar Maclaurin
series yields an unconditionally convergent matrix series
`Matrix.entireEval f A = ∑' m : ℕ, Complex.entireCoeff f m • A ^ m`.

This module develops the scalar Maclaurin and shifted binomial Taylor series of entire functions,
the norm and entrywise convergence of `Matrix.entireEval`, canonical evaluations and `ℂ`-linearity,
equivariance under similarity, unitary conjugation, reindexing, and block-diagonal direct sums,
upper-triangular preservation and the spectral mapping theorem (via Schur unitary upper
triangularization), and exact entrywise Taylor-jet formulas on upper Jordan blocks
`algebraMap ℂ _ lam + TauCeti.superdiagonalShift r`.

## Main declarations

- `Complex.entireCoeff`, `Complex.entireCoeff_def`, `Complex.entireCoeff_const`,
  `Complex.entireCoeff_zero`, `Complex.entireCoeff_id`, `Complex.entireCoeff_exp`,
  `Complex.entireCoeff_sin_two_mul`, `Complex.entireCoeff_sin_two_mul_add_one`,
  `Complex.entireCoeff_add`, `Complex.entireCoeff_smul`, `Complex.entireCoeff_sub`,
  `Complex.entireCoeff_polynomial_eval`: Maclaurin coefficients `f^{(m)}(0) / m!` and their
  algebraic and elementary evaluations.
- `Differentiable.hasSum_entireCoeff`, `Differentiable.summable_norm_entireCoeff_mul_pow`,
  `Differentiable.hasSum_entireCoeff_choose_pow`: global Maclaurin convergence, arbitrary-radius
  absolute summability, and shifted binomial derivative series for entire functions.
- `Matrix.entireEval`, `Matrix.entireEval_def`, `Matrix.summable_entireCoeff_smul_pow`,
  `Matrix.hasSum_entireEval`, `Matrix.hasSum_entireEval_apply`, `Matrix.entireEval_apply`,
  `Matrix.entireEval_const`, `Matrix.entireEval_zero`, `Matrix.entireEval_id`,
  `Matrix.entireEval_add`, `Matrix.entireEval_smul`, `Matrix.entireEval_sub`,
  `Matrix.entireEval_polynomial_eval`, `Matrix.entireEval_exp`, `Matrix.entireEval_transpose`,
  `Matrix.entireEval_diagonal`: power-series matrix functional calculus, convergence, linearity,
  and compatibility with `Polynomial.aeval` and `NormedSpace.exp`.
- `Matrix.entireEval_units_conj`, `Matrix.entireEval_conj_unitary`, `Matrix.entireEval_reindex`,
  `Matrix.entireEval_fromBlocks_zero`, `Matrix.entireEval_blockDiagonal`,
  `Matrix.entireEval_blockDiagonal'`: similarity, unitary, reindexing, and block-diagonal
  equivariance.
- `Matrix.IsUpperTriangular.entireEval`, `Matrix.IsUpperTriangular.entireEval_apply_diag`,
  `Matrix.entireEval_mulVec_of_mulVec_eq_smul`, `Matrix.hasEigenvalue_entireEval_iff`,
  `Matrix.roots_charpoly_entireEval`: upper-triangular preservation, eigenvector evaluation, the
  spectral mapping theorem for eigenvalues, and characteristic-root mapping with algebraic
  multiplicity.
- `Matrix.algebraMap_add_superdiagonalShift_pow_apply`,
  `Matrix.isUpperTriangular_algebraMap_add_superdiagonalShift`,
  `Matrix.entireEval_add_superdiagonalShift_apply_of_gt`,
  `Matrix.hasSum_entireEval_add_superdiagonalShift_apply_le`,
  `Matrix.entireEval_add_superdiagonalShift_apply_le`,
  `Matrix.entireEval_add_superdiagonalShift_apply`,
  `Matrix.entireEval_add_superdiagonalShift_apply_diag`,
  `Matrix.entireEval_add_superdiagonalShift_apply_superdiag`: exact binomial series and Taylor-jet
  entry formulas on `r × r` upper Jordan blocks, plus `Fin 2` and `Fin 3` benchmarks for
  `Complex.sin` and `Complex.exp` and a finite-radius sharpness witness.

## References

* Shubhodip Mondal, *Surjectivity of maps induced on matrices by polynomials and entire
  functions*, arXiv:1503.04209 (2015) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Polynomial
open scoped Matrix

/-! ### 1. Scalar Maclaurin Coefficients and Shifted Binomial Series -/

namespace Complex

/-- The `m`-th Maclaurin coefficient `f^{(m)}(0) / m!` of a complex function `f : ℂ → ℂ`. -/
def entireCoeff (f : ℂ → ℂ) (m : ℕ) : ℂ :=
  iteratedDeriv m f 0 / (m.factorial : ℂ)

/-- Definitional expansion of `Complex.entireCoeff`. -/
theorem entireCoeff_def (f : ℂ → ℂ) (m : ℕ) :
    entireCoeff f m = iteratedDeriv m f 0 / (m.factorial : ℂ) := by
  rfl

/-- At `m = 0`, `Complex.entireCoeff f 0` equals `f 0`. -/
theorem entireCoeff_zero_right (f : ℂ → ℂ) : entireCoeff f 0 = f 0 := by
  simp [entireCoeff]

/-- At `m = 1`, `Complex.entireCoeff f 1` equals `deriv f 0`. -/
theorem entireCoeff_one_right (f : ℂ → ℂ) : entireCoeff f 1 = deriv f 0 := by
  simp [entireCoeff]

/-- Maclaurin coefficients of a constant function `z ↦ c`. -/
@[simp]
theorem entireCoeff_const (c : ℂ) (m : ℕ) :
    entireCoeff (fun _ ↦ c) m = if m = 0 then c else 0 := by
  cases m with
  | zero => simp [entireCoeff]
  | succ m => simp [entireCoeff, iteratedDeriv_const]

/-- Maclaurin coefficients of the zero function `0 : ℂ → ℂ` vanish in every degree. -/
@[simp, grind =]
theorem entireCoeff_zero (m : ℕ) : entireCoeff 0 m = 0 := by
  change entireCoeff (fun _ ↦ (0 : ℂ)) m = 0
  simp

/-- Maclaurin coefficients of the identity function `id : ℂ → ℂ`. -/
@[simp, grind =]
theorem entireCoeff_id (m : ℕ) :
    entireCoeff id m = if m = 1 then 1 else 0 := by
  rw [entireCoeff, iteratedDeriv_id]
  rcases m with _ | _ | m <;> simp

private lemma iteratedDeriv_exp_eq (m : ℕ) : iteratedDeriv m Complex.exp = Complex.exp := by
  induction m with
  | zero => rfl
  | succ m ih => rw [iteratedDeriv_succ, ih, Complex.deriv_exp]

/-- The `m`-th Maclaurin coefficient of `Complex.exp` is `(m.factorial : ℂ)⁻¹`. -/
@[simp, grind =]
theorem entireCoeff_exp (m : ℕ) : entireCoeff Complex.exp m = (m.factorial : ℂ)⁻¹ := by
  rw [entireCoeff, iteratedDeriv_exp_eq, Complex.exp_zero, one_div]

/-- Even Maclaurin coefficients of `Complex.sin` vanish. -/
theorem entireCoeff_sin_two_mul (n : ℕ) : entireCoeff Complex.sin (2 * n) = 0 := by
  rw [entireCoeff, Complex.iteratedDeriv_even_sin]
  simp

/-- Odd Maclaurin coefficients of `Complex.sin` equal `(-1) ^ n / (2 * n + 1)!`. -/
theorem entireCoeff_sin_two_mul_add_one (n : ℕ) :
    entireCoeff Complex.sin (2 * n + 1) = (-1 : ℂ) ^ n / ((2 * n + 1).factorial : ℂ) := by
  rw [entireCoeff, Complex.iteratedDeriv_odd_sin]
  simp

/-- `Complex.entireCoeff` is additive on pairs of entire functions. -/
theorem entireCoeff_add {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (m : ℕ) :
    entireCoeff (f + g) m = entireCoeff f m + entireCoeff g m := by
  rw [entireCoeff, entireCoeff, entireCoeff,
    iteratedDeriv_add hf.contDiff.contDiffAt hg.contDiff.contDiffAt, add_div]

/-- `Complex.entireCoeff` is homogeneous with respect to scalar multiplication. -/
theorem entireCoeff_smul (c : ℂ) (f : ℂ → ℂ) (m : ℕ) :
    entireCoeff (c • f) m = c * entireCoeff f m := by
  rw [entireCoeff, entireCoeff, iteratedDeriv_const_smul_field, smul_eq_mul, mul_div_assoc]

/-- `Complex.entireCoeff` preserves subtraction of entire functions. -/
theorem entireCoeff_sub {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (m : ℕ) :
    entireCoeff (f - g) m = entireCoeff f m - entireCoeff g m := by
  rw [entireCoeff, entireCoeff, entireCoeff,
    iteratedDeriv_sub hf.contDiff.contDiffAt hg.contDiff.contDiffAt, sub_div]

/-- The `m`-th Maclaurin coefficient of polynomial evaluation `z ↦ p.eval z` recovers `p.coeff m`.
-/
theorem entireCoeff_polynomial_eval (p : ℂ[X]) (m : ℕ) :
    entireCoeff p.eval m = p.coeff m := by
  have heval : p.eval = fun z : ℂ ↦ ∑ d ∈ p.support, p.coeff d * z ^ d := by
    ext z
    exact p.eval_eq_sum
  have hfact : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  rw [entireCoeff, heval, iteratedDeriv_fun_sum fun d _ ↦ by fun_prop]
  have hterm : ∀ d : ℕ,
      iteratedDeriv m (fun z : ℂ ↦ p.coeff d * z ^ d) 0 =
        p.coeff d * if m = d then (d.factorial : ℂ) else 0 := fun d ↦ by
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
    split_ifs <;> simp
  simp_rw [hterm]
  by_cases hm : m ∈ p.support
  · rw [Finset.sum_eq_single m]
    · simp [mul_div_cancel_right₀ _ hfact]
    · intro d _ hdm
      simp [hdm.symm]
    · intro hnot
      exact absurd hm hnot
  · rw [Finset.sum_eq_zero, zero_div, Polynomial.notMem_support_iff.mp hm]
    intro d hd
    have hmd : m ≠ d := fun h ↦ hm (h ▸ hd)
    simp [hmd]

end Complex

/-- For an entire function `f : ℂ → ℂ`, its Maclaurin series `∑ Complex.entireCoeff f m * z ^ m`
converges to `f z` at every `z : ℂ`. -/
theorem Differentiable.hasSum_entireCoeff {f : ℂ → ℂ} (hf : Differentiable ℂ f) (z : ℂ) :
    HasSum (fun m : ℕ ↦ Complex.entireCoeff f m * z ^ m) (f z) := by
  refine (Complex.hasSum_taylorSeries_of_entire hf 0 z).congr_fun fun m ↦ ?_
  simp only [Complex.entireCoeff, sub_zero, smul_eq_mul, div_eq_mul_inv]
  ring

/-- For an entire function `f : ℂ → ℂ` and any real number `R : ℝ`, the series
`∑ ‖Complex.entireCoeff f m‖ * R ^ m` is summable in `ℝ`. -/
theorem Differentiable.summable_norm_entireCoeff_mul_pow {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (R : ℝ) :
    Summable (fun m : ℕ ↦ ‖Complex.entireCoeff f m‖ * R ^ m) := by
  let zR : ℂ := ((|R| : ℝ) : ℂ)
  have hnorm_abs : Summable (fun m : ℕ ↦ ‖Complex.entireCoeff f m * zR ^ m‖) :=
    (hf.hasSum_entireCoeff zR).summable.norm
  have habs : Summable (fun m : ℕ ↦ ‖Complex.entireCoeff f m‖ * |R| ^ m) := by
    refine hnorm_abs.congr fun m ↦ ?_
    simp [zR, norm_pow, Complex.norm_real]
  refine Summable.of_norm (habs.congr fun m ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_norm, abs_pow]

/-- **Shifted binomial derivative series for entire functions**: for every entire function
`f : ℂ → ℂ`, every center `lam : ℂ`, and every order `k : ℕ`, the binomial Maclaurin series
`∑ Complex.entireCoeff f m * (m.choose k) * lam ^ (m - k)` converges to
`iteratedDeriv k f lam / k.factorial`. -/
theorem Differentiable.hasSum_entireCoeff_choose_pow {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (lam : ℂ) (k : ℕ) :
    HasSum (fun m : ℕ ↦ Complex.entireCoeff f m * (m.choose k : ℂ) * lam ^ (m - k))
      (iteratedDeriv k f lam / (k.factorial : ℂ)) := by
  let g : ℂ → ℕ → ℕ → ℂ := fun w m j ↦
    Complex.entireCoeff f m * (m.choose j : ℂ) * lam ^ (m - j) * w ^ j
  have hg_row_norm : ∀ (w : ℂ) (m : ℕ),
      HasSum (fun j : ℕ ↦ ‖g w m j‖)
        (‖Complex.entireCoeff f m‖ * (‖lam‖ + ‖w‖) ^ m) := fun w m ↦ by
    have hfin : HasSum (fun j : ℕ ↦ ‖g w m j‖)
        (∑ j ∈ Finset.range (m + 1), ‖g w m j‖) :=
      hasSum_sum_of_ne_finset_zero fun j hj ↦ by
        have hlt : m < j := by simp only [Finset.mem_range, not_lt] at hj; omega
        simp [g, Nat.choose_eq_zero_of_lt hlt]
    have hsum_eq : (∑ j ∈ Finset.range (m + 1), ‖g w m j‖) =
        ‖Complex.entireCoeff f m‖ * (‖lam‖ + ‖w‖) ^ m := by
      rw [add_comm ‖lam‖ ‖w‖, add_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [g, norm_mul, norm_pow, Complex.norm_natCast]
      ring
    rwa [hsum_eq] at hfin
  have hg_row : ∀ (w : ℂ) (m : ℕ),
      HasSum (fun j : ℕ ↦ g w m j)
        (Complex.entireCoeff f m * (lam + w) ^ m) := fun w m ↦ by
    have hfin : HasSum (fun j : ℕ ↦ g w m j)
        (∑ j ∈ Finset.range (m + 1), g w m j) :=
      hasSum_sum_of_ne_finset_zero fun j hj ↦ by
        have hlt : m < j := by simp only [Finset.mem_range, not_lt] at hj; omega
        simp [g, Nat.choose_eq_zero_of_lt hlt]
    have hsum_eq : (∑ j ∈ Finset.range (m + 1), g w m j) =
        Complex.entireCoeff f m * (lam + w) ^ m := by
      rw [add_comm lam w, add_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [g]
      ring
    rwa [hsum_eq] at hfin
  have hg_summable : ∀ w : ℂ, Summable (Function.uncurry (g w)) := fun w ↦ by
    refine Summable.of_norm ?_
    rw [summable_prod_of_nonneg fun _ ↦ norm_nonneg _]
    refine ⟨fun m ↦ (hg_row_norm w m).summable, ?_⟩
    change Summable fun m : ℕ ↦ ∑' j : ℕ, ‖g w m j‖
    have htsum : (fun m : ℕ ↦ ∑' j : ℕ, ‖g w m j‖) =
        fun m : ℕ ↦ ‖Complex.entireCoeff f m‖ * (‖lam‖ + ‖w‖) ^ m :=
      funext fun m ↦ (hg_row_norm w m).tsum_eq
    rw [htsum]
    exact hf.summable_norm_entireCoeff_mul_pow (‖lam‖ + ‖w‖)
  have hcol_summable : ∀ j : ℕ,
      Summable (fun m : ℕ ↦ Complex.entireCoeff f m * (m.choose j : ℂ) * lam ^ (m - j)) :=
    fun j ↦ by
      simpa [g] using (hg_summable 1).prod_symm.prod_factor j
  let b : ℕ → ℂ := fun j ↦
    ∑' m : ℕ, Complex.entireCoeff f m * (m.choose j : ℂ) * lam ^ (m - j)
  let a : ℕ → ℂ := fun j ↦ iteratedDeriv j f lam / (j.factorial : ℂ)
  have hb_sum : ∀ w : ℂ, HasSum (fun j : ℕ ↦ b j * w ^ j) (f (lam + w)) := fun w ↦ by
    have hprod : HasSum (Function.uncurry (g w)) (f (lam + w)) :=
      (Equiv.sigmaEquivProd ℕ ℕ).hasSum_iff.mp <|
        HasSum.sigma_of_hasSum (hf.hasSum_entireCoeff (lam + w)) (hg_row w)
          ((Equiv.sigmaEquivProd ℕ ℕ).summable_iff.mpr (hg_summable w))
    have hswap : HasSum (Function.uncurry fun j m ↦ g w m j) (f (lam + w)) :=
      (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hprod
    exact hswap.prod_fiberwise fun j ↦ by
      simpa only [Function.uncurry, g, b] using (hcol_summable j).hasSum.mul_right (w ^ j)
  have ha_sum : ∀ w : ℂ, HasSum (fun j : ℕ ↦ a j * w ^ j) (f (lam + w)) := fun w ↦ by
    refine (Complex.hasSum_taylorSeries_of_entire hf lam (lam + w)).congr_fun fun j ↦ ?_
    simp only [a, add_sub_cancel_left, smul_eq_mul, div_eq_mul_inv]
    ring
  have hseries : ∀ (c : ℕ → ℂ), (∀ w : ℂ, HasSum (fun j : ℕ ↦ c j * w ^ j) (f (lam + w))) →
      HasFPowerSeriesOnBall (fun w ↦ f (lam + w))
        (FormalMultilinearSeries.ofScalars ℂ c) 0 1 := fun c hc_sum ↦ by
    refine ⟨?_, zero_lt_one, fun {w} _ ↦ ?_⟩
    · refine ENNReal.le_of_forall_nnreal_lt fun r _ ↦
        FormalMultilinearSeries.le_radius_of_summable_norm _ ?_
      refine ((hc_sum (r : ℂ)).summable.norm).congr fun j ↦ ?_
      simp [norm_pow]
    · rw [zero_add]
      refine (hc_sum w).congr_fun fun j ↦ ?_
      rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
  have hba : b = a :=
    (FormalMultilinearSeries.ofScalars_series_eq_iff (E := ℂ) b a).mp
      (((hseries b hb_sum).hasFPowerSeriesAt).eq_formalMultilinearSeries
        ((hseries a ha_sum).hasFPowerSeriesAt))
  have hbk : b k = iteratedDeriv k f lam / (k.factorial : ℂ) := congrFun hba k
  rw [← hbk]
  exact (hcol_summable k).hasSum

/-! ### 2. Entire Matrix Functional Calculus, Linearity, and Canonical Evaluations -/

namespace Matrix

section EntireEval

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Power-series functional calculus evaluating a scalar function `f : ℂ → ℂ` at a square complex
matrix `A : Matrix ι ι ℂ` via `∑' m : ℕ, Complex.entireCoeff f m • A ^ m`. -/
def entireEval (f : ℂ → ℂ) (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ∑' m : ℕ, Complex.entireCoeff f m • A ^ m

/-- Definitional expansion of `Matrix.entireEval`. -/
theorem entireEval_def (f : ℂ → ℂ) (A : Matrix ι ι ℂ) :
    entireEval f A = ∑' m : ℕ, Complex.entireCoeff f m • A ^ m := by
  rfl

/-- For an entire function `f : ℂ → ℂ` and any `A : Matrix ι ι ℂ`, the matrix power series
`fun m ↦ Complex.entireCoeff f m • A ^ m` is summable. -/
theorem summable_entireCoeff_smul_pow {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (A : Matrix ι ι ℂ) :
    Summable (fun m : ℕ ↦ Complex.entireCoeff f m • A ^ m) := by
  open scoped Matrix.Norms.Operator in
  rw [← summable_nat_add_iff 1]
  have hmaj : Summable (fun m : ℕ ↦ ‖Complex.entireCoeff f (m + 1)‖ * ‖A‖ ^ (m + 1)) :=
    (summable_nat_add_iff 1).mpr (hf.summable_norm_entireCoeff_mul_pow ‖A‖)
  refine Summable.of_norm_bounded hmaj fun m ↦ ?_
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (norm_pow_le' A m.succ_pos) (norm_nonneg _)

/-- For an entire function `f : ℂ → ℂ`, the matrix power series
`∑ Complex.entireCoeff f m • A ^ m` has sum `Matrix.entireEval f A`. -/
theorem hasSum_entireEval {f : ℂ → ℂ} (hf : Differentiable ℂ f) (A : Matrix ι ι ℂ) :
    HasSum (fun m : ℕ ↦ Complex.entireCoeff f m • A ^ m) (entireEval f A) :=
  (summable_entireCoeff_smul_pow hf A).hasSum

/-- Entrywise `HasSum` expansion of `Matrix.entireEval f A` for an entire function `f : ℂ → ℂ`. -/
theorem hasSum_entireEval_apply {f : ℂ → ℂ} (hf : Differentiable ℂ f) (A : Matrix ι ι ℂ)
    (i j : ι) :
    HasSum (fun m : ℕ ↦ Complex.entireCoeff f m * (A ^ m) i j) (entireEval f A i j) := by
  let e := Matrix.entryLinearMap ℂ ℂ i j
  have he : Continuous e := continuous_id.matrix_elem i j
  refine ((hasSum_entireEval hf A).map e.toAddMonoidHom he).congr_fun fun m ↦ ?_
  simp [e]

/-- Entrywise `tsum` formula for `Matrix.entireEval f A i j` when `f` is entire. -/
theorem entireEval_apply {f : ℂ → ℂ} (hf : Differentiable ℂ f) (A : Matrix ι ι ℂ) (i j : ι) :
    entireEval f A i j = ∑' m : ℕ, Complex.entireCoeff f m * (A ^ m) i j :=
  (hasSum_entireEval_apply hf A i j).tsum_eq.symm

/-- Evaluating a constant scalar function `fun _ ↦ c` at `A` gives `algebraMap ℂ _ c`. -/
@[simp]
theorem entireEval_const (c : ℂ) (A : Matrix ι ι ℂ) :
    entireEval (fun _ ↦ c) A = algebraMap ℂ (Matrix ι ι ℂ) c := by
  rw [entireEval, tsum_eq_single 0]
  · simp [Algebra.algebraMap_eq_smul_one]
  · intro m hm
    simp [hm]

/-- Evaluating the zero function `0 : ℂ → ℂ` at `A` gives `0`. -/
@[simp, grind =]
theorem entireEval_zero (A : Matrix ι ι ℂ) : entireEval 0 A = 0 := by
  simp [entireEval]

/-- Evaluating the identity function `id : ℂ → ℂ` at `A` recovers `A`. -/
@[simp, grind =]
theorem entireEval_id (A : Matrix ι ι ℂ) : entireEval id A = A := by
  rw [entireEval, tsum_eq_single 1]
  · simp
  · intro m hm
    simp [hm]

/-- `Matrix.entireEval` preserves addition of entire functions. -/
theorem entireEval_add {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (A : Matrix ι ι ℂ) :
    entireEval (f + g) A = entireEval f A + entireEval g A := by
  refine (hasSum_entireEval (hf.add hg) A).unique ?_
  refine ((hasSum_entireEval hf A).add (hasSum_entireEval hg A)).congr_fun fun m ↦ ?_
  rw [Complex.entireCoeff_add hf hg m, add_smul]

/-- `Matrix.entireEval` commutes with scalar multiplication `c • f`. -/
theorem entireEval_smul (c : ℂ) (f : ℂ → ℂ) (A : Matrix ι ι ℂ) :
    entireEval (c • f) A = c • entireEval f A := by
  simp only [entireEval, Complex.entireCoeff_smul, mul_smul]
  exact tsum_const_smul'' c

/-- `Matrix.entireEval` preserves subtraction of entire functions. -/
theorem entireEval_sub {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (A : Matrix ι ι ℂ) :
    entireEval (f - g) A = entireEval f A - entireEval g A := by
  refine (hasSum_entireEval (hf.sub hg) A).unique ?_
  refine ((hasSum_entireEval hf A).sub (hasSum_entireEval hg A)).congr_fun fun m ↦ ?_
  rw [Complex.entireCoeff_sub hf hg m, sub_smul]

/-- Evaluating a polynomial function `fun z ↦ p.eval z` via `Matrix.entireEval` agrees with
`Polynomial.aeval A p`. -/
theorem entireEval_polynomial_eval (p : ℂ[X]) (A : Matrix ι ι ℂ) :
    entireEval (fun z ↦ p.eval z) A = Polynomial.aeval A p := by
  change entireEval p.eval A = Polynomial.aeval A p
  rw [entireEval]
  simp_rw [Complex.entireCoeff_polynomial_eval]
  rw [tsum_eq_sum (s := Finset.range (p.natDegree + 1)), Polynomial.aeval_eq_sum_range]
  intro m hm
  rw [Finset.mem_range, not_lt] at hm
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hm, zero_smul]

/-- Evaluating `Complex.exp` via `Matrix.entireEval` coincides with `NormedSpace.exp`. -/
@[simp, grind =]
theorem entireEval_exp (A : Matrix ι ι ℂ) :
    entireEval Complex.exp A = NormedSpace.exp A := by
  open scoped Matrix.Norms.Operator in
  rw [entireEval, NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
  simp

/-- `Matrix.entireEval` commutes with matrix transposition for entire functions. -/
theorem entireEval_transpose {f : ℂ → ℂ} (hf : Differentiable ℂ f) (A : Matrix ι ι ℂ) :
    entireEval f Aᵀ = (entireEval f A)ᵀ := by
  refine (hasSum_entireEval hf Aᵀ).unique ?_
  refine (hasSum_entireEval hf A).matrix_transpose.congr_fun fun m ↦ ?_
  rw [transpose_smul, transpose_pow]

/-- Evaluating an entire function at `Matrix.diagonal d` applies `f` entrywise along the diagonal.
-/
theorem entireEval_diagonal {f : ℂ → ℂ} (hf : Differentiable ℂ f) (d : ι → ℂ) :
    entireEval f (diagonal d) = diagonal (fun i ↦ f (d i)) := by
  have hd : HasSum (fun (m : ℕ) (i : ι) ↦ Complex.entireCoeff f m • d i ^ m)
      (fun i ↦ f (d i)) :=
    Pi.hasSum.mpr fun i ↦ hf.hasSum_entireCoeff (d i)
  refine (hasSum_entireEval hf (diagonal d)).unique ?_
  refine hd.matrix_diagonal.congr_fun fun m ↦ ?_
  rw [diagonal_pow, ← diagonal_smul]
  rfl

/-! ### 3. Conjugation, Reindexing, and Block-Diagonal Equivariance -/

/-- `Matrix.entireEval` is equivariant under conjugation by units `P : (Matrix ι ι ℂ)ˣ`. -/
theorem entireEval_units_conj {f : ℂ → ℂ} (hf : Differentiable ℂ f) (P : (Matrix ι ι ℂ)ˣ)
    (A : Matrix ι ι ℂ) :
    entireEval f (P.val * A * P.inv) = P.val * entireEval f A * P.inv := by
  have hpow : ∀ m : ℕ, (P.val * A * P.inv) ^ m = P.val * A ^ m * P.inv := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ih, pow_succ]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc P.inv P.val, P.inv_val, Matrix.one_mul]
  let conjHom : Matrix ι ι ℂ →+ Matrix ι ι ℂ :=
    { toFun := fun X ↦ P.val * X * P.inv
      map_zero' := by simp
      map_add' := fun X Y ↦ by rw [Matrix.mul_add, Matrix.add_mul] }
  have hcont : Continuous conjHom :=
    (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  refine (hasSum_entireEval hf (P.val * A * P.inv)).unique ?_
  refine ((hasSum_entireEval hf A).map conjHom hcont).congr_fun fun m ↦ ?_
  change Complex.entireCoeff f m • (P.val * A * P.inv) ^ m =
    P.val * (Complex.entireCoeff f m • A ^ m) * P.inv
  rw [hpow m, Matrix.mul_smul, Matrix.smul_mul]

/-- `Matrix.entireEval` commutes with unitary conjugation `star U * A * U` for
`U ∈ unitaryGroup ι ℂ`. -/
theorem entireEval_conj_unitary {f : ℂ → ℂ} (hf : Differentiable ℂ f) {U : Matrix ι ι ℂ}
    (hU : U ∈ unitaryGroup ι ℂ) (A : Matrix ι ι ℂ) :
    entireEval f (star U * A * U) = star U * entireEval f A * U := by
  let P : (Matrix ι ι ℂ)ˣ :=
    ⟨star U, U, Unitary.star_mul_self_of_mem hU, mem_unitaryGroup_iff.mp hU⟩
  exact entireEval_units_conj hf P A

/-- `Matrix.entireEval` commutes with row-and-column reindexing along any equivalence `e : ι ≃ κ`.
-/
theorem entireEval_reindex {κ : Type*} [Fintype κ] [DecidableEq κ] {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (e : ι ≃ κ) (A : Matrix ι ι ℂ) :
    entireEval f (Matrix.reindex e e A) = Matrix.reindex e e (entireEval f A) := by
  let φ := Matrix.reindexAlgEquiv ℂ ℂ e
  have hcont : Continuous φ :=
    continuous_matrix fun i j ↦ continuous_id.matrix_elem (e.symm i) (e.symm j)
  refine (hasSum_entireEval hf (Matrix.reindex e e A)).unique ?_
  refine ((hasSum_entireEval hf A).map φ.toLinearMap.toAddMonoidHom hcont).congr_fun fun m ↦ ?_
  change Complex.entireCoeff f m • (φ A) ^ m = φ (Complex.entireCoeff f m • A ^ m)
  rw [map_smul, map_pow]

/-- `Matrix.entireEval` distributes over `2 × 2` block-diagonal matrices `fromBlocks A₁ 0 0 A₂`. -/
theorem entireEval_fromBlocks_zero {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (A₁ : Matrix ι₁ ι₁ ℂ) (A₂ : Matrix ι₂ ι₂ ℂ) :
    entireEval f (fromBlocks A₁ 0 0 A₂) =
      fromBlocks (entireEval f A₁) 0 0 (entireEval f A₂) := by
  have hpow : ∀ m : ℕ,
      (fromBlocks A₁ 0 0 A₂) ^ m = fromBlocks (A₁ ^ m) 0 0 (A₂ ^ m) := fun m ↦ by
    induction m with
    | zero => simp [fromBlocks_one]
    | succ m ih => rw [pow_succ, ih, fromBlocks_multiply]; simp [pow_succ]
  ext (i₁ | i₂) (j₁ | j₂)
  · refine (hasSum_entireEval_apply hf (fromBlocks A₁ 0 0 A₂)
      (Sum.inl i₁) (Sum.inl j₁)).unique ?_
    simpa [hpow] using hasSum_entireEval_apply hf A₁ i₁ j₁
  · refine (hasSum_entireEval_apply hf (fromBlocks A₁ 0 0 A₂)
      (Sum.inl i₁) (Sum.inr j₂)).unique ?_
    simp [hpow]
  · refine (hasSum_entireEval_apply hf (fromBlocks A₁ 0 0 A₂)
      (Sum.inr i₂) (Sum.inl j₁)).unique ?_
    simp [hpow]
  · refine (hasSum_entireEval_apply hf (fromBlocks A₁ 0 0 A₂)
      (Sum.inr i₂) (Sum.inr j₂)).unique ?_
    simpa [hpow] using hasSum_entireEval_apply hf A₂ i₂ j₂

/-- `Matrix.entireEval` distributes over uniform block-diagonal families `Matrix.blockDiagonal B`.
-/
theorem entireEval_blockDiagonal {κ : Type*} [Fintype κ] [DecidableEq κ] {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (B : κ → Matrix ι ι ℂ) :
    entireEval f (blockDiagonal B) = blockDiagonal (fun b ↦ entireEval f (B b)) := by
  have hB : HasSum (fun (m : ℕ) (b : κ) ↦ Complex.entireCoeff f m • (B b) ^ m)
      (fun b ↦ entireEval f (B b)) :=
    Pi.hasSum.mpr fun b ↦ hasSum_entireEval hf (B b)
  refine (hasSum_entireEval hf (blockDiagonal B)).unique ?_
  refine hB.matrix_blockDiagonal.congr_fun fun m ↦ ?_
  rw [← blockDiagonal_pow, ← blockDiagonal_smul]
  rfl

/-- `Matrix.entireEval` distributes over dependent block-diagonal families
`Matrix.blockDiagonal' B`. -/
theorem entireEval_blockDiagonal' {κ : Type*} {σ : κ → Type*} [Fintype κ] [DecidableEq κ]
    [∀ b, Fintype (σ b)] [∀ b, DecidableEq (σ b)] {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (B : ∀ b, Matrix (σ b) (σ b) ℂ) :
    entireEval f (blockDiagonal' B) = blockDiagonal' (fun b ↦ entireEval f (B b)) := by
  have hB : HasSum (fun (m : ℕ) (b : κ) ↦ Complex.entireCoeff f m • (B b) ^ m)
      (fun b ↦ entireEval f (B b)) :=
    Pi.hasSum.mpr fun b ↦ hasSum_entireEval hf (B b)
  refine (hasSum_entireEval hf (blockDiagonal' B)).unique ?_
  refine hB.matrix_blockDiagonal'.congr_fun fun m ↦ ?_
  rw [← blockDiagonal'_pow, ← blockDiagonal'_smul]
  rfl

end EntireEval

/-! ### 4. Upper-Triangular Matrices and the Spectral Mapping Theorem -/

section SpectralMapping

/-- Evaluating an entire function at an upper-triangular matrix preserves upper triangularity. -/
theorem IsUpperTriangular.entireEval {ι : Type*} [Fintype ι] [LinearOrder ι] {f : ℂ → ℂ}
    {A : Matrix ι ι ℂ} (hA : A.IsUpperTriangular) (hf : Differentiable ℂ f) :
    (Matrix.entireEval f A).IsUpperTriangular := by
  intro i j hji
  refine (hasSum_entireEval_apply hf A i j).unique ?_
  have hzero : (fun m : ℕ ↦ Complex.entireCoeff f m * (A ^ m) i j) = 0 := by
    ext m
    rw [(hA.pow m) hji, mul_zero, Pi.zero_apply]
  rw [hzero]
  exact hasSum_zero

/-- On the diagonal of an upper-triangular matrix `A`, `Matrix.entireEval f A i i` equals
`f (A i i)`. -/
theorem IsUpperTriangular.entireEval_apply_diag {ι : Type*} [Fintype ι] [LinearOrder ι]
    {f : ℂ → ℂ} {A : Matrix ι ι ℂ} (hA : A.IsUpperTriangular) (hf : Differentiable ℂ f)
    (i : ι) :
    Matrix.entireEval f A i i = f (A i i) := by
  refine (hasSum_entireEval_apply hf A i i).unique ?_
  refine (hf.hasSum_entireCoeff (A i i)).congr_fun fun m ↦ ?_
  rw [pow_apply_diag_of_isUpperTriangular hA m i]

section Eigenvectors

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- If `A *ᵥ v = lam • v`, then `Matrix.entireEval f A *ᵥ v = f lam • v` for every entire function
`f : ℂ → ℂ`. -/
theorem entireEval_mulVec_of_mulVec_eq_smul {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {A : Matrix ι ι ℂ} {v : ι → ℂ} {lam : ℂ} (hv : A *ᵥ v = lam • v) :
    entireEval f A *ᵥ v = f lam • v := by
  have hpow : ∀ m : ℕ, (A ^ m) *ᵥ v = (lam ^ m) • v := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ← mulVec_mulVec, hv, mulVec_smul, ih, smul_smul, mul_comm, pow_succ]
  let evalVec : Matrix ι ι ℂ →+ (ι → ℂ) :=
    { toFun := fun M ↦ M *ᵥ v
      map_zero' := zero_mulVec v
      map_add' := fun M N ↦ add_mulVec M N v }
  have hcont : Continuous evalVec := by
    refine continuous_pi fun i ↦ ?_
    dsimp [evalVec, mulVec, dotProduct]
    fun_prop
  refine ((hasSum_entireEval hf A).map evalVec hcont).unique ?_
  refine ((hf.hasSum_entireCoeff lam).smul_const v).congr_fun fun m ↦ ?_
  simp [evalVec, smul_mulVec, hpow m, mul_smul]

private lemma hasEigenvalue_mulVecLin_iff_eval_charpoly_eq_zero (B : Matrix ι ι ℂ) (μ : ℂ) :
    Module.End.HasEigenvalue B.mulVecLin μ ↔ B.charpoly.eval μ = 0 := by
  have hsub : scalar ι μ - B = -(B - μ • 1) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [eval_charpoly, hsub, det_neg, mul_eq_zero,
    or_iff_right (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)), ← exists_mulVec_eq_zero_iff]
  constructor
  · intro hμ
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    obtain ⟨hmem, hv_ne⟩ := Module.End.hasEigenvector_iff.mp hv
    rw [Module.End.mem_eigenspace_iff, mulVecLin_apply] at hmem
    refine ⟨v, hv_ne, ?_⟩
    rw [sub_mulVec, smul_mulVec, one_mulVec, hmem, sub_self]
  · rintro ⟨v, hv_ne, hv_ker⟩
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hv_ker
    exact Module.End.hasEigenvalue_of_hasEigenvector
      (Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr hv_ker, hv_ne⟩)

/-- **Characteristic-root mapping with algebraic multiplicity**: for any entire function
`f : ℂ → ℂ` and square matrix `A : Matrix ι ι ℂ`, the multiset of characteristic roots of
`Matrix.entireEval f A` is the multiset image under `f` of the characteristic roots of `A`. -/
theorem roots_charpoly_entireEval {f : ℂ → ℂ} (hf : Differentiable ℂ f) (A : Matrix ι ι ℂ) :
    (entireEval f A).charpoly.roots = A.charpoly.roots.map f := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let A' : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℂ := reindex e e A
  obtain ⟨U, hU, hT⟩ := exists_mem_unitaryGroup_isUpperTriangular A'
  let T := star U * A' * U
  have hT' : T.IsUpperTriangular := hT
  have hconj : star U * reindex e e (entireEval f A) * U = entireEval f T := by
    rw [← entireEval_reindex hf e A, ← entireEval_conj_unitary hf hU A']
  have hrootsA : A.charpoly.roots = Finset.univ.val.map (fun k ↦ T k k) := by
    rw [← charpoly_reindex e A,
      roots_charpoly_eq_map_diag_of_mem_unitaryGroup_isUpperTriangular hU hT]
  have hrootsfA : (entireEval f A).charpoly.roots =
      Finset.univ.val.map (fun k ↦ (entireEval f T) k k) := by
    rw [← charpoly_reindex e (entireEval f A),
      roots_charpoly_eq_map_diag_of_mem_unitaryGroup_isUpperTriangular hU
        (by rw [hconj]; exact IsUpperTriangular.entireEval hT' hf)]
    exact Multiset.map_congr rfl fun k _ ↦ by rw [hconj]
  rw [hrootsfA, hrootsA, Multiset.map_map]
  exact Multiset.map_congr rfl fun k _ ↦ IsUpperTriangular.entireEval_apply_diag hT' hf k

/-- **Spectral Mapping Theorem for entire matrix functions**: for any entire function `f : ℂ → ℂ`,
square matrix `A : Matrix ι ι ℂ`, and scalar `μ : ℂ`, `μ` is an eigenvalue of
`(Matrix.entireEval f A).mulVecLin` if and only if `μ = f lam` for some eigenvalue `lam` of
`A.mulVecLin`. -/
theorem hasEigenvalue_entireEval_iff {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (A : Matrix ι ι ℂ) (μ : ℂ) :
    Module.End.HasEigenvalue (entireEval f A).mulVecLin μ ↔
      ∃ lam : ℂ, Module.End.HasEigenvalue A.mulVecLin lam ∧ f lam = μ := by
  constructor
  · intro hμ
    rw [hasEigenvalue_mulVecLin_iff_eval_charpoly_eq_zero, ← Polynomial.IsRoot.def,
      ← Polynomial.mem_roots (charpoly_monic (entireEval f A)).ne_zero,
      roots_charpoly_entireEval hf A, Multiset.mem_map] at hμ
    obtain ⟨lam, hlam, hflam⟩ := hμ
    rw [Polynomial.mem_roots (charpoly_monic A).ne_zero, Polynomial.IsRoot.def,
      ← hasEigenvalue_mulVecLin_iff_eval_charpoly_eq_zero] at hlam
    exact ⟨lam, hlam, hflam⟩
  · rintro ⟨lam, hlam, rfl⟩
    obtain ⟨v, hv⟩ := hlam.exists_hasEigenvector
    obtain ⟨hmem, hv_ne⟩ := Module.End.hasEigenvector_iff.mp hv
    rw [Module.End.mem_eigenspace_iff, mulVecLin_apply] at hmem
    have hfv := entireEval_mulVec_of_mulVec_eq_smul hf hmem
    exact Module.End.hasEigenvalue_of_hasEigenvector
      (Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr hfv, hv_ne⟩)

end Eigenvectors

end SpectralMapping

/-! ### 5. Exact Entrywise Functional Calculus on Upper Jordan Blocks -/

section JordanBlock

/-- Over any commutative ring `R`, the `(i, j)` entry of the `m`-th power of the `r × r` upper
Jordan block `algebraMap R _ lam + TauCeti.superdiagonalShift r` is
`m.choose (j - i) * lam ^ (m - (j - i))` when `i ≤ j` and `0` below the diagonal. -/
theorem algebraMap_add_superdiagonalShift_pow_apply {R : Type*} [CommRing R] (r m : ℕ) (lam : R)
    (i j : Fin r) :
    ((algebraMap R (Matrix (Fin r) (Fin r) R) lam +
        (TauCeti.superdiagonalShift r : Matrix (Fin r) (Fin r) R)) ^ m) i j =
      if (i : ℕ) ≤ j then (m.choose ((j : ℕ) - i) : R) * lam ^ (m - ((j : ℕ) - i)) else 0 := by
  let T : Matrix (Fin r) (Fin r) R := TauCeti.superdiagonalShift r
  have hcomm : Commute T (algebraMap R (Matrix (Fin r) (Fin r) R) lam) :=
    (Algebra.commutes lam T).symm
  have hpow :
      (algebraMap R (Matrix (Fin r) (Fin r) R) lam + T) ^ m =
        ∑ k ∈ Finset.range (m + 1), ((m.choose k : R) * lam ^ (m - k)) • T ^ k := by
    rw [add_comm _ T, hcomm.add_pow' m,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun k l ↦ m.choose k • (T ^ k * algebraMap R (Matrix (Fin r) (Fin r) R) lam ^ l))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← map_pow, ← Algebra.commutes (lam ^ (m - k)) (T ^ k), Algebra.algebraMap_eq_smul_one,
      Matrix.smul_mul, Matrix.one_mul, ← smul_assoc, nsmul_eq_mul, mul_comm]
  rw [hpow, PaperLib.Matrix.sum_range_smul_superdiagonalShift_pow_apply]
  by_cases hij : (i : ℕ) ≤ j
  · by_cases hlt : (j : ℕ) - i < m + 1
    · simp [hij, hlt]
    · have hchoose : m.choose ((j : ℕ) - i) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [hij, hlt, hchoose]
  · simp [hij]

/-- Every upper Jordan block `algebraMap R _ lam + TauCeti.superdiagonalShift r` is upper
triangular. -/
theorem isUpperTriangular_algebraMap_add_superdiagonalShift {R : Type*} [CommRing R] (r : ℕ)
    (lam : R) :
    (algebraMap R (Matrix (Fin r) (Fin r) R) lam +
        (TauCeti.superdiagonalShift r : Matrix (Fin r) (Fin r) R)).IsUpperTriangular := by
  intro i j hji
  have hne : i ≠ j := ne_of_gt hji
  have hji_nat : (j : ℕ) < i := hji
  rw [Matrix.add_apply, Algebra.algebraMap_eq_smul_one, Matrix.smul_apply,
    Matrix.one_apply_ne hne, TauCeti.superdiagonalShift_apply, smul_zero, zero_add,
    ite_eq_right_iff]
  omega

/-- Below the diagonal (`j < i`), evaluating an entire function at the `r × r` upper Jordan block
`algebraMap ℂ _ lam + TauCeti.superdiagonalShift r` gives `0`. -/
theorem entireEval_add_superdiagonalShift_apply_of_gt {r : ℕ} {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (lam : ℂ) {i j : Fin r} (hij : (j : ℕ) < (i : ℕ)) :
    entireEval f
        (algebraMap ℂ (Matrix (Fin r) (Fin r) ℂ) lam + TauCeti.superdiagonalShift r) i j = 0 :=
  (IsUpperTriangular.entireEval (isUpperTriangular_algebraMap_add_superdiagonalShift r lam) hf) hij

/-- On and above the diagonal (`i ≤ j`), the binomial Maclaurin series
`∑ Complex.entireCoeff f m * (m.choose (j - i)) * lam ^ (m - (j - i))` converges to the `(i, j)`
entry of `Matrix.entireEval f (algebraMap ℂ _ lam + TauCeti.superdiagonalShift r)`. -/
theorem hasSum_entireEval_add_superdiagonalShift_apply_le {r : ℕ} {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (lam : ℂ) {i j : Fin r} (hij : (i : ℕ) ≤ (j : ℕ)) :
    HasSum
      (fun m : ℕ ↦
        Complex.entireCoeff f m * (m.choose ((j : ℕ) - i) : ℂ) * lam ^ (m - ((j : ℕ) - i)))
      (entireEval f
        (algebraMap ℂ (Matrix (Fin r) (Fin r) ℂ) lam + TauCeti.superdiagonalShift r) i j) := by
  refine (hasSum_entireEval_apply hf
    (algebraMap ℂ (Matrix (Fin r) (Fin r) ℂ) lam + TauCeti.superdiagonalShift r) i j).congr_fun
    fun m ↦ ?_
  rw [algebraMap_add_superdiagonalShift_pow_apply, ite_eq_left hij, mul_assoc]

/-- On and above the diagonal (`i ≤ j`), the `(i, j)` entry of
`Matrix.entireEval f (algebraMap ℂ _ lam + TauCeti.superdiagonalShift r)` equals the normalized
Taylor derivative `iteratedDeriv (j - i) f lam / (j - i).factorial`. -/
theorem entireEval_add_superdiagonalShift_apply_le {r : ℕ} {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (lam : ℂ) {i j : Fin r} (hij : (i : ℕ) ≤ (j : ℕ)) :
    entireEval f
        (algebraMap ℂ (Matrix (Fin r) (Fin r) ℂ) lam + TauCeti.superdiagonalShift r) i j =
      iteratedDeriv ((j : ℕ) - i) f lam / (((j : ℕ) - i).factorial : ℂ) :=
  (hasSum_entireEval_add_superdiagonalShift_apply_le hf lam hij).unique
    (hf.hasSum_entireCoeff_choose_pow lam ((j : ℕ) - i))

/-- Complete entrywise jet formula for `Matrix.entireEval f` on an `r × r` upper Jordan block. -/
theorem entireEval_add_superdiagonalShift_apply {r : ℕ} {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (lam : ℂ) (i j : Fin r) :
    entireEval f
        (algebraMap ℂ (Matrix (Fin r) (Fin r) ℂ) lam + TauCeti.superdiagonalShift r) i j =
      if (i : ℕ) ≤ (j : ℕ) then
        iteratedDeriv ((j : ℕ) - i) f lam / (((j : ℕ) - i).factorial : ℂ)
      else 0 := by
  by_cases hij : (i : ℕ) ≤ (j : ℕ)
  · rw [ite_eq_left hij, entireEval_add_superdiagonalShift_apply_le hf lam hij]
  · rw [ite_eq_right hij, entireEval_add_superdiagonalShift_apply_of_gt hf lam
      (Nat.lt_of_not_ge hij)]

/-- Diagonal specialization (`i = j`) on an `r × r` upper Jordan block:
`Matrix.entireEval f (algebraMap ℂ _ lam + TauCeti.superdiagonalShift r) i i = f lam`. -/
@[simp, grind =]
theorem entireEval_add_superdiagonalShift_apply_diag {r : ℕ} {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (lam : ℂ) (i : Fin r) :
    entireEval f
        (algebraMap ℂ (Matrix (Fin r) (Fin r) ℂ) lam + TauCeti.superdiagonalShift r) i i =
      f lam := by
  rw [entireEval_add_superdiagonalShift_apply_le hf lam le_rfl, Nat.sub_self]
  simp

/-- First-superdiagonal specialization (`j = i + 1`) on an `r × r` upper Jordan block:
`Matrix.entireEval f (algebraMap ℂ _ lam + TauCeti.superdiagonalShift r) i j = deriv f lam`. -/
theorem entireEval_add_superdiagonalShift_apply_superdiag {r : ℕ} {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (lam : ℂ) {i j : Fin r} (hij : (j : ℕ) = (i : ℕ) + 1) :
    entireEval f
        (algebraMap ℂ (Matrix (Fin r) (Fin r) ℂ) lam + TauCeti.superdiagonalShift r) i j =
      deriv f lam := by
  have hle : (i : ℕ) ≤ (j : ℕ) := by omega
  have hsub : (j : ℕ) - (i : ℕ) = 1 := by omega
  rw [entireEval_add_superdiagonalShift_apply_le hf lam hle, hsub]
  simp

end JordanBlock

/-! ### 6. Concrete `Fin 2` and `Fin 3` Jordan Benchmarks and Sharpness -/

section Benchmarks

/-- Explicit `2 × 2` Jordan-block evaluation of `Complex.sin` at eigenvalue `lam : ℂ`. -/
theorem entireEval_sin_jordan_fin_two (lam : ℂ) :
    entireEval Complex.sin
        (algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) lam + TauCeti.superdiagonalShift 2) =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 ∧ j = 0 then Complex.sin lam
        else if i = 0 ∧ j = 1 then Complex.cos lam
        else if i = 1 ∧ j = 1 then Complex.sin lam
        else 0 := by
  ext i j
  fin_cases i <;> fin_cases j
  · simp [Complex.differentiable_sin]
  · simpa [Complex.deriv_sin] using
      entireEval_add_superdiagonalShift_apply_superdiag Complex.differentiable_sin lam
        (i := (0 : Fin 2)) (j := (1 : Fin 2)) rfl
  · simpa using entireEval_add_superdiagonalShift_apply_of_gt Complex.differentiable_sin lam
      (i := (1 : Fin 2)) (j := (0 : Fin 2)) (by decide)
  · simp [Complex.differentiable_sin]

/-- Explicit `2 × 2` Jordan-block evaluation of `Complex.exp` at eigenvalue `lam : ℂ`. -/
theorem entireEval_exp_jordan_fin_two (lam : ℂ) :
    entireEval Complex.exp
        (algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) lam + TauCeti.superdiagonalShift 2) =
      Matrix.of fun i j : Fin 2 ↦
        if (i : ℕ) ≤ (j : ℕ) then Complex.exp lam else 0 := by
  ext i j
  fin_cases i <;> fin_cases j
  · simp [Complex.differentiable_exp]
  · simpa [Complex.deriv_exp] using
      entireEval_add_superdiagonalShift_apply_superdiag Complex.differentiable_exp lam
        (i := (0 : Fin 2)) (j := (1 : Fin 2)) rfl
  · simpa using entireEval_add_superdiagonalShift_apply_of_gt Complex.differentiable_exp lam
      (i := (1 : Fin 2)) (j := (0 : Fin 2)) (by decide)
  · simp [Complex.differentiable_exp]

/-- Explicit `3 × 3` Jordan-block evaluation of `Complex.sin` at eigenvalue `lam : ℂ`, exhibiting
the second-superdiagonal Taylor jet `-Complex.sin lam / 2` at `(0, 2)`. -/
theorem entireEval_sin_jordan_fin_three (lam : ℂ) :
    let U := algebraMap ℂ (Matrix (Fin 3) (Fin 3) ℂ) lam + TauCeti.superdiagonalShift 3
    entireEval Complex.sin U 0 0 = Complex.sin lam ∧
      entireEval Complex.sin U 0 1 = Complex.cos lam ∧
      entireEval Complex.sin U 0 2 = -Complex.sin lam / 2 ∧
      entireEval Complex.sin U 1 2 = Complex.cos lam ∧
      entireEval Complex.sin U 2 0 = 0 := by
  refine ⟨entireEval_add_superdiagonalShift_apply_diag Complex.differentiable_sin lam 0, ?_, ?_,
    ?_, entireEval_add_superdiagonalShift_apply_of_gt Complex.differentiable_sin lam (by decide)⟩
  · simpa [Complex.deriv_sin] using
      entireEval_add_superdiagonalShift_apply_superdiag Complex.differentiable_sin lam
        (i := (0 : Fin 3)) (j := (1 : Fin 3)) rfl
  · rw [entireEval_add_superdiagonalShift_apply_le Complex.differentiable_sin lam
      (i := (0 : Fin 3)) (j := (2 : Fin 3)) (by decide)]
    have h2 : iteratedDeriv 2 Complex.sin lam = -Complex.sin lam := by simp
    norm_num [h2]
  · simpa [Complex.deriv_sin] using
      entireEval_add_superdiagonalShift_apply_superdiag Complex.differentiable_sin lam
        (i := (1 : Fin 3)) (j := (2 : Fin 3)) rfl

/-- Explicit `3 × 3` Jordan-block evaluation of `Complex.exp` at eigenvalue `lam : ℂ`, exhibiting
the second-superdiagonal Taylor jet `Complex.exp lam / 2` at `(0, 2)`. -/
theorem entireEval_exp_jordan_fin_three (lam : ℂ) :
    let U := algebraMap ℂ (Matrix (Fin 3) (Fin 3) ℂ) lam + TauCeti.superdiagonalShift 3
    entireEval Complex.exp U 0 0 = Complex.exp lam ∧
      entireEval Complex.exp U 0 1 = Complex.exp lam ∧
      entireEval Complex.exp U 0 2 = Complex.exp lam / 2 ∧
      entireEval Complex.exp U 1 2 = Complex.exp lam ∧
      entireEval Complex.exp U 2 1 = 0 := by
  have hexp2 : iteratedDeriv 2 Complex.exp lam = Complex.exp lam := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, Complex.deriv_exp, Complex.deriv_exp]
  refine ⟨entireEval_add_superdiagonalShift_apply_diag Complex.differentiable_exp lam 0, ?_, ?_,
    ?_, entireEval_add_superdiagonalShift_apply_of_gt Complex.differentiable_exp lam (by decide)⟩
  · simpa [Complex.deriv_exp] using
      entireEval_add_superdiagonalShift_apply_superdiag Complex.differentiable_exp lam
        (i := (0 : Fin 3)) (j := (1 : Fin 3)) rfl
  · rw [entireEval_add_superdiagonalShift_apply_le Complex.differentiable_exp lam
      (i := (0 : Fin 3)) (j := (2 : Fin 3)) (by decide)]
    norm_num [hexp2]
  · simpa [Complex.deriv_exp] using
      entireEval_add_superdiagonalShift_apply_superdiag Complex.differentiable_exp lam
        (i := (1 : Fin 3)) (j := (2 : Fin 3)) rfl

/-- Sharpness of the entireness hypothesis: for the non-entire meromorphic function
`g z = (1 - z)⁻¹`, the Maclaurin matrix series at `A = algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) 2`
diverges even though `g 2 = -1`. -/
theorem not_summable_entireCoeff_inv_one_sub_fin_two :
    let g : ℂ → ℂ := fun z ↦ (1 - z)⁻¹
    let A : Matrix (Fin 2) (Fin 2) ℂ := algebraMap ℂ _ 2
    ¬ Summable (fun m : ℕ ↦ Complex.entireCoeff g m • A ^ m) ∧ g 2 = -1 := by
  intro g A
  have hg_iter : ∀ m : ℕ, ∀ z : ℂ, z ≠ 1 →
      iteratedDeriv m g z = (m.factorial : ℂ) * ((1 - z)⁻¹) ^ (m + 1) := fun m ↦ by
    induction m with
    | zero =>
      intro z _
      simp [g]
    | succ m ih =>
      intro z hz
      have hne : 1 - z ≠ 0 := sub_ne_zero.mpr hz.symm
      have heq : iteratedDeriv m g =ᶠ[nhds z]
          fun w ↦ (m.factorial : ℂ) * ((1 - w)⁻¹) ^ (m + 1) := by
        filter_upwards [isOpen_ne.mem_nhds hz] with w hw
        exact ih w hw
      rw [iteratedDeriv_succ, heq.deriv_eq]
      have hsub : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := by
        simpa using (hasDerivAt_id z).const_sub (1 : ℂ)
      have hinv : HasDerivAt (fun w : ℂ ↦ (1 - w)⁻¹) (-(-1) / (1 - z) ^ 2) z :=
        hsub.inv hne
      have hd := (hinv.fun_pow (m + 1)).const_mul (m.factorial : ℂ)
      rw [hd.deriv, Nat.add_sub_cancel, Nat.factorial_succ]
      simp only [inv_pow]
      push_cast
      field_simp [hne]
      ring
  have hcoeff : ∀ m : ℕ, Complex.entireCoeff g m = 1 := fun m ↦ by
    have hfact : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    rw [Complex.entireCoeff, hg_iter m 0 zero_ne_one]
    simp [div_self hfact]
  refine ⟨fun hsum ↦ ?_, by norm_num [g]⟩
  let e00 := Matrix.entryLinearMap ℂ ℂ (0 : Fin 2) (0 : Fin 2)
  have he00 : Summable (fun m : ℕ ↦ e00 (Complex.entireCoeff g m • A ^ m)) :=
    hsum.map e00.toAddMonoidHom (continuous_id.matrix_elem 0 0)
  have hA00 : ∀ m : ℕ, (A ^ m) 0 0 = (2 : ℂ) ^ m := fun m ↦ by
    have hm : A ^ m = algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) ((2 : ℂ) ^ m) :=
      (map_pow (algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ)) (2 : ℂ) m).symm
    rw [hm, Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one]
  have hpow2 : Summable (fun m : ℕ ↦ (2 : ℝ) ^ m) := by
    refine he00.norm.congr fun m ↦ ?_
    simp [e00, hcoeff m, hA00 m, norm_pow]
  have htend := hpow2.tendsto_atTop_zero
  have hge : ∀ m : ℕ, (1 : ℝ) ≤ (2 : ℝ) ^ m := fun m ↦ one_le_pow₀ (by norm_num)
  exact absurd (ge_of_tendsto' htend hge) (by norm_num)

end Benchmarks

end Matrix
