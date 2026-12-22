module

public import PaperLib.Analysis.Matrix.SzegoLimit
public import PaperLib.Analysis.Matrix.ToeplitzSymbol
public import PaperLib.Analysis.Toeplitz.Basic
public import PaperLib.LinearAlgebra.Matrix.KacMurdockSzego
public import TauCeti.Analysis.Matrix.Sqrt
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Kac–Murdock–Szegő Matrices and AR(1) Spectral Densities

This module develops the analytic, spectral, and Toeplitz theory of finite Kac–Murdock–Szegő (KMS)
correlation matrices `Matrix.kacMurdockSzego N ρ` (imported from
`PaperLib.LinearAlgebra.Matrix.KacMurdockSzego`), stationary `AR(1)` covariance matrices
`Σ_N(ρ) = (1 - ρ²)⁻¹ T_N(ρ)`, and their generating functions (the Poisson kernel
`P_ρ(θ) = (1 - ρ²) / (1 - 2ρ cos θ + ρ²)` and the `AR(1)` spectral density
`f_ρ(θ) = (1 - 2ρ cos θ + ρ²)⁻¹`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Matrix.kmsCovMatrix`, `Matrix.kmsGeneratingFun`, `Matrix.ar1SpectralDensity`: definitions
  together with `_def` and `@[simp, grind =]` `_apply` API lemmas, built on canonical
  `Matrix.kacMurdockSzego`.
- `Matrix.isSymm_kmsCovMatrix`, `Matrix.isHermitian_kacMurdockSzego`,
  `Matrix.isHermitian_kmsCovMatrix`, `Matrix.isToeplitz_kacMurdockSzego`,
  `Matrix.isToeplitz_kmsCovMatrix`: basic algebraic and Toeplitz symmetry properties.
- `Matrix.one_sub_abs_sq_le_ar1Denom`, `Matrix.ar1Denom_le_one_add_abs_sq`,
  `Matrix.ar1Denom_pos`, `Matrix.inv_one_add_abs_sq_le_ar1SpectralDensity`,
  `Matrix.ar1SpectralDensity_le_inv_one_sub_abs_sq`, `Matrix.ar1SpectralDensity_pos`,
  `Matrix.kmsGeneratingFun_pos`, `Matrix.one_sub_abs_div_one_add_abs_le_kmsGeneratingFun`,
  `Matrix.kmsGeneratingFun_le_one_add_abs_div_one_sub_abs`: sharp pointwise bounds on the
  denominator, spectral density, and Poisson kernel for `|ρ| < 1`.
- `Matrix.integral_kmsGeneratingFun_mul_cos`, `Matrix.kacMurdockSzego_eq_realToeplitzSymbol`,
  `Matrix.kmsCovMatrix_eq_realToeplitzSymbol`: exact Poisson kernel Fourier coefficient identity
  and identification of KMS matrices with real symmetric Toeplitz symbol matrices.
- `Matrix.posDef_kmsCovMatrix`, `Matrix.posSemidef_kmsCovMatrix`,
  `Matrix.le_minEigenvalue_kmsCovMatrix`, `Matrix.maxEigenvalue_kmsCovMatrix_le`,
  `Matrix.sqrt_kmsCovMatrix_mul_self`, `Matrix.isSymm_sqrt_kmsCovMatrix`,
  `Matrix.sqrt_kmsCovMatrix_mul_transpose`: positive definiteness, sharp spectral bounds, and
  symmetric positive-semidefinite square root.
- `Matrix.one_add_weighted_kmsCovMatrix_eq_realToeplitzSymbol`,
  `Matrix.tendsto_inv_mul_log_det_one_add_weighted_kmsCovMatrix`: Toeplitz symbol identification
  and Szegő first limit theorem for `I + σ²⁻¹ ∑ w_i Σ_N(λ_i)`.
- `Matrix.kacMurdockSzego_two_half_witness`, `Matrix.kmsCovMatrix_two_half_witness`: concrete
  `2 × 2` positive-definiteness and determinant witnesses at `ρ = 1 / 2`.

## References

* Hugo J. Bello, *Granger causality test for heteroskedastic and structural-break time series
  using generalized least squares*, arXiv:2301.03085 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped Real MatrixOrder
open Filter MeasureTheory

namespace Matrix

/-! ### 1. Definitions -/

/-- The `N × N` stationary `AR(1)` covariance matrix `(1 - ρ ^ 2)⁻¹ • kacMurdockSzego N ρ`. -/
def kmsCovMatrix (N : ℕ) (ρ : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  (1 - ρ ^ 2)⁻¹ • kacMurdockSzego N ρ

/-- Definitional expansion of `Matrix.kmsCovMatrix`. -/
theorem kmsCovMatrix_def (N : ℕ) (ρ : ℝ) :
    kmsCovMatrix N ρ = (1 - ρ ^ 2)⁻¹ • kacMurdockSzego N ρ :=
  rfl

/-- Entry formula for `Matrix.kmsCovMatrix`. -/
@[simp, grind =]
theorem kmsCovMatrix_apply (N : ℕ) (ρ : ℝ) (i j : Fin N) :
    kmsCovMatrix N ρ i j = (1 - ρ ^ 2)⁻¹ * ρ ^ Int.natAbs ((i : ℤ) - j) :=
  rfl

/-- The Poisson kernel generating function `(1 - ρ ^ 2) / (1 - 2 * ρ * cos θ + ρ ^ 2)` of the
Kac–Murdock–Szegő matrix family. -/
def kmsGeneratingFun (ρ θ : ℝ) : ℝ :=
  (1 - ρ ^ 2) / (1 - 2 * ρ * Real.cos θ + ρ ^ 2)

/-- Definitional expansion of `Matrix.kmsGeneratingFun`. -/
theorem kmsGeneratingFun_def (ρ : ℝ) :
    kmsGeneratingFun ρ = fun θ ↦ (1 - ρ ^ 2) / (1 - 2 * ρ * Real.cos θ + ρ ^ 2) :=
  rfl

/-- Evaluation formula for `Matrix.kmsGeneratingFun`. -/
@[simp, grind =]
theorem kmsGeneratingFun_apply (ρ θ : ℝ) :
    kmsGeneratingFun ρ θ = (1 - ρ ^ 2) / (1 - 2 * ρ * Real.cos θ + ρ ^ 2) :=
  rfl

/-- The stationary `AR(1)` spectral density `(1 - 2 * ρ * cos θ + ρ ^ 2)⁻¹`. -/
def ar1SpectralDensity (ρ θ : ℝ) : ℝ :=
  (1 - 2 * ρ * Real.cos θ + ρ ^ 2)⁻¹

/-- Definitional expansion of `Matrix.ar1SpectralDensity`. -/
theorem ar1SpectralDensity_def (ρ : ℝ) :
    ar1SpectralDensity ρ = fun θ ↦ (1 - 2 * ρ * Real.cos θ + ρ ^ 2)⁻¹ :=
  rfl

/-- Evaluation formula for `Matrix.ar1SpectralDensity`. -/
@[simp, grind =]
theorem ar1SpectralDensity_apply (ρ θ : ℝ) :
    ar1SpectralDensity ρ θ = (1 - 2 * ρ * Real.cos θ + ρ ^ 2)⁻¹ :=
  rfl

/-! ### 2. Basic Algebraic, Symmetry, and Regularity Properties -/

/-- At `ρ = 0`, the `AR(1)` covariance matrix is the identity matrix. -/
@[simp]
theorem kmsCovMatrix_zero (N : ℕ) : kmsCovMatrix N 0 = 1 := by
  rw [kmsCovMatrix_def, kacMurdockSzego_zero]
  norm_num

/-- Every diagonal entry of `Matrix.kmsCovMatrix N ρ` equals `(1 - ρ ^ 2)⁻¹`. -/
theorem kmsCovMatrix_diag (N : ℕ) (ρ : ℝ) (i : Fin N) :
    kmsCovMatrix N ρ i i = (1 - ρ ^ 2)⁻¹ := by
  simp

/-- Every stationary `AR(1)` covariance matrix is symmetric. -/
theorem isSymm_kmsCovMatrix (N : ℕ) (ρ : ℝ) : (kmsCovMatrix N ρ).IsSymm := by
  rw [kmsCovMatrix_def]
  exact (isSymm_kacMurdockSzego N ρ).smul _

/-- Every real Kac–Murdock–Szegő matrix is Hermitian. -/
theorem isHermitian_kacMurdockSzego (N : ℕ) (ρ : ℝ) : (kacMurdockSzego N ρ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact isSymm_kacMurdockSzego N ρ

/-- Every stationary `AR(1)` covariance matrix is Hermitian. -/
theorem isHermitian_kmsCovMatrix (N : ℕ) (ρ : ℝ) : (kmsCovMatrix N ρ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact isSymm_kmsCovMatrix N ρ

/-- Every Kac–Murdock–Szegő matrix over a monoid is Toeplitz. -/
theorem isToeplitz_kacMurdockSzego {R : Type*} [Monoid R] (N : ℕ) (ρ : R) :
    (kacMurdockSzego N ρ).IsToeplitz := by
  intro i j i' j' hij
  simp only [kacMurdockSzego_apply, hij]

/-- Every stationary `AR(1)` covariance matrix is Toeplitz. -/
theorem isToeplitz_kmsCovMatrix (N : ℕ) (ρ : ℝ) : (kmsCovMatrix N ρ).IsToeplitz := by
  rw [kmsCovMatrix_def]
  exact (isToeplitz_kacMurdockSzego N ρ).smul _

/-- At `ρ = 0`, the KMS generating function is identically `1`. -/
theorem kmsGeneratingFun_zero (θ : ℝ) : kmsGeneratingFun 0 θ = 1 := by
  simp

/-- At `ρ = 0`, the `AR(1)` spectral density is identically `1`. -/
theorem ar1SpectralDensity_zero (θ : ℝ) : ar1SpectralDensity 0 θ = 1 := by
  simp

/-- The KMS generating function is `(1 - ρ ^ 2)` times the `AR(1)` spectral density. -/
theorem kmsGeneratingFun_eq_mul_ar1SpectralDensity (ρ θ : ℝ) :
    kmsGeneratingFun ρ θ = (1 - ρ ^ 2) * ar1SpectralDensity ρ θ := by
  rw [kmsGeneratingFun_apply, ar1SpectralDensity_apply, div_eq_mul_inv]

/-- The `AR(1)` spectral density is `2π`-periodic in `θ`. -/
theorem periodic_ar1SpectralDensity (ρ : ℝ) :
    Function.Periodic (ar1SpectralDensity ρ) (2 * Real.pi) := fun θ ↦ by
  simp only [ar1SpectralDensity_apply, Real.cos_add_two_pi]

/-- The KMS generating function is `2π`-periodic in `θ`. -/
theorem periodic_kmsGeneratingFun (ρ : ℝ) :
    Function.Periodic (kmsGeneratingFun ρ) (2 * Real.pi) := fun θ ↦ by
  simp only [kmsGeneratingFun_apply, Real.cos_add_two_pi]

/-- The `AR(1)` spectral density is an even function of `θ`. -/
theorem ar1SpectralDensity_neg (ρ θ : ℝ) :
    ar1SpectralDensity ρ (-θ) = ar1SpectralDensity ρ θ := by
  simp only [ar1SpectralDensity_apply, Real.cos_neg]

/-- The KMS generating function is an even function of `θ`. -/
theorem kmsGeneratingFun_neg (ρ θ : ℝ) :
    kmsGeneratingFun ρ (-θ) = kmsGeneratingFun ρ θ := by
  simp only [kmsGeneratingFun_apply, Real.cos_neg]

/-! ### 3. Sharp Pointwise Bounds on the Denominator and Spectral Density -/

/-- Lower bound `(1 - |ρ|) ^ 2 ≤ 1 - 2 * ρ * cos θ + ρ ^ 2`. -/
theorem one_sub_abs_sq_le_ar1Denom (ρ θ : ℝ) :
    (1 - |ρ|) ^ 2 ≤ 1 - 2 * ρ * Real.cos θ + ρ ^ 2 := by
  have hcos : ρ * Real.cos θ ≤ |ρ| := by
    calc
      ρ * Real.cos θ ≤ |ρ * Real.cos θ| := le_abs_self _
      _ = |ρ| * |Real.cos θ| := abs_mul ρ (Real.cos θ)
      _ ≤ |ρ| * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) (abs_nonneg ρ)
      _ = |ρ| := mul_one _
  have hsq : |ρ| ^ 2 = ρ ^ 2 := sq_abs ρ
  nlinarith

/-- Upper bound `1 - 2 * ρ * cos θ + ρ ^ 2 ≤ (1 + |ρ|) ^ 2`. -/
theorem ar1Denom_le_one_add_abs_sq (ρ θ : ℝ) :
    1 - 2 * ρ * Real.cos θ + ρ ^ 2 ≤ (1 + |ρ|) ^ 2 := by
  have hcos : -|ρ| ≤ ρ * Real.cos θ := by
    have h := neg_abs_le (ρ * Real.cos θ)
    have hmul : |ρ * Real.cos θ| ≤ |ρ| := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) (abs_nonneg ρ)).trans_eq (mul_one _)
    linarith
  have hsq : |ρ| ^ 2 = ρ ^ 2 := sq_abs ρ
  nlinarith

/-- Strict positivity of `1 - 2 * ρ * cos θ + ρ ^ 2` for `|ρ| < 1`. -/
theorem ar1Denom_pos {ρ : ℝ} (hρ : |ρ| < 1) (θ : ℝ) :
    0 < 1 - 2 * ρ * Real.cos θ + ρ ^ 2 := by
  have h1 : 0 < (1 - |ρ|) ^ 2 := sq_pos_of_pos (sub_pos.mpr hρ)
  exact lt_of_lt_of_le h1 (one_sub_abs_sq_le_ar1Denom ρ θ)

/-- Continuity of the `AR(1)` spectral density for `|ρ| < 1`. -/
theorem continuous_ar1SpectralDensity {ρ : ℝ} (hρ : |ρ| < 1) :
    Continuous (ar1SpectralDensity ρ) := by
  rw [ar1SpectralDensity_def]
  exact Continuous.inv₀ (by fun_prop) fun θ ↦ (ar1Denom_pos hρ θ).ne'

/-- Continuity of the KMS generating function for `|ρ| < 1`. -/
theorem continuous_kmsGeneratingFun {ρ : ℝ} (hρ : |ρ| < 1) :
    Continuous (kmsGeneratingFun ρ) := by
  rw [kmsGeneratingFun_def]
  exact continuous_const.div (by fun_prop) fun θ ↦ (ar1Denom_pos hρ θ).ne'

/-- Sharp lower bound `((1 + |ρ|) ^ 2)⁻¹ ≤ ar1SpectralDensity ρ θ` for `|ρ| < 1`. -/
theorem inv_one_add_abs_sq_le_ar1SpectralDensity {ρ : ℝ} (hρ : |ρ| < 1) (θ : ℝ) :
    ((1 + |ρ|) ^ 2)⁻¹ ≤ ar1SpectralDensity ρ θ := by
  rw [ar1SpectralDensity_apply]
  exact inv_anti₀ (ar1Denom_pos hρ θ) (ar1Denom_le_one_add_abs_sq ρ θ)

/-- Sharp upper bound `ar1SpectralDensity ρ θ ≤ ((1 - |ρ|) ^ 2)⁻¹` for `|ρ| < 1`. -/
theorem ar1SpectralDensity_le_inv_one_sub_abs_sq {ρ : ℝ} (hρ : |ρ| < 1) (θ : ℝ) :
    ar1SpectralDensity ρ θ ≤ ((1 - |ρ|) ^ 2)⁻¹ := by
  rw [ar1SpectralDensity_apply]
  exact inv_anti₀ (sq_pos_of_pos (sub_pos.mpr hρ)) (one_sub_abs_sq_le_ar1Denom ρ θ)

/-- Strict positivity of the `AR(1)` spectral density for `|ρ| < 1`. -/
theorem ar1SpectralDensity_pos {ρ : ℝ} (hρ : |ρ| < 1) (θ : ℝ) :
    0 < ar1SpectralDensity ρ θ := by
  rw [ar1SpectralDensity_apply]
  exact inv_pos.mpr (ar1Denom_pos hρ θ)

/-- Strict positivity of the KMS generating function for `|ρ| < 1`. -/
theorem kmsGeneratingFun_pos {ρ : ℝ} (hρ : |ρ| < 1) (θ : ℝ) :
    0 < kmsGeneratingFun ρ θ := by
  rw [kmsGeneratingFun_apply]
  have hnum : 0 < 1 - ρ ^ 2 := by
    have : ρ ^ 2 < 1 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg ρ]
    linarith
  exact div_pos hnum (ar1Denom_pos hρ θ)

/-- Sharp lower bound `(1 - |ρ|) / (1 + |ρ|) ≤ kmsGeneratingFun ρ θ` for `|ρ| < 1`. -/
theorem one_sub_abs_div_one_add_abs_le_kmsGeneratingFun {ρ : ℝ} (hρ : |ρ| < 1) (θ : ℝ) :
    (1 - |ρ|) / (1 + |ρ|) ≤ kmsGeneratingFun ρ θ := by
  rw [kmsGeneratingFun_eq_mul_ar1SpectralDensity]
  have h1 : 0 < 1 + |ρ| := by linarith [abs_nonneg ρ]
  have hnum : 1 - ρ ^ 2 = (1 - |ρ|) * (1 + |ρ|) := by
    have hsq : |ρ| ^ 2 = ρ ^ 2 := sq_abs ρ
    nlinarith
  have h0 : 0 ≤ 1 - ρ ^ 2 := by
    rw [hnum]
    exact mul_nonneg (sub_nonneg.mpr hρ.le) h1.le
  calc
    (1 - |ρ|) / (1 + |ρ|) = (1 - ρ ^ 2) * ((1 + |ρ|) ^ 2)⁻¹ := by
      rw [hnum]
      field_simp
    _ ≤ (1 - ρ ^ 2) * ar1SpectralDensity ρ θ :=
      mul_le_mul_of_nonneg_left (inv_one_add_abs_sq_le_ar1SpectralDensity hρ θ) h0

/-- Sharp upper bound `kmsGeneratingFun ρ θ ≤ (1 + |ρ|) / (1 - |ρ|)` for `|ρ| < 1`. -/
theorem kmsGeneratingFun_le_one_add_abs_div_one_sub_abs {ρ : ℝ} (hρ : |ρ| < 1) (θ : ℝ) :
    kmsGeneratingFun ρ θ ≤ (1 + |ρ|) / (1 - |ρ|) := by
  rw [kmsGeneratingFun_eq_mul_ar1SpectralDensity]
  have h1 : 0 < 1 - |ρ| := sub_pos.mpr hρ
  have hnum : 1 - ρ ^ 2 = (1 - |ρ|) * (1 + |ρ|) := by
    have hsq : |ρ| ^ 2 = ρ ^ 2 := sq_abs ρ
    nlinarith
  have h0 : 0 ≤ 1 - ρ ^ 2 := by
    rw [hnum]
    exact mul_nonneg h1.le (by linarith [abs_nonneg ρ])
  calc
    (1 - ρ ^ 2) * ar1SpectralDensity ρ θ ≤ (1 - ρ ^ 2) * ((1 - |ρ|) ^ 2)⁻¹ :=
      mul_le_mul_of_nonneg_left (ar1SpectralDensity_le_inv_one_sub_abs_sq hρ θ) h0
    _ = (1 + |ρ|) / (1 - |ρ|) := by
      rw [hnum]
      field_simp

/-! ### 4. Poisson Kernel Fourier Identity and Toeplitz Symbol Identification -/

private theorem intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) {a b : ℝ}
    (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ θ in a..b, (∑ i ∈ s, f i θ) = ∑ i ∈ s, ∫ θ in a..b, f i θ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert x s hx ih =>
    have hfx : IntervalIntegrable (f x) volume a b := hf x (Finset.mem_insert_self x s)
    have hfs : IntervalIntegrable (fun θ ↦ ∑ i ∈ s, f i θ) volume a b := by
      have hfun : (fun θ ↦ ∑ i ∈ s, f i θ) = ∑ i ∈ s, f i :=
        funext fun θ ↦ (Finset.sum_apply θ s f).symm
      rw [hfun]
      exact IntervalIntegrable.sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hcongr : (fun θ ↦ ∑ i ∈ insert x s, f i θ) =
        fun θ ↦ f x θ + ∑ i ∈ s, f i θ := by
      ext θ
      exact Finset.sum_insert hx
    rw [hcongr, intervalIntegral.integral_add hfx hfs, Finset.sum_insert hx,
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

private theorem integral_cos_int_mul (m : ℤ) :
    ∫ θ in -Real.pi..Real.pi, Real.cos ((m : ℝ) * θ) = if m = 0 then 2 * Real.pi else 0 := by
  split_ifs with hm
  · subst hm
    simp [two_mul]
  · have hm' : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
    rw [intervalIntegral.integral_comp_mul_left (f := Real.cos) hm', integral_cos]
    have h1 : Real.sin ((m : ℝ) * Real.pi) = 0 := by
      simpa [mul_comm] using Real.sin_int_mul_pi m
    have h2 : Real.sin ((m : ℝ) * -Real.pi) = 0 := by
      rw [mul_neg, Real.sin_neg, h1, neg_zero]
    rw [h1, h2, sub_self, smul_zero]

private theorem integral_cos_nat_mul_cos_nat (n k : ℕ) :
    ∫ θ in -Real.pi..Real.pi, Real.cos ((n : ℝ) * θ) * Real.cos ((k : ℝ) * θ) =
      if n = k then (if k = 0 then 2 * Real.pi else Real.pi) else 0 := by
  have hcongr :
      ∫ θ in -Real.pi..Real.pi, Real.cos ((n : ℝ) * θ) * Real.cos ((k : ℝ) * θ) =
        2⁻¹ * ((∫ θ in -Real.pi..Real.pi, Real.cos ((((n : ℤ) + (k : ℤ) : ℤ) : ℝ) * θ)) +
          ∫ θ in -Real.pi..Real.pi, Real.cos ((((n : ℤ) - (k : ℤ) : ℤ) : ℝ) * θ)) := by
    rw [← intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hadd : Real.cos ((((n : ℤ) + (k : ℤ) : ℤ) : ℝ) * θ) =
        Real.cos ((n : ℝ) * θ) * Real.cos ((k : ℝ) * θ) -
        Real.sin ((n : ℝ) * θ) * Real.sin ((k : ℝ) * θ) := by
      have : ((((n : ℤ) + (k : ℤ) : ℤ) : ℝ) * θ) = (n : ℝ) * θ + (k : ℝ) * θ := by
        push_cast; ring
      rw [this, Real.cos_add]
    have hsub : Real.cos ((((n : ℤ) - (k : ℤ) : ℤ) : ℝ) * θ) =
        Real.cos ((n : ℝ) * θ) * Real.cos ((k : ℝ) * θ) +
        Real.sin ((n : ℝ) * θ) * Real.sin ((k : ℝ) * θ) := by
      have : ((((n : ℤ) - (k : ℤ) : ℤ) : ℝ) * θ) = (n : ℝ) * θ - (k : ℝ) * θ := by
        push_cast; ring
      rw [this, Real.cos_sub]
    linarith
  rw [hcongr, integral_cos_int_mul, integral_cos_int_mul]
  by_cases hnk : n = k
  · subst hnk
    simp only [sub_self, ↓reduceIte]
    by_cases hk : n = 0
    · subst hk
      simp only [Nat.cast_zero, add_zero, ↓reduceIte]
      ring
    · have h2n : ((n : ℤ) + (n : ℤ)) ≠ 0 := by omega
      simp only [hk, h2n, ↓reduceIte, zero_add]
      ring
  · have hsub : ((n : ℤ) - (k : ℤ)) ≠ 0 := by omega
    have hadd : ((n : ℤ) + (k : ℤ)) ≠ 0 := by omega
    simp only [hnk, hsub, hadd, ↓reduceIte, add_zero, mul_zero]

private theorem complex_re_inv_one_sub_mul_exp (ρ θ : ℝ) :
    ((1 - (ρ : ℂ) * Complex.exp (Complex.I * θ))⁻¹).re =
      (1 - ρ * Real.cos θ) / (1 - 2 * ρ * Real.cos θ + ρ ^ 2) := by
  set z : ℂ := 1 - (ρ : ℂ) * Complex.exp (Complex.I * θ)
  have hexp_re : (Complex.exp (Complex.I * (θ : ℂ))).re = Real.cos θ := by
    rw [mul_comm, Complex.exp_ofReal_mul_I_re]
  have hexp_im : (Complex.exp (Complex.I * (θ : ℂ))).im = Real.sin θ := by
    rw [mul_comm, Complex.exp_ofReal_mul_I_im]
  have hz_re : z.re = 1 - ρ * Real.cos θ := by
    simp [z, hexp_re]
  have hz_im : z.im = -(ρ * Real.sin θ) := by
    simp [z, hexp_im]
  have hnormSq : Complex.normSq z = 1 - 2 * ρ * Real.cos θ + ρ ^ 2 := by
    rw [Complex.normSq_apply, hz_re, hz_im]
    have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    nlinarith
  rw [Complex.inv_re, hz_re, hnormSq]

private theorem tendsto_sum_pow_mul_cos {ρ : ℝ} (hρ : |ρ| < 1) (θ : ℝ) :
    Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.range M, ρ ^ n * Real.cos ((n : ℝ) * θ))
      atTop (nhds ((1 - ρ * Real.cos θ) / (1 - 2 * ρ * Real.cos θ + ρ ^ 2))) := by
  set w : ℂ := (ρ : ℂ) * Complex.exp (Complex.I * θ)
  have hw_norm : ‖w‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hexp : ‖Complex.exp (Complex.I * θ)‖ = 1 := by
      rw [mul_comm]
      exact Complex.norm_exp_ofReal_mul_I θ
    rw [hexp, mul_one]
    exact hρ
  have hsum : HasSum (fun n : ℕ ↦ w ^ n) (1 - w)⁻¹ :=
    hasSum_geometric_of_norm_lt_one hw_norm
  have hre : Tendsto (fun M : ℕ ↦ (∑ n ∈ Finset.range M, w ^ n).re)
      atTop (nhds ((1 - w)⁻¹).re) :=
    (Complex.continuous_re.tendsto _).comp hsum.tendsto_sum_nat
  rw [complex_re_inv_one_sub_mul_exp ρ θ] at hre
  refine hre.congr fun M ↦ ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [mul_pow, ← Complex.ofReal_pow, ← Complex.exp_natCast_mul]
  have hmul : (n : ℂ) * (Complex.I * (θ : ℂ)) = (((n : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hmul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero]

/-- Exact Poisson kernel Fourier cosine identity for `|ρ| < 1`:
`(2π)⁻¹ ∫_{-π}^{π} P_ρ(θ) cos(k θ) dθ = ρ ^ k`. -/
theorem integral_kmsGeneratingFun_mul_cos {ρ : ℝ} (hρ : |ρ| < 1) (k : ℕ) :
    (2 * Real.pi)⁻¹ * ∫ θ in -Real.pi..Real.pi,
      kmsGeneratingFun ρ θ * Real.cos ((k : ℝ) * θ) = ρ ^ k := by
  let F : ℕ → ℝ → ℝ := fun M θ ↦
    (2 * ∑ n ∈ Finset.range M, ρ ^ n * Real.cos ((n : ℝ) * θ) - 1) * Real.cos ((k : ℝ) * θ)
  let bound : ℝ → ℝ := fun _ ↦ 2 * (1 - |ρ|)⁻¹ + 1
  have hlim_pt : ∀ θ : ℝ,
      Tendsto (fun M ↦ F M θ) atTop (nhds (kmsGeneratingFun ρ θ * Real.cos ((k : ℝ) * θ))) := by
    intro θ
    have h1 := ((tendsto_sum_pow_mul_cos hρ θ).const_mul 2).sub_const 1
    have h2 := h1.mul_const (Real.cos ((k : ℝ) * θ))
    have heq :
        2 * ((1 - ρ * Real.cos θ) / (1 - 2 * ρ * Real.cos θ + ρ ^ 2)) - 1 =
          kmsGeneratingFun ρ θ := by
      have hden : 1 - 2 * ρ * Real.cos θ + ρ ^ 2 ≠ 0 := (ar1Denom_pos hρ θ).ne'
      rw [kmsGeneratingFun_apply]
      field_simp [hden]
      ring
    simpa [F, heq] using h2
  have hmeas : ∀ M : ℕ,
      AEStronglyMeasurable (F M) (volume.restrict (Set.uIoc (-Real.pi) Real.pi)) :=
    fun M ↦ (Continuous.aestronglyMeasurable (by unfold F; fun_prop))
  have hbound_int : IntervalIntegrable bound volume (-Real.pi) Real.pi :=
    intervalIntegrable_const
  have hbound : ∀ M : ℕ, ∀ᵐ θ ∂volume, θ ∈ Set.uIoc (-Real.pi) Real.pi → ‖F M θ‖ ≤ bound θ := by
    intro M
    refine Filter.Eventually.of_forall fun θ _ ↦ ?_
    rw [Real.norm_eq_abs]
    have hsum_le :
        |∑ n ∈ Finset.range M, ρ ^ n * Real.cos ((n : ℝ) * θ)| ≤ (1 - |ρ|)⁻¹ := by
      calc
        |∑ n ∈ Finset.range M, ρ ^ n * Real.cos ((n : ℝ) * θ)|
            ≤ ∑ n ∈ Finset.range M, |ρ ^ n * Real.cos ((n : ℝ) * θ)| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ n ∈ Finset.range M, |ρ| ^ n := by
              refine Finset.sum_le_sum fun n _ ↦ ?_
              rw [abs_mul, abs_pow]
              exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _)
                (pow_nonneg (abs_nonneg ρ) n)).trans_eq (mul_one _)
        _ ≤ (1 - |ρ|)⁻¹ := by
              rw [geom_sum_eq (ne_of_lt hρ)]
              have h1 : 0 < 1 - |ρ| := sub_pos.mpr hρ
              have h2 : 0 ≤ |ρ| ^ M := pow_nonneg (abs_nonneg ρ) M
              have h3 : (|ρ| ^ M - 1) / (|ρ| - 1) = (1 - |ρ| ^ M) / (1 - |ρ|) := by
                field_simp [h1.ne', (sub_ne_zero.mpr hρ.ne)]
                ring
              rw [h3, div_eq_mul_inv]
              exact (mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr h1.le)).trans_eq
                (one_mul _)
    have hcos_le : |Real.cos ((k : ℝ) * θ)| ≤ 1 := Real.abs_cos_le_one _
    calc
      |F M θ| = |2 * ∑ n ∈ Finset.range M, ρ ^ n * Real.cos ((n : ℝ) * θ) - 1| *
          |Real.cos ((k : ℝ) * θ)| := abs_mul _ _
      _ ≤ |2 * ∑ n ∈ Finset.range M, ρ ^ n * Real.cos ((n : ℝ) * θ) - 1| * 1 :=
          mul_le_mul_of_nonneg_left hcos_le (abs_nonneg _)
      _ = |2 * ∑ n ∈ Finset.range M, ρ ^ n * Real.cos ((n : ℝ) * θ) - 1| := mul_one _
      _ ≤ |2 * ∑ n ∈ Finset.range M, ρ ^ n * Real.cos ((n : ℝ) * θ)| + |1| := abs_sub _ _
      _ = 2 * |∑ n ∈ Finset.range M, ρ ^ n * Real.cos ((n : ℝ) * θ)| + 1 := by
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2), abs_one]
      _ ≤ 2 * (1 - |ρ|)⁻¹ + 1 := by linarith
  have htend_int :
      Tendsto (fun M ↦ ∫ θ in -Real.pi..Real.pi, F M θ) atTop
        (nhds (∫ θ in -Real.pi..Real.pi, kmsGeneratingFun ρ θ * Real.cos ((k : ℝ) * θ))) :=
    intervalIntegral.tendsto_integral_filter_of_dominated_convergence bound
      (Eventually.of_forall hmeas) (Eventually.of_forall hbound) hbound_int
      (Eventually.of_forall fun θ _ ↦ hlim_pt θ)
  have htend_scaled :
      Tendsto (fun M ↦ (2 * Real.pi)⁻¹ * ∫ θ in -Real.pi..Real.pi, F M θ) atTop
        (nhds ((2 * Real.pi)⁻¹ *
          ∫ θ in -Real.pi..Real.pi, kmsGeneratingFun ρ θ * Real.cos ((k : ℝ) * θ))) :=
    htend_int.const_mul _
  have hevent_const :
      ∀ᶠ M : ℕ in atTop, (2 * Real.pi)⁻¹ * ∫ θ in -Real.pi..Real.pi, F M θ = ρ ^ k := by
    filter_upwards [Filter.eventually_gt_atTop k] with M hM
    have hint_F :
        ∫ θ in -Real.pi..Real.pi, F M θ =
          2 * (∑ n ∈ Finset.range M, ρ ^ n *
            ∫ θ in -Real.pi..Real.pi, Real.cos ((n : ℝ) * θ) * Real.cos ((k : ℝ) * θ)) -
          ∫ θ in -Real.pi..Real.pi, Real.cos ((k : ℝ) * θ) := by
      have hrewrite :
          (fun θ ↦ F M θ) =
            (fun θ ↦ (∑ n ∈ Finset.range M,
                (2 * ρ ^ n) * (Real.cos ((n : ℝ) * θ) * Real.cos ((k : ℝ) * θ))) -
              Real.cos ((k : ℝ) * θ)) := by
        ext θ
        simp only [F, sub_mul, one_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      rw [hrewrite, intervalIntegral.integral_sub
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral_finset_sum (Finset.range M) _ fun n _ ↦
          Continuous.intervalIntegrable (by fun_prop) _ _]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [intervalIntegral.integral_const_mul, mul_assoc]
    rw [hint_F]
    have hsum_eval :
        ∑ n ∈ Finset.range M, ρ ^ n *
          ∫ θ in -Real.pi..Real.pi, Real.cos ((n : ℝ) * θ) * Real.cos ((k : ℝ) * θ) =
        ρ ^ k * (if k = 0 then 2 * Real.pi else Real.pi) := by
      have hterm : ∀ n ∈ Finset.range M,
          ρ ^ n * (∫ θ in -Real.pi..Real.pi, Real.cos ((n : ℝ) * θ) * Real.cos ((k : ℝ) * θ)) =
            if n = k then ρ ^ k * (if k = 0 then 2 * Real.pi else Real.pi) else 0 := by
        intro n _
        rw [integral_cos_nat_mul_cos_nat]
        by_cases hnk : n = k
        · subst hnk
          simp
        · simp [hnk]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      simp [Finset.mem_range.mpr hM]
    have hcos_k :
        ∫ θ in -Real.pi..Real.pi, Real.cos ((k : ℝ) * θ) =
          if k = 0 then 2 * Real.pi else 0 := by
      simpa using integral_cos_int_mul (k : ℤ)
    rw [hsum_eval, hcos_k]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    by_cases hk : k = 0
    · subst hk
      simp only [↓reduceIte, pow_zero, one_mul]
      field_simp [hpi]
      ring
    · simp only [hk, ↓reduceIte, sub_zero]
      field_simp [hpi]
  exact tendsto_nhds_unique htend_scaled
    (tendsto_const_nhds.congr' (hevent_const.mono fun _ h ↦ h.symm))

/-- Identification of the Kac–Murdock–Szegő matrix as a real symmetric Toeplitz symbol matrix
for `|ρ| < 1`. -/
theorem kacMurdockSzego_eq_realToeplitzSymbol (N : ℕ) {ρ : ℝ} (hρ : |ρ| < 1) :
    kacMurdockSzego N ρ = realToeplitzSymbol N (kmsGeneratingFun ρ) := by
  ext i j
  rw [kacMurdockSzego_apply, realToeplitzSymbol_apply]
  have hcos : ∀ θ : ℝ,
      Real.cos (((i : ℝ) - (j : ℝ)) * θ) =
        Real.cos ((Int.natAbs ((i : ℤ) - j) : ℝ) * θ) := by
    intro θ
    rcases le_or_gt (j : ℕ) (i : ℕ) with hij | hij
    · have hnonneg : (0 : ℤ) ≤ (i : ℤ) - j := by omega
      have hcast : ((Int.natAbs ((i : ℤ) - j) : ℤ) : ℝ) = (i : ℝ) - (j : ℝ) := by
        rw [Int.natAbs_of_nonneg hnonneg]
        push_cast
        rfl
      have hcast' : (Int.natAbs ((i : ℤ) - j) : ℝ) = (i : ℝ) - (j : ℝ) := by
        simpa using hcast
      rw [hcast']
    · have hnonpos : (i : ℤ) - j ≤ 0 := by omega
      have hcast : ((Int.natAbs ((i : ℤ) - j) : ℤ) : ℝ) = -((i : ℝ) - (j : ℝ)) := by
        rw [Int.ofNat_natAbs_of_nonpos hnonpos]
        push_cast
        ring
      have hcast' : (Int.natAbs ((i : ℤ) - j) : ℝ) = -((i : ℝ) - (j : ℝ)) := by
        simpa using hcast
      rw [hcast', neg_mul, Real.cos_neg]
  have hint :
      ∫ θ in -Real.pi..Real.pi, kmsGeneratingFun ρ θ * Real.cos (((i : ℝ) - (j : ℝ)) * θ) =
        ∫ θ in -Real.pi..Real.pi,
          kmsGeneratingFun ρ θ * Real.cos ((Int.natAbs ((i : ℤ) - j) : ℝ) * θ) :=
    intervalIntegral.integral_congr fun θ _ ↦ by rw [hcos θ]
  rw [hint, integral_kmsGeneratingFun_mul_cos hρ]

/-- Identification of the stationary `AR(1)` covariance matrix as the real symmetric Toeplitz
symbol matrix of `Matrix.ar1SpectralDensity ρ` for `|ρ| < 1`. -/
theorem kmsCovMatrix_eq_realToeplitzSymbol (N : ℕ) {ρ : ℝ} (hρ : |ρ| < 1) :
    kmsCovMatrix N ρ = realToeplitzSymbol N (ar1SpectralDensity ρ) := by
  rw [kmsCovMatrix_def, kacMurdockSzego_eq_realToeplitzSymbol N hρ, ← realToeplitzSymbol_smul]
  congr 1
  ext θ
  have hne : 1 - ρ ^ 2 ≠ 0 := by
    have : ρ ^ 2 < 1 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg ρ]
    linarith
  simp only [Pi.smul_apply, smul_eq_mul, kmsGeneratingFun_eq_mul_ar1SpectralDensity,
    inv_mul_cancel_left₀ hne]

/-! ### 5. Positive Definiteness, Eigenvalue Bounds, and Square Root -/

private theorem minEigenvalue_congr {N : ℕ} [NeZero N] {A B : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (h : A = B) :
    hA.minEigenvalue = hB.minEigenvalue := by
  subst h
  rfl

private theorem maxEigenvalue_congr {N : ℕ} [NeZero N] {A B : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (h : A = B) :
    hA.maxEigenvalue = hB.maxEigenvalue := by
  subst h
  rfl

/-- Every stationary `AR(1)` covariance matrix with `|ρ| < 1` is positive definite. -/
theorem posDef_kmsCovMatrix (N : ℕ) {ρ : ℝ} (hρ : |ρ| < 1) :
    (kmsCovMatrix N ρ).PosDef := by
  rw [kmsCovMatrix_eq_realToeplitzSymbol N hρ]
  exact posDef_realToeplitzSymbol_of_nonneg_of_continuous_pos
    (continuous_ar1SpectralDensity hρ).continuousOn
    (fun θ _ ↦ (ar1SpectralDensity_pos hρ θ).le)
    ⟨0, ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩, ar1SpectralDensity_pos hρ 0⟩

/-- Every stationary `AR(1)` covariance matrix with `|ρ| < 1` is positive semidefinite. -/
theorem posSemidef_kmsCovMatrix (N : ℕ) {ρ : ℝ} (hρ : |ρ| < 1) :
    (kmsCovMatrix N ρ).PosSemidef :=
  (posDef_kmsCovMatrix N hρ).posSemidef

/-- Sharp lower bound `((1 + |ρ|) ^ 2)⁻¹` on the minimum eigenvalue of `kmsCovMatrix N ρ`. -/
theorem le_minEigenvalue_kmsCovMatrix (N : ℕ) [NeZero N] {ρ : ℝ} (hρ : |ρ| < 1) :
    ((1 + |ρ|) ^ 2)⁻¹ ≤ (isHermitian_kmsCovMatrix N ρ).minEigenvalue := by
  rw [minEigenvalue_congr (isHermitian_kmsCovMatrix N ρ)
    (isHermitian_realToeplitzSymbol N (ar1SpectralDensity ρ))
    (kmsCovMatrix_eq_realToeplitzSymbol N hρ)]
  exact le_minEigenvalue_realToeplitzSymbol (N := N)
    ((continuous_ar1SpectralDensity hρ).intervalIntegrable _ _)
    (fun θ _ ↦ inv_one_add_abs_sq_le_ar1SpectralDensity hρ θ)

/-- Sharp upper bound `((1 - |ρ|) ^ 2)⁻¹` on the maximum eigenvalue of `kmsCovMatrix N ρ`. -/
theorem maxEigenvalue_kmsCovMatrix_le (N : ℕ) [NeZero N] {ρ : ℝ} (hρ : |ρ| < 1) :
    (isHermitian_kmsCovMatrix N ρ).maxEigenvalue ≤ ((1 - |ρ|) ^ 2)⁻¹ := by
  rw [maxEigenvalue_congr (isHermitian_kmsCovMatrix N ρ)
    (isHermitian_realToeplitzSymbol N (ar1SpectralDensity ρ))
    (kmsCovMatrix_eq_realToeplitzSymbol N hρ)]
  exact maxEigenvalue_realToeplitzSymbol_le (N := N)
    ((continuous_ar1SpectralDensity hρ).intervalIntegrable _ _)
    (fun θ _ ↦ ar1SpectralDensity_le_inv_one_sub_abs_sq hρ θ)

/-- The matrix square root `CFC.sqrt (kmsCovMatrix N ρ)` squares back to `kmsCovMatrix N ρ`. -/
theorem sqrt_kmsCovMatrix_mul_self (N : ℕ) {ρ : ℝ} (hρ : |ρ| < 1) :
    CFC.sqrt (kmsCovMatrix N ρ) * CFC.sqrt (kmsCovMatrix N ρ) = kmsCovMatrix N ρ :=
  CFC.sqrt_mul_sqrt_self (kmsCovMatrix N ρ) (posSemidef_kmsCovMatrix N hρ).nonneg

/-- The matrix square root `CFC.sqrt (kmsCovMatrix N ρ)` is symmetric. -/
theorem isSymm_sqrt_kmsCovMatrix (N : ℕ) (ρ : ℝ) :
    (CFC.sqrt (kmsCovMatrix N ρ)).IsSymm := by
  have hh : (CFC.sqrt (kmsCovMatrix N ρ)).IsHermitian :=
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg (kmsCovMatrix N ρ))).isHermitian
  rw [Matrix.IsSymm]
  simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hh

/-- Factorization `CFC.sqrt (kmsCovMatrix N ρ) * (CFC.sqrt (kmsCovMatrix N ρ))ᵀ = kmsCovMatrix N ρ`.
-/
theorem sqrt_kmsCovMatrix_mul_transpose (N : ℕ) {ρ : ℝ} (hρ : |ρ| < 1) :
    CFC.sqrt (kmsCovMatrix N ρ) * (CFC.sqrt (kmsCovMatrix N ρ))ᵀ = kmsCovMatrix N ρ :=
  (posSemidef_kmsCovMatrix N hρ).sqrt_mul_transpose_sqrt

/-! ### 6. Szegő Log-Determinant Limit for Weighted KMS Combinations -/

private theorem realToeplitzSymbol_finset_sum {ι : Type*} (s : Finset ι) (N : ℕ)
    (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume (-Real.pi) Real.pi) :
    ∑ i ∈ s, realToeplitzSymbol N (f i) = realToeplitzSymbol N (fun θ ↦ ∑ i ∈ s, f i θ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (realToeplitzSymbol_zero N).symm
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hfa : IntervalIntegrable (f a) volume (-Real.pi) Real.pi :=
      hf a (Finset.mem_insert_self a s)
    have hfs : IntervalIntegrable (fun θ ↦ ∑ i ∈ s, f i θ) volume (-Real.pi) Real.pi := by
      have hfun : (fun θ ↦ ∑ i ∈ s, f i θ) = ∑ i ∈ s, f i :=
        funext fun θ ↦ (Finset.sum_apply θ s f).symm
      rw [hfun]
      exact IntervalIntegrable.sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ← realToeplitzSymbol_add N hfa hfs]
    congr 1
    ext θ
    simp [Finset.sum_insert ha]

private theorem intervalIntegral_even_neg_pi_pi {g : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_even : ∀ θ, g (-θ) = g θ) :
    (2 * Real.pi)⁻¹ * ∫ θ in -Real.pi..Real.pi, g θ =
      Real.pi⁻¹ * ∫ θ in (0 : ℝ)..Real.pi, g θ := by
  have hsplit :
      ∫ θ in -Real.pi..Real.pi, g θ =
        (∫ θ in -Real.pi..(0 : ℝ), g θ) + ∫ θ in (0 : ℝ)..Real.pi, g θ :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)).symm
  have hleft : ∫ θ in -Real.pi..(0 : ℝ), g θ = ∫ θ in (0 : ℝ)..Real.pi, g θ := by
    have hneg := intervalIntegral.integral_comp_neg (f := g) (a := -Real.pi) (b := 0)
    simp only [neg_zero, neg_neg] at hneg
    rw [← hneg]
    exact intervalIntegral.integral_congr fun θ _ ↦ (hg_even θ).symm
  rw [hsplit, hleft, ← two_mul]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]

/-- Identification of `I + σ²⁻¹ ∑ w_i Σ_N(λ_i)` as a real symmetric Toeplitz symbol matrix. -/
theorem one_add_weighted_kmsCovMatrix_eq_realToeplitzSymbol (N k : ℕ) (σ2 : ℝ)
    (w lam : Fin k → ℝ) (hlam : ∀ i, |lam i| < 1) :
    (1 : Matrix (Fin N) (Fin N) ℝ) + σ2⁻¹ • ∑ i : Fin k, w i • kmsCovMatrix N (lam i) =
      realToeplitzSymbol N
        (fun θ ↦ 1 + σ2⁻¹ * ∑ i : Fin k, w i * ar1SpectralDensity (lam i) θ) := by
  have hone : (1 : Matrix (Fin N) (Fin N) ℝ) = realToeplitzSymbol N (fun _ ↦ 1) := by
    rw [realToeplitzSymbol_const, one_smul]
  have hsum :
      ∑ i : Fin k, w i • kmsCovMatrix N (lam i) =
        realToeplitzSymbol N (fun θ ↦ ∑ i : Fin k, w i * ar1SpectralDensity (lam i) θ) := by
    have hterms : ∀ i : Fin k,
        w i • kmsCovMatrix N (lam i) =
          realToeplitzSymbol N (fun θ ↦ w i * ar1SpectralDensity (lam i) θ) := fun i ↦ by
      rw [kmsCovMatrix_eq_realToeplitzSymbol N (hlam i), ← realToeplitzSymbol_smul]
      rfl
    simp_rw [hterms]
    exact realToeplitzSymbol_finset_sum Finset.univ N _ fun i _ ↦
      ((continuous_const.mul (continuous_ar1SpectralDensity (hlam i))).intervalIntegrable _ _)
  have hsmul :
      σ2⁻¹ • ∑ i : Fin k, w i • kmsCovMatrix N (lam i) =
        realToeplitzSymbol N
          (fun θ ↦ σ2⁻¹ * ∑ i : Fin k, w i * ar1SpectralDensity (lam i) θ) := by
    rw [hsum, ← realToeplitzSymbol_smul]
    rfl
  rw [hone, hsmul, ← realToeplitzSymbol_add N intervalIntegrable_const]
  · rfl
  · have hterm_cont : ∀ i : Fin k, Continuous (fun θ ↦ w i * ar1SpectralDensity (lam i) θ) :=
      fun i ↦ continuous_const.mul (continuous_ar1SpectralDensity (hlam i))
    have hcont : Continuous (fun θ ↦ σ2⁻¹ * ∑ i : Fin k, w i * ar1SpectralDensity (lam i) θ) := by
      fun_prop
    exact hcont.intervalIntegrable _ _

/-- Szegő first limit theorem for weighted combinations of stationary `AR(1)` covariance matrices:
`N⁻¹ log det (I + σ²⁻¹ ∑ w_i Σ_N(λ_i)) → π⁻¹ ∫_0^π log (1 + σ²⁻¹ ∑ w_i f_{λ_i}(θ)) dθ`. -/
theorem tendsto_inv_mul_log_det_one_add_weighted_kmsCovMatrix (k : ℕ) {σ2 : ℝ} (hσ2 : 0 < σ2)
    (w lam : Fin k → ℝ) (hw : ∀ i, 0 ≤ w i) (hlam : ∀ i, |lam i| < 1) :
    Tendsto
      (fun N : ℕ ↦ (N : ℝ)⁻¹ * Real.log
        ((1 : Matrix (Fin N) (Fin N) ℝ) + σ2⁻¹ • ∑ i : Fin k, w i • kmsCovMatrix N (lam i)).det)
      atTop
      (nhds (Real.pi⁻¹ * ∫ θ in (0 : ℝ)..Real.pi,
        Real.log (1 + σ2⁻¹ * ∑ i : Fin k, w i * ar1SpectralDensity (lam i) θ))) := by
  let f : ℝ → ℝ := fun θ ↦ 1 + σ2⁻¹ * ∑ i : Fin k, w i * ar1SpectralDensity (lam i) θ
  have hterm_cont : ∀ i : Fin k, Continuous (fun θ ↦ w i * ar1SpectralDensity (lam i) θ) :=
    fun i ↦ continuous_const.mul (continuous_ar1SpectralDensity (hlam i))
  have hf_cont : Continuous f := by
    unfold f
    fun_prop
  have hf_per : Function.Periodic f (2 * Real.pi) := fun θ ↦ by
    simp only [f]
    congr 2
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [periodic_ar1SpectralDensity (lam i) θ]
  have hf_even : ∀ θ, f (-θ) = f θ := fun θ ↦ by
    simp only [f]
    congr 2
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ar1SpectralDensity_neg]
  have hf_pos : ∀ θ : ℝ, 0 < f θ := fun θ ↦ by
    have hsum_nonneg : 0 ≤ ∑ i : Fin k, w i * ar1SpectralDensity (lam i) θ :=
      Finset.sum_nonneg fun i _ ↦
        mul_nonneg (hw i) (ar1SpectralDensity_pos (hlam i) θ).le
    have hterm_nonneg : 0 ≤ σ2⁻¹ * ∑ i : Fin k, w i * ar1SpectralDensity (lam i) θ :=
      mul_nonneg (inv_nonneg.mpr hσ2.le) hsum_nonneg
    dsimp only [f]
    linarith
  have hlim := tendsto_inv_mul_log_det_realToeplitzSymbol hf_cont hf_per hf_even hf_pos
  have hlog_cont : Continuous (fun θ ↦ Real.log (f θ)) :=
    hf_cont.log fun θ ↦ (hf_pos θ).ne'
  have hlog_even : ∀ θ, Real.log (f (-θ)) = Real.log (f θ) := fun θ ↦ by rw [hf_even θ]
  rw [intervalIntegral_even_neg_pi_pi hlog_cont hlog_even] at hlim
  refine hlim.congr fun N ↦ ?_
  rw [one_add_weighted_kmsCovMatrix_eq_realToeplitzSymbol N k σ2 w lam hlam]

/-! ### 7. Concrete Non-Vacuous Witnesses -/

/-- Concrete `2 × 2` witness for `Matrix.kacMurdockSzego` at `ρ = 1 / 2`: explicit entries,
positive definiteness, and exact determinant `3 / 4`. -/
theorem kacMurdockSzego_two_half_witness :
    kacMurdockSzego 2 (1 / 2 : ℝ) = !![(1 : ℝ), 1 / 2; 1 / 2, 1] ∧
    (kacMurdockSzego 2 (1 / 2 : ℝ)).PosDef ∧
    (kacMurdockSzego 2 (1 / 2 : ℝ)).det = 3 / 4 := by
  have hρ : |(1 / 2 : ℝ)| < 1 := by norm_num
  have hmat : kacMurdockSzego 2 (1 / 2 : ℝ) = !![(1 : ℝ), 1 / 2; 1 / 2, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [kacMurdockSzego_apply]
  refine ⟨hmat, posDef_kacMurdockSzego (𝕜 := ℝ) 2 hρ, ?_⟩
  rw [hmat, Matrix.det_fin_two_of]
  norm_num

/-- Concrete `2 × 2` witness for `Matrix.kmsCovMatrix` at `ρ = 1 / 2`: explicit entries,
positive definiteness, and exact determinant `4 / 3`. -/
theorem kmsCovMatrix_two_half_witness :
    kmsCovMatrix 2 (1 / 2) = !![(4 / 3 : ℝ), 2 / 3; 2 / 3, 4 / 3] ∧
    (kmsCovMatrix 2 (1 / 2)).PosDef ∧
    (kmsCovMatrix 2 (1 / 2)).det = 4 / 3 := by
  have hρ : |(1 / 2 : ℝ)| < 1 := by norm_num
  have hmat : kmsCovMatrix 2 (1 / 2) = !![(4 / 3 : ℝ), 2 / 3; 2 / 3, 4 / 3] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [kmsCovMatrix_apply]
  refine ⟨hmat, posDef_kmsCovMatrix 2 hρ, ?_⟩
  rw [hmat, Matrix.det_fin_two_of]
  norm_num

end Matrix
