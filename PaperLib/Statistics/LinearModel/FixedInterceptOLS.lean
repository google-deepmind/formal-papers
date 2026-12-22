module

public import PaperLib.Statistics.DecisionTheory.ErrorMetrics.Basic
public import PaperLib.Statistics.LinearModel.MultipleOLS
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fixed-Intercept Ordinary Least Squares, Residual Deviation, and Two-Regressor Specialization

Finite-sample OLS for $y_i \approx a_i + (X \beta)_i$ with known offset $a : \iota \to \mathbb{R}$
and design matrix $X \in \mathbb{R}^{\iota \times \kappa}$ over `[Fintype ι]`, `[Fintype κ]`.
Subtracting $a$ reduces fixed-intercept OLS to multivariate OLS on $y - a$; without a free
intercept column, residuals need not sum to zero, so `sampleStdDev r ≤ sampleRMSE Finset.univ r`
with equality iff `sampleMean r = 0`.

## Main declarations
- `fixedInterceptOlsObjective`, `fixedInterceptOlsMSE`, `fixedInterceptOlsNormalRhs`,
  `fixedInterceptOlsEstimate`, `fixedInterceptOlsResidual`, and Euclidean / metric bridges.
- `sampleVariance_add_sq_sampleMean_eq_sampleRMSE_sq`, `sampleStdDev_le_sampleRMSE`,
  `sampleStdDev_eq_sampleRMSE_of_sampleMean_eq_zero`, and residual deviation bounds.
- `isMinOn_fixedInterceptOlsObjective_iff_normalEq`,
  `isMinOn_fixedInterceptOlsObjective_iff_eq_estimate`, `fixedInterceptOlsObjective_eq_min_add`,
  `fixedInterceptOlsEstimate_exact_recovery_of_orth`, `fixedInterceptOlsEstimate_exact_recovery`.
- `fixedInterceptOlsTwoObjective`, `fixedInterceptOlsTwoMSE`, `fixedInterceptOlsTwoEstimate₁`,
  `fixedInterceptOlsTwoEstimate₂`, `fixedInterceptOlsTwoFixedSecondEstimate`, partial derivatives,
  Cramer's rule, fixed-second optimality, and strict SSE/MSE reduction over `β₂ = 0`.
- `fixedInterceptOls_fin_three_witness`, `fixedInterceptOlsResidual_fin_two_nonzero_mean_witness`.

## References

* Jaedon Park, Hong-Bae Jeon, Jungho Cho, Chan-Byoung Chae, *Measurement-based Close-in Path
  Loss Modeling with Diffraction for Rural Long-distance Communications*, arXiv:2305.01152
  (2023) (source licensed under CC BY 4.0).
-/

public section
open scoped Matrix
namespace ProbabilityTheory

open PaperLib.Statistics (sampleRMSE sampleRMSE_sq sampleRMSE_nonneg)

/-! ### General Fixed-Intercept OLS Definitions and Metric Bridges -/

section NormalRhsDefs
variable {ι κ : Type*} [Fintype ι]
/-- Right-hand side $X^{\mathsf{T}} (y - a)$ of the fixed-intercept normal equations. -/
def fixedInterceptOlsNormalRhs (a : ι → ℝ) (X : Matrix ι κ ℝ) (y : ι → ℝ) : κ → ℝ :=
  Xᵀ *ᵥ (fun i ↦ y i - a i)

lemma fixedInterceptOlsNormalRhs_def (a : ι → ℝ) (X : Matrix ι κ ℝ) (y : ι → ℝ) :
    fixedInterceptOlsNormalRhs a X y = Xᵀ *ᵥ (fun i ↦ y i - a i) := by rfl

@[simp, grind =]
lemma fixedInterceptOlsNormalRhs_apply (a : ι → ℝ) (X : Matrix ι κ ℝ) (y : ι → ℝ) (j : κ) :
    fixedInterceptOlsNormalRhs a X y j = ∑ i : ι, X i j * (y i - a i) := by rfl
end NormalRhsDefs

section FixedInterceptDefs
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
/-- Sum-of-squared-errors objective $\sum_{i \in \iota} (y_i - (a_i + (X \beta)_i))^2$. -/
def fixedInterceptOlsObjective (a : ι → ℝ) (X : Matrix ι κ ℝ) (y : ι → ℝ) (β : κ → ℝ) : ℝ :=
  ∑ i : ι, (y i - (a i + (X *ᵥ β) i)) ^ 2

lemma fixedInterceptOlsObjective_def (a : ι → ℝ) (X : Matrix ι κ ℝ) (y : ι → ℝ) :
    fixedInterceptOlsObjective a X y =
      fun β ↦ ∑ i : ι, (y i - (a i + (X *ᵥ β) i)) ^ 2 := by rfl

@[simp, grind =]
lemma fixedInterceptOlsObjective_apply (a : ι → ℝ) (X : Matrix ι κ ℝ) (y : ι → ℝ) (β : κ → ℝ) :
    fixedInterceptOlsObjective a X y β = ∑ i : ι, (y i - (a i + (X *ᵥ β) i)) ^ 2 := by rfl

/-- Nonnegativity of `fixedInterceptOlsObjective`. -/
lemma fixedInterceptOlsObjective_nonneg (a : ι → ℝ) (X : Matrix ι κ ℝ) (y : ι → ℝ) (β : κ → ℝ) :
    0 ≤ fixedInterceptOlsObjective a X y β := by
  rw [fixedInterceptOlsObjective_apply]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Fixed-intercept OLS objective equals `olsObjective` on the shifted response `y - a`. -/
theorem fixedInterceptOlsObjective_eq_olsObjective (a : ι → ℝ) (X : Matrix ι κ ℝ) (y : ι → ℝ)
    (β : κ → ℝ) : fixedInterceptOlsObjective a X y β = olsObjective X (fun i ↦ y i - a i) β := by
  simp only [fixedInterceptOlsObjective_apply, olsObjective_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Squared Euclidean-space norm identity for `fixedInterceptOlsObjective`. -/
theorem fixedInterceptOlsObjective_eq_sq_norm (a : ι → ℝ) (X : Matrix ι κ ℝ) (y : ι → ℝ)
    (β : κ → ℝ) : fixedInterceptOlsObjective a X y β =
      ‖WithLp.toLp 2 y - WithLp.toLp 2 (fun i ↦ a i + (X *ᵥ β) i)‖ ^ 2 := by
  rw [fixedInterceptOlsObjective_apply, EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]

/-- Mean squared error $|\iota|^{-1} \sum_{i \in \iota} (y_i - (a_i + (X \beta)_i))^2$. -/
noncomputable def fixedInterceptOlsMSE (a : ι → ℝ) (X : Matrix ι κ ℝ) (y : ι → ℝ)
    (β : κ → ℝ) : ℝ := fixedInterceptOlsObjective a X y β / (Fintype.card ι : ℝ)

lemma fixedInterceptOlsMSE_def (a : ι → ℝ) (X : Matrix ι κ ℝ) (y : ι → ℝ) : fixedInterceptOlsMSE a X
    y = fun β ↦ fixedInterceptOlsObjective a X y β / (Fintype.card ι : ℝ) := by rfl

@[simp, grind =]
lemma fixedInterceptOlsMSE_apply (a : ι → ℝ) (X : Matrix ι κ ℝ) (y : ι → ℝ) (β : κ → ℝ) :
    fixedInterceptOlsMSE a X y β =
      fixedInterceptOlsObjective a X y β / (Fintype.card ι : ℝ) := by rfl

/-- Nonnegativity of `fixedInterceptOlsMSE`. -/
lemma fixedInterceptOlsMSE_nonneg (a : ι → ℝ) (X : Matrix ι κ ℝ) (y : ι → ℝ) (β : κ → ℝ) :
    0 ≤ fixedInterceptOlsMSE a X y β := by
  rw [fixedInterceptOlsMSE_apply]
  exact div_nonneg (fixedInterceptOlsObjective_nonneg a X y β) (Nat.cast_nonneg _)

/-- Scaled squared Euclidean-space norm identity for `fixedInterceptOlsMSE`. -/
theorem fixedInterceptOlsMSE_eq_inv_card_mul_sq_norm (a : ι → ℝ) (X : Matrix ι κ ℝ) (y : ι → ℝ)
    (β : κ → ℝ) : fixedInterceptOlsMSE a X y β = (Fintype.card ι : ℝ)⁻¹ *
      ‖WithLp.toLp 2 y - WithLp.toLp 2 (fun i ↦ a i + (X *ᵥ β) i)‖ ^ 2 := by
  rw [fixedInterceptOlsMSE_apply, fixedInterceptOlsObjective_eq_sq_norm, div_eq_inv_mul]

/-- Bridge expressing `fixedInterceptOlsMSE` as `PaperLib.Statistics.sampleMSE`. -/
theorem fixedInterceptOlsMSE_eq_sampleMSE (a : ι → ℝ) (X : Matrix ι κ ℝ) (y : ι → ℝ)
    (β : κ → ℝ) : fixedInterceptOlsMSE a X y β =
      PaperLib.Statistics.sampleMSE Finset.univ (fun i ↦ a i + (X *ᵥ β) i) y := by
  simp only [fixedInterceptOlsMSE_apply, fixedInterceptOlsObjective_apply,
    PaperLib.Statistics.sampleMSE_apply, Finset.card_univ]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ sub_sq_comm _ _

/-- Bridge expressing `fixedInterceptOlsMSE` as `sampleRMSE ^ 2`. -/
theorem fixedInterceptOlsMSE_eq_sampleRMSE_sq (a : ι → ℝ) (X : Matrix ι κ ℝ) (y : ι → ℝ)
    (β : κ → ℝ) : fixedInterceptOlsMSE a X y β =
      sampleRMSE Finset.univ (fun i ↦ y i - (a i + (X *ᵥ β) i)) ^ 2 := by
  rw [fixedInterceptOlsMSE_apply, fixedInterceptOlsObjective_apply, sampleRMSE_sq, Finset.card_univ]

/-- On a nonempty index type, minimizing `fixedInterceptOlsMSE` iff minimizing SSE. -/
theorem isMinOn_fixedInterceptOlsMSE_iff_isMinOn_objective [Nonempty ι] (a : ι → ℝ)
    (X : Matrix ι κ ℝ) (y : ι → ℝ) (β : κ → ℝ) : IsMinOn (fixedInterceptOlsMSE a X y) Set.univ
      β ↔ IsMinOn (fixedInterceptOlsObjective a X y) Set.univ β := by
  have hpos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  simp only [isMinOn_univ_iff, fixedInterceptOlsMSE_apply]
  exact forall_congr' fun _ ↦ div_le_div_iff_of_pos_right hpos

section EstimatorDefs
variable [DecidableEq κ]
/-- Closed-form fixed-intercept OLS estimator $(X^{\mathsf{T}} X)^{-1} X^{\mathsf{T}} (y - a)$. -/
noncomputable def fixedInterceptOlsEstimate (a : ι → ℝ) (X : Matrix ι κ ℝ) (y : ι → ℝ) :
    κ → ℝ := (gramMatrix X)⁻¹ *ᵥ fixedInterceptOlsNormalRhs a X y

lemma fixedInterceptOlsEstimate_def (a : ι → ℝ) (X : Matrix ι κ ℝ) (y : ι → ℝ) :
    fixedInterceptOlsEstimate a X y =
      (gramMatrix X)⁻¹ *ᵥ fixedInterceptOlsNormalRhs a X y := by rfl

@[simp, grind =]
lemma fixedInterceptOlsEstimate_apply (a : ι → ℝ) (X : Matrix ι κ ℝ) (y : ι → ℝ) (j : κ) :
    fixedInterceptOlsEstimate a X y j =
      ((gramMatrix X)⁻¹ *ᵥ fixedInterceptOlsNormalRhs a X y) j := by rfl

/-- Bridge identifying `fixedInterceptOlsEstimate` with `multipleOlsEstimate` on `y - a`. -/
theorem fixedInterceptOlsEstimate_eq_multipleOlsEstimate (a : ι → ℝ) (X : Matrix ι κ ℝ)
    (y : ι → ℝ) : fixedInterceptOlsEstimate a X y =
      multipleOlsEstimate X (fun i ↦ y i - a i) := by rfl

/-- Fixed-intercept OLS residual vector $y_i - (a_i + (X \hat{\beta})_i)$. -/
noncomputable def fixedInterceptOlsResidual (a : ι → ℝ) (X : Matrix ι κ ℝ) (y : ι → ℝ) (i : ι) :
    ℝ := y i - (a i + (X *ᵥ fixedInterceptOlsEstimate a X y) i)

lemma fixedInterceptOlsResidual_def (a : ι → ℝ) (X : Matrix ι κ ℝ) (y : ι → ℝ) :
    fixedInterceptOlsResidual a X y =
      fun i ↦ y i - (a i + (X *ᵥ fixedInterceptOlsEstimate a X y) i) := by rfl

@[simp, grind =]
lemma fixedInterceptOlsResidual_apply (a : ι → ℝ) (X : Matrix ι κ ℝ) (y : ι → ℝ) (i : ι) :
    fixedInterceptOlsResidual a X y i =
      y i - (a i + (X *ᵥ fixedInterceptOlsEstimate a X y) i) := by rfl

/-- Bridge identifying `fixedInterceptOlsResidual` with `multipleOlsResidual` on `y - a`. -/
theorem fixedInterceptOlsResidual_eq_multipleOlsResidual (a : ι → ℝ) (X : Matrix ι κ ℝ)
    (y : ι → ℝ) : fixedInterceptOlsResidual a X y = multipleOlsResidual X (fun i ↦ y i - a i) := by
  ext i; rw [fixedInterceptOlsResidual_apply, multipleOlsResidual_apply,
    fixedInterceptOlsEstimate_eq_multipleOlsEstimate]; ring

/-- Objective value at `fixedInterceptOlsEstimate` equals the sum of squared residuals. -/
lemma fixedInterceptOlsObjective_estimate (a : ι → ℝ) (X : Matrix ι κ ℝ) (y : ι → ℝ) :
    fixedInterceptOlsObjective a X y (fixedInterceptOlsEstimate a X y) =
      ∑ i : ι, fixedInterceptOlsResidual a X y i ^ 2 := by
  rw [fixedInterceptOlsObjective_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [fixedInterceptOlsResidual_apply]

/-- Minimum MSE equals squared `sampleRMSE` of `fixedInterceptOlsResidual`. -/
theorem fixedInterceptOlsMSE_estimate_eq_sampleRMSE_sq (a : ι → ℝ) (X : Matrix ι κ ℝ)
    (y : ι → ℝ) : fixedInterceptOlsMSE a X y (fixedInterceptOlsEstimate a X y) =
      sampleRMSE Finset.univ (fixedInterceptOlsResidual a X y) ^ 2 := by
  rw [fixedInterceptOlsMSE_eq_sampleRMSE_sq]; rfl
end EstimatorDefs
end FixedInterceptDefs

/-! ### Residual Standard Deviation vs. Root Mean Squared Error -/

section StdDevVsRMSE
variable {ι : Type*} [Fintype ι]
/-- Parallel-axis identity: $\mathrm{Var}_n(r) + \bar{r}^2 = \mathrm{RMSE}(r)^2$. -/
theorem sampleVariance_add_sq_sampleMean_eq_sampleRMSE_sq (r : ι → ℝ) :
    sampleVariance r + sampleMean r ^ 2 = sampleRMSE Finset.univ r ^ 2 := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [sampleVariance_of_isEmpty]
  · have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hsr : ∑ i : ι, r i = (Fintype.card ι : ℝ) * sampleMean r := by
      rw [sampleMean_apply, mul_div_cancel₀ _ hcard]
    have hsum : ∑ i : ι, (r i - sampleMean r) ^ 2 =
        (∑ i : ι, r i ^ 2) - (Fintype.card ι : ℝ) * sampleMean r ^ 2 := by
      have hpt : ∀ i, (r i - sampleMean r) ^ 2 = r i ^ 2 - 2 * sampleMean r * r i +
          sampleMean r ^ 2 := fun i ↦ by ring
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hsr]; ring
    rw [sampleVariance_def, sampleCentralMoment_def, hsum, sampleRMSE_sq, Finset.card_univ]
    field_simp [hcard]; ring

/-- The finite-sample standard deviation never exceeds the root mean squared error. -/
theorem sampleStdDev_le_sampleRMSE (r : ι → ℝ) : sampleStdDev r ≤ sampleRMSE Finset.univ r := by
  have hsq : sampleStdDev r ^ 2 ≤ sampleRMSE Finset.univ r ^ 2 := by
    rw [sampleStdDev_sq, ← sampleVariance_add_sq_sampleMean_eq_sampleRMSE_sq]
    exact le_add_of_nonneg_right (sq_nonneg _)
  exact le_of_sq_le_sq hsq (sampleRMSE_nonneg _ _)

/-- When `sampleMean r = 0`, `sampleStdDev r` equals `sampleRMSE Finset.univ r`. -/
theorem sampleStdDev_eq_sampleRMSE_of_sampleMean_eq_zero {r : ι → ℝ} (hr : sampleMean r = 0) :
    sampleStdDev r = sampleRMSE Finset.univ r := by
  have hvar : sampleVariance r = sampleRMSE Finset.univ r ^ 2 := by
    have h := sampleVariance_add_sq_sampleMean_eq_sampleRMSE_sq r
    rw [hr, zero_pow two_ne_zero, add_zero] at h; exact h
  rw [sampleStdDev_def, hvar, Real.sqrt_sq (sampleRMSE_nonneg _ _)]

/-- Residual standard deviation is bounded above by the square root of minimum MSE. -/
theorem sampleStdDev_fixedInterceptOlsResidual_le_sqrt_mse {κ : Type*} [Fintype κ]
    [DecidableEq κ] (a : ι → ℝ) (X : Matrix ι κ ℝ) (y : ι → ℝ) :
    sampleStdDev (fixedInterceptOlsResidual a X y) ≤
      √(fixedInterceptOlsMSE a X y (fixedInterceptOlsEstimate a X y)) := by
  rw [fixedInterceptOlsMSE_estimate_eq_sampleRMSE_sq, Real.sqrt_sq (sampleRMSE_nonneg _ _)]
  exact sampleStdDev_le_sampleRMSE _

/-- Residual standard deviation equals $\sqrt{\mathrm{MSE}}$ when the residual mean is zero. -/
theorem sampleStdDev_fixedInterceptOlsResidual_eq_sqrt_mse_of_sampleMean_eq_zero {κ : Type*}
    [Fintype κ] [DecidableEq κ] {a : ι → ℝ} {X : Matrix ι κ ℝ} {y : ι → ℝ}
    (hm : sampleMean (fixedInterceptOlsResidual a X y) = 0) :
    sampleStdDev (fixedInterceptOlsResidual a X y) =
      √(fixedInterceptOlsMSE a X y (fixedInterceptOlsEstimate a X y)) := by
  rw [fixedInterceptOlsMSE_estimate_eq_sampleRMSE_sq, Real.sqrt_sq (sampleRMSE_nonneg _ _)]
  exact sampleStdDev_eq_sampleRMSE_of_sampleMean_eq_zero hm
end StdDevVsRMSE

/-! ### Normal Equations, Uniqueness, Pythagorean Excess, and Exact Recovery -/

section GeneralOptimality
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
/-- Unconditional normal-equation characterization of global `fixedInterceptOlsObjective`
minimizers (requiring no full-rank determinant hypothesis). -/
theorem isMinOn_fixedInterceptOlsObjective_iff_normalEq (a : ι → ℝ) (X : Matrix ι κ ℝ)
    (y : ι → ℝ) (β₀ : κ → ℝ) : IsMinOn (fixedInterceptOlsObjective a X y) Set.univ β₀ ↔
      gramMatrix X *ᵥ β₀ = fixedInterceptOlsNormalRhs a X y := by
  rw [funext (fixedInterceptOlsObjective_eq_olsObjective a X y), isMinOn_olsObjective_iff_normalEq,
    fixedInterceptOlsNormalRhs_def]

/-- Unconditional normal-equation characterization of global `fixedInterceptOlsMSE` minimizers. -/
theorem isMinOn_fixedInterceptOlsMSE_iff_normalEq [Nonempty ι] (a : ι → ℝ) (X : Matrix ι κ ℝ)
    (y : ι → ℝ) (β₀ : κ → ℝ) : IsMinOn (fixedInterceptOlsMSE a X y) Set.univ β₀ ↔
      gramMatrix X *ᵥ β₀ = fixedInterceptOlsNormalRhs a X y := by
  rw [isMinOn_fixedInterceptOlsMSE_iff_isMinOn_objective,
    isMinOn_fixedInterceptOlsObjective_iff_normalEq]

section FullRank
variable [DecidableEq κ]
/-- Under invertible Gram determinant, `fixedInterceptOlsEstimate` satisfies normal eqs. -/
theorem gramMatrix_mulVec_fixedInterceptOlsEstimate {a : ι → ℝ} {X : Matrix ι κ ℝ}
    (hX : IsUnit (gramMatrix X).det) (y : ι → ℝ) :
    gramMatrix X *ᵥ fixedInterceptOlsEstimate a X y = fixedInterceptOlsNormalRhs a X y :=
  gramMatrix_mulVec_multipleOlsEstimate hX (fun i ↦ y i - a i)

/-- Under invertible Gram determinant, `fixedInterceptOlsResidual` is orthogonal to `X`. -/
theorem transpose_mulVec_fixedInterceptOlsResidual {a : ι → ℝ} {X : Matrix ι κ ℝ}
    (hX : IsUnit (gramMatrix X).det) (y : ι → ℝ) : Xᵀ *ᵥ fixedInterceptOlsResidual a X y = 0 := by
  rw [fixedInterceptOlsResidual_eq_multipleOlsResidual]
  exact transpose_mulVec_multipleOlsResidual hX (fun i ↦ y i - a i)

/-- Unique global minimizer characterization for `fixedInterceptOlsObjective`. -/
theorem isMinOn_fixedInterceptOlsObjective_iff_eq_estimate {a : ι → ℝ} {X : Matrix ι κ ℝ}
    (hX : IsUnit (gramMatrix X).det) (y : ι → ℝ) (β : κ → ℝ) : IsMinOn
      (fixedInterceptOlsObjective a X y) Set.univ β ↔ β = fixedInterceptOlsEstimate a X y := by
  rw [funext (fixedInterceptOlsObjective_eq_olsObjective a X y),
    fixedInterceptOlsEstimate_eq_multipleOlsEstimate,
    isMinOn_olsObjective_iff_eq_multipleOlsEstimate hX]

/-- Unique global minimizer characterization for `fixedInterceptOlsMSE` on a nonempty sample. -/
theorem isMinOn_fixedInterceptOlsMSE_iff_eq_estimate [Nonempty ι] {a : ι → ℝ}
    {X : Matrix ι κ ℝ} (hX : IsUnit (gramMatrix X).det) (y : ι → ℝ) (β : κ → ℝ) :
    IsMinOn (fixedInterceptOlsMSE a X y) Set.univ β ↔ β = fixedInterceptOlsEstimate a X y := by
  rw [isMinOn_fixedInterceptOlsMSE_iff_isMinOn_objective,
    isMinOn_fixedInterceptOlsObjective_iff_eq_estimate hX]

/-- Exact Pythagorean excess decomposition around `fixedInterceptOlsEstimate`. -/
theorem fixedInterceptOlsObjective_eq_min_add {a : ι → ℝ} {X : Matrix ι κ ℝ}
    (hX : IsUnit (gramMatrix X).det) (y : ι → ℝ) (β : κ → ℝ) :
    fixedInterceptOlsObjective a X y β =
      fixedInterceptOlsObjective a X y (fixedInterceptOlsEstimate a X y) +
        ∑ i : ι, (X *ᵥ (β - fixedInterceptOlsEstimate a X y)) i ^ 2 := by
  rw [fixedInterceptOlsObjective_eq_olsObjective, fixedInterceptOlsObjective_eq_olsObjective,
    fixedInterceptOlsEstimate_eq_multipleOlsEstimate]
  exact olsObjective_eq_add_of_normalEq (gramMatrix_mulVec_multipleOlsEstimate hX _) β

/-- Global `fixedInterceptOlsObjective` lower bound attained by `fixedInterceptOlsEstimate`. -/
theorem fixedInterceptOlsObjective_estimate_le {a : ι → ℝ} {X : Matrix ι κ ℝ}
    (hX : IsUnit (gramMatrix X).det) (y : ι → ℝ) (β : κ → ℝ) : fixedInterceptOlsObjective a X y
      (fixedInterceptOlsEstimate a X y) ≤ fixedInterceptOlsObjective a X y β :=
  (isMinOn_fixedInterceptOlsObjective_iff_eq_estimate hX y _).mpr rfl (Set.mem_univ β)

/-- Global `fixedInterceptOlsMSE` lower bound attained by `fixedInterceptOlsEstimate`. -/
theorem fixedInterceptOlsMSE_estimate_le {a : ι → ℝ} {X : Matrix ι κ ℝ}
    (hX : IsUnit (gramMatrix X).det) (y : ι → ℝ) (β : κ → ℝ) : fixedInterceptOlsMSE a X y
      (fixedInterceptOlsEstimate a X y) ≤ fixedInterceptOlsMSE a X y β := by
  rw [fixedInterceptOlsMSE_apply, fixedInterceptOlsMSE_apply]
  exact div_le_div_of_nonneg_right (fixedInterceptOlsObjective_estimate_le hX y β)
    (Nat.cast_nonneg _)

/-- Exact parameter recovery under any disturbance `ε` orthogonal to the columns of `X`. -/
theorem fixedInterceptOlsEstimate_exact_recovery_of_orth {a : ι → ℝ} {X : Matrix ι κ ℝ}
    (hX : IsUnit (gramMatrix X).det) {β₀ : κ → ℝ} {ε y : ι → ℝ} (hε : Xᵀ *ᵥ ε = 0)
    (hy : ∀ i : ι, y i = a i + (X *ᵥ β₀) i + ε i) : fixedInterceptOlsEstimate a X y = β₀ := by
  have hy' : (fun i ↦ y i - a i) = X *ᵥ β₀ + ε := by ext i; rw [Pi.add_apply, hy i]; ring
  rw [fixedInterceptOlsEstimate_eq_multipleOlsEstimate, hy', multipleOlsEstimate_mulVec_add hX,
    multipleOlsEstimate_def, hε, Matrix.mulVec_zero, add_zero]

/-- Exact noiseless parameter recovery when `y i = a i + (X *ᵥ β₀) i` for all `i : ι`. -/
theorem fixedInterceptOlsEstimate_exact_recovery {a : ι → ℝ} {X : Matrix ι κ ℝ}
    (hX : IsUnit (gramMatrix X).det) {β₀ : κ → ℝ} {y : ι → ℝ}
    (hy : ∀ i : ι, y i = a i + (X *ᵥ β₀) i) : fixedInterceptOlsEstimate a X y = β₀ :=
  fixedInterceptOlsEstimate_exact_recovery_of_orth hX (ε := 0) (Matrix.mulVec_zero _) fun i ↦ by
    rw [hy i, Pi.zero_apply, add_zero]
end FullRank
end GeneralOptimality

/-! ### Two-Regressor Fixed-Intercept Specialization and Cramer's Rule -/

section TwoRegressorDefs
variable {ι : Type*} [Fintype ι]
/-- Two-regressor fixed-intercept sum-of-squared-errors objective
$\sum_{i \in \iota} (y_i - (a_i + \beta_1 x_{1,i} + \beta_2 x_{2,i}))^2$. -/
def fixedInterceptOlsTwoObjective (a x₁ x₂ y : ι → ℝ) (β₁ β₂ : ℝ) : ℝ :=
  ∑ i : ι, (y i - (a i + β₁ * x₁ i + β₂ * x₂ i)) ^ 2

lemma fixedInterceptOlsTwoObjective_def (a x₁ x₂ y : ι → ℝ) :
    fixedInterceptOlsTwoObjective a x₁ x₂ y =
      fun β₁ β₂ ↦ ∑ i : ι, (y i - (a i + β₁ * x₁ i + β₂ * x₂ i)) ^ 2 := by rfl

@[simp, grind =]
lemma fixedInterceptOlsTwoObjective_apply (a x₁ x₂ y : ι → ℝ) (β₁ β₂ : ℝ) :
    fixedInterceptOlsTwoObjective a x₁ x₂ y β₁ β₂ =
      ∑ i : ι, (y i - (a i + β₁ * x₁ i + β₂ * x₂ i)) ^ 2 := by rfl

/-- Bridge connecting `fixedInterceptOlsTwoObjective` to `fixedInterceptOlsObjective`. -/
theorem fixedInterceptOlsTwoObjective_eq_fixedInterceptOlsObjective (a x₁ x₂ y : ι → ℝ)
    (β₁ β₂ : ℝ) : fixedInterceptOlsTwoObjective a x₁ x₂ y β₁ β₂ =
      fixedInterceptOlsObjective a (designMatrixTwo x₁ x₂) y ![β₁, β₂] := by
  simp only [fixedInterceptOlsTwoObjective_apply, fixedInterceptOlsObjective_apply,
    designMatrixTwo_mulVec, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; ring

/-- Two-regressor fixed-intercept mean squared error. -/
noncomputable def fixedInterceptOlsTwoMSE (a x₁ x₂ y : ι → ℝ) (β₁ β₂ : ℝ) : ℝ :=
  fixedInterceptOlsTwoObjective a x₁ x₂ y β₁ β₂ / (Fintype.card ι : ℝ)

lemma fixedInterceptOlsTwoMSE_def (a x₁ x₂ y : ι → ℝ) : fixedInterceptOlsTwoMSE a x₁ x₂ y =
      fun β₁ β₂ ↦ fixedInterceptOlsTwoObjective a x₁ x₂ y β₁ β₂ / (Fintype.card ι : ℝ) := by
  rfl

@[simp, grind =]
lemma fixedInterceptOlsTwoMSE_apply (a x₁ x₂ y : ι → ℝ) (β₁ β₂ : ℝ) :
    fixedInterceptOlsTwoMSE a x₁ x₂ y β₁ β₂ =
      fixedInterceptOlsTwoObjective a x₁ x₂ y β₁ β₂ / (Fintype.card ι : ℝ) := by rfl

/-- First coordinate of the two-regressor fixed-intercept OLS estimator. -/
noncomputable def fixedInterceptOlsTwoEstimate₁ (a x₁ x₂ y : ι → ℝ) : ℝ :=
  fixedInterceptOlsEstimate a (designMatrixTwo x₁ x₂) y 0

@[simp, grind =]
lemma fixedInterceptOlsTwoEstimate₁_def (a x₁ x₂ y : ι → ℝ) : fixedInterceptOlsTwoEstimate₁ a x₁
    x₂ y = fixedInterceptOlsEstimate a (designMatrixTwo x₁ x₂) y 0 := by rfl

/-- Second coordinate of the two-regressor fixed-intercept OLS estimator. -/
noncomputable def fixedInterceptOlsTwoEstimate₂ (a x₁ x₂ y : ι → ℝ) : ℝ :=
  fixedInterceptOlsEstimate a (designMatrixTwo x₁ x₂) y 1

@[simp, grind =]
lemma fixedInterceptOlsTwoEstimate₂_def (a x₁ x₂ y : ι → ℝ) : fixedInterceptOlsTwoEstimate₂ a x₁
    x₂ y = fixedInterceptOlsEstimate a (designMatrixTwo x₁ x₂) y 1 := by rfl

/-- Closed-form single-regressor estimate of `β₁` when `β₂` is held fixed. -/
noncomputable def fixedInterceptOlsTwoFixedSecondEstimate (a : ι → ℝ) (β₂ : ℝ)
    (x₁ x₂ y : ι → ℝ) : ℝ := (∑ i : ι, x₁ i * (y i - a i - β₂ * x₂ i)) / (∑ i : ι, x₁ i ^ 2)

@[simp, grind =]
lemma fixedInterceptOlsTwoFixedSecondEstimate_def (a : ι → ℝ) (β₂ : ℝ) (x₁ x₂ y : ι → ℝ) :
    fixedInterceptOlsTwoFixedSecondEstimate a β₂ x₁ x₂ y =
      (∑ i : ι, x₁ i * (y i - a i - β₂ * x₂ i)) / (∑ i : ι, x₁ i ^ 2) := by rfl
end TwoRegressorDefs

section TwoRegressorTheory
variable {ι : Type*} [Fintype ι]
private lemma hasDerivAt_sub_add_mul_sq (y₀ c₀ x t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (y₀ - (c₀ + t * x)) ^ 2) (-2 * (x * (y₀ - (c₀ + t₀ * x)))) t₀ := by
  have h1 : HasDerivAt (fun t : ℝ ↦ y₀ - (c₀ + t * x)) (0 - (0 + 1 * x)) t₀ :=
    (hasDerivAt_const t₀ y₀).sub ((hasDerivAt_const t₀ c₀).add ((hasDerivAt_id t₀).mul_const x))
  convert h1.pow 2 using 1; ring

private lemma sum_mul_sub_mul (a f g y : ι → ℝ) (c : ℝ) :
    (∑ i : ι, f i * (y i - a i - c * g i)) =
      (∑ i : ι, f i * (y i - a i)) - c * ∑ i : ι, f i * g i := by
  have hpt : ∀ i, f i * (y i - a i - c * g i) = f i * (y i - a i) - c * (f i * g i) :=
    fun i ↦ by ring
  simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]

private lemma neg_two_mul_sum_eq_zero_iff (a f g y : ι → ℝ) (β₁ β₂ : ℝ) :
    (-2 * ∑ i : ι, f i * (y i - (a i + β₁ * f i + β₂ * g i))) = 0 ↔
      ∑ i : ι, f i * (y i - a i) = β₁ * (∑ i : ι, f i * f i) + β₂ * (∑ i : ι, f i * g i) := by
  have hdecomp : (∑ i : ι, f i * (y i - (a i + β₁ * f i + β₂ * g i))) =
      (∑ i : ι, f i * (y i - a i)) - (β₁ * (∑ i : ι, f i * f i) + β₂ * (∑ i : ι, f i * g i)) := by
    have hpt : ∀ i, f i * (y i - (a i + β₁ * f i + β₂ * g i)) =
        f i * (y i - a i) - (β₁ * (f i * f i) + β₂ * (f i * g i)) := fun i ↦ by ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [mul_eq_zero, or_iff_right (by norm_num), hdecomp, sub_eq_zero]

private lemma vecTwo_eq_iff (v : Fin 2 → ℝ) (β₁ β₂ : ℝ) :
    ![β₁, β₂] = v ↔ β₁ = v 0 ∧ β₂ = v 1 := by
  refine ⟨fun h ↦ ⟨congrFun h 0, congrFun h 1⟩, fun ⟨h0, h1⟩ ↦ ?_⟩
  ext j; fin_cases j <;> assumption

private lemma isUnit_det_of_gramDetTwo_pos {x₁ x₂ : ι → ℝ} (hdet : 0 < gramDetTwo x₁ x₂) :
    IsUnit (gramMatrix (designMatrixTwo x₁ x₂)).det := by
  rw [det_gramMatrix_designMatrixTwo, isUnit_iff_ne_zero]; exact hdet.ne'

/-- Partial derivative of `fixedInterceptOlsTwoObjective` with respect to `β₁`. -/
theorem hasDerivAt_fixedInterceptOlsTwoObjective_left (a x₁ x₂ y : ι → ℝ) (β₁ β₂ : ℝ) :
    HasDerivAt (fun b ↦ fixedInterceptOlsTwoObjective a x₁ x₂ y b β₂)
      (-2 * ∑ i : ι, x₁ i * (y i - (a i + β₁ * x₁ i + β₂ * x₂ i))) β₁ := by
  have hfn : (fun b ↦ fixedInterceptOlsTwoObjective a x₁ x₂ y b β₂) =
      ∑ i : ι, fun b : ℝ ↦ (y i - (a i + b * x₁ i + β₂ * x₂ i)) ^ 2 := by
    ext b; simp [fixedInterceptOlsTwoObjective_apply]
  rw [hfn, Finset.mul_sum]
  exact HasDerivAt.sum fun i _ ↦ by
    simpa [add_assoc, add_left_comm, add_comm] using
      hasDerivAt_sub_add_mul_sq (y i) (a i + β₂ * x₂ i) (x₁ i) β₁

/-- Partial derivative of `fixedInterceptOlsTwoObjective` with respect to `β₂`. -/
theorem hasDerivAt_fixedInterceptOlsTwoObjective_right (a x₁ x₂ y : ι → ℝ) (β₁ β₂ : ℝ) :
    HasDerivAt (fun c ↦ fixedInterceptOlsTwoObjective a x₁ x₂ y β₁ c)
      (-2 * ∑ i : ι, x₂ i * (y i - (a i + β₁ * x₁ i + β₂ * x₂ i))) β₂ := by
  have hfn : (fun c ↦ fixedInterceptOlsTwoObjective a x₁ x₂ y β₁ c) =
      ∑ i : ι, fun c : ℝ ↦ (y i - (a i + β₁ * x₁ i + c * x₂ i)) ^ 2 := by
    ext c; simp [fixedInterceptOlsTwoObjective_apply]
  rw [hfn, Finset.mul_sum]
  exact HasDerivAt.sum fun i _ ↦ by
    simpa [add_assoc] using
      hasDerivAt_sub_add_mul_sq (y i) (a i + β₁ * x₁ i) (x₂ i) β₂

/-- Partial derivative of `fixedInterceptOlsTwoMSE` with respect to `β₁`. -/
theorem hasDerivAt_fixedInterceptOlsTwoMSE_left (a x₁ x₂ y : ι → ℝ) (β₁ β₂ : ℝ) :
    HasDerivAt (fun b ↦ fixedInterceptOlsTwoMSE a x₁ x₂ y b β₂)
      ((-2 * ∑ i : ι, x₁ i * (y i - (a i + β₁ * x₁ i + β₂ * x₂ i))) /
        (Fintype.card ι : ℝ)) β₁ := by
  simpa only [fixedInterceptOlsTwoMSE_apply] using
    (hasDerivAt_fixedInterceptOlsTwoObjective_left a x₁ x₂ y β₁ β₂).div_const (Fintype.card ι : ℝ)

/-- Partial derivative of `fixedInterceptOlsTwoMSE` with respect to `β₂`. -/
theorem hasDerivAt_fixedInterceptOlsTwoMSE_right (a x₁ x₂ y : ι → ℝ) (β₁ β₂ : ℝ) :
    HasDerivAt (fun c ↦ fixedInterceptOlsTwoMSE a x₁ x₂ y β₁ c)
      ((-2 * ∑ i : ι, x₂ i * (y i - (a i + β₁ * x₁ i + β₂ * x₂ i))) /
        (Fintype.card ι : ℝ)) β₂ := by
  simpa only [fixedInterceptOlsTwoMSE_apply] using
    (hasDerivAt_fixedInterceptOlsTwoObjective_right a x₁ x₂ y β₁ β₂).div_const (Fintype.card ι : ℝ)

/-- Unconditional equivalence between vanishing partial derivatives and the normal equations. -/
theorem fixedInterceptOlsTwo_partialDeriv_eq_zero_iff_normalEq (a x₁ x₂ y : ι → ℝ) (β₁ β₂ : ℝ) :
    (deriv (fun b ↦ fixedInterceptOlsTwoObjective a x₁ x₂ y b β₂) β₁ = 0 ∧
      deriv (fun c ↦ fixedInterceptOlsTwoObjective a x₁ x₂ y β₁ c) β₂ = 0) ↔
      gramMatrix (designMatrixTwo x₁ x₂) *ᵥ ![β₁, β₂] =
        fixedInterceptOlsNormalRhs a (designMatrixTwo x₁ x₂) y := by
  have hcomm : (∑ i : ι, x₂ i * (y i - (a i + β₁ * x₁ i + β₂ * x₂ i))) =
      ∑ i : ι, x₂ i * (y i - (a i + β₂ * x₂ i + β₁ * x₁ i)) :=
    Finset.sum_congr rfl fun i _ ↦ by ring
  rw [(hasDerivAt_fixedInterceptOlsTwoObjective_left a x₁ x₂ y β₁ β₂).deriv,
    (hasDerivAt_fixedInterceptOlsTwoObjective_right a x₁ x₂ y β₁ β₂).deriv,
    neg_two_mul_sum_eq_zero_iff a x₁ x₂ y β₁ β₂, hcomm,
    neg_two_mul_sum_eq_zero_iff a x₂ x₁ y β₂ β₁, funext_iff, Fin.forall_fin_two]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, gramMatrix_apply, designMatrixTwo_apply_zero,
    designMatrixTwo_apply_one, fixedInterceptOlsNormalRhs_apply]
  exact ⟨fun ⟨h0, h1⟩ ↦ ⟨by linarith [h0], by linarith [h1]⟩,
    fun ⟨h0, h1⟩ ↦ ⟨by linarith [h0], by linarith [h1]⟩⟩

/-- Unconditional equivalence between vanishing partial derivatives and global optimality. -/
theorem fixedInterceptOlsTwo_partialDeriv_eq_zero_iff_isMinOn (a x₁ x₂ y : ι → ℝ) (β₁ β₂ : ℝ) :
    (deriv (fun b ↦ fixedInterceptOlsTwoObjective a x₁ x₂ y b β₂) β₁ = 0 ∧
      deriv (fun c ↦ fixedInterceptOlsTwoObjective a x₁ x₂ y β₁ c) β₂ = 0) ↔
      IsMinOn (fun p : ℝ × ℝ ↦ fixedInterceptOlsTwoObjective a x₁ x₂ y p.1 p.2)
        Set.univ (β₁, β₂) := by
  rw [fixedInterceptOlsTwo_partialDeriv_eq_zero_iff_normalEq,
    ← isMinOn_fixedInterceptOlsObjective_iff_normalEq, isMinOn_univ_iff, isMinOn_univ_iff]
  refine ⟨fun h p ↦ by
    simpa only [fixedInterceptOlsTwoObjective_eq_fixedInterceptOlsObjective] using h ![p.1, p.2],
    fun h β ↦ ?_⟩
  have hβ : β = ![β 0, β 1] := ((vecTwo_eq_iff β (β 0) (β 1)).mpr ⟨rfl, rfl⟩).symm
  rw [hβ, ← fixedInterceptOlsTwoObjective_eq_fixedInterceptOlsObjective]
  simpa only [fixedInterceptOlsTwoObjective_eq_fixedInterceptOlsObjective] using h (β 0, β 1)

/-- Bridge expressing `fixedInterceptOlsTwoEstimate₁` via `olsTwoEstimate₁` on `y - a`. -/
theorem fixedInterceptOlsTwoEstimate₁_eq_olsTwoEstimate₁ {a x₁ x₂ : ι → ℝ}
    (hdet : 0 < gramDetTwo x₁ x₂) (y : ι → ℝ) :
    fixedInterceptOlsTwoEstimate₁ a x₁ x₂ y = olsTwoEstimate₁ x₁ x₂ (fun i ↦ y i - a i) := by
  rw [fixedInterceptOlsTwoEstimate₁_def, fixedInterceptOlsEstimate_eq_multipleOlsEstimate,
    multipleOlsEstimate_designMatrixTwo_zero hdet]

/-- Bridge expressing `fixedInterceptOlsTwoEstimate₂` via `olsTwoEstimate₂` on `y - a`. -/
theorem fixedInterceptOlsTwoEstimate₂_eq_olsTwoEstimate₂ {a x₁ x₂ : ι → ℝ}
    (hdet : 0 < gramDetTwo x₁ x₂) (y : ι → ℝ) :
    fixedInterceptOlsTwoEstimate₂ a x₁ x₂ y = olsTwoEstimate₂ x₁ x₂ (fun i ↦ y i - a i) := by
  rw [fixedInterceptOlsTwoEstimate₂_def, fixedInterceptOlsEstimate_eq_multipleOlsEstimate,
    multipleOlsEstimate_designMatrixTwo_one hdet]

/-- Explicit $2 \times 2$ Cramer's rule formula for `fixedInterceptOlsTwoEstimate₁`. -/
theorem fixedInterceptOlsTwoEstimate₁_eq_cramer {a x₁ x₂ : ι → ℝ}
    (hdet : 0 < gramDetTwo x₁ x₂) (y : ι → ℝ) : fixedInterceptOlsTwoEstimate₁ a x₁ x₂ y =
      ((∑ i : ι, x₂ i ^ 2) * (∑ i : ι, x₁ i * (y i - a i)) -
        (∑ i : ι, x₁ i * x₂ i) * (∑ i : ι, x₂ i * (y i - a i))) / gramDetTwo x₁ x₂ := by
  rw [fixedInterceptOlsTwoEstimate₁_eq_olsTwoEstimate₁ hdet, olsTwoEstimate₁_apply]

/-- Explicit $2 \times 2$ Cramer's rule formula for `fixedInterceptOlsTwoEstimate₂`. -/
theorem fixedInterceptOlsTwoEstimate₂_eq_cramer {a x₁ x₂ : ι → ℝ}
    (hdet : 0 < gramDetTwo x₁ x₂) (y : ι → ℝ) : fixedInterceptOlsTwoEstimate₂ a x₁ x₂ y =
      ((∑ i : ι, x₁ i ^ 2) * (∑ i : ι, x₂ i * (y i - a i)) -
        (∑ i : ι, x₁ i * x₂ i) * (∑ i : ι, x₁ i * (y i - a i))) / gramDetTwo x₁ x₂ := by
  rw [fixedInterceptOlsTwoEstimate₂_eq_olsTwoEstimate₂ hdet, olsTwoEstimate₂_apply]

/-- Unique global minimizer characterization for `fixedInterceptOlsTwoObjective`. -/
theorem isMinOn_fixedInterceptOlsTwoObjective_iff_eq {a x₁ x₂ y : ι → ℝ}
    (hdet : 0 < gramDetTwo x₁ x₂) (β₁ β₂ : ℝ) :
    IsMinOn (fun p : ℝ × ℝ ↦ fixedInterceptOlsTwoObjective a x₁ x₂ y p.1 p.2) Set.univ (β₁, β₂) ↔
      β₁ = fixedInterceptOlsTwoEstimate₁ a x₁ x₂ y ∧
        β₂ = fixedInterceptOlsTwoEstimate₂ a x₁ x₂ y := by
  rw [← fixedInterceptOlsTwo_partialDeriv_eq_zero_iff_isMinOn,
    fixedInterceptOlsTwo_partialDeriv_eq_zero_iff_normalEq,
    ← isMinOn_fixedInterceptOlsObjective_iff_normalEq,
    isMinOn_fixedInterceptOlsObjective_iff_eq_estimate (isUnit_det_of_gramDetTwo_pos hdet),
    vecTwo_eq_iff, fixedInterceptOlsTwoEstimate₁_def, fixedInterceptOlsTwoEstimate₂_def]

/-- Unique global minimizer characterization for `fixedInterceptOlsTwoMSE`. -/
theorem isMinOn_fixedInterceptOlsTwoMSE_iff_eq [Nonempty ι] {a x₁ x₂ y : ι → ℝ}
    (hdet : 0 < gramDetTwo x₁ x₂) (β₁ β₂ : ℝ) :
    IsMinOn (fun p : ℝ × ℝ ↦ fixedInterceptOlsTwoMSE a x₁ x₂ y p.1 p.2) Set.univ (β₁, β₂) ↔
      β₁ = fixedInterceptOlsTwoEstimate₁ a x₁ x₂ y ∧
        β₂ = fixedInterceptOlsTwoEstimate₂ a x₁ x₂ y := by
  have hpos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hiff : IsMinOn (fun p : ℝ × ℝ ↦ fixedInterceptOlsTwoMSE a x₁ x₂ y p.1 p.2) Set.univ
        (β₁, β₂) ↔ IsMinOn (fun p : ℝ × ℝ ↦ fixedInterceptOlsTwoObjective a x₁ x₂ y p.1 p.2)
          Set.univ (β₁, β₂) := by
    simp only [isMinOn_univ_iff, fixedInterceptOlsTwoMSE_apply]
    exact forall_congr' fun _ ↦ div_le_div_iff_of_pos_right hpos
  rw [hiff, isMinOn_fixedInterceptOlsTwoObjective_iff_eq hdet]

/-- Exact noiseless parameter recovery for two-regressor fixed-intercept OLS. -/
theorem fixedInterceptOlsTwo_exact_recovery {a x₁ x₂ y : ι → ℝ} {β₁ β₂ : ℝ}
    (hdet : 0 < gramDetTwo x₁ x₂) (hy : ∀ i : ι, y i = a i + β₁ * x₁ i + β₂ * x₂ i) :
    fixedInterceptOlsTwoEstimate₁ a x₁ x₂ y = β₁ ∧
      fixedInterceptOlsTwoEstimate₂ a x₁ x₂ y = β₂ := by
  have hy' : ∀ i, y i = a i + (designMatrixTwo x₁ x₂ *ᵥ ![β₁, β₂]) i := fun i ↦ by
    rw [designMatrixTwo_mulVec, hy i]; simp only [Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one]; ring
  obtain ⟨h0, h1⟩ := (vecTwo_eq_iff _ β₁ β₂).mp
    (fixedInterceptOlsEstimate_exact_recovery (isUnit_det_of_gramDetTwo_pos hdet) hy').symm
  exact ⟨h0.symm, h1.symm⟩

/-- Unique optimality of `fixedInterceptOlsTwoFixedSecondEstimate` when `β₂` is fixed. -/
theorem fixedInterceptOlsTwoFixedSecond_optimality {a : ι → ℝ} {β₂ : ℝ} {x₁ x₂ y : ι → ℝ}
    (hx₁ : 0 < ∑ i : ι, x₁ i ^ 2) (β₁ : ℝ) :
    IsMinOn (fun b : ℝ ↦ fixedInterceptOlsTwoObjective a x₁ x₂ y b β₂) Set.univ β₁ ↔
      β₁ = fixedInterceptOlsTwoFixedSecondEstimate a β₂ x₁ x₂ y := by
  set b₀ := fixedInterceptOlsTwoFixedSecondEstimate a β₂ x₁ x₂ y; set S₁ := ∑ i : ι, x₁ i ^ 2
  have horth : (∑ i : ι, x₁ i * (y i - (a i + b₀ * x₁ i + β₂ * x₂ i))) = 0 := by
    have hpt : ∀ i, x₁ i * (y i - (a i + b₀ * x₁ i + β₂ * x₂ i)) =
        x₁ i * (y i - a i - β₂ * x₂ i) - b₀ * x₁ i ^ 2 := fun i ↦ by ring
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hb₀ : b₀ * S₁ = ∑ i : ι, x₁ i * (y i - a i - β₂ * x₂ i) := div_mul_cancel₀ _ hx₁.ne'
    change (∑ i : ι, x₁ i * (y i - a i - β₂ * x₂ i)) - b₀ * S₁ = 0; linarith
  have hexcess : ∀ b : ℝ, fixedInterceptOlsTwoObjective a x₁ x₂ y b β₂ =
      fixedInterceptOlsTwoObjective a x₁ x₂ y b₀ β₂ + (b - b₀) ^ 2 * S₁ := fun b ↦ by
    have hpt : ∀ i, (y i - (a i + b * x₁ i + β₂ * x₂ i)) ^ 2 = (y i - (a i + b₀ * x₁ i +
        β₂ * x₂ i)) ^ 2 + (b - b₀) ^ 2 * x₁ i ^ 2 -
        2 * (b - b₀) * (x₁ i * (y i - (a i + b₀ * x₁ i + β₂ * x₂ i))) := fun i ↦ by ring
    simp_rw [fixedInterceptOlsTwoObjective_apply, hpt, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum, horth, mul_zero, sub_zero]; rfl
  simp only [isMinOn_univ_iff]
  refine ⟨fun hmin ↦ ?_, fun h b ↦ ?_⟩
  · have hle := hmin b₀; rw [hexcess β₁] at hle
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
      (nonpos_of_mul_nonpos_left (by linarith) hx₁) (sq_nonneg _)))
  · rw [h, hexcess b]; exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) hx₁.le)

/-- Shift decomposition of `fixedInterceptOlsTwoFixedSecondEstimate` relative to `β₂ = 0`. -/
theorem fixedInterceptOlsTwoFixedSecondEstimate_eq_sub (a : ι → ℝ) (β₂ : ℝ) (x₁ x₂ y : ι → ℝ) :
    fixedInterceptOlsTwoFixedSecondEstimate a β₂ x₁ x₂ y =
      fixedInterceptOlsTwoFixedSecondEstimate a 0 x₁ x₂ y -
        β₂ * ((∑ i : ι, x₁ i * x₂ i) / (∑ i : ι, x₁ i ^ 2)) := by
  simp only [fixedInterceptOlsTwoFixedSecondEstimate_def, zero_mul, sub_zero, sum_mul_sub_mul,
    sub_div, mul_div_assoc]

/-- Shift decomposition of `fixedInterceptOlsTwoEstimate₁` relative to `β₂ = 0`. -/
theorem fixedInterceptOlsTwoEstimate₁_eq_sub {a x₁ x₂ : ι → ℝ} (hdet : 0 < gramDetTwo x₁ x₂)
    (y : ι → ℝ) : fixedInterceptOlsTwoEstimate₁ a x₁ x₂ y =
      fixedInterceptOlsTwoFixedSecondEstimate a 0 x₁ x₂ y -
        fixedInterceptOlsTwoEstimate₂ a x₁ x₂ y * ((∑ i : ι, x₁ i * x₂ i) / (∑ i : ι, x₁ i ^ 2)) :=
  by
  rw [← fixedInterceptOlsTwoFixedSecondEstimate_eq_sub]
  have h0 := congrFun (gramMatrix_mulVec_fixedInterceptOlsEstimate (a := a)
    (isUnit_det_of_gramDetTwo_pos hdet) y) 0
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, gramMatrix_apply,
    designMatrixTwo_apply_zero, designMatrixTwo_apply_one, fixedInterceptOlsNormalRhs_apply,
    ← fixedInterceptOlsTwoEstimate₁_def, ← fixedInterceptOlsTwoEstimate₂_def] at h0
  have hx₁_ne : (∑ i : ι, x₁ i ^ 2) ≠ 0 := fun hz ↦ by
    rw [gramDetTwo_apply, hz, zero_mul, zero_sub] at hdet
    nlinarith [sq_nonneg (∑ i : ι, x₁ i * x₂ i)]
  have hsq : (∑ i : ι, x₁ i * x₁ i) = ∑ i : ι, x₁ i ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ (sq (x₁ i)).symm
  rw [fixedInterceptOlsTwoFixedSecondEstimate_def, eq_div_iff hx₁_ne, sum_mul_sub_mul]
  rw [hsq] at h0; linarith

/-- Adding the second regressor never increases SSE relative to `β₂ = 0`. -/
theorem fixedInterceptOlsTwoObjective_le_zero_second {a x₁ x₂ y : ι → ℝ}
    (hdet : 0 < gramDetTwo x₁ x₂) : fixedInterceptOlsTwoObjective a x₁ x₂ y
      (fixedInterceptOlsTwoEstimate₁ a x₁ x₂ y) (fixedInterceptOlsTwoEstimate₂ a x₁ x₂ y) ≤
      fixedInterceptOlsTwoObjective a x₁ x₂ y
        (fixedInterceptOlsTwoFixedSecondEstimate a 0 x₁ x₂ y) 0 := by
  rw [fixedInterceptOlsTwoObjective_eq_fixedInterceptOlsObjective,
    fixedInterceptOlsTwoObjective_eq_fixedInterceptOlsObjective]
  have hest : ![fixedInterceptOlsTwoEstimate₁ a x₁ x₂ y,
      fixedInterceptOlsTwoEstimate₂ a x₁ x₂ y] =
      fixedInterceptOlsEstimate a (designMatrixTwo x₁ x₂) y := by ext j; fin_cases j <;> rfl
  rw [hest]; exact fixedInterceptOlsObjective_estimate_le (isUnit_det_of_gramDetTwo_pos hdet) y _

/-- Strict SSE reduction when `0 < gramDetTwo x₁ x₂` and `fixedInterceptOlsTwoEstimate₂ ≠ 0`. -/
theorem fixedInterceptOlsTwoObjective_lt_zero_second_of_ne_zero {a x₁ x₂ y : ι → ℝ}
    (hdet : 0 < gramDetTwo x₁ x₂) (h₂ : fixedInterceptOlsTwoEstimate₂ a x₁ x₂ y ≠ 0) :
    fixedInterceptOlsTwoObjective a x₁ x₂ y (fixedInterceptOlsTwoEstimate₁ a x₁ x₂ y)
        (fixedInterceptOlsTwoEstimate₂ a x₁ x₂ y) < fixedInterceptOlsTwoObjective a x₁ x₂ y
        (fixedInterceptOlsTwoFixedSecondEstimate a 0 x₁ x₂ y) 0 := by
  have hdecomp := fixedInterceptOlsObjective_eq_min_add (a := a)
    (isUnit_det_of_gramDetTwo_pos hdet) y ![fixedInterceptOlsTwoFixedSecondEstimate a 0 x₁ x₂ y, 0]
  have hest : fixedInterceptOlsEstimate a (designMatrixTwo x₁ x₂) y =
      ![fixedInterceptOlsTwoEstimate₁ a x₁ x₂ y, fixedInterceptOlsTwoEstimate₂ a x₁ x₂ y] := by
    ext j; fin_cases j <;> rfl
  rw [← fixedInterceptOlsTwoObjective_eq_fixedInterceptOlsObjective, hest,
    ← fixedInterceptOlsTwoObjective_eq_fixedInterceptOlsObjective, add_comm] at hdecomp
  rw [hdecomp]
  suffices hpos : 0 < ∑ i : ι, (designMatrixTwo x₁ x₂ *ᵥ
      (![fixedInterceptOlsTwoFixedSecondEstimate a 0 x₁ x₂ y, 0] -
        ![fixedInterceptOlsTwoEstimate₁ a x₁ x₂ y, fixedInterceptOlsTwoEstimate₂ a x₁ x₂ y]))
          i ^ 2 by linarith
  refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) fun hz ↦ h₂ ?_
  have hpt : ∀ i, (fixedInterceptOlsTwoFixedSecondEstimate a 0 x₁ x₂ y -
      fixedInterceptOlsTwoEstimate₁ a x₁ x₂ y) * x₁ i +
      (0 - fixedInterceptOlsTwoEstimate₂ a x₁ x₂ y) * x₂ i = 0 := fun i ↦ by
    have hsq := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hz.symm i
      (Finset.mem_univ i)
    rw [designMatrixTwo_mulVec, Pi.sub_apply, Pi.sub_apply] at hsq; exact sq_eq_zero_iff.mp hsq
  linarith [((gramDetTwo_pos_iff x₁ x₂).mp hdet _ _ hpt).2]

/-- Adding the second regressor never increases MSE relative to `β₂ = 0`. -/
theorem fixedInterceptOlsTwoMSE_le_zero_second {a x₁ x₂ y : ι → ℝ} (hdet : 0 < gramDetTwo x₁ x₂) :
    fixedInterceptOlsTwoMSE a x₁ x₂ y (fixedInterceptOlsTwoEstimate₁ a x₁ x₂ y)
        (fixedInterceptOlsTwoEstimate₂ a x₁ x₂ y) ≤ fixedInterceptOlsTwoMSE a x₁ x₂ y
        (fixedInterceptOlsTwoFixedSecondEstimate a 0 x₁ x₂ y) 0 := by
  rw [fixedInterceptOlsTwoMSE_apply, fixedInterceptOlsTwoMSE_apply]
  exact div_le_div_of_nonneg_right (fixedInterceptOlsTwoObjective_le_zero_second hdet)
    (Nat.cast_nonneg _)

/-- Strict MSE reduction when `0 < gramDetTwo x₁ x₂` and `fixedInterceptOlsTwoEstimate₂ ≠ 0`. -/
theorem fixedInterceptOlsTwoMSE_lt_zero_second_of_ne_zero [Nonempty ι] {a x₁ x₂ y : ι → ℝ}
    (hdet : 0 < gramDetTwo x₁ x₂) (h₂ : fixedInterceptOlsTwoEstimate₂ a x₁ x₂ y ≠ 0) :
    fixedInterceptOlsTwoMSE a x₁ x₂ y (fixedInterceptOlsTwoEstimate₁ a x₁ x₂ y)
        (fixedInterceptOlsTwoEstimate₂ a x₁ x₂ y) < fixedInterceptOlsTwoMSE a x₁ x₂ y
        (fixedInterceptOlsTwoFixedSecondEstimate a 0 x₁ x₂ y) 0 := by
  rw [fixedInterceptOlsTwoMSE_apply, fixedInterceptOlsTwoMSE_apply]
  exact div_lt_div_of_pos_right (fixedInterceptOlsTwoObjective_lt_zero_second_of_ne_zero hdet h₂)
    (Nat.cast_pos.mpr Fintype.card_pos)
end TwoRegressorTheory

/-! ### Concrete `[Nontrivial]` Witnesses -/

section FixedInterceptWitnesses
/-- Concrete `Fin 3` witness verifying exact recovery, zero MSE, and strict MSE reduction. -/
theorem fixedInterceptOls_fin_three_witness :
    let a : Fin 3 → ℝ := ![1, 2, 3]; let x₁ : Fin 3 → ℝ := ![1, 2, 3]
    let x₂ : Fin 3 → ℝ := ![0, 1, 0]; let y : Fin 3 → ℝ := fun i ↦ a i + 2 * x₁ i - 3 * x₂ i
    0 < gramDetTwo x₁ x₂ ∧ fixedInterceptOlsTwoEstimate₁ a x₁ x₂ y = 2 ∧
      fixedInterceptOlsTwoEstimate₂ a x₁ x₂ y = -3 ∧ fixedInterceptOlsTwoMSE a x₁ x₂ y 2 (-3) = 0 ∧
      fixedInterceptOlsTwoMSE a x₁ x₂ y (fixedInterceptOlsTwoEstimate₁ a x₁ x₂ y)
          (fixedInterceptOlsTwoEstimate₂ a x₁ x₂ y) < fixedInterceptOlsTwoMSE a x₁ x₂ y
          (fixedInterceptOlsTwoFixedSecondEstimate a 0 x₁ x₂ y) 0 := by
  intro a x₁ x₂ y
  have hdet : 0 < gramDetTwo x₁ x₂ := by
    rw [gramDetTwo_apply, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
    norm_num [x₁, x₂]
  obtain ⟨h1, h2⟩ := fixedInterceptOlsTwo_exact_recovery hdet (a := a) (x₁ := x₁) (x₂ := x₂)
    (y := y) (β₁ := 2) (β₂ := -3) fun i ↦ by dsimp [y]; ring
  have hmse : fixedInterceptOlsTwoMSE a x₁ x₂ y 2 (-3) = 0 := by
    rw [fixedInterceptOlsTwoMSE_apply, fixedInterceptOlsTwoObjective_apply,
      Finset.sum_eq_zero fun i _ ↦ by dsimp [y]; ring_nf, zero_div]
  exact ⟨hdet, h1, h2, hmse, fixedInterceptOlsTwoMSE_lt_zero_second_of_ne_zero hdet
    (by rw [h2]; norm_num)⟩

/-- Concrete `Fin 2` witness showing nonzero residual mean and `sampleStdDev r < sampleRMSE`. -/
theorem fixedInterceptOlsResidual_fin_two_nonzero_mean_witness :
    let a : Fin 2 → ℝ := 0; let X : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![2]]
    let y : Fin 2 → ℝ := ![1, 1]; let r : Fin 2 → ℝ := fixedInterceptOlsResidual a X y
    sampleMean r ≠ 0 ∧ sampleStdDev r < sampleRMSE Finset.univ r := by
  intro a X y r
  have hunit : IsUnit (gramMatrix X).det := by
    rw [Matrix.det_unique, isUnit_iff_ne_zero]; simp [gramMatrix_apply, X, Fin.sum_univ_two]
    norm_num
  have hest : fixedInterceptOlsEstimate a X y = ![3 / 5] := by
    rw [eq_comm, ← isMinOn_fixedInterceptOlsObjective_iff_eq_estimate hunit,
      isMinOn_fixedInterceptOlsObjective_iff_normalEq]
    ext j; fin_cases j; simp [Matrix.mulVec, dotProduct, gramMatrix_apply,
      fixedInterceptOlsNormalRhs_apply, X, y, a, Fin.sum_univ_two]; norm_num
  have hr : r = ![2 / 5, -1 / 5] := by
    ext i; dsimp [r]; rw [fixedInterceptOlsResidual_apply, hest]
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, X, y, a] <;> norm_num
  have hmean : sampleMean r = 1 / 10 := by
    rw [hr, sampleMean_apply, Fin.sum_univ_two, Fintype.card_fin]; norm_num
  have hlt : sampleStdDev r ^ 2 < sampleRMSE Finset.univ r ^ 2 := by
    rw [sampleStdDev_sq, ← sampleVariance_add_sq_sampleMean_eq_sampleRMSE_sq, hmean]; linarith
  exact ⟨by rw [hmean]; norm_num, lt_of_pow_lt_pow_left₀ 2 (sampleRMSE_nonneg _ _) hlt⟩
end FixedInterceptWitnesses

end ProbabilityTheory
