module

public import PaperLib.Statistics.LinearModel.FrischWaughLovell
public import PaperLib.Statistics.LinearModel.PartitionedOLS
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Block

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Positivity

/-!
# Heteroskedasticity-Consistent Sandwich Covariance, Leverage Scores, and Treatment-Interaction OLS

Finite-sample matrix algebra for ordinary least squares leverage scores (`olsLeverage`, defined on
the canonical projection hat matrix `olsHatMatrix` from `FrischWaughLovell`), Eicker--Huber--White
and leverage-adjusted HC$m$ ($m \in \mathbb{N}$, corresponding to EHW/HC0 at $m = 0$, HC2 at
$m = 1$, and HC3 at $m = 2$) sandwich covariance and cross-covariance matrices (`hcWeight`,
`hcMeatMatrix`, `hcCrossCovMatrix`, `hcCovMatrix`), Loewner and diagonal comparisons between HC$m$
and EHW, treatment-covariate interaction regression (`interactionDesign`, `armDesign`,
`armOlsSlope`, `armOlsIntercept`) with exact arm-wise OLS block equivalence and sample-covariance
identities, $2 \times 2$ binary-treatment sandwich inversion, and matrix resolvent-sandwich
perturbation identities.

## Main declarations

- `ProbabilityTheory.olsLeverage`, `ProbabilityTheory.olsHatMatrix_mul_design`,
  `ProbabilityTheory.olsLeverage_eq_sum_sq`, `ProbabilityTheory.olsLeverage_nonneg`,
  `ProbabilityTheory.olsLeverage_le_one`, `ProbabilityTheory.olsLeverage_eq_quadForm`,
  `ProbabilityTheory.sum_olsLeverage`: OLS leverage scores on `olsHatMatrix`, sum-of-squares
  identity, bounds $0 \le h_i \le 1$, quadratic form, and full-rank trace identity.
- `ProbabilityTheory.hcWeight`, `ProbabilityTheory.hcMeatMatrix`,
  `ProbabilityTheory.hcCrossCovMatrix`, `ProbabilityTheory.hcCovMatrix`,
  `ProbabilityTheory.hcCrossCovMatrix_symm_arg`, `ProbabilityTheory.hcCovMatrix_isSymm`,
  `ProbabilityTheory.hcCovMatrix_sub_smul`, `ProbabilityTheory.hcCovMatrix_quadForm_eq`,
  `ProbabilityTheory.posSemidef_hcCovMatrix`, `ProbabilityTheory.hcCovMatrix_diag_nonneg`,
  `ProbabilityTheory.hcCovMatrix_diag_nonneg_of_sub_smul`,
  `ProbabilityTheory.sq_hcCrossCovMatrix_diag_le`,
  `ProbabilityTheory.posSemidef_hcCovMatrix_sub_ehw`, `ProbabilityTheory.hcCovMatrix_diag_ge_ehw`,
  `ProbabilityTheory.hcCovMatrix_diag_sub_ehw_le`: HC$m$ leverage weights, sandwich covariance and
  cross-covariance matrices, quadratic expansion, positive semidefiniteness, diagonal
  Cauchy--Schwarz bound, and Loewner/diagonal comparison against EHW.
- `ProbabilityTheory.ArmIdx`, `ProbabilityTheory.olsArmSet`, `ProbabilityTheory.olsArmMean`,
  `ProbabilityTheory.armMeanX`, `ProbabilityTheory.armOutcomeVar`,
  `ProbabilityTheory.armCovariateCov`, `ProbabilityTheory.armCrossCov`,
  `ProbabilityTheory.armDesign`, `ProbabilityTheory.armOlsSlope`,
  `ProbabilityTheory.armOlsIntercept`, `ProbabilityTheory.armSlopeAdjusted`,
  `ProbabilityTheory.interactionDesign`,
  `ProbabilityTheory.isUnit_det_gramMatrix_interactionDesign_iff`,
  `ProbabilityTheory.multipleOlsEstimate_interactionDesign_treatment`,
  `ProbabilityTheory.multipleOlsResidual_interactionDesign_eq`,
  `ProbabilityTheory.sum_sq_multipleOlsResidual_interactionDesign_olsArmSet`,
  `ProbabilityTheory.olsLeverage_interactionDesign_eq`: treatment-interaction design matrix
  $(1, Z_i, x_i, Z_i x_i)$, arm-wise OLS equivalence, Lin's covariate-adjusted treatment estimator,
  and within-arm residual and leverage coincidence.
- `ProbabilityTheory.isUnit_det_gramMatrix_armDesign_iff_cov`,
  `ProbabilityTheory.isUnit_det_gramMatrix_armDesign_of_cov`,
  `ProbabilityTheory.armOlsSlope_eq_cov_inv_mulVec`,
  `ProbabilityTheory.sum_sq_armSlopeAdjusted_eq`, `ProbabilityTheory.sum_sq_armSlopeAdjusted_le`,
  `ProbabilityTheory.armCrossCov_dotProduct_cov_inv_le`: within-arm Frisch--Waugh--Lovell sample
  covariance slope formula, residual variance decomposition, and Pythagorean inequalities.
- `ProbabilityTheory.treatmentGramBlock`, `ProbabilityTheory.treatmentMeatBlock`,
  `ProbabilityTheory.treatmentGramBlock_inv_mul_meatBlock_apply_one`,
  `ProbabilityTheory.treatmentSandwichBlock_apply_one`,
  `ProbabilityTheory.nonsing_inv_sub_nonsing_inv`,
  `ProbabilityTheory.inv_sandwich_sub_inv_sandwich`,
  `ProbabilityTheory.hcCovMatrix_sub_sandwich`,
  `ProbabilityTheory.robustVariance_fin_six_interaction_witness`: $2 \times 2$ binary-treatment
  sandwich $(1, 1)$ identity, nonsingular resolvent difference, three-term sandwich perturbation,
  and concrete `Fin 6` non-vacuity witness.

## References

* Zhen Zhong, Per Johansson, Junni L. Zhang, *A Two-stage Inference Procedure for Sample Local
  Average Treatment Effects in Randomized Experiments*, arXiv:2409.13300 (2024) (source licensed
  under CC BY 4.0).
-/
public section
open scoped Matrix
namespace ProbabilityTheory

/-! ### Part 1: OLS Hat Matrix and Observation Leverage Scores -/
section HatMatrixAndLeverage
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
private lemma gramMatrix_inv_transpose (X : Matrix ι κ ℝ) :
    ((gramMatrix X)⁻¹)ᵀ = (gramMatrix X)⁻¹ := by
  rw [Matrix.transpose_nonsing_inv, gramMatrix_transpose]

/-- Observation leverage score $h_i(X) = H(X)_{i, i}$ of unit `i` under design matrix `X`. -/
noncomputable def olsLeverage (X : Matrix ι κ ℝ) (i : ι) : ℝ := olsHatMatrix X i i

lemma olsLeverage_def (X : Matrix ι κ ℝ) : olsLeverage X = fun i ↦ olsHatMatrix X i i := by rfl

@[grind =] lemma olsLeverage_apply (X : Matrix ι κ ℝ) (i : ι) :
    olsLeverage X i = olsHatMatrix X i i := by rfl

private lemma olsHatMatrix_mul_self_uncond (X : Matrix ι κ ℝ) :
    olsHatMatrix X * olsHatMatrix X = olsHatMatrix X := by
  by_cases hX : IsUnit (gramMatrix X).det
  · exact olsHatMatrix_mul_self hX
  · have hinv : (gramMatrix X)⁻¹ = 0 := Matrix.nonsing_inv_apply_not_isUnit _ hX
    simp [olsHatMatrix_def, hinv]

/-- Under full column rank, `olsHatMatrix X` fixes `X` on the left (`olsHatMatrix X * X = X`). -/
theorem olsHatMatrix_mul_design {X : Matrix ι κ ℝ} (hX : IsUnit (gramMatrix X).det) :
    olsHatMatrix X * X = X :=
  olsHatMatrix_mul_left hX

private lemma olsHatMatrix_apply_eq_dotProduct (X : Matrix ι κ ℝ) (i j : ι) :
    olsHatMatrix X i j = X i ⬝ᵥ ((gramMatrix X)⁻¹ *ᵥ X j) := by
  rw [olsHatMatrix_def, Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec, Finset.mul_sum,
    Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

/-- Exact quadratic-form representation of observation leverage:
$h_i(X) = X_i^{\mathsf{T}} (X^{\mathsf{T}} X)^{-1} X_i$. -/
theorem olsLeverage_eq_quadForm (X : Matrix ι κ ℝ) (i : ι) :
    olsLeverage X i = X i ⬝ᵥ ((gramMatrix X)⁻¹ *ᵥ X i) :=
  olsHatMatrix_apply_eq_dotProduct X i i

/-- Self-reproducing sum-of-squares identity: $h_i(X) = \sum_{j \in \iota} H(X)_{i, j}^2$. -/
theorem olsLeverage_eq_sum_sq (X : Matrix ι κ ℝ) (i : ι) :
    olsLeverage X i = ∑ j : ι, olsHatMatrix X i j ^ 2 := by
  have hidem := congrFun (congrFun (olsHatMatrix_mul_self_uncond X) i) i
  rw [olsLeverage_apply, ← hidem, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsymm : olsHatMatrix X j i = olsHatMatrix X i j :=
    congrFun (congrFun (olsHatMatrix_isSymm X) i) j
  rw [hsymm, sq]

/-- Observation leverage scores are unconditionally nonnegative: `0 ≤ olsLeverage X i`. -/
theorem olsLeverage_nonneg (X : Matrix ι κ ℝ) (i : ι) : 0 ≤ olsLeverage X i := by
  rw [olsLeverage_eq_sum_sq]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Observation leverage scores never exceed `1`: `olsLeverage X i ≤ 1`. -/
theorem olsLeverage_le_one (X : Matrix ι κ ℝ) (i : ι) : olsLeverage X i ≤ 1 := by
  have hsq : olsLeverage X i ^ 2 ≤ olsLeverage X i := by
    calc
      olsLeverage X i ^ 2 = olsHatMatrix X i i ^ 2 := by rw [olsLeverage_apply]
      _ ≤ ∑ j : ι, olsHatMatrix X i j ^ 2 :=
        Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
      _ = olsLeverage X i := (olsLeverage_eq_sum_sq X i).symm
  nlinarith

/-- Under full column rank, the leverage scores sum to `Fintype.card κ`. -/
theorem sum_olsLeverage {X : Matrix ι κ ℝ} (hX : IsUnit (gramMatrix X).det) :
    (∑ i : ι, olsLeverage X i) = (Fintype.card κ : ℝ) := by
  have htr : (∑ i : ι, olsLeverage X i) = (olsHatMatrix X).trace :=
    Finset.sum_congr rfl fun i _ ↦ olsLeverage_apply X i
  rw [htr, olsHatMatrix_def, Matrix.trace_mul_comm (X * (gramMatrix X)⁻¹) Xᵀ, ← Matrix.mul_assoc,
    ← gramMatrix_def, Matrix.mul_nonsing_inv _ hX, Matrix.trace_one]
end HatMatrixAndLeverage

/-! ### Part 2: Heteroskedasticity-Consistent (EHW / HC2 / HC3) Sandwich Covariance -/
section HeteroskedasticityConsistentCovariance
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
/-- Additivity of `multipleOlsResidual X` in `y₁ + y₂`. -/
theorem multipleOlsResidual_add (X : Matrix ι κ ℝ) (y₁ y₂ : ι → ℝ) :
    multipleOlsResidual X (y₁ + y₂) = multipleOlsResidual X y₁ + multipleOlsResidual X y₂ := by
  ext i
  simp only [multipleOlsResidual_apply, Pi.add_apply, multipleOlsEstimate_add, Matrix.mulVec_add]
  ring

/-- Scalar homogeneity of `multipleOlsResidual X` in `c • y`. -/
theorem multipleOlsResidual_smul (X : Matrix ι κ ℝ) (c : ℝ) (y : ι → ℝ) :
    multipleOlsResidual X (c • y) = c • multipleOlsResidual X y := by
  ext i
  simp only [multipleOlsResidual_apply, Pi.smul_apply, smul_eq_mul, multipleOlsEstimate_smul,
    Matrix.mulVec_smul]
  ring

/-- Subtraction linearity of `multipleOlsResidual X` in `y₁ - y₂`. -/
theorem multipleOlsResidual_sub (X : Matrix ι κ ℝ) (y₁ y₂ : ι → ℝ) :
    multipleOlsResidual X (y₁ - y₂) = multipleOlsResidual X y₁ - multipleOlsResidual X y₂ := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ y₂, multipleOlsResidual_add, multipleOlsResidual_smul,
    neg_one_smul, ← sub_eq_add_neg]

/-- Leverage-adjustment weight $w_i^{(m)}(X) = ((1 - h_i(X))^m)^{-1}$ (`0` = EHW, `1` = HC2,
`2` = HC3). -/
noncomputable def hcWeight (m : ℕ) (X : Matrix ι κ ℝ) (i : ι) : ℝ :=
  ((1 - olsLeverage X i) ^ m)⁻¹

lemma hcWeight_def (m : ℕ) (X : Matrix ι κ ℝ) :
    hcWeight m X = fun i ↦ ((1 - olsLeverage X i) ^ m)⁻¹ := by rfl

@[grind =] lemma hcWeight_apply (m : ℕ) (X : Matrix ι κ ℝ) (i : ι) :
    hcWeight m X i = ((1 - olsLeverage X i) ^ m)⁻¹ := by rfl

@[simp, grind =] lemma hcWeight_zero (X : Matrix ι κ ℝ) (i : ι) : hcWeight 0 X i = 1 := by
  simp [hcWeight_apply]

@[simp, grind =] lemma hcWeight_one (X : Matrix ι κ ℝ) (i : ι) :
    hcWeight 1 X i = (1 - olsLeverage X i)⁻¹ := by simp [hcWeight_apply]

lemma hcWeight_two (X : Matrix ι κ ℝ) (i : ι) :
    hcWeight 2 X i = ((1 - olsLeverage X i) ^ 2)⁻¹ := by rfl

private lemma hcWeight_nonneg (m : ℕ) (X : Matrix ι κ ℝ) (i : ι) : 0 ≤ hcWeight m X i := by
  rw [hcWeight_apply]
  exact inv_nonneg.mpr (pow_nonneg (sub_nonneg.mpr (olsLeverage_le_one X i)) m)

private lemma one_le_hcWeight (m : ℕ) {X : Matrix ι κ ℝ} {i : ι} (hl : olsLeverage X i < 1) :
    1 ≤ hcWeight m X i := by
  rw [hcWeight_apply]
  have hpos : 0 < 1 - olsLeverage X i := sub_pos.mpr hl
  exact one_le_inv₀ (pow_pos hpos m) |>.mpr
    (pow_le_one₀ hpos.le (sub_le_self 1 (olsLeverage_nonneg X i)))

private lemma hcWeight_le_of_leverage_le (m : ℕ) {X : Matrix ι κ ℝ} {i : ι} {h : ℝ}
    (hh : h < 1) (hmax : olsLeverage X i ≤ h) :
    hcWeight m X i ≤ ((1 - h) ^ m)⁻¹ := by
  rw [hcWeight_apply]
  have hpos : 0 < 1 - h := sub_pos.mpr hh
  exact inv_anti₀ (pow_pos hpos m) (pow_le_pow_left₀ hpos.le (sub_le_sub_left hmax 1) m)

/-- Heteroskedasticity-consistent sandwich meat matrix $M^{(m)}(X, y, w)$. -/
noncomputable def hcMeatMatrix (m : ℕ) (X : Matrix ι κ ℝ) (y w : ι → ℝ) : Matrix κ κ ℝ :=
  Matrix.of fun a b ↦ ∑ i : ι,
    hcWeight m X i * multipleOlsResidual X y i * multipleOlsResidual X w i * X i a * X i b

lemma hcMeatMatrix_def (m : ℕ) (X : Matrix ι κ ℝ) (y w : ι → ℝ) :
    hcMeatMatrix m X y w = Matrix.of fun a b ↦ ∑ i : ι,
      hcWeight m X i * multipleOlsResidual X y i * multipleOlsResidual X w i * X i a * X i b := by
  rfl

@[simp, grind =] lemma hcMeatMatrix_apply (m : ℕ) (X : Matrix ι κ ℝ) (y w : ι → ℝ) (a b : κ) :
    hcMeatMatrix m X y w a b = ∑ i : ι,
      hcWeight m X i * multipleOlsResidual X y i * multipleOlsResidual X w i * X i a * X i b := by
  rfl

/-- Heteroskedasticity-consistent sandwich cross-covariance estimator
$(X^{\mathsf{T}} X)^{-1} M^{(m)}(X, y, w) (X^{\mathsf{T}} X)^{-1}$. -/
noncomputable def hcCrossCovMatrix (m : ℕ) (X : Matrix ι κ ℝ) (y w : ι → ℝ) : Matrix κ κ ℝ :=
  (gramMatrix X)⁻¹ * hcMeatMatrix m X y w * (gramMatrix X)⁻¹

lemma hcCrossCovMatrix_def (m : ℕ) (X : Matrix ι κ ℝ) (y w : ι → ℝ) :
    hcCrossCovMatrix m X y w =
      (gramMatrix X)⁻¹ * hcMeatMatrix m X y w * (gramMatrix X)⁻¹ := by rfl

@[grind =] lemma hcCrossCovMatrix_apply (m : ℕ) (X : Matrix ι κ ℝ) (y w : ι → ℝ) (a b : κ) :
    hcCrossCovMatrix m X y w a b =
      ((gramMatrix X)⁻¹ * hcMeatMatrix m X y w * (gramMatrix X)⁻¹) a b := by rfl

/-- Heteroskedasticity-consistent sandwich covariance estimator $\widehat{\Sigma}^{(m)}(X, y)$. -/
noncomputable def hcCovMatrix (m : ℕ) (X : Matrix ι κ ℝ) (y : ι → ℝ) : Matrix κ κ ℝ :=
  hcCrossCovMatrix m X y y

lemma hcCovMatrix_def (m : ℕ) (X : Matrix ι κ ℝ) (y : ι → ℝ) :
    hcCovMatrix m X y = hcCrossCovMatrix m X y y := by rfl

@[grind =] lemma hcCovMatrix_apply (m : ℕ) (X : Matrix ι κ ℝ) (y : ι → ℝ) (a b : κ) :
    hcCovMatrix m X y a b =
      ((gramMatrix X)⁻¹ * hcMeatMatrix m X y y * (gramMatrix X)⁻¹) a b := by rfl

@[simp, grind =] lemma hcCrossCovMatrix_self (m : ℕ) (X : Matrix ι κ ℝ) (y : ι → ℝ) :
    hcCrossCovMatrix m X y y = hcCovMatrix m X y := by rfl

private lemma hcMeatMatrix_symm_arg (m : ℕ) (X : Matrix ι κ ℝ) (y w : ι → ℝ) :
    hcMeatMatrix m X y w = hcMeatMatrix m X w y := by
  ext a b; simp only [hcMeatMatrix_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma hcMeatMatrix_isSymm (m : ℕ) (X : Matrix ι κ ℝ) (y w : ι → ℝ) :
    (hcMeatMatrix m X y w).IsSymm := by
  ext a b; simp only [Matrix.transpose_apply, hcMeatMatrix_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Symmetry of `hcCrossCovMatrix m X y w` in the outcome pair `(y, w)`. -/
theorem hcCrossCovMatrix_symm_arg (m : ℕ) (X : Matrix ι κ ℝ) (y w : ι → ℝ) :
    hcCrossCovMatrix m X y w = hcCrossCovMatrix m X w y := by
  rw [hcCrossCovMatrix_def, hcCrossCovMatrix_def, hcMeatMatrix_symm_arg]

/-- Matrix symmetry of `hcCrossCovMatrix m X y w`. -/
theorem hcCrossCovMatrix_isSymm (m : ℕ) (X : Matrix ι κ ℝ) (y w : ι → ℝ) :
    (hcCrossCovMatrix m X y w).IsSymm := by
  rw [Matrix.IsSymm, hcCrossCovMatrix_def, Matrix.transpose_mul, Matrix.transpose_mul,
    gramMatrix_inv_transpose, (hcMeatMatrix_isSymm m X y w).eq, Matrix.mul_assoc]

/-- Matrix symmetry of `hcCovMatrix m X y`. -/
theorem hcCovMatrix_isSymm (m : ℕ) (X : Matrix ι κ ℝ) (y : ι → ℝ) :
    (hcCovMatrix m X y).IsSymm := hcCrossCovMatrix_isSymm m X y y

/-- Exact quadratic expansion of `hcCovMatrix m X (y - c • w)`. -/
theorem hcCovMatrix_sub_smul (m : ℕ) (X : Matrix ι κ ℝ) (y w : ι → ℝ) (c : ℝ) :
    hcCovMatrix m X (y - c • w) =
      hcCovMatrix m X y - (2 * c) • hcCrossCovMatrix m X y w + (c ^ 2) • hcCovMatrix m X w := by
  have hmeat : hcMeatMatrix m X (y - c • w) (y - c • w) =
      hcMeatMatrix m X y y - (2 * c) • hcMeatMatrix m X y w +
        (c ^ 2) • hcMeatMatrix m X w w := by
    ext a b
    simp only [hcMeatMatrix_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, multipleOlsResidual_sub, multipleOlsResidual_smul, Pi.sub_apply, Pi.smul_apply]
    simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp only [hcCovMatrix_def, hcCrossCovMatrix_def]
  rw [hmeat]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
    Matrix.smul_mul]

/-- Exact quadratic-form representation of `hcCovMatrix m X y`. -/
theorem hcCovMatrix_quadForm_eq (m : ℕ) (X : Matrix ι κ ℝ) (y : ι → ℝ) (v : κ → ℝ) :
    v ⬝ᵥ (hcCovMatrix m X y *ᵥ v) =
      ∑ i : ι, hcWeight m X i * multipleOlsResidual X y i ^ 2 *
        (X i ⬝ᵥ ((gramMatrix X)⁻¹ *ᵥ v)) ^ 2 := by
  set u : κ → ℝ := (gramMatrix X)⁻¹ *ᵥ v
  have hstep : v ⬝ᵥ (hcCovMatrix m X y *ᵥ v) = u ⬝ᵥ (hcMeatMatrix m X y y *ᵥ u) := by
    rw [hcCovMatrix_def, hcCrossCovMatrix_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, gramMatrix_inv_transpose,
      ← Matrix.mulVec_mulVec]
  rw [hstep]
  simp only [dotProduct, Matrix.mulVec, hcMeatMatrix_apply]
  calc
    (∑ a : κ, u a * ∑ b : κ,
        (∑ i : ι, hcWeight m X i * multipleOlsResidual X y i * multipleOlsResidual X y i *
          X i a * X i b) * u b)
        = ∑ a : κ, ∑ i : ι, hcWeight m X i * multipleOlsResidual X y i ^ 2 *
            (X i a * u a) * ∑ b : κ, X i b * u b := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          have hinner : (∑ b : κ, (∑ i : ι, hcWeight m X i * multipleOlsResidual X y i *
              multipleOlsResidual X y i * X i a * X i b) * u b) =
              ∑ i : ι, ∑ b : κ, (hcWeight m X i * multipleOlsResidual X y i *
                multipleOlsResidual X y i * X i a * X i b) * u b := by
            simp_rw [Finset.sum_mul]; exact Finset.sum_comm
          rw [hinner, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ i : ι, hcWeight m X i * multipleOlsResidual X y i ^ 2 *
          (∑ a : κ, X i a * u a) ^ 2 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hpull : (∑ a : κ, hcWeight m X i * multipleOlsResidual X y i ^ 2 *
              (X i a * u a) * ∑ b : κ, X i b * u b) =
              ∑ a : κ, (hcWeight m X i * multipleOlsResidual X y i ^ 2 *
                ∑ b : κ, X i b * u b) * (X i a * u a) :=
            Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [hpull, ← Finset.mul_sum]; ring

private lemma single_one_dotProduct_mulVec (M : Matrix κ κ ℝ) (k : κ) :
    Pi.single k (1 : ℝ) ⬝ᵥ (M *ᵥ Pi.single k (1 : ℝ)) = M k k := by
  simp [dotProduct, Matrix.mulVec, Pi.single_apply]

/-- Positive semidefiniteness of `hcCovMatrix m X y`. -/
theorem posSemidef_hcCovMatrix (m : ℕ) (X : Matrix ι κ ℝ) (y : ι → ℝ) :
    (hcCovMatrix m X y).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨Matrix.isHermitian_iff_isSymm.mpr (hcCovMatrix_isSymm m X y), fun v ↦ ?_⟩
  simpa only [star_trivial, hcCovMatrix_quadForm_eq] using
    Finset.sum_nonneg fun i _ ↦
      mul_nonneg (mul_nonneg (hcWeight_nonneg m X i) (sq_nonneg _)) (sq_nonneg _)

/-- Every diagonal entry of `hcCovMatrix m X y` is nonnegative. -/
theorem hcCovMatrix_diag_nonneg (m : ℕ) (X : Matrix ι κ ℝ) (y : ι → ℝ) (k : κ) :
    0 ≤ hcCovMatrix m X y k k := by
  have h := (posSemidef_hcCovMatrix m X y).dotProduct_mulVec_nonneg (Pi.single k (1 : ℝ))
  rwa [star_trivial, single_one_dotProduct_mulVec] at h

/-- Nonnegativity of the diagonal quadratic polynomial associated with `y - c • w`. -/
theorem hcCovMatrix_diag_nonneg_of_sub_smul (m : ℕ) (X : Matrix ι κ ℝ) (y w : ι → ℝ)
    (c : ℝ) (k : κ) :
    0 ≤ hcCovMatrix m X y k k - 2 * c * hcCrossCovMatrix m X y w k k +
      c ^ 2 * hcCovMatrix m X w k k := by
  have h := hcCovMatrix_diag_nonneg m X (y - c • w) k
  rwa [hcCovMatrix_sub_smul, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.smul_apply, smul_eq_mul, smul_eq_mul] at h

/-- Diagonal Cauchy--Schwarz inequality for `hcCrossCovMatrix m X y w`. -/
theorem sq_hcCrossCovMatrix_diag_le (m : ℕ) (X : Matrix ι κ ℝ) (y w : ι → ℝ) (k : κ) :
    hcCrossCovMatrix m X y w k k ^ 2 ≤ hcCovMatrix m X y k k * hcCovMatrix m X w k k := by
  set A := hcCovMatrix m X y k k
  set B := hcCrossCovMatrix m X y w k k
  set C := hcCovMatrix m X w k k
  have hC : 0 ≤ C := hcCovMatrix_diag_nonneg m X w k
  rcases eq_or_lt_of_le hC with hC0 | hCpos
  · have hB0 : B = 0 := by
      by_contra hBne
      have hquad := hcCovMatrix_diag_nonneg_of_sub_smul m X y w ((A + 1) / (2 * B)) k
      have h2B : 2 * B ≠ 0 := mul_ne_zero two_ne_zero hBne
      have hsimp : A - 2 * ((A + 1) / (2 * B)) * B + ((A + 1) / (2 * B)) ^ 2 * C = -1 := by
        rw [← hC0, mul_zero, add_zero]; field_simp [h2B]; ring
      linarith
    rw [hB0, ← hC0]; norm_num
  · have hquad := hcCovMatrix_diag_nonneg_of_sub_smul m X y w (B / C) k
    have hmul : 0 ≤ C * (A - 2 * (B / C) * B + (B / C) ^ 2 * C) := mul_nonneg hCpos.le hquad
    have hcalc : C * (A - 2 * (B / C) * B + (B / C) ^ 2 * C) = A * C - B ^ 2 := by
      field_simp [hCpos.ne']; ring
    linarith

/-- Loewner lower bound comparing HC$m$ against EHW (`m = 0`) when `∀ i, olsLeverage X i < 1`. -/
theorem posSemidef_hcCovMatrix_sub_ehw (m : ℕ) {X : Matrix ι κ ℝ}
    (hl : ∀ i, olsLeverage X i < 1) (y : ι → ℝ) :
    (hcCovMatrix m X y - hcCovMatrix 0 X y).PosSemidef := by
  have hsymm : (hcCovMatrix m X y - hcCovMatrix 0 X y).IsSymm :=
    (hcCovMatrix_isSymm m X y).sub (hcCovMatrix_isSymm 0 X y)
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨Matrix.isHermitian_iff_isSymm.mpr hsymm, fun v ↦ ?_⟩
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, hcCovMatrix_quadForm_eq,
    hcCovMatrix_quadForm_eq]
  simp only [hcWeight_zero, one_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have hw : 0 ≤ hcWeight m X i - 1 := sub_nonneg.mpr (one_le_hcWeight m (hl i))
  have hfac : hcWeight m X i * multipleOlsResidual X y i ^ 2 *
        (X i ⬝ᵥ ((gramMatrix X)⁻¹ *ᵥ v)) ^ 2 -
      multipleOlsResidual X y i ^ 2 * (X i ⬝ᵥ ((gramMatrix X)⁻¹ *ᵥ v)) ^ 2 =
      (hcWeight m X i - 1) *
        (multipleOlsResidual X y i ^ 2 * (X i ⬝ᵥ ((gramMatrix X)⁻¹ *ᵥ v)) ^ 2) := by ring
  rw [hfac]; exact mul_nonneg hw (mul_nonneg (sq_nonneg _) (sq_nonneg _))

/-- Diagonal inequality `hcCovMatrix 0 X y k k ≤ hcCovMatrix m X y k k` under `olsLeverage < 1`. -/
theorem hcCovMatrix_diag_ge_ehw (m : ℕ) {X : Matrix ι κ ℝ}
    (hl : ∀ i, olsLeverage X i < 1) (y : ι → ℝ) (k : κ) :
    hcCovMatrix 0 X y k k ≤ hcCovMatrix m X y k k := by
  have hpsd := (posSemidef_hcCovMatrix_sub_ehw m hl y).dotProduct_mulVec_nonneg (Pi.single k 1)
  rw [star_trivial, single_one_dotProduct_mulVec, Matrix.sub_apply] at hpsd; linarith

/-- Leverage-controlled diagonal inflation bound for HC$m$ relative to EHW (`m = 0`). -/
theorem hcCovMatrix_diag_sub_ehw_le (m : ℕ) {X : Matrix ι κ ℝ} {h : ℝ}
    (hh : h < 1) (hmax : ∀ i, olsLeverage X i ≤ h) (y : ι → ℝ) (k : κ) :
    hcCovMatrix m X y k k - hcCovMatrix 0 X y k k ≤
      (((1 - h) ^ m)⁻¹ - 1) * hcCovMatrix 0 X y k k := by
  set e : κ → ℝ := Pi.single k (1 : ℝ)
  rw [← single_one_dotProduct_mulVec (hcCovMatrix m X y) k,
    ← single_one_dotProduct_mulVec (hcCovMatrix 0 X y) k,
    hcCovMatrix_quadForm_eq, hcCovMatrix_quadForm_eq]
  simp only [hcWeight_zero, one_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hw : hcWeight m X i - 1 ≤ ((1 - h) ^ m)⁻¹ - 1 :=
    sub_le_sub_right (hcWeight_le_of_leverage_le m hh (hmax i)) 1
  have hnonneg : 0 ≤ multipleOlsResidual X y i ^ 2 * (X i ⬝ᵥ ((gramMatrix X)⁻¹ *ᵥ e)) ^ 2 :=
    mul_nonneg (sq_nonneg _) (sq_nonneg _)
  calc
    hcWeight m X i * multipleOlsResidual X y i ^ 2 * (X i ⬝ᵥ ((gramMatrix X)⁻¹ *ᵥ e)) ^ 2 -
        multipleOlsResidual X y i ^ 2 * (X i ⬝ᵥ ((gramMatrix X)⁻¹ *ᵥ e)) ^ 2
        = (hcWeight m X i - 1) *
            (multipleOlsResidual X y i ^ 2 * (X i ⬝ᵥ ((gramMatrix X)⁻¹ *ᵥ e)) ^ 2) := by ring
    _ ≤ (((1 - h) ^ m)⁻¹ - 1) *
          (multipleOlsResidual X y i ^ 2 * (X i ⬝ᵥ ((gramMatrix X)⁻¹ *ᵥ e)) ^ 2) :=
      mul_le_mul_of_nonneg_right hw hnonneg
end HeteroskedasticityConsistentCovariance

/-! ### Part 3: Treatment-Interaction Design Matrix and Exact Arm-Wise OLS Equivalence -/
section TreatmentInteractionDefs
variable {ι κ : Type*}
/-- Observation subtype `{i : ι // Z i = z}` of units assigned to treatment arm `z : Bool`. -/
abbrev ArmIdx (Z : ι → Bool) (z : Bool) : Type _ := {i : ι // Z i = z}

/-- Within-arm design matrix `Matrix (ArmIdx Z z) (Unit ⊕ κ) ℝ` with intercept `1` and `x`. -/
def armDesign (Z : ι → Bool) (x : ι → EuclideanSpace ℝ κ) (z : Bool) :
    Matrix (ArmIdx Z z) (Unit ⊕ κ) ℝ :=
  Matrix.of fun j c ↦ Sum.elim (fun _ ↦ 1) (fun k ↦ x j.val k) c

lemma armDesign_def (Z : ι → Bool) (x : ι → EuclideanSpace ℝ κ) (z : Bool) :
    armDesign Z x z = Matrix.of fun j c ↦ Sum.elim (fun _ ↦ 1) (fun k ↦ x j.val k) c := by rfl

@[simp, grind =] lemma armDesign_apply_inl (Z : ι → Bool) (x : ι → EuclideanSpace ℝ κ) (z : Bool)
    (j : ArmIdx Z z) (u : Unit) : armDesign Z x z j (Sum.inl u) = 1 := by rfl

@[simp, grind =] lemma armDesign_apply_inr (Z : ι → Bool) (x : ι → EuclideanSpace ℝ κ) (z : Bool)
    (j : ArmIdx Z z) (k : κ) : armDesign Z x z j (Sum.inr k) = x j.val k := by rfl

/-- Full treatment-covariate interaction design matrix `Matrix ι (Fin 2 ⊕ (κ ⊕ κ)) ℝ`
representing `(1, Z_i, x_i, Z_i x_i)`. -/
def interactionDesign (Z : ι → Bool) (x : ι → EuclideanSpace ℝ κ) :
    Matrix ι (Fin 2 ⊕ (κ ⊕ κ)) ℝ :=
  Matrix.of fun i c ↦ Sum.elim (![1, if Z i then 1 else 0])
    (Sum.elim (fun k ↦ x i k) (fun k ↦ if Z i then x i k else 0)) c

lemma interactionDesign_def (Z : ι → Bool) (x : ι → EuclideanSpace ℝ κ) :
    interactionDesign Z x = Matrix.of fun i c ↦ Sum.elim (![1, if Z i then 1 else 0])
      (Sum.elim (fun k ↦ x i k) (fun k ↦ if Z i then x i k else 0)) c := by rfl

@[simp, grind =] lemma interactionDesign_apply_inl_zero (Z : ι → Bool)
    (x : ι → EuclideanSpace ℝ κ) (i : ι) : interactionDesign Z x i (Sum.inl 0) = 1 := by rfl

@[simp, grind =] lemma interactionDesign_apply_inl_one (Z : ι → Bool)
    (x : ι → EuclideanSpace ℝ κ) (i : ι) :
    interactionDesign Z x i (Sum.inl 1) = if Z i then 1 else 0 := by rfl

@[simp, grind =] lemma interactionDesign_apply_inr_inl (Z : ι → Bool)
    (x : ι → EuclideanSpace ℝ κ) (i : ι) (k : κ) :
    interactionDesign Z x i (Sum.inr (Sum.inl k)) = x i k := by rfl

@[simp, grind =] lemma interactionDesign_apply_inr_inr (Z : ι → Bool)
    (x : ι → EuclideanSpace ℝ κ) (i : ι) (k : κ) :
    interactionDesign Z x i (Sum.inr (Sum.inr k)) = if Z i then x i k else 0 := by rfl
section ArmSampleMoments
variable [Fintype ι]
/-- Finite set `{i ∈ univ | Z i = z}` of observations in treatment arm `z : Bool`. -/
def olsArmSet (Z : ι → Bool) (z : Bool) : Finset ι := Finset.univ.filter fun i ↦ Z i = z

lemma olsArmSet_def (Z : ι → Bool) (z : Bool) :
    olsArmSet Z z = Finset.univ.filter fun i ↦ Z i = z := by rfl

@[simp, grind =] lemma mem_olsArmSet (Z : ι → Bool) (z : Bool) (i : ι) :
    i ∈ olsArmSet Z z ↔ Z i = z := by simp [olsArmSet_def]

@[simp] lemma card_armIdx (Z : ι → Bool) (z : Bool) :
    Fintype.card (ArmIdx Z z) = (olsArmSet Z z).card :=
  Fintype.card_of_subtype (olsArmSet Z z) (mem_olsArmSet Z z)

private lemma sum_armIdx_eq_sum_olsArmSet {α : Type*} [AddCommMonoid α]
    (Z : ι → Bool) (z : Bool) (f : ι → α) :
    (∑ j : ArmIdx Z z, f j.val) = ∑ i ∈ olsArmSet Z z, f i :=
  (Finset.sum_subtype (olsArmSet Z z) (mem_olsArmSet Z z) f).symm

private lemma sum_univ_eq_sum_armIdx_true_add_false {α : Type*} [AddCommMonoid α]
    (Z : ι → Bool) (f : ι → α) :
    (∑ i : ι, f i) = (∑ j : ArmIdx Z true, f j.val) + (∑ j : ArmIdx Z false, f j.val) := by
  rw [sum_armIdx_eq_sum_olsArmSet Z true, sum_armIdx_eq_sum_olsArmSet Z false]
  have h := (Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
    (p := fun i : ι ↦ Z i = true) f).symm
  simpa [olsArmSet_def] using h

lemma card_olsArmSet_true_add_false (Z : ι → Bool) :
    (olsArmSet Z true).card + (olsArmSet Z false).card = Fintype.card ι := by
  have h := sum_univ_eq_sum_armIdx_true_add_false Z (fun _ : ι ↦ (1 : ℕ))
  simpa [sum_armIdx_eq_sum_olsArmSet Z true, sum_armIdx_eq_sum_olsArmSet Z false] using h.symm

/-- Within-arm sample mean $\bar{y}_z = n_z^{-1} \sum_{Z_i = z} y_i$. -/
noncomputable def olsArmMean (Z : ι → Bool) (y : ι → ℝ) (z : Bool) : ℝ :=
  (∑ i ∈ olsArmSet Z z, y i) / ((olsArmSet Z z).card : ℝ)

lemma olsArmMean_def (Z : ι → Bool) (y : ι → ℝ) :
    olsArmMean Z y = fun z ↦ (∑ i ∈ olsArmSet Z z, y i) / ((olsArmSet Z z).card : ℝ) := by rfl

@[grind =] lemma olsArmMean_apply (Z : ι → Bool) (y : ι → ℝ) (z : Bool) :
    olsArmMean Z y z = (∑ i ∈ olsArmSet Z z, y i) / ((olsArmSet Z z).card : ℝ) := by rfl

/-- Within-arm covariate mean vector $\bar{x}_{z, k} = n_z^{-1} \sum_{Z_i = z} x_{i, k}$. -/
noncomputable def armMeanX (Z : ι → Bool) (x : ι → EuclideanSpace ℝ κ) (z : Bool) (k : κ) : ℝ :=
  olsArmMean Z (fun i ↦ x i k) z

lemma armMeanX_def (Z : ι → Bool) (x : ι → EuclideanSpace ℝ κ) (z : Bool) :
    armMeanX Z x z = fun k ↦ olsArmMean Z (fun i ↦ x i k) z := by rfl

@[simp, grind =] lemma armMeanX_apply (Z : ι → Bool) (x : ι → EuclideanSpace ℝ κ)
    (z : Bool) (k : κ) : armMeanX Z x z k = olsArmMean Z (fun i ↦ x i k) z := by rfl

/-- Bessel-corrected within-arm outcome sample variance $S_{y(z)}^2$. -/
noncomputable def armOutcomeVar (Z : ι → Bool) (y : ι → ℝ) (z : Bool) : ℝ :=
  (∑ i ∈ olsArmSet Z z, (y i - olsArmMean Z y z) ^ 2) / (((olsArmSet Z z).card : ℝ) - 1)

lemma armOutcomeVar_def (Z : ι → Bool) (y : ι → ℝ) (z : Bool) :
    armOutcomeVar Z y z =
      (∑ i ∈ olsArmSet Z z, (y i - olsArmMean Z y z) ^ 2) / (((olsArmSet Z z).card : ℝ) - 1) := by
  rfl

@[grind =] lemma armOutcomeVar_apply (Z : ι → Bool) (y : ι → ℝ) (z : Bool) :
    armOutcomeVar Z y z =
      (∑ i ∈ olsArmSet Z z, (y i - olsArmMean Z y z) ^ 2) / (((olsArmSet Z z).card : ℝ) - 1) := by
  rfl

/-- Bessel-corrected within-arm covariate sample covariance matrix $S_{xx, z}$. -/
noncomputable def armCovariateCov (Z : ι → Bool) (x : ι → EuclideanSpace ℝ κ)
    (z : Bool) : Matrix κ κ ℝ :=
  Matrix.of fun a b ↦
    (∑ i ∈ olsArmSet Z z, (x i a - armMeanX Z x z a) * (x i b - armMeanX Z x z b)) /
      (((olsArmSet Z z).card : ℝ) - 1)

lemma armCovariateCov_def (Z : ι → Bool) (x : ι → EuclideanSpace ℝ κ) (z : Bool) :
    armCovariateCov Z x z = Matrix.of fun a b ↦
      (∑ i ∈ olsArmSet Z z, (x i a - armMeanX Z x z a) * (x i b - armMeanX Z x z b)) /
        (((olsArmSet Z z).card : ℝ) - 1) := by rfl

@[simp, grind =] lemma armCovariateCov_apply (Z : ι → Bool) (x : ι → EuclideanSpace ℝ κ)
    (z : Bool) (a b : κ) :
    armCovariateCov Z x z a b =
      (∑ i ∈ olsArmSet Z z, (x i a - armMeanX Z x z a) * (x i b - armMeanX Z x z b)) /
        (((olsArmSet Z z).card : ℝ) - 1) := by rfl

/-- Symmetry of the within-arm sample covariance matrix `armCovariateCov Z x z`. -/
theorem armCovariateCov_isSymm (Z : ι → Bool) (x : ι → EuclideanSpace ℝ κ) (z : Bool) :
    (armCovariateCov Z x z).IsSymm := by
  ext a b; simp only [Matrix.transpose_apply, armCovariateCov_apply]; congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Bessel-corrected within-arm sample cross-covariance vector $S_{y(z), x}$. -/
noncomputable def armCrossCov (Z : ι → Bool) (x : ι → EuclideanSpace ℝ κ)
    (y : ι → ℝ) (z : Bool) (k : κ) : ℝ :=
  (∑ i ∈ olsArmSet Z z, (y i - olsArmMean Z y z) * (x i k - armMeanX Z x z k)) /
    (((olsArmSet Z z).card : ℝ) - 1)

lemma armCrossCov_def (Z : ι → Bool) (x : ι → EuclideanSpace ℝ κ) (y : ι → ℝ) (z : Bool) :
    armCrossCov Z x y z = fun k ↦
      (∑ i ∈ olsArmSet Z z, (y i - olsArmMean Z y z) * (x i k - armMeanX Z x z k)) /
        (((olsArmSet Z z).card : ℝ) - 1) := by rfl

@[simp, grind =] lemma armCrossCov_apply (Z : ι → Bool) (x : ι → EuclideanSpace ℝ κ)
    (y : ι → ℝ) (z : Bool) (k : κ) :
    armCrossCov Z x y z k =
      (∑ i ∈ olsArmSet Z z, (y i - olsArmMean Z y z) * (x i k - armMeanX Z x z k)) /
        (((olsArmSet Z z).card : ℝ) - 1) := by rfl
section ArmEstimators
variable [Fintype κ] [DecidableEq κ]
/-- Within-arm OLS slope vector $\hat{\beta}_z \in \mathbb{R}^{\kappa}$. -/
noncomputable def armOlsSlope (Z : ι → Bool) (x : ι → EuclideanSpace ℝ κ)
    (y : ι → ℝ) (z : Bool) : κ → ℝ :=
  fun k ↦ multipleOlsEstimate (armDesign Z x z) (fun j ↦ y j.val) (Sum.inr k)

lemma armOlsSlope_def (Z : ι → Bool) (x : ι → EuclideanSpace ℝ κ) (y : ι → ℝ) (z : Bool) :
    armOlsSlope Z x y z =
      fun k ↦ multipleOlsEstimate (armDesign Z x z) (fun j ↦ y j.val) (Sum.inr k) := by rfl

@[simp, grind =] lemma armOlsSlope_apply (Z : ι → Bool) (x : ι → EuclideanSpace ℝ κ)
    (y : ι → ℝ) (z : Bool) (k : κ) :
    armOlsSlope Z x y z k =
      multipleOlsEstimate (armDesign Z x z) (fun j ↦ y j.val) (Sum.inr k) := by rfl

/-- Within-arm OLS intercept $\hat{\alpha}_z \in \mathbb{R}$. -/
noncomputable def armOlsIntercept (Z : ι → Bool) (x : ι → EuclideanSpace ℝ κ)
    (y : ι → ℝ) (z : Bool) : ℝ :=
  multipleOlsEstimate (armDesign Z x z) (fun j ↦ y j.val) (Sum.inl ())

lemma armOlsIntercept_def (Z : ι → Bool) (x : ι → EuclideanSpace ℝ κ) (y : ι → ℝ) (z : Bool) :
    armOlsIntercept Z x y z =
      multipleOlsEstimate (armDesign Z x z) (fun j ↦ y j.val) (Sum.inl ()) := by rfl

@[grind =] lemma armOlsIntercept_apply (Z : ι → Bool) (x : ι → EuclideanSpace ℝ κ)
    (y : ι → ℝ) (z : Bool) :
    armOlsIntercept Z x y z =
      multipleOlsEstimate (armDesign Z x z) (fun j ↦ y j.val) (Sum.inl ()) := by rfl

/-- Slope-adjusted pseudo-outcome $D_{i, z} = y_i - \sum_{k \in \kappa} \hat{\beta}_{z, k}
x_{i, k}$. -/
noncomputable def armSlopeAdjusted (Z : ι → Bool) (x : ι → EuclideanSpace ℝ κ)
    (y : ι → ℝ) (z : Bool) (i : ι) : ℝ :=
  y i - ∑ k : κ, armOlsSlope Z x y z k * x i k

lemma armSlopeAdjusted_def (Z : ι → Bool) (x : ι → EuclideanSpace ℝ κ)
    (y : ι → ℝ) (z : Bool) :
    armSlopeAdjusted Z x y z = fun i ↦ y i - ∑ k : κ, armOlsSlope Z x y z k * x i k := by rfl

@[simp, grind =] lemma armSlopeAdjusted_apply (Z : ι → Bool) (x : ι → EuclideanSpace ℝ κ)
    (y : ι → ℝ) (z : Bool) (i : ι) :
    armSlopeAdjusted Z x y z i = y i - ∑ k : κ, armOlsSlope Z x y z k * x i k := by rfl
end ArmEstimators
end ArmSampleMoments
end TreatmentInteractionDefs
section LinInteractionReparam
variable {ι κ : Type*}
private def interactionToArmTrue (β : Fin 2 ⊕ (κ ⊕ κ) → ℝ) : Unit ⊕ κ → ℝ :=
  Sum.elim (fun _ ↦ β (Sum.inl 0) + β (Sum.inl 1))
    (fun k ↦ β (Sum.inr (Sum.inl k)) + β (Sum.inr (Sum.inr k)))

private def interactionToArmFalse (β : Fin 2 ⊕ (κ ⊕ κ) → ℝ) : Unit ⊕ κ → ℝ :=
  Sum.elim (fun _ ↦ β (Sum.inl 0)) (fun k ↦ β (Sum.inr (Sum.inl k)))

private def interactionOfArms (θ₁ θ₀ : Unit ⊕ κ → ℝ) : Fin 2 ⊕ (κ ⊕ κ) → ℝ :=
  Sum.elim (![θ₀ (Sum.inl ()), θ₁ (Sum.inl ()) - θ₀ (Sum.inl ())])
    (Sum.elim (fun k ↦ θ₀ (Sum.inr k)) (fun k ↦ θ₁ (Sum.inr k) - θ₀ (Sum.inr k)))

private lemma interactionToArmTrue_ofArms (θ₁ θ₀ : Unit ⊕ κ → ℝ) :
    interactionToArmTrue (interactionOfArms θ₁ θ₀) = θ₁ := by
  ext (u | k)
  · cases u; simp [interactionToArmTrue, interactionOfArms]
  · simp [interactionToArmTrue, interactionOfArms]

private lemma interactionToArmFalse_ofArms (θ₁ θ₀ : Unit ⊕ κ → ℝ) :
    interactionToArmFalse (interactionOfArms θ₁ θ₀) = θ₀ := by
  ext (u | k)
  · cases u; simp [interactionToArmFalse, interactionOfArms]
  · simp [interactionToArmFalse, interactionOfArms]

private lemma interactionOfArms_toArms (β : Fin 2 ⊕ (κ ⊕ κ) → ℝ) :
    interactionOfArms (interactionToArmTrue β) (interactionToArmFalse β) = β := by
  ext c; rcases c with (j | (k | k))
  · fin_cases j <;> simp [interactionOfArms, interactionToArmTrue, interactionToArmFalse]
  · simp [interactionOfArms, interactionToArmTrue, interactionToArmFalse]
  · simp [interactionOfArms, interactionToArmTrue, interactionToArmFalse]
section MulVec
variable [Fintype κ]
private lemma interactionDesign_mulVec_of_true (Z : ι → Bool) (x : ι → EuclideanSpace ℝ κ)
    (β : Fin 2 ⊕ (κ ⊕ κ) → ℝ) {i : ι} (hi : Z i = true) :
    (interactionDesign Z x *ᵥ β) i =
      (armDesign Z x true *ᵥ interactionToArmTrue β) ⟨i, hi⟩ := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.isValue,
    Fintype.univ_punit, Finset.sum_singleton, interactionDesign_apply_inl_zero,
    interactionDesign_apply_inl_one, interactionDesign_apply_inr_inl,
    interactionDesign_apply_inr_inr, hi, ↓reduceIte, armDesign_apply_inl, armDesign_apply_inr,
    interactionToArmTrue, Sum.elim_inl, Sum.elim_inr]
  rw [← Finset.sum_add_distrib]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma interactionDesign_mulVec_of_false (Z : ι → Bool) (x : ι → EuclideanSpace ℝ κ)
    (β : Fin 2 ⊕ (κ ⊕ κ) → ℝ) {i : ι} (hi : Z i = false) :
    (interactionDesign Z x *ᵥ β) i =
      (armDesign Z x false *ᵥ interactionToArmFalse β) ⟨i, hi⟩ := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.isValue,
    Fintype.univ_punit, Finset.sum_singleton, interactionDesign_apply_inl_zero,
    interactionDesign_apply_inl_one, interactionDesign_apply_inr_inl,
    interactionDesign_apply_inr_inr, hi, Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero,
    Finset.sum_const_zero, armDesign_apply_inl, armDesign_apply_inr, interactionToArmFalse,
    Sum.elim_inl, Sum.elim_inr]
section Objective
variable [Fintype ι]
private lemma olsObjective_interactionDesign_eq_add (Z : ι → Bool) (x : ι → EuclideanSpace ℝ κ)
    (y : ι → ℝ) (β : Fin 2 ⊕ (κ ⊕ κ) → ℝ) :
    olsObjective (interactionDesign Z x) y β =
      olsObjective (armDesign Z x true) (fun j ↦ y j.val) (interactionToArmTrue β) +
        olsObjective (armDesign Z x false) (fun j ↦ y j.val) (interactionToArmFalse β) := by
  rw [olsObjective_def, sum_univ_eq_sum_armIdx_true_add_false Z, olsObjective_def,
    olsObjective_def]
  congr 1
  · exact Finset.sum_congr rfl fun j _ ↦ by rw [interactionDesign_mulVec_of_true Z x β j.property]
  · exact Finset.sum_congr rfl fun j _ ↦ by rw [interactionDesign_mulVec_of_false Z x β j.property]
end Objective
end MulVec
end LinInteractionReparam
section LinInteractionEquivalence
private lemma olsLeverage_eq_one_sub_residual {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (M : Matrix α β ℝ) (a : α) :
    olsLeverage M a = 1 - multipleOlsResidual M (Pi.single a 1) a := by
  rw [multipleOlsResidual_apply, ← olsHatMatrix_mulVec, Pi.single_eq_same,
    Matrix.mulVec_single_one, Matrix.col_apply, olsLeverage_apply]; ring
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
/-- Block full-column-rank equivalence for `interactionDesign Z x`: the pooled interacted Gram
matrix is invertible if and only if both within-arm Gram matrices are invertible. -/
theorem isUnit_det_gramMatrix_interactionDesign_iff
    (Z : ι → Bool) (x : ι → EuclideanSpace ℝ κ) :
    IsUnit (gramMatrix (interactionDesign Z x)).det ↔
      IsUnit (gramMatrix (armDesign Z x true)).det ∧
        IsUnit (gramMatrix (armDesign Z x false)).det := by
  rw [isUnit_det_gramMatrix_iff_injective, isUnit_det_gramMatrix_iff_injective,
    isUnit_det_gramMatrix_iff_injective]
  refine ⟨fun hinj ↦ ⟨fun θ₁ θ₂ hθ ↦ ?_, fun θ₁ θ₂ hθ ↦ ?_⟩,
    fun ⟨hinj₁, hinj₀⟩ β₁ β₂ hβ ↦ ?_⟩
  · have heq : interactionDesign Z x *ᵥ interactionOfArms θ₁ 0 =
        interactionDesign Z x *ᵥ interactionOfArms θ₂ 0 := by
      ext i; cases hZi : Z i
      · rw [interactionDesign_mulVec_of_false Z x _ hZi,
          interactionDesign_mulVec_of_false Z x _ hZi,
          interactionToArmFalse_ofArms, interactionToArmFalse_ofArms]
      · rw [interactionDesign_mulVec_of_true Z x _ hZi,
          interactionDesign_mulVec_of_true Z x _ hZi,
          interactionToArmTrue_ofArms, interactionToArmTrue_ofArms, hθ]
    rw [← interactionToArmTrue_ofArms θ₁ 0, hinj heq, interactionToArmTrue_ofArms]
  · have heq : interactionDesign Z x *ᵥ interactionOfArms 0 θ₁ =
        interactionDesign Z x *ᵥ interactionOfArms 0 θ₂ := by
      ext i; cases hZi : Z i
      · rw [interactionDesign_mulVec_of_false Z x _ hZi,
          interactionDesign_mulVec_of_false Z x _ hZi,
          interactionToArmFalse_ofArms, interactionToArmFalse_ofArms, hθ]
      · rw [interactionDesign_mulVec_of_true Z x _ hZi,
          interactionDesign_mulVec_of_true Z x _ hZi,
          interactionToArmTrue_ofArms, interactionToArmTrue_ofArms]
    rw [← interactionToArmFalse_ofArms 0 θ₁, hinj heq, interactionToArmFalse_ofArms]
  · have htrue : interactionToArmTrue β₁ = interactionToArmTrue β₂ := hinj₁ (by
      ext ⟨i, hi⟩
      rw [← interactionDesign_mulVec_of_true Z x β₁ hi,
        ← interactionDesign_mulVec_of_true Z x β₂ hi, hβ])
    have hfalse : interactionToArmFalse β₁ = interactionToArmFalse β₂ := hinj₀ (by
      ext ⟨i, hi⟩
      rw [← interactionDesign_mulVec_of_false Z x β₁ hi,
        ← interactionDesign_mulVec_of_false Z x β₂ hi, hβ])
    rw [← interactionOfArms_toArms β₁, htrue, hfalse, interactionOfArms_toArms]

/-- Invertibility of `gramMatrix (armDesign Z x z)` forces arm `z` to be nonempty. -/
theorem olsArmSet_nonempty_of_isUnit_det_armDesign {Z : ι → Bool} {x : ι → EuclideanSpace ℝ κ}
    {z : Bool} (hz : IsUnit (gramMatrix (armDesign Z x z)).det) :
    (olsArmSet Z z).Nonempty := by
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty] at hempty
  have hinj := (isUnit_det_gramMatrix_iff_injective (armDesign Z x z)).mp hz
  have hzero : armDesign Z x z *ᵥ (fun _ ↦ (1 : ℝ)) = armDesign Z x z *ᵥ 0 := by
    ext ⟨i, hi⟩; exfalso
    have hmem : i ∈ olsArmSet Z z := (mem_olsArmSet Z z i).mpr hi
    rw [hempty] at hmem; exact Finset.notMem_empty i hmem
  have h10 := congrFun (hinj hzero) (Sum.inl ())
  norm_num at h10

private lemma multipleOlsEstimate_interactionDesign_eq_ofArms
    {Z : ι → Bool} {x : ι → EuclideanSpace ℝ κ}
    (hX : IsUnit (gramMatrix (interactionDesign Z x)).det) (y : ι → ℝ) :
    multipleOlsEstimate (interactionDesign Z x) y =
      interactionOfArms
        (multipleOlsEstimate (armDesign Z x true) (fun j ↦ y j.val))
        (multipleOlsEstimate (armDesign Z x false) (fun j ↦ y j.val)) := by
  obtain ⟨h₁, h₀⟩ := (isUnit_det_gramMatrix_interactionDesign_iff Z x).mp hX
  symm; rw [← isMinOn_olsObjective_iff_eq_multipleOlsEstimate hX]
  intro β _
  change olsObjective (interactionDesign Z x) y _ ≤ olsObjective (interactionDesign Z x) y β
  rw [olsObjective_interactionDesign_eq_add, olsObjective_interactionDesign_eq_add,
    interactionToArmTrue_ofArms, interactionToArmFalse_ofArms]
  exact add_le_add (olsObjective_multipleOlsEstimate_le h₁ _ _)
    (olsObjective_multipleOlsEstimate_le h₀ _ _)

/-- Baseline intercept coordinate `Sum.inl 0` of `multipleOlsEstimate (interactionDesign Z x) y`. -/
theorem multipleOlsEstimate_interactionDesign_inl_zero
    {Z : ι → Bool} {x : ι → EuclideanSpace ℝ κ}
    (hX : IsUnit (gramMatrix (interactionDesign Z x)).det) (y : ι → ℝ) :
    multipleOlsEstimate (interactionDesign Z x) y (Sum.inl 0) = armOlsIntercept Z x y false := by
  rw [multipleOlsEstimate_interactionDesign_eq_ofArms hX y, armOlsIntercept_def]; rfl

/-- Treatment coordinate `Sum.inl 1` of `multipleOlsEstimate (interactionDesign Z x) y`. -/
theorem multipleOlsEstimate_interactionDesign_inl_one
    {Z : ι → Bool} {x : ι → EuclideanSpace ℝ κ}
    (hX : IsUnit (gramMatrix (interactionDesign Z x)).det) (y : ι → ℝ) :
    multipleOlsEstimate (interactionDesign Z x) y (Sum.inl 1) =
      armOlsIntercept Z x y true - armOlsIntercept Z x y false := by
  rw [multipleOlsEstimate_interactionDesign_eq_ofArms hX y, armOlsIntercept_def,
    armOlsIntercept_def]; rfl

/-- Control-slope coordinate `Sum.inr (Sum.inl k)` of
`multipleOlsEstimate (interactionDesign Z x) y`. -/
theorem multipleOlsEstimate_interactionDesign_inr_inl
    {Z : ι → Bool} {x : ι → EuclideanSpace ℝ κ}
    (hX : IsUnit (gramMatrix (interactionDesign Z x)).det) (y : ι → ℝ) (k : κ) :
    multipleOlsEstimate (interactionDesign Z x) y (Sum.inr (Sum.inl k)) =
      armOlsSlope Z x y false k := by
  rw [multipleOlsEstimate_interactionDesign_eq_ofArms hX y, armOlsSlope_apply]; rfl

/-- Interaction coordinate `Sum.inr (Sum.inr k)` of
`multipleOlsEstimate (interactionDesign Z x) y`. -/
theorem multipleOlsEstimate_interactionDesign_inr_inr
    {Z : ι → Bool} {x : ι → EuclideanSpace ℝ κ}
    (hX : IsUnit (gramMatrix (interactionDesign Z x)).det) (y : ι → ℝ) (k : κ) :
    multipleOlsEstimate (interactionDesign Z x) y (Sum.inr (Sum.inr k)) =
      armOlsSlope Z x y true k - armOlsSlope Z x y false k := by
  rw [multipleOlsEstimate_interactionDesign_eq_ofArms hX y, armOlsSlope_apply, armOlsSlope_apply]
  rfl

/-- Normal-equation formula for the within-arm OLS intercept:
$\hat{\alpha}_z = \bar{y}_z - \sum_{k \in \kappa} \hat{\beta}_{z, k} \bar{x}_{z, k}$. -/
theorem armOlsIntercept_eq {Z : ι → Bool} {x : ι → EuclideanSpace ℝ κ} {z : Bool}
    (hz : IsUnit (gramMatrix (armDesign Z x z)).det) (y : ι → ℝ) :
    armOlsIntercept Z x y z =
      olsArmMean Z y z - ∑ k : κ, armOlsSlope Z x y z k * armMeanX Z x z k := by
  have hne : (olsArmSet Z z).Nonempty := olsArmSet_nonempty_of_isUnit_det_armDesign hz
  have hcard : ((olsArmSet Z z).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hne.card_pos.ne'
  have hnorm := congrFun (gramMatrix_mulVec_multipleOlsEstimate hz (fun j ↦ y j.val)) (Sum.inl ())
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.univ_punit,
    Finset.sum_singleton, gramMatrix_apply, armDesign_apply_inl, armDesign_apply_inr, one_mul,
    Finset.sum_const, Finset.card_univ, card_armIdx, nsmul_eq_mul, mul_one,
    Matrix.transpose_apply, sum_armIdx_eq_sum_olsArmSet] at hnorm
  rw [← armOlsIntercept_def] at hnorm
  have hsum : (∑ k : κ, (∑ j : ArmIdx Z z, x j.val k) *
      multipleOlsEstimate (armDesign Z x z) (fun j ↦ y j.val) (Sum.inr k)) =
      ((olsArmSet Z z).card : ℝ) * ∑ k : κ, armOlsSlope Z x y z k * armMeanX Z x z k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [sum_armIdx_eq_sum_olsArmSet Z z (fun i ↦ x i k), ← armOlsSlope_apply,
      armMeanX_apply, olsArmMean_apply]
    field_simp [hcard]
  rw [hsum] at hnorm; rw [olsArmMean_apply]; field_simp [hcard]; linarith

/-- Lin's regression-adjusted ATE formula for the treatment-indicator coefficient `Sum.inl 1` of
`interactionDesign Z x`. -/
theorem multipleOlsEstimate_interactionDesign_treatment
    {Z : ι → Bool} {x : ι → EuclideanSpace ℝ κ}
    (hX : IsUnit (gramMatrix (interactionDesign Z x)).det) (y : ι → ℝ) :
    multipleOlsEstimate (interactionDesign Z x) y (Sum.inl 1) =
      (olsArmMean Z y true - ∑ k : κ, armOlsSlope Z x y true k * armMeanX Z x true k) -
        (olsArmMean Z y false - ∑ k : κ, armOlsSlope Z x y false k * armMeanX Z x false k) := by
  obtain ⟨h₁, h₀⟩ := (isUnit_det_gramMatrix_interactionDesign_iff Z x).mp hX
  rw [multipleOlsEstimate_interactionDesign_inl_one hX y, armOlsIntercept_eq h₁ y,
    armOlsIntercept_eq h₀ y]

private lemma multipleOlsResidual_interactionDesign_eq_of_eq
    {Z : ι → Bool} {x : ι → EuclideanSpace ℝ κ}
    (hX : IsUnit (gramMatrix (interactionDesign Z x)).det) (y : ι → ℝ)
    {i : ι} {z : Bool} (hZi : Z i = z) :
    multipleOlsResidual (interactionDesign Z x) y i =
      multipleOlsResidual (armDesign Z x z) (fun j ↦ y j.val) ⟨i, hZi⟩ := by
  rw [multipleOlsResidual_apply, multipleOlsResidual_apply,
    multipleOlsEstimate_interactionDesign_eq_ofArms hX y]
  cases z
  · rw [interactionDesign_mulVec_of_false Z x _ hZi, interactionToArmFalse_ofArms]
  · rw [interactionDesign_mulVec_of_true Z x _ hZi, interactionToArmTrue_ofArms]

/-- Observation-wise residual coincidence between `interactionDesign Z x` and `armDesign Z x (Z i)`.
-/
theorem multipleOlsResidual_interactionDesign_eq
    {Z : ι → Bool} {x : ι → EuclideanSpace ℝ κ}
    (hX : IsUnit (gramMatrix (interactionDesign Z x)).det) (y : ι → ℝ) (i : ι) :
    multipleOlsResidual (interactionDesign Z x) y i =
      multipleOlsResidual (armDesign Z x (Z i)) (fun j ↦ y j.val) ⟨i, rfl⟩ :=
  multipleOlsResidual_interactionDesign_eq_of_eq hX y rfl

private lemma olsArmMean_armSlopeAdjusted (Z : ι → Bool) (x : ι → EuclideanSpace ℝ κ)
    (y : ι → ℝ) (z : Bool) :
    olsArmMean Z (armSlopeAdjusted Z x y z) z =
      olsArmMean Z y z - ∑ k : κ, armOlsSlope Z x y z k * armMeanX Z x z k := by
  simp only [olsArmMean_apply, armMeanX_apply, armSlopeAdjusted_apply, Finset.sum_sub_distrib,
    sub_div]
  congr 1; rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [← Finset.mul_sum, mul_div_assoc]

/-- For every `i ∈ olsArmSet Z z`, the interacted residual equals $D_{i, z} - \bar{D}_z$. -/
theorem multipleOlsResidual_interactionDesign_eq_armSlopeAdjusted_sub_mean
    {Z : ι → Bool} {x : ι → EuclideanSpace ℝ κ}
    (hX : IsUnit (gramMatrix (interactionDesign Z x)).det) (y : ι → ℝ)
    {z : Bool} {i : ι} (hi : i ∈ olsArmSet Z z) :
    multipleOlsResidual (interactionDesign Z x) y i =
      armSlopeAdjusted Z x y z i - olsArmMean Z (armSlopeAdjusted Z x y z) z := by
  have hZi : Z i = z := (mem_olsArmSet Z z i).mp hi
  obtain ⟨h₁, h₀⟩ := (isUnit_det_gramMatrix_interactionDesign_iff Z x).mp hX
  have hz : IsUnit (gramMatrix (armDesign Z x z)).det := by cases z <;> assumption
  rw [multipleOlsResidual_interactionDesign_eq_of_eq hX y hZi, multipleOlsResidual_apply,
    olsArmMean_armSlopeAdjusted, ← armOlsIntercept_eq hz y]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.univ_punit,
    Finset.sum_singleton, armDesign_apply_inl, armDesign_apply_inr, one_mul,
    armSlopeAdjusted_apply, armOlsIntercept_def, armOlsSlope_apply]
  have hcomm : (∑ k : κ, x i k * multipleOlsEstimate (armDesign Z x z) (fun j ↦ y j.val)
      (Sum.inr k)) = ∑ k : κ,
      multipleOlsEstimate (armDesign Z x z) (fun j ↦ y j.val) (Sum.inr k) * x i k :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  linarith

/-- Within-arm residual sum-of-squares identity on `olsArmSet Z z`. -/
theorem sum_sq_multipleOlsResidual_interactionDesign_olsArmSet
    {Z : ι → Bool} {x : ι → EuclideanSpace ℝ κ}
    (hX : IsUnit (gramMatrix (interactionDesign Z x)).det) (y : ι → ℝ) (z : Bool) :
    (∑ i ∈ olsArmSet Z z, multipleOlsResidual (interactionDesign Z x) y i ^ 2) =
      ∑ i ∈ olsArmSet Z z,
        (armSlopeAdjusted Z x y z i - olsArmMean Z (armSlopeAdjusted Z x y z) z) ^ 2 :=
  Finset.sum_congr rfl fun _ hi ↦ by
    rw [multipleOlsResidual_interactionDesign_eq_armSlopeAdjusted_sub_mean hX y hi]

/-- Observation leverage in `interactionDesign Z x` equals within-arm leverage in `armDesign`. -/
theorem olsLeverage_interactionDesign_eq
    {Z : ι → Bool} {x : ι → EuclideanSpace ℝ κ}
    (hX : IsUnit (gramMatrix (interactionDesign Z x)).det) (i : ι) :
    olsLeverage (interactionDesign Z x) i =
      olsLeverage (armDesign Z x (Z i)) ⟨i, rfl⟩ := by
  classical
  rw [olsLeverage_eq_one_sub_residual (interactionDesign Z x) i,
    olsLeverage_eq_one_sub_residual (armDesign Z x (Z i)) ⟨i, rfl⟩,
    multipleOlsResidual_interactionDesign_eq hX (Pi.single i 1) i]
  congr 2; ext ⟨j, hj⟩
  by_cases hij : j = i
  · subst hij; simp
  · have hne : (⟨j, hj⟩ : ArmIdx Z (Z i)) ≠ ⟨i, rfl⟩ := fun h ↦ hij (congrArg Subtype.val h)
    simp [hij, hne]
end LinInteractionEquivalence

/-! ### Part 4: Within-Arm Sample Covariance Slope and Pythagorean Variance Identities -/
section ArmSampleCovarianceHelpers
variable {ι κ : Type*}
private def armCovariateMatrix (Z : ι → Bool) (x : ι → EuclideanSpace ℝ κ) (z : Bool) :
    Matrix (ArmIdx Z z) κ ℝ := Matrix.of fun j k ↦ x j.val k

private lemma armDesign_eq_fromCols (Z : ι → Bool) (x : ι → EuclideanSpace ℝ κ) (z : Bool) :
    armDesign Z x z =
      Matrix.fromCols (singleCol fun _ : ArmIdx Z z ↦ (1 : ℝ)) (armCovariateMatrix Z x z) := by
  ext j (u | k) <;> simp [armCovariateMatrix]
section FiniteObs
variable [Fintype ι]
private lemma multipleOlsResidual_singleCol_one_armIdx {Z : ι → Bool} {z : Bool}
    (f : ι → ℝ) (j : ArmIdx Z z) :
    multipleOlsResidual (singleCol fun _ : ArmIdx Z z ↦ (1 : ℝ)) (fun r ↦ f r.val) j =
      f j.val - olsArmMean Z f z := by
  rw [multipleOlsResidual_apply, singleCol_mulVec, Pi.smul_apply, smul_eq_mul, mul_one]; congr 1
  rw [multipleOlsEstimate_apply, Matrix.mulVec, dotProduct, Fintype.univ_punit,
    Finset.sum_singleton, Matrix.inv_def, Matrix.det_unique, Matrix.adjugate_subsingleton]
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Ring.inverse_eq_inv',
    gramMatrix_apply, singleCol_apply, Finset.sum_const, Finset.card_univ, card_armIdx,
    nsmul_eq_mul, Matrix.mulVec, dotProduct, Matrix.transpose_apply, one_mul,
    sum_armIdx_eq_sum_olsArmSet, olsArmMean_apply, div_eq_inv_mul]

private lemma residualizeMatrix_armCovariateMatrix_apply (Z : ι → Bool)
    (x : ι → EuclideanSpace ℝ κ) (z : Bool) (j : ArmIdx Z z) (k : κ) :
    residualizeMatrix (singleCol fun _ : ArmIdx Z z ↦ (1 : ℝ))
        (armCovariateMatrix Z x z) j k = x j.val k - armMeanX Z x z k := by
  rw [residualizeMatrix_apply]
  exact multipleOlsResidual_singleCol_one_armIdx (fun i ↦ x i k) j

private lemma gramMatrix_residualizeMatrix_armCovariateMatrix {Z : ι → Bool} {z : Bool}
    (hcard2 : 2 ≤ (olsArmSet Z z).card) (x : ι → EuclideanSpace ℝ κ) :
    gramMatrix (residualizeMatrix (singleCol fun _ : ArmIdx Z z ↦ (1 : ℝ))
      (armCovariateMatrix Z x z)) =
      (((olsArmSet Z z).card : ℝ) - 1) • armCovariateCov Z x z := by
  have hm1 : (((olsArmSet Z z).card : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ ((olsArmSet Z z).card : ℝ) := by exact_mod_cast hcard2
    linarith
  ext a b
  rw [gramMatrix_apply, Matrix.smul_apply, smul_eq_mul, armCovariateCov_apply,
    mul_div_cancel₀ _ hm1]
  simp_rw [residualizeMatrix_armCovariateMatrix_apply Z x z]
  exact sum_armIdx_eq_sum_olsArmSet Z z (fun i ↦ (x i a - armMeanX Z x z a) *
    (x i b - armMeanX Z x z b))
end FiniteObs
end ArmSampleCovarianceHelpers
section ArmSampleCovarianceIdentities
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
private lemma matrix_inv_smul_real {m : Type*} [Fintype m] [DecidableEq m]
    {c : ℝ} (hc : c ≠ 0) {A : Matrix m m ℝ} (hA : IsUnit A.det) :
    (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  refine Matrix.inv_eq_left_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul,
    Matrix.nonsing_inv_mul _ hA]

/-- When `2 ≤ (olsArmSet Z z).card`, `gramMatrix (armDesign Z x z)` is invertible if and only if
`armCovariateCov Z x z` is invertible. -/
theorem isUnit_det_gramMatrix_armDesign_iff_cov {Z : ι → Bool} {z : Bool}
    (hcard2 : 2 ≤ (olsArmSet Z z).card) (x : ι → EuclideanSpace ℝ κ) :
    IsUnit (gramMatrix (armDesign Z x z)).det ↔ IsUnit (armCovariateCov Z x z).det := by
  have hpos : (0 : ℝ) < ((olsArmSet Z z).card : ℝ) := by
    have : (2 : ℝ) ≤ ((olsArmSet Z z).card : ℝ) := by exact_mod_cast hcard2
    linarith
  have hm1_pos : (0 : ℝ) < ((olsArmSet Z z).card : ℝ) - 1 := by
    have : (2 : ℝ) ≤ ((olsArmSet Z z).card : ℝ) := by exact_mod_cast hcard2
    linarith
  have h1_unit : IsUnit (gramMatrix (singleCol fun _ : ArmIdx Z z ↦ (1 : ℝ))).det := by
    rw [Matrix.det_unique, gramMatrix_apply]
    simp only [singleCol_apply, mul_one, Finset.sum_const, Finset.card_univ, card_armIdx,
      nsmul_eq_mul, isUnit_iff_ne_zero]
    exact hpos.ne'
  rw [armDesign_eq_fromCols, isUnit_det_gramMatrix_fromCols_iff,
    gramMatrix_residualizeMatrix_armCovariateMatrix hcard2 x, Matrix.det_smul, IsUnit.mul_iff]
  have hc_unit : IsUnit ((((olsArmSet Z z).card : ℝ) - 1) ^ Fintype.card κ) :=
    isUnit_iff_ne_zero.mpr (pow_ne_zero _ hm1_pos.ne')
  exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨h1_unit, hc_unit, h⟩⟩

/-- Invertibility of `armCovariateCov Z x z` with `2 ≤ (olsArmSet Z z).card` implies
invertibility of `gramMatrix (armDesign Z x z)`. -/
theorem isUnit_det_gramMatrix_armDesign_of_cov {Z : ι → Bool} {x : ι → EuclideanSpace ℝ κ}
    {z : Bool} (hcard2 : 2 ≤ (olsArmSet Z z).card) (hS : IsUnit (armCovariateCov Z x z).det) :
    IsUnit (gramMatrix (armDesign Z x z)).det :=
  (isUnit_det_gramMatrix_armDesign_iff_cov hcard2 x).mpr hS

/-- Exact sample-covariance representation of the within-arm OLS slope vector:
$\hat{\beta}_z = S_{xx, z}^{-1} S_{y(z), x}$. -/
theorem armOlsSlope_eq_cov_inv_mulVec {Z : ι → Bool} {x : ι → EuclideanSpace ℝ κ} {z : Bool}
    (hcard2 : 2 ≤ (olsArmSet Z z).card) (hS : IsUnit (armCovariateCov Z x z).det) (y : ι → ℝ) :
    armOlsSlope Z x y z = (armCovariateCov Z x z)⁻¹ *ᵥ armCrossCov Z x y z := by
  have hm1 : (((olsArmSet Z z).card : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ ((olsArmSet Z z).card : ℝ) := by exact_mod_cast hcard2
    linarith
  set A := singleCol fun _ : ArmIdx Z z ↦ (1 : ℝ)
  set B := armCovariateMatrix Z x z
  have hXZ : IsUnit (gramMatrix (Matrix.fromCols A B)).det := by
    rw [← armDesign_eq_fromCols]; exact isUnit_det_gramMatrix_armDesign_of_cov hcard2 hS
  ext k
  rw [armOlsSlope_apply, armDesign_eq_fromCols, multipleOlsEstimate_fromCols_inr_residual hXZ _ k,
    multipleOlsEstimate_apply, gramMatrix_residualizeMatrix_armCovariateMatrix hcard2 x,
    matrix_inv_smul_real hm1 hS, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
  have hrhs : ((residualizeMatrix A B)ᵀ *ᵥ
      multipleOlsResidual A (fun j : ArmIdx Z z ↦ y j.val)) =
      (((olsArmSet Z z).card : ℝ) - 1) • armCrossCov Z x y z := by
    ext l
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.smul_apply, smul_eq_mul,
      armCrossCov_apply, mul_div_cancel₀ _ hm1, B, A]
    simp_rw [residualizeMatrix_armCovariateMatrix_apply Z x z,
      multipleOlsResidual_singleCol_one_armIdx y]
    rw [sum_armIdx_eq_sum_olsArmSet Z z
      (fun i ↦ (x i l - armMeanX Z x z l) * (y i - olsArmMean Z y z))]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hrhs, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hm1,
    one_mul]

private lemma sum_sq_armSlopeAdjusted_eq_rss {Z : ι → Bool} {x : ι → EuclideanSpace ℝ κ}
    {z : Bool} (hz : IsUnit (gramMatrix (armDesign Z x z)).det) (y : ι → ℝ) :
    (∑ i ∈ olsArmSet Z z,
        (armSlopeAdjusted Z x y z i - olsArmMean Z (armSlopeAdjusted Z x y z) z) ^ 2) =
      multipleOlsRSS (armDesign Z x z) (fun j ↦ y j.val) := by
  rw [multipleOlsRSS_def, ← sum_armIdx_eq_sum_olsArmSet Z z (fun i ↦
    (armSlopeAdjusted Z x y z i - olsArmMean Z (armSlopeAdjusted Z x y z) z) ^ 2)]
  refine Finset.sum_congr rfl fun ⟨i, _⟩ _ ↦ ?_
  rw [multipleOlsResidual_apply, olsArmMean_armSlopeAdjusted, ← armOlsIntercept_eq hz y]
  congr 1
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.univ_punit,
    Finset.sum_singleton, armDesign_apply_inl, armDesign_apply_inr, one_mul,
    armSlopeAdjusted_apply, armOlsIntercept_def, armOlsSlope_apply]
  have hcomm : (∑ k : κ, x i k * multipleOlsEstimate (armDesign Z x z) (fun j ↦ y j.val)
      (Sum.inr k)) = ∑ k : κ,
      multipleOlsEstimate (armDesign Z x z) (fun j ↦ y j.val) (Sum.inr k) * x i k :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  linarith

/-- Exact within-arm residual sum-of-squares decomposition in terms of sample variance and
cross-covariance. -/
theorem sum_sq_armSlopeAdjusted_eq {Z : ι → Bool} {x : ι → EuclideanSpace ℝ κ} {z : Bool}
    (hcard2 : 2 ≤ (olsArmSet Z z).card) (hS : IsUnit (armCovariateCov Z x z).det) (y : ι → ℝ) :
    (∑ i ∈ olsArmSet Z z,
        (armSlopeAdjusted Z x y z i - olsArmMean Z (armSlopeAdjusted Z x y z) z) ^ 2) =
      (((olsArmSet Z z).card : ℝ) - 1) *
        (armOutcomeVar Z y z -
          armCrossCov Z x y z ⬝ᵥ ((armCovariateCov Z x z)⁻¹ *ᵥ armCrossCov Z x y z)) := by
  have hz : IsUnit (gramMatrix (armDesign Z x z)).det :=
    isUnit_det_gramMatrix_armDesign_of_cov hcard2 hS
  have hm1 : (((olsArmSet Z z).card : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ ((olsArmSet Z z).card : ℝ) := by exact_mod_cast hcard2
    linarith
  set A := singleCol fun _ : ArmIdx Z z ↦ (1 : ℝ)
  set B := armCovariateMatrix Z x z
  have hXZ : IsUnit (gramMatrix (Matrix.fromCols A B)).det := by rwa [← armDesign_eq_fromCols]
  have hpyth := multipleOlsRSS_eq_fromCols_add_fitted hXZ (fun j : ArmIdx Z z ↦ y j.val)
  rw [← armDesign_eq_fromCols, ← sum_sq_armSlopeAdjusted_eq_rss hz y] at hpyth
  have hlhs : multipleOlsRSS A (fun j : ArmIdx Z z ↦ y j.val) =
      (((olsArmSet Z z).card : ℝ) - 1) * armOutcomeVar Z y z := by
    rw [multipleOlsRSS_def, armOutcomeVar_apply, mul_div_cancel₀ _ hm1]
    dsimp only [A]; simp_rw [multipleOlsResidual_singleCol_one_armIdx y]
    exact sum_armIdx_eq_sum_olsArmSet Z z (fun i ↦ (y i - olsArmMean Z y z) ^ 2)
  have hest_eq : multipleOlsEstimate (residualizeMatrix A B)
      (multipleOlsResidual A (fun j : ArmIdx Z z ↦ y j.val)) = armOlsSlope Z x y z := by
    ext k
    rw [armOlsSlope_apply, armDesign_eq_fromCols, multipleOlsEstimate_fromCols_inr_residual hXZ]
  have hfit : (∑ j : ArmIdx Z z,
      (residualizeMatrix A B *ᵥ
        multipleOlsEstimate (residualizeMatrix A B)
          (multipleOlsResidual A (fun r : ArmIdx Z z ↦ y r.val))) j ^ 2) =
      (((olsArmSet Z z).card : ℝ) - 1) *
        (armCrossCov Z x y z ⬝ᵥ ((armCovariateCov Z x z)⁻¹ *ᵥ armCrossCov Z x y z)) := by
    rw [hest_eq, ← dotProduct_gramMatrix_mulVec,
      gramMatrix_residualizeMatrix_armCovariateMatrix hcard2 x,
      armOlsSlope_eq_cov_inv_mulVec hcard2 hS y, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    congr 1
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hS, Matrix.one_mulVec, dotProduct_comm]
  rw [hlhs, hfit] at hpyth; linarith

/-- Within-arm Pythagorean variance reduction inequality. -/
theorem sum_sq_armSlopeAdjusted_le {Z : ι → Bool} {x : ι → EuclideanSpace ℝ κ} {z : Bool}
    (hz : IsUnit (gramMatrix (armDesign Z x z)).det) (y : ι → ℝ) :
    (∑ i ∈ olsArmSet Z z,
        (armSlopeAdjusted Z x y z i - olsArmMean Z (armSlopeAdjusted Z x y z) z) ^ 2) ≤
      ∑ i ∈ olsArmSet Z z, (y i - olsArmMean Z y z) ^ 2 := by
  set A := singleCol fun _ : ArmIdx Z z ↦ (1 : ℝ)
  set B := armCovariateMatrix Z x z
  have hXZ : IsUnit (gramMatrix (Matrix.fromCols A B)).det := by rwa [← armDesign_eq_fromCols]
  rw [sum_sq_armSlopeAdjusted_eq_rss hz y, armDesign_eq_fromCols]
  refine (multipleOlsRSS_fromCols_le hXZ (fun j : ArmIdx Z z ↦ y j.val)).trans_eq ?_
  rw [multipleOlsRSS_def]; dsimp only [A]; simp_rw [multipleOlsResidual_singleCol_one_armIdx y]
  exact sum_armIdx_eq_sum_olsArmSet Z z (fun i ↦ (y i - olsArmMean Z y z) ^ 2)

/-- Within-arm projection variance inequality:
$S_{y(z), x}^{\mathsf{T}} S_{xx, z}^{-1} S_{y(z), x} \le S_{y(z)}^2$. -/
theorem armCrossCov_dotProduct_cov_inv_le {Z : ι → Bool} {x : ι → EuclideanSpace ℝ κ} {z : Bool}
    (hcard2 : 2 ≤ (olsArmSet Z z).card) (hS : IsUnit (armCovariateCov Z x z).det) (y : ι → ℝ) :
    armCrossCov Z x y z ⬝ᵥ ((armCovariateCov Z x z)⁻¹ *ᵥ armCrossCov Z x y z) ≤
      armOutcomeVar Z y z := by
  have hm1_pos : (0 : ℝ) < ((olsArmSet Z z).card : ℝ) - 1 := by
    have : (2 : ℝ) ≤ ((olsArmSet Z z).card : ℝ) := by exact_mod_cast hcard2
    linarith
  have hss_nonneg : 0 ≤ ∑ i ∈ olsArmSet Z z,
      (armSlopeAdjusted Z x y z i - olsArmMean Z (armSlopeAdjusted Z x y z) z) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [sum_sq_armSlopeAdjusted_eq hcard2 hS y] at hss_nonneg
  linarith [nonneg_of_mul_nonneg_right hss_nonneg hm1_pos]
end ArmSampleCovarianceIdentities

/-! ### Part 5: Binary-Treatment `2 × 2` Sandwich Block and Resolvent Perturbation -/
section BlockSandwichAndResolvent
/-- Sample-normalized $2 \times 2$ intercept-and-treatment Gram block $G_{11}(n_1, n_0)$. -/
noncomputable def treatmentGramBlock (n₁ n₀ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun r c ↦ (![![1, n₁ / (n₁ + n₀)], ![n₁ / (n₁ + n₀), n₁ / (n₁ + n₀)]]) r c

lemma treatmentGramBlock_def (n₁ n₀ : ℝ) :
    treatmentGramBlock n₁ n₀ = Matrix.of fun r c ↦
      (![![1, n₁ / (n₁ + n₀)], ![n₁ / (n₁ + n₀), n₁ / (n₁ + n₀)]]) r c := by rfl

/-- Sample-normalized $2 \times 2$ intercept-and-treatment meat block $H_{11}(n, s_{\mathrm{tot}},
s_1)$. -/
noncomputable def treatmentMeatBlock (n sTotal sTreated : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun r c ↦ n⁻¹ ^ 2 * (![![sTotal, sTreated], ![sTreated, sTreated]]) r c

lemma treatmentMeatBlock_def (n sTotal sTreated : ℝ) :
    treatmentMeatBlock n sTotal sTreated = Matrix.of fun r c ↦
      n⁻¹ ^ 2 * (![![sTotal, sTreated], ![sTreated, sTreated]]) r c := by rfl

/-- Invertibility of `treatmentGramBlock n₁ n₀` for `0 < n₁` and `0 < n₀`. -/
theorem isUnit_det_treatmentGramBlock {n₁ n₀ : ℝ} (hn₁ : 0 < n₁) (hn₀ : 0 < n₀) :
    IsUnit (treatmentGramBlock n₁ n₀).det := by
  have hn : n₁ + n₀ ≠ 0 := by linarith
  rw [Matrix.det_fin_two, treatmentGramBlock_def]
  simp only [Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    isUnit_iff_ne_zero]
  have hdet : 1 * (n₁ / (n₁ + n₀)) - n₁ / (n₁ + n₀) * (n₁ / (n₁ + n₀)) =
      n₁ * n₀ / (n₁ + n₀) ^ 2 := by field_simp [hn]; ring
  rw [hdet]; positivity

/-- Closed-form `(1, 1)` entry of `G₁₁⁻¹ * H₁₁ * G₁₁⁻¹` for `n₁, n₀ > 0`. -/
theorem treatmentGramBlock_inv_mul_meatBlock_apply_one
    {n₁ n₀ : ℝ} (hn₁ : 0 < n₁) (hn₀ : 0 < n₀) (s₁ s₀ : ℝ) :
    ((treatmentGramBlock n₁ n₀)⁻¹ * treatmentMeatBlock (n₁ + n₀) (s₁ + s₀) s₁ *
      (treatmentGramBlock n₁ n₀)⁻¹) 1 1 = s₁ / n₁ ^ 2 + s₀ / n₀ ^ 2 := by
  have hn : n₁ + n₀ ≠ 0 := by linarith
  have hdet_eq : (treatmentGramBlock n₁ n₀).det = n₁ * n₀ / (n₁ + n₀) ^ 2 := by
    rw [Matrix.det_fin_two, treatmentGramBlock_def]
    simp only [Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hn]; ring
  rw [Matrix.inv_def, Matrix.adjugate_fin_two, hdet_eq, Ring.inverse_eq_inv']
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.smul_apply, smul_eq_mul,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', treatmentGramBlock_def, treatmentMeatBlock_def]
  field_simp [hn₁.ne', hn₀.ne', hn]; ring

/-- Sample-indexed Neyman `(1, 1)` sandwich identity on binary arms `Z : ι → Bool`. -/
theorem treatmentSandwichBlock_apply_one {ι : Type*} [Fintype ι]
    {Z : ι → Bool} (htrue : (olsArmSet Z true).Nonempty) (hfalse : (olsArmSet Z false).Nonempty)
    (u : ι → ℝ) :
    let n₁ : ℝ := ((olsArmSet Z true).card : ℝ)
    let n₀ : ℝ := ((olsArmSet Z false).card : ℝ)
    let n : ℝ := (Fintype.card ι : ℝ)
    let G₁₁ := treatmentGramBlock n₁ n₀
    let H₁₁ := treatmentMeatBlock n (∑ i : ι, u i ^ 2)
      (∑ i : ι, (if Z i then (1 : ℝ) else 0) * u i ^ 2)
    (G₁₁⁻¹ * H₁₁ * G₁₁⁻¹) 1 1 =
      (∑ i ∈ olsArmSet Z true, u i ^ 2) / n₁ ^ 2 +
        (∑ i ∈ olsArmSet Z false, u i ^ 2) / n₀ ^ 2 := by
  intro n₁ n₀ n G₁₁ H₁₁
  have hn₁ : 0 < n₁ := Nat.cast_pos.mpr htrue.card_pos
  have hn₀ : 0 < n₀ := Nat.cast_pos.mpr hfalse.card_pos
  have hn_eq : n = n₁ + n₀ := by
    dsimp [n, n₁, n₀]; exact_mod_cast (card_olsArmSet_true_add_false Z).symm
  have htot : (∑ i : ι, u i ^ 2) =
      (∑ i ∈ olsArmSet Z true, u i ^ 2) + (∑ i ∈ olsArmSet Z false, u i ^ 2) := by
    rw [sum_univ_eq_sum_armIdx_true_add_false Z (fun i ↦ u i ^ 2),
      sum_armIdx_eq_sum_olsArmSet Z true (fun i ↦ u i ^ 2),
      sum_armIdx_eq_sum_olsArmSet Z false (fun i ↦ u i ^ 2)]
  have htr : (∑ i : ι, (if Z i then (1 : ℝ) else 0) * u i ^ 2) =
      ∑ i ∈ olsArmSet Z true, u i ^ 2 := by
    rw [sum_univ_eq_sum_armIdx_true_add_false Z]
    have h₁ : (∑ j : ArmIdx Z true, (if Z j.val then (1 : ℝ) else 0) * u j.val ^ 2) =
        ∑ i ∈ olsArmSet Z true, u i ^ 2 := by
      rw [← sum_armIdx_eq_sum_olsArmSet Z true (fun i ↦ u i ^ 2)]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [j.property]
    have h₀ : (∑ j : ArmIdx Z false, (if Z j.val then (1 : ℝ) else 0) * u j.val ^ 2) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp [j.property]
    rw [h₁, h₀, add_zero]
  dsimp [G₁₁, H₁₁]; rw [hn_eq, htot, htr]
  exact treatmentGramBlock_inv_mul_meatBlock_apply_one hn₁ hn₀ _ _

/-- Nonsingular matrix resolvent difference identity: `A⁻¹ - B⁻¹ = A⁻¹ * (B - A) * B⁻¹`. -/
theorem nonsing_inv_sub_nonsing_inv {κ R : Type*} [Fintype κ] [DecidableEq κ] [CommRing R]
    {A B : Matrix κ κ R} (hA : IsUnit A.det) (hB : IsUnit B.det) :
    A⁻¹ - B⁻¹ = A⁻¹ * (B - A) * B⁻¹ := by
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.nonsing_inv_mul _ hA, Matrix.one_mul,
    Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hB, Matrix.mul_one]

/-- Exact three-term symmetric sandwich perturbation identity. -/
theorem inv_sandwich_sub_inv_sandwich {κ R : Type*} [Fintype κ] [DecidableEq κ] [CommRing R]
    (G Gd H : Matrix κ κ R) :
    G⁻¹ * H * G⁻¹ - Gd⁻¹ * H * Gd⁻¹ =
      (G⁻¹ - Gd⁻¹) * H * Gd⁻¹ + Gd⁻¹ * H * (G⁻¹ - Gd⁻¹) +
        (G⁻¹ - Gd⁻¹) * H * (G⁻¹ - Gd⁻¹) := by
  have hexp : G⁻¹ = Gd⁻¹ + (G⁻¹ - Gd⁻¹) := (add_sub_cancel Gd⁻¹ G⁻¹).symm
  conv_lhs => arg 1; rw [hexp]
  simp only [Matrix.add_mul, Matrix.mul_add, add_sub_cancel_left, add_assoc]

/-- Exact three-term perturbation expansion comparing `hcCovMatrix m X y` against any reference
bread inverse `Gd⁻¹`. -/
theorem hcCovMatrix_sub_sandwich {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (m : ℕ) (X : Matrix ι κ ℝ) (y : ι → ℝ) (Gd : Matrix κ κ ℝ) :
    hcCovMatrix m X y - Gd⁻¹ * hcMeatMatrix m X y y * Gd⁻¹ =
      ((gramMatrix X)⁻¹ - Gd⁻¹) * hcMeatMatrix m X y y * Gd⁻¹ +
        Gd⁻¹ * hcMeatMatrix m X y y * ((gramMatrix X)⁻¹ - Gd⁻¹) +
        ((gramMatrix X)⁻¹ - Gd⁻¹) * hcMeatMatrix m X y y * ((gramMatrix X)⁻¹ - Gd⁻¹) := by
  rw [hcCovMatrix_def, hcCrossCovMatrix_def]
  exact inv_sandwich_sub_inv_sandwich (gramMatrix X) Gd (hcMeatMatrix m X y y)
end BlockSandwichAndResolvent

/-! ### Part 6: Concrete Non-Degenerate Two-Arm Interaction Witness -/
section ConcreteWitness
/-- Non-degenerate `Fin 6` two-arm covariate-adjusted interaction witness (`3` treated units and
`3` control units with `1` covariate) jointly inhabiting full-rank `interactionDesign`, strictly
interior leverages `olsLeverage < 1`, invertible within-arm sample covariances with `2 ≤ n_z`,
strict separation `0 < HC0 < HC2 < HC3` on the treatment variance coordinate `Sum.inl 1`, and exact
agreement with Lin's covariate-adjusted ATE formula. -/
theorem robustVariance_fin_six_interaction_witness :
    let Z : Fin 6 → Bool := ![true, true, true, false, false, false]
    let x : Fin 6 → EuclideanSpace ℝ (Fin 1) := fun i ↦
      WithLp.toLp 2 (fun _ : Fin 1 ↦ ![(-1 : ℝ), 0, 1, -1, 0, 1] i)
    let y : Fin 6 → ℝ := ![2, 5, 2, 1, 2, 1]
    let X := interactionDesign Z x
    IsUnit (gramMatrix X).det ∧
      (∀ z : Bool, 2 ≤ (olsArmSet Z z).card ∧ IsUnit (armCovariateCov Z x z).det) ∧
      (∀ i : Fin 6, olsLeverage X i < 1) ∧
      multipleOlsEstimate X y (Sum.inl 1) = 5 / 3 ∧
      0 < hcCovMatrix 0 X y (Sum.inl 1) (Sum.inl 1) ∧
      hcCovMatrix 0 X y (Sum.inl 1) (Sum.inl 1) <
        hcCovMatrix 1 X y (Sum.inl 1) (Sum.inl 1) ∧
      hcCovMatrix 1 X y (Sum.inl 1) (Sum.inl 1) <
        hcCovMatrix 2 X y (Sum.inl 1) (Sum.inl 1) := by
  intro Z x y X
  have hset_true : olsArmSet Z true = {0, 1, 2} := by decide
  have hset_false : olsArmSet Z false = {3, 4, 5} := by decide
  have hcard_true : (olsArmSet Z true).card = 3 := by rw [hset_true]; decide
  have hcard_false : (olsArmSet Z false).card = 3 := by rw [hset_false]; decide
  have hcard2 : ∀ z : Bool, 2 ≤ (olsArmSet Z z).card := fun z ↦ by
    cases z <;> simp [hcard_true, hcard_false]
  have hmeanX : ∀ z : Bool, armMeanX Z x z 0 = 0 := fun z ↦ by
    cases z
    · rw [armMeanX_apply, olsArmMean_apply, hset_false]; norm_num [x]
    · rw [armMeanX_apply, olsArmMean_apply, hset_true]; norm_num [x]
  have hcov_eq : ∀ z : Bool, armCovariateCov Z x z 0 0 = 1 := fun z ↦ by
    cases z
    · rw [armCovariateCov_apply, hmeanX false, hset_false]; norm_num [x]
    · rw [armCovariateCov_apply, hmeanX true, hset_true]; norm_num [x]
  have hcov_unit : ∀ z : Bool, IsUnit (armCovariateCov Z x z).det := fun z ↦ by
    rw [Matrix.det_unique, Fin.default_eq_zero, hcov_eq z]; exact isUnit_one
  have hX_unit : IsUnit (gramMatrix X).det := by
    rw [isUnit_det_gramMatrix_interactionDesign_iff]
    exact ⟨isUnit_det_gramMatrix_armDesign_of_cov (hcard2 true) (hcov_unit true),
      isUnit_det_gramMatrix_armDesign_of_cov (hcard2 false) (hcov_unit false)⟩
  let Ginv : Matrix (Fin 2 ⊕ (Fin 1 ⊕ Fin 1)) (Fin 2 ⊕ (Fin 1 ⊕ Fin 1)) ℝ :=
    Matrix.fromBlocks (Matrix.of fun r c ↦ (![![1 / 3, -(1 / 3)], ![-(1 / 3), 2 / 3]]) r c) 0 0
      (Matrix.fromBlocks (Matrix.of fun _ _ ↦ 1 / 2) (Matrix.of fun _ _ ↦ -(1 / 2))
        (Matrix.of fun _ _ ↦ -(1 / 2)) (Matrix.of fun _ _ ↦ 1))
  have hGinv : (gramMatrix X)⁻¹ = Ginv := by
    refine Matrix.inv_eq_left_inv ?_
    ext r c; rcases r with (r | (r | r)) <;> rcases c with (c | (c | c)) <;>
      fin_cases r <;> fin_cases c <;>
      simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_one,
        Fin.isValue, Ginv, X, gramMatrix_apply, Fin.sum_univ_six, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.of_apply, Matrix.zero_apply, Matrix.one_apply, interactionDesign_apply_inl_zero,
        interactionDesign_apply_inl_one, interactionDesign_apply_inr_inl,
        interactionDesign_apply_inr_inr, Z, x] <;> norm_num
  have hlev_eq : olsLeverage X = ![5 / 6, 1 / 3, 5 / 6, 5 / 6, 1 / 3, 5 / 6] := by
    ext i; rw [olsLeverage_eq_quadForm, hGinv]; fin_cases i <;>
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fin.sum_univ_two,
        Fin.sum_univ_one, Fin.isValue, Ginv, X, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.of_apply, Matrix.zero_apply, interactionDesign_apply_inl_zero,
        interactionDesign_apply_inl_one, interactionDesign_apply_inr_inl,
        interactionDesign_apply_inr_inr, Z, x] <;> norm_num
  have hlev_lt : ∀ i : Fin 6, olsLeverage X i < 1 := fun i ↦ by
    rw [hlev_eq]; fin_cases i <;> norm_num
  have hest_eq : multipleOlsEstimate X y =
      Sum.elim ![4 / 3, 5 / 3] (Sum.elim ![0] ![0]) := by
    ext c; rw [multipleOlsEstimate_apply, hGinv]; rcases c with (c | (c | c)) <;> fin_cases c <;>
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
        Fin.sum_univ_one, Fin.isValue, Matrix.transpose_apply, Fin.sum_univ_six, Ginv, X, y,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Matrix.zero_apply,
        interactionDesign_apply_inl_zero, interactionDesign_apply_inl_one,
        interactionDesign_apply_inr_inl, interactionDesign_apply_inr_inr, Z, x] <;> norm_num
  have hate : multipleOlsEstimate X y (Sum.inl 1) = 5 / 3 := by rw [hest_eq]; norm_num
  have hres_eq : multipleOlsResidual X y = ![-1, 2, -1, -(1 / 3), 2 / 3, -(1 / 3)] := by
    ext i; rw [multipleOlsResidual_apply, hest_eq]; fin_cases i <;>
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
        Fin.sum_univ_one, Fin.isValue, X, y, interactionDesign_apply_inl_zero,
        interactionDesign_apply_inl_one, interactionDesign_apply_inr_inl,
        interactionDesign_apply_inr_inr, Z, x] <;> norm_num
  have hproj_eq : ∀ i : Fin 6,
      X i ⬝ᵥ ((gramMatrix X)⁻¹ *ᵥ Pi.single (Sum.inl (1 : Fin 2)) (1 : ℝ)) =
        if (i : ℕ) < 3 then 1 / 3 else -(1 / 3) := fun i ↦ by
    rw [hGinv]; fin_cases i <;>
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fin.sum_univ_two,
        Fin.sum_univ_one, Fin.isValue, Pi.single_apply, Ginv, X, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.of_apply, Matrix.zero_apply, interactionDesign_apply_inl_zero,
        interactionDesign_apply_inl_one, interactionDesign_apply_inr_inl,
        interactionDesign_apply_inr_inr, Z, x] <;> norm_num
  have hcov_formula : ∀ m : ℕ,
      hcCovMatrix m X y (Sum.inl 1) (Sum.inl 1) =
        ∑ i : Fin 6, ((1 - (![5 / 6, 1 / 3, 5 / 6, 5 / 6, 1 / 3, 5 / 6] : Fin 6 → ℝ) i) ^ m)⁻¹ *
          (![-1, 2, -1, -(1 / 3), 2 / 3, -(1 / 3)] i) ^ 2 *
          (if (i : ℕ) < 3 then (1 / 3 : ℝ) else -(1 / 3)) ^ 2 := fun m ↦ by
    rw [← single_one_dotProduct_mulVec (hcCovMatrix m X y) (Sum.inl 1), hcCovMatrix_quadForm_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hcWeight_apply, hlev_eq, hres_eq, hproj_eq i]
  have hhc0 : hcCovMatrix 0 X y (Sum.inl 1) (Sum.inl 1) = 20 / 27 := by
    rw [hcov_formula 0, Fin.sum_univ_six]; norm_num
  have hhc1 : hcCovMatrix 1 X y (Sum.inl 1) (Sum.inl 1) = 20 / 9 := by
    rw [hcov_formula 1, Fin.sum_univ_six]; norm_num
  have hhc2 : hcCovMatrix 2 X y (Sum.inl 1) (Sum.inl 1) = 10 := by
    rw [hcov_formula 2, Fin.sum_univ_six]; norm_num
  refine ⟨hX_unit, fun z ↦ ⟨hcard2 z, hcov_unit z⟩, hlev_lt, hate, ?_, ?_, ?_⟩ <;>
    linarith [hhc0, hhc1, hhc2]
end ConcreteWitness
end ProbabilityTheory
