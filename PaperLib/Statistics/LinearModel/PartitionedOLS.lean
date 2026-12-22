module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import PaperLib.Statistics.LinearModel.FrischWaughLovell
public import PaperLib.Statistics.LinearModel.SimpleOLS

/-!
# Partitioned Ordinary Least Squares, Frisch--Waugh--Lovell, and Omitted Variable Bias

Reusable finite-sample linear-model algebra for partitioned design matrices
`Matrix.fromCols X Z : Matrix ι (κ ⊕ μ) ℝ`, single-column matrices `singleCol d : Matrix ι Unit ℝ`,
homoskedastic covariance matrices, standard errors, `t`-statistics, partial $R^2$, and the
Cinelli--Hazlett omitted-variable-bias (OVB) bounds and exact identities in `ProbabilityTheory`,
building on `ProbabilityTheory.residualMaker` and the Frisch--Waugh--Lovell theorem in
`PaperLib.Statistics.LinearModel.FrischWaughLovell`.

## Main declarations
- `multipleOlsRSS`, `multipleOlsResidualVar`, `multipleOlsCovMatrix`, `multipleOlsSE`,
  `multipleOlsTStat`: multivariate OLS inference API, column-reindexing invariance, simple-OLS
  bridges, `HasIntercept`, and zero-mean residual identities.
- `singleCol`, `residualizeMatrix`, `isUnit_det_gramMatrix_fromCols_iff`,
  `multipleOlsEstimate_fromCols_inr`, `multipleOlsResidual_fromCols`, `gramMatrix_fromCols_inv_inr`,
  `multipleOlsEstimate_fromCols_singleCol_inl`, `multipleOlsSE_fromCols_singleCol_inl`: FWL
  residualization, Schur-complement inverse block, and single-regressor closed forms.
- `olsPartialR2`, `samplePartialR2`, `samplePartialR2_eq_olsPartialR2`, `olsPartialR2_submatrix_le`,
  `olsPartialR2_singleCol`, `abs_sub_multipleOlsEstimate_fromCols_le`,
  `abs_sub_multipleOlsEstimate_fromCols_singleCol_eq`, `multipleOlsSE_fromCols_eq`,
  `multipleOlsSE_fromCols_singleCol_eq`: partial $R^2$, OVB bounds and exact identities.

## References

* Danielle Tsao, Ronan Perry, Carlos Cinelli, *On the minimum strength of (unobserved)
  covariates to overturn an insignificant result*, arXiv:2408.13901 (2024) (source licensed
  under CC BY 4.0).
-/
public section
open scoped Matrix
namespace ProbabilityTheory

/-! ### Multivariate OLS RSS, Variance, Covariance Matrix, Standard Errors, and `t`-Statistics -/
section MultipleOLSInferenceDefs
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
/-- Multivariate OLS residual sum of squares $\mathrm{RSS}(X, y) = \sum_i \hat{e}(X, y)_i^2$. -/
noncomputable def multipleOlsRSS (X : Matrix ι κ ℝ) (y : ι → ℝ) : ℝ :=
  ∑ i : ι, multipleOlsResidual X y i ^ 2

lemma multipleOlsRSS_def (X : Matrix ι κ ℝ) (y : ι → ℝ) :
    multipleOlsRSS X y = ∑ i : ι, multipleOlsResidual X y i ^ 2 := by rfl

@[simp, grind =] lemma multipleOlsRSS_apply (X : Matrix ι κ ℝ) (y : ι → ℝ) :
    multipleOlsRSS X y = ∑ i : ι, multipleOlsResidual X y i ^ 2 := by rfl

/-- Nonnegativity of `multipleOlsRSS X y`. -/
lemma multipleOlsRSS_nonneg (X : Matrix ι κ ℝ) (y : ι → ℝ) : 0 ≤ multipleOlsRSS X y :=
  Finset.sum_nonneg fun i _ ↦ sq_nonneg (multipleOlsResidual X y i)

/-- `multipleOlsRSS X y` coincides with `olsObjective X y (multipleOlsEstimate X y)`. -/
lemma multipleOlsRSS_eq_olsObjective (X : Matrix ι κ ℝ) (y : ι → ℝ) :
    multipleOlsRSS X y = olsObjective X y (multipleOlsEstimate X y) :=
  (olsObjective_multipleOlsEstimate X y).symm

/-- `0 < multipleOlsRSS X y` holds iff some residual coordinate is nonzero. -/
lemma multipleOlsRSS_pos_iff (X : Matrix ι κ ℝ) (y : ι → ℝ) :
    0 < multipleOlsRSS X y ↔ ∃ i : ι, multipleOlsResidual X y i ≠ 0 := by
  have h0 : multipleOlsRSS X y = 0 ↔ ∀ i : ι, multipleOlsResidual X y i = 0 := by
    rw [multipleOlsRSS_def,
      Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg (multipleOlsResidual X y i)]; simp
  have hne := not_congr h0; push Not at hne
  exact (hne.symm.trans ⟨fun h ↦ lt_of_le_of_ne (multipleOlsRSS_nonneg X y) h.symm, ne_of_gt⟩).symm

/-- Unbiased-df residual variance $s^2(X, y) = \mathrm{RSS}(X, y) / (|\iota| - |\kappa|)$. -/
noncomputable def multipleOlsResidualVar (X : Matrix ι κ ℝ) (y : ι → ℝ) : ℝ :=
  multipleOlsRSS X y / ((Fintype.card ι : ℝ) - (Fintype.card κ : ℝ))

lemma multipleOlsResidualVar_def (X : Matrix ι κ ℝ) (y : ι → ℝ) : multipleOlsResidualVar X y =
    multipleOlsRSS X y / ((Fintype.card ι : ℝ) - (Fintype.card κ : ℝ)) := by rfl

@[simp, grind =] lemma multipleOlsResidualVar_apply (X : Matrix ι κ ℝ) (y : ι → ℝ) :
    multipleOlsResidualVar X y =
      multipleOlsRSS X y / ((Fintype.card ι : ℝ) - (Fintype.card κ : ℝ)) := by rfl

/-- Nonnegativity of `multipleOlsResidualVar X y` when `Fintype.card κ < Fintype.card ι`. -/
lemma multipleOlsResidualVar_nonneg (hcard : Fintype.card κ < Fintype.card ι)
    (X : Matrix ι κ ℝ) (y : ι → ℝ) : 0 ≤ multipleOlsResidualVar X y :=
  div_nonneg (multipleOlsRSS_nonneg X y) (sub_pos.mpr (Nat.cast_lt.mpr hcard)).le

/-- Positivity of `multipleOlsResidualVar` iff `0 < multipleOlsRSS` when `|\kappa| < |\iota|`. -/
theorem multipleOlsResidualVar_pos_iff (hcard : Fintype.card κ < Fintype.card ι)
    (X : Matrix ι κ ℝ) (y : ι → ℝ) : 0 < multipleOlsResidualVar X y ↔ 0 < multipleOlsRSS X y :=
  div_pos_iff_of_pos_right (sub_pos.mpr (Nat.cast_lt.mpr hcard))

/-- Homoskedastic OLS covariance matrix $s^2(X, y)(X^{\mathsf{T}} X)^{-1}$. -/
noncomputable def multipleOlsCovMatrix (X : Matrix ι κ ℝ) (y : ι → ℝ) : Matrix κ κ ℝ :=
  multipleOlsResidualVar X y • (gramMatrix X)⁻¹

lemma multipleOlsCovMatrix_def (X : Matrix ι κ ℝ) (y : ι → ℝ) :
    multipleOlsCovMatrix X y = multipleOlsResidualVar X y • (gramMatrix X)⁻¹ := by rfl

@[simp, grind =] lemma multipleOlsCovMatrix_apply (X : Matrix ι κ ℝ) (y : ι → ℝ) (j k : κ) :
    multipleOlsCovMatrix X y j k = multipleOlsResidualVar X y * (gramMatrix X)⁻¹ j k := by rfl

/-- Homoskedastic standard error $\mathrm{SE}(X, y)_j = \sqrt{\widehat{\Sigma}(X, y)_{j, j}}$. -/
noncomputable def multipleOlsSE (X : Matrix ι κ ℝ) (y : ι → ℝ) (j : κ) : ℝ :=
  √(multipleOlsCovMatrix X y j j)

lemma multipleOlsSE_def (X : Matrix ι κ ℝ) (y : ι → ℝ) :
    multipleOlsSE X y = fun j ↦ √(multipleOlsCovMatrix X y j j) := by rfl

@[simp, grind =] lemma multipleOlsSE_apply (X : Matrix ι κ ℝ) (y : ι → ℝ) (j : κ) :
    multipleOlsSE X y j = √(multipleOlsCovMatrix X y j j) := by rfl

/-- Nonnegativity of `multipleOlsSE X y j`. -/
lemma multipleOlsSE_nonneg (X : Matrix ι κ ℝ) (y : ι → ℝ) (j : κ) : 0 ≤ multipleOlsSE X y j :=
  Real.sqrt_nonneg _

/-- Multivariate OLS `t`-statistic $(\hat{\beta}(X, y)_j - \theta_0) / \mathrm{SE}(X, y)_j$. -/
noncomputable def multipleOlsTStat (X : Matrix ι κ ℝ) (y : ι → ℝ) (j : κ) (θ₀ : ℝ) : ℝ :=
  (multipleOlsEstimate X y j - θ₀) / multipleOlsSE X y j

lemma multipleOlsTStat_def (X : Matrix ι κ ℝ) (y : ι → ℝ) (j : κ) (θ₀ : ℝ) :
    multipleOlsTStat X y j θ₀ = (multipleOlsEstimate X y j - θ₀) / multipleOlsSE X y j := by
  rfl

@[simp, grind =] lemma multipleOlsTStat_apply (X : Matrix ι κ ℝ) (y : ι → ℝ) (j : κ) (θ₀ : ℝ) :
    multipleOlsTStat X y j θ₀ = (multipleOlsEstimate X y j - θ₀) / multipleOlsSE X y j := by
  rfl
end MultipleOLSInferenceDefs
/-! ### Column-Reindexing Invariance and Equivariance -/
section ColumnReindexing
variable {ι κ₁ κ₂ : Type*} [Fintype ι]
private lemma gramMatrix_submatrix_equiv (e : κ₁ ≃ κ₂) (X : Matrix ι κ₁ ℝ) :
    gramMatrix (X.submatrix id e.symm) = (gramMatrix X).submatrix e.symm e.symm := by
  ext j k; simp [gramMatrix_apply]
variable [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
/-- Reindexing columns along `e : κ₁ ≃ κ₂` preserves the Gram determinant. -/
theorem det_gramMatrix_submatrix_equiv (e : κ₁ ≃ κ₂) (X : Matrix ι κ₁ ℝ) :
    (gramMatrix (X.submatrix id e.symm)).det = (gramMatrix X).det := by
  rw [gramMatrix_submatrix_equiv, Matrix.det_submatrix_equiv_self]

/-- Reindexing columns along `e` preserves invertibility of the Gram determinant. -/
@[grind =] theorem isUnit_det_gramMatrix_submatrix_equiv (e : κ₁ ≃ κ₂) (X : Matrix ι κ₁ ℝ) :
    IsUnit (gramMatrix (X.submatrix id e.symm)).det ↔ IsUnit (gramMatrix X).det := by
  rw [det_gramMatrix_submatrix_equiv]

/-- Reindexing columns along `e : κ₁ ≃ κ₂` conjugates the inverse Gram matrix by `e.symm`. -/
theorem gramMatrix_submatrix_equiv_inv (e : κ₁ ≃ κ₂) (X : Matrix ι κ₁ ℝ) :
    (gramMatrix (X.submatrix id e.symm))⁻¹ = (gramMatrix X)⁻¹.submatrix e.symm e.symm := by
  rw [gramMatrix_submatrix_equiv, Matrix.inv_submatrix_equiv]

/-- Column-reindexing equivariance of `multipleOlsEstimate`. -/
@[grind =] theorem multipleOlsEstimate_submatrix_equiv (e : κ₁ ≃ κ₂) (X : Matrix ι κ₁ ℝ)
    (y : ι → ℝ) (j : κ₂) :
    multipleOlsEstimate (X.submatrix id e.symm) y j = multipleOlsEstimate X y (e.symm j) := by
  rw [multipleOlsEstimate_apply, multipleOlsEstimate_apply, gramMatrix_submatrix_equiv_inv]
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, Matrix.transpose_apply]
  exact e.symm.sum_comp fun k : κ₁ ↦ (gramMatrix X)⁻¹ (e.symm j) k * ∑ i : ι, X i k * y i

@[simp, grind =] theorem multipleOlsResidual_submatrix_equiv (e : κ₁ ≃ κ₂) (X : Matrix ι κ₁ ℝ)
    (y : ι → ℝ) : multipleOlsResidual (X.submatrix id e.symm) y = multipleOlsResidual X y := by
  ext i; rw [multipleOlsResidual_apply, multipleOlsResidual_apply]; congr 1
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq,
    multipleOlsEstimate_submatrix_equiv]
  exact e.symm.sum_comp fun k : κ₁ ↦ X i k * multipleOlsEstimate X y k

/-- Column-reindexing invariance of `multipleOlsRSS`. -/
@[grind =] theorem multipleOlsRSS_submatrix_equiv (e : κ₁ ≃ κ₂) (X : Matrix ι κ₁ ℝ) (y : ι → ℝ) :
    multipleOlsRSS (X.submatrix id e.symm) y = multipleOlsRSS X y := by
  rw [multipleOlsRSS_def, multipleOlsRSS_def, multipleOlsResidual_submatrix_equiv]

/-- Column-reindexing invariance of `multipleOlsResidualVar`. -/
@[grind =] theorem multipleOlsResidualVar_submatrix_equiv (e : κ₁ ≃ κ₂) (X : Matrix ι κ₁ ℝ)
    (y : ι → ℝ) :
    multipleOlsResidualVar (X.submatrix id e.symm) y = multipleOlsResidualVar X y := by
  rw [multipleOlsResidualVar_def, multipleOlsResidualVar_def, multipleOlsRSS_submatrix_equiv,
    Fintype.card_congr e]

/-- Column-reindexing equivariance of `multipleOlsCovMatrix`. -/
@[grind =] theorem multipleOlsCovMatrix_submatrix_equiv (e : κ₁ ≃ κ₂) (X : Matrix ι κ₁ ℝ)
    (y : ι → ℝ) (j k : κ₂) : multipleOlsCovMatrix (X.submatrix id e.symm) y j k =
      multipleOlsCovMatrix X y (e.symm j) (e.symm k) := by
  rw [multipleOlsCovMatrix_apply, multipleOlsCovMatrix_apply,
    multipleOlsResidualVar_submatrix_equiv, gramMatrix_submatrix_equiv_inv, Matrix.submatrix_apply]

/-- Column-reindexing equivariance of `multipleOlsSE`. -/
@[grind =] theorem multipleOlsSE_submatrix_equiv (e : κ₁ ≃ κ₂) (X : Matrix ι κ₁ ℝ)
    (y : ι → ℝ) (j : κ₂) : multipleOlsSE (X.submatrix id e.symm) y j =
      multipleOlsSE X y (e.symm j) := by
  rw [multipleOlsSE_apply, multipleOlsSE_apply, multipleOlsCovMatrix_submatrix_equiv]

/-- Column-reindexing equivariance of `multipleOlsTStat`. -/
@[grind =] theorem multipleOlsTStat_submatrix_equiv (e : κ₁ ≃ κ₂) (X : Matrix ι κ₁ ℝ)
    (y : ι → ℝ) (j : κ₂) (θ₀ : ℝ) :
    multipleOlsTStat (X.submatrix id e.symm) y j θ₀ = multipleOlsTStat X y (e.symm j) θ₀ := by
  rw [multipleOlsTStat_apply, multipleOlsTStat_apply, multipleOlsEstimate_submatrix_equiv,
    multipleOlsSE_submatrix_equiv]
end ColumnReindexing
/-! ### Bridge to Simple Ordinary Least Squares (`designMatrixTwo (fun _ ↦ 1) x`) -/
section SimpleOLSBridge
variable {ι : Type*} [Fintype ι]
private lemma gramDetTwo_const_one (x : ι → ℝ) :
    gramDetTwo (fun _ : ι ↦ 1) x = (Fintype.card ι : ℝ) ^ 2 * sampleVariance x := by
  rcases isEmpty_or_nonempty ι with hι | hι; · simp
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [gramDetTwo_def, sampleVariance_def, sampleCentralMoment_def]
  have hexp : ∀ i : ι, (x i - sampleMean x) ^ 2 =
      x i ^ 2 - 2 * sampleMean x * x i + sampleMean x ^ 2 := fun _ ↦ by ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sampleMean_apply]; field_simp [hcard]; ring

private lemma sum_mul_sub_eq_card_sq_sampleCovariance [Nonempty ι] (x y : ι → ℝ) :
    (Fintype.card ι : ℝ) * (∑ i : ι, x i * y i) - (∑ i : ι, x i) * (∑ i : ι, y i) =
      (Fintype.card ι : ℝ) ^ 2 * sampleCovariance x y := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [sampleCovariance_eq_sum_centerVec]
  have hexp : ∀ i : ι, centerVec x i * centerVec y i =
      x i * y i - sampleMean y * x i - sampleMean x * y i + sampleMean x * sampleMean y :=
    fun i ↦ by rw [centerVec_apply, centerVec_apply]; ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sampleMean_apply]; field_simp [hcard]; ring

/-- Slope bridge on `designMatrixTwo (fun _ ↦ 1) x` when `0 < sampleVariance x`. -/
theorem multipleOlsEstimate_designMatrixTwo_const_one {x : ι → ℝ} (hx : 0 < sampleVariance x)
    (y : ι → ℝ) : multipleOlsEstimate (designMatrixTwo (fun _ : ι ↦ 1) x) y 1 = olsSlope x y := by
  have : Nonempty ι := nonempty_of_sampleVariance_pos hx
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hdet_pos : 0 < gramDetTwo (fun _ : ι ↦ 1) x := by rw [gramDetTwo_const_one]; positivity
  rw [multipleOlsEstimate_designMatrixTwo_one hdet_pos y, olsTwoEstimate₂_def,
    gramDetTwo_const_one, olsSlope_def]
  simp only [one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, one_mul]
  rw [sum_mul_sub_eq_card_sq_sampleCovariance x y,
    mul_div_mul_left _ _ (pow_ne_zero 2 hcard_pos.ne')]

/-- Intercept bridge on `designMatrixTwo (fun _ ↦ 1) x` when `0 < sampleVariance x`. -/
theorem multipleOlsEstimate_designMatrixTwo_const_zero {x : ι → ℝ} (hx : 0 < sampleVariance x)
    (y : ι → ℝ) :
    multipleOlsEstimate (designMatrixTwo (fun _ : ι ↦ 1) x) y 0 = olsIntercept x y := by
  have : Nonempty ι := nonempty_of_sampleVariance_pos hx
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hdet_pos : 0 < gramDetTwo (fun _ : ι ↦ 1) x := by rw [gramDetTwo_const_one]; positivity
  have hunit : IsUnit (gramMatrix (designMatrixTwo (fun _ : ι ↦ 1) x)).det := by
    rw [det_gramMatrix_designMatrixTwo, isUnit_iff_ne_zero]; exact hdet_pos.ne'
  have hnorm := congrFun (gramMatrix_mulVec_multipleOlsEstimate hunit y) 0
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, gramMatrix_apply,
    designMatrixTwo_apply_zero, designMatrixTwo_apply_one, one_mul, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one, Matrix.transpose_apply,
    multipleOlsEstimate_designMatrixTwo_const_one hx y] at hnorm
  rw [olsIntercept_def, sampleMean_apply, sampleMean_apply]; field_simp [hcard]; linarith

/-- Residual bridge on `designMatrixTwo (fun _ ↦ 1) x` when `0 < sampleVariance x`. -/
theorem multipleOlsResidual_designMatrixTwo_const {x : ι → ℝ} (hx : 0 < sampleVariance x)
    (y : ι → ℝ) : multipleOlsResidual (designMatrixTwo (fun _ : ι ↦ 1) x) y = olsResidual x y := by
  ext i; rw [multipleOlsResidual_apply, designMatrixTwo_mulVec,
    multipleOlsEstimate_designMatrixTwo_const_zero hx y,
    multipleOlsEstimate_designMatrixTwo_const_one hx y, mul_one, olsResidual_apply,
    olsFitted_apply, olsPredict_apply]

/-- Slope standard-error bridge on `designMatrixTwo (fun _ ↦ 1) x` when `0 < sampleVariance x`. -/
theorem multipleOlsSE_designMatrixTwo_const_one {x : ι → ℝ} (hx : 0 < sampleVariance x)
    (y : ι → ℝ) : multipleOlsSE (designMatrixTwo (fun _ : ι ↦ 1) x) y 1 = olsSlopeSE x y := by
  have : Nonempty ι := nonempty_of_sampleVariance_pos hx
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  set X := designMatrixTwo (fun _ : ι ↦ 1) x
  have hrvar : multipleOlsResidualVar X y = olsResidualVar x y := by
    rw [multipleOlsResidualVar_def, olsResidualVar_def, multipleOlsRSS_def, olsRSS_def,
      multipleOlsResidual_designMatrixTwo_const hx y, Fintype.card_fin]; norm_num
  have hinv11 : (gramMatrix X)⁻¹ 1 1 = ((Fintype.card ι : ℝ) * sampleVariance x)⁻¹ := by
    rw [Matrix.inv_def, Matrix.adjugate_fin_two, det_gramMatrix_designMatrixTwo,
      gramDetTwo_const_one, Ring.inverse_eq_inv']
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.empty_val', Fin.isValue,
      gramMatrix_apply, X, designMatrixTwo_apply_zero, mul_one, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]; field_simp [hcard, hx.ne']
  rw [multipleOlsSE_apply, multipleOlsCovMatrix_apply, hrvar, hinv11, olsSlopeSE_def,
    div_eq_mul_inv]
end SimpleOLSBridge
/-! ### Intercept Property and Zero-Mean Residuals -/
section HasInterceptDefs
variable {ι κ μ : Type*} [Fintype κ]
/-- Design matrix `X` includes an intercept if `fun _ ↦ 1` lies in its column space. -/
def HasIntercept (X : Matrix ι κ ℝ) : Prop := ∃ c : κ → ℝ, X *ᵥ c = fun _ ↦ 1

@[grind =] lemma hasIntercept_iff (X : Matrix ι κ ℝ) :
    HasIntercept X ↔ ∃ c : κ → ℝ, X *ᵥ c = fun _ ↦ 1 := by rfl
variable [Fintype μ]
/-- Horizontal concatenation on the right preserves `HasIntercept`. -/
theorem HasIntercept.fromCols_left {X : Matrix ι κ ℝ} (hX : HasIntercept X) (Z : Matrix ι μ ℝ) :
    HasIntercept (Matrix.fromCols X Z) :=
  let ⟨c, hc⟩ := hX
  ⟨Sum.elim c 0, by rw [Matrix.fromCols_mulVec_sumElim, hc, Matrix.mulVec_zero, add_zero]⟩

/-- Horizontal concatenation on the left preserves `HasIntercept`. -/
theorem HasIntercept.fromCols_right {X : Matrix ι κ ℝ} (hX : HasIntercept X) (Z : Matrix ι μ ℝ) :
    HasIntercept (Matrix.fromCols Z X) :=
  let ⟨c, hc⟩ := hX
  ⟨Sum.elim 0 c, by rw [Matrix.fromCols_mulVec_sumElim, Matrix.mulVec_zero, zero_add, hc]⟩
end HasInterceptDefs
/-! ### Single-Column Matrices, Residualization, Frisch--Waugh--Lovell, and Schur Complement -/
section SingleColDefs
variable {ι κ μ : Type*}
/-- Single-column matrix `Matrix ι Unit ℝ` associated to a vector `d : ι → ℝ`. -/
def singleCol (d : ι → ℝ) : Matrix ι Unit ℝ := Matrix.of fun i _ ↦ d i

lemma singleCol_def (d : ι → ℝ) : singleCol d = Matrix.of fun i _ ↦ d i := by rfl

@[simp, grind =] lemma singleCol_apply (d : ι → ℝ) (i : ι) (u : Unit) :
    singleCol d i u = d i := by rfl

@[simp, grind =] lemma singleCol_mulVec (d : ι → ℝ) (v : Unit → ℝ) :
    singleCol d *ᵥ v = v () • d := by ext i; simp [Matrix.mulVec, dotProduct, mul_comm]

/-- The constant-one single-column matrix satisfies `HasIntercept`. -/
theorem hasIntercept_singleCol_one : HasIntercept (singleCol (fun _ : ι ↦ 1)) :=
  ⟨fun _ ↦ 1, by ext i; simp⟩

private lemma fromCols_swap_eq_submatrix (X : Matrix ι κ ℝ) (Z : Matrix ι μ ℝ) :
    Matrix.fromCols Z X = (Matrix.fromCols X Z).submatrix id (Equiv.sumComm κ μ).symm := by
  ext i (l | k) <;> rfl

private lemma fromCols_assoc_eq_submatrix (d : ι → ℝ) (X : Matrix ι κ ℝ) (Z : Matrix ι μ ℝ) :
    Matrix.fromCols (singleCol d) (Matrix.fromCols X Z) =
      (Matrix.fromCols (Matrix.fromCols (singleCol d) X) Z).submatrix id
        (Equiv.sumAssoc Unit κ μ).symm := by ext i (u | (k | l)) <;> rfl
end SingleColDefs
section ResidualizeMatrixDefs
variable {ι κ μ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
/-- Under full column rank and `HasIntercept X`, the multivariate OLS residuals sum to zero. -/
theorem sum_multipleOlsResidual_eq_zero {X : Matrix ι κ ℝ} (hX : IsUnit (gramMatrix X).det)
    (hint : HasIntercept X) (y : ι → ℝ) : (∑ i : ι, multipleOlsResidual X y i) = 0 := by
  obtain ⟨c, hc⟩ := hint
  rw [show (∑ i : ι, multipleOlsResidual X y i) = (fun _ : ι ↦ (1 : ℝ)) ⬝ᵥ multipleOlsResidual X y
    by simp [dotProduct], ← hc, ← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec,
    transpose_mulVec_multipleOlsResidual hX y, dotProduct_zero]

/-- Under full column rank and `HasIntercept X`, `multipleOlsResidual X y` has zero sample mean. -/
theorem sampleMean_multipleOlsResidual_eq_zero {X : Matrix ι κ ℝ} (hX : IsUnit (gramMatrix X).det)
    (hint : HasIntercept X) (y : ι → ℝ) : sampleMean (multipleOlsResidual X y) = 0 := by
  rw [sampleMean_apply, sum_multipleOlsResidual_eq_zero hX hint y, zero_div]

/-- Under full column rank and `HasIntercept X`, `sampleVariance` of residuals equals `RSS / n`. -/
theorem sampleVariance_multipleOlsResidual {X : Matrix ι κ ℝ} (hX : IsUnit (gramMatrix X).det)
    (hint : HasIntercept X) (y : ι → ℝ) :
    sampleVariance (multipleOlsResidual X y) = multipleOlsRSS X y / (Fintype.card ι : ℝ) := by
  rw [sampleVariance_def, sampleCentralMoment_def,
    sampleMean_multipleOlsResidual_eq_zero hX hint y]; simp

private lemma gramMatrix_singleCol_apply (r : ι → ℝ) (u₁ u₂ : Unit) :
    gramMatrix (singleCol r) u₁ u₂ = ∑ i : ι, r i ^ 2 := by simp [gramMatrix_apply, sq]

private lemma det_gramMatrix_singleCol (r : ι → ℝ) :
    (gramMatrix (singleCol r)).det = ∑ i : ι, r i ^ 2 := by
  rw [Matrix.det_unique, gramMatrix_singleCol_apply]

private lemma gramMatrix_singleCol_inv_apply (r : ι → ℝ) :
    (gramMatrix (singleCol r))⁻¹ () () = (∑ i : ι, r i ^ 2)⁻¹ := by
  rw [Matrix.inv_def, det_gramMatrix_singleCol, Matrix.adjugate_subsingleton]
  simp [Ring.inverse_eq_inv']

private lemma multipleOlsEstimate_singleCol_apply (r y : ι → ℝ) :
    multipleOlsEstimate (singleCol r) y () = (∑ i : ι, r i * y i) / (∑ i : ι, r i ^ 2) := by
  rw [multipleOlsEstimate_apply, Matrix.mulVec, dotProduct, Fintype.univ_punit,
    Finset.sum_singleton, gramMatrix_singleCol_inv_apply, div_eq_inv_mul]
  simp [Matrix.mulVec, dotProduct]

/-- Columnwise OLS residualization $M_X Z = M(X) Z = Z - X(X^{\mathsf{T}} X)^{-1} X^{\mathsf{T}} Z$.
-/
noncomputable def residualizeMatrix (X : Matrix ι κ ℝ) (Z : Matrix ι μ ℝ) : Matrix ι μ ℝ :=
  let _ := Classical.decEq ι
  residualMaker X * Z

private lemma residualizeMatrix_eq_residualMaker_mul [DecidableEq ι] (X : Matrix ι κ ℝ)
    (Z : Matrix ι μ ℝ) : residualizeMatrix X Z = residualMaker X * Z := by
  unfold residualizeMatrix
  rw [Subsingleton.elim (Classical.decEq ι) ‹DecidableEq ι›]

lemma residualizeMatrix_def (X : Matrix ι κ ℝ) (Z : Matrix ι μ ℝ) :
    residualizeMatrix X Z = Matrix.of fun i l ↦ multipleOlsResidual X (fun i' ↦ Z i' l) i := by
  classical
  ext i l
  rw [residualizeMatrix_eq_residualMaker_mul]
  change (residualMaker X *ᵥ fun i' ↦ Z i' l) i = _
  rw [residualMaker_mulVec]
  rfl

@[simp, grind =] lemma residualizeMatrix_apply (X : Matrix ι κ ℝ) (Z : Matrix ι μ ℝ)
    (i : ι) (l : μ) :
    residualizeMatrix X Z i l = multipleOlsResidual X (fun i' ↦ Z i' l) i := by
  rw [residualizeMatrix_def]; rfl

@[simp, grind =] lemma residualizeMatrix_singleCol (X : Matrix ι κ ℝ) (d : ι → ℝ) :
    residualizeMatrix X (singleCol d) = singleCol (multipleOlsResidual X d) := by ext i u; simp

/-- Orthogonality of `X` and `residualizeMatrix X Z` when `IsUnit (gramMatrix X).det`. -/
theorem transpose_mul_residualizeMatrix {X : Matrix ι κ ℝ} (hX : IsUnit (gramMatrix X).det)
    (Z : Matrix ι μ ℝ) : Xᵀ * residualizeMatrix X Z = 0 := by
  classical
  rw [residualizeMatrix_eq_residualMaker_mul, ← Matrix.mul_assoc,
    transpose_mul_residualMaker hX, Matrix.zero_mul]

variable [Fintype μ]
private lemma residualizeMatrix_mulVec (X : Matrix ι κ ℝ) (Z : Matrix ι μ ℝ) (u : μ → ℝ) :
    residualizeMatrix X Z *ᵥ u = multipleOlsResidual X (Z *ᵥ u) := by
  classical
  rw [residualizeMatrix_eq_residualMaker_mul, ← Matrix.mulVec_mulVec, residualMaker_mulVec]
end ResidualizeMatrixDefs

section PartitionedTheory
variable {ι κ μ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
/-- Block full-rank equivalence for `Matrix.fromCols X Z` via `residualizeMatrix X Z`. -/
theorem isUnit_det_gramMatrix_fromCols_iff (X : Matrix ι κ ℝ) (Z : Matrix ι μ ℝ) :
    IsUnit (gramMatrix (Matrix.fromCols X Z)).det ↔
      IsUnit (gramMatrix X).det ∧ IsUnit (gramMatrix (residualizeMatrix X Z)).det := by
  classical
  rw [fromCols_swap_eq_submatrix Z X, isUnit_det_gramMatrix_submatrix_equiv,
    isUnit_det_gramMatrix_fromCols_residualMaker_iff Z X, residualizeMatrix_eq_residualMaker_mul]

/-- Symmetric block full-rank equivalence for `Matrix.fromCols Z X`. -/
theorem isUnit_det_gramMatrix_fromCols_right_iff (X : Matrix ι κ ℝ) (Z : Matrix ι μ ℝ) :
    IsUnit (gramMatrix (Matrix.fromCols Z X)).det ↔
      IsUnit (gramMatrix X).det ∧ IsUnit (gramMatrix (residualizeMatrix X Z)).det := by
  rw [fromCols_swap_eq_submatrix, isUnit_det_gramMatrix_submatrix_equiv,
    isUnit_det_gramMatrix_fromCols_iff]

/-- Regressing `y` or `multipleOlsResidual X y` on `residualizeMatrix X Z` gives equal estimates. -/
theorem multipleOlsEstimate_residualizeMatrix_multipleOlsResidual {X : Matrix ι κ ℝ}
    (hX : IsUnit (gramMatrix X).det) (Z : Matrix ι μ ℝ) (y : ι → ℝ) :
    multipleOlsEstimate (residualizeMatrix X Z) (multipleOlsResidual X y) =
      multipleOlsEstimate (residualizeMatrix X Z) y := by
  classical
  rw [residualizeMatrix_eq_residualMaker_mul, ← residualMaker_mulVec,
    multipleOlsEstimate_residualMaker_mul_mulVec hX y]

/-- Frisch--Waugh--Lovell coefficient identity (raw response form) on `Matrix.fromCols X Z`. -/
theorem multipleOlsEstimate_fromCols_inr {X : Matrix ι κ ℝ} {Z : Matrix ι μ ℝ}
    (hXZ : IsUnit (gramMatrix (Matrix.fromCols X Z)).det) (y : ι → ℝ) (l : μ) :
    multipleOlsEstimate (Matrix.fromCols X Z) y (Sum.inr l) =
      multipleOlsEstimate (residualizeMatrix X Z) y l := by
  classical
  simpa [residualizeMatrix_eq_residualMaker_mul] using
    congrFun (multipleOlsEstimate_fromCols_inr_residualMaker hXZ y) l

/-- Frisch--Waugh--Lovell coefficient identity (residualized response form). -/
theorem multipleOlsEstimate_fromCols_inr_residual {X : Matrix ι κ ℝ} {Z : Matrix ι μ ℝ}
    (hXZ : IsUnit (gramMatrix (Matrix.fromCols X Z)).det) (y : ι → ℝ) (l : μ) :
    multipleOlsEstimate (Matrix.fromCols X Z) y (Sum.inr l) =
      multipleOlsEstimate (residualizeMatrix X Z) (multipleOlsResidual X y) l := by
  rw [multipleOlsEstimate_fromCols_inr hXZ y l,
    multipleOlsEstimate_residualizeMatrix_multipleOlsResidual
      ((isUnit_det_gramMatrix_fromCols_iff X Z).mp hXZ).1 Z y]

/-- Frisch--Waugh--Lovell `Sum.inl` back-substitution identity on `Matrix.fromCols X Z`. -/
theorem multipleOlsEstimate_fromCols_inl {X : Matrix ι κ ℝ} {Z : Matrix ι μ ℝ}
    (hXZ : IsUnit (gramMatrix (Matrix.fromCols X Z)).det) (y : ι → ℝ) (k : κ) :
    multipleOlsEstimate (Matrix.fromCols X Z) y (Sum.inl k) = multipleOlsEstimate X y k -
      multipleOlsEstimate X (Z *ᵥ multipleOlsEstimate (residualizeMatrix X Z) y) k := by
  have hX := isUnit_det_gramMatrix_fromCols_left hXZ
  set β := multipleOlsEstimate (Matrix.fromCols X Z) y
  have hnorm := gramMatrix_mulVec_multipleOlsEstimate hXZ y
  have htop : gramMatrix X *ᵥ (β ∘ Sum.inl) =
      Xᵀ *ᵥ (y - Z *ᵥ multipleOlsEstimate (residualizeMatrix X Z) y) := by
    have hinr : β ∘ Sum.inr = multipleOlsEstimate (residualizeMatrix X Z) y :=
      funext (multipleOlsEstimate_fromCols_inr hXZ y)
    rw [← hinr, Matrix.mulVec_sub, Matrix.mulVec_mulVec]
    ext j
    have hj := congrFun hnorm (Sum.inl j)
    rw [gramMatrix_def, ← Matrix.mulVec_mulVec, Matrix.transpose_fromCols,
      Matrix.fromRows_mulVec, Matrix.fromRows_mulVec, Matrix.fromCols_mulVec] at hj
    simp only [Sum.elim_inl, Matrix.mulVec_add, Pi.add_apply] at hj
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← gramMatrix_def] at hj
    exact eq_sub_of_add_eq hj
  have hinv := congrArg (gramMatrix X)⁻¹.mulVec htop
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hX, Matrix.one_mulVec,
    Matrix.mulVec_sub Xᵀ, Matrix.mulVec_sub (gramMatrix X)⁻¹,
    ← multipleOlsEstimate_def, ← multipleOlsEstimate_def] at hinv
  exact congrFun hinv k

/-- Frisch--Waugh--Lovell residual identity on `Matrix.fromCols X Z`. -/
theorem multipleOlsResidual_fromCols {X : Matrix ι κ ℝ} {Z : Matrix ι μ ℝ}
    (hXZ : IsUnit (gramMatrix (Matrix.fromCols X Z)).det) (y : ι → ℝ) :
    multipleOlsResidual (Matrix.fromCols X Z) y =
      multipleOlsResidual (residualizeMatrix X Z) (multipleOlsResidual X y) := by
  classical
  have hZX : IsUnit (gramMatrix (Matrix.fromCols Z X)).det := by
    rwa [fromCols_swap_eq_submatrix Z X, isUnit_det_gramMatrix_submatrix_equiv] at hXZ
  rw [fromCols_swap_eq_submatrix Z X, multipleOlsResidual_submatrix_equiv]
  simpa [residualizeMatrix_eq_residualMaker_mul, residualMaker_mulVec] using
    multipleOlsResidual_fromCols_residualMaker hZX y

/-- Partitioned Pythagorean decomposition of `multipleOlsRSS` on `Matrix.fromCols X Z`. -/
theorem multipleOlsRSS_eq_fromCols_add_fitted {X : Matrix ι κ ℝ} {Z : Matrix ι μ ℝ}
    (hXZ : IsUnit (gramMatrix (Matrix.fromCols X Z)).det) (y : ι → ℝ) :
    multipleOlsRSS X y = multipleOlsRSS (Matrix.fromCols X Z) y +
      ∑ i : ι, (residualizeMatrix X Z *ᵥ
        multipleOlsEstimate (residualizeMatrix X Z) (multipleOlsResidual X y)) i ^ 2 := by
  have hpyth := sum_sq_eq_sum_sq_fitted_add_olsObjective
    ((isUnit_det_gramMatrix_fromCols_iff X Z).mp hXZ).2 (multipleOlsResidual X y)
  rwa [← multipleOlsRSS_def, olsObjective_multipleOlsEstimate, ← multipleOlsResidual_fromCols hXZ y,
    ← multipleOlsRSS_def, add_comm] at hpyth

/-- Adding predictors `Z` never increases `multipleOlsRSS` under full column rank. -/
theorem multipleOlsRSS_fromCols_le {X : Matrix ι κ ℝ} {Z : Matrix ι μ ℝ}
    (hXZ : IsUnit (gramMatrix (Matrix.fromCols X Z)).det) (y : ι → ℝ) :
    multipleOlsRSS (Matrix.fromCols X Z) y ≤ multipleOlsRSS X y := by
  rw [multipleOlsRSS_eq_fromCols_add_fitted hXZ y]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)

/-- Schur-complement inverse Gram block identity on `Matrix.fromCols X Z`. -/
theorem gramMatrix_fromCols_inv_inr {X : Matrix ι κ ℝ} {Z : Matrix ι μ ℝ}
    (hXZ : IsUnit (gramMatrix (Matrix.fromCols X Z)).det) (l₁ l₂ : μ) :
    (gramMatrix (Matrix.fromCols X Z))⁻¹ (Sum.inr l₁) (Sum.inr l₂) =
      (gramMatrix (residualizeMatrix X Z))⁻¹ l₁ l₂ := by
  classical
  simpa [residualizeMatrix_eq_residualMaker_mul, Matrix.toBlocks₂₂] using
    congrFun (congrFun (gramMatrix_inv_fromCols_toBlocks₂₂ hXZ) l₁) l₂

/-- Single-column full-rank criterion for `Matrix.fromCols (singleCol d) X`. -/
theorem isUnit_det_gramMatrix_fromCols_singleCol_iff (d : ι → ℝ) (X : Matrix ι κ ℝ) :
    IsUnit (gramMatrix (Matrix.fromCols (singleCol d) X)).det ↔
      IsUnit (gramMatrix X).det ∧ 0 < multipleOlsRSS X d := by
  rw [isUnit_det_gramMatrix_fromCols_right_iff, residualizeMatrix_singleCol,
    det_gramMatrix_singleCol, ← multipleOlsRSS_def]
  refine and_congr_right' ?_; rw [isUnit_iff_ne_zero]
  exact ⟨fun hne ↦ lt_of_le_of_ne (multipleOlsRSS_nonneg X d) hne.symm, ne_of_gt⟩

/-- Right-concatenated single-column full-rank criterion for `Matrix.fromCols X (singleCol d)`. -/
theorem isUnit_det_gramMatrix_fromCols_singleCol_right_iff (X : Matrix ι κ ℝ) (d : ι → ℝ) :
    IsUnit (gramMatrix (Matrix.fromCols X (singleCol d))).det ↔
      IsUnit (gramMatrix X).det ∧ 0 < multipleOlsRSS X d := by
  rw [← isUnit_det_gramMatrix_fromCols_singleCol_iff, fromCols_swap_eq_submatrix,
    isUnit_det_gramMatrix_submatrix_equiv]

private lemma isUnit_det_swap_singleCol {d : ι → ℝ} {X : Matrix ι κ ℝ}
    (hdX : IsUnit (gramMatrix (Matrix.fromCols (singleCol d) X)).det) :
    IsUnit (gramMatrix (Matrix.fromCols X (singleCol d))).det := by
  rwa [fromCols_swap_eq_submatrix X (singleCol d), isUnit_det_gramMatrix_submatrix_equiv] at hdX

/-- Single-treatment-regressor Frisch--Waugh--Lovell formula for `Sum.inl ()`. -/
theorem multipleOlsEstimate_fromCols_singleCol_inl {d : ι → ℝ} {X : Matrix ι κ ℝ}
    (hdX : IsUnit (gramMatrix (Matrix.fromCols (singleCol d) X)).det) (y : ι → ℝ) :
    multipleOlsEstimate (Matrix.fromCols (singleCol d) X) y (Sum.inl ()) =
      (∑ i : ι, multipleOlsResidual X d i * multipleOlsResidual X y i) / multipleOlsRSS X d := by
  rw [fromCols_swap_eq_submatrix X (singleCol d), multipleOlsEstimate_submatrix_equiv]
  change multipleOlsEstimate (Matrix.fromCols X (singleCol d)) y (Sum.inr ()) = _
  rw [multipleOlsEstimate_fromCols_inr_residual (isUnit_det_swap_singleCol hdX) y (),
    residualizeMatrix_singleCol, multipleOlsEstimate_singleCol_apply, multipleOlsRSS_def]

/-- Single-treatment-regressor `(Sum.inl (), Sum.inl ())` inverse Gram entry. -/
theorem gramMatrix_fromCols_singleCol_inv_inl {d : ι → ℝ} {X : Matrix ι κ ℝ}
    (hdX : IsUnit (gramMatrix (Matrix.fromCols (singleCol d) X)).det) :
    (gramMatrix (Matrix.fromCols (singleCol d) X))⁻¹ (Sum.inl ()) (Sum.inl ()) =
      (multipleOlsRSS X d)⁻¹ := by
  rw [fromCols_swap_eq_submatrix X (singleCol d), gramMatrix_submatrix_equiv_inv,
    Matrix.submatrix_apply]
  change (gramMatrix (Matrix.fromCols X (singleCol d)))⁻¹ (Sum.inr ()) (Sum.inr ()) = _
  rw [gramMatrix_fromCols_inv_inr (isUnit_det_swap_singleCol hdX) () (),
    residualizeMatrix_singleCol, gramMatrix_singleCol_inv_apply, multipleOlsRSS_def]

/-- Closed-form homoskedastic standard error for the single treatment regressor `d`. -/
theorem multipleOlsSE_fromCols_singleCol_inl {d : ι → ℝ} {X : Matrix ι κ ℝ}
    (hdX : IsUnit (gramMatrix (Matrix.fromCols (singleCol d) X)).det) (y : ι → ℝ) :
    multipleOlsSE (Matrix.fromCols (singleCol d) X) y (Sum.inl ()) =
      √(multipleOlsRSS (Matrix.fromCols (singleCol d) X) y /
          (((Fintype.card ι : ℝ) - (1 + (Fintype.card κ : ℝ))) * multipleOlsRSS X d)) := by
  rw [multipleOlsSE_apply, multipleOlsCovMatrix_apply, multipleOlsResidualVar_def,
    gramMatrix_fromCols_singleCol_inv_inl hdX, Fintype.card_sum, Fintype.card_unit, Nat.cast_add,
    Nat.cast_one, div_eq_mul_inv, div_eq_mul_inv, mul_assoc, mul_inv]

/-! ### Partial $R^2$ and Cinelli--Hazlett Omitted Variable Bias -/

/-- Multivariate OLS partial $R^2$: $1 - \mathrm{RSS}([X, Z], y) / \mathrm{RSS}(X, y)$. -/
noncomputable def olsPartialR2 (y : ι → ℝ) (Z : Matrix ι μ ℝ) (X : Matrix ι κ ℝ) : ℝ :=
  1 - multipleOlsRSS (Matrix.fromCols X Z) y / multipleOlsRSS X y

lemma olsPartialR2_def (y : ι → ℝ) (Z : Matrix ι μ ℝ) (X : Matrix ι κ ℝ) :
    olsPartialR2 y Z X = 1 - multipleOlsRSS (Matrix.fromCols X Z) y / multipleOlsRSS X y := by
  rfl

@[simp, grind =] lemma olsPartialR2_apply (y : ι → ℝ) (Z : Matrix ι μ ℝ) (X : Matrix ι κ ℝ) :
    olsPartialR2 y Z X = 1 - multipleOlsRSS (Matrix.fromCols X Z) y / multipleOlsRSS X y := by
  rfl

/-- Sample-variance partial $R^2$ of `y` with `Z` given `X`. -/
noncomputable def samplePartialR2 (y : ι → ℝ) (Z : Matrix ι μ ℝ) (X : Matrix ι κ ℝ) : ℝ :=
  1 - sampleVariance (multipleOlsResidual (Matrix.fromCols X Z) y) /
    sampleVariance (multipleOlsResidual X y)

lemma samplePartialR2_def (y : ι → ℝ) (Z : Matrix ι μ ℝ) (X : Matrix ι κ ℝ) :
    samplePartialR2 y Z X = 1 - sampleVariance (multipleOlsResidual (Matrix.fromCols X Z) y) /
      sampleVariance (multipleOlsResidual X y) := by rfl

@[simp, grind =] lemma samplePartialR2_apply (y : ι → ℝ) (Z : Matrix ι μ ℝ) (X : Matrix ι κ ℝ) :
    samplePartialR2 y Z X = 1 - sampleVariance (multipleOlsResidual (Matrix.fromCols X Z) y) /
      sampleVariance (multipleOlsResidual X y) := by rfl

/-- Under full rank and `HasIntercept X`, `samplePartialR2` equals `olsPartialR2` identically. -/
theorem samplePartialR2_eq_olsPartialR2 {X : Matrix ι κ ℝ} {Z : Matrix ι μ ℝ}
    (hXZ : IsUnit (gramMatrix (Matrix.fromCols X Z)).det) (hint : HasIntercept X) (y : ι → ℝ) :
    samplePartialR2 y Z X = olsPartialR2 y Z X := by
  obtain ⟨hX, _⟩ := (isUnit_det_gramMatrix_fromCols_iff X Z).mp hXZ
  rw [samplePartialR2_def, olsPartialR2_def,
    sampleVariance_multipleOlsResidual hXZ (hint.fromCols_left Z) y,
    sampleVariance_multipleOlsResidual hX hint y]
  rcases isEmpty_or_nonempty ι with hι | hι; · simp
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [div_div_div_cancel_right₀ hcard]

/-- Unconditional upper bound `olsPartialR2 y Z X ≤ 1`. -/
theorem olsPartialR2_le_one (y : ι → ℝ) (Z : Matrix ι μ ℝ) (X : Matrix ι κ ℝ) :
    olsPartialR2 y Z X ≤ 1 :=
  sub_le_self 1 (div_nonneg (multipleOlsRSS_nonneg _ y) (multipleOlsRSS_nonneg X y))

/-- Nonnegativity of `olsPartialR2 y Z X` under full column rank of `Matrix.fromCols X Z`. -/
theorem olsPartialR2_nonneg {X : Matrix ι κ ℝ} {Z : Matrix ι μ ℝ}
    (hXZ : IsUnit (gramMatrix (Matrix.fromCols X Z)).det) (y : ι → ℝ) : 0 ≤ olsPartialR2 y Z X := by
  rw [olsPartialR2_def]
  rcases eq_or_lt_of_le (multipleOlsRSS_nonneg X y) with hrss0 | hrss_pos
  · rw [← hrss0, div_zero, sub_zero]; exact zero_le_one
  · rw [sub_nonneg, div_le_one hrss_pos]; exact multipleOlsRSS_fromCols_le hXZ y

/-- When `0 < multipleOlsRSS X y`, `olsPartialR2 y Z X < 1` iff `0 < RSS([X, Z], y)`. -/
theorem olsPartialR2_lt_one_iff {X : Matrix ι κ ℝ} {y : ι → ℝ} (hy : 0 < multipleOlsRSS X y)
    (Z : Matrix ι μ ℝ) : olsPartialR2 y Z X < 1 ↔ 0 < multipleOlsRSS (Matrix.fromCols X Z) y := by
  rw [olsPartialR2_def, sub_lt_self_iff, div_pos_iff_of_pos_right hy]

private lemma one_sub_olsPartialR2_mul_rss {X : Matrix ι κ ℝ} {Z : Matrix ι μ ℝ}
    (hXZ : IsUnit (gramMatrix (Matrix.fromCols X Z)).det) (y : ι → ℝ) :
    (1 - olsPartialR2 y Z X) * multipleOlsRSS X y = multipleOlsRSS (Matrix.fromCols X Z) y := by
  rcases eq_or_lt_of_le (multipleOlsRSS_nonneg X y) with hrss0 | hrss_pos
  · have h0 := le_antisymm (hrss0 ▸ multipleOlsRSS_fromCols_le hXZ y) (multipleOlsRSS_nonneg _ y)
    rw [← hrss0, h0, mul_zero]
  · rw [olsPartialR2_def, sub_sub_cancel, div_mul_cancel₀ _ hrss_pos.ne']

private lemma olsPartialR2_mul_rss {X : Matrix ι κ ℝ} {Z : Matrix ι μ ℝ}
    (hXZ : IsUnit (gramMatrix (Matrix.fromCols X Z)).det) (y : ι → ℝ) :
    olsPartialR2 y Z X * multipleOlsRSS X y =
      multipleOlsRSS X y - multipleOlsRSS (Matrix.fromCols X Z) y := by
  linarith [one_sub_olsPartialR2_mul_rss hXZ y]

/-- Column-subset monotonicity of `olsPartialR2` for any `S : Finset μ`. -/
theorem olsPartialR2_submatrix_le {X : Matrix ι κ ℝ} {Z : Matrix ι μ ℝ}
    (hXZ : IsUnit (gramMatrix (Matrix.fromCols X Z)).det) (S : Finset μ) (y : ι → ℝ) :
    olsPartialR2 y (Z.submatrix id (Subtype.val : S → μ)) X ≤ olsPartialR2 y Z X := by
  set Z_S := Z.submatrix id (Subtype.val : S → μ)
  set β_S := multipleOlsEstimate (Matrix.fromCols X Z_S) y
  let u : μ → ℝ := fun l ↦ if hl : l ∈ S then β_S (Sum.inr ⟨l, hl⟩) else 0
  have hZu : Z *ᵥ u = Z_S *ᵥ (β_S ∘ Sum.inr) := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Z_S, Matrix.submatrix_apply, id_eq, Function.comp_apply]
    rw [← Finset.sum_subset (Finset.subset_univ S) fun l _ hl ↦ by simp [u, hl],
      ← Finset.sum_coe_sort S]
    exact Finset.sum_congr rfl fun x _ ↦ by simp [u, x.property]
  have hfit : Matrix.fromCols X Z *ᵥ Sum.elim (β_S ∘ Sum.inl) u = Matrix.fromCols X Z_S *ᵥ β_S := by
    rw [Matrix.fromCols_mulVec_sumElim, hZu, ← Matrix.fromCols_mulVec]
  have hrss_le : multipleOlsRSS (Matrix.fromCols X Z) y ≤
      multipleOlsRSS (Matrix.fromCols X Z_S) y := by
    rw [multipleOlsRSS_eq_olsObjective, multipleOlsRSS_eq_olsObjective]
    exact (olsObjective_multipleOlsEstimate_le hXZ y (Sum.elim (β_S ∘ Sum.inl) u)).trans_eq
      (by rw [olsObjective_def, olsObjective_def, hfit])
  exact sub_le_sub_left (div_le_div_of_nonneg_right hrss_le (multipleOlsRSS_nonneg X y)) 1

/-- Closed-form single-vector partial $R^2$ for `singleCol z` given `X`. -/
theorem olsPartialR2_singleCol {X : Matrix ι κ ℝ} {y z : ι → ℝ}
    (hXz : IsUnit (gramMatrix (Matrix.fromCols X (singleCol z))).det)
    (hy : 0 < multipleOlsRSS X y) : olsPartialR2 y (singleCol z) X =
      (∑ i : ι, multipleOlsResidual X y i * multipleOlsResidual X z i) ^ 2 /
        (multipleOlsRSS X y * multipleOlsRSS X z) := by
  obtain ⟨_, hz⟩ := (isUnit_det_gramMatrix_fromCols_singleCol_right_iff X z).mp hXz
  have hdiff : multipleOlsRSS X y - multipleOlsRSS (Matrix.fromCols X (singleCol z)) y =
      (∑ i : ι, multipleOlsResidual X y i * multipleOlsResidual X z i) ^ 2 /
        multipleOlsRSS X z := by
    have hpyth := multipleOlsRSS_eq_fromCols_add_fitted hXz y
    have hsub : multipleOlsRSS X y - multipleOlsRSS (Matrix.fromCols X (singleCol z)) y =
        ∑ i : ι, (residualizeMatrix X (singleCol z) *ᵥ
          multipleOlsEstimate (residualizeMatrix X (singleCol z)) (multipleOlsResidual X y)) i ^
            2 := by linarith
    rw [hsub, residualizeMatrix_singleCol]
    simp only [singleCol_mulVec, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum,
      multipleOlsEstimate_singleCol_apply, ← multipleOlsRSS_def]
    rw [show (∑ i : ι, multipleOlsResidual X z i * multipleOlsResidual X y i) =
      ∑ i : ι, multipleOlsResidual X y i * multipleOlsResidual X z i from
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _]; field_simp [hz.ne']
  rw [olsPartialR2_def, ← div_self hy.ne', ← sub_div, hdiff, div_div,
    mul_comm (multipleOlsRSS X z) (multipleOlsRSS X y)]

/-- Under full column rank of the long model, `olsPartialR2 d Z X < 1` holds automatically. -/
theorem olsPartialR2_lt_one_of_isUnit_det_fromCols {d : ι → ℝ} {X : Matrix ι κ ℝ}
    {Z : Matrix ι μ ℝ}
    (hlong : IsUnit (gramMatrix (Matrix.fromCols (singleCol d) (Matrix.fromCols X Z))).det) :
    olsPartialR2 d Z X < 1 := by
  obtain ⟨hXZ, hd_XZ⟩ :=
    (isUnit_det_gramMatrix_fromCols_singleCol_iff d (Matrix.fromCols X Z)).mp hlong
  exact (olsPartialR2_lt_one_iff (lt_of_lt_of_le hd_XZ (multipleOlsRSS_fromCols_le hXZ d)) Z).mpr
    hd_XZ

private lemma unpack_isUnit_det_long {d : ι → ℝ} {X : Matrix ι κ ℝ} {Z : Matrix ι μ ℝ}
    (hlong : IsUnit (gramMatrix (Matrix.fromCols (singleCol d) (Matrix.fromCols X Z))).det) :
    IsUnit (gramMatrix (Matrix.fromCols (Matrix.fromCols (singleCol d) X) Z)).det ∧
      IsUnit (gramMatrix (Matrix.fromCols (singleCol d) X)).det ∧
      IsUnit (gramMatrix (Matrix.fromCols X Z)).det ∧ IsUnit (gramMatrix X).det ∧
      IsUnit (gramMatrix (residualizeMatrix X Z)).det ∧ 0 < multipleOlsRSS X d := by
  have hXrZ : IsUnit (gramMatrix (Matrix.fromCols (Matrix.fromCols (singleCol d) X) Z)).det := by
    rwa [fromCols_assoc_eq_submatrix, isUnit_det_gramMatrix_submatrix_equiv] at hlong
  obtain ⟨hXr, _⟩ := (isUnit_det_gramMatrix_fromCols_iff _ Z).mp hXrZ
  obtain ⟨hXZ, _⟩ :=
    (isUnit_det_gramMatrix_fromCols_singleCol_iff d (Matrix.fromCols X Z)).mp hlong
  obtain ⟨hX, hZ_X⟩ := (isUnit_det_gramMatrix_fromCols_iff X Z).mp hXZ
  exact ⟨hXrZ, hXr, hXZ, hX, hZ_X, ((isUnit_det_gramMatrix_fromCols_singleCol_iff d X).mp hXr).2⟩

private noncomputable def ovbVecD (d : ι → ℝ) (X : Matrix ι κ ℝ) (Z : Matrix ι μ ℝ) : ι → ℝ :=
  residualizeMatrix X Z *ᵥ multipleOlsEstimate (residualizeMatrix X Z) (multipleOlsResidual X d) -
    olsPartialR2 d Z X • multipleOlsResidual X d

private noncomputable def ovbVecY (d : ι → ℝ) (X : Matrix ι κ ℝ) (Z : Matrix ι μ ℝ)
    (y : ι → ℝ) : ι → ℝ :=
  residualizeMatrix (Matrix.fromCols (singleCol d) X) Z *ᵥ
    multipleOlsEstimate (residualizeMatrix (Matrix.fromCols (singleCol d) X) Z) y

private noncomputable def ovbBoundVal (d : ι → ℝ) (X : Matrix ι κ ℝ) (Z : Matrix ι μ ℝ)
    (y : ι → ℝ) : ℝ :=
  √(olsPartialR2 y Z (Matrix.fromCols (singleCol d) X) * olsPartialR2 d Z X /
      (1 - olsPartialR2 d Z X)) * multipleOlsSE (Matrix.fromCols (singleCol d) X) y (Sum.inl ()) *
    √((Fintype.card ι : ℝ) - (1 + (Fintype.card κ : ℝ)))

private lemma ovbBoundVal_nonneg (d : ι → ℝ) (X : Matrix ι κ ℝ) (Z : Matrix ι μ ℝ) (y : ι → ℝ) :
    0 ≤ ovbBoundVal d X Z y :=
  mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (multipleOlsSE_nonneg _ _ _)) (Real.sqrt_nonneg _)

private lemma ovb_decomposition {d : ι → ℝ} {X : Matrix ι κ ℝ} {Z : Matrix ι μ ℝ}
    (hlong : IsUnit (gramMatrix (Matrix.fromCols (singleCol d) (Matrix.fromCols X Z))).det)
    (y : ι → ℝ) :
    (multipleOlsEstimate (Matrix.fromCols (singleCol d) X) y (Sum.inl ()) -
        multipleOlsEstimate (Matrix.fromCols (singleCol d) (Matrix.fromCols X Z)) y (Sum.inl ())) *
      multipleOlsRSS (Matrix.fromCols X Z) d = ovbVecD d X Z ⬝ᵥ ovbVecY d X Z y ∧
    (∑ i : ι, ovbVecD d X Z i ^ 2 =
      olsPartialR2 d Z X * (1 - olsPartialR2 d Z X) * multipleOlsRSS X d) ∧
    (∑ i : ι, ovbVecY d X Z y i ^ 2 = olsPartialR2 y Z (Matrix.fromCols (singleCol d) X) *
      multipleOlsRSS (Matrix.fromCols (singleCol d) X) y) := by
  obtain ⟨hXrZ, hXr, hXZ, hX, hZ_X, hd_X_pos⟩ := unpack_isUnit_det_long hlong
  set X_r := Matrix.fromCols (singleCol d) X
  have hXd := (isUnit_det_gramMatrix_fromCols_singleCol_right_iff X d).mpr ⟨hX, hd_X_pos⟩
  set d_tilde := multipleOlsResidual X d; set Z_tilde := residualizeMatrix X Z
  set θ := multipleOlsEstimate Z_tilde d_tilde
  set γ := multipleOlsEstimate (residualizeMatrix X_r Z) y
  set R2_d := olsPartialR2 d Z X; set q := ovbVecD d X Z; set u := ovbVecY d X Z y
  set b := multipleOlsEstimate X_r (Z *ᵥ γ) (Sum.inl ()); set w_tilde := Z_tilde *ᵥ γ
  have hw_tilde : w_tilde = multipleOlsResidual X (Z *ᵥ γ) := residualizeMatrix_mulVec X Z γ
  have hdiff_eq_b : multipleOlsEstimate X_r y (Sum.inl ()) -
      multipleOlsEstimate (Matrix.fromCols (singleCol d) (Matrix.fromCols X Z)) y (Sum.inl ()) =
      b := by
    rw [fromCols_assoc_eq_submatrix, multipleOlsEstimate_submatrix_equiv]
    change multipleOlsEstimate X_r y (Sum.inl ()) -
      multipleOlsEstimate (Matrix.fromCols X_r Z) y (Sum.inl (Sum.inl ())) = b
    rw [multipleOlsEstimate_fromCols_inl hXrZ y (Sum.inl ()), sub_sub_cancel]
  have hu_res : u = multipleOlsResidual (singleCol d_tilde) w_tilde := by
    change (residualizeMatrix X_r Z *ᵥ γ) = _
    rw [residualizeMatrix_mulVec, hw_tilde,
      show X_r = (Matrix.fromCols X (singleCol d)).submatrix id (Equiv.sumComm κ Unit).symm from
        fromCols_swap_eq_submatrix X (singleCol d),
      multipleOlsResidual_submatrix_equiv, multipleOlsResidual_fromCols hXd (Z *ᵥ γ),
      residualizeMatrix_singleCol]
  have hb_single : multipleOlsEstimate (singleCol d_tilde) w_tilde () = b := by
    rw [multipleOlsEstimate_singleCol_apply, hw_tilde, ← multipleOlsRSS_def]
    exact (multipleOlsEstimate_fromCols_singleCol_inl hXr (Z *ᵥ γ)).symm
  have hu_eq : u = w_tilde - b • d_tilde := by
    ext i; rw [hu_res, multipleOlsResidual_apply, singleCol_mulVec, hb_single, Pi.sub_apply]
  have hdu : d_tilde ⬝ᵥ u = 0 := by
    have hd_u : IsUnit (gramMatrix (singleCol d_tilde)).det := by
      rw [det_gramMatrix_singleCol, ← multipleOlsRSS_def, isUnit_iff_ne_zero]; exact hd_X_pos.ne'
    rw [hu_res]; simpa [Matrix.mulVec, dotProduct] using
      congrFun (transpose_mulVec_multipleOlsResidual hd_u w_tilde) ()
  set r_d := multipleOlsResidual Z_tilde d_tilde
  have hrd_Z : ∀ v : μ → ℝ, r_d ⬝ᵥ (Z_tilde *ᵥ v) = 0 := fun v ↦ by
    rw [dotProduct_comm, ← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec,
      transpose_mulVec_multipleOlsResidual hZ_X d_tilde, dotProduct_zero]
  have hrd_d : r_d ⬝ᵥ d_tilde = multipleOlsRSS (Matrix.fromCols X Z) d := by
    conv_lhs => rw [show d_tilde = Z_tilde *ᵥ θ + r_d by ext i; simp [r_d, θ]]
    rw [dotProduct_add, hrd_Z θ, zero_add, show r_d = multipleOlsResidual (Matrix.fromCols X Z) d
      from (multipleOlsResidual_fromCols hXZ d).symm, multipleOlsRSS_def]; simp [dotProduct, sq]
  have h1 : b * multipleOlsRSS (Matrix.fromCols X Z) d = q ⬝ᵥ u := by
    have hw0 : r_d ⬝ᵥ w_tilde = 0 := hrd_Z γ
    rw [show w_tilde = u + b • d_tilde by rw [hu_eq, sub_add_cancel], dotProduct_add,
      dotProduct_smul, smul_eq_mul, hrd_d] at hw0
    have hrdu : r_d ⬝ᵥ u = -((Z_tilde *ᵥ θ) ⬝ᵥ u) := by
      change (d_tilde - Z_tilde *ᵥ θ) ⬝ᵥ u = _; rw [sub_dotProduct, hdu, zero_sub]
    have hqu : q ⬝ᵥ u = (Z_tilde *ᵥ θ) ⬝ᵥ u := by
      change (Z_tilde *ᵥ θ - R2_d • d_tilde) ⬝ᵥ u = _
      rw [sub_dotProduct, smul_dotProduct, hdu, smul_zero, sub_zero]
    linarith
  have hZθ_norm : (∑ i : ι, (Z_tilde *ᵥ θ) i ^ 2) = R2_d * multipleOlsRSS X d := by
    linarith [multipleOlsRSS_eq_fromCols_add_fitted hXZ d, olsPartialR2_mul_rss hXZ d]
  have hq_norm : (∑ i : ι, q i ^ 2) = R2_d * (1 - R2_d) * multipleOlsRSS X d := by
    have hdZθ : (∑ i : ι, d_tilde i * (Z_tilde *ᵥ θ) i) = R2_d * multipleOlsRSS X d := by
      simp_rw [show ∀ i : ι, d_tilde i = (Z_tilde *ᵥ θ) i + r_d i from fun i ↦ by simp [r_d, θ],
        add_mul, Finset.sum_add_distrib, ← sq]
      have horth : (∑ i : ι, r_d i * (Z_tilde *ᵥ θ) i) = 0 := hrd_Z θ
      rw [hZθ_norm, horth, add_zero]
    have hexp : ∀ i : ι, q i ^ 2 = (Z_tilde *ᵥ θ) i ^ 2 -
        2 * R2_d * (d_tilde i * (Z_tilde *ᵥ θ) i) + R2_d ^ 2 * d_tilde i ^ 2 := fun i ↦ by
      change (Z_tilde *ᵥ θ - R2_d • d_tilde) i ^ 2 = _
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hZθ_norm, hdZθ, ← multipleOlsRSS_def]; ring
  have hu_norm : (∑ i : ι, u i ^ 2) = olsPartialR2 y Z X_r * multipleOlsRSS X_r y := by
    have hγ_res : γ = multipleOlsEstimate (residualizeMatrix X_r Z) (multipleOlsResidual X_r y) :=
      (multipleOlsEstimate_residualizeMatrix_multipleOlsResidual hXr Z y).symm
    change (∑ i : ι, (residualizeMatrix X_r Z *ᵥ γ) i ^ 2) = _; rw [hγ_res]
    linarith [multipleOlsRSS_eq_fromCols_add_fitted hXrZ y, olsPartialR2_mul_rss hXrZ y]
  rw [hdiff_eq_b]; exact ⟨h1, hq_norm, hu_norm⟩

private lemma ovb_rhs_sq {d : ι → ℝ} {X : Matrix ι κ ℝ} {Z : Matrix ι μ ℝ}
    (hlong : IsUnit (gramMatrix (Matrix.fromCols (singleCol d) (Matrix.fromCols X Z))).det)
    (hcard : 1 + Fintype.card κ + Fintype.card μ < Fintype.card ι) (y : ι → ℝ) :
    ovbBoundVal d X Z y ^ 2 * ((1 - olsPartialR2 d Z X) * multipleOlsRSS X d) ^ 2 =
      (olsPartialR2 d Z X * (1 - olsPartialR2 d Z X) * multipleOlsRSS X d) *
        (olsPartialR2 y Z (Matrix.fromCols (singleCol d) X) *
          multipleOlsRSS (Matrix.fromCols (singleCol d) X) y) := by
  obtain ⟨hXrZ, hXr, hXZ, _, _, hd_X_pos⟩ := unpack_isUnit_det_long hlong
  have hdf_pos : 0 < (Fintype.card ι : ℝ) - (1 + (Fintype.card κ : ℝ)) := by
    have hlt : 1 + Fintype.card κ < Fintype.card ι := by omega
    have hcast : (1 : ℝ) + (Fintype.card κ : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast hlt
    linarith
  have h1_sub_pos := sub_pos.mpr (olsPartialR2_lt_one_of_isUnit_det_fromCols hlong)
  change (√_ * multipleOlsSE _ y (Sum.inl ()) * √_) ^ 2 * _ = _
  rw [multipleOlsSE_fromCols_singleCol_inl hXr y, mul_pow, mul_pow,
    Real.sq_sqrt (div_nonneg (mul_nonneg (olsPartialR2_nonneg hXrZ y) (olsPartialR2_nonneg hXZ d))
      h1_sub_pos.le),
    Real.sq_sqrt (div_nonneg (multipleOlsRSS_nonneg _ y) (mul_pos hdf_pos hd_X_pos).le),
    Real.sq_sqrt hdf_pos.le]; field_simp [hdf_pos.ne', hd_X_pos.ne', h1_sub_pos.ne']

/-- Cinelli--Hazlett multivariate omitted-variable-bias bound. -/
theorem abs_sub_multipleOlsEstimate_fromCols_le {d : ι → ℝ} {X : Matrix ι κ ℝ} {Z : Matrix ι μ ℝ}
    (hlong : IsUnit (gramMatrix (Matrix.fromCols (singleCol d) (Matrix.fromCols X Z))).det)
    (hcard : 1 + Fintype.card κ + Fintype.card μ < Fintype.card ι) (y : ι → ℝ) :
    |multipleOlsEstimate (Matrix.fromCols (singleCol d) X) y (Sum.inl ()) -
        multipleOlsEstimate (Matrix.fromCols (singleCol d) (Matrix.fromCols X Z)) y (Sum.inl ())| ≤
      √(olsPartialR2 y Z (Matrix.fromCols (singleCol d) X) * olsPartialR2 d Z X /
          (1 - olsPartialR2 d Z X)) *
        multipleOlsSE (Matrix.fromCols (singleCol d) X) y (Sum.inl ()) *
        √((Fintype.card ι : ℝ) - (1 + (Fintype.card κ : ℝ))) := by
  obtain ⟨_, _, hXZ, _, _, hd_X_pos⟩ := unpack_isUnit_det_long hlong
  have h1_sub_pos := sub_pos.mpr (olsPartialR2_lt_one_of_isUnit_det_fromCols hlong)
  obtain ⟨h1, hq_norm, hu_norm⟩ := ovb_decomposition hlong y
  have hden_pos : 0 < ((1 - olsPartialR2 d Z X) * multipleOlsRSS X d) ^ 2 := by positivity
  have hsq_le : (multipleOlsEstimate (Matrix.fromCols (singleCol d) X) y (Sum.inl ()) -
      multipleOlsEstimate (Matrix.fromCols (singleCol d) (Matrix.fromCols X Z)) y (Sum.inl ())) ^
        2 ≤ ovbBoundVal d X Z y ^ 2 := by
    refine le_of_mul_le_mul_right ?_ hden_pos
    rw [ovb_rhs_sq hlong hcard y, ← mul_pow, one_sub_olsPartialR2_mul_rss hXZ d, h1, ← hq_norm,
      ← hu_norm]; simpa [dotProduct] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
  have hsqrt := Real.sqrt_le_sqrt hsq_le
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq (ovbBoundVal_nonneg d X Z y)] at hsqrt; exact hsqrt

/-- Cinelli--Hazlett exact standard-error identity for `Matrix.fromCols X Z` controls. -/
theorem multipleOlsSE_fromCols_eq {d : ι → ℝ} {X : Matrix ι κ ℝ} {Z : Matrix ι μ ℝ}
    (hlong : IsUnit (gramMatrix (Matrix.fromCols (singleCol d) (Matrix.fromCols X Z))).det)
    (hcard : 1 + Fintype.card κ + Fintype.card μ < Fintype.card ι) (y : ι → ℝ) :
    multipleOlsSE (Matrix.fromCols (singleCol d) (Matrix.fromCols X Z)) y (Sum.inl ()) =
      √((1 - olsPartialR2 y Z (Matrix.fromCols (singleCol d) X)) / (1 - olsPartialR2 d Z X)) *
        multipleOlsSE (Matrix.fromCols (singleCol d) X) y (Sum.inl ()) *
        √(((Fintype.card ι : ℝ) - (1 + (Fintype.card κ : ℝ))) /
          ((Fintype.card ι : ℝ) - (1 + (Fintype.card κ : ℝ)) - (Fintype.card μ : ℝ))) := by
  obtain ⟨hXrZ, hXr, hXZ, _, _, hd_X_pos⟩ := unpack_isUnit_det_long hlong
  set X_r := Matrix.fromCols (singleCol d) X
  set df : ℝ := (Fintype.card ι : ℝ) - (1 + (Fintype.card κ : ℝ))
  set m : ℝ := (Fintype.card μ : ℝ)
  have hdfm_pos : 0 < df - m := by
    have hcast : (1 : ℝ) + (Fintype.card κ : ℝ) + (Fintype.card μ : ℝ) < (Fintype.card ι : ℝ) := by
      exact_mod_cast hcard
    dsimp only [df, m]; linarith
  have hdf_pos : 0 < df := by have hm_nn : 0 ≤ m := Nat.cast_nonneg _; linarith
  have h1_sub_d_pos := sub_pos.mpr (olsPartialR2_lt_one_of_isUnit_det_fromCols hlong)
  have h1_sub_y_nn := sub_nonneg.mpr (olsPartialR2_le_one y Z X_r)
  have hrss_long : multipleOlsRSS (Matrix.fromCols (singleCol d) (Matrix.fromCols X Z)) y =
      (1 - olsPartialR2 y Z X_r) * multipleOlsRSS X_r y := by
    rw [fromCols_assoc_eq_submatrix, multipleOlsRSS_submatrix_equiv]
    exact (one_sub_olsPartialR2_mul_rss hXrZ y).symm
  have hcard_sum : (Fintype.card ι : ℝ) - (1 + (Fintype.card (κ ⊕ μ) : ℝ)) = df - m := by
    rw [Fintype.card_sum, Nat.cast_add]; dsimp only [df, m]; ring
  rw [multipleOlsSE_fromCols_singleCol_inl hlong y, hrss_long,
    (one_sub_olsPartialR2_mul_rss hXZ d).symm, hcard_sum,
    multipleOlsSE_fromCols_singleCol_inl hXr y,
    ← Real.sqrt_mul (div_nonneg h1_sub_y_nn h1_sub_d_pos.le),
    ← Real.sqrt_mul (mul_nonneg (div_nonneg h1_sub_y_nn h1_sub_d_pos.le)
      (div_nonneg (multipleOlsRSS_nonneg X_r y) (mul_pos hdf_pos hd_X_pos).le))]
  congr 1; dsimp only [df, m] at hdf_pos hdfm_pos ⊢
  field_simp [h1_sub_d_pos.ne', hdf_pos.ne', hdfm_pos.ne', hd_X_pos.ne']

/-- Cinelli--Hazlett single-covariate exact omitted-variable-bias equality. -/
theorem abs_sub_multipleOlsEstimate_fromCols_singleCol_eq {d z : ι → ℝ} {X : Matrix ι κ ℝ} (hlong :
    IsUnit (gramMatrix (Matrix.fromCols (singleCol d) (Matrix.fromCols X (singleCol z)))).det)
    (hcard : 1 + Fintype.card κ + 1 < Fintype.card ι) (y : ι → ℝ) :
    |multipleOlsEstimate (Matrix.fromCols (singleCol d) X) y (Sum.inl ()) -
        multipleOlsEstimate (Matrix.fromCols (singleCol d) (Matrix.fromCols X (singleCol z))) y
          (Sum.inl ())| = √(olsPartialR2 y (singleCol z) (Matrix.fromCols (singleCol d) X) *
          olsPartialR2 d (singleCol z) X / (1 - olsPartialR2 d (singleCol z) X)) *
        multipleOlsSE (Matrix.fromCols (singleCol d) X) y (Sum.inl ()) *
        √((Fintype.card ι : ℝ) - (1 + (Fintype.card κ : ℝ))) := by
  obtain ⟨_, _, hXz, hX, _, hd_X_pos⟩ := unpack_isUnit_det_long hlong
  obtain ⟨_, hz_X_pos⟩ := (isUnit_det_gramMatrix_fromCols_singleCol_right_iff X z).mp hXz
  have hXd := (isUnit_det_gramMatrix_fromCols_singleCol_right_iff X d).mpr ⟨hX, hd_X_pos⟩
  have h1_sub_pos := sub_pos.mpr (olsPartialR2_lt_one_of_isUnit_det_fromCols hlong)
  obtain ⟨h1, hq_norm, hu_norm⟩ := ovb_decomposition hlong y
  set X_r := Matrix.fromCols (singleCol d) X; set z_check := multipleOlsResidual X_r z
  set d_tilde := multipleOlsResidual X d; set z_tilde := multipleOlsResidual X z
  set θ := multipleOlsEstimate (residualizeMatrix X (singleCol z)) d_tilde
  set γ := multipleOlsEstimate (residualizeMatrix X_r (singleCol z)) y
  have hz_check_eq : z_check = z_tilde -
      ((∑ i : ι, d_tilde i * z_tilde i) / multipleOlsRSS X d) • d_tilde := by
    ext i; change multipleOlsResidual X_r z i = _
    rw [show X_r = (Matrix.fromCols X (singleCol d)).submatrix id (Equiv.sumComm κ Unit).symm from
        fromCols_swap_eq_submatrix X (singleCol d),
      multipleOlsResidual_submatrix_equiv, multipleOlsResidual_fromCols hXd z,
      residualizeMatrix_singleCol, multipleOlsResidual_apply, singleCol_mulVec,
      multipleOlsEstimate_singleCol_apply, multipleOlsRSS_def, Pi.sub_apply]
  have hq_eq : ovbVecD d X (singleCol z) = θ () • z_check := by
    have hθ_val : θ () = (∑ i : ι, z_tilde i * d_tilde i) / multipleOlsRSS X z := by
      change multipleOlsEstimate (residualizeMatrix X (singleCol z)) d_tilde () = _
      rw [residualizeMatrix_singleCol, multipleOlsEstimate_singleCol_apply, multipleOlsRSS_def]
    ext i; change (residualizeMatrix X (singleCol z) *ᵥ θ -
      olsPartialR2 d (singleCol z) X • d_tilde) i = _
    simp only [residualizeMatrix_singleCol, singleCol_mulVec, hz_check_eq, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, hθ_val, show (∑ i : ι, z_tilde i * d_tilde i) =
        ∑ i : ι, d_tilde i * z_tilde i from Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _,
      olsPartialR2_singleCol hXz hd_X_pos]
    dsimp only [d_tilde, z_tilde]; field_simp [hd_X_pos.ne', hz_X_pos.ne']
  have hu_eq : ovbVecY d X (singleCol z) y = γ () • z_check := by
    change residualizeMatrix X_r (singleCol z) *ᵥ γ = _
    rw [residualizeMatrix_singleCol, singleCol_mulVec]
  have hcs_eq : (ovbVecD d X (singleCol z) ⬝ᵥ ovbVecY d X (singleCol z) y) ^ 2 =
      (∑ i : ι, ovbVecD d X (singleCol z) i ^ 2) *
        (∑ i : ι, ovbVecY d X (singleCol z) y i ^ 2) := by
    simp only [hq_eq, hu_eq, dotProduct, Pi.smul_apply, smul_eq_mul]
    rw [show (∑ i : ι, θ () * z_check i * (γ () * z_check i)) = θ () * γ () * ∑ i : ι, z_check i ^ 2
      by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    simp_rw [mul_pow, ← Finset.mul_sum]; ring
  have hcard' : 1 + Fintype.card κ + Fintype.card Unit < Fintype.card ι := by simpa using hcard
  have hsq_eq : (multipleOlsEstimate X_r y (Sum.inl ()) -
      multipleOlsEstimate (Matrix.fromCols (singleCol d) (Matrix.fromCols X (singleCol z))) y
        (Sum.inl ())) ^ 2 = ovbBoundVal d X (singleCol z) y ^ 2 := by
    apply mul_right_cancel₀
      (by positivity : ((1 - olsPartialR2 d (singleCol z) X) * multipleOlsRSS X d) ^ 2 ≠ 0)
    rw [ovb_rhs_sq hlong hcard' y, ← mul_pow, one_sub_olsPartialR2_mul_rss hXz d, h1, hcs_eq,
      hq_norm, hu_norm]
  have hsqrt := congrArg Real.sqrt hsq_eq
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq (ovbBoundVal_nonneg d X (singleCol z) y)] at hsqrt
  exact hsqrt

/-- Cinelli--Hazlett single-covariate exact standard-error identity for adjoining `singleCol z`. -/
theorem multipleOlsSE_fromCols_singleCol_eq {d z : ι → ℝ} {X : Matrix ι κ ℝ} (hlong :
    IsUnit (gramMatrix (Matrix.fromCols (singleCol d) (Matrix.fromCols X (singleCol z)))).det)
    (hcard : 1 + Fintype.card κ + 1 < Fintype.card ι) (y : ι → ℝ) :
    multipleOlsSE (Matrix.fromCols (singleCol d) (Matrix.fromCols X (singleCol z))) y
        (Sum.inl ()) = √((1 - olsPartialR2 y (singleCol z) (Matrix.fromCols (singleCol d) X)) /
          (1 - olsPartialR2 d (singleCol z) X)) *
        multipleOlsSE (Matrix.fromCols (singleCol d) X) y (Sum.inl ()) *
        √(((Fintype.card ι : ℝ) - (1 + (Fintype.card κ : ℝ))) /
          ((Fintype.card ι : ℝ) - (1 + (Fintype.card κ : ℝ)) - 1)) := by
  simpa using multipleOlsSE_fromCols_eq hlong
    (by simpa using hcard : 1 + Fintype.card κ + Fintype.card Unit < Fintype.card ι) y
end PartitionedTheory
/-! ### Concrete Full-Rank `Fin 5` Partitioned OLS and OVB Witness -/
/- Concrete full-rank `Fin 5` regression witness verifying `HasIntercept`, Frisch--Waugh--Lovell,
strictly positive omitted variable bias (`|5 - 3| = 2`), interior partial $R^2 \in (0, 1)$, and
both single-covariate Cinelli--Hazlett OVB exact identities. -/
example :
    let X : Matrix (Fin 5) Unit ℝ := singleCol (fun _ ↦ 1)
    let d : Fin 5 → ℝ := ![-2, -1, 0, 1, 2]; let z : Fin 5 → ℝ := ![-1, 0, 1, -2, 2]
    let y : Fin 5 → ℝ := ![-10, -5, 6, -7, 16]; let X_r := Matrix.fromCols (singleCol d) X
    let X_long := Matrix.fromCols (singleCol d) (Matrix.fromCols X (singleCol z))
    HasIntercept X ∧ IsUnit (gramMatrix X_long).det ∧ multipleOlsEstimate X_r y (Sum.inl ()) = 5 ∧
      multipleOlsEstimate (residualizeMatrix X (singleCol d)) (multipleOlsResidual X y) () = 5 ∧
      multipleOlsEstimate X_long y (Sum.inl ()) = 3 ∧
      olsPartialR2 d (singleCol z) X = 4 / 25 ∧ 0 < olsPartialR2 y (singleCol z) X_r ∧
      |multipleOlsEstimate X_r y (Sum.inl ()) - multipleOlsEstimate X_long y (Sum.inl ())| =
        √(olsPartialR2 y (singleCol z) X_r * olsPartialR2 d (singleCol z) X /
            (1 - olsPartialR2 d (singleCol z) X)) * multipleOlsSE X_r y (Sum.inl ()) * √3 ∧
      multipleOlsSE X_long y (Sum.inl ()) =
        √((1 - olsPartialR2 y (singleCol z) X_r) / (1 - olsPartialR2 d (singleCol z) X)) *
          multipleOlsSE X_r y (Sum.inl ()) * √(3 / 2) := by
  intro X d z y X_r X_long
  have hX_unit : IsUnit (gramMatrix X).det := by
    rw [det_gramMatrix_singleCol, isUnit_iff_ne_zero]; simp
  have hres_zero : ∀ v : Fin 5 → ℝ, (∑ i : Fin 5, v i) = 0 → multipleOlsResidual X v = v := by
    intro v hv
    have hest : multipleOlsEstimate X v () = 0 := by
      rw [multipleOlsEstimate_singleCol_apply,
        show (∑ i : Fin 5, (1 : ℝ) * v i) = ∑ i : Fin 5, v i by simp only [one_mul], hv, zero_div]
    ext i
    rw [multipleOlsResidual_apply, singleCol_mulVec, hest, zero_smul, Pi.zero_apply, sub_zero]
  have hd_res := hres_zero d (by simp [d, Fin.sum_univ_five])
  have hz_res := hres_zero z (by simp [z, Fin.sum_univ_five])
  have hy_res := hres_zero y (by simp [y, Fin.sum_univ_five]; norm_num)
  have hrss_d : multipleOlsRSS X d = 10 := by
    rw [multipleOlsRSS_def, hd_res]; simp [d, Fin.sum_univ_five]; norm_num
  have hrss_z : multipleOlsRSS X z = 10 := by
    rw [multipleOlsRSS_def, hz_res]; simp [z, Fin.sum_univ_five]; norm_num
  have hXz_unit : IsUnit (gramMatrix (Matrix.fromCols X (singleCol z))).det :=
    (isUnit_det_gramMatrix_fromCols_singleCol_right_iff X z).mpr ⟨hX_unit, by linarith⟩
  have hR2_d : olsPartialR2 d (singleCol z) X = 4 / 25 := by
    rw [olsPartialR2_singleCol hXz_unit (by linarith), hd_res, hz_res, hrss_d, hrss_z]
    simp [d, z, Fin.sum_univ_five]; norm_num
  have hrss_XZ_d : multipleOlsRSS (Matrix.fromCols X (singleCol z)) d = 42 / 5 := by
    have h := (one_sub_olsPartialR2_mul_rss hXz_unit d).symm; rw [hR2_d, hrss_d] at h; linarith
  have hlong_unit : IsUnit (gramMatrix X_long).det :=
    (isUnit_det_gramMatrix_fromCols_singleCol_iff d _).mpr ⟨hXz_unit, by linarith⟩
  have hXr_unit : IsUnit (gramMatrix X_r).det :=
    (isUnit_det_gramMatrix_fromCols_singleCol_iff d X).mpr ⟨hX_unit, by linarith⟩
  have hest_short : multipleOlsEstimate X_r y (Sum.inl ()) = 5 := by
    rw [multipleOlsEstimate_fromCols_singleCol_inl hXr_unit y, hd_res, hy_res, hrss_d]
    simp [d, y, Fin.sum_univ_five]; norm_num
  have hfwl :
      multipleOlsEstimate (residualizeMatrix X (singleCol d)) (multipleOlsResidual X y) () = 5 := by
    rw [residualizeMatrix_singleCol, multipleOlsEstimate_singleCol_apply, hd_res, hy_res]
    simp [d, y, Fin.sum_univ_five]; norm_num
  have hest_long : multipleOlsEstimate X_long y (Sum.inl ()) = 3 := by
    let β₀ : Unit ⊕ (Unit ⊕ Unit) → ℝ := Sum.elim (fun _ ↦ 3) (Sum.elim (fun _ ↦ 0) (fun _ ↦ 5))
    let e : Fin 5 → ℝ := ![1, -2, 1, 0, 0]
    have hy_decomp : y = X_long *ᵥ β₀ + e := by
      ext i; fin_cases i <;> simp [y, X_long, X, d, z, β₀, e] <;> norm_num
    have he_orth : X_longᵀ *ᵥ e = 0 := by
      ext (u | (u | u))
      · simp [X_long, X, d, z, e, Matrix.mulVec, dotProduct, Fin.sum_univ_five]
      · simp [X_long, X, d, z, e, Matrix.mulVec, dotProduct, Fin.sum_univ_five]; norm_num
      · simp [X_long, X, d, z, e, Matrix.mulVec, dotProduct, Fin.sum_univ_five]
    rw [hy_decomp, multipleOlsEstimate_mulVec_add hlong_unit β₀ e,
      show multipleOlsEstimate X_long e = 0 by
        rw [multipleOlsEstimate_def, he_orth, Matrix.mulVec_zero], add_zero]; rfl
  have hcard : 1 + Fintype.card Unit + 1 < Fintype.card (Fin 5) := by decide
  have hovb_eq := abs_sub_multipleOlsEstimate_fromCols_singleCol_eq hlong_unit hcard y
  have hse_eq := multipleOlsSE_fromCols_singleCol_eq hlong_unit hcard y
  rw [show ((Fintype.card (Fin 5) : ℝ) - (1 + (Fintype.card Unit : ℝ))) = 3 by norm_num] at hovb_eq
  rw [show ((Fintype.card (Fin 5) : ℝ) - (1 + (Fintype.card Unit : ℝ)) - 1) = 2 by norm_num,
    show ((Fintype.card (Fin 5) : ℝ) - (1 + (Fintype.card Unit : ℝ))) = 3 by norm_num] at hse_eq
  have hR2_y_pos : 0 < olsPartialR2 y (singleCol z) X_r := by
    by_contra hle
    have h0 := le_antisymm (not_lt.mp hle)
      (olsPartialR2_nonneg (unpack_isUnit_det_long hlong_unit).1 y)
    have habs : |multipleOlsEstimate X_r y (Sum.inl ()) -
        multipleOlsEstimate X_long y (Sum.inl ())| = 2 := by rw [hest_short, hest_long]; norm_num
    change |multipleOlsEstimate X_r y (Sum.inl ()) - multipleOlsEstimate X_long y (Sum.inl ())| =
      √(olsPartialR2 y (singleCol z) X_r * olsPartialR2 d (singleCol z) X /
          (1 - olsPartialR2 d (singleCol z) X)) * multipleOlsSE X_r y (Sum.inl ()) * √3 at hovb_eq
    rw [habs, h0] at hovb_eq; norm_num at hovb_eq
  exact ⟨hasIntercept_singleCol_one, hlong_unit, hest_short, hfwl, hest_long, hR2_d, hR2_y_pos,
    hovb_eq, hse_eq⟩
end ProbabilityTheory
