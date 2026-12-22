/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.LinearModel.PartitionedOLS

/-!
# Uncentered Correlation, OLS Projection Determination, and Confounding Intervals

This module develops finite-sample sensitivity analysis and regression confounding-interval theory
on arbitrary finite observation and covariate index types `[Fintype ι]` and `[Fintype κ]`,
implementing the projection representation and constant-time box optimization of Knaeble, Osting,
and Abramson (*Regression Analysis of Unmeasured Confounding*, Epidemiologic Methods, 2020) in
`ProbabilityTheory`. All results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `ProbabilityTheory.uncenteredCorr`: uncentered cosine correlation between vectors in `ι → ℝ`.
- `ProbabilityTheory.olsProjR2`, `ProbabilityTheory.olsProjCorr`: OLS uncentered projection
  coefficient of determination $R^2_{X, y}$ and fitted-projection correlation $\hat{\rho}_{u,v}(X)$.
- `ProbabilityTheory.confoundingUpperEnvelope`, `ProbabilityTheory.confoundingLowerEnvelope`,
  `ProbabilityTheory.confoundingCritPointUpper`, `ProbabilityTheory.confoundingCritPointLower`,
  `ProbabilityTheory.confoundingUpperFactor`, `ProbabilityTheory.confoundingLowerFactor`:
  one-dimensional rational envelopes, clamped interior critical points, and constant-time upper
  and lower box optimization factors.
- `ProbabilityTheory.confoundingLowerBound`, `ProbabilityTheory.confoundingUpperBound`:
  subset-model regression confounding interval endpoints.

## Main results

- `ProbabilityTheory.abs_uncenteredCorr_le_one`,
  `ProbabilityTheory.empiricalCorrelation_eq_uncenteredCorr_of_sum_eq_zero`: Cauchy--Schwarz unit
  bound and coincidence with `empiricalCorrelation` on zero-sum vectors.
- `ProbabilityTheory.olsProjR2_nonneg`, `ProbabilityTheory.olsProjR2_le_one`,
  `ProbabilityTheory.olsProjR2_lt_one_of_isUnit_det`, `ProbabilityTheory.olsProjR2_fromCols_eq_add`,
  `ProbabilityTheory.olsProjR2_submatrix_mono`, `ProbabilityTheory.olsProjR2_submatrix_le`,
  `ProbabilityTheory.abs_olsProjCorr_le_one`: unit bounds, block additive decomposition,
  column-subset monotonicity, and projection correlation bound.
- `ProbabilityTheory.multipleOlsEstimate_fromCols_singleCol_eq_sensitivity`: Knaeble--Osting--
  Abramson Proposition 1.1 sensitivity representation of the single-regressor OLS slope.
- `ProbabilityTheory.confoundingLowerFactor_le_and_le_confoundingUpperFactor`,
  `ProbabilityTheory.exists_mem_box_eq_confoundingUpperFactor`,
  `ProbabilityTheory.exists_mem_box_eq_confoundingLowerFactor`: Proposition 2.2 constant-time box
  extrema and sharpness on $[0, \overline{R}_x] \times [0, \overline{R}_y] \times [-1, 1]$.
- `ProbabilityTheory.confoundingLowerBound_le_multipleOlsEstimate`,
  `ProbabilityTheory.multipleOlsEstimate_le_confoundingUpperBound`: universal confounding interval
  bounds across all control column subsets `S : Finset κ`.

## References

- B. Knaeble, B. Osting, and M. A. Abramson, *Regression analysis of unmeasured confounding*,
  Epidemiologic Methods (2020), `doi:10.1515/em-2019-0028`.
- G. A. F. Seber and A. J. Lee, *Linear Regression Analysis*, John Wiley & Sons, Hoboken, NJ,
  2003, `doi:10.1002/9780471722199`.
- J. D. Angrist and J.-S. Pischke, *Mostly Harmless Econometrics*, Princeton University Press,
  2009, `doi:10.1515/9781400829828`.
* Brian Knaeble, R. Mitchell Hughes, George Rudolph, Mark A. Abramson, Daniel Razo, *Branch and
  Bound to Assess Stability of Regression Coefficients in Uncertain Models*, arXiv:2408.09634
  (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix

namespace ProbabilityTheory

/-! ### Uncentered Cosine Correlation and OLS Projection Determination -/

section UncenteredCorrAndProjR2

variable {ι κ : Type*} [Fintype ι]

private lemma sum_sq_nonneg (u : ι → ℝ) : 0 ≤ ∑ i : ι, u i ^ 2 :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma sum_sq_eq_zero_iff (u : ι → ℝ) : (∑ i : ι, u i ^ 2) = 0 ↔ u = 0 := by
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp [funext_iff]

private lemma sum_mul_eq_sqrt_mul_sqrt_mul_corr_aux (u v : ι → ℝ) :
    ∑ i : ι, u i * v i =
      √(∑ i : ι, u i ^ 2) * √(∑ i : ι, v i ^ 2) *
        ((∑ i : ι, u i * v i) / (√(∑ i : ι, u i ^ 2) * √(∑ i : ι, v i ^ 2))) := by
  by_cases hd : √(∑ i : ι, u i ^ 2) * √(∑ i : ι, v i ^ 2) = 0
  · have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) u v
    have hprod0 : (∑ i : ι, u i ^ 2) * (∑ i : ι, v i ^ 2) = 0 := by
      rcases mul_eq_zero.mp hd with hu0 | hv0
      · rw [(Real.sqrt_eq_zero (sum_sq_nonneg u)).mp hu0, zero_mul]
      · rw [(Real.sqrt_eq_zero (sum_sq_nonneg v)).mp hv0, mul_zero]
    rw [hprod0] at hcs
    have huv0 : ∑ i : ι, u i * v i = 0 :=
      sq_eq_zero_iff.mp (le_antisymm hcs (sq_nonneg _))
    rw [huv0, hd, zero_mul]
  · exact (mul_div_cancel₀ _ hd).symm

/-- Uncentered cosine correlation $(\sum_i u_i v_i) / (\sqrt{\sum_i u_i^2}\,\sqrt{\sum_i v_i^2})$,
totalized to $0$ when either vector vanishes. -/
noncomputable def uncenteredCorr (u v : ι → ℝ) : ℝ :=
  (∑ i : ι, u i * v i) / (√(∑ i : ι, u i ^ 2) * √(∑ i : ι, v i ^ 2))

/-- Unfolding lemma for `uncenteredCorr`. -/
lemma uncenteredCorr_def (u v : ι → ℝ) :
    uncenteredCorr u v =
      (∑ i : ι, u i * v i) / (√(∑ i : ι, u i ^ 2) * √(∑ i : ι, v i ^ 2)) := by rfl

/-- Symmetry of `uncenteredCorr`. -/
theorem uncenteredCorr_comm (u v : ι → ℝ) : uncenteredCorr u v = uncenteredCorr v u := by
  rw [uncenteredCorr_def, uncenteredCorr_def, mul_comm √(∑ i : ι, u i ^ 2)]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Cauchy--Schwarz unit bound `|uncenteredCorr u v| ≤ 1`. -/
theorem abs_uncenteredCorr_le_one (u v : ι → ℝ) : |uncenteredCorr u v| ≤ 1 := by
  rw [uncenteredCorr_def]
  set d : ℝ := √(∑ i : ι, u i ^ 2) * √(∑ i : ι, v i ^ 2)
  have hd_nonneg : 0 ≤ d := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rcases eq_or_lt_of_le hd_nonneg with hd0 | hd_pos
  · rw [← hd0, div_zero, abs_zero]; exact zero_le_one
  · rw [abs_div, abs_of_pos hd_pos, div_le_one hd_pos]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) u v
    have hsq : (∑ i : ι, u i * v i) ^ 2 ≤ d ^ 2 := by
      dsimp [d]
      rw [mul_pow, Real.sq_sqrt (sum_sq_nonneg u), Real.sq_sqrt (sum_sq_nonneg v)]
      exact hcs
    exact abs_le_of_sq_le_sq hsq hd_nonneg

/-- Lower unit bound `-1 ≤ uncenteredCorr u v`. -/
theorem neg_one_le_uncenteredCorr (u v : ι → ℝ) : -1 ≤ uncenteredCorr u v :=
  (abs_le.mp (abs_uncenteredCorr_le_one u v)).1

/-- Upper unit bound `uncenteredCorr u v ≤ 1`. -/
theorem uncenteredCorr_le_one (u v : ι → ℝ) : uncenteredCorr u v ≤ 1 :=
  (abs_le.mp (abs_uncenteredCorr_le_one u v)).2

/-- On zero-sum vectors `u` and `v`, `empiricalCorrelation u v` coincides with
`uncenteredCorr u v`. -/
theorem empiricalCorrelation_eq_uncenteredCorr_of_sum_eq_zero {u v : ι → ℝ}
    (hu : ∑ i : ι, u i = 0) (hv : ∑ i : ι, v i = 0) :
    empiricalCorrelation u v = uncenteredCorr u v := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [uncenteredCorr_def]
  · have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hcard_ne : (Fintype.card ι : ℝ) ≠ 0 := hcard_pos.ne'
    have hmean_u : sampleMean u = 0 := by rw [sampleMean_apply, hu, zero_div]
    have hmean_v : sampleMean v = 0 := by rw [sampleMean_apply, hv, zero_div]
    have hcu : centerVec u = u := by ext i; rw [centerVec_apply, hmean_u, sub_zero]
    have hcv : centerVec v = v := by ext i; rw [centerVec_apply, hmean_v, sub_zero]
    have hcov : sampleCovariance u v = (∑ i : ι, u i * v i) / (Fintype.card ι : ℝ) := by
      rw [sampleCovariance_eq_sum_centerVec, hcu, hcv]
    have hsdu : sampleStdDev u = √(∑ i : ι, u i ^ 2) / √(Fintype.card ι : ℝ) := by
      rw [sampleStdDev_def, sampleVariance_def, sampleCentralMoment_eq_sum_centerVec, hcu,
        Real.sqrt_div (sum_sq_nonneg u)]
    have hsdv : sampleStdDev v = √(∑ i : ι, v i ^ 2) / √(Fintype.card ι : ℝ) := by
      rw [sampleStdDev_def, sampleVariance_def, sampleCentralMoment_eq_sum_centerVec, hcv,
        Real.sqrt_div (sum_sq_nonneg v)]
    rw [empiricalCorrelation_def, hcov, hsdu, hsdv, div_mul_div_comm,
      Real.mul_self_sqrt hcard_pos.le, div_div_div_cancel_right₀ hcard_ne, uncenteredCorr_def]

variable [Fintype κ] [DecidableEq κ]

/-- Uncentered OLS projection coefficient of determination
$R^2_{X, y} = (\sum_i (X \hat{\beta}(X, y))_i^2) / (\sum_i y_i^2)$, totalized to $0$ when
$y = 0$. -/
noncomputable def olsProjR2 (X : Matrix ι κ ℝ) (y : ι → ℝ) : ℝ :=
  (∑ i : ι, (X *ᵥ multipleOlsEstimate X y) i ^ 2) / (∑ i : ι, y i ^ 2)

/-- Unfolding lemma for `olsProjR2`. -/
lemma olsProjR2_def (X : Matrix ι κ ℝ) (y : ι → ℝ) :
    olsProjR2 X y = (∑ i : ι, (X *ᵥ multipleOlsEstimate X y) i ^ 2) / (∑ i : ι, y i ^ 2) := by rfl

/-- With an empty covariate index type, `olsProjR2 X y = 0`. -/
@[simp]
theorem olsProjR2_of_isEmpty [IsEmpty κ] (X : Matrix ι κ ℝ) (y : ι → ℝ) :
    olsProjR2 X y = 0 := by
  simp [olsProjR2_def, Matrix.mulVec, dotProduct]

/-- Unconditional nonnegativity of `olsProjR2 X y`. -/
theorem olsProjR2_nonneg (X : Matrix ι κ ℝ) (y : ι → ℝ) : 0 ≤ olsProjR2 X y :=
  div_nonneg (sum_sq_nonneg _) (sum_sq_nonneg _)

/-- Under full column rank `IsUnit (gramMatrix X).det`, `olsProjR2 X y ≤ 1`. -/
theorem olsProjR2_le_one {X : Matrix ι κ ℝ} (hX : IsUnit (gramMatrix X).det) (y : ι → ℝ) :
    olsProjR2 X y ≤ 1 := by
  rw [olsProjR2_def]
  rcases eq_or_lt_of_le (sum_sq_nonneg y) with hy0 | hy_pos
  · rw [← hy0, div_zero]; exact zero_le_one
  · rw [div_le_one hy_pos]
    have hpyth := sum_sq_eq_sum_sq_fitted_add_olsObjective hX y
    have hnonneg := olsObjective_nonneg X y (multipleOlsEstimate X y)
    linarith

/-- Under full column rank of `[d  X]`, `olsProjR2 X d < 1`. -/
theorem olsProjR2_lt_one_of_isUnit_det {d : ι → ℝ} {X : Matrix ι κ ℝ}
    (hdX : IsUnit (gramMatrix (Matrix.fromCols (singleCol d) X)).det) :
    olsProjR2 X d < 1 := by
  obtain ⟨hX, hrss⟩ := (isUnit_det_gramMatrix_fromCols_singleCol_iff d X).mp hdX
  have hpyth := sum_sq_eq_sum_sq_fitted_add_olsObjective hX d
  rw [olsObjective_multipleOlsEstimate, ← multipleOlsRSS_def] at hpyth
  have hd_pos : 0 < ∑ i : ι, d i ^ 2 := by
    have : 0 ≤ ∑ i : ι, (X *ᵥ multipleOlsEstimate X d) i ^ 2 := sum_sq_nonneg _
    linarith
  rw [olsProjR2_def, div_lt_one hd_pos]; linarith

/-- Reindexing columns of `X` along an equivalence `e : κ₁ ≃ κ₂` preserves `olsProjR2`. -/
theorem olsProjR2_submatrix_equiv {κ₁ κ₂ : Type*} [Fintype κ₁] [DecidableEq κ₁]
    [Fintype κ₂] [DecidableEq κ₂] (e : κ₁ ≃ κ₂) (X : Matrix ι κ₁ ℝ) (y : ι → ℝ) :
    olsProjR2 (X.submatrix id e.symm) y = olsProjR2 X y := by
  rw [olsProjR2_def, olsProjR2_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq,
    multipleOlsEstimate_submatrix_equiv]
  exact e.symm.sum_comp fun k ↦ X i k * multipleOlsEstimate X y k

omit [Fintype ι] in
private lemma mulVec_extendByZero_submatrix (Z : Matrix ι κ ℝ) (S : Finset κ) (u : S → ℝ) :
    Z *ᵥ (fun k ↦ if hk : k ∈ S then u ⟨k, hk⟩ else 0) =
      Z.submatrix id (Subtype.val : S → κ) *ᵥ u := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
  rw [← Finset.sum_subset (Finset.subset_univ S) fun k _ hk ↦ by simp [hk],
    ← Finset.sum_coe_sort S]
  exact Finset.sum_congr rfl fun x _ ↦ by simp [x.property]

/-- Full column rank is hereditary under restriction to any column finset `S : Finset κ`. -/
theorem isUnit_det_gramMatrix_submatrix_subtype {Z : Matrix ι κ ℝ}
    (hZ : IsUnit (gramMatrix Z).det) (S : Finset κ) :
    IsUnit (gramMatrix (Z.submatrix id (Subtype.val : S → κ))).det := by
  rw [isUnit_det_gramMatrix_iff_injective] at hZ ⊢
  intro u₁ u₂ hu
  let v₁ : κ → ℝ := fun k ↦ if hk : k ∈ S then u₁ ⟨k, hk⟩ else 0
  let v₂ : κ → ℝ := fun k ↦ if hk : k ∈ S then u₂ ⟨k, hk⟩ else 0
  have hv₁ : Z *ᵥ v₁ = Z.submatrix id (Subtype.val : S → κ) *ᵥ u₁ :=
    mulVec_extendByZero_submatrix Z S u₁
  have hv₂ : Z *ᵥ v₂ = Z.submatrix id (Subtype.val : S → κ) *ᵥ u₂ :=
    mulVec_extendByZero_submatrix Z S u₂
  have hv : v₁ = v₂ := hZ (hv₁.trans (hu.trans hv₂.symm))
  ext ⟨k, hk⟩
  simpa [v₁, v₂, hk] using congrFun hv k

/-- Block additive decomposition of `olsProjR2` across `Matrix.fromCols X Z`:
$$R^2_{[X \;\; Z], y} = R^2_{X, y} + R^2_{M_X Z, y}.$$ -/
theorem olsProjR2_fromCols_eq_add {μ : Type*} [Fintype μ] [DecidableEq μ]
    {X : Matrix ι κ ℝ} {Z : Matrix ι μ ℝ}
    (hXZ : IsUnit (gramMatrix (Matrix.fromCols X Z)).det) (y : ι → ℝ) :
    olsProjR2 (Matrix.fromCols X Z) y =
      olsProjR2 X y + olsProjR2 (residualizeMatrix X Z) y := by
  obtain ⟨hX, _⟩ := (isUnit_det_gramMatrix_fromCols_iff X Z).mp hXZ
  have h1 := sum_sq_eq_sum_sq_fitted_add_olsObjective hX y
  have h2 := sum_sq_eq_sum_sq_fitted_add_olsObjective hXZ y
  rw [olsObjective_multipleOlsEstimate, ← multipleOlsRSS_def] at h1 h2
  have hdiff := multipleOlsRSS_eq_fromCols_add_fitted hXZ y
  rw [multipleOlsEstimate_residualizeMatrix_multipleOlsResidual hX Z y] at hdiff
  have hfit :
      ∑ i : ι, (Matrix.fromCols X Z *ᵥ multipleOlsEstimate (Matrix.fromCols X Z) y) i ^ 2 =
        ∑ i : ι, (X *ᵥ multipleOlsEstimate X y) i ^ 2 +
          ∑ i : ι, (residualizeMatrix X Z *ᵥ
            multipleOlsEstimate (residualizeMatrix X Z) y) i ^ 2 := by
    linarith
  rw [olsProjR2_def, olsProjR2_def, olsProjR2_def, hfit, add_div]

/-- Monotonicity of `olsProjR2` under adjoining predictors `Z`. -/
theorem olsProjR2_le_fromCols {μ : Type*} [Fintype μ] [DecidableEq μ]
    {X : Matrix ι κ ℝ} {Z : Matrix ι μ ℝ}
    (hXZ : IsUnit (gramMatrix (Matrix.fromCols X Z)).det) (y : ι → ℝ) :
    olsProjR2 X y ≤ olsProjR2 (Matrix.fromCols X Z) y := by
  rw [olsProjR2_fromCols_eq_add hXZ y]
  exact le_add_of_nonneg_right (olsProjR2_nonneg _ y)

/-- Column-subset monotonicity `olsProjR2 (Z.submatrix id Subtype.val) y ≤ olsProjR2 Z y`. -/
theorem olsProjR2_submatrix_le {Z : Matrix ι κ ℝ} (hZ : IsUnit (gramMatrix Z).det)
    (S : Finset κ) (y : ι → ℝ) :
    olsProjR2 (Z.submatrix id (Subtype.val : S → κ)) y ≤ olsProjR2 Z y := by
  set Z_S := Z.submatrix id (Subtype.val : S → κ)
  have hZS : IsUnit (gramMatrix Z_S).det := isUnit_det_gramMatrix_submatrix_subtype hZ S
  set β_S := multipleOlsEstimate Z_S y
  let u : κ → ℝ := fun k ↦ if hk : k ∈ S then β_S ⟨k, hk⟩ else 0
  have hZu : Z *ᵥ u = Z_S *ᵥ β_S := mulVec_extendByZero_submatrix Z S β_S
  have hobj : olsObjective Z y (multipleOlsEstimate Z y) ≤ olsObjective Z_S y β_S := by
    refine (olsObjective_multipleOlsEstimate_le hZ y u).trans_eq ?_
    rw [olsObjective_def, olsObjective_def, hZu]
  have hpythZ := sum_sq_eq_sum_sq_fitted_add_olsObjective hZ y
  have hpythZS := sum_sq_eq_sum_sq_fitted_add_olsObjective hZS y
  have hfit_le : ∑ i : ι, (Z_S *ᵥ β_S) i ^ 2 ≤ ∑ i : ι, (Z *ᵥ multipleOlsEstimate Z y) i ^ 2 := by
    linarith
  exact div_le_div_of_nonneg_right hfit_le (sum_sq_nonneg y)

end UncenteredCorrAndProjR2

section ProjR2Inclusion

variable {ι κ : Type*} [Fintype ι] [DecidableEq κ]

/-- Column-inclusion monotonicity of `olsProjR2` for nested column finsets `I₁ ⊆ I₂`. -/
theorem olsProjR2_submatrix_mono (Z : Matrix ι κ ℝ) {I₁ I₂ : Finset κ} (hsub : I₁ ⊆ I₂)
    (hI₂ : IsUnit (gramMatrix (Z.submatrix id (Subtype.val : I₂ → κ))).det) (y : ι → ℝ) :
    olsProjR2 (Z.submatrix id (Subtype.val : I₁ → κ)) y ≤
      olsProjR2 (Z.submatrix id (Subtype.val : I₂ → κ)) y := by
  let S : Finset I₂ := Finset.univ.filter fun x : I₂ ↦ (x : κ) ∈ I₁
  let e : I₁ ≃ S :=
    { toFun := fun ⟨k, hk⟩ ↦ ⟨⟨k, hsub hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
      invFun := fun ⟨⟨k, _⟩, hk⟩ ↦ ⟨k, (Finset.mem_filter.mp hk).2⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  have hmat :
      (Z.submatrix id (Subtype.val : I₂ → κ)).submatrix id (Subtype.val : S → I₂) =
        (Z.submatrix id (Subtype.val : I₁ → κ)).submatrix id e.symm := by
    ext i ⟨⟨k, _⟩, _⟩; rfl
  have hle := olsProjR2_submatrix_le hI₂ S y
  rwa [hmat, olsProjR2_submatrix_equiv e] at hle

end ProjR2Inclusion

section ProjCorr

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- Uncentered correlation $\hat{\rho}_{u, v}(X)$ between fitted projections
$X \hat{\beta}(X, u)$ and $X \hat{\beta}(X, v)$. -/
noncomputable def olsProjCorr (X : Matrix ι κ ℝ) (u v : ι → ℝ) : ℝ :=
  uncenteredCorr (X *ᵥ multipleOlsEstimate X u) (X *ᵥ multipleOlsEstimate X v)

/-- Unfolding lemma for `olsProjCorr`. -/
lemma olsProjCorr_def (X : Matrix ι κ ℝ) (u v : ι → ℝ) :
    olsProjCorr X u v =
      uncenteredCorr (X *ᵥ multipleOlsEstimate X u) (X *ᵥ multipleOlsEstimate X v) := by rfl

/-- Symmetry of `olsProjCorr`. -/
theorem olsProjCorr_comm (X : Matrix ι κ ℝ) (u v : ι → ℝ) :
    olsProjCorr X u v = olsProjCorr X v u :=
  uncenteredCorr_comm _ _

/-- Cauchy--Schwarz unit bound `|olsProjCorr X u v| ≤ 1`. -/
theorem abs_olsProjCorr_le_one (X : Matrix ι κ ℝ) (u v : ι → ℝ) :
    |olsProjCorr X u v| ≤ 1 :=
  abs_uncenteredCorr_le_one _ _

end ProjCorr

/-! ### KOA (2020) Proposition 1.1: Sensitivity Representation of Adjusted Slopes -/

section SensitivityFormula

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

private lemma sum_fitted_mul_residual_eq_zero {Z : Matrix ι κ ℝ}
    (hZ : IsUnit (gramMatrix Z).det) (u v : ι → ℝ) :
    ∑ i : ι, (Z *ᵥ multipleOlsEstimate Z u) i * multipleOlsResidual Z v i = 0 := by
  change (Z *ᵥ multipleOlsEstimate Z u) ⬝ᵥ multipleOlsResidual Z v = 0
  rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec,
    transpose_mulVec_multipleOlsResidual hZ v, dotProduct_zero]

private lemma sqrt_sum_sq_fitted_eq (Z : Matrix ι κ ℝ) (v : ι → ℝ) :
    √(∑ i : ι, (Z *ᵥ multipleOlsEstimate Z v) i ^ 2) =
      √(olsProjR2 Z v) * √(∑ i : ι, v i ^ 2) := by
  by_cases hv0 : ∑ i : ι, v i ^ 2 = 0
  · have hv_zero : v = 0 := (sum_sq_eq_zero_iff v).mp hv0
    have hvhat_zero : Z *ᵥ multipleOlsEstimate Z v = 0 := by
      rw [hv_zero, multipleOlsEstimate_def, Matrix.mulVec_zero, Matrix.mulVec_zero,
        Matrix.mulVec_zero]
    simp [hv0, hvhat_zero]
  · have hsqrt_v_ne : √(∑ i : ι, v i ^ 2) ≠ 0 :=
      (Real.sqrt_pos.mpr (lt_of_le_of_ne (sum_sq_nonneg v) (Ne.symm hv0))).ne'
    rw [olsProjR2_def, Real.sqrt_div (sum_sq_nonneg _), div_mul_cancel₀ _ hsqrt_v_ne]

/-- **KOA (2020), Proposition 1.1**: under full column rank of `[d  Z]`, the OLS slope on `d`
satisfies
$$\hat{\beta}([d \;\; Z], y)_d = \frac{\|y\|_2}{\|d\|_2}
  \left(\frac{\rho_{d, y} - R_{Z, d} R_{Z, y} \hat{\rho}_{d, y}(Z)}{1 - R^2_{Z, d}}\right).$$ -/
theorem multipleOlsEstimate_fromCols_singleCol_eq_sensitivity
    {d : ι → ℝ} (y : ι → ℝ) {Z : Matrix ι κ ℝ}
    (hdZ : IsUnit (gramMatrix (Matrix.fromCols (singleCol d) Z)).det) :
    multipleOlsEstimate (Matrix.fromCols (singleCol d) Z) y (Sum.inl ()) =
      (√(∑ i : ι, y i ^ 2) / √(∑ i : ι, d i ^ 2)) *
        ((uncenteredCorr d y - √(olsProjR2 Z d) * √(olsProjR2 Z y) * olsProjCorr Z d y) /
          (1 - olsProjR2 Z d)) := by
  obtain ⟨hZ, hrss_pos⟩ := (isUnit_det_gramMatrix_fromCols_singleCol_iff d Z).mp hdZ
  set dhat := Z *ᵥ multipleOlsEstimate Z d
  set yhat := Z *ᵥ multipleOlsEstimate Z y
  -- Step 1: Express the residual sum of squares of `d` on `Z` via `1 - olsProjR2 Z d`.
  have hpyth_d := sum_sq_eq_sum_sq_fitted_add_olsObjective hZ d
  rw [olsObjective_multipleOlsEstimate, ← multipleOlsRSS_def] at hpyth_d
  have hd_pos : 0 < ∑ i : ι, d i ^ 2 := by
    have : 0 ≤ ∑ i : ι, dhat i ^ 2 := sum_sq_nonneg dhat
    linarith
  have hsqrt_d_ne : √(∑ i : ι, d i ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
  have h1m_pos : 0 < 1 - olsProjR2 Z d := sub_pos.mpr (olsProjR2_lt_one_of_isUnit_det hdZ)
  have hrss_eq : multipleOlsRSS Z d = (∑ i : ι, d i ^ 2) * (1 - olsProjR2 Z d) := by
    rw [olsProjR2_def, mul_sub, mul_one, mul_div_cancel₀ _ hd_pos.ne']
    change _ = (∑ i : ι, d i ^ 2) - ∑ i : ι, dhat i ^ 2
    linarith
  have hrss_sd : multipleOlsRSS Z d = √(∑ i : ι, d i ^ 2) * √(∑ i : ι, d i ^ 2) *
      (1 - olsProjR2 Z d) := by
    rw [hrss_eq, Real.mul_self_sqrt hd_pos.le]
  -- Step 2: Split the residual inner product into raw and fitted inner products by orthogonality.
  have horth_d_ey : ∑ i : ι, dhat i * multipleOlsResidual Z y i = 0 :=
    sum_fitted_mul_residual_eq_zero hZ d y
  have horth_y_ed : ∑ i : ι, yhat i * multipleOlsResidual Z d i = 0 :=
    sum_fitted_mul_residual_eq_zero hZ y d
  have hnum_split :
      ∑ i : ι, multipleOlsResidual Z d i * multipleOlsResidual Z y i =
        ∑ i : ι, d i * y i - ∑ i : ι, dhat i * yhat i := by
    have hid : ∀ i : ι,
        multipleOlsResidual Z d i * multipleOlsResidual Z y i =
          d i * y i - dhat i * yhat i - dhat i * multipleOlsResidual Z y i -
            yhat i * multipleOlsResidual Z d i := fun i ↦ by
      simp only [multipleOlsResidual_apply, dhat, yhat]
      ring
    simp_rw [hid, Finset.sum_sub_distrib, horth_d_ey, horth_y_ed, sub_zero]
  -- Step 3: Factor both inner products via uncentered cosine correlations and `olsProjR2`.
  have hdy : ∑ i : ι, d i * y i = √(∑ i : ι, d i ^ 2) * √(∑ i : ι, y i ^ 2) * uncenteredCorr d y :=
    uncenteredCorr_def d y ▸ sum_mul_eq_sqrt_mul_sqrt_mul_corr_aux d y
  have hdhat_yhat :
      ∑ i : ι, dhat i * yhat i =
        √(∑ i : ι, d i ^ 2) * √(∑ i : ι, y i ^ 2) *
          (√(olsProjR2 Z d) * √(olsProjR2 Z y) * olsProjCorr Z d y) := by
    rw [sum_mul_eq_sqrt_mul_sqrt_mul_corr_aux dhat yhat, ← uncenteredCorr_def dhat yhat,
      ← olsProjCorr_def Z d y, sqrt_sum_sq_fitted_eq Z d, sqrt_sum_sq_fitted_eq Z y]
    ring
  rw [multipleOlsEstimate_fromCols_singleCol_inl hdZ y, hnum_split, hdy, hdhat_yhat, hrss_sd]
  set sd := √(∑ i : ι, d i ^ 2)
  field_simp [hsqrt_d_ne, h1m_pos.ne']

end SensitivityFormula

/-! ### KOA (2020) Proposition 2.2: Constant-Time Box Optimization and Bounds -/

section ConfoundingBoxOptimization

/-- One-dimensional upper rational envelope $g_+(t) = (\rho + t \overline{R}_y) / (1 - t^2)$. -/
noncomputable def confoundingUpperEnvelope (ρ Ry t : ℝ) : ℝ := (ρ + t * Ry) / (1 - t ^ 2)

/-- Unfolding lemma for `confoundingUpperEnvelope`. -/
lemma confoundingUpperEnvelope_def (ρ Ry t : ℝ) :
    confoundingUpperEnvelope ρ Ry t = (ρ + t * Ry) / (1 - t ^ 2) := by rfl

/-- One-dimensional lower rational envelope $g_-(t) = (\rho - t \overline{R}_y) / (1 - t^2)$. -/
noncomputable def confoundingLowerEnvelope (ρ Ry t : ℝ) : ℝ := (ρ - t * Ry) / (1 - t ^ 2)

/-- Unfolding lemma for `confoundingLowerEnvelope`. -/
lemma confoundingLowerEnvelope_def (ρ Ry t : ℝ) :
    confoundingLowerEnvelope ρ Ry t = (ρ - t * Ry) / (1 - t ^ 2) := by rfl

/-- Antisymmetry relating `confoundingLowerEnvelope` to `confoundingUpperEnvelope`. -/
theorem confoundingLowerEnvelope_eq_neg_confoundingUpperEnvelope (ρ Ry t : ℝ) :
    confoundingLowerEnvelope ρ Ry t = -confoundingUpperEnvelope (-ρ) Ry t := by
  rw [confoundingLowerEnvelope_def, confoundingUpperEnvelope_def]; ring

/-- Clamped critical point $t_+ \in [0, \overline{R}_x]$ of `confoundingUpperEnvelope ρ Ry`. -/
noncomputable def confoundingCritPointUpper (ρ Rx Ry : ℝ) : ℝ :=
  min Rx (max 0 ((-ρ - √(ρ ^ 2 - Ry ^ 2)) / Ry))

/-- Unfolding lemma for `confoundingCritPointUpper`. -/
lemma confoundingCritPointUpper_def (ρ Rx Ry : ℝ) :
    confoundingCritPointUpper ρ Rx Ry = min Rx (max 0 ((-ρ - √(ρ ^ 2 - Ry ^ 2)) / Ry)) := by rfl

/-- Clamped critical point $t_- \in [0, \overline{R}_x]$ of `confoundingLowerEnvelope ρ Ry`. -/
noncomputable def confoundingCritPointLower (ρ Rx Ry : ℝ) : ℝ :=
  min Rx (max 0 ((ρ - √(ρ ^ 2 - Ry ^ 2)) / Ry))

/-- Unfolding lemma for `confoundingCritPointLower`. -/
lemma confoundingCritPointLower_def (ρ Rx Ry : ℝ) :
    confoundingCritPointLower ρ Rx Ry = min Rx (max 0 ((ρ - √(ρ ^ 2 - Ry ^ 2)) / Ry)) := by rfl

/-- Symmetry relating `confoundingCritPointLower` to `confoundingCritPointUpper`. -/
theorem confoundingCritPointLower_eq_confoundingCritPointUpper_neg (ρ Rx Ry : ℝ) :
    confoundingCritPointLower ρ Rx Ry = confoundingCritPointUpper (-ρ) Rx Ry := by
  rw [confoundingCritPointLower_def, confoundingCritPointUpper_def, neg_neg, neg_sq]

/-- Dimensionless upper factor maximizing $(\rho - r_x r_y \hat{\rho}) / (1 - r_x^2)$ over
$[0, \overline{R}_x] \times [0, \overline{R}_y] \times [-1, 1]$. -/
noncomputable def confoundingUpperFactor (ρ Rx Ry : ℝ) : ℝ :=
  max (confoundingUpperEnvelope ρ Ry 0)
    (max (confoundingUpperEnvelope ρ Ry Rx)
      (confoundingUpperEnvelope ρ Ry (confoundingCritPointUpper ρ Rx Ry)))

/-- Unfolding lemma for `confoundingUpperFactor`. -/
lemma confoundingUpperFactor_def (ρ Rx Ry : ℝ) :
    confoundingUpperFactor ρ Rx Ry =
      max (confoundingUpperEnvelope ρ Ry 0)
        (max (confoundingUpperEnvelope ρ Ry Rx)
          (confoundingUpperEnvelope ρ Ry (confoundingCritPointUpper ρ Rx Ry))) := by rfl

/-- Dimensionless lower factor minimizing $(\rho - r_x r_y \hat{\rho}) / (1 - r_x^2)$ over
$[0, \overline{R}_x] \times [0, \overline{R}_y] \times [-1, 1]$. -/
noncomputable def confoundingLowerFactor (ρ Rx Ry : ℝ) : ℝ :=
  min (confoundingLowerEnvelope ρ Ry 0)
    (min (confoundingLowerEnvelope ρ Ry Rx)
      (confoundingLowerEnvelope ρ Ry (confoundingCritPointLower ρ Rx Ry)))

/-- Unfolding lemma for `confoundingLowerFactor`. -/
lemma confoundingLowerFactor_def (ρ Rx Ry : ℝ) :
    confoundingLowerFactor ρ Rx Ry =
      min (confoundingLowerEnvelope ρ Ry 0)
        (min (confoundingLowerEnvelope ρ Ry Rx)
          (confoundingLowerEnvelope ρ Ry (confoundingCritPointLower ρ Rx Ry))) := by rfl

/-- Antisymmetry relating `confoundingLowerFactor` to `confoundingUpperFactor`. -/
theorem confoundingLowerFactor_eq_neg_confoundingUpperFactor (ρ Rx Ry : ℝ) :
    confoundingLowerFactor ρ Rx Ry = -confoundingUpperFactor (-ρ) Rx Ry := by
  rw [confoundingLowerFactor_def, confoundingUpperFactor_def,
    confoundingCritPointLower_eq_confoundingCritPointUpper_neg,
    confoundingLowerEnvelope_eq_neg_confoundingUpperEnvelope,
    confoundingLowerEnvelope_eq_neg_confoundingUpperEnvelope,
    confoundingLowerEnvelope_eq_neg_confoundingUpperEnvelope]
  simp only [max_def, min_def]
  split_ifs <;> linarith

/-- Degenerate normalization `confoundingUpperFactor ρ 0 0 = ρ`. -/
@[simp]
theorem confoundingUpperFactor_zero_right (ρ : ℝ) : confoundingUpperFactor ρ 0 0 = ρ := by
  have hc : confoundingCritPointUpper ρ 0 0 = 0 := by
    rw [confoundingCritPointUpper_def]; exact min_eq_left (le_max_left 0 _)
  rw [confoundingUpperFactor_def, hc, max_self, max_self, confoundingUpperEnvelope_def]; ring

/-- Degenerate normalization `confoundingLowerFactor ρ 0 0 = ρ`. -/
@[simp]
theorem confoundingLowerFactor_zero_right (ρ : ℝ) : confoundingLowerFactor ρ 0 0 = ρ := by
  rw [confoundingLowerFactor_eq_neg_confoundingUpperFactor, confoundingUpperFactor_zero_right,
    neg_neg]

/-- Exact maximum property of `confoundingUpperFactor` along `confoundingUpperEnvelope ρ Ry` on
$[0, \overline{R}_x]$ when $0 \le \overline{R}_x < 1$ and $0 \le \overline{R}_y$. -/
theorem confoundingUpperEnvelope_le_confoundingUpperFactor (ρ Rx Ry t : ℝ)
    (ht0 : 0 ≤ t) (htRx : t ≤ Rx) (hRx1 : Rx < 1) (hRy0 : 0 ≤ Ry) :
    confoundingUpperEnvelope ρ Ry t ≤ confoundingUpperFactor ρ Rx Ry := by
  have h1mRx : 0 < 1 - Rx ^ 2 := by nlinarith
  have h1mt : 0 < 1 - t ^ 2 := by nlinarith
  -- Step 1: Compare `g_+(t)` with the right endpoint `g_+(Rx)`.
  by_cases hL : 0 ≤ Ry * (1 + Rx * t) + ρ * (Rx + t)
  · have hle_Rx : confoundingUpperEnvelope ρ Ry t ≤ confoundingUpperEnvelope ρ Ry Rx := by
      have hdiff :
          confoundingUpperEnvelope ρ Ry Rx - confoundingUpperEnvelope ρ Ry t =
            (Rx - t) * (Ry * (1 + Rx * t) + ρ * (Rx + t)) /
              ((1 - Rx ^ 2) * (1 - t ^ 2)) := by
        rw [confoundingUpperEnvelope_def, confoundingUpperEnvelope_def]
        field_simp [h1mRx.ne', h1mt.ne']; ring
      have hge : 0 ≤ confoundingUpperEnvelope ρ Ry Rx - confoundingUpperEnvelope ρ Ry t := by
        rw [hdiff]
        exact div_nonneg (mul_nonneg (sub_nonneg.mpr htRx) hL) (mul_nonneg h1mRx.le h1mt.le)
      linarith
    exact hle_Rx.trans ((le_max_left _ _).trans (le_max_right _ _))
  · push Not at hL
    have hRx_pos : 0 < Rx := by
      by_contra hRx0
      have ht_eq0 : t = 0 := le_antisymm (htRx.trans (not_lt.mp hRx0)) ht0
      have hRx_eq0 : Rx = 0 := le_antisymm (not_lt.mp hRx0) (ht0.trans htRx)
      rw [ht_eq0, hRx_eq0] at hL; linarith
    have hQRx_neg : Ry * (1 + Rx ^ 2) + 2 * ρ * Rx < 0 := by
      have hid : 2 * Rx * (Ry * (1 + Rx * t) + ρ * (Rx + t)) =
          (Rx + t) * (Ry * (1 + Rx ^ 2) + 2 * ρ * Rx) + Ry * (Rx - t) * (1 - Rx ^ 2) := by ring
      have h1 : 2 * Rx * (Ry * (1 + Rx * t) + ρ * (Rx + t)) < 0 :=
        mul_neg_of_pos_of_neg (by linarith) hL
      have h2 : 0 ≤ Ry * (Rx - t) * (1 - Rx ^ 2) :=
        mul_nonneg (mul_nonneg hRy0 (sub_nonneg.mpr htRx)) h1mRx.le
      have hRxt_pos : 0 < Rx + t := by linarith
      by_contra hge
      have h3 : 0 ≤ (Rx + t) * (Ry * (1 + Rx ^ 2) + 2 * ρ * Rx) :=
        mul_nonneg hRxt_pos.le (not_lt.mp hge)
      linarith [hid, h1, h2, h3]
    -- Step 2: When `Ry = 0`, `ρ < 0` forces the maximum at the left endpoint `t = 0`.
    rcases eq_or_lt_of_le hRy0 with rfl | hRy_pos
    · have hρ_neg : ρ < 0 := by nlinarith
      have hle_0 : confoundingUpperEnvelope ρ 0 t ≤ confoundingUpperEnvelope ρ 0 0 := by
        have hdiff : confoundingUpperEnvelope ρ 0 0 - confoundingUpperEnvelope ρ 0 t =
            (-ρ * t ^ 2) / (1 - t ^ 2) := by
          rw [confoundingUpperEnvelope_def, confoundingUpperEnvelope_def]
          field_simp [h1mt.ne']; ring
        have hge : 0 ≤ confoundingUpperEnvelope ρ 0 0 - confoundingUpperEnvelope ρ 0 t := by
          rw [hdiff]
          exact div_nonneg (mul_nonneg (by linarith) (sq_nonneg t)) h1mt.le
        linarith
      exact hle_0.trans (le_max_left _ _)
    -- Step 3: When `Ry > 0`, the unique interior root `t_star ∈ (0, Rx)` maximizes `g_+`.
    · have hρ_lt_neg_Ry : ρ < -Ry := by
        have hid : Ry * (1 + Rx ^ 2) + 2 * ρ * Rx =
            Ry * (1 - Rx) ^ 2 + 2 * Rx * (Ry + ρ) := by ring
        have h1 : 0 ≤ Ry * (1 - Rx) ^ 2 := mul_nonneg hRy_pos.le (sq_nonneg _)
        by_contra hge
        have h2 : 0 ≤ 2 * Rx * (Ry + ρ) := mul_nonneg (by linarith) (by linarith)
        linarith [hid, h1, h2, hQRx_neg]
      have hdisc_pos : 0 < ρ ^ 2 - Ry ^ 2 := by nlinarith
      set s := √(ρ ^ 2 - Ry ^ 2)
      have hs_pos : 0 < s := Real.sqrt_pos.mpr hdisc_pos
      have hs_sq : s ^ 2 = ρ ^ 2 - Ry ^ 2 := Real.sq_sqrt hdisc_pos.le
      set t_star := (-ρ - s) / Ry
      have hs_lt_neg_ρ : s < -ρ := by
        have : s ^ 2 < (-ρ) ^ 2 := by rw [hs_sq]; nlinarith
        nlinarith
      have ht_star_pos : 0 < t_star := div_pos (by linarith) hRy_pos
      have hQ_star : Ry * t_star ^ 2 + 2 * ρ * t_star + Ry = 0 := by
        dsimp [t_star]; field_simp [hRy_pos.ne']; nlinarith [hs_sq]
      have ht_star_lt_Rx : t_star < Rx := by
        set t_star2 := (-ρ + s) / Ry
        have hfact : Ry * (1 + Rx ^ 2) + 2 * ρ * Rx =
            Ry * ((Rx - t_star) * (Rx - t_star2)) := by
          dsimp [t_star, t_star2]; field_simp [hRy_pos.ne']; nlinarith [hs_sq]
        have ht_star2_gt_one : 1 < t_star2 := by rw [lt_div_iff₀ hRy_pos]; linarith
        have hRx_sub2_neg : Rx - t_star2 < 0 := by linarith
        by_contra hge
        have hsub1_nonpos : Rx - t_star ≤ 0 := sub_nonpos.mpr (not_lt.mp hge)
        have hprod_nonneg : 0 ≤ Ry * ((Rx - t_star) * (Rx - t_star2)) :=
          mul_nonneg hRy_pos.le (mul_nonneg_of_nonpos_of_nonpos hsub1_nonpos hRx_sub2_neg.le)
        exact not_le.mpr (hfact ▸ hQRx_neg) hprod_nonneg
      have hcrit_eq : confoundingCritPointUpper ρ Rx Ry = t_star := by
        rw [confoundingCritPointUpper_def, max_eq_right ht_star_pos.le,
          min_eq_right ht_star_lt_Rx.le]
      have hle_star : confoundingUpperEnvelope ρ Ry t ≤ confoundingUpperEnvelope ρ Ry t_star := by
        have h1m_star : 0 < 1 - t_star ^ 2 := by nlinarith
        have hval_star : confoundingUpperEnvelope ρ Ry t_star = -Ry / (2 * t_star) := by
          rw [confoundingUpperEnvelope_def]
          have h2t : (2 * t_star) ≠ 0 := by linarith
          rw [div_eq_div_iff h1m_star.ne' h2t]; linarith [hQ_star]
        have hdiff : confoundingUpperEnvelope ρ Ry t_star - confoundingUpperEnvelope ρ Ry t =
            (Ry * (t - t_star) ^ 2 - (Ry * t_star ^ 2 + 2 * ρ * t_star + Ry)) /
              (2 * t_star * (1 - t ^ 2)) := by
          rw [hval_star, confoundingUpperEnvelope_def]
          have h2t : (2 * t_star) ≠ 0 := by linarith
          field_simp [h2t, h1mt.ne']; ring
        rw [hQ_star, sub_zero] at hdiff
        have hge : 0 ≤ confoundingUpperEnvelope ρ Ry t_star - confoundingUpperEnvelope ρ Ry t := by
          rw [hdiff]
          exact div_nonneg (mul_nonneg hRy_pos.le (sq_nonneg _)) (mul_nonneg (by linarith) h1mt.le)
        linarith
      rw [← hcrit_eq] at hle_star
      exact hle_star.trans ((le_max_right _ _).trans (le_max_right _ _))

/-- Exact minimum property of `confoundingLowerFactor` along `confoundingLowerEnvelope ρ Ry` on
$[0, \overline{R}_x]$ when $0 \le \overline{R}_x < 1$ and $0 \le \overline{R}_y$. -/
theorem confoundingLowerFactor_le_confoundingLowerEnvelope (ρ Rx Ry t : ℝ)
    (ht0 : 0 ≤ t) (htRx : t ≤ Rx) (hRx1 : Rx < 1) (hRy0 : 0 ≤ Ry) :
    confoundingLowerFactor ρ Rx Ry ≤ confoundingLowerEnvelope ρ Ry t := by
  rw [confoundingLowerFactor_eq_neg_confoundingUpperFactor,
    confoundingLowerEnvelope_eq_neg_confoundingUpperEnvelope, neg_le_neg_iff]
  exact confoundingUpperEnvelope_le_confoundingUpperFactor (-ρ) Rx Ry t ht0 htRx hRx1 hRy0

/-- **KOA (2020), Proposition 2.2**: for any $(r_x, r_y, \hat{\rho}) \in [0, \overline{R}_x] \times
[0, \overline{R}_y] \times [-1, 1]$ with $\overline{R}_x < 1$,
$$\mathrm{confoundingLowerFactor}(\rho, \overline{R}_x, \overline{R}_y) \le
  \frac{\rho - r_x r_y \hat{\rho}}{1 - r_x^2} \le
  \mathrm{confoundingUpperFactor}(\rho, \overline{R}_x, \overline{R}_y).$$ -/
theorem confoundingLowerFactor_le_and_le_confoundingUpperFactor (ρ Rx Ry rx ry rhat : ℝ)
    (hrhat : -1 ≤ rhat ∧ rhat ≤ 1)
    (hrx : 0 ≤ rx ∧ rx ≤ Rx) (hry : 0 ≤ ry ∧ ry ≤ Ry) (hRx1 : Rx < 1) :
    confoundingLowerFactor ρ Rx Ry ≤ (ρ - rx * ry * rhat) / (1 - rx ^ 2) ∧
      (ρ - rx * ry * rhat) / (1 - rx ^ 2) ≤ confoundingUpperFactor ρ Rx Ry := by
  have h1mrx : 0 < 1 - rx ^ 2 := by nlinarith
  have hRy0 : 0 ≤ Ry := hry.1.trans hry.2
  have habs_rhat : |rhat| ≤ 1 := abs_le.mpr hrhat
  have habs_prod : |rx * ry * rhat| ≤ rx * Ry := by
    rw [abs_mul, abs_mul, abs_of_nonneg hrx.1, abs_of_nonneg hry.1]
    calc rx * ry * |rhat| ≤ rx * ry * 1 :=
          mul_le_mul_of_nonneg_left habs_rhat (mul_nonneg hrx.1 hry.1)
      _ = rx * ry := mul_one _
      _ ≤ rx * Ry := mul_le_mul_of_nonneg_left hry.2 hrx.1
  have hprod_bounds := abs_le.mp habs_prod
  have hlow_env :
      confoundingLowerEnvelope ρ Ry rx ≤ (ρ - rx * ry * rhat) / (1 - rx ^ 2) := by
    rw [confoundingLowerEnvelope_def]
    exact div_le_div_of_nonneg_right (by linarith [hprod_bounds.2]) h1mrx.le
  have hup_env :
      (ρ - rx * ry * rhat) / (1 - rx ^ 2) ≤ confoundingUpperEnvelope ρ Ry rx := by
    rw [confoundingUpperEnvelope_def]
    exact div_le_div_of_nonneg_right (by linarith [hprod_bounds.1]) h1mrx.le
  exact ⟨(confoundingLowerFactor_le_confoundingLowerEnvelope ρ Rx Ry rx hrx.1 hrx.2 hRx1 hRy0).trans
      hlow_env,
    hup_env.trans (confoundingUpperEnvelope_le_confoundingUpperFactor ρ Rx Ry rx
      hrx.1 hrx.2 hRx1 hRy0)⟩

/-- Sharpness of `confoundingUpperFactor` on the box $[0, \overline{R}_x] \times
[0, \overline{R}_y] \times [-1, 1]$ when $0 \le \overline{R}_x < 1$ and $0 \le \overline{R}_y$. -/
theorem exists_mem_box_eq_confoundingUpperFactor (ρ Rx Ry : ℝ)
    (hRx0 : 0 ≤ Rx) (hRx1 : Rx < 1) (hRy0 : 0 ≤ Ry) :
    ∃ rx ry rhat : ℝ,
      (-1 ≤ rhat ∧ rhat ≤ 1) ∧ (0 ≤ rx ∧ rx ≤ Rx) ∧ (0 ≤ ry ∧ ry ≤ Ry) ∧
      0 < 1 - rx ^ 2 ∧
      (ρ - rx * ry * rhat) / (1 - rx ^ 2) = confoundingUpperFactor ρ Rx Ry := by
  have hcrit_mem : 0 ≤ confoundingCritPointUpper ρ Rx Ry ∧
      confoundingCritPointUpper ρ Rx Ry ≤ Rx :=
    ⟨le_min hRx0 (le_max_left 0 _), min_le_left Rx _⟩
  have hval : ∀ t, (ρ - t * Ry * (-1)) / (1 - t ^ 2) = confoundingUpperEnvelope ρ Ry t :=
    fun t ↦ by rw [confoundingUpperEnvelope_def]; ring
  rcases max_choice (confoundingUpperEnvelope ρ Ry 0)
      (max (confoundingUpperEnvelope ρ Ry Rx)
        (confoundingUpperEnvelope ρ Ry (confoundingCritPointUpper ρ Rx Ry))) with h0 | h1
  · exact ⟨0, Ry, -1, ⟨by norm_num, by norm_num⟩, ⟨le_rfl, hRx0⟩, ⟨hRy0, le_rfl⟩,
      by norm_num, by rw [hval, confoundingUpperFactor_def, h0]⟩
  · rcases max_choice (confoundingUpperEnvelope ρ Ry Rx)
        (confoundingUpperEnvelope ρ Ry (confoundingCritPointUpper ρ Rx Ry)) with hRx | hcrit
    · exact ⟨Rx, Ry, -1, ⟨by norm_num, by norm_num⟩, ⟨hRx0, le_rfl⟩, ⟨hRy0, le_rfl⟩,
        by nlinarith, by rw [hval, confoundingUpperFactor_def, h1, hRx]⟩
    · exact ⟨confoundingCritPointUpper ρ Rx Ry, Ry, -1, ⟨by norm_num, by norm_num⟩, hcrit_mem,
        ⟨hRy0, le_rfl⟩, by nlinarith [hcrit_mem.1, hcrit_mem.2],
        by rw [hval, confoundingUpperFactor_def, h1, hcrit]⟩

/-- Sharpness of `confoundingLowerFactor` on the box $[0, \overline{R}_x] \times
[0, \overline{R}_y] \times [-1, 1]$ when $0 \le \overline{R}_x < 1$ and $0 \le \overline{R}_y$. -/
theorem exists_mem_box_eq_confoundingLowerFactor (ρ Rx Ry : ℝ)
    (hRx0 : 0 ≤ Rx) (hRx1 : Rx < 1) (hRy0 : 0 ≤ Ry) :
    ∃ rx ry rhat : ℝ,
      (-1 ≤ rhat ∧ rhat ≤ 1) ∧ (0 ≤ rx ∧ rx ≤ Rx) ∧ (0 ≤ ry ∧ ry ≤ Ry) ∧
      0 < 1 - rx ^ 2 ∧
      (ρ - rx * ry * rhat) / (1 - rx ^ 2) = confoundingLowerFactor ρ Rx Ry := by
  obtain ⟨rx, ry, rhat, hrhat, hrx, hry, hpos, heq⟩ :=
    exists_mem_box_eq_confoundingUpperFactor (-ρ) Rx Ry hRx0 hRx1 hRy0
  refine ⟨rx, ry, -rhat, ⟨by linarith [hrhat.2], by linarith [hrhat.1]⟩, hrx, hry, hpos, ?_⟩
  rw [confoundingLowerFactor_eq_neg_confoundingUpperFactor, ← heq]; ring

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- Lower confounding bound on $\hat{\beta}([d \;\; Z_S], y)_d$ across all subsets `S : Finset κ`
of the control columns `Z`. -/
noncomputable def confoundingLowerBound (d y : ι → ℝ) (Z : Matrix ι κ ℝ) : ℝ :=
  (√(∑ i : ι, y i ^ 2) / √(∑ i : ι, d i ^ 2)) *
    confoundingLowerFactor (uncenteredCorr d y) (√(olsProjR2 Z d)) (√(olsProjR2 Z y))

/-- Unfolding lemma for `confoundingLowerBound`. -/
lemma confoundingLowerBound_def (d y : ι → ℝ) (Z : Matrix ι κ ℝ) :
    confoundingLowerBound d y Z =
      (√(∑ i : ι, y i ^ 2) / √(∑ i : ι, d i ^ 2)) *
        confoundingLowerFactor (uncenteredCorr d y) (√(olsProjR2 Z d)) (√(olsProjR2 Z y)) := by
  rfl

/-- Upper confounding bound on $\hat{\beta}([d \;\; Z_S], y)_d$ across all subsets `S : Finset κ`
of the control columns `Z`. -/
noncomputable def confoundingUpperBound (d y : ι → ℝ) (Z : Matrix ι κ ℝ) : ℝ :=
  (√(∑ i : ι, y i ^ 2) / √(∑ i : ι, d i ^ 2)) *
    confoundingUpperFactor (uncenteredCorr d y) (√(olsProjR2 Z d)) (√(olsProjR2 Z y))

/-- Unfolding lemma for `confoundingUpperBound`. -/
lemma confoundingUpperBound_def (d y : ι → ℝ) (Z : Matrix ι κ ℝ) :
    confoundingUpperBound d y Z =
      (√(∑ i : ι, y i ^ 2) / √(∑ i : ι, d i ^ 2)) *
        confoundingUpperFactor (uncenteredCorr d y) (√(olsProjR2 Z d)) (√(olsProjR2 Z y)) := by
  rfl

private lemma isUnit_det_gramMatrix_fromCols_singleCol_submatrix_subtype
    {d : ι → ℝ} {Z : Matrix ι κ ℝ}
    (hdZ : IsUnit (gramMatrix (Matrix.fromCols (singleCol d) Z)).det) (S : Finset κ) :
    IsUnit (gramMatrix (Matrix.fromCols (singleCol d)
      (Z.submatrix id (Subtype.val : S → κ)))).det := by
  obtain ⟨hZ, hrss_pos⟩ := (isUnit_det_gramMatrix_fromCols_singleCol_iff d Z).mp hdZ
  set Z_S := Z.submatrix id (Subtype.val : S → κ)
  have hZS : IsUnit (gramMatrix Z_S).det := isUnit_det_gramMatrix_submatrix_subtype hZ S
  refine (isUnit_det_gramMatrix_fromCols_singleCol_iff d Z_S).mpr ⟨hZS, ?_⟩
  let u : κ → ℝ := fun k ↦ if hk : k ∈ S then multipleOlsEstimate Z_S d ⟨k, hk⟩ else 0
  have hZu : Z *ᵥ u = Z_S *ᵥ multipleOlsEstimate Z_S d :=
    mulVec_extendByZero_submatrix Z S (multipleOlsEstimate Z_S d)
  have hle : multipleOlsRSS Z d ≤ multipleOlsRSS Z_S d := by
    rw [multipleOlsRSS_eq_olsObjective, multipleOlsRSS_eq_olsObjective]
    exact (olsObjective_multipleOlsEstimate_le hZ d u).trans_eq (by simp [hZu])
  linarith

private lemma confoundingLowerBound_le_and_le_confoundingUpperBound
    {d : ι → ℝ} (y : ι → ℝ) {Z : Matrix ι κ ℝ}
    (hdZ : IsUnit (gramMatrix (Matrix.fromCols (singleCol d) Z)).det) (S : Finset κ) :
    confoundingLowerBound d y Z ≤
        multipleOlsEstimate (Matrix.fromCols (singleCol d) (Z.submatrix id (Subtype.val : S → κ)))
          y (Sum.inl ()) ∧
      multipleOlsEstimate (Matrix.fromCols (singleCol d) (Z.submatrix id (Subtype.val : S → κ)))
          y (Sum.inl ()) ≤ confoundingUpperBound d y Z := by
  obtain ⟨hZ, _⟩ := (isUnit_det_gramMatrix_fromCols_singleCol_iff d Z).mp hdZ
  set Z_S := Z.submatrix id (Subtype.val : S → κ)
  have hdZS := isUnit_det_gramMatrix_fromCols_singleCol_submatrix_subtype hdZ S
  have hRx_lt : √(olsProjR2 Z d) < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (olsProjR2_nonneg Z d) (olsProjR2_lt_one_of_isUnit_det hdZ)
  have hrx_le : √(olsProjR2 Z_S d) ≤ √(olsProjR2 Z d) :=
    Real.sqrt_le_sqrt (olsProjR2_submatrix_le hZ S d)
  have hry_le : √(olsProjR2 Z_S y) ≤ √(olsProjR2 Z y) :=
    Real.sqrt_le_sqrt (olsProjR2_submatrix_le hZ S y)
  have hrhat := abs_le.mp (abs_olsProjCorr_le_one Z_S d y)
  have hbox := confoundingLowerFactor_le_and_le_confoundingUpperFactor (uncenteredCorr d y)
    (√(olsProjR2 Z d)) (√(olsProjR2 Z y)) (√(olsProjR2 Z_S d)) (√(olsProjR2 Z_S y))
    (olsProjCorr Z_S d y) hrhat ⟨Real.sqrt_nonneg _, hrx_le⟩
    ⟨Real.sqrt_nonneg _, hry_le⟩ hRx_lt
  rw [Real.sq_sqrt (olsProjR2_nonneg Z_S d)] at hbox
  have hscale : 0 ≤ √(∑ i : ι, y i ^ 2) / √(∑ i : ι, d i ^ 2) :=
    div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [multipleOlsEstimate_fromCols_singleCol_eq_sensitivity y hdZS, confoundingLowerBound_def,
    confoundingUpperBound_def]
  exact ⟨mul_le_mul_of_nonneg_left hbox.1 hscale, mul_le_mul_of_nonneg_left hbox.2 hscale⟩

/-- Lower confounding bound theorem: for any subset `S : Finset κ`,
$\mathrm{confoundingLowerBound}(d, y, Z) \le \hat{\beta}([d \;\; Z_S], y)_d$. -/
theorem confoundingLowerBound_le_multipleOlsEstimate
    {d : ι → ℝ} (y : ι → ℝ) {Z : Matrix ι κ ℝ}
    (hdZ : IsUnit (gramMatrix (Matrix.fromCols (singleCol d) Z)).det) (S : Finset κ) :
    confoundingLowerBound d y Z ≤
      multipleOlsEstimate (Matrix.fromCols (singleCol d) (Z.submatrix id (Subtype.val : S → κ)))
        y (Sum.inl ()) :=
  (confoundingLowerBound_le_and_le_confoundingUpperBound y hdZ S).1

/-- Upper confounding bound theorem: for any subset `S : Finset κ`,
$\hat{\beta}([d \;\; Z_S], y)_d \le \mathrm{confoundingUpperBound}(d, y, Z)$. -/
theorem multipleOlsEstimate_le_confoundingUpperBound
    {d : ι → ℝ} (y : ι → ℝ) {Z : Matrix ι κ ℝ}
    (hdZ : IsUnit (gramMatrix (Matrix.fromCols (singleCol d) Z)).det) (S : Finset κ) :
    multipleOlsEstimate (Matrix.fromCols (singleCol d) (Z.submatrix id (Subtype.val : S → κ)))
      y (Sum.inl ()) ≤ confoundingUpperBound d y Z :=
  (confoundingLowerBound_le_and_le_confoundingUpperBound y hdZ S).2

end ConfoundingBoxOptimization

end ProbabilityTheory
