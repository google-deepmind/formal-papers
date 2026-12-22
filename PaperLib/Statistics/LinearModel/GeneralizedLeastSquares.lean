module

public import PaperLib.Statistics.Bayesian.UniversalKriging
public import PaperLib.Statistics.LinearModel.GaussianProjection
public import PaperLib.Statistics.LinearModel.MultipleOLS
public import Mathlib.Probability.Moments.Covariance

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Generalized Least Squares, Constrained Regression, and Linear Wald/F Tests

Generalized least squares (GLS) estimation under general positive definite covariance matrices,
Aitken's generalized Gauss--Markov (BLUE) covariance optimality, linearly constrained ordinary
least squares, linear-hypothesis Wald and $F$ test statistics, and exact finite-sample
Fisher--Snedecor null distributions over finite index types.

## Main declarations

* `ProbabilityTheory.glsGramMatrix_smul_one`, `ProbabilityTheory.glsDispersionMatrix_smul_one`,
  `ProbabilityTheory.glsEstimator_smul_one`: exact reduction of GLS precision Gram matrix,
  dispersion matrix, and estimator to OLS under spherical covariance $\sigma^2 I_n$.
* `ProbabilityTheory.integral_glsEstimator`, `ProbabilityTheory.cov_glsEstimator`,
  `ProbabilityTheory.aitken_blue_cov_sub_posSemidef`: exact finite-sample unbiasedness, exact
  dispersion covariance matrix $\Gamma(\Omega, X) = (X^\top \Omega^{-1} X)^{-1}$, and Aitken's
  generalized Gauss--Markov positive-semidefinite covariance dominance
  $C \Omega C^\top - \Gamma(\Omega, X) \succeq 0$ for every linear unbiased estimator $C X = I_p$.
* `ProbabilityTheory.constrainedOlsEstimate`, `ProbabilityTheory.posDef_restrictionCov`,
  `ProbabilityTheory.isUnit_det_restrictionCov`, `ProbabilityTheory.mulVec_constrainedOlsEstimate`,
  `ProbabilityTheory.olsObjective_eq_add_of_constrainedOlsEstimate`,
  `ProbabilityTheory.isMinOn_olsObjective_constrained_iff`,
  `ProbabilityTheory.olsObjective_constrained_sub_unconstrained`: closed-form linearly constrained
  OLS estimator under $R\beta = r$, positive definiteness and invertibility of the restriction
  covariance $R (X^\top X)^{-1} R^\top$, feasibility, constrained Pythagorean decomposition, unique
  constrained global optimality, and exact sum-of-squares excess formula.
* `ProbabilityTheory.linearWaldStat`, `ProbabilityTheory.linearFStat`,
  `ProbabilityTheory.linearFStat_eq_div_card_linearWaldStat`,
  `ProbabilityTheory.hasLaw_linearFStat_fisherSnedecor`: linear-hypothesis Wald and $F$ statistics,
  exact algebraic equivalence $F = W / |Q|$ at the residual-variance plug-in covariance estimator,
  and exact finite-sample Fisher--Snedecor law $F_{|Q|, |N| - |K|}$ under isotropic Gaussian
  errors and $R\beta = 0$.
* `ProbabilityTheory.glsConstrainedWald_fin_five_three_witness`: concrete non-vacuity witness on
  $\mathrm{Fin}\ 5 \times \mathrm{Fin}\ 3$ with two linear restrictions ($Q = \mathrm{Fin}\ 2$)
  and a non-identity heteroskedastic covariance matrix $\Omega$.

## References

* Hugo J. Bello, *Granger causality test for heteroskedastic and structural-break time series
  using generalized least squares*, arXiv:2301.03085 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory TauCeti.Probability
open scoped Matrix RealInnerProductSpace

namespace ProbabilityTheory

private lemma matrix_inv_smul {m : Type*} [Fintype m] [DecidableEq m]
    {c : ℝ} (hc : c ≠ 0) {A : Matrix m m ℝ} (hA : IsUnit A.det) :
    (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  refine Matrix.inv_eq_left_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul,
    Matrix.nonsing_inv_mul _ hA]

private lemma dotProduct_transpose_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (u : n → ℝ) (v : m → ℝ) :
    u ⬝ᵥ (Aᵀ *ᵥ v) = (A *ᵥ u) ⬝ᵥ v := by
  symm
  rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec]

/-! ### Part 1: OLS Specialization of GLS -/

section OLSSpecialization

variable {n p : Type*} [Fintype n] [DecidableEq n]

private lemma inv_smul_one (σSq : ℝ) :
    (σSq • (1 : Matrix n n ℝ))⁻¹ = σSq⁻¹ • (1 : Matrix n n ℝ) := by
  rcases eq_or_ne σSq 0 with rfl | hσ
  · simp
  · rw [matrix_inv_smul hσ (by simp), inv_one]

/-- Under spherical covariance $\sigma^2 I_n$, the GLS precision Gram matrix reduces to
$\sigma^{-2} X^\top X$. -/
theorem glsGramMatrix_smul_one (σSq : ℝ) (X : Matrix n p ℝ) :
    glsGramMatrix (σSq • (1 : Matrix n n ℝ)) X = σSq⁻¹ • gramMatrix X := by
  rw [glsGramMatrix_def, inv_smul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    gramMatrix_def]

/-- Under spherical covariance $\sigma^2 I_n$ with $\sigma^2 \neq 0$ and invertible $X^\top X$,
the GLS dispersion matrix reduces to $\sigma^2 (X^\top X)^{-1}$. -/
theorem glsDispersionMatrix_smul_one [Fintype p] [DecidableEq p]
    {σSq : ℝ} (hσ : σSq ≠ 0) {X : Matrix n p ℝ} (hX : IsUnit (gramMatrix X).det) :
    glsDispersionMatrix (σSq • (1 : Matrix n n ℝ)) X = σSq • (gramMatrix X)⁻¹ := by
  rw [glsDispersionMatrix_def, glsGramMatrix_smul_one, matrix_inv_smul (inv_ne_zero hσ) hX,
    inv_inv]

/-- Under spherical covariance $\sigma^2 I_n$ with $\sigma^2 \neq 0$ and invertible $X^\top X$,
the GLS estimator coincides with `ProbabilityTheory.multipleOlsEstimate`. -/
theorem glsEstimator_smul_one [Fintype p] [DecidableEq p]
    {σSq : ℝ} (hσ : σSq ≠ 0) {X : Matrix n p ℝ} (hX : IsUnit (gramMatrix X).det)
    (y : n → ℝ) :
    glsEstimator (σSq • (1 : Matrix n n ℝ)) X y = multipleOlsEstimate X y := by
  rw [glsEstimator_def, glsDispersionMatrix_smul_one hσ hX, inv_smul_one]
  simp_rw [Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.one_mulVec]
  rw [smul_smul, mul_inv_cancel₀ hσ, one_smul, multipleOlsEstimate_def]

end OLSSpecialization

/-! ### Part 2: GLS Unbiasedness, Exact Covariance Matrix, and Aitken BLUE Optimality -/

section GLSUnbiasednessAndAitkenBLUE

private lemma glsEstimator_eq_mulVec {n p : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p] (Ω : Matrix n n ℝ) (X : Matrix n p ℝ) (y : n → ℝ) :
    glsEstimator Ω X y = (glsDispersionMatrix Ω X * Xᵀ * Ω⁻¹) *ᵥ y := by
  rw [glsEstimator_def, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]

private lemma glsMatrix_mul_eq_one {n p : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p] {Ω : Matrix n n ℝ} (hΩ : Ω.PosDef)
    {X : Matrix n p ℝ} (hX : Function.Injective X.mulVec) :
    (glsDispersionMatrix Ω X * Xᵀ * Ω⁻¹) * X = 1 := by
  calc
    (glsDispersionMatrix Ω X * Xᵀ * Ω⁻¹) * X
        = glsDispersionMatrix Ω X * (Xᵀ * Ω⁻¹ * X) := by simp only [Matrix.mul_assoc]
    _ = glsDispersionMatrix Ω X * glsGramMatrix Ω X := by rw [glsGramMatrix_def]
    _ = 1 := glsDispersionMatrix_mul_glsGramMatrix hΩ hX

private lemma glsMatrix_transpose {n p : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p] {Ω : Matrix n n ℝ} (hΩ : Ω.PosDef) (X : Matrix n p ℝ) :
    (glsDispersionMatrix Ω X * Xᵀ * Ω⁻¹)ᵀ = Ω⁻¹ * X * glsDispersionMatrix Ω X := by
  have hΩinv_symm : (Ω⁻¹)ᵀ = Ω⁻¹ := hΩ.inv.isHermitian.isSymm.eq
  have hΓ_symm : (glsDispersionMatrix Ω X)ᵀ = glsDispersionMatrix Ω X :=
    (isSymm_glsDispersionMatrix hΩ.isHermitian.isSymm X).eq
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hΩinv_symm, hΓ_symm, Matrix.mul_assoc]

private lemma glsMatrix_mul_cov_mul_transpose {n p : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p] {Ω : Matrix n n ℝ} (hΩ : Ω.PosDef)
    {X : Matrix n p ℝ} (hX : Function.Injective X.mulVec) :
    (glsDispersionMatrix Ω X * Xᵀ * Ω⁻¹) * Ω * (glsDispersionMatrix Ω X * Xᵀ * Ω⁻¹)ᵀ =
      glsDispersionMatrix Ω X := by
  rw [glsMatrix_transpose hΩ X]
  have hΩinv : Ω⁻¹ * Ω = 1 := Matrix.nonsing_inv_mul _ hΩ.det_pos.ne'.isUnit
  calc
    glsDispersionMatrix Ω X * Xᵀ * Ω⁻¹ * Ω * (Ω⁻¹ * X * glsDispersionMatrix Ω X)
        = glsDispersionMatrix Ω X * Xᵀ * (Ω⁻¹ * Ω) * Ω⁻¹ * X *
            glsDispersionMatrix Ω X := by simp only [Matrix.mul_assoc]
    _ = glsDispersionMatrix Ω X * (Xᵀ * Ω⁻¹ * X) * glsDispersionMatrix Ω X := by
          rw [hΩinv, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = (glsDispersionMatrix Ω X * glsGramMatrix Ω X) * glsDispersionMatrix Ω X := by
          rw [glsGramMatrix_def]
    _ = glsDispersionMatrix Ω X := by
          rw [glsDispersionMatrix_mul_glsGramMatrix hΩ hX, Matrix.one_mul]

/-- Finite-sample unbiasedness of the generalized least squares estimator: in the linear model
$Y = X\beta + \varepsilon$ with $\mathbb{E}[\varepsilon_i] = 0$, positive definite $\Omega$, and
injective $v \mapsto Xv$, $\mathbb{E}[\hat{\beta}_{\mathrm{GLS}}(\Omega, X, Y)_j] = \beta_j$
for every $j \in p$. -/
theorem integral_glsEstimator
    {Ω' : Type*} [MeasurableSpace Ω'] {μ : Measure Ω'} [IsProbabilityMeasure μ]
    {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]
    (Ω : Matrix n n ℝ) (X : Matrix n p ℝ) (β : p → ℝ)
    (Y : Ω' → n → ℝ) (ε : Ω' → n → ℝ)
    (hY : ∀ ω i, Y ω i = (X *ᵥ β) i + ε ω i)
    (hε_int : ∀ i, Integrable (fun ω ↦ ε ω i) μ)
    (hε_mean : ∀ i, ∫ ω, ε ω i ∂μ = 0)
    (hΩ : Ω.PosDef) (hX : Function.Injective X.mulVec) :
    ∀ j : p, ∫ ω, glsEstimator Ω X (Y ω) j ∂μ = β j := by
  intro j
  let A : Matrix p n ℝ := glsDispersionMatrix Ω X * Xᵀ * Ω⁻¹
  have hY_int : ∀ i, Integrable (fun ω ↦ Y ω i) μ := fun i ↦ by
    have heq : (fun ω ↦ Y ω i) = fun ω ↦ (X *ᵥ β) i + ε ω i := funext fun ω ↦ hY ω i
    rw [heq]
    exact (integrable_const ((X *ᵥ β) i)).add (hε_int i)
  have hY_mean : ∀ i, ∫ ω, Y ω i ∂μ = (X *ᵥ β) i := fun i ↦ by
    have heq : (fun ω ↦ Y ω i) = fun ω ↦ (X *ᵥ β) i + ε ω i := funext fun ω ↦ hY ω i
    rw [heq, integral_add (integrable_const _) (hε_int i), integral_const, probReal_univ,
      one_smul, hε_mean i, add_zero]
  have hsum : (fun ω ↦ glsEstimator Ω X (Y ω) j) = fun ω ↦ ∑ i : n, A j i * Y ω i := by
    funext ω
    rw [glsEstimator_eq_mulVec]
    simp [A, Matrix.mulVec, dotProduct]
  rw [hsum, integral_finsetSum _ fun i _ ↦ (hY_int i).const_mul (A j i)]
  simp_rw [integral_const_mul, hY_mean]
  have hAx : (∑ i : n, A j i * (X *ᵥ β) i) = ((A * X) *ᵥ β) j := by
    rw [← Matrix.mulVec_mulVec]
    simp [Matrix.mulVec, dotProduct]
  rw [hAx, glsMatrix_mul_eq_one hΩ hX, Matrix.one_mulVec]

/-- Exact covariance matrix of the generalized least squares estimator: when
$\varepsilon_i \in L^2(\mu)$ and $\mathrm{Cov}(\varepsilon_i, \varepsilon_{i'}) = \Omega_{i, i'}$,
the GLS estimator has covariance $\mathrm{Cov}(\hat{\beta}_{\mathrm{GLS}, j},
\hat{\beta}_{\mathrm{GLS}, k}) = \Gamma(\Omega, X)_{j, k}$. -/
theorem cov_glsEstimator
    {Ω' : Type*} [MeasurableSpace Ω'] {μ : Measure Ω'} [IsProbabilityMeasure μ]
    {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]
    (Ω : Matrix n n ℝ) (X : Matrix n p ℝ) (β : p → ℝ)
    (Y : Ω' → n → ℝ) (ε : Ω' → n → ℝ)
    (hY : ∀ ω i, Y ω i = (X *ᵥ β) i + ε ω i)
    (hε_mem : ∀ i, MemLp (fun ω ↦ ε ω i) 2 μ)
    (hε_cov : ∀ i i', cov[fun ω ↦ ε ω i, fun ω ↦ ε ω i'; μ] = Ω i i')
    (hΩ : Ω.PosDef) (hX : Function.Injective X.mulVec) :
    ∀ j k : p,
      cov[fun ω ↦ glsEstimator Ω X (Y ω) j, fun ω ↦ glsEstimator Ω X (Y ω) k; μ] =
        glsDispersionMatrix Ω X j k := by
  intro j k
  let A : Matrix p n ℝ := glsDispersionMatrix Ω X * Xᵀ * Ω⁻¹
  have hY_eq : ∀ i, (fun ω ↦ Y ω i) = fun ω ↦ ε ω i + (X *ᵥ β) i :=
    fun i ↦ funext fun ω ↦ by rw [hY ω i, add_comm]
  have hY_mem : ∀ i, MemLp (fun ω ↦ Y ω i) 2 μ := fun i ↦ by
    rw [hY_eq i]
    exact (hε_mem i).add (memLp_const ((X *ᵥ β) i))
  have hY_cov : ∀ i i', cov[fun ω ↦ Y ω i, fun ω ↦ Y ω i'; μ] = Ω i i' := fun i i' ↦ by
    rw [hY_eq i, hY_eq i',
      covariance_add_const_left ((hε_mem i).integrable one_le_two) ((X *ᵥ β) i),
      covariance_add_const_right ((hε_mem i').integrable one_le_two) ((X *ᵥ β) i'),
      hε_cov i i']
  have hsum :
      ∀ r : p, (fun ω ↦ glsEstimator Ω X (Y ω) r) = fun ω ↦ ∑ i : n, A r i * Y ω i := by
    intro r
    funext ω
    rw [glsEstimator_eq_mulVec]
    simp [A, Matrix.mulVec, dotProduct]
  rw [hsum j, hsum k,
    covariance_fun_sum_fun_sum (fun i ↦ (hY_mem i).const_mul (A j i))
      (fun i' ↦ (hY_mem i').const_mul (A k i'))]
  have hterm : ∀ i i' : n,
      cov[fun ω ↦ A j i * Y ω i, fun ω ↦ A k i' * Y ω i'; μ] = A j i * Ω i i' * A k i' := by
    intro i i'
    rw [covariance_const_mul_left, covariance_const_mul_right, hY_cov i i']
    ring
  simp_rw [hterm]
  have hmat : (∑ i : n, ∑ i' : n, A j i * Ω i i' * A k i') = (A * Ω * Aᵀ) j k := by
    rw [Finset.sum_comm]
    simp [Matrix.mul_apply, Finset.sum_mul]
  rw [hmat, glsMatrix_mul_cov_mul_transpose hΩ hX]

/-- Aitken's Generalized Gauss--Markov Theorem (BLUE optimality): for any linear unbiased estimator
matrix $C \in \mathbb{R}^{p \times n}$ satisfying $C X = I_p$, the covariance difference
$C \Omega C^\top - \Gamma(\Omega, X)$ is symmetric positive semidefinite. -/
theorem aitken_blue_cov_sub_posSemidef
    {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]
    {Ω : Matrix n n ℝ} (hΩ : Ω.PosDef) {X : Matrix n p ℝ} (hX : Function.Injective X.mulVec)
    {C : Matrix p n ℝ} (hC : C * X = 1) :
    (C * Ω * Cᵀ - glsDispersionMatrix Ω X).PosSemidef := by
  let A : Matrix p n ℝ := glsDispersionMatrix Ω X * Xᵀ * Ω⁻¹
  let D : Matrix p n ℝ := C - A
  have hDX : D * X = 0 := by
    rw [Matrix.sub_mul, hC, glsMatrix_mul_eq_one hΩ hX, sub_self]
  have hΩinv : Ω * Ω⁻¹ = 1 := Matrix.mul_nonsing_inv _ hΩ.det_pos.ne'.isUnit
  have hDΩA : D * Ω * Aᵀ = 0 := by
    rw [glsMatrix_transpose hΩ X]
    calc
      D * Ω * (Ω⁻¹ * X * glsDispersionMatrix Ω X)
          = D * (Ω * Ω⁻¹) * X * glsDispersionMatrix Ω X := by simp only [Matrix.mul_assoc]
      _ = (D * X) * glsDispersionMatrix Ω X := by rw [hΩinv, Matrix.mul_one]
      _ = 0 := by rw [hDX, Matrix.zero_mul]
  have hAΩD : A * Ω * Dᵀ = 0 := by
    have hT : (A * Ω * Dᵀ)ᵀ = 0 := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        hΩ.isHermitian.isSymm.eq, ← Matrix.mul_assoc D Ω Aᵀ]
      exact hDΩA
    rw [← Matrix.transpose_transpose (A * Ω * Dᵀ), hT, Matrix.transpose_zero]
  have hC_eq : C = A + D := (add_sub_cancel A C).symm
  have hdiff : C * Ω * Cᵀ - glsDispersionMatrix Ω X = D * Ω * Dᴴ := by
    rw [hC_eq]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.transpose_add, hAΩD, hDΩA, add_zero, zero_add,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    rw [glsMatrix_mul_cov_mul_transpose hΩ hX, add_sub_cancel_left]
  rw [hdiff]
  exact hΩ.posSemidef.mul_mul_conjTranspose_same D

end GLSUnbiasednessAndAitkenBLUE

/-! ### Part 3: Constrained OLS, Linear-Hypothesis Wald and F Statistics -/

section ConstrainedOLSAndWaldF

section WaldDefinition

variable {K Q : Type*} [Fintype K] [Fintype Q] [DecidableEq Q]

/-- Wald quadratic form test statistic
$$W(R, r, \hat{\beta}, \hat{V}) =
(R\hat{\beta} - r)^\top (R \hat{V} R^\top)^{-1} (R\hat{\beta} - r)$$
for testing the linear hypothesis $R\beta = r$ using estimator $\hat{\beta}$ and covariance
matrix estimate $\hat{V}$. -/
noncomputable def linearWaldStat
    (R : Matrix Q K ℝ) (r : Q → ℝ) (βHat : K → ℝ) (VHat : Matrix K K ℝ) : ℝ :=
  (R *ᵥ βHat - r) ⬝ᵥ ((R * VHat * Rᵀ)⁻¹ *ᵥ (R *ᵥ βHat - r))

/-- Unfolding equation for `ProbabilityTheory.linearWaldStat`. -/
lemma linearWaldStat_def
    (R : Matrix Q K ℝ) (r : Q → ℝ) (βHat : K → ℝ) (VHat : Matrix K K ℝ) :
    linearWaldStat R r βHat VHat =
      (R *ᵥ βHat - r) ⬝ᵥ ((R * VHat * Rᵀ)⁻¹ *ᵥ (R *ᵥ βHat - r)) := rfl

/-- Evaluation equation for `ProbabilityTheory.linearWaldStat`. -/
@[simp, grind =]
lemma linearWaldStat_apply
    (R : Matrix Q K ℝ) (r : Q → ℝ) (βHat : K → ℝ) (VHat : Matrix K K ℝ) :
    linearWaldStat R r βHat VHat =
      (R *ᵥ βHat - r) ⬝ᵥ ((R * VHat * Rᵀ)⁻¹ *ᵥ (R *ᵥ βHat - r)) := rfl

end WaldDefinition

section ConstrainedDefinitions

variable {N K Q : Type*} [Fintype N] [Fintype K] [DecidableEq K] [Fintype Q] [DecidableEq Q]

/-- Closed-form linearly constrained ordinary least squares estimator minimizing
$\|y - X\beta\|_2^2$ subject to $R\beta = r$:
$$\tilde{\beta}(X, R, r, y) = \hat{\beta}(X, y) - (X^\top X)^{-1} R^\top
\bigl(R (X^\top X)^{-1} R^\top\bigr)^{-1} (R \hat{\beta}(X, y) - r).$$ -/
noncomputable def constrainedOlsEstimate
    (X : Matrix N K ℝ) (R : Matrix Q K ℝ) (r : Q → ℝ) (y : N → ℝ) : K → ℝ :=
  multipleOlsEstimate X y -
    (gramMatrix X)⁻¹ *ᵥ
      (Rᵀ *ᵥ ((R * (gramMatrix X)⁻¹ * Rᵀ)⁻¹ *ᵥ (R *ᵥ multipleOlsEstimate X y - r)))

/-- Unfolding equation for `ProbabilityTheory.constrainedOlsEstimate`. -/
lemma constrainedOlsEstimate_def
    (X : Matrix N K ℝ) (R : Matrix Q K ℝ) (r : Q → ℝ) (y : N → ℝ) :
    constrainedOlsEstimate X R r y =
      multipleOlsEstimate X y -
        (gramMatrix X)⁻¹ *ᵥ
          (Rᵀ *ᵥ ((R * (gramMatrix X)⁻¹ * Rᵀ)⁻¹ *ᵥ (R *ᵥ multipleOlsEstimate X y - r))) := rfl

/-- Coordinatewise evaluation of `ProbabilityTheory.constrainedOlsEstimate`. -/
@[simp, grind =]
lemma constrainedOlsEstimate_apply
    (X : Matrix N K ℝ) (R : Matrix Q K ℝ) (r : Q → ℝ) (y : N → ℝ) (k : K) :
    constrainedOlsEstimate X R r y k =
      multipleOlsEstimate X y k -
        ((gramMatrix X)⁻¹ *ᵥ
          (Rᵀ *ᵥ ((R * (gramMatrix X)⁻¹ * Rᵀ)⁻¹ *ᵥ (R *ᵥ multipleOlsEstimate X y - r)))) k :=
  rfl

/-- Linear-hypothesis $F$ test statistic comparing the constrained and unconstrained residual sums
of squares normalized by their degrees of freedom $|Q|$ and $|N| - |K|$:
$$F(X, R, r, y) = \frac{(\mathrm{RSS}_{\mathrm{constr}} - \mathrm{RSS}) / |Q|}
{\mathrm{RSS} / (|N| - |K|)}.$$ -/
noncomputable def linearFStat
    (X : Matrix N K ℝ) (R : Matrix Q K ℝ) (r : Q → ℝ) (y : N → ℝ) : ℝ :=
  ((olsObjective X y (constrainedOlsEstimate X R r y) -
      olsObjective X y (multipleOlsEstimate X y)) / Fintype.card Q) /
    (olsObjective X y (multipleOlsEstimate X y) / (Fintype.card N - Fintype.card K))

/-- Unfolding equation for `ProbabilityTheory.linearFStat`. -/
lemma linearFStat_def
    (X : Matrix N K ℝ) (R : Matrix Q K ℝ) (r : Q → ℝ) (y : N → ℝ) :
    linearFStat X R r y =
      ((olsObjective X y (constrainedOlsEstimate X R r y) -
          olsObjective X y (multipleOlsEstimate X y)) / Fintype.card Q) /
        (olsObjective X y (multipleOlsEstimate X y) / (Fintype.card N - Fintype.card K)) := rfl

/-- Evaluation equation for `ProbabilityTheory.linearFStat`. -/
@[simp, grind =]
lemma linearFStat_apply
    (X : Matrix N K ℝ) (R : Matrix Q K ℝ) (r : Q → ℝ) (y : N → ℝ) :
    linearFStat X R r y =
      ((olsObjective X y (constrainedOlsEstimate X R r y) -
          olsObjective X y (multipleOlsEstimate X y)) / Fintype.card Q) /
        (olsObjective X y (multipleOlsEstimate X y) / (Fintype.card N - Fintype.card K)) := rfl

end ConstrainedDefinitions

section ConstrainedTheory

variable {N K Q : Type*} [Fintype N] [Fintype K] [DecidableEq K] [Fintype Q]

/-- When $X^\top X$ is invertible and $R^\top$ has injective column action (full row rank of $R$),
the restriction covariance matrix $R (X^\top X)^{-1} R^\top$ is symmetric positive definite. -/
theorem posDef_restrictionCov
    {X : Matrix N K ℝ} (hX : IsUnit (gramMatrix X).det)
    {R : Matrix Q K ℝ} (hR : Function.Injective Rᵀ.mulVec) :
    (R * (gramMatrix X)⁻¹ * Rᵀ).PosDef := by
  have hGinv : (gramMatrix X)⁻¹.PosDef :=
    ((posDef_gramMatrix_iff_injective X).mpr ((isUnit_det_gramMatrix_iff_injective X).mp hX)).inv
  have hR_vec : Function.Injective R.vecMul := by
    intro u v huv
    apply hR
    simpa [Matrix.mulVec_transpose] using huv
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hGinv.mul_mul_conjTranspose_same hR_vec

/-- When $X^\top X$ is invertible and $R^\top$ has injective column action, the restriction
covariance matrix $R (X^\top X)^{-1} R^\top$ has invertible determinant. -/
theorem isUnit_det_restrictionCov [DecidableEq Q]
    {X : Matrix N K ℝ} (hX : IsUnit (gramMatrix X).det)
    {R : Matrix Q K ℝ} (hR : Function.Injective Rᵀ.mulVec) :
    IsUnit (R * (gramMatrix X)⁻¹ * Rᵀ).det :=
  (posDef_restrictionCov hX hR).det_pos.ne'.isUnit

variable [DecidableEq Q]

private lemma restrictionCov_cancel
    {X : Matrix N K ℝ} (hX : IsUnit (gramMatrix X).det)
    {R : Matrix Q K ℝ} (hR : Function.Injective Rᵀ.mulVec) (z : Q → ℝ) :
    R *ᵥ ((gramMatrix X)⁻¹ *ᵥ (Rᵀ *ᵥ ((R * (gramMatrix X)⁻¹ * Rᵀ)⁻¹ *ᵥ z))) = z := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_det_restrictionCov hX hR), Matrix.one_mulVec]

/-- Feasibility of the constrained OLS estimator: under full column rank of $X$ and full row rank
of $R$, $R \tilde{\beta}(X, R, r, y) = r$. -/
theorem mulVec_constrainedOlsEstimate
    {X : Matrix N K ℝ} (hX : IsUnit (gramMatrix X).det)
    {R : Matrix Q K ℝ} (hR : Function.Injective Rᵀ.mulVec)
    (r : Q → ℝ) (y : N → ℝ) :
    R *ᵥ constrainedOlsEstimate X R r y = r := by
  rw [constrainedOlsEstimate_def, Matrix.mulVec_sub, restrictionCov_cancel hX hR, sub_sub_cancel]

private lemma gramMatrix_mulVec_constrainedOlsEstimate_sub
    {X : Matrix N K ℝ} (hX : IsUnit (gramMatrix X).det)
    (R : Matrix Q K ℝ) (r : Q → ℝ) (y : N → ℝ) :
    gramMatrix X *ᵥ (constrainedOlsEstimate X R r y - multipleOlsEstimate X y) =
      -(Rᵀ *ᵥ ((R * (gramMatrix X)⁻¹ * Rᵀ)⁻¹ *ᵥ (R *ᵥ multipleOlsEstimate X y - r))) := by
  rw [constrainedOlsEstimate_def, sub_sub_cancel_left, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hX, Matrix.one_mulVec]

/-- Exact constrained Pythagorean decomposition: for any parameter vector $\beta$ satisfying
$R\beta = r$,
$$\mathcal{L}(X, y; \beta) = \mathcal{L}(X, y; \tilde{\beta}) +
\sum_{i \in N} \bigl(X(\beta - \tilde{\beta})\bigr)_i^2.$$ -/
theorem olsObjective_eq_add_of_constrainedOlsEstimate
    {X : Matrix N K ℝ} (hX : IsUnit (gramMatrix X).det)
    {R : Matrix Q K ℝ} (hR : Function.Injective Rᵀ.mulVec)
    {r : Q → ℝ} {y : N → ℝ} {β : K → ℝ} (hβ : R *ᵥ β = r) :
    olsObjective X y β =
      olsObjective X y (constrainedOlsEstimate X R r y) +
        ∑ i : N, (X *ᵥ (β - constrainedOlsEstimate X R r y)) i ^ 2 := by
  set βHat := multipleOlsEstimate X y
  set βTilde := constrainedOlsEstimate X R r y
  have hnorm : gramMatrix X *ᵥ βHat = Xᵀ *ᵥ y := gramMatrix_mulVec_multipleOlsEstimate hX y
  have h1 := olsObjective_eq_add_of_normalEq hnorm β
  have h2 := olsObjective_eq_add_of_normalEq hnorm βTilde
  have hsplit : β - βHat = (β - βTilde) + (βTilde - βHat) := by abel
  have horth : (∑ i : N, (X *ᵥ (β - βTilde)) i * (X *ᵥ (βTilde - βHat)) i) = 0 := by
    have hdot : (∑ i : N, (X *ᵥ (β - βTilde)) i * (X *ᵥ (βTilde - βHat)) i) =
        (β - βTilde) ⬝ᵥ (gramMatrix X *ᵥ (βTilde - βHat)) := by
      change (X *ᵥ (β - βTilde)) ⬝ᵥ (X *ᵥ (βTilde - βHat)) = _
      rw [← dotProduct_transpose_mulVec, Matrix.mulVec_mulVec, ← gramMatrix_def]
    rw [hdot, gramMatrix_mulVec_constrainedOlsEstimate_sub hX R r y, dotProduct_neg,
      dotProduct_transpose_mulVec, Matrix.mulVec_sub, hβ, mulVec_constrainedOlsEstimate hX hR r y,
      sub_self, zero_dotProduct, neg_zero]
  have hsum_sq : (∑ i : N, (X *ᵥ (β - βHat)) i ^ 2) =
      (∑ i : N, (X *ᵥ (β - βTilde)) i ^ 2) + (∑ i : N, (X *ᵥ (βTilde - βHat)) i ^ 2) := by
    have hterm : ∀ i : N, (X *ᵥ (β - βHat)) i ^ 2 =
        (X *ᵥ (β - βTilde)) i ^ 2 + (X *ᵥ (βTilde - βHat)) i ^ 2 +
          2 * ((X *ᵥ (β - βTilde)) i * (X *ᵥ (βTilde - βHat)) i) := fun i ↦ by
      rw [hsplit, Matrix.mulVec_add, Pi.add_apply]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, horth, mul_zero, add_zero]
  linarith

/-- Unique global constrained optimality: $\beta$ is feasible ($R\beta = r$) and minimizes
`olsObjective X y` on $\{\beta' \mid R\beta' = r\}$ if and only if
$\beta = \tilde{\beta}(X, R, r, y)$. -/
theorem isMinOn_olsObjective_constrained_iff
    {X : Matrix N K ℝ} (hX : IsUnit (gramMatrix X).det)
    {R : Matrix Q K ℝ} (hR : Function.Injective Rᵀ.mulVec)
    (r : Q → ℝ) (y : N → ℝ) (β : K → ℝ) :
    R *ᵥ β = r ∧ IsMinOn (olsObjective X y) {β' | R *ᵥ β' = r} β ↔
      β = constrainedOlsEstimate X R r y := by
  refine ⟨fun ⟨hβ, hmin⟩ ↦ ?_, fun heq ↦ ?_⟩
  · have hmem : constrainedOlsEstimate X R r y ∈ {β' | R *ᵥ β' = r} :=
      mulVec_constrainedOlsEstimate hX hR r y
    have hle : olsObjective X y β ≤ olsObjective X y (constrainedOlsEstimate X R r y) :=
      hmin hmem
    rw [olsObjective_eq_add_of_constrainedOlsEstimate hX hR hβ] at hle
    have hsq0 : (∑ i : N, (X *ᵥ (β - constrainedOlsEstimate X R r y)) i ^ 2) = 0 :=
      le_antisymm (by linarith) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg _)] at hsq0
    have hX0 : X *ᵥ (β - constrainedOlsEstimate X R r y) = 0 := by
      ext i
      exact sq_eq_zero_iff.mp (hsq0 i (Finset.mem_univ i))
    have hinj : Function.Injective X.mulVec := (isUnit_det_gramMatrix_iff_injective X).mp hX
    rw [Matrix.mulVec_sub, sub_eq_zero] at hX0
    exact hinj hX0
  · subst heq
    refine ⟨mulVec_constrainedOlsEstimate hX hR r y, fun β' hβ' ↦ ?_⟩
    change olsObjective X y (constrainedOlsEstimate X R r y) ≤ olsObjective X y β'
    rw [olsObjective_eq_add_of_constrainedOlsEstimate hX hR hβ']
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)

/-- Exact sum-of-squares excess of constrained over unconstrained OLS:
$$\mathcal{L}(X, y; \tilde{\beta}) - \mathcal{L}(X, y; \hat{\beta}) =
(R\hat{\beta} - r)^\top \bigl(R (X^\top X)^{-1} R^\top\bigr)^{-1} (R\hat{\beta} - r).$$ -/
theorem olsObjective_constrained_sub_unconstrained
    {X : Matrix N K ℝ} (hX : IsUnit (gramMatrix X).det)
    {R : Matrix Q K ℝ} (hR : Function.Injective Rᵀ.mulVec)
    (r : Q → ℝ) (y : N → ℝ) :
    olsObjective X y (constrainedOlsEstimate X R r y) -
        olsObjective X y (multipleOlsEstimate X y) =
      (R *ᵥ multipleOlsEstimate X y - r) ⬝ᵥ
        ((R * (gramMatrix X)⁻¹ * Rᵀ)⁻¹ *ᵥ (R *ᵥ multipleOlsEstimate X y - r)) := by
  set βHat := multipleOlsEstimate X y
  set βTilde := constrainedOlsEstimate X R r y
  set V := R * (gramMatrix X)⁻¹ * Rᵀ
  set d := R *ᵥ βHat - r
  have hV : IsUnit V.det := isUnit_det_restrictionCov hX hR
  have hobj := olsObjective_eq_add_of_normalEq (gramMatrix_mulVec_multipleOlsEstimate hX y) βTilde
  have hquad : (∑ i : N, (X *ᵥ (βTilde - βHat)) i ^ 2) =
      (βTilde - βHat) ⬝ᵥ (gramMatrix X *ᵥ (βTilde - βHat)) :=
    (dotProduct_gramMatrix_mulVec X (βTilde - βHat)).symm
  have hsub : βTilde - βHat = -((gramMatrix X)⁻¹ *ᵥ (Rᵀ *ᵥ (V⁻¹ *ᵥ d))) := by
    dsimp [βTilde, βHat, V, d]
    rw [constrainedOlsEstimate_def, sub_sub_cancel_left]
  have hgram_sub : gramMatrix X *ᵥ (βTilde - βHat) = -(Rᵀ *ᵥ (V⁻¹ *ᵥ d)) := by
    dsimp [βTilde, βHat, V, d]
    exact gramMatrix_mulVec_constrainedOlsEstimate_sub hX R r y
  rw [sub_eq_of_eq_add' hobj, hquad, hgram_sub, hsub, neg_dotProduct_neg,
    dotProduct_transpose_mulVec, restrictionCov_cancel hX hR, dotProduct_comm]

/-- Exact algebraic equivalence between the linear-hypothesis $F$ statistic and the Wald statistic
evaluated at the residual-variance plug-in covariance estimator
$\hat{V} = \frac{\mathrm{RSS}}{|N| - |K|} (X^\top X)^{-1}$:
$F(X, R, r, y) = W(R, r, \hat{\beta}, \hat{V}) / |Q|$. -/
theorem linearFStat_eq_div_card_linearWaldStat
    {X : Matrix N K ℝ} {R : Matrix Q K ℝ} (r : Q → ℝ) (y : N → ℝ)
    (hQ : 0 < Fintype.card Q) (hKN : Fintype.card K < Fintype.card N)
    (hRSS : olsObjective X y (multipleOlsEstimate X y) ≠ 0)
    (hX : IsUnit (gramMatrix X).det) (hR : Function.Injective Rᵀ.mulVec)
    {VHat : Matrix K K ℝ}
    (hVHat : VHat = (olsObjective X y (multipleOlsEstimate X y) /
      (Fintype.card N - Fintype.card K : ℝ)) • (gramMatrix X)⁻¹) :
    linearFStat X R r y = linearWaldStat R r (multipleOlsEstimate X y) VHat / Fintype.card Q := by
  have hq_ne : (Fintype.card Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hQ.ne'
  have hdf_pos : (0 : ℝ) < (Fintype.card N : ℝ) - (Fintype.card K : ℝ) := by
    have hlt : (Fintype.card K : ℝ) < (Fintype.card N : ℝ) := by exact_mod_cast hKN
    linarith
  set sSq : ℝ := olsObjective X y (multipleOlsEstimate X y) /
    ((Fintype.card N : ℝ) - (Fintype.card K : ℝ))
  have hsSq_ne : sSq ≠ 0 := div_ne_zero hRSS hdf_pos.ne'
  have hV_unit : IsUnit (R * (gramMatrix X)⁻¹ * Rᵀ).det := isUnit_det_restrictionCov hX hR
  have hRV : R * VHat * Rᵀ = sSq • (R * (gramMatrix X)⁻¹ * Rᵀ) := by
    rw [hVHat, Matrix.mul_smul, Matrix.smul_mul]
  have hRV_inv : (R * VHat * Rᵀ)⁻¹ = sSq⁻¹ • (R * (gramMatrix X)⁻¹ * Rᵀ)⁻¹ := by
    rw [hRV, matrix_inv_smul hsSq_ne hV_unit]
  rw [linearFStat_def, linearWaldStat_def, hRV_inv, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul, ← olsObjective_constrained_sub_unconstrained hX hR r y]
  dsimp [sSq]
  field_simp [hq_ne, hRSS, hdf_pos.ne']

end ConstrainedTheory

section FiniteSampleDistribution

private lemma toEuclideanLin_ofLp_eq {m n : Type*} [Finite m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (v : EuclideanSpace ℝ n) :
    (A.toEuclideanLin v).ofLp = A *ᵥ v.ofLp := by
  have := Fintype.ofFinite m
  ext i
  rw [Matrix.toLpLin_apply]

private lemma injective_toEuclideanLin {m n : Type*} [Finite m] [Fintype n] [DecidableEq n]
    {A : Matrix m n ℝ} (hA : Function.Injective A.mulVec) :
    Function.Injective A.toEuclideanLin := by
  intro u v huv
  have hof : (A.toEuclideanLin u).ofLp = (A.toEuclideanLin v).ofLp := congrArg WithLp.ofLp huv
  rw [toEuclideanLin_ofLp_eq, toEuclideanLin_ofLp_eq] at hof
  exact WithLp.ofLp_injective 2 (hA hof)

private lemma inner_toEuclideanLin_eq_dotProduct {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) (u : EuclideanSpace ℝ n) (w : EuclideanSpace ℝ m) :
    ⟪A.toEuclideanLin u, w⟫ = (A *ᵥ u.ofLp) ⬝ᵥ w.ofLp := by
  rw [PiLp.inner_apply, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← toEuclideanLin_ofLp_eq]
  simp [mul_comm]

private lemma norm_sq_sub_toEuclideanLin {N K : Type*} [Fintype N] [Fintype K] [DecidableEq K]
    (X : Matrix N K ℝ) (y : EuclideanSpace ℝ N) (β : K → ℝ) :
    ‖y - X.toEuclideanLin (WithLp.toLp 2 β)‖ ^ 2 = olsObjective X y.ofLp β := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, olsObjective_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsub : (y - X.toEuclideanLin (WithLp.toLp 2 β)) i = y.ofLp i - (X *ᵥ β) i := by
    change y.ofLp i - (X.toEuclideanLin (WithLp.toLp 2 β)).ofLp i = _
    rw [toEuclideanLin_ofLp_eq]
  rw [hsub]
  simp [sq]

/-- Exact finite-sample Fisher--Snedecor null distribution for the linear-hypothesis $F$ test:
in the Gaussian linear model $Y = X\beta + \sigma U$ with $U \sim \mathcal{N}(0, I_N)$,
$\sigma \neq 0$, full column rank $X$, full row rank $R$, $0 < |Q|$, $|K| < |N|$, and null
hypothesis $R\beta = 0$, the statistic $F(X, R, 0, Y)$ follows
`fisherSnedecorMeasure (Fintype.card Q) (Fintype.card N - Fintype.card K)`. -/
theorem hasLaw_linearFStat_fisherSnedecor
    {N K Q : Type*} [Fintype N] [Fintype K] [DecidableEq K] [Fintype Q] [DecidableEq Q]
    (X : Matrix N K ℝ) (R : Matrix Q K ℝ) (β : K → ℝ) (σ : ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → EuclideanSpace ℝ N}
    (Y : Ω → N → ℝ)
    (hY : ∀ ω, Y ω = (X.toEuclideanLin (WithLp.toLp 2 β) + σ • U ω).ofLp)
    (hU : HasLaw U (stdGaussian (EuclideanSpace ℝ N)) P)
    (hσ : σ ≠ 0) (hRβ : R *ᵥ β = 0)
    (hQ : 0 < Fintype.card Q) (hKN : Fintype.card K < Fintype.card N)
    (hX : Function.Injective X.mulVec) (hR : Function.Injective Rᵀ.mulVec) :
    HasLaw (fun ω ↦ linearFStat X R 0 (Y ω))
      (fisherSnedecorMeasure (Fintype.card Q) (Fintype.card N - Fintype.card K)) P := by
  classical
  let E := EuclideanSpace ℝ N
  let V₂ : Submodule ℝ E := LinearMap.range X.toEuclideanLin
  let V₁ : Submodule ℝ E := (LinearMap.ker R.toEuclideanLin).map X.toEuclideanLin
  have hV₁₂ : V₁ ≤ V₂ := LinearMap.map_le_range
  have hX_inj : Function.Injective X.toEuclideanLin := injective_toEuclideanLin hX
  have hR_inj : Function.Injective Rᵀ.toEuclideanLin := injective_toEuclideanLin hR
  have hX_unit : IsUnit (gramMatrix X).det := (isUnit_det_gramMatrix_iff_injective X).mpr hX
  have hdim_V₂ : Module.finrank ℝ V₂ = Fintype.card K := by
    rw [LinearMap.finrank_range_of_inj hX_inj, finrank_euclideanSpace]
  have hdim_V₂p : Module.finrank ℝ ↥(V₂ᗮ) = Fintype.card N - Fintype.card K := by
    have h := V₂.finrank_add_finrank_orthogonal
    rw [hdim_V₂, finrank_euclideanSpace] at h
    omega
  have hrange_le : LinearMap.range Rᵀ.toEuclideanLin ≤ (LinearMap.ker R.toEuclideanLin)ᗮ := by
    rintro _ ⟨u, rfl⟩ v hv
    rw [LinearMap.mem_ker] at hv
    have hRv : R *ᵥ v.ofLp = 0 := by
      rw [← toEuclideanLin_ofLp_eq, hv]
      rfl
    rw [real_inner_comm, inner_toEuclideanLin_eq_dotProduct, dotProduct_comm,
      dotProduct_transpose_mulVec, hRv, zero_dotProduct]
  have hle_ker :
      Fintype.card Q ≤ Fintype.card K - Module.finrank ℝ (LinearMap.ker R.toEuclideanLin) := by
    have hmono := Submodule.finrank_mono hrange_le
    rw [LinearMap.finrank_range_of_inj hR_inj, finrank_euclideanSpace] at hmono
    have horth := (LinearMap.ker R.toEuclideanLin).finrank_add_finrank_orthogonal
    rw [finrank_euclideanSpace] at horth
    omega
  have hker_le :
      Fintype.card K - Module.finrank ℝ (LinearMap.ker R.toEuclideanLin) ≤ Fintype.card Q := by
    have hrn := LinearMap.finrank_range_add_finrank_ker R.toEuclideanLin
    rw [finrank_euclideanSpace] at hrn
    have hle : Module.finrank ℝ (LinearMap.range R.toEuclideanLin) ≤ Fintype.card Q := by
      simpa [finrank_euclideanSpace] using
        Submodule.finrank_le (LinearMap.range R.toEuclideanLin)
    omega
  have hdim_V₁ : Module.finrank ℝ V₁ = Fintype.card K - Fintype.card Q := by
    rw [← (Submodule.equivMapOfInjective X.toEuclideanLin hX_inj
      (LinearMap.ker R.toEuclideanLin)).finrank_eq]
    omega
  have hdim_inf : Module.finrank ℝ ↥(V₂ ⊓ V₁ᗮ) = Fintype.card Q := by
    have hsup : V₁ ⊔ (V₂ ⊓ V₁ᗮ) = V₂ := by
      refine le_antisymm (sup_le hV₁₂ inf_le_left) fun z hz ↦ ?_
      have hz1 : V₁.starProjection z ∈ V₁ := Submodule.starProjection_apply_mem V₁ z
      have hz2 : V₁ᗮ.starProjection z ∈ V₂ ⊓ V₁ᗮ := by
        refine ⟨?_, Submodule.starProjection_apply_mem V₁ᗮ z⟩
        rw [Submodule.starProjection_orthogonal_val]
        exact sub_mem hz (hV₁₂ hz1)
      rw [← V₁.starProjection_add_starProjection_orthogonal z]
      exact add_mem (Submodule.mem_sup_left hz1) (Submodule.mem_sup_right hz2)
    have hdisj : Disjoint V₁ (V₂ ⊓ V₁ᗮ) := by
      rw [Submodule.disjoint_def]
      intro z hz1 hz2
      exact Submodule.disjoint_def.mp V₁.orthogonal_disjoint z hz1 hz2.2
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq V₁ (V₂ ⊓ V₁ᗮ)
    rw [hsup, disjoint_iff.mp hdisj, finrank_bot, add_zero, hdim_V₂, hdim_V₁] at hsum
    omega
  have hproj_V₂ : ∀ z : E,
      V₂.starProjection z = X.toEuclideanLin (WithLp.toLp 2 (multipleOlsEstimate X z.ofLp)) := by
    intro z
    have hmem : X.toEuclideanLin (WithLp.toLp 2 (multipleOlsEstimate X z.ofLp)) ∈ V₂ := ⟨_, rfl⟩
    refine Submodule.eq_starProjection_of_mem_orthogonal hmem ?_
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨v, rfl⟩
    rw [inner_toEuclideanLin_eq_dotProduct]
    have hsub : (z - X.toEuclideanLin (WithLp.toLp 2 (multipleOlsEstimate X z.ofLp))).ofLp =
        multipleOlsResidual X z.ofLp := by
      ext i
      change z.ofLp i - (X.toEuclideanLin (WithLp.toLp 2 (multipleOlsEstimate X z.ofLp))).ofLp i = _
      rw [toEuclideanLin_ofLp_eq]
      rfl
    rw [hsub, ← dotProduct_transpose_mulVec, transpose_mulVec_multipleOlsResidual hX_unit z.ofLp,
      dotProduct_zero]
  have hproj_V₁ : ∀ z : E,
      V₁.starProjection z =
        X.toEuclideanLin (WithLp.toLp 2 (constrainedOlsEstimate X R 0 z.ofLp)) := by
    intro z
    set βTilde := constrainedOlsEstimate X R 0 z.ofLp
    have hmem : X.toEuclideanLin (WithLp.toLp 2 βTilde) ∈ V₁ := by
      refine ⟨WithLp.toLp 2 βTilde, ?_, rfl⟩
      change R.toEuclideanLin (WithLp.toLp 2 βTilde) = 0
      apply WithLp.ofLp_injective 2
      rw [toEuclideanLin_ofLp_eq]
      exact mulVec_constrainedOlsEstimate hX_unit hR 0 z.ofLp
    refine Submodule.eq_starProjection_of_mem_orthogonal hmem ?_
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨v, hv, rfl⟩
    change R.toEuclideanLin v = 0 at hv
    have hRv : R *ᵥ v.ofLp = 0 := by
      rw [← toEuclideanLin_ofLp_eq, hv]
      rfl
    have hsplit : z - X.toEuclideanLin (WithLp.toLp 2 βTilde) =
        (z - V₂.starProjection z) +
          (V₂.starProjection z - X.toEuclideanLin (WithLp.toLp 2 βTilde)) := by
      abel
    have horth1 : ⟪X.toEuclideanLin v, z - V₂.starProjection z⟫ = 0 := by
      rw [← Submodule.starProjection_orthogonal_val]
      exact (Submodule.mem_orthogonal V₂ _).mp (Submodule.starProjection_apply_mem V₂ᗮ z) _
        ⟨v, rfl⟩
    have horth2 : ⟪X.toEuclideanLin v,
        V₂.starProjection z - X.toEuclideanLin (WithLp.toLp 2 βTilde)⟫ = 0 := by
      rw [hproj_V₂, ← map_sub, ← WithLp.toLp_sub, inner_toEuclideanLin_eq_dotProduct,
        toEuclideanLin_ofLp_eq, ← dotProduct_transpose_mulVec, Matrix.mulVec_mulVec,
        ← gramMatrix_def]
      have hneg : gramMatrix X *ᵥ (multipleOlsEstimate X z.ofLp - βTilde) =
          Rᵀ *ᵥ ((R * (gramMatrix X)⁻¹ * Rᵀ)⁻¹ *ᵥ (R *ᵥ multipleOlsEstimate X z.ofLp - 0)) := by
        have h := gramMatrix_mulVec_constrainedOlsEstimate_sub hX_unit R 0 z.ofLp
        rw [← neg_sub (multipleOlsEstimate X z.ofLp) βTilde, Matrix.mulVec_neg, neg_inj] at h
        exact h
      rw [hneg, dotProduct_transpose_mulVec, hRv, zero_dotProduct]
    rw [hsplit, inner_add_right, horth1, horth2, add_zero]
  have hnorm_V₂p : ∀ z : E,
      ‖V₂ᗮ.starProjection z‖ ^ 2 = olsObjective X z.ofLp (multipleOlsEstimate X z.ofLp) := by
    intro z
    rw [Submodule.starProjection_orthogonal_val, hproj_V₂, norm_sq_sub_toEuclideanLin]
  have hnorm_V₁p : ∀ z : E,
      ‖V₁ᗮ.starProjection z‖ ^ 2 =
        olsObjective X z.ofLp (constrainedOlsEstimate X R 0 z.ofLp) := by
    intro z
    rw [Submodule.starProjection_orthogonal_val, hproj_V₁, norm_sq_sub_toEuclideanLin]
  have hnorm_inf : ∀ z : E,
      ‖(V₂ ⊓ V₁ᗮ).starProjection z‖ ^ 2 =
        olsObjective X z.ofLp (constrainedOlsEstimate X R 0 z.ofLp) -
          olsObjective X z.ofLp (multipleOlsEstimate X z.ofLp) := by
    intro z
    have hdecomp : V₁ᗮ.starProjection z =
        V₂ᗮ.starProjection z + (V₂ ⊓ V₁ᗮ).starProjection z := by
      rw [Submodule.starProjection_orthogonal_val, Submodule.starProjection_orthogonal_val,
        Submodule.starProjection_eq_add_inf_orthogonal hV₁₂, add_apply]
      abel
    have horth : ⟪V₂ᗮ.starProjection z, (V₂ ⊓ V₁ᗮ).starProjection z⟫ = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal V₂ _).mp (Submodule.starProjection_apply_mem V₂ᗮ z) _
        (Submodule.starProjection_apply_mem (V₂ ⊓ V₁ᗮ) z).1
    have hpyth : ‖V₁ᗮ.starProjection z‖ ^ 2 =
        ‖V₂ᗮ.starProjection z‖ ^ 2 + ‖(V₂ ⊓ V₁ᗮ).starProjection z‖ ^ 2 := by
      rw [hdecomp, norm_add_sq_real, horth]
      ring
    rw [← hnorm_V₁p z, ← hnorm_V₂p z]
    linarith
  have hμ : X.toEuclideanLin (WithLp.toLp 2 β) ∈ V₁ := by
    refine ⟨WithLp.toLp 2 β, ?_, rfl⟩
    change R.toEuclideanLin (WithLp.toLp 2 β) = 0
    apply WithLp.ofLp_injective 2
    rw [toEuclideanLin_ofLp_eq]
    exact hRβ
  have hd₁ : 0 < Module.finrank ℝ ↥(V₂ ⊓ V₁ᗮ) := by omega
  have hd₂ : 0 < Module.finrank ℝ ↥(V₂ᗮ) := by omega
  have hlaw := hU.fisherSnedecor_starProjection_linearModel hV₁₂ hμ hσ hd₁ hd₂
  have hsub_cast : ((Fintype.card N - Fintype.card K : ℕ) : ℝ) =
      (Fintype.card N : ℝ) - (Fintype.card K : ℝ) := Nat.cast_sub hKN.le
  have heq_rv : (fun ω ↦
        (‖(V₂ ⊓ V₁ᗮ).starProjection (X.toEuclideanLin (WithLp.toLp 2 β) + σ • U ω)‖ ^ 2 /
            Module.finrank ℝ ↥(V₂ ⊓ V₁ᗮ)) /
          (‖V₂ᗮ.starProjection (X.toEuclideanLin (WithLp.toLp 2 β) + σ • U ω)‖ ^ 2 /
            Module.finrank ℝ ↥(V₂ᗮ))) =
      fun ω ↦ linearFStat X R 0 (Y ω) := by
    funext ω
    set z : E := X.toEuclideanLin (WithLp.toLp 2 β) + σ • U ω
    have hz : z.ofLp = Y ω := (hY ω).symm
    rw [hnorm_inf z, hnorm_V₂p z, hdim_inf, hdim_V₂p, hsub_cast, hz, linearFStat_def]
  rw [heq_rv, hdim_inf, hdim_V₂p, hsub_cast] at hlaw
  exact hlaw

end FiniteSampleDistribution

end ConstrainedOLSAndWaldF

/-! ### Part 4: Concrete Heteroskedastic and Constrained Regression Witness -/

section ConcreteWitness

private lemma inv_diagonal_of_mul_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    {u v : n → ℝ} (h : ∀ i, u i * v i = 1) :
    (Matrix.diagonal u)⁻¹ = Matrix.diagonal v := by
  refine Matrix.inv_eq_left_inv ?_
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [mul_comm, h]
  · simp [hij]

/-- Concrete non-vacuity witness on $\mathrm{Fin}\ 5 \times \mathrm{Fin}\ 3$ with two linear
restrictions ($Q = \mathrm{Fin}\ 2$) and a non-identity heteroskedastic covariance matrix
$\Omega = \mathrm{diag}(1, 2, 4, 2, 1)$, verifying Aitken BLUE strict variance dominance over OLS,
GLS unbiasedness and exact covariance under Gaussian noise, constrained OLS estimates, Wald and $F$
statistics, and the exact $F_{2, 2}$ null law. -/
theorem glsConstrainedWald_fin_five_three_witness :
    let Ω : Matrix (Fin 5) (Fin 5) ℝ := Matrix.diagonal ![1, 2, 4, 2, 1]
    let X : Matrix (Fin 5) (Fin 3) ℝ := Matrix.of fun i j ↦
      match i, j with | 0, 0 => 1 | 1, 1 => 1 | 2, 2 => 1 | 3, 2 => 1 | _, _ => 0
    let R : Matrix (Fin 2) (Fin 3) ℝ :=
      Matrix.of fun q k ↦ if (q : ℕ) = (k : ℕ) then 1 else 0
    let y : Fin 5 → ℝ := ![2, 2, 1, 1, 2]
    let C : Matrix (Fin 3) (Fin 5) ℝ := (gramMatrix X)⁻¹ * Xᵀ
    let VHat : Matrix (Fin 3) (Fin 3) ℝ :=
      (olsObjective X y (multipleOlsEstimate X y) /
        (Fintype.card (Fin 5) - Fintype.card (Fin 3) : ℝ)) • (gramMatrix X)⁻¹
    let P₅ := stdGaussian (EuclideanSpace ℝ (Fin 5))
    let β₀ : Fin 3 → ℝ := ![0, 0, 1]
    let d : Fin 5 → ℝ := ![1, √2, 2, √2, 1]
    let Y_gls : EuclideanSpace ℝ (Fin 5) → Fin 5 → ℝ := fun x i ↦ (X *ᵥ β₀) i + d i * x i
    Ω ≠ 1 ∧ Ω.PosDef ∧ Function.Injective X.mulVec ∧ Function.Injective Rᵀ.mulVec ∧
      C * X = 1 ∧ (C * Ω * Cᵀ - glsDispersionMatrix Ω X).PosSemidef ∧
      glsDispersionMatrix Ω X 2 2 < (C * Ω * Cᵀ) 2 2 ∧
      (∀ j : Fin 3, ∫ x, glsEstimator Ω X (Y_gls x) j ∂P₅ = β₀ j) ∧
      (∀ j k : Fin 3,
        cov[fun x ↦ glsEstimator Ω X (Y_gls x) j,
          fun x ↦ glsEstimator Ω X (Y_gls x) k; P₅] = glsDispersionMatrix Ω X j k) ∧
      multipleOlsEstimate X y = ![2, 2, 1] ∧
      constrainedOlsEstimate X R 0 y = ![0, 0, 1] ∧
      linearWaldStat R 0 (multipleOlsEstimate X y) VHat = 4 ∧
      linearFStat X R 0 y = 2 ∧
      HasLaw
        (fun x ↦ linearFStat X R 0 ((X.toEuclideanLin (WithLp.toLp 2 β₀) + (3 : ℝ) • x).ofLp))
        (fisherSnedecorMeasure 2 2) P₅ := by
  intro Ω X R y C VHat P₅ β₀ d Y_gls
  have hΩ_ne : Ω ≠ 1 := fun h ↦ by
    have h1 := congrFun (congrFun h 1) 1
    simp [Ω] at h1
  have hΩ_pos : Ω.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hgram_eq : gramMatrix X = Matrix.diagonal ![1, 1, 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [gramMatrix_apply, X, Fin.sum_univ_five]; norm_num
  have hX_unit : IsUnit (gramMatrix X).det := by
    rw [hgram_eq, Matrix.det_diagonal, Fin.prod_univ_three, isUnit_iff_ne_zero]; norm_num
  have hX_inj : Function.Injective X.mulVec := (isUnit_det_gramMatrix_iff_injective X).mp hX_unit
  have hR_inj : Function.Injective Rᵀ.mulVec := fun u v huv ↦ by
    ext q; fin_cases q
    · simpa [R, Matrix.mulVec, dotProduct] using congrFun huv 0
    · simpa [R, Matrix.mulVec, dotProduct] using congrFun huv 1
  have hgram_inv : (gramMatrix X)⁻¹ = Matrix.diagonal ![1, 1, 1 / 2] :=
    hgram_eq ▸ inv_diagonal_of_mul_eq_one fun i ↦ by fin_cases i <;> norm_num
  have hglsGram_eq : glsGramMatrix Ω X = Matrix.diagonal ![1, 1 / 2, 3 / 4] := by
    have hΩinv : Ω⁻¹ = Matrix.diagonal ![1, 1 / 2, 1 / 4, 1 / 2, 1] :=
      inv_diagonal_of_mul_eq_one fun i ↦ by fin_cases i <;> norm_num
    rw [glsGramMatrix_def, hΩinv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [X, Matrix.mul_apply, Fin.sum_univ_five, Function.swap]; norm_num
  have hglsDisp_eq : glsDispersionMatrix Ω X = Matrix.diagonal ![1, 2, 4 / 3] :=
    glsDispersionMatrix_def Ω X ▸ hglsGram_eq ▸
      inv_diagonal_of_mul_eq_one fun i ↦ by fin_cases i <;> norm_num
  have hCX : C * X = 1 := by
    rw [show C = (gramMatrix X)⁻¹ * Xᵀ from rfl, Matrix.mul_assoc, ← gramMatrix_def,
      Matrix.nonsing_inv_mul _ hX_unit]
  have hBLUE := aitken_blue_cov_sub_posSemidef hΩ_pos hX_inj hCX
  have hvar_lt : glsDispersionMatrix Ω X 2 2 < (C * Ω * Cᵀ) 2 2 := by
    have hgls22 : glsDispersionMatrix Ω X 2 2 = 4 / 3 := by simp [hglsDisp_eq]
    have hC22 : (C * Ω * Cᵀ) 2 2 = 3 / 2 := by
      rw [show C = (gramMatrix X)⁻¹ * Xᵀ from rfl, hgram_inv]
      simp [Ω, X, Matrix.mul_apply, Fin.sum_univ_five, Fin.sum_univ_three, Function.swap]
      norm_num
    linarith
  have hε_mem : ∀ i : Fin 5, MemLp (fun x : EuclideanSpace ℝ (Fin 5) ↦ d i * x i) 2 P₅ := fun i ↦ by
    have hL := ((IsGaussian.hasGaussianLaw_id (μ := P₅)).map
      (innerSL ℝ (EuclideanSpace.single i (1 : ℝ)))).memLp_two
    simpa [innerSL_apply_apply, EuclideanSpace.inner_single_left] using hL.const_mul (d i)
  have hε_mean : ∀ i : Fin 5, ∫ x : EuclideanSpace ℝ (Fin 5), d i * x i ∂P₅ = 0 := fun i ↦ by
    have h0 := integral_strongDual_stdGaussian (innerSL ℝ (EuclideanSpace.single i (1 : ℝ)))
    simp only [innerSL_apply_apply, EuclideanSpace.inner_single_left, map_one, one_mul] at h0
    rw [integral_const_mul, h0, mul_zero]
  have hε_cov : ∀ i i' : Fin 5,
      cov[fun x : EuclideanSpace ℝ (Fin 5) ↦ d i * x i,
        fun x : EuclideanSpace ℝ (Fin 5) ↦ d i' * x i'; P₅] = Ω i i' := fun i i' ↦ by
    rw [covariance_const_mul_left, covariance_const_mul_right]
    have hcb := covarianceBilin_apply_eq_cov (IsGaussian.hasGaussianLaw_id (μ := P₅)).memLp_two
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i' (1 : ℝ))
    rw [covarianceBilin_stdGaussian, innerSL_apply_apply, EuclideanSpace.inner_single_left] at hcb
    have hcov_id : cov[fun x : EuclideanSpace ℝ (Fin 5) ↦ x i,
        fun x : EuclideanSpace ℝ (Fin 5) ↦ x i'; P₅] = if i = i' then (1 : ℝ) else 0 := by
      simpa [EuclideanSpace.inner_single_left, eq_comm] using hcb.symm
    rw [hcov_id]
    fin_cases i <;> fin_cases i' <;> simp [Ω, d]; norm_num
  have hint_gls := integral_glsEstimator Ω X β₀ Y_gls (fun x i ↦ d i * x i) (fun _ _ ↦ rfl)
    (fun i ↦ (hε_mem i).integrable one_le_two) hε_mean hΩ_pos hX_inj
  have hcov_gls := cov_glsEstimator Ω X β₀ Y_gls (fun x i ↦ d i * x i) (fun _ _ ↦ rfl)
    hε_mem hε_cov hΩ_pos hX_inj
  have hβHat : multipleOlsEstimate X y = ![2, 2, 1] := by
    rw [multipleOlsEstimate_def, hgram_inv]; ext j
    fin_cases j <;>
      simp [X, y, Matrix.mulVec, dotProduct, Fin.sum_univ_five, Fin.sum_univ_three]; norm_num
  have hβTilde : constrainedOlsEstimate X R 0 y = ![0, 0, 1] := by
    have hRVR : (R * (gramMatrix X)⁻¹ * Rᵀ)⁻¹ = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      refine Matrix.inv_eq_left_inv ?_
      rw [Matrix.one_mul, hgram_inv]; ext i j
      fin_cases i <;> fin_cases j <;> simp [R, Matrix.mul_apply, Fin.sum_univ_three, Function.swap]
    have hRβHat : R *ᵥ ![2, 2, 1] = ![2, 2] := by
      ext q; fin_cases q <;> simp [R, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [constrainedOlsEstimate_def, hβHat, hRβHat, sub_zero, hRVR, Matrix.one_mulVec, hgram_inv]
    ext k; fin_cases k <;>
      simp [R, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.vecHead, Matrix.vecTail]
  have hRSS : olsObjective X y (multipleOlsEstimate X y) = 4 := by
    rw [olsObjective_def, hβHat, Fin.sum_univ_five]
    simp [X, y, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; norm_num
  have hRSS_c : olsObjective X y (constrainedOlsEstimate X R 0 y) = 12 := by
    rw [olsObjective_def, hβTilde, Fin.sum_univ_five]
    simp [X, y, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; norm_num
  have hF_eq : linearFStat X R 0 y = 2 := by rw [linearFStat_def, hRSS_c, hRSS]; norm_num
  have hW_eq : linearWaldStat R 0 (multipleOlsEstimate X y) VHat = 4 := by
    have hF_wald := linearFStat_eq_div_card_linearWaldStat
      0 y (by decide : 0 < Fintype.card (Fin 2))
      (by decide : Fintype.card (Fin 3) < Fintype.card (Fin 5))
      (by rw [hRSS]; norm_num) hX_unit hR_inj (rfl : VHat = _)
    rw [hF_eq] at hF_wald; simp only [Fintype.card_fin] at hF_wald; linarith
  have hRβ₀ : R *ᵥ β₀ = 0 := by
    ext q; fin_cases q <;> simp [R, β₀, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hlaw : HasLaw
      (fun x ↦ linearFStat X R 0 ((X.toEuclideanLin (WithLp.toLp 2 β₀) + (3 : ℝ) • x).ofLp))
      (fisherSnedecorMeasure 2 2) P₅ := by
    have hU : HasLaw (id : EuclideanSpace ℝ (Fin 5) → EuclideanSpace ℝ (Fin 5)) P₅ P₅ :=
      ⟨aemeasurable_id, Measure.map_id⟩
    convert hasLaw_linearFStat_fisherSnedecor X R β₀ (3 : ℝ)
      (fun x ↦ (X.toEuclideanLin (WithLp.toLp 2 β₀) + (3 : ℝ) • x).ofLp)
      (fun _ ↦ rfl) hU (by norm_num) hRβ₀ (by decide) (by decide) hX_inj hR_inj using 2 <;>
      norm_num
  exact ⟨hΩ_ne, hΩ_pos, hX_inj, hR_inj, hCX, hBLUE, hvar_lt, hint_gls, hcov_gls,
    hβHat, hβTilde, hW_eq, hF_eq, hlaw⟩

end ConcreteWitness

end ProbabilityTheory
