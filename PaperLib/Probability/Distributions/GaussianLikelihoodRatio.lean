module

public import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Likelihood Ratio of Multivariate Gaussian Distributions

This module develops the Radon–Nikodym likelihood ratio
`multivariateGaussianLikelihoodRatio μ μHat S SHat δ` between two nondegenerate multivariate
Gaussian densities on `EuclideanSpace ℝ ι`, establishes its exact quadratic-form representation,
characterizes when its supremum is finite (`BddAbove`) in terms of positive semidefiniteness of
`S⁻¹ - SHat⁻¹` and a range-membership condition, computes its closed-form maximizer and maximum,
relates it to the measure-level Radon–Nikodym derivative `multivariateGaussian μ S` with respect
to `multivariateGaussian μHat SHat`, and specializes to one-dimensional `gaussianPDFReal`.

## Main declarations

* `ProbabilityTheory.multivariateGaussianLikelihoodRatio`: ratio of multivariate Gaussian
  densities `multivariateGaussianPDFReal μ S δ / multivariateGaussianPDFReal μHat SHat δ`, with
  `multivariateGaussianLikelihoodRatio_def`, `multivariateGaussianLikelihoodRatio_nonneg`,
  `multivariateGaussianLikelihoodRatio_pos`, `multivariateGaussianLikelihoodRatio_self`,
  `continuous_multivariateGaussianLikelihoodRatio`, and
  `multivariateGaussianLikelihoodRatio_eq`.
* `ProbabilityTheory.absolutelyContinuous_multivariateGaussian`,
  `ProbabilityTheory.multivariateGaussian_eq_withDensity_likelihoodRatio`,
  `ProbabilityTheory.rnDeriv_multivariateGaussian_eq_likelihoodRatio`: measure-theoretic
  Radon–Nikodym link between nondegenerate `ProbabilityTheory.multivariateGaussian` laws.
* `ProbabilityTheory.multivariateGaussianLikelihoodMaximizer`,
  `ProbabilityTheory.multivariateGaussianLikelihoodMax`: closed-form maximizer and maximum
  likelihood ratio when `S⁻¹ - SHat⁻¹` is positive definite, with `_def` lemmas and
  `toEuclideanLin_multivariateGaussianLikelihoodMaximizer`.
* `ProbabilityTheory.multivariateGaussian_quadForm_sub_eq`: completing-the-square identity for
  the difference of precision quadratic forms.
* `ProbabilityTheory.multivariateGaussianLikelihoodRatio_le_max`,
  `ProbabilityTheory.multivariateGaussianLikelihoodRatio_lt_max_of_ne`,
  `ProbabilityTheory.isGreatest_range_multivariateGaussianLikelihoodRatio`,
  `ProbabilityTheory.iSup_multivariateGaussianLikelihoodRatio_eq`,
  `ProbabilityTheory.iSup_ofReal_multivariateGaussianLikelihoodRatio_eq`,
  `ProbabilityTheory.multivariateGaussianLikelihoodMax_eq_sqrt_det_div_of_eq_mean`:
  attainment, strict uniqueness, and `ℝ`/`ℝ≥0∞` suprema in the positive-definite difference case.
* `ProbabilityTheory.isGreatest_range_multivariateGaussianLikelihoodRatio_of_posSemidef`,
  `ProbabilityTheory.isGreatest_range_multivariateGaussianLikelihoodRatio_of_eq_mean`:
  attainment in the positive-semidefinite difference case under range membership (including equal
  means).
* `ProbabilityTheory.bddAbove_range_multivariateGaussianLikelihoodRatio_iff`,
  `ProbabilityTheory.not_bddAbove_range_multivariateGaussianLikelihoodRatio_of_eq_cov_ne_mean`:
  complete characterization of boundedness of the likelihood ratio and equal-covariance
  unboundedness witness.
* `ProbabilityTheory.multivariateGaussianPDFReal_fin_one`,
  `ProbabilityTheory.gaussianPDFReal_div_eq`, `ProbabilityTheory.gaussianPDFReal_div_le`,
  `ProbabilityTheory.gaussianPDFReal_div_maximizer_eq`,
  `ProbabilityTheory.isGreatest_range_gaussianPDFReal_div`,
  `ProbabilityTheory.bddAbove_range_gaussianPDFReal_div_iff`,
  `ProbabilityTheory.not_bddAbove_range_gaussianPDFReal_div_of_eq_of_ne`:
  one-dimensional `gaussianPDFReal` specialization.
-/

@[expose] public section

noncomputable section

open MeasureTheory Matrix Real TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Multivariate Gaussian Likelihood Ratio and Radon–Nikodym Link -/

section LikelihoodRatio

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The real-valued likelihood ratio between two multivariate Gaussian densities with means
`μ`, `μHat` and covariance matrices `S`, `SHat` on `EuclideanSpace ℝ ι`. -/
noncomputable def multivariateGaussianLikelihoodRatio
    (μ μHat : EuclideanSpace ℝ ι) (S SHat : Matrix ι ι ℝ) (δ : EuclideanSpace ℝ ι) : ℝ :=
  TauCeti.Probability.multivariateGaussianPDFReal μ S δ /
    TauCeti.Probability.multivariateGaussianPDFReal μHat SHat δ

/-- Defining formula for `multivariateGaussianLikelihoodRatio`. -/
theorem multivariateGaussianLikelihoodRatio_def
    (μ μHat : EuclideanSpace ℝ ι) (S SHat : Matrix ι ι ℝ) :
    multivariateGaussianLikelihoodRatio μ μHat S SHat =
      fun δ ↦ TauCeti.Probability.multivariateGaussianPDFReal μ S δ /
        TauCeti.Probability.multivariateGaussianPDFReal μHat SHat δ :=
  rfl

/-- The multivariate Gaussian likelihood ratio is everywhere nonnegative. -/
theorem multivariateGaussianLikelihoodRatio_nonneg
    (μ μHat : EuclideanSpace ℝ ι) (S SHat : Matrix ι ι ℝ) (δ : EuclideanSpace ℝ ι) :
    0 ≤ multivariateGaussianLikelihoodRatio μ μHat S SHat δ :=
  div_nonneg (multivariateGaussianPDFReal_nonneg μ S δ)
    (multivariateGaussianPDFReal_nonneg μHat SHat δ)

/-- The multivariate Gaussian likelihood ratio between identical nondegenerate densities is `1`. -/
@[simp, grind =]
theorem multivariateGaussianLikelihoodRatio_self
    {μ : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ} (hS : S.PosDef) (δ : EuclideanSpace ℝ ι) :
    multivariateGaussianLikelihoodRatio μ μ S S δ = 1 :=
  div_self (multivariateGaussianPDFReal_pos hS.det_pos μ δ).ne'

/-- When `S` and `SHat` are positive definite, the multivariate Gaussian likelihood ratio is
strictly positive everywhere. -/
theorem multivariateGaussianLikelihoodRatio_pos
    {μ μHat : EuclideanSpace ℝ ι} {S SHat : Matrix ι ι ℝ}
    (hS : S.PosDef) (hSHat : SHat.PosDef) (δ : EuclideanSpace ℝ ι) :
    0 < multivariateGaussianLikelihoodRatio μ μHat S SHat δ :=
  div_pos (multivariateGaussianPDFReal_pos hS.det_pos μ δ)
    (multivariateGaussianPDFReal_pos hSHat.det_pos μHat δ)

/-- Closed-form exponential representation of `multivariateGaussianLikelihoodRatio` for
positive-definite covariance matrices `S` and `SHat`. -/
theorem multivariateGaussianLikelihoodRatio_eq
    {μ μHat : EuclideanSpace ℝ ι} {S SHat : Matrix ι ι ℝ}
    (hS : S.PosDef) (hSHat : SHat.PosDef) (δ : EuclideanSpace ℝ ι) :
    multivariateGaussianLikelihoodRatio μ μHat S SHat δ =
      Real.sqrt (SHat.det / S.det) *
        Real.exp (-(1 / 2 : ℝ) *
          (⟪δ - μ, S⁻¹.toEuclideanLin (δ - μ)⟫ -
            ⟪δ - μHat, SHat⁻¹.toEuclideanLin (δ - μHat)⟫)) := by
  have hdet : 0 < S.det := hS.det_pos
  have hdetHat : 0 < SHat.det := hSHat.det_pos
  have hpi : (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos (by positivity) _).ne'
  have hrpow_eq : ∀ {a : ℝ}, 0 < a → a ^ (-(1 : ℝ) / 2) = (Real.sqrt a)⁻¹ := by
    intro a ha
    rw [show (-(1 : ℝ) / 2) = -(1 / 2 : ℝ) by ring, Real.rpow_neg ha.le, Real.sqrt_eq_rpow]
  rw [multivariateGaussianLikelihoodRatio, multivariateGaussianPDFReal_def,
    multivariateGaussianPDFReal_def]
  dsimp only
  rw [hrpow_eq hdet, hrpow_eq hdetHat, mul_div_mul_comm, mul_div_mul_comm, div_self hpi, one_mul,
    inv_div_inv, Real.sqrt_div hdetHat.le, ← Real.exp_sub]
  congr 2
  ring

private lemma continuous_inner_toEuclideanLin (A : Matrix ι ι ℝ) (m : EuclideanSpace ℝ ι) :
    Continuous (fun δ : EuclideanSpace ℝ ι ↦ ⟪δ - m, A.toEuclideanLin (δ - m)⟫) := by
  have hlin : Continuous (fun δ : EuclideanSpace ℝ ι ↦ A.toEuclideanLin (δ - m)) :=
    (A.toEuclideanLin.continuous_of_finiteDimensional).comp (continuous_id.sub continuous_const)
  exact (continuous_id.sub continuous_const).inner hlin

/-- When `S` and `SHat` are positive definite, the multivariate Gaussian likelihood ratio is
continuous on `EuclideanSpace ℝ ι`. -/
theorem continuous_multivariateGaussianLikelihoodRatio
    {μ μHat : EuclideanSpace ℝ ι} {S SHat : Matrix ι ι ℝ}
    (hS : S.PosDef) (hSHat : SHat.PosDef) :
    Continuous (multivariateGaussianLikelihoodRatio μ μHat S SHat) := by
  have heq : multivariateGaussianLikelihoodRatio μ μHat S SHat =
      fun δ ↦ Real.sqrt (SHat.det / S.det) *
        Real.exp (-(1 / 2 : ℝ) *
          (⟪δ - μ, S⁻¹.toEuclideanLin (δ - μ)⟫ -
            ⟪δ - μHat, SHat⁻¹.toEuclideanLin (δ - μHat)⟫)) :=
    funext (multivariateGaussianLikelihoodRatio_eq hS hSHat)
  rw [heq]
  exact continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul
    ((continuous_inner_toEuclideanLin S⁻¹ μ).sub (continuous_inner_toEuclideanLin SHat⁻¹ μHat))))

/-- Any two nondegenerate multivariate Gaussian measures are mutually (in particular, one-sided)
absolutely continuous. -/
theorem absolutelyContinuous_multivariateGaussian
    {μ μHat : EuclideanSpace ℝ ι} {S SHat : Matrix ι ι ℝ}
    (hS : S.PosDef) (hSHat : SHat.PosDef) :
    ProbabilityTheory.multivariateGaussian μ S ≪
      ProbabilityTheory.multivariateGaussian μHat SHat := by
  rw [multivariateGaussian_eq_withDensity hS, multivariateGaussian_eq_withDensity hSHat]
  refine (withDensity_absolutelyContinuous _ _).trans ?_
  exact withDensity_absolutelyContinuous'
    (measurable_multivariateGaussianPDF μHat SHat).aemeasurable
    (ae_of_all _ fun δ ↦ (multivariateGaussianPDF_pos hSHat.det_pos μHat δ).ne')

/-- For positive-definite `S` and `SHat`, `multivariateGaussian μ S` equals
`multivariateGaussian μHat SHat` weighted by `ENNReal.ofReal` of the likelihood ratio. -/
theorem multivariateGaussian_eq_withDensity_likelihoodRatio
    {μ μHat : EuclideanSpace ℝ ι} {S SHat : Matrix ι ι ℝ}
    (hS : S.PosDef) (hSHat : SHat.PosDef) :
    ProbabilityTheory.multivariateGaussian μ S =
      (ProbabilityTheory.multivariateGaussian μHat SHat).withDensity
        (fun δ ↦ ENNReal.ofReal (multivariateGaussianLikelihoodRatio μ μHat S SHat δ)) := by
  rw [multivariateGaussian_eq_withDensity hS, multivariateGaussian_eq_withDensity hSHat,
    ← withDensity_mul _ (measurable_multivariateGaussianPDF μHat SHat)
      (continuous_multivariateGaussianLikelihoodRatio hS hSHat).measurable.ennreal_ofReal]
  congr 1
  ext δ
  simp only [Pi.mul_apply, multivariateGaussianPDF_def]
  rw [← ENNReal.ofReal_mul (multivariateGaussianPDFReal_nonneg μHat SHat δ),
    multivariateGaussianLikelihoodRatio,
    mul_div_cancel₀ _ (multivariateGaussianPDFReal_pos hSHat.det_pos μHat δ).ne']

/-- For positive-definite `S` and `SHat`, the Radon–Nikodym derivative of
`multivariateGaussian μ S` with respect to `multivariateGaussian μHat SHat` agrees almost surely
with `ENNReal.ofReal` of the likelihood ratio. -/
theorem rnDeriv_multivariateGaussian_eq_likelihoodRatio
    {μ μHat : EuclideanSpace ℝ ι} {S SHat : Matrix ι ι ℝ}
    (hS : S.PosDef) (hSHat : SHat.PosDef) :
    (ProbabilityTheory.multivariateGaussian μ S).rnDeriv
        (ProbabilityTheory.multivariateGaussian μHat SHat) =ᵐ[
          ProbabilityTheory.multivariateGaussian μHat SHat]
      fun δ ↦ ENNReal.ofReal (multivariateGaussianLikelihoodRatio μ μHat S SHat δ) := by
  rw [multivariateGaussian_eq_withDensity_likelihoodRatio hS hSHat]
  exact Measure.rnDeriv_withDensity _
    (continuous_multivariateGaussianLikelihoodRatio hS hSHat).measurable.ennreal_ofReal

end LikelihoodRatio

/-! ### 2. Completing the Square, Maximizer, and Attainment -/

section MaximizerAndAttainment

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Candidate maximizer `(S⁻¹ - SHat⁻¹)⁻¹ (S⁻¹ μ - SHat⁻¹ μHat)` of the multivariate Gaussian
likelihood ratio when `S⁻¹ - SHat⁻¹` is invertible. -/
noncomputable def multivariateGaussianLikelihoodMaximizer
    (μ μHat : EuclideanSpace ℝ ι) (S SHat : Matrix ι ι ℝ) : EuclideanSpace ℝ ι :=
  (S⁻¹ - SHat⁻¹)⁻¹.toEuclideanLin (S⁻¹.toEuclideanLin μ - SHat⁻¹.toEuclideanLin μHat)

/-- Defining formula for `multivariateGaussianLikelihoodMaximizer`. -/
theorem multivariateGaussianLikelihoodMaximizer_def
    (μ μHat : EuclideanSpace ℝ ι) (S SHat : Matrix ι ι ℝ) :
    multivariateGaussianLikelihoodMaximizer μ μHat S SHat =
      (S⁻¹ - SHat⁻¹)⁻¹.toEuclideanLin (S⁻¹.toEuclideanLin μ - SHat⁻¹.toEuclideanLin μHat) :=
  rfl

/-- At zero means, `multivariateGaussianLikelihoodMaximizer` vanishes. -/
@[simp, grind =]
theorem multivariateGaussianLikelihoodMaximizer_zero_means (S SHat : Matrix ι ι ℝ) :
    multivariateGaussianLikelihoodMaximizer (0 : EuclideanSpace ℝ ι) 0 S SHat = 0 := by
  simp [multivariateGaussianLikelihoodMaximizer]

/-- Candidate maximum value of the multivariate Gaussian likelihood ratio, obtained by evaluating
`multivariateGaussianLikelihoodRatio` at `multivariateGaussianLikelihoodMaximizer`. -/
noncomputable def multivariateGaussianLikelihoodMax
    (μ μHat : EuclideanSpace ℝ ι) (S SHat : Matrix ι ι ℝ) : ℝ :=
  multivariateGaussianLikelihoodRatio μ μHat S SHat
    (multivariateGaussianLikelihoodMaximizer μ μHat S SHat)

/-- Defining formula for `multivariateGaussianLikelihoodMax`. -/
theorem multivariateGaussianLikelihoodMax_def
    (μ μHat : EuclideanSpace ℝ ι) (S SHat : Matrix ι ι ℝ) :
    multivariateGaussianLikelihoodMax μ μHat S SHat =
      multivariateGaussianLikelihoodRatio μ μHat S SHat
        (multivariateGaussianLikelihoodMaximizer μ μHat S SHat) :=
  rfl

/-- For identical nondegenerate Gaussian parameters, `multivariateGaussianLikelihoodMax` is `1`. -/
@[simp, grind =]
theorem multivariateGaussianLikelihoodMax_self
    {μ : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    multivariateGaussianLikelihoodMax μ μ S S = 1 :=
  multivariateGaussianLikelihoodRatio_self hS _

private lemma inner_toEuclideanLin_symm {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (u v : EuclideanSpace ℝ ι) :
    ⟪u, A.toEuclideanLin v⟫ = ⟪v, A.toEuclideanLin u⟫ :=
  (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA u v).symm.trans (real_inner_comm _ _)

private lemma inner_toEuclideanLin_eq_dotProduct_mulVec (A : Matrix ι ι ℝ)
    (v : EuclideanSpace ℝ ι) :
    ⟪v, A.toEuclideanLin v⟫ = star v.ofLp ⬝ᵥ A.mulVec v.ofLp := by
  have hmul : (A.toEuclideanLin v).ofLp = A.mulVec v.ofLp :=
    Matrix.ofLp_toLpLin (p := 2) (q := 2) A v
  rw [PiLp.inner_apply, dotProduct_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (A.toEuclideanLin v).ofLp i * v.ofLp i = (A.mulVec v.ofLp) i * star (v.ofLp i)
  rw [hmul, star_trivial]

private lemma inner_toEuclideanLin_nonneg_of_posSemidef {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (v : EuclideanSpace ℝ ι) :
    0 ≤ ⟪v, A.toEuclideanLin v⟫ := by
  rw [inner_toEuclideanLin_eq_dotProduct_mulVec]
  exact hA.dotProduct_mulVec_nonneg v.ofLp

private lemma inner_toEuclideanLin_pos_of_posDef {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {v : EuclideanSpace ℝ ι} (hv : v ≠ 0) :
    0 < ⟪v, A.toEuclideanLin v⟫ := by
  rw [inner_toEuclideanLin_eq_dotProduct_mulVec]
  have hof : v.ofLp ≠ 0 := fun h ↦ hv (WithLp.ofLp_injective 2 h)
  exact hA.dotProduct_mulVec_pos hof

/-- Completing-the-square identity for the difference of precision quadratic forms: if `δ₀` solves
`(S⁻¹ - SHat⁻¹).toEuclideanLin δ₀ = S⁻¹.toEuclideanLin μ - SHat⁻¹.toEuclideanLin μHat`, then
the quadratic form difference splits additively into its value at `δ₀` and the quadratic form of
`S⁻¹ - SHat⁻¹` at `δ - δ₀`. -/
theorem multivariateGaussian_quadForm_sub_eq
    {μ μHat : EuclideanSpace ℝ ι} {S SHat : Matrix ι ι ℝ}
    (hS : S.PosDef) (hSHat : SHat.PosDef) {δ₀ : EuclideanSpace ℝ ι}
    (hδ₀ : (S⁻¹ - SHat⁻¹).toEuclideanLin δ₀ =
      S⁻¹.toEuclideanLin μ - SHat⁻¹.toEuclideanLin μHat)
    (δ : EuclideanSpace ℝ ι) :
    ⟪δ - μ, S⁻¹.toEuclideanLin (δ - μ)⟫ - ⟪δ - μHat, SHat⁻¹.toEuclideanLin (δ - μHat)⟫ =
      (⟪δ₀ - μ, S⁻¹.toEuclideanLin (δ₀ - μ)⟫ -
        ⟪δ₀ - μHat, SHat⁻¹.toEuclideanLin (δ₀ - μHat)⟫) +
      ⟪δ - δ₀, (S⁻¹ - SHat⁻¹).toEuclideanLin (δ - δ₀)⟫ := by
  have hsym₁ := inner_toEuclideanLin_symm hS.isHermitian.inv
  have hsym₂ := inner_toEuclideanLin_symm hSHat.isHermitian.inv
  set d : EuclideanSpace ℝ ι := δ - δ₀
  have hsplit₁ : δ - μ = (δ₀ - μ) + d := by simp [d]
  have hsplit₂ : δ - μHat = (δ₀ - μHat) + d := by simp [d]
  have hcross : ⟪d, S⁻¹.toEuclideanLin (δ₀ - μ)⟫ - ⟪d, SHat⁻¹.toEuclideanLin (δ₀ - μHat)⟫ = 0 := by
    have hlin : S⁻¹.toEuclideanLin (δ₀ - μ) - SHat⁻¹.toEuclideanLin (δ₀ - μHat) = 0 := by
      have hsub : (S⁻¹ - SHat⁻¹).toEuclideanLin δ₀ =
          S⁻¹.toEuclideanLin δ₀ - SHat⁻¹.toEuclideanLin δ₀ := by
        simp [map_sub]
      rw [map_sub, map_sub]
      rw [hsub] at hδ₀
      have heq : S⁻¹.toEuclideanLin δ₀ - S⁻¹.toEuclideanLin μ -
          (SHat⁻¹.toEuclideanLin δ₀ - SHat⁻¹.toEuclideanLin μHat) =
          (S⁻¹.toEuclideanLin δ₀ - SHat⁻¹.toEuclideanLin δ₀) -
          (S⁻¹.toEuclideanLin μ - SHat⁻¹.toEuclideanLin μHat) := by abel
      rw [heq, hδ₀, sub_self]
    rw [← inner_sub_right, hlin, inner_zero_right]
  have hsublin : (S⁻¹ - SHat⁻¹).toEuclideanLin d =
      S⁻¹.toEuclideanLin d - SHat⁻¹.toEuclideanLin d := by
    simp [map_sub]
  rw [hsplit₁, hsplit₂, map_add, map_add, inner_add_left, inner_add_right, inner_add_right,
    inner_add_left, inner_add_right, inner_add_right, hsublin, inner_sub_right,
    hsym₁ (δ₀ - μ) d, hsym₂ (δ₀ - μHat) d]
  linarith [hcross]

/-- When `S⁻¹ - SHat⁻¹` is positive definite, `multivariateGaussianLikelihoodMaximizer` solves the
normal equation
`(S⁻¹ - SHat⁻¹).toEuclideanLin δ₀ = S⁻¹.toEuclideanLin μ - SHat⁻¹.toEuclideanLin μHat`. -/
theorem toEuclideanLin_multivariateGaussianLikelihoodMaximizer
    {μ μHat : EuclideanSpace ℝ ι} {S SHat : Matrix ι ι ℝ}
    (hdiff : (S⁻¹ - SHat⁻¹).PosDef) :
    (S⁻¹ - SHat⁻¹).toEuclideanLin (multivariateGaussianLikelihoodMaximizer μ μHat S SHat) =
      S⁻¹.toEuclideanLin μ - SHat⁻¹.toEuclideanLin μHat := by
  rw [multivariateGaussianLikelihoodMaximizer_def]
  have hmul : (S⁻¹ - SHat⁻¹) * (S⁻¹ - SHat⁻¹)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdiff.det_pos.ne')
  have hcomp : ∀ y : EuclideanSpace ℝ ι,
      (S⁻¹ - SHat⁻¹).toEuclideanLin ((S⁻¹ - SHat⁻¹)⁻¹.toEuclideanLin y) = y := by
    intro y
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hmul]
    simp
  exact hcomp _

/-- In the positive-definite difference case, every point `δ` has likelihood ratio bounded above by
`multivariateGaussianLikelihoodMax`. -/
theorem multivariateGaussianLikelihoodRatio_le_max
    {μ μHat : EuclideanSpace ℝ ι} {S SHat : Matrix ι ι ℝ}
    (hS : S.PosDef) (hSHat : SHat.PosDef) (hdiff : (S⁻¹ - SHat⁻¹).PosDef)
    (δ : EuclideanSpace ℝ ι) :
    multivariateGaussianLikelihoodRatio μ μHat S SHat δ ≤
      multivariateGaussianLikelihoodMax μ μHat S SHat := by
  rw [multivariateGaussianLikelihoodMax_def,
    multivariateGaussianLikelihoodRatio_eq hS hSHat δ,
    multivariateGaussianLikelihoodRatio_eq hS hSHat _]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.sqrt_nonneg _)
  rw [multivariateGaussian_quadForm_sub_eq hS hSHat
    (toEuclideanLin_multivariateGaussianLikelihoodMaximizer hdiff) δ]
  have hnonneg := inner_toEuclideanLin_nonneg_of_posSemidef hdiff.posSemidef
    (δ - multivariateGaussianLikelihoodMaximizer μ μHat S SHat)
  linarith

/-- In the positive-definite difference case, `multivariateGaussianLikelihoodMaximizer` is the
strictly unique maximizer of the likelihood ratio. -/
theorem multivariateGaussianLikelihoodRatio_lt_max_of_ne
    {μ μHat : EuclideanSpace ℝ ι} {S SHat : Matrix ι ι ℝ}
    (hS : S.PosDef) (hSHat : SHat.PosDef) (hdiff : (S⁻¹ - SHat⁻¹).PosDef)
    {δ : EuclideanSpace ℝ ι}
    (hδ : δ ≠ multivariateGaussianLikelihoodMaximizer μ μHat S SHat) :
    multivariateGaussianLikelihoodRatio μ μHat S SHat δ <
      multivariateGaussianLikelihoodMax μ μHat S SHat := by
  rw [multivariateGaussianLikelihoodMax_def,
    multivariateGaussianLikelihoodRatio_eq hS hSHat δ,
    multivariateGaussianLikelihoodRatio_eq hS hSHat _]
  refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_)
    (Real.sqrt_pos.mpr (div_pos hSHat.det_pos hS.det_pos))
  rw [multivariateGaussian_quadForm_sub_eq hS hSHat
    (toEuclideanLin_multivariateGaussianLikelihoodMaximizer hdiff) δ]
  have hpos := inner_toEuclideanLin_pos_of_posDef hdiff (sub_ne_zero.mpr hδ)
  linarith

/-- When `S⁻¹ - SHat⁻¹` is positive definite, `multivariateGaussianLikelihoodMax` is the greatest
element of the range of the multivariate Gaussian likelihood ratio. -/
theorem isGreatest_range_multivariateGaussianLikelihoodRatio
    {μ μHat : EuclideanSpace ℝ ι} {S SHat : Matrix ι ι ℝ}
    (hS : S.PosDef) (hSHat : SHat.PosDef) (hdiff : (S⁻¹ - SHat⁻¹).PosDef) :
    IsGreatest (Set.range (multivariateGaussianLikelihoodRatio μ μHat S SHat))
      (multivariateGaussianLikelihoodMax μ μHat S SHat) := by
  refine ⟨⟨multivariateGaussianLikelihoodMaximizer μ μHat S SHat, rfl⟩, ?_⟩
  rintro _ ⟨δ, rfl⟩
  exact multivariateGaussianLikelihoodRatio_le_max hS hSHat hdiff δ

/-- Real-valued supremum of the multivariate Gaussian likelihood ratio in the positive-definite
difference case. -/
theorem iSup_multivariateGaussianLikelihoodRatio_eq
    {μ μHat : EuclideanSpace ℝ ι} {S SHat : Matrix ι ι ℝ}
    (hS : S.PosDef) (hSHat : SHat.PosDef) (hdiff : (S⁻¹ - SHat⁻¹).PosDef) :
    (⨆ δ, multivariateGaussianLikelihoodRatio μ μHat S SHat δ) =
      multivariateGaussianLikelihoodMax μ μHat S SHat :=
  (isGreatest_range_multivariateGaussianLikelihoodRatio hS hSHat hdiff).csSup_eq

/-- Extended nonnegative real (`ℝ≥0∞`) supremum of `ENNReal.ofReal` of the multivariate Gaussian
likelihood ratio in the positive-definite difference case. -/
theorem iSup_ofReal_multivariateGaussianLikelihoodRatio_eq
    {μ μHat : EuclideanSpace ℝ ι} {S SHat : Matrix ι ι ℝ}
    (hS : S.PosDef) (hSHat : SHat.PosDef) (hdiff : (S⁻¹ - SHat⁻¹).PosDef) :
    (⨆ δ, ENNReal.ofReal (multivariateGaussianLikelihoodRatio μ μHat S SHat δ)) =
      ENNReal.ofReal (multivariateGaussianLikelihoodMax μ μHat S SHat) :=
  le_antisymm
    (iSup_le fun δ ↦ ENNReal.ofReal_le_ofReal
      (multivariateGaussianLikelihoodRatio_le_max hS hSHat hdiff δ))
    (le_iSup (fun δ ↦ ENNReal.ofReal (multivariateGaussianLikelihoodRatio μ μHat S SHat δ))
      (multivariateGaussianLikelihoodMaximizer μ μHat S SHat))

/-- When the means coincide and `S⁻¹ - SHat⁻¹` is positive definite, the maximum likelihood ratio
equals `Real.sqrt (SHat.det / S.det)`. -/
theorem multivariateGaussianLikelihoodMax_eq_sqrt_det_div_of_eq_mean
    {μ : EuclideanSpace ℝ ι} {S SHat : Matrix ι ι ℝ}
    (hS : S.PosDef) (hSHat : SHat.PosDef) (hdiff : (S⁻¹ - SHat⁻¹).PosDef) :
    multivariateGaussianLikelihoodMax μ μ S SHat = Real.sqrt (SHat.det / S.det) := by
  have hmax : multivariateGaussianLikelihoodMaximizer μ μ S SHat = μ := by
    apply WithLp.ofLp_injective 2
    apply hdiff.mulVec_injective
    change ((S⁻¹ - SHat⁻¹).toEuclideanLin
        (multivariateGaussianLikelihoodMaximizer μ μ S SHat)).ofLp =
      ((S⁻¹ - SHat⁻¹).toEuclideanLin μ).ofLp
    congr 1
    rw [toEuclideanLin_multivariateGaussianLikelihoodMaximizer hdiff]
    simp [map_sub]
  rw [multivariateGaussianLikelihoodMax_def, hmax,
    multivariateGaussianLikelihoodRatio_eq hS hSHat μ]
  simp

/-- In the positive-semidefinite difference case, any solution `δ₀` to the normal equation
`(S⁻¹ - SHat⁻¹).toEuclideanLin δ₀ = S⁻¹.toEuclideanLin μ - SHat⁻¹.toEuclideanLin μHat` attains
the global maximum of the multivariate Gaussian likelihood ratio. -/
theorem isGreatest_range_multivariateGaussianLikelihoodRatio_of_posSemidef
    {μ μHat : EuclideanSpace ℝ ι} {S SHat : Matrix ι ι ℝ}
    (hS : S.PosDef) (hSHat : SHat.PosDef) (hdiff : (S⁻¹ - SHat⁻¹).PosSemidef)
    {δ₀ : EuclideanSpace ℝ ι}
    (hδ₀ : (S⁻¹ - SHat⁻¹).toEuclideanLin δ₀ =
      S⁻¹.toEuclideanLin μ - SHat⁻¹.toEuclideanLin μHat) :
    IsGreatest (Set.range (multivariateGaussianLikelihoodRatio μ μHat S SHat))
      (multivariateGaussianLikelihoodRatio μ μHat S SHat δ₀) := by
  refine ⟨⟨δ₀, rfl⟩, ?_⟩
  rintro _ ⟨δ, rfl⟩
  rw [multivariateGaussianLikelihoodRatio_eq hS hSHat δ,
    multivariateGaussianLikelihoodRatio_eq hS hSHat δ₀]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.sqrt_nonneg _)
  rw [multivariateGaussian_quadForm_sub_eq hS hSHat hδ₀ δ]
  have hnonneg := inner_toEuclideanLin_nonneg_of_posSemidef hdiff (δ - δ₀)
  linarith

/-- Equal-mean specialization in the positive-semidefinite difference case: the maximum of the
likelihood ratio is `Real.sqrt (SHat.det / S.det)`, attained at `μ`. -/
theorem isGreatest_range_multivariateGaussianLikelihoodRatio_of_eq_mean
    {μ : EuclideanSpace ℝ ι} {S SHat : Matrix ι ι ℝ}
    (hS : S.PosDef) (hSHat : SHat.PosDef) (hdiff : (S⁻¹ - SHat⁻¹).PosSemidef) :
    IsGreatest (Set.range (multivariateGaussianLikelihoodRatio μ μ S SHat))
      (Real.sqrt (SHat.det / S.det)) := by
  have hδ₀ : (S⁻¹ - SHat⁻¹).toEuclideanLin μ =
      S⁻¹.toEuclideanLin μ - SHat⁻¹.toEuclideanLin μ := by
    simp [map_sub]
  have hval : multivariateGaussianLikelihoodRatio μ μ S SHat μ = Real.sqrt (SHat.det / S.det) := by
    rw [multivariateGaussianLikelihoodRatio_eq hS hSHat μ]
    simp
  simpa [hval] using
    isGreatest_range_multivariateGaussianLikelihoodRatio_of_posSemidef hS hSHat hdiff hδ₀

end MaximizerAndAttainment

/-! ### 3. Boundedness Characterization -/

section BoundednessIff

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma quadForm_sub_at_smul
    {μ μHat : EuclideanSpace ℝ ι} {S SHat : Matrix ι ι ℝ}
    (hS : S.PosDef) (hSHat : SHat.PosDef) (v : EuclideanSpace ℝ ι) (t : ℝ) :
    ⟪t • v - μ, S⁻¹.toEuclideanLin (t • v - μ)⟫ -
        ⟪t • v - μHat, SHat⁻¹.toEuclideanLin (t • v - μHat)⟫ =
      t ^ 2 * ⟪v, (S⁻¹ - SHat⁻¹).toEuclideanLin v⟫ -
        2 * t * ⟪S⁻¹.toEuclideanLin μ - SHat⁻¹.toEuclideanLin μHat, v⟫ +
        (⟪μ, S⁻¹.toEuclideanLin μ⟫ - ⟪μHat, SHat⁻¹.toEuclideanLin μHat⟫) := by
  have hsym₁ := inner_toEuclideanLin_symm hS.isHermitian.inv
  have hsym₂ := inner_toEuclideanLin_symm hSHat.isHermitian.inv
  have h1 : ⟪t • v - μ, S⁻¹.toEuclideanLin (t • v - μ)⟫ =
      t ^ 2 * ⟪v, S⁻¹.toEuclideanLin v⟫ - 2 * t * ⟪S⁻¹.toEuclideanLin μ, v⟫ +
        ⟪μ, S⁻¹.toEuclideanLin μ⟫ := by
    rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, hsym₁ μ v,
      conj_trivial, real_inner_comm v (S⁻¹.toEuclideanLin μ)]
    ring
  have h2 : ⟪t • v - μHat, SHat⁻¹.toEuclideanLin (t • v - μHat)⟫ =
      t ^ 2 * ⟪v, SHat⁻¹.toEuclideanLin v⟫ - 2 * t * ⟪SHat⁻¹.toEuclideanLin μHat, v⟫ +
        ⟪μHat, SHat⁻¹.toEuclideanLin μHat⟫ := by
    rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, hsym₂ μHat v,
      conj_trivial, real_inner_comm v (SHat⁻¹.toEuclideanLin μHat)]
    ring
  have hA : (S⁻¹ - SHat⁻¹).toEuclideanLin v = S⁻¹.toEuclideanLin v - SHat⁻¹.toEuclideanLin v := by
    simp [map_sub]
  rw [h1, h2, hA, inner_sub_right, inner_sub_left]
  ring

private lemma ratio_gt_of_quad_neg
    {μ μHat : EuclideanSpace ℝ ι} {S SHat : Matrix ι ι ℝ}
    (hS : S.PosDef) (hSHat : SHat.PosDef) {v : EuclideanSpace ℝ ι}
    (hv : ⟪v, (S⁻¹ - SHat⁻¹).toEuclideanLin v⟫ < 0) (M : ℝ) :
    ∃ δ : EuclideanSpace ℝ ι, M < multivariateGaussianLikelihoodRatio μ μHat S SHat δ := by
  set c : ℝ := Real.sqrt (SHat.det / S.det)
  have hc : 0 < c := Real.sqrt_pos.mpr (div_pos hSHat.det_pos hS.det_pos)
  set M₀ : ℝ := max 1 (M / c)
  have hM₀ : 1 ≤ M₀ := le_max_left _ _
  have hlog : 0 ≤ Real.log M₀ := Real.log_nonneg hM₀
  set b : EuclideanSpace ℝ ι := S⁻¹.toEuclideanLin μ - SHat⁻¹.toEuclideanLin μHat
  set C₀ : ℝ := ⟪μ, S⁻¹.toEuclideanLin μ⟫ - ⟪μHat, SHat⁻¹.toEuclideanLin μHat⟫
  set α : ℝ := -(1 / 2 : ℝ) * ⟪v, (S⁻¹ - SHat⁻¹).toEuclideanLin v⟫
  have hα : 0 < α := by dsimp [α]; linarith
  set R : ℝ := Real.log M₀ + |C₀ / 2| + 1
  have hR : 0 < R := by linarith [abs_nonneg (C₀ / 2)]
  set t : ℝ := max 1 ((|⟪b, v⟫| + R) / α)
  have ht1 : 1 ≤ t := le_max_left _ _
  have ht2 : (|⟪b, v⟫| + R) / α ≤ t := le_max_right _ _
  have hαt : |⟪b, v⟫| + R ≤ α * t := by linarith [(div_le_iff₀ hα).mp ht2]
  have hlin : R ≤ α * t + ⟪b, v⟫ := by linarith [neg_abs_le ⟪b, v⟫]
  have hquad : R ≤ t * (α * t + ⟪b, v⟫) := by
    calc R = 1 * R := (one_mul R).symm
      _ ≤ t * R := mul_le_mul_of_nonneg_right ht1 hR.le
      _ ≤ t * (α * t + ⟪b, v⟫) := mul_le_mul_of_nonneg_left hlin (by linarith)
  have hexp_arg : Real.log M₀ < α * t ^ 2 + ⟪b, v⟫ * t - C₀ / 2 := by
    nlinarith [le_abs_self (C₀ / 2)]
  refine ⟨t • v, ?_⟩
  rw [multivariateGaussianLikelihoodRatio_eq hS hSHat (t • v), quadForm_sub_at_smul hS hSHat]
  have harg_eq : -(1 / 2 : ℝ) * (t ^ 2 * ⟪v, (S⁻¹ - SHat⁻¹).toEuclideanLin v⟫ -
      2 * t * ⟪b, v⟫ + C₀) = α * t ^ 2 + ⟪b, v⟫ * t - C₀ / 2 := by
    dsimp [α, b, C₀]
    ring
  rw [harg_eq]
  have hexp_gt : M / c < Real.exp (α * t ^ 2 + ⟪b, v⟫ * t - C₀ / 2) := by
    calc M / c ≤ M₀ := le_max_right _ _
      _ = Real.exp (Real.log M₀) := (Real.exp_log (by linarith)).symm
      _ < Real.exp (α * t ^ 2 + ⟪b, v⟫ * t - C₀ / 2) := Real.exp_lt_exp.mpr hexp_arg
  calc M = c * (M / c) := (mul_div_cancel₀ M hc.ne').symm
    _ < c * Real.exp (α * t ^ 2 + ⟪b, v⟫ * t - C₀ / 2) := mul_lt_mul_of_pos_left hexp_gt hc

private lemma ratio_gt_of_ker_and_inner_pos
    {μ μHat : EuclideanSpace ℝ ι} {S SHat : Matrix ι ι ℝ}
    (hS : S.PosDef) (hSHat : SHat.PosDef) {v : EuclideanSpace ℝ ι}
    (hker : (S⁻¹ - SHat⁻¹).toEuclideanLin v = 0)
    (hinner : 0 < ⟪S⁻¹.toEuclideanLin μ - SHat⁻¹.toEuclideanLin μHat, v⟫) (M : ℝ) :
    ∃ δ : EuclideanSpace ℝ ι, M < multivariateGaussianLikelihoodRatio μ μHat S SHat δ := by
  set c : ℝ := Real.sqrt (SHat.det / S.det)
  have hc : 0 < c := Real.sqrt_pos.mpr (div_pos hSHat.det_pos hS.det_pos)
  set M₀ : ℝ := max 1 (M / c)
  have hM₀ : 1 ≤ M₀ := le_max_left _ _
  set b : EuclideanSpace ℝ ι := S⁻¹.toEuclideanLin μ - SHat⁻¹.toEuclideanLin μHat
  set C₀ : ℝ := ⟪μ, S⁻¹.toEuclideanLin μ⟫ - ⟪μHat, SHat⁻¹.toEuclideanLin μHat⟫
  set t : ℝ := (Real.log M₀ + |C₀ / 2| + 1) / ⟪b, v⟫
  have ht_mul : ⟪b, v⟫ * t = Real.log M₀ + |C₀ / 2| + 1 :=
    mul_div_cancel₀ _ hinner.ne'
  have hexp_arg : Real.log M₀ < ⟪b, v⟫ * t - C₀ / 2 := by
    linarith [le_abs_self (C₀ / 2)]
  refine ⟨t • v, ?_⟩
  rw [multivariateGaussianLikelihoodRatio_eq hS hSHat (t • v), quadForm_sub_at_smul hS hSHat,
    hker, inner_zero_right, mul_zero, zero_sub]
  have harg_eq : -(1 / 2 : ℝ) * (-(2 * t * ⟪b, v⟫) + C₀) = ⟪b, v⟫ * t - C₀ / 2 := by
    dsimp [b, C₀]
    ring
  rw [harg_eq]
  have hexp_gt : M / c < Real.exp (⟪b, v⟫ * t - C₀ / 2) := by
    calc M / c ≤ M₀ := le_max_right _ _
      _ = Real.exp (Real.log M₀) := (Real.exp_log (by linarith)).symm
      _ < Real.exp (⟪b, v⟫ * t - C₀ / 2) := Real.exp_lt_exp.mpr hexp_arg
  calc M = c * (M / c) := (mul_div_cancel₀ M hc.ne').symm
    _ < c * Real.exp (⟪b, v⟫ * t - C₀ / 2) := mul_lt_mul_of_pos_left hexp_gt hc

/-- **Boundedness characterization of the multivariate Gaussian likelihood ratio.**
For positive-definite covariances `S` and `SHat`, the likelihood ratio is bounded above on
`EuclideanSpace ℝ ι` if and only if `S⁻¹ - SHat⁻¹` is positive semidefinite and
`S⁻¹ μ - SHat⁻¹ μHat` lies in the range of `S⁻¹ - SHat⁻¹`. -/
theorem bddAbove_range_multivariateGaussianLikelihoodRatio_iff
    {μ μHat : EuclideanSpace ℝ ι} {S SHat : Matrix ι ι ℝ}
    (hS : S.PosDef) (hSHat : SHat.PosDef) :
    BddAbove (Set.range (multivariateGaussianLikelihoodRatio μ μHat S SHat)) ↔
      (S⁻¹ - SHat⁻¹).PosSemidef ∧
        S⁻¹.toEuclideanLin μ - SHat⁻¹.toEuclideanLin μHat ∈
          LinearMap.range (S⁻¹ - SHat⁻¹).toEuclideanLin := by
  constructor
  · intro hbdd
    obtain ⟨M, hM⟩ := hbdd
    have hle : ∀ δ, multivariateGaussianLikelihoodRatio μ μHat S SHat δ ≤ M :=
      fun δ ↦ hM ⟨δ, rfl⟩
    have hHerm : (S⁻¹ - SHat⁻¹).IsHermitian :=
      hS.isHermitian.inv.sub hSHat.isHermitian.inv
    have hPSD : (S⁻¹ - SHat⁻¹).PosSemidef := by
      by_contra hnot
      rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hnot
      push Not at hnot
      obtain ⟨x, hx⟩ := hnot hHerm
      let v : EuclideanSpace ℝ ι := WithLp.toLp 2 x
      have hv : ⟪v, (S⁻¹ - SHat⁻¹).toEuclideanLin v⟫ < 0 := by
        rwa [inner_toEuclideanLin_eq_dotProduct_mulVec]
      obtain ⟨δ, hδ⟩ := ratio_gt_of_quad_neg hS hSHat hv M
      exact not_lt_of_ge (hle δ) hδ
    refine ⟨hPSD, ?_⟩
    by_contra hb_not_mem
    set K : Submodule ℝ (EuclideanSpace ℝ ι) := LinearMap.range (S⁻¹ - SHat⁻¹).toEuclideanLin
    set b : EuclideanSpace ℝ ι := S⁻¹.toEuclideanLin μ - SHat⁻¹.toEuclideanLin μHat
    have hK_complete : CompleteSpace K :=
      K.isClosed_of_finiteDimensional.isComplete.completeSpace_coe
    have hK_proj : K.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace K
    let v : EuclideanSpace ℝ ι := b - K.starProjection b
    have hv_orth : v ∈ Kᗮ := Submodule.sub_starProjection_mem_orthogonal b
    have hsym : (S⁻¹ - SHat⁻¹).toEuclideanLin.IsSymmetric :=
      Matrix.isSymmetric_toEuclideanLin_iff.mpr hHerm
    have hv_ker : (S⁻¹ - SHat⁻¹).toEuclideanLin v = 0 := by
      rw [← LinearMap.mem_ker, ← hsym.orthogonal_range]
      exact hv_orth
    have hv_ne : v ≠ 0 := by
      intro hv0
      have hb_eq : b = K.starProjection b := sub_eq_zero.mp hv0
      exact hb_not_mem (hb_eq ▸ K.starProjection_apply_mem b)
    have hinner : 0 < ⟪b, v⟫ := by
      have hb_split : b = K.starProjection b + v := (add_sub_cancel _ _).symm
      have hproj_orth : ⟪K.starProjection b, v⟫ = 0 :=
        hv_orth (K.starProjection b) (K.starProjection_apply_mem b)
      calc 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
        _ = ⟪v, v⟫ := (real_inner_self_eq_norm_sq v).symm
        _ = ⟪K.starProjection b + v, v⟫ := by rw [inner_add_left, hproj_orth, zero_add]
        _ = ⟪b, v⟫ := by rw [← hb_split]
    obtain ⟨δ, hδ⟩ := ratio_gt_of_ker_and_inner_pos hS hSHat hv_ker hinner M
    exact not_lt_of_ge (hle δ) hδ
  · rintro ⟨hdiff, ⟨δ₀, hδ₀⟩⟩
    exact (isGreatest_range_multivariateGaussianLikelihoodRatio_of_posSemidef
      hS hSHat hdiff hδ₀).bddAbove

/-- Equal-covariance distinct-mean multivariate Gaussian likelihood ratios are never bounded
above. -/
theorem not_bddAbove_range_multivariateGaussianLikelihoodRatio_of_eq_cov_ne_mean
    {μ μHat : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    (hS : S.PosDef) (hμ : μ ≠ μHat) :
    ¬ BddAbove (Set.range (multivariateGaussianLikelihoodRatio μ μHat S S)) := by
  intro hbdd
  have hmem := (bddAbove_range_multivariateGaussianLikelihoodRatio_iff hS hS).mp hbdd |>.2
  rw [sub_self, map_zero, LinearMap.range_zero, Submodule.mem_bot, ← map_sub] at hmem
  have hmul : S * S⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hS.det_pos.ne')
  have hdiff0 : μ - μHat = 0 := by
    calc μ - μHat = (1 : Matrix ι ι ℝ).toEuclideanLin (μ - μHat) := by simp
      _ = (S * S⁻¹).toEuclideanLin (μ - μHat) := by rw [hmul]
      _ = S.toEuclideanLin (S⁻¹.toEuclideanLin (μ - μHat)) := by
          rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply]
      _ = 0 := by rw [hmem, map_zero]
  exact hμ (sub_eq_zero.mp hdiff0)

end BoundednessIff

/-! ### 4. One-Dimensional Specialization (`ProbabilityTheory.gaussianPDFReal`) -/

section OneDimensional

private lemma single_zero_eq_self (x : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace.single (0 : Fin 1) (x 0) = x := by
  ext i
  fin_cases i
  simp [EuclideanSpace.single]

private lemma inv_diagonal_fin_one (c : ℝ) :
    (Matrix.diagonal fun _ : Fin 1 ↦ c)⁻¹ = Matrix.diagonal fun _ : Fin 1 ↦ c⁻¹ := by
  simp

private lemma gaussianPDFReal_sq_apply (μ σ x : ℝ) :
    gaussianPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ x =
      (Real.sqrt (2 * π * σ ^ 2))⁻¹ * Real.exp (-(x - μ) ^ 2 / (2 * σ ^ 2)) :=
  rfl

/-- Identification of the 1D `ProbabilityTheory.gaussianPDFReal` with the 1-coordinate
`TauCeti.Probability.multivariateGaussianPDFReal`. -/
theorem multivariateGaussianPDFReal_fin_one (μ σ x : ℝ) :
    TauCeti.Probability.multivariateGaussianPDFReal
        (EuclideanSpace.single (0 : Fin 1) μ)
        (Matrix.diagonal fun _ : Fin 1 ↦ σ ^ 2)
        (EuclideanSpace.single (0 : Fin 1) x) =
      gaussianPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ x := by
  have hdet : (Matrix.diagonal fun _ : Fin 1 ↦ σ ^ 2).det = σ ^ 2 := by simp
  have hquad :
      ⟪EuclideanSpace.single (0 : Fin 1) x - EuclideanSpace.single (0 : Fin 1) μ,
        (Matrix.diagonal fun _ : Fin 1 ↦ σ ^ 2)⁻¹.toEuclideanLin
          (EuclideanSpace.single (0 : Fin 1) x - EuclideanSpace.single (0 : Fin 1) μ)⟫ =
        (x - μ) ^ 2 / σ ^ 2 := by
    rw [inv_diagonal_fin_one]
    have hmul :
        ((Matrix.diagonal fun _ : Fin 1 ↦ (σ ^ 2)⁻¹).mulVec
          (EuclideanSpace.single (0 : Fin 1) x - EuclideanSpace.single (0 : Fin 1) μ).ofLp) 0 =
          (σ ^ 2)⁻¹ * (x - μ) := by
      rw [Matrix.mulVec_diagonal]
      simp [EuclideanSpace.single]
    rw [PiLp.inner_apply, Fin.sum_univ_one]
    have hlin0 :
        (((Matrix.diagonal fun _ : Fin 1 ↦ (σ ^ 2)⁻¹).toEuclideanLin
          (EuclideanSpace.single (0 : Fin 1) x - EuclideanSpace.single (0 : Fin 1) μ)) 0) =
          (σ ^ 2)⁻¹ * (x - μ) := by
      simpa only [Matrix.toLpLin_apply] using hmul
    have hdiff0 : (EuclideanSpace.single (0 : Fin 1) x -
        EuclideanSpace.single (0 : Fin 1) μ) 0 = x - μ := by
      simp [EuclideanSpace.single]
    change (((Matrix.diagonal fun _ : Fin 1 ↦ (σ ^ 2)⁻¹).toEuclideanLin
        (EuclideanSpace.single (0 : Fin 1) x - EuclideanSpace.single (0 : Fin 1) μ)) 0) *
        (EuclideanSpace.single (0 : Fin 1) x - EuclideanSpace.single (0 : Fin 1) μ) 0 =
      (x - μ) ^ 2 / σ ^ 2
    rw [hlin0, hdiff0]
    ring
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def, gaussianPDFReal_sq_apply]
  dsimp only
  rw [hdet, hquad, Fintype.card_fin, Nat.cast_one]
  have hpref : (2 * π) ^ (-(1 : ℝ) / 2) * (σ ^ 2) ^ (-(1 : ℝ) / 2) =
      (Real.sqrt (2 * π * σ ^ 2))⁻¹ := by
    rw [show (-(1 : ℝ) / 2) = -(1 / 2 : ℝ) by ring, Real.rpow_neg (by positivity),
      Real.rpow_neg (sq_nonneg σ), ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
      ← _root_.mul_inv, ← Real.sqrt_mul (by positivity)]
  rw [hpref]
  congr 2
  ring

private lemma gaussianPDFReal_div_eq_fin_one
    (μ μHat σ σHat x : ℝ) :
    gaussianPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ x /
        gaussianPDFReal μHat ⟨σHat ^ 2, sq_nonneg σHat⟩ x =
      multivariateGaussianLikelihoodRatio
        (EuclideanSpace.single (0 : Fin 1) μ)
        (EuclideanSpace.single (0 : Fin 1) μHat)
        (Matrix.diagonal fun _ : Fin 1 ↦ σ ^ 2)
        (Matrix.diagonal fun _ : Fin 1 ↦ σHat ^ 2)
        (EuclideanSpace.single (0 : Fin 1) x) := by
  rw [multivariateGaussianLikelihoodRatio, multivariateGaussianPDFReal_fin_one μ σ x,
    multivariateGaussianPDFReal_fin_one μHat σHat x]

private lemma range_gaussianPDFReal_div_eq_fin_one
    (μ μHat σ σHat : ℝ) :
    Set.range (fun x : ℝ ↦
      gaussianPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ x /
        gaussianPDFReal μHat ⟨σHat ^ 2, sq_nonneg σHat⟩ x) =
      Set.range (multivariateGaussianLikelihoodRatio
        (EuclideanSpace.single (0 : Fin 1) μ)
        (EuclideanSpace.single (0 : Fin 1) μHat)
        (Matrix.diagonal fun _ : Fin 1 ↦ σ ^ 2)
        (Matrix.diagonal fun _ : Fin 1 ↦ σHat ^ 2)) := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨EuclideanSpace.single (0 : Fin 1) x,
      (gaussianPDFReal_div_eq_fin_one μ μHat σ σHat x).symm⟩
  · rintro ⟨δ, rfl⟩
    refine ⟨δ 0, ?_⟩
    dsimp only
    rw [gaussianPDFReal_div_eq_fin_one μ μHat σ σHat (δ 0), single_zero_eq_self]

/-- Closed-form expression for the ratio of two nondegenerate one-dimensional Gaussian densities.
-/
theorem gaussianPDFReal_div_eq
    {μ μHat σ σHat : ℝ} (hσ : 0 < σ) (hσHat : 0 < σHat) (x : ℝ) :
    gaussianPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ x /
        gaussianPDFReal μHat ⟨σHat ^ 2, sq_nonneg σHat⟩ x =
      (σHat / σ) * Real.exp ((x - μHat) ^ 2 / (2 * σHat ^ 2) - (x - μ) ^ 2 / (2 * σ ^ 2)) := by
  rw [gaussianPDFReal_sq_apply, gaussianPDFReal_sq_apply]
  have hsq1 : Real.sqrt (2 * π * σ ^ 2) = Real.sqrt (2 * π) * σ := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le]
  have hsq2 : Real.sqrt (2 * π * σHat ^ 2) = Real.sqrt (2 * π) * σHat := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hσHat.le]
  have hpi : Real.sqrt (2 * π) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [hsq1, hsq2, mul_div_mul_comm, inv_div_inv, mul_div_mul_left _ _ hpi, ← Real.exp_sub]
  congr 2
  ring

/-- Value of the 1D Gaussian likelihood ratio at its maximizer
`(σHat ^ 2 * μ - σ ^ 2 * μHat) / (σHat ^ 2 - σ ^ 2)` when `0 < σ < σHat`. -/
theorem gaussianPDFReal_div_maximizer_eq
    {μ μHat σ σHat : ℝ} (hσ : 0 < σ) (hσHat : 0 < σHat) (hlt : σ < σHat) :
    let x₀ := (σHat ^ 2 * μ - σ ^ 2 * μHat) / (σHat ^ 2 - σ ^ 2)
    gaussianPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ x₀ /
        gaussianPDFReal μHat ⟨σHat ^ 2, sq_nonneg σHat⟩ x₀ =
      (σHat / σ) * Real.exp ((μHat - μ) ^ 2 / (2 * (σHat ^ 2 - σ ^ 2))) := by
  intro x₀
  rw [gaussianPDFReal_div_eq hσ hσHat x₀]
  congr 2
  have hden : σHat ^ 2 - σ ^ 2 ≠ 0 := sub_ne_zero.mpr (by nlinarith)
  dsimp [x₀]
  field_simp [hσ.ne', hσHat.ne', hden]
  ring

/-- When `0 < σ < σHat`, the ratio of one-dimensional Gaussian densities attains its global maximum
at `(σHat ^ 2 * μ - σ ^ 2 * μHat) / (σHat ^ 2 - σ ^ 2)`, with value
`(σHat / σ) * Real.exp ((μHat - μ) ^ 2 / (2 * (σHat ^ 2 - σ ^ 2)))`. -/
theorem isGreatest_range_gaussianPDFReal_div
    {μ μHat σ σHat : ℝ} (hσ : 0 < σ) (hσHat : 0 < σHat) (hlt : σ < σHat) :
    IsGreatest
      (Set.range fun x : ℝ ↦
        gaussianPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ x /
          gaussianPDFReal μHat ⟨σHat ^ 2, sq_nonneg σHat⟩ x)
      ((σHat / σ) * Real.exp ((μHat - μ) ^ 2 / (2 * (σHat ^ 2 - σ ^ 2)))) := by
  let x₀ : ℝ := (σHat ^ 2 * μ - σ ^ 2 * μHat) / (σHat ^ 2 - σ ^ 2)
  let S₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal fun _ ↦ σ ^ 2
  let SHat₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal fun _ ↦ σHat ^ 2
  have hS₁ : S₁.PosDef := Matrix.posDef_diagonal_iff.mpr fun _ ↦ sq_pos_of_pos hσ
  have hSHat₁ : SHat₁.PosDef := Matrix.posDef_diagonal_iff.mpr fun _ ↦ sq_pos_of_pos hσHat
  have hsub_eq : S₁⁻¹ - SHat₁⁻¹ = Matrix.diagonal fun _ : Fin 1 ↦ (σ ^ 2)⁻¹ - (σHat ^ 2)⁻¹ := by
    ext i j
    fin_cases i; fin_cases j
    simp [S₁, SHat₁]
  have hdiff : (S₁⁻¹ - SHat₁⁻¹).PosSemidef := by
    rw [hsub_eq, Matrix.posSemidef_diagonal_iff]
    intro _
    exact sub_nonneg.mpr (inv_anti₀ (sq_pos_of_pos hσ) (by nlinarith))
  have hδ₀ : (S₁⁻¹ - SHat₁⁻¹).toEuclideanLin (EuclideanSpace.single (0 : Fin 1) x₀) =
      S₁⁻¹.toEuclideanLin (EuclideanSpace.single (0 : Fin 1) μ) -
        SHat₁⁻¹.toEuclideanLin (EuclideanSpace.single (0 : Fin 1) μHat) := by
    ext i
    fin_cases i
    have hden : σHat ^ 2 - σ ^ 2 ≠ 0 := sub_ne_zero.mpr (by nlinarith)
    simp only [S₁, SHat₁, inv_diagonal_fin_one, Matrix.toLpLin_apply, Matrix.sub_mulVec,
      Matrix.mulVec_diagonal, EuclideanSpace.single, PiLp.sub_apply, Pi.sub_apply,
      PiLp.single_apply, Fin.isValue]
    dsimp [x₀]
    field_simp [hσ.ne', hσHat.ne', hden]
  have hgreat := isGreatest_range_multivariateGaussianLikelihoodRatio_of_posSemidef
    hS₁ hSHat₁ hdiff hδ₀
  rw [← range_gaussianPDFReal_div_eq_fin_one μ μHat σ σHat,
    ← gaussianPDFReal_div_eq_fin_one μ μHat σ σHat x₀,
    gaussianPDFReal_div_maximizer_eq hσ hσHat hlt] at hgreat
  exact hgreat

/-- Pointwise upper bound on the ratio of two one-dimensional Gaussian densities when
`0 < σ < σHat`. -/
theorem gaussianPDFReal_div_le
    {μ μHat σ σHat : ℝ} (hσ : 0 < σ) (hσHat : 0 < σHat) (hlt : σ < σHat) (x : ℝ) :
    gaussianPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ x /
        gaussianPDFReal μHat ⟨σHat ^ 2, sq_nonneg σHat⟩ x ≤
      (σHat / σ) * Real.exp ((μHat - μ) ^ 2 / (2 * (σHat ^ 2 - σ ^ 2))) :=
  (isGreatest_range_gaussianPDFReal_div hσ hσHat hlt).2 ⟨x, rfl⟩

/-- Complete characterization of boundedness for the ratio of two nondegenerate one-dimensional
Gaussian densities: it is bounded above iff `σ < σHat` or (`σ = σHat` and `μ = μHat`). -/
theorem bddAbove_range_gaussianPDFReal_div_iff
    {μ μHat σ σHat : ℝ} (hσ : 0 < σ) (hσHat : 0 < σHat) :
    BddAbove (Set.range fun x : ℝ ↦
        gaussianPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ x /
          gaussianPDFReal μHat ⟨σHat ^ 2, sq_nonneg σHat⟩ x) ↔
      σ < σHat ∨ (σ = σHat ∧ μ = μHat) := by
  let S₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal fun _ ↦ σ ^ 2
  let SHat₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal fun _ ↦ σHat ^ 2
  have hS₁ : S₁.PosDef := Matrix.posDef_diagonal_iff.mpr fun _ ↦ sq_pos_of_pos hσ
  have hSHat₁ : SHat₁.PosDef := Matrix.posDef_diagonal_iff.mpr fun _ ↦ sq_pos_of_pos hσHat
  rw [range_gaussianPDFReal_div_eq_fin_one μ μHat σ σHat,
    bddAbove_range_multivariateGaussianLikelihoodRatio_iff hS₁ hSHat₁]
  have hsub_eq : S₁⁻¹ - SHat₁⁻¹ = Matrix.diagonal fun _ : Fin 1 ↦ (σ ^ 2)⁻¹ - (σHat ^ 2)⁻¹ := by
    ext i j
    fin_cases i; fin_cases j
    simp [S₁, SHat₁]
  constructor
  · rintro ⟨hPSD, hmem⟩
    rw [hsub_eq, Matrix.posSemidef_diagonal_iff] at hPSD
    have hle : σ ≤ σHat := by
      have h0 : 0 ≤ (σ ^ 2)⁻¹ - (σHat ^ 2)⁻¹ := hPSD 0
      have hsq : σ ^ 2 ≤ σHat ^ 2 := by
        by_contra hlt
        push Not at hlt
        have := inv_strictAnti₀ (sq_pos_of_pos hσHat) hlt
        linarith
      nlinarith
    rcases lt_or_eq_of_le hle with hlt | rfl
    · exact Or.inl hlt
    · right
      refine ⟨rfl, ?_⟩
      rw [sub_self, map_zero, LinearMap.range_zero, Submodule.mem_bot] at hmem
      have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hmem
      simp only [S₁, SHat₁, inv_diagonal_fin_one, Matrix.toLpLin_apply, Matrix.mulVec_diagonal,
        EuclideanSpace.single, PiLp.sub_apply, PiLp.single_apply, Fin.isValue, PiLp.zero_apply]
        at h0
      have h0' : (σ ^ 2)⁻¹ * μ - (σ ^ 2)⁻¹ * μHat = 0 := by simpa using h0
      have hsub : (σ ^ 2)⁻¹ * (μ - μHat) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left (inv_ne_zero (pow_ne_zero 2 hσ.ne')))
  · rintro (hlt | ⟨rfl, rfl⟩)
    · have hdiff : (S₁⁻¹ - SHat₁⁻¹).PosDef := by
        rw [hsub_eq, Matrix.posDef_diagonal_iff]
        intro _
        exact sub_pos.mpr (inv_strictAnti₀ (sq_pos_of_pos hσ) (by nlinarith))
      refine ⟨hdiff.posSemidef, ?_⟩
      exact ⟨multivariateGaussianLikelihoodMaximizer
        (EuclideanSpace.single (0 : Fin 1) μ)
        (EuclideanSpace.single (0 : Fin 1) μHat) S₁ SHat₁,
        toEuclideanLin_multivariateGaussianLikelihoodMaximizer hdiff⟩
    · refine ⟨by simp [S₁, SHat₁, Matrix.PosSemidef.zero], ?_⟩
      simp [S₁, SHat₁]

/-- Equal-variance distinct-mean one-dimensional Gaussian likelihood ratios are not bounded above.
-/
theorem not_bddAbove_range_gaussianPDFReal_div_of_eq_of_ne
    {μ μHat σ : ℝ} (hσ : 0 < σ) (hμ : μ ≠ μHat) :
    ¬ BddAbove (Set.range fun x : ℝ ↦
      gaussianPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ x /
        gaussianPDFReal μHat ⟨σ ^ 2, sq_nonneg σ⟩ x) := by
  rw [bddAbove_range_gaussianPDFReal_div_iff hσ hσ]
  rintro (hlt | ⟨_, heq⟩)
  · exact lt_irrefl σ hlt
  · exact hμ heq

end OneDimensional

end ProbabilityTheory
