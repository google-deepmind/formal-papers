module

public import PaperLib.InformationTheory.FisherInformation.Multivariate.Basic
public import PaperLib.InformationTheory.FisherInformation.Score.Basic
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Score Operators, Fisher Information, and Moments of Isotropic Multivariate Gaussians

This module (`PaperLib.Statistics.Estimation.JamesStein.GaussianScore`) develops the
quadratic-mean score regularity, Fisher information, coordinate moments, and identity-estimator
mean squared error for the isotropic multivariate Gaussian location family
`η ↦ multivariateGaussian η 1` on `EuclideanSpace ℝ ι` (and its one-dimensional and directional
specializations):

1. **Linear score functions and operators**: the real-valued score function
   `gaussianLocationScoreFun μ v y = ⟪v, y - μ⟫_ℝ`, its square-integrability under
   `multivariateGaussian μ 1`, the isometric continuous linear score operator
   `gaussianLocationScoreOp μ : EuclideanSpace ℝ ι →L[ℝ] Lp ℝ 2 (multivariateGaussian μ 1)`, and
   its coordinate companion `gaussianLocationCoordScoreOp μ`.
2. **Quadratic-mean differentiability and Fisher information**: `HasLinearScoreOpAt` for both the
   Euclidean and coordinate parametrizations via dominated convergence of the Hellinger remainder
   against Lebesgue measure, yielding `fisherMatrix = 1` and `fisherOperator = id`, together with
   directional `HasScoreAt` along `η ↦ multivariateGaussian (η • w) 1` (`fisherInfo = ‖w‖²`) and
   the 1D specialization `HasScoreAt` for `η ↦ gaussianReal η 1` (`fisherInfo = 1`).
3. **Identity-estimator MSE, coordinate second-moment continuity, and cross-covariance**: the MSE
   identity `∫ y, ‖y - μ‖² = Fintype.card ι`, exact second moments `∫ y, (y a)² = 1 + (μ a)²`
   with continuity in `μ`, coordinate-score covariance `(1 : Matrix ι ι ℝ) a i`, and `[Nontrivial]`
   witnesses on `EuclideanSpace ℝ (Fin 2)`.

## Main definitions

- `PaperLib.ProbabilityTheory.gaussianLocationScoreFun`: pointwise score function
  `y ↦ ⟪v, y - μ⟫_ℝ`.
- `PaperLib.ProbabilityTheory.gaussianLocationScoreOp`: isometric continuous linear `L²` score
  operator `EuclideanSpace ℝ ι →L[ℝ] Lp ℝ 2 (multivariateGaussian μ 1)`.
- `PaperLib.ProbabilityTheory.gaussianLocationCoordScoreOp`: coordinate-parametrization companion
  `(ι → ℝ) →L[ℝ] Lp ℝ 2 (multivariateGaussian μ 1)`.

## Main results

- `PaperLib.ProbabilityTheory.memLp_gaussianLocationScoreFun`,
  `PaperLib.ProbabilityTheory.inner_gaussianLocationScoreOp`,
  `PaperLib.ProbabilityTheory.norm_gaussianLocationScoreOp`
- `PaperLib.ProbabilityTheory.hasDirectionalScoreAt_multivariateGaussian_one`,
  `PaperLib.ProbabilityTheory.hasLinearScoreOpAt_multivariateGaussian_one`,
  `PaperLib.ProbabilityTheory.hasLinearScoreOpAt_multivariateGaussian_one_coord`,
  `PaperLib.ProbabilityTheory.fisherMatrix_gaussianLocationCoordScoreOp`,
  `PaperLib.ProbabilityTheory.fisherOperator_gaussianLocationScoreOp`
- `PaperLib.ProbabilityTheory.hasScoreAt_multivariateGaussian_one_add_smul`,
  `PaperLib.ProbabilityTheory.hasScoreAt_multivariateGaussian_one_smul`,
  `PaperLib.ProbabilityTheory.fisherInfo_multivariateGaussian_one_add_smul`,
  `PaperLib.ProbabilityTheory.fisherInfo_multivariateGaussian_one_smul`,
  `PaperLib.ProbabilityTheory.hasScoreAt_gaussianReal_one`,
  `PaperLib.ProbabilityTheory.fisherInfo_gaussianReal_one`
- `PaperLib.ProbabilityTheory.integral_norm_sub_sq_multivariateGaussian_one`,
  `PaperLib.ProbabilityTheory.integral_eval_sq_multivariateGaussian_one`,
  `PaperLib.ProbabilityTheory.continuousAt_integral_eval_sq_multivariateGaussian_one`,
  `PaperLib.ProbabilityTheory.covariance_eval_gaussianLocationCoordScoreOp`

## References

- E. L. Lehmann and G. Casella, *Theory of Point Estimation*, 2nd ed., Springer, 1998,
  DOI `10.1007/b98854`.
- A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998,
  DOI `10.1017/cbo9780511802256`.
* Paul W. Vos, *Rethinking Mean Square Error: Information, Generalized Estimation, and the
  James-Stein Paradox*, arXiv:2412.08475 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology InnerProductSpace Matrix

namespace PaperLib.ProbabilityTheory

/-! ### Linear Score Functions and Operators -/

section ScoreFunction

variable {ι : Type*} [Fintype ι]

/-- Pointwise score function `y ↦ ⟪v, y - μ⟫_ℝ` for the isotropic multivariate Gaussian location
family at mean `μ` along direction `v`. -/
@[expose] noncomputable def gaussianLocationScoreFun (μ v y : EuclideanSpace ℝ ι) : ℝ :=
  ⟪v, y - μ⟫_ℝ

/-- Definitional unfolding of `gaussianLocationScoreFun`. -/
lemma gaussianLocationScoreFun_def (μ v : EuclideanSpace ℝ ι) :
    gaussianLocationScoreFun μ v = fun y ↦ ⟪v, y - μ⟫_ℝ := rfl

/-- Evaluation of `gaussianLocationScoreFun` at `y`. -/
@[grind =]
theorem gaussianLocationScoreFun_apply (μ v y : EuclideanSpace ℝ ι) :
    gaussianLocationScoreFun μ v y = ⟪v, y - μ⟫_ℝ := rfl

/-- Continuity of `y ↦ gaussianLocationScoreFun μ v y`. -/
@[fun_prop]
theorem continuous_gaussianLocationScoreFun (μ v : EuclideanSpace ℝ ι) :
    Continuous (gaussianLocationScoreFun μ v) := by
  rw [gaussianLocationScoreFun_def]
  exact continuous_const.inner (continuous_id.sub continuous_const)

/-- Measurability of `y ↦ gaussianLocationScoreFun μ v y`. -/
@[fun_prop]
theorem measurable_gaussianLocationScoreFun (μ v : EuclideanSpace ℝ ι) :
    Measurable (gaussianLocationScoreFun μ v) :=
  (continuous_gaussianLocationScoreFun μ v).measurable

end ScoreFunction

section ScoreOperator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Square-integrability of `gaussianLocationScoreFun μ v` under `multivariateGaussian μ 1`. -/
theorem memLp_gaussianLocationScoreFun (μ v : EuclideanSpace ℝ ι) :
    MemLp (gaussianLocationScoreFun μ v) 2 (multivariateGaussian μ 1) :=
  ((IsGaussian.memLp_two_id (μ := multivariateGaussian μ 1)).sub (memLp_const μ)).const_inner v

private lemma integral_mul_gaussianLocationScoreFun (μ v w : EuclideanSpace ℝ ι) :
    ∫ y, gaussianLocationScoreFun μ v y * gaussianLocationScoreFun μ w y
        ∂(multivariateGaussian μ 1) =
      ⟪v, w⟫_ℝ := by
  have hcb := covarianceBilin_apply (μ := multivariateGaussian μ 1) IsGaussian.memLp_two_id v w
  simp only [id_eq, integral_id_multivariateGaussian] at hcb
  simp_rw [gaussianLocationScoreFun_apply]
  rw [← hcb, covarianceBilin_multivariateGaussian Matrix.PosDef.one.posSemidef,
    Matrix.one_mulVec, EuclideanSpace.inner_eq_star_dotProduct]
  simp [star_trivial, dotProduct_comm]

private lemma norm_toLp_gaussianLocationScoreFun (μ v : EuclideanSpace ℝ ι) :
    ‖(memLp_gaussianLocationScoreFun μ v).toLp (gaussianLocationScoreFun μ v)‖ = ‖v‖ := by
  have hsq :
      ‖(memLp_gaussianLocationScoreFun μ v).toLp (gaussianLocationScoreFun μ v)‖ ^ 2 =
        ‖v‖ ^ 2 := by
    rw [(memLp_gaussianLocationScoreFun μ v).norm_toLp_sq]
    simp_rw [Real.norm_eq_abs, sq_abs, sq]
    rw [integral_mul_gaussianLocationScoreFun, real_inner_self_eq_norm_sq, ← sq]
  nlinarith [norm_nonneg ((memLp_gaussianLocationScoreFun μ v).toLp (gaussianLocationScoreFun μ v)),
    norm_nonneg v]

/-- Continuous linear score operator `v ↦ (y ↦ ⟪v, y - μ⟫_ℝ)` in
`EuclideanSpace ℝ ι →L[ℝ] Lp ℝ 2 (multivariateGaussian μ 1)`. -/
@[expose] noncomputable def gaussianLocationScoreOp (μ : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι →L[ℝ] Lp ℝ 2 (multivariateGaussian μ 1) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ (memLp_gaussianLocationScoreFun μ v).toLp (gaussianLocationScoreFun μ v)
      map_add' := fun v₁ v₂ ↦ by
        refine Lp.ext ?_
        filter_upwards [(memLp_gaussianLocationScoreFun μ (v₁ + v₂)).coeFn_toLp,
          Lp.coeFn_add ((memLp_gaussianLocationScoreFun μ v₁).toLp (gaussianLocationScoreFun μ v₁))
            ((memLp_gaussianLocationScoreFun μ v₂).toLp (gaussianLocationScoreFun μ v₂)),
          (memLp_gaussianLocationScoreFun μ v₁).coeFn_toLp,
          (memLp_gaussianLocationScoreFun μ v₂).coeFn_toLp] with y hsum hadd h1 h2
        rw [hsum, hadd, Pi.add_apply, h1, h2]
        simp [gaussianLocationScoreFun_apply, inner_add_left]
      map_smul' := fun c v ↦ by
        refine Lp.ext ?_
        filter_upwards [(memLp_gaussianLocationScoreFun μ (c • v)).coeFn_toLp,
          Lp.coeFn_smul c
            ((memLp_gaussianLocationScoreFun μ v).toLp (gaussianLocationScoreFun μ v)),
          (memLp_gaussianLocationScoreFun μ v).coeFn_toLp] with y hsm hcoe h1
        simp only [RingHom.id_apply]
        rw [hsm, hcoe, Pi.smul_apply, smul_eq_mul, h1]
        simp [gaussianLocationScoreFun_apply, real_inner_smul_left] }
    1
    fun v ↦ by
      rw [one_mul]
      exact (norm_toLp_gaussianLocationScoreFun μ v).le

/-- Definitional evaluation of `gaussianLocationScoreOp μ` as an `Lp` class. -/
lemma gaussianLocationScoreOp_def (μ v : EuclideanSpace ℝ ι) :
    gaussianLocationScoreOp μ v =
      (memLp_gaussianLocationScoreFun μ v).toLp (gaussianLocationScoreFun μ v) := rfl

/-- Almost-everywhere pointwise formula for `gaussianLocationScoreOp μ v`. -/
theorem gaussianLocationScoreOp_ae_eq (μ v : EuclideanSpace ℝ ι) :
    (gaussianLocationScoreOp μ v : EuclideanSpace ℝ ι → ℝ) =ᵐ[multivariateGaussian μ 1]
      gaussianLocationScoreFun μ v :=
  (memLp_gaussianLocationScoreFun μ v).coeFn_toLp

/-- Isometry of `gaussianLocationScoreOp μ` in the `L²` inner product. -/
@[simp, grind =]
theorem inner_gaussianLocationScoreOp (μ v w : EuclideanSpace ℝ ι) :
    ⟪gaussianLocationScoreOp μ v, gaussianLocationScoreOp μ w⟫_ℝ = ⟪v, w⟫_ℝ := by
  rw [L2.inner_def]
  have hae : (fun y ↦ ⟪(gaussianLocationScoreOp μ v) y, (gaussianLocationScoreOp μ w) y⟫_ℝ) =ᵐ[
      multivariateGaussian μ 1]
      fun y ↦ gaussianLocationScoreFun μ v y * gaussianLocationScoreFun μ w y := by
    filter_upwards [gaussianLocationScoreOp_ae_eq μ v,
      gaussianLocationScoreOp_ae_eq μ w] with y hv hw
    rw [hv, hw, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [integral_congr_ae hae, integral_mul_gaussianLocationScoreFun]

/-- Norm preservation `‖gaussianLocationScoreOp μ v‖ = ‖v‖`. -/
@[simp, grind =]
theorem norm_gaussianLocationScoreOp (μ v : EuclideanSpace ℝ ι) :
    ‖gaussianLocationScoreOp μ v‖ = ‖v‖ :=
  norm_toLp_gaussianLocationScoreFun μ v

/-- Coordinate-space companion score operator `(ι → ℝ) →L[ℝ] Lp ℝ 2 (multivariateGaussian μ 1)`,
obtained by precomposing `gaussianLocationScoreOp μ` with `(EuclideanSpace.equiv ι ℝ).symm`. -/
@[expose] noncomputable def gaussianLocationCoordScoreOp (μ : EuclideanSpace ℝ ι) :
    (ι → ℝ) →L[ℝ] Lp ℝ 2 (multivariateGaussian μ 1) :=
  (gaussianLocationScoreOp μ).comp (EuclideanSpace.equiv ι ℝ).symm.toContinuousLinearMap

/-- Definitional unfolding of `gaussianLocationCoordScoreOp`. -/
lemma gaussianLocationCoordScoreOp_def (μ : EuclideanSpace ℝ ι) :
    gaussianLocationCoordScoreOp μ =
      (gaussianLocationScoreOp μ).comp (EuclideanSpace.equiv ι ℝ).symm.toContinuousLinearMap :=
  rfl

/-- Evaluation of `gaussianLocationCoordScoreOp μ` on a coordinate vector `v : ι → ℝ`. -/
@[simp, grind =]
theorem gaussianLocationCoordScoreOp_apply (μ : EuclideanSpace ℝ ι) (v : ι → ℝ) :
    gaussianLocationCoordScoreOp μ v =
      gaussianLocationScoreOp μ ((EuclideanSpace.equiv ι ℝ).symm v) := rfl

/-- Almost-everywhere pointwise formula for `gaussianLocationCoordScoreOp μ v`. -/
theorem gaussianLocationCoordScoreOp_ae_eq (μ : EuclideanSpace ℝ ι) (v : ι → ℝ) :
    (gaussianLocationCoordScoreOp μ v : EuclideanSpace ℝ ι → ℝ) =ᵐ[multivariateGaussian μ 1]
      gaussianLocationScoreFun μ ((EuclideanSpace.equiv ι ℝ).symm v) := by
  rw [gaussianLocationCoordScoreOp_apply]
  exact gaussianLocationScoreOp_ae_eq μ ((EuclideanSpace.equiv ι ℝ).symm v)

end ScoreOperator

/-! ### Quadratic-Mean Differentiability and Fisher Information -/

section QuadraticMeanScore

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma volume_ac_multivariateGaussian_one (μ : EuclideanSpace ℝ ι) :
    (volume : Measure (EuclideanSpace ℝ ι)) ≪ multivariateGaussian μ 1 := by
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity Matrix.PosDef.one μ,
    TauCeti.Probability.multivariateGaussianPDF_def]
  exact absolutelyContinuous_withDensity_ofReal
    (TauCeti.Probability.measurable_multivariateGaussianPDFReal μ 1).aemeasurable
    (ae_of_all _ (TauCeti.Probability.multivariateGaussianPDFReal_pos
      Matrix.PosDef.one.det_pos μ))

private lemma multivariateGaussianPDFReal_one_apply (η y : EuclideanSpace ℝ ι) :
    TauCeti.Probability.multivariateGaussianPDFReal η 1 y =
      (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * Real.exp (-‖y - η‖ ^ 2 / 2) := by
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
  simp [Matrix.toLpLin_one]

private lemma abs_exp_sub_one_sub_le (z : ℝ) :
    |Real.exp z - 1 - z| ≤ z ^ 2 * Real.exp |z| := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (z : ℂ) 2
  have hsum : ∑ m ∈ Finset.range 2, (z : ℂ) ^ m / m.factorial = 1 + (z : ℂ) := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum, ← sub_sub] at h
  have hlhs : ‖Complex.exp (z : ℂ) - 1 - (z : ℂ)‖ = |Real.exp z - 1 - z| := by
    have heq : Complex.exp (z : ℂ) - 1 - (z : ℂ) = ((Real.exp z - 1 - z : ℝ) : ℂ) := by
      push_cast
      simp
    rw [heq, Complex.norm_real, Real.norm_eq_abs]
  simpa [hlhs, Complex.norm_real, Real.norm_eq_abs] using h

private lemma integrable_dom_gaussianLocation (μ v : EuclideanSpace ℝ ι) :
    Integrable (fun y : EuclideanSpace ℝ ι ↦
        3 * TauCeti.Probability.multivariateGaussianPDFReal μ 1 y *
          (|⟪v, y - μ⟫_ℝ| + ‖v‖ ^ 2 + 1) ^ 4 * Real.exp (|⟪v, y - μ⟫_ℝ| + ‖v‖ ^ 2))
      volume := by
  have hexp_dom : ∀ t : ℝ, Integrable (fun y ↦ Real.exp (t * ⟪v, y⟫_ℝ))
      (multivariateGaussian μ 1) := by
    intro t
    have ht : t ∈ integrableExpSet (fun y ↦ ⟪v, y⟫_ℝ) (multivariateGaussian μ 1) := by
      rw [TauCeti.Probability.integrableExpSet_inner_multivariateGaussian]
      exact Set.mem_univ t
    exact ht
  have hpos_int : Integrable (fun y ↦ Real.exp (2 * ⟪v, y - μ⟫_ℝ)) (multivariateGaussian μ 1) := by
    have hfun : (fun y : EuclideanSpace ℝ ι ↦ Real.exp (2 * ⟪v, y - μ⟫_ℝ)) =
        fun y ↦ Real.exp (-2 * ⟪v, μ⟫_ℝ) * Real.exp (2 * ⟪v, y⟫_ℝ) := by
      ext y
      rw [← Real.exp_add, inner_sub_right]
      ring_nf
    rw [hfun]
    exact (hexp_dom 2).const_mul _
  have hneg_int : Integrable (fun y ↦ Real.exp (-2 * ⟪v, y - μ⟫_ℝ)) (multivariateGaussian μ 1) := by
    have hfun : (fun y : EuclideanSpace ℝ ι ↦ Real.exp (-2 * ⟪v, y - μ⟫_ℝ)) =
        fun y ↦ Real.exp (2 * ⟪v, μ⟫_ℝ) * Real.exp (-2 * ⟪v, y⟫_ℝ) := by
      ext y
      rw [← Real.exp_add, inner_sub_right]
      ring_nf
    rw [hfun]
    exact (hexp_dom (-2)).const_mul _
  have hmaj : Integrable
      (fun y ↦ 24 * Real.exp (2 * ‖v‖ ^ 2 + 1) *
        (Real.exp (2 * ⟪v, y - μ⟫_ℝ) + Real.exp (-2 * ⟪v, y - μ⟫_ℝ)))
      (multivariateGaussian μ 1) :=
    (hpos_int.add hneg_int).const_mul _
  have hg_int : Integrable
      (fun y : EuclideanSpace ℝ ι ↦
        (|⟪v, y - μ⟫_ℝ| + ‖v‖ ^ 2 + 1) ^ 4 * Real.exp (|⟪v, y - μ⟫_ℝ| + ‖v‖ ^ 2))
      (multivariateGaussian μ 1) := by
    refine hmaj.mono' (by fun_prop) (ae_of_all _ fun y ↦ ?_)
    set r : ℝ := |⟪v, y - μ⟫_ℝ| + ‖v‖ ^ 2 + 1
    have hr_nn : 0 ≤ r := by dsimp [r]; positivity
    have hr4 : r ^ 4 ≤ 24 * Real.exp r := by
      have hsum := Real.sum_le_exp_of_nonneg hr_nn 5
      have hterm : r ^ 4 / (Nat.factorial 4 : ℝ) ≤
          ∑ i ∈ Finset.range 5, r ^ i / ((i : ℕ).factorial : ℝ) :=
        Finset.single_le_sum (f := fun i : ℕ ↦ r ^ i / (i.factorial : ℝ))
          (fun i _ ↦ by positivity) (Finset.mem_range.mpr (by decide : 4 < 5))
      have h24 : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
      rw [h24] at hterm
      linarith [hterm.trans hsum]
    have hexp_abs : Real.exp (2 * |⟪v, y - μ⟫_ℝ|) ≤
        Real.exp (2 * ⟪v, y - μ⟫_ℝ) + Real.exp (-2 * ⟪v, y - μ⟫_ℝ) := by
      rcases abs_choice ⟪v, y - μ⟫_ℝ with h | h
      · rw [h]
        exact le_add_of_nonneg_right (Real.exp_pos _).le
      · rw [h, show 2 * -⟪v, y - μ⟫_ℝ = -2 * ⟪v, y - μ⟫_ℝ by ring]
        exact le_add_of_nonneg_left (Real.exp_pos _).le
    rw [Real.norm_of_nonneg (by positivity)]
    calc r ^ 4 * Real.exp (|⟪v, y - μ⟫_ℝ| + ‖v‖ ^ 2)
        ≤ (24 * Real.exp r) * Real.exp (|⟪v, y - μ⟫_ℝ| + ‖v‖ ^ 2) := by
          gcongr
      _ = 24 * Real.exp (2 * ‖v‖ ^ 2 + 1) * Real.exp (2 * |⟪v, y - μ⟫_ℝ|) := by
          dsimp [r]
          rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
          ring_nf
      _ ≤ 24 * Real.exp (2 * ‖v‖ ^ 2 + 1) *
            (Real.exp (2 * ⟪v, y - μ⟫_ℝ) + Real.exp (-2 * ⟪v, y - μ⟫_ℝ)) := by
          gcongr
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity Matrix.PosDef.one μ,
    integrable_withDensity_iff (TauCeti.Probability.measurable_multivariateGaussianPDF μ 1)
      (ae_of_all _ fun y ↦ TauCeti.Probability.multivariateGaussianPDF_lt_top μ 1 y)] at hg_int
  have hpdf_int : Integrable
      (fun y : EuclideanSpace ℝ ι ↦ TauCeti.Probability.multivariateGaussianPDFReal μ 1 y *
        ((|⟪v, y - μ⟫_ℝ| + ‖v‖ ^ 2 + 1) ^ 4 * Real.exp (|⟪v, y - μ⟫_ℝ| + ‖v‖ ^ 2)))
      volume := by
    refine hg_int.congr (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [TauCeti.Probability.toReal_multivariateGaussianPDF, mul_comm]
  exact (hpdf_int.const_mul 3).congr (ae_of_all _ fun y ↦ by dsimp only; ring)

private lemma dqmRemainderSq_multivariateGaussian_one (μ v : EuclideanSpace ℝ ι) (t : ℝ) :
    t⁻¹ ^ 2 * MeasureTheory.dqmRemainderSq
        (multivariateGaussian μ 1) (multivariateGaussian (μ + t • v) 1) t
        (gaussianLocationScoreOp μ v) =
      ∫ y, TauCeti.Probability.multivariateGaussianPDFReal μ 1 y *
        (t⁻¹ * (Real.exp ((t * ⟪v, y - μ⟫_ℝ - t ^ 2 * ‖v‖ ^ 2 / 2) / 2) - 1 -
          t * ⟪v, y - μ⟫_ℝ / 2)) ^ 2 ∂volume := by
  let a : EuclideanSpace ℝ ι → ℝ := fun y ↦ ⟪v, y - μ⟫_ℝ
  let b : ℝ := ‖v‖ ^ 2
  let p : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ :=
    fun η y ↦ TauCeti.Probability.multivariateGaussianPDFReal η 1 y
  have hac0 : multivariateGaussian μ 1 ≪ volume := by
    rw [TauCeti.Probability.multivariateGaussian_eq_withDensity Matrix.PosDef.one μ]
    exact withDensity_absolutelyContinuous _ _
  have hact : multivariateGaussian (μ + t • v) 1 ≪ volume := by
    rw [TauCeti.Probability.multivariateGaussian_eq_withDensity Matrix.PosDef.one (μ + t • v)]
    exact withDensity_absolutelyContinuous _ _
  rw [MeasureTheory.dqmRemainderSq_eq_integral_of_ac hac0 hact, ← integral_const_mul]
  refine integral_congr_ae ?_
  have huae : (gaussianLocationScoreOp μ v : EuclideanSpace ℝ ι → ℝ) =ᵐ[volume]
      gaussianLocationScoreFun μ v :=
    (volume_ac_multivariateGaussian_one μ).ae_le (gaussianLocationScoreOp_ae_eq μ v)
  filter_upwards [TauCeti.Probability.rnDeriv_multivariateGaussian Matrix.PosDef.one μ,
    TauCeti.Probability.rnDeriv_multivariateGaussian Matrix.PosDef.one (μ + t • v),
    huae] with y hμ ht hu
  rw [hμ, ht, TauCeti.Probability.toReal_multivariateGaussianPDF,
    TauCeti.Probability.toReal_multivariateGaussianPDF, hu, gaussianLocationScoreFun_apply]
  have hpμ_nn : 0 ≤ p μ y :=
    TauCeti.Probability.multivariateGaussianPDFReal_nonneg μ 1 y
  have hnorm : ‖y - (μ + t • v)‖ ^ 2 = ‖y - μ‖ ^ 2 - 2 * t * a y + t ^ 2 * b := by
    have hsub : y - (μ + t • v) = (y - μ) - t • v := by abel
    rw [hsub, norm_sub_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inner_smul_right]
    dsimp [a, b]
    rw [real_inner_comm (y - μ) v]
    ring
  have hp_ratio : p (μ + t • v) y = p μ y * Real.exp (t * a y - t ^ 2 * b / 2) := by
    dsimp [p]
    rw [multivariateGaussianPDFReal_one_apply, multivariateGaussianPDFReal_one_apply, hnorm]
    have hexp_eq : -(‖y - μ‖ ^ 2 - 2 * t * a y + t ^ 2 * b) / 2 =
        -‖y - μ‖ ^ 2 / 2 + (t * a y - t ^ 2 * b / 2) := by ring
    rw [hexp_eq, Real.exp_add]
    ring
  have hsqrt_ratio : √(p (μ + t • v) y) =
      √(p μ y) * Real.exp ((t * a y - t ^ 2 * b / 2) / 2) := by
    rw [hp_ratio, Real.sqrt_mul hpμ_nn]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.exp_mul]
    congr 1
    ring
  have hfac : √(p (μ + t • v) y) - √(p μ y) - (t / 2) * a y * √(p μ y) =
      √(p μ y) * (Real.exp ((t * a y - t ^ 2 * b / 2) / 2) - 1 - t * a y / 2) := by
    rw [hsqrt_ratio]
    ring
  change t⁻¹ ^ 2 *
      (√(p (μ + t • v) y) - √(p μ y) - (t / 2) * a y * √(p μ y)) ^ 2 =
    p μ y * (t⁻¹ * (Real.exp ((t * a y - t ^ 2 * b / 2) / 2) - 1 - t * a y / 2)) ^ 2
  rw [hfac, mul_pow, Real.sq_sqrt hpμ_nn]
  ring

private lemma sq_gaussianLocation_ratio_le {a b t : ℝ} (ht0 : t ≠ 0) (ht1 : |t| ≤ 1)
    (hb : 0 ≤ b) :
    (t⁻¹ * (Real.exp ((t * a - t ^ 2 * b / 2) / 2) - 1 - t * a / 2)) ^ 2 ≤
      3 * (|a| + b + 1) ^ 4 * Real.exp (|a| + b) := by
  set z : ℝ := (t * a - t ^ 2 * b / 2) / 2
  have hsplit : Real.exp z - 1 - t * a / 2 = (Real.exp z - 1 - z) - t ^ 2 * b / 4 := by
    dsimp [z]; ring
  have hsq_le : (t⁻¹ * (Real.exp z - 1 - t * a / 2)) ^ 2 ≤
      2 * (t⁻¹ * (Real.exp z - 1 - z)) ^ 2 + 2 * (t * b / 4) ^ 2 := by
    have hid : t⁻¹ * (Real.exp z - 1 - t * a / 2) =
        t⁻¹ * (Real.exp z - 1 - z) - t * b / 4 := by
      rw [hsplit]; field_simp [ht0]
    rw [hid]
    nlinarith [sq_nonneg (t⁻¹ * (Real.exp z - 1 - z) + t * b / 4)]
  have ht2 : t ^ 2 ≤ 1 := by nlinarith [sq_abs t, abs_nonneg t]
  have hz_abs : 2 * |z| ≤ |a| + b := by
    have h2z : 2 * |z| = |t * a - t ^ 2 * b / 2| := by
      dsimp [z]
      rw [← abs_of_pos (by positivity : (0 : ℝ) < 2), ← abs_mul]
      congr 1; ring
    rw [h2z]
    have htb : |t ^ 2 * b / 2| ≤ b := by
      rw [abs_of_nonneg (by positivity : 0 ≤ t ^ 2 * b / 2)]
      nlinarith
    calc |t * a - t ^ 2 * b / 2|
        ≤ |t * a| + |t ^ 2 * b / 2| := abs_sub _ _
      _ = |t| * |a| + |t ^ 2 * b / 2| := by rw [abs_mul]
      _ ≤ 1 * |a| + b := add_le_add (mul_le_mul_of_nonneg_right ht1 (abs_nonneg _)) htb
      _ = |a| + b := by ring
  have hz_val : z = t * (a / 2 - t * b / 4) := by dsimp [z]; ring
  have hq_le : |a / 2 - t * b / 4| ≤ |a| + b := by
    have htb : |t * b / 4| ≤ b := by
      rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4), abs_of_nonneg hb]
      nlinarith
    have ha2 : |a / 2| ≤ |a| := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2)]
      linarith [abs_nonneg a]
    exact (abs_sub _ _).trans (add_le_add ha2 htb)
  have hterm1 : (t⁻¹ * (Real.exp z - 1 - z)) ^ 2 ≤
      (|a| + b + 1) ^ 4 * Real.exp (|a| + b) := by
    have hexp_b := abs_exp_sub_one_sub_le z
    have hmul_b : |t⁻¹ * (Real.exp z - 1 - z)| ≤
        |t| * (a / 2 - t * b / 4) ^ 2 * Real.exp |z| := by
      rw [abs_mul, abs_inv]
      calc |t|⁻¹ * |Real.exp z - 1 - z|
          ≤ |t|⁻¹ * (z ^ 2 * Real.exp |z|) := by gcongr
        _ = |t| * (a / 2 - t * b / 4) ^ 2 * Real.exp |z| := by
            rw [hz_val, mul_pow]
            field_simp [abs_ne_zero.mpr ht0]
            rw [sq_abs]
    have hsq1 : (t⁻¹ * (Real.exp z - 1 - z)) ^ 2 ≤
        (|t| * (a / 2 - t * b / 4) ^ 2 * Real.exp |z|) ^ 2 := by
      rw [← sq_abs (t⁻¹ * (Real.exp z - 1 - z))]
      exact pow_le_pow_left₀ (abs_nonneg _) hmul_b 2
    have hsq2 : (|t| * (a / 2 - t * b / 4) ^ 2 * Real.exp |z|) ^ 2 =
        t ^ 2 * (a / 2 - t * b / 4) ^ 4 * Real.exp (2 * |z|) := by
      rw [mul_pow, mul_pow, sq_abs, ← pow_mul, ← Real.exp_natCast_mul]
      ring_nf
    have hpow4 : (a / 2 - t * b / 4) ^ 4 ≤ (|a| + b + 1) ^ 4 := by
      rw [← (by decide : Even 4).pow_abs (a / 2 - t * b / 4)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hq_le.trans (by linarith)) 4
    have hexp_le : Real.exp (2 * |z|) ≤ Real.exp (|a| + b) := Real.exp_le_exp.mpr hz_abs
    calc (t⁻¹ * (Real.exp z - 1 - z)) ^ 2
        ≤ t ^ 2 * (a / 2 - t * b / 4) ^ 4 * Real.exp (2 * |z|) := hsq2 ▸ hsq1
      _ ≤ 1 * (|a| + b + 1) ^ 4 * Real.exp (|a| + b) := by gcongr
      _ = (|a| + b + 1) ^ 4 * Real.exp (|a| + b) := by rw [one_mul]
  have hterm2 : 2 * (t * b / 4) ^ 2 ≤ (|a| + b + 1) ^ 4 * Real.exp (|a| + b) := by
    have hb2 : 2 * (t * b / 4) ^ 2 ≤ b ^ 2 := by
      rw [show 2 * (t * b / 4) ^ 2 = (t ^ 2 / 8) * b ^ 2 by ring]
      nlinarith [sq_nonneg b]
    have hb4 : b ^ 2 ≤ (|a| + b + 1) ^ 4 := by
      have h1 : b ≤ |a| + b + 1 := by linarith [abs_nonneg a]
      have h1b : (1 : ℝ) ≤ |a| + b + 1 := by linarith [abs_nonneg a]
      have h2 : (1 : ℝ) ≤ (|a| + b + 1) ^ 2 := by nlinarith
      calc b ^ 2 ≤ (|a| + b + 1) ^ 2 := pow_le_pow_left₀ hb h1 2
        _ = (|a| + b + 1) ^ 2 * 1 := (mul_one _).symm
        _ ≤ (|a| + b + 1) ^ 2 * (|a| + b + 1) ^ 2 := by gcongr
        _ = (|a| + b + 1) ^ 4 := by ring
    have hexp1 : 1 ≤ Real.exp (|a| + b) := Real.one_le_exp (by positivity)
    calc 2 * (t * b / 4) ^ 2 ≤ b ^ 2 := hb2
      _ ≤ (|a| + b + 1) ^ 4 := hb4
      _ = (|a| + b + 1) ^ 4 * 1 := (mul_one _).symm
      _ ≤ (|a| + b + 1) ^ 4 * Real.exp (|a| + b) := by gcongr
  nlinarith

private lemma tendsto_sq_gaussianLocation_ratio (a b : ℝ) :
    Tendsto (fun t : ℝ ↦
        (t⁻¹ * (Real.exp ((t * a - t ^ 2 * b / 2) / 2) - 1 - t * a / 2)) ^ 2)
      (𝓝[≠] 0) (𝓝 0) := by
  have hid : Tendsto (fun t : ℝ ↦ t) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hterm1 : Tendsto (fun t : ℝ ↦
      t⁻¹ * (Real.exp ((t * a - t ^ 2 * b / 2) / 2) - 1 - (t * a - t ^ 2 * b / 2) / 2))
      (𝓝[≠] 0) (𝓝 0) := by
    have hdom_lim : Tendsto (fun t : ℝ ↦
        |t| * (a / 2 - t * b / 4) ^ 2 * Real.exp |(t * a - t ^ 2 * b / 2) / 2|)
        (𝓝[≠] 0) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ ↦
          |t| * (a / 2 - t * b / 4) ^ 2 * Real.exp |(t * a - t ^ 2 * b / 2) / 2|) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hdom_lim (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : t ≠ 0 := ht
    set z : ℝ := (t * a - t ^ 2 * b / 2) / 2
    rw [Real.norm_eq_abs, abs_mul, abs_inv]
    calc |t|⁻¹ * |Real.exp z - 1 - z|
        ≤ |t|⁻¹ * (z ^ 2 * Real.exp |z|) := by gcongr; exact abs_exp_sub_one_sub_le z
      _ = |t| * (a / 2 - t * b / 4) ^ 2 * Real.exp |z| := by
          rw [show z = t * (a / 2 - t * b / 4) by dsimp [z]; ring, mul_pow]
          field_simp [abs_ne_zero.mpr ht0]
          rw [sq_abs]
  have hterm2 : Tendsto (fun t : ℝ ↦ t * b / 4) (𝓝[≠] 0) (𝓝 0) := by
    simpa using ((hid.mul_const b).div_const 4)
  have hsub : Tendsto (fun t : ℝ ↦
      t⁻¹ * (Real.exp ((t * a - t ^ 2 * b / 2) / 2) - 1 - (t * a - t ^ 2 * b / 2) / 2) -
        t * b / 4) (𝓝[≠] 0) (𝓝 0) := by
    simpa using hterm1.sub hterm2
  have hdiff : Tendsto (fun t : ℝ ↦
      t⁻¹ * (Real.exp ((t * a - t ^ 2 * b / 2) / 2) - 1 - t * a / 2))
      (𝓝[≠] 0) (𝓝 0) := by
    refine hsub.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : t ≠ 0 := ht
    field_simp [ht0]; ring
  simpa using hdiff.pow 2

/-- Directional differentiability in quadratic mean of the isotropic multivariate Gaussian location
family `η ↦ multivariateGaussian η 1` at `μ` along direction `v`, with score
`gaussianLocationScoreOp μ v`. -/
theorem hasDirectionalScoreAt_multivariateGaussian_one (μ v : EuclideanSpace ℝ ι) :
    InformationTheory.HasDirectionalScoreAt
      (fun η : EuclideanSpace ℝ ι ↦ multivariateGaussian η 1) μ v
      (gaussianLocationScoreOp μ v) := by
  rw [InformationTheory.hasDirectionalScoreAt_iff]
  refine ⟨inferInstance, Eventually.of_forall fun _ ↦ inferInstance, ?_⟩
  let a : EuclideanSpace ℝ ι → ℝ := fun y ↦ ⟪v, y - μ⟫_ℝ
  let b : ℝ := ‖v‖ ^ 2
  let p : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ :=
    fun η y ↦ TauCeti.Probability.multivariateGaussianPDFReal η 1 y
  let F : ℝ → EuclideanSpace ℝ ι → ℝ := fun t y ↦
    p μ y * (t⁻¹ * (Real.exp ((t * a y - t ^ 2 * b / 2) / 2) - 1 - t * a y / 2)) ^ 2
  have hlim_int : Tendsto (fun t : ℝ ↦ ∫ y, F t y ∂volume) (𝓝[≠] 0) (𝓝 0) := by
    have hzero : ∫ _ : EuclideanSpace ℝ ι, (0 : ℝ) ∂volume = 0 := integral_zero _ _
    rw [show (𝓝 (0 : ℝ)) = 𝓝 (∫ _ : EuclideanSpace ℝ ι, (0 : ℝ) ∂volume) from
      congrArg 𝓝 hzero.symm]
    refine tendsto_integral_filter_of_dominated_convergence
      (F := F) (f := fun _ ↦ (0 : ℝ)) (l := 𝓝[≠] (0 : ℝ))
      (fun y ↦ 3 * p μ y * (|a y| + b + 1) ^ 4 * Real.exp (|a y| + b))
      (Eventually.of_forall fun t ↦ ?_) ?_ (integrable_dom_gaussianLocation μ v)
      (ae_of_all _ fun y ↦ ?_)
    · have hcont : Continuous (F t) := by
        dsimp [F, p]
        rw [funext (multivariateGaussianPDFReal_one_apply μ)]
        fun_prop
      exact hcont.aestronglyMeasurable
    · filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one),
        self_mem_nhdsWithin] with t ht_ball ht_ne
      have ht1 : |t| ≤ 1 := by
        have hlt : |t| < 1 := by simpa [Real.dist_eq] using ht_ball
        exact hlt.le
      refine ae_of_all _ fun y ↦ ?_
      have hpμ_nn : 0 ≤ p μ y :=
        TauCeti.Probability.multivariateGaussianPDFReal_nonneg μ 1 y
      rw [Real.norm_of_nonneg (mul_nonneg hpμ_nn (sq_nonneg _))]
      have hle := mul_le_mul_of_nonneg_left
        (sq_gaussianLocation_ratio_le (a := a y) (b := b) ht_ne ht1 (sq_nonneg _)) hpμ_nn
      exact hle.trans_eq (by ring)
    · simpa [F] using (tendsto_sq_gaussianLocation_ratio (a y) b).const_mul (p μ y)
  refine hlim_int.congr' (Eventually.of_forall fun t ↦ ?_)
  exact (dqmRemainderSq_multivariateGaussian_one μ v t).symm

/-- **Quadratic-mean differentiability of the isotropic multivariate Gaussian location family**:
`η ↦ multivariateGaussian η 1` admits continuous linear score operator `gaussianLocationScoreOp μ`
at every mean `μ : EuclideanSpace ℝ ι`. -/
theorem hasLinearScoreOpAt_multivariateGaussian_one (μ : EuclideanSpace ℝ ι) :
    InformationTheory.HasLinearScoreOpAt
      (fun η : EuclideanSpace ℝ ι ↦ multivariateGaussian η 1) μ (gaussianLocationScoreOp μ) :=
  InformationTheory.hasLinearScoreOpAt_iff.mpr fun v ↦
    hasDirectionalScoreAt_multivariateGaussian_one μ v

/-- **Coordinate quadratic-mean differentiability**: along
`η : ι → ℝ ↦ multivariateGaussian ((EuclideanSpace.equiv ι ℝ).symm η) 1`, the family admits
coordinate linear score operator `gaussianLocationCoordScoreOp μ` at
`EuclideanSpace.equiv ι ℝ μ`. -/
theorem hasLinearScoreOpAt_multivariateGaussian_one_coord (μ : EuclideanSpace ℝ ι) :
    InformationTheory.HasLinearScoreOpAt
      (fun η : ι → ℝ ↦ multivariateGaussian ((EuclideanSpace.equiv ι ℝ).symm η) 1)
      (EuclideanSpace.equiv ι ℝ μ) (gaussianLocationCoordScoreOp μ) :=
  (hasLinearScoreOpAt_multivariateGaussian_one μ).comp_continuousLinearMap
    (A := (EuclideanSpace.equiv ι ℝ).symm.toContinuousLinearMap)

/-- The Fisher information matrix of the coordinate Gaussian location model equals the identity
matrix `1 : Matrix ι ι ℝ`. -/
@[simp]
theorem fisherMatrix_gaussianLocationCoordScoreOp (μ : EuclideanSpace ℝ ι) :
    InformationTheory.fisherMatrix (gaussianLocationCoordScoreOp μ) = 1 := by
  ext i j
  rw [InformationTheory.fisherMatrix_apply, gaussianLocationCoordScoreOp_apply,
    gaussianLocationCoordScoreOp_apply, inner_gaussianLocationScoreOp,
    EuclideanSpace.inner_eq_star_dotProduct]
  simp [star_trivial, Matrix.one_apply, dotProduct, Pi.single_apply]

/-- The Hilbert-space Fisher information operator of `gaussianLocationScoreOp μ` equals the
identity operator on `EuclideanSpace ℝ ι`. -/
@[simp]
theorem fisherOperator_gaussianLocationScoreOp (μ : EuclideanSpace ℝ ι) :
    InformationTheory.fisherOperator (gaussianLocationScoreOp μ) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι) := by
  refine ContinuousLinearMap.ext fun v ↦ ext_inner_right ℝ fun w ↦ ?_
  rw [InformationTheory.inner_fisherOperator_left, InformationTheory.fisherBilin_apply,
    inner_gaussianLocationScoreOp, ContinuousLinearMap.id_apply]

end QuadraticMeanScore

/-! ### One-Dimensional and Directional Specializations -/

section OneDimensionalAndDirectional

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Parametric quadratic-mean score along any affine ray `η ↦ multivariateGaussian (μ + η • w) 1`
in `EuclideanSpace ℝ ι`. -/
theorem hasScoreAt_multivariateGaussian_one_add_smul (μ w : EuclideanSpace ℝ ι) (θ : ℝ) :
    InformationTheory.HasScoreAt (fun η : ℝ ↦ multivariateGaussian (μ + η • w) 1) θ
      (gaussianLocationScoreOp (μ + θ • w) w) := by
  have hd := hasDirectionalScoreAt_multivariateGaussian_one (μ + θ • w) w
  rw [InformationTheory.hasDirectionalScoreAt_iff] at hd
  rw [InformationTheory.hasScoreAt_iff]
  have hpath : ∀ t : ℝ, μ + (θ + t) • w = (μ + θ • w) + t • w := fun t ↦ by
    rw [add_smul, add_assoc]
  simpa only [hpath] using hd

/-- Parametric quadratic-mean score along any ray `η ↦ multivariateGaussian (η • w) 1` in
`EuclideanSpace ℝ ι`. -/
theorem hasScoreAt_multivariateGaussian_one_smul (w : EuclideanSpace ℝ ι) (θ : ℝ) :
    InformationTheory.HasScoreAt (fun η : ℝ ↦ multivariateGaussian (η • w) 1) θ
      (gaussianLocationScoreOp (θ • w) w) := by
  have hd := hasDirectionalScoreAt_multivariateGaussian_one (θ • w) w
  rw [InformationTheory.hasDirectionalScoreAt_iff] at hd
  rw [InformationTheory.hasScoreAt_iff]
  have hpath : ∀ t : ℝ, (θ + t) • w = θ • w + t • w := fun t ↦ add_smul θ t w
  simpa only [hpath] using hd

/-- Parametric Fisher information along `η ↦ multivariateGaussian (μ + η • w) 1` equals
`ENNReal.ofReal (‖w‖ ^ 2)`. -/
theorem fisherInfo_multivariateGaussian_one_add_smul (μ w : EuclideanSpace ℝ ι) (θ : ℝ) :
    InformationTheory.fisherInfo (fun η : ℝ ↦ multivariateGaussian (μ + η • w) 1) θ =
      ENNReal.ofReal (‖w‖ ^ 2) := by
  rw [(hasScoreAt_multivariateGaussian_one_add_smul μ w θ).fisherInfo_eq,
    norm_gaussianLocationScoreOp]

/-- Parametric Fisher information along `η ↦ multivariateGaussian (η • w) 1` equals
`ENNReal.ofReal (‖w‖ ^ 2)`. -/
@[simp]
theorem fisherInfo_multivariateGaussian_one_smul (w : EuclideanSpace ℝ ι) (θ : ℝ) :
    InformationTheory.fisherInfo (fun η : ℝ ↦ multivariateGaussian (η • w) 1) θ =
      ENNReal.ofReal (‖w‖ ^ 2) := by
  simpa using fisherInfo_multivariateGaussian_one_add_smul 0 w θ

private lemma hasScoreAt_map_measurableEquiv {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P : ℝ → Measure Ω₁} {θ : ℝ}
    {u : Lp ℝ 2 (P θ)} (hP : InformationTheory.HasScoreAt P θ u) (e : Ω₁ ≃ᵐ Ω₂) :
    ∃ w : Lp ℝ 2 ((P θ).map e), InformationTheory.HasScoreAt (fun t ↦ (P t).map e) θ w ∧
      (w : Ω₂ → ℝ) =ᵐ[(P θ).map e] (fun y ↦ u (e.symm y)) := by
  have hP₀ : IsProbabilityMeasure (P θ) := hP.isProbabilityMeasure
  have hmp_symm : MeasurePreserving e.symm ((P θ).map e) (P θ) :=
    ⟨e.symm.measurable, by
      rw [Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id]⟩
  let w : Lp ℝ 2 ((P θ).map e) := Lp.compMeasurePreserving e.symm hmp_symm u
  have hw_ae : (w : Ω₂ → ℝ) =ᵐ[(P θ).map e] fun y ↦ u (e.symm y) :=
    Lp.coeFn_compMeasurePreserving u hmp_symm
  refine ⟨w, InformationTheory.hasScoreAt_iff.mpr ⟨inferInstance, ?_, ?_⟩, hw_ae⟩
  · filter_upwards [hP.eventually_isProbabilityMeasure] with t ht
    have : IsProbabilityMeasure (P (θ + t)) := ht
    exact inferInstance
  · refine hP.tendsto_dqmRemainderSq.congr' ?_
    filter_upwards [nhdsWithin_le_nhds hP.eventually_isProbabilityMeasure] with t ht
    have : IsProbabilityMeasure (P (θ + t)) := ht
    let Q := P (θ + t)
    let μ := P θ + Q
    have hmap_add : (P θ).map e + Q.map e = μ.map e := (Measure.map_add (P θ) Q e.measurable).symm
    have hf_meas : AEStronglyMeasurable (fun y ↦ (√(((Q.map e).rnDeriv (μ.map e) y).toReal) -
          √((((P θ).map e).rnDeriv (μ.map e) y).toReal) -
            (t / 2) * w y * √((((P θ).map e).rnDeriv (μ.map e) y).toReal)) ^ 2) (μ.map e) :=
      (hmap_add ▸
        MeasureTheory.integrable_dqmIntegrand ((P θ).map e) (Q.map e) t w).aestronglyMeasurable
    congr 1
    let P' := (P θ).map e
    let Q' := Q.map e
    have hmap_add' : P' + Q' = μ.map e := hmap_add
    rw [MeasureTheory.dqmRemainderSq_def, MeasureTheory.dqmRemainderSq_def]
    change (∫ x, (√((Q.rnDeriv μ x).toReal) - √(((P θ).rnDeriv μ x).toReal) -
        (t / 2) * u x * √(((P θ).rnDeriv μ x).toReal)) ^ 2 ∂μ) =
      (∫ y, (√((Q'.rnDeriv (P' + Q') y).toReal) - √((P'.rnDeriv (P' + Q') y).toReal) -
          (t / 2) * w y * √((P'.rnDeriv (P' + Q') y).toReal)) ^ 2 ∂(P' + Q'))
    rw [hmap_add', integral_map e.measurable.aemeasurable hf_meas]
    have hw_comp_P : (fun x ↦ w (e x)) =ᵐ[P θ] u := by
      filter_upwards [(ae_map_iff e.measurable.aemeasurable
        (measurableSet_eq_fun w.val.measurable
          (u.val.measurable.comp e.symm.measurable))).mp hw_ae] with x hx
      simpa using hx
    refine integral_congr_ae ?_
    filter_upwards [e.measurableEmbedding.rnDeriv_map (P θ) μ,
      e.measurableEmbedding.rnDeriv_map Q μ,
      Measure.ae_rnDeriv_ne_zero_imp_of_ae μ hw_comp_P] with x hPx hQx hwx
    rw [hPx, hQx]
    by_cases h0 : (P θ).rnDeriv μ x = 0
    · simp [h0]
    · rw [hwx h0]

/-- One-dimensional quadratic-mean differentiability of `η ↦ gaussianReal η 1` at `θ` with score
`x ↦ x - θ` in `Lp ℝ 2 (gaussianReal θ 1)`, deduced from `EuclideanSpace ℝ Unit`. -/
theorem hasScoreAt_gaussianReal_one (θ : ℝ) :
    InformationTheory.HasScoreAt (fun η : ℝ ↦ gaussianReal η 1) θ
      ((IsGaussian.memLp_two_id (μ := gaussianReal θ 1) |>.sub (memLp_const θ)).toLp
        (fun x : ℝ ↦ x - θ)) := by
  let w₀ : EuclideanSpace ℝ Unit := WithLp.toLp 2 (fun _ ↦ 1)
  let e0 : EuclideanSpace ℝ Unit ≃L[ℝ] ℝ :=
    { toFun := fun x ↦ x ()
      invFun := fun r ↦ WithLp.toLp 2 (fun _ ↦ r)
      left_inv := fun x ↦ by ext i; cases i; rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      continuous_toFun := by fun_prop
      continuous_invFun := (EuclideanSpace.equiv Unit ℝ).symm.continuous.comp
        (continuous_pi fun _ ↦ continuous_id) }
  let e : EuclideanSpace ℝ Unit ≃ᵐ ℝ := e0.toHomeomorph.toMeasurableEquiv
  have he_coe : (e : EuclideanSpace ℝ Unit → ℝ) = fun x ↦ x () := rfl
  have he_map : ∀ η : ℝ, (multivariateGaussian (η • w₀) 1).map e = gaussianReal η 1 := fun η ↦ by
    have hmp := measurePreserving_eval_multivariateGaussian (μ := η • w₀)
      (S := (1 : Matrix Unit Unit ℝ)) Matrix.PosDef.one.posSemidef (i := ())
    rw [he_coe, hmp.map_eq]
    simp [w₀]
  obtain ⟨w, hw, hwae⟩ := hasScoreAt_map_measurableEquiv
    (hasScoreAt_multivariateGaussian_one_smul w₀ θ) e
  have hfun_eq : (fun t : ℝ ↦ (multivariateGaussian (t • w₀) 1).map e) =
      fun t : ℝ ↦ gaussianReal t 1 := funext he_map
  have hθ_eq : (multivariateGaussian (θ • w₀) 1).map e = gaussianReal θ 1 := he_map θ
  let u1 : Lp ℝ 2 (gaussianReal θ 1) :=
    (IsGaussian.memLp_two_id (μ := gaussianReal θ 1) |>.sub (memLp_const θ)).toLp
      (fun x : ℝ ↦ x - θ)
  have hu1_ae : (w : ℝ → ℝ) =ᵐ[(multivariateGaussian (θ • w₀) 1).map e] u1 := by
    have hmp_symm : MeasurePreserving e.symm ((multivariateGaussian (θ • w₀) 1).map e)
        (multivariateGaussian (θ • w₀) 1) :=
      ⟨e.symm.measurable, by
        rw [Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id]⟩
    have huae_mv := hmp_symm.quasiMeasurePreserving.ae_eq_comp
      (gaussianLocationScoreOp_ae_eq (θ • w₀) w₀)
    have h_toLp_g : (u1 : ℝ → ℝ) =ᵐ[gaussianReal θ 1] fun x : ℝ ↦ x - θ :=
      (IsGaussian.memLp_two_id (μ := gaussianReal θ 1) |>.sub (memLp_const θ)).coeFn_toLp
    have h_toLp : (u1 : ℝ → ℝ) =ᵐ[(multivariateGaussian (θ • w₀) 1).map e] fun x : ℝ ↦ x - θ :=
      hθ_eq.symm ▸ h_toLp_g
    have he_symm : ∀ x : ℝ, e.symm x = WithLp.toLp 2 (fun _ ↦ x) := fun _ ↦ rfl
    filter_upwards [hwae, huae_mv, h_toLp] with r hr hmv hr1
    dsimp only [Function.comp_apply] at hmv
    rw [hr, hmv, he_symm, gaussianLocationScoreFun_apply, hr1]
    simp [w₀, PiLp.inner_apply]
  have hw' := hw.congr_nhds (Eventually.of_forall fun t ↦ congrFun hfun_eq t) hu1_ae
  simpa only [hθ_eq] using hw'

/-- The parametric Fisher information of the 1D unit-variance Gaussian location family
`η ↦ gaussianReal η 1` equals `1`. -/
@[simp]
theorem fisherInfo_gaussianReal_one (θ : ℝ) :
    InformationTheory.fisherInfo (fun η : ℝ ↦ gaussianReal η 1) θ = 1 := by
  have hscore := hasScoreAt_gaussianReal_one θ
  rw [hscore.fisherInfo_eq]
  have hsq : ‖(IsGaussian.memLp_two_id (μ := gaussianReal θ 1) |>.sub
      (memLp_const θ)).toLp (fun x : ℝ ↦ x - θ)‖ ^ 2 = 1 := by
    rw [MemLp.norm_toLp_sq]
    simp_rw [Real.norm_eq_abs, sq_abs]
    have hmom := TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal θ 1 1
    simpa using hmom
  rw [hsq, ENNReal.ofReal_one]

end OneDimensionalAndDirectional

/-! ### Moments, Coordinate Second-Moment Continuity, and Identity-Estimator MSE -/

section MomentsAndMSE

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Mean squared error of the identity estimator `id`** on `multivariateGaussian μ 1`:
`∫ y, ‖y - μ‖ ^ 2 ∂(multivariateGaussian μ 1) = (Fintype.card ι : ℝ)`. -/
theorem integral_norm_sub_sq_multivariateGaussian_one (μ : EuclideanSpace ℝ ι) :
    ∫ y, ‖y - μ‖ ^ 2 ∂(multivariateGaussian μ 1) = (Fintype.card ι : ℝ) := by
  rw [TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix
      (multivariateGaussian μ 1) IsGaussian.memLp_two_id μ,
    integral_id_multivariateGaussian, sub_self, norm_zero, zero_pow two_ne_zero, zero_add,
    TauCeti.Probability.covMatrix_multivariateGaussian μ Matrix.PosDef.one.posSemidef,
    Matrix.trace_one]

/-- Exact second moment of coordinate `a` under `multivariateGaussian η 1`:
`∫ y, (y a) ^ 2 ∂(multivariateGaussian η 1) = 1 + (η a) ^ 2`. -/
theorem integral_eval_sq_multivariateGaussian_one (η : EuclideanSpace ℝ ι) (a : ι) :
    ∫ y, (y a) ^ 2 ∂(multivariateGaussian η 1) = 1 + (η a) ^ 2 := by
  have hmp := measurePreserving_eval_multivariateGaussian (μ := η)
    (S := (1 : Matrix ι ι ℝ)) Matrix.PosDef.one.posSemidef (i := a)
  have hmap := integral_map (μ := multivariateGaussian η 1) (φ := fun y ↦ y a)
    (f := fun x : ℝ ↦ x ^ 2) (Measurable.aemeasurable (by fun_prop))
    (Continuous.aestronglyMeasurable (by fun_prop))
  rw [← hmap, hmp.map_eq]
  simpa using TauCeti.Probability.integral_sq_gaussianReal (η a) 1

/-- Continuity in `η` at `μ` of the coordinate second moment
`η ↦ ∫ y, (y a) ^ 2 ∂(multivariateGaussian η 1)`. -/
theorem continuousAt_integral_eval_sq_multivariateGaussian_one (μ : EuclideanSpace ℝ ι) (a : ι) :
    ContinuousAt (fun η : EuclideanSpace ℝ ι ↦ ∫ y, (y a) ^ 2 ∂(multivariateGaussian η 1)) μ := by
  simp_rw [integral_eval_sq_multivariateGaussian_one]
  exact ((continuous_const.add (((EuclideanSpace.proj (𝕜 := ℝ) a).continuous).pow 2)).continuousAt)

/-- Cross-covariance between coordinate `y ↦ y a` and the `i`-th coordinate score under
`multivariateGaussian μ 1` equals the Kronecker delta `(1 : Matrix ι ι ℝ) a i`. -/
theorem covariance_eval_gaussianLocationCoordScoreOp (μ : EuclideanSpace ℝ ι) (a i : ι) :
    cov[fun y ↦ y a, fun y ↦ (gaussianLocationCoordScoreOp μ (Pi.single i 1)) y;
      multivariateGaussian μ 1] = (1 : Matrix ι ι ℝ) a i := by
  have hscore_ae : (fun y ↦ (gaussianLocationCoordScoreOp μ (Pi.single i 1)) y) =ᵐ[
      multivariateGaussian μ 1] fun y ↦ y i - μ i := by
    filter_upwards [gaussianLocationCoordScoreOp_ae_eq μ (Pi.single i 1)] with y hy
    rw [hy, gaussianLocationScoreFun_apply, EuclideanSpace.inner_eq_star_dotProduct]
    simp [star_trivial, dotProduct, Pi.single_apply]
  have hint_i : Integrable (fun y : EuclideanSpace ℝ ι ↦ y i) (multivariateGaussian μ 1) :=
    ((IsGaussian.memLp_two_id (μ := multivariateGaussian μ 1)).continuousLinearMap_comp
      (EuclideanSpace.proj (𝕜 := ℝ) i)).integrable one_le_two
  rw [TauCeti.covariance_congr_ae EventuallyEq.rfl hscore_ae,
    covariance_sub_const_right hint_i (μ i),
    covariance_eval_multivariateGaussian Matrix.PosDef.one.posSemidef a i]

end MomentsAndMSE

/-! ### Two-Dimensional `[Nontrivial]` Witnesses -/

section Witnesses

/-- `[Nontrivial]` witness on `EuclideanSpace ℝ (Fin 2)`: there exists a nonzero mean parameter
`μ : EuclideanSpace ℝ (Fin 2)` such that the coordinate Gaussian location model admits
`gaussianLocationCoordScoreOp μ` with `fisherMatrix = 1` (strictly positive definite),
`fisherOperator = id`, and identity-estimator MSE equal to `2`. -/
private theorem exists_gaussianLocationScore_fisherMatrix_eq_one_mse_eq_two_fin2 :
    ∃ μ : EuclideanSpace ℝ (Fin 2), μ ≠ 0 ∧
      InformationTheory.HasLinearScoreOpAt
        (fun η : Fin 2 → ℝ ↦ multivariateGaussian ((EuclideanSpace.equiv (Fin 2) ℝ).symm η) 1)
        (EuclideanSpace.equiv (Fin 2) ℝ μ) (gaussianLocationCoordScoreOp μ) ∧
      InformationTheory.fisherMatrix (gaussianLocationCoordScoreOp μ) = 1 ∧
      (InformationTheory.fisherMatrix (gaussianLocationCoordScoreOp μ)).PosDef ∧
      InformationTheory.fisherOperator (gaussianLocationScoreOp μ) =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) ∧
      ∫ y, ‖y - μ‖ ^ 2 ∂(multivariateGaussian μ 1) = 2 := by
  let μ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have hμ0 : μ ≠ 0 := by
    intro h
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
    simp [μ] at h0
  refine ⟨μ, hμ0, hasLinearScoreOpAt_multivariateGaussian_one_coord μ,
    fisherMatrix_gaussianLocationCoordScoreOp μ, ?_,
    fisherOperator_gaussianLocationScoreOp μ, ?_⟩
  · rw [fisherMatrix_gaussianLocationCoordScoreOp]
    exact Matrix.PosDef.one
  · simpa using integral_norm_sub_sq_multivariateGaussian_one μ

/-- Negative non-tautology witness on `EuclideanSpace ℝ (Fin 2)`: the zero operator is not a
quadratic-mean linear score operator for `η ↦ multivariateGaussian η 1`. -/
private theorem exists_not_hasLinearScoreOpAt_multivariateGaussian_one_fin2 :
    ∃ (μ : EuclideanSpace ℝ (Fin 2))
      (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] Lp ℝ 2 (multivariateGaussian μ 1)),
      L = 0 ∧ ¬ InformationTheory.HasLinearScoreOpAt
        (fun η : EuclideanSpace ℝ (Fin 2) ↦ multivariateGaussian η 1) μ L := by
  refine ⟨0, 0, rfl, fun h0 ↦ ?_⟩
  have heq := (hasLinearScoreOpAt_multivariateGaussian_one (0 : EuclideanSpace ℝ (Fin 2))).unique h0
  have hfish := congrArg InformationTheory.fisherOperator heq
  rw [fisherOperator_gaussianLocationScoreOp, InformationTheory.fisherOperator_zero] at hfish
  have hid := DFunLike.congr_fun hfish (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
  have h0val := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hid
  simp at h0val

end Witnesses

end PaperLib.ProbabilityTheory
