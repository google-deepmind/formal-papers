module

public import PaperLib.Analysis.Convex.LegendreHessian
public import PaperLib.Geometry.IsotropicConvex.GaussianHeatFlow
public import PaperLib.Optimization.FirstOrder.GaussianSmoothing.Basic
public import PaperLib.Probability.HypoellipticDiffusion.ObservableGrowth
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.Trace

import PaperLib.Probability.Moments.SecondMomentMatrix
import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# Multivariate Gaussian Smoothing and Stein Derivative Estimators

Coordinate-free second-order Stein calculus for `PaperLib.Optimization.gaussianSmooth`
$f_\sigma(x) = \int_E f(x + \sigma z)\,\mathrm{d}\gamma_E(z)$ on finite-dimensional real inner
product spaces $E$, together with scale-symmetry and heat-semigroup bridges, affine and quadratic
smoothing evaluations, the orthonormal-basis trace identity linking `Laplacian.laplacian` and
`TauCeti.hessianMatrix`, the zero-mean second-order Stein score operator `steinScoreTwo`,
polynomial-growth Gaussian integrability, exact first- and second-order Stein derivative identities
(vanilla and antithetic control-variate) for measurable functions of polynomial growth, $C^2$
regularity of $f_\sigma$, and `[Nontrivial E]` variance-reduction witnesses.

## Main declarations

- **Smoothing bridges on `PaperLib.Optimization.gaussianSmooth` (`ProbabilityTheory`)**:
  `gaussianSmooth_neg_scale`, `gaussianSmooth_abs_scale`, `gaussianSmooth_eq_gaussianHeatSemigroup`,
  `gaussianSmooth_const_add_inner`, `gaussianSmooth_norm_sq`.
- **Laplacian–Hessian trace bridge and Stein score operator (`ProbabilityTheory`)**:
  `laplacian_eq_trace_orthonormalBasis_hessianMatrix`,
  `steinScoreTwo`, `trace_steinScoreTwo`, `integrable_steinScoreTwo_stdGaussian`,
  `integral_steinScoreTwo_stdGaussian`, `integral_norm_sq_sub_finrank_stdGaussian`,
  `integral_sq_norm_sq_sub_finrank_stdGaussian`.
- **Single-sample Stein integrands and polynomial-growth integrability (`ProbabilityTheory`)**:
  `steinGradIntegrand`, `steinGradAntithetic`, `steinHessianIntegrand`, `steinHessianAntithetic`,
  `steinLaplacianIntegrand`, `steinLaplacianAntithetic`,
  `HasPolynomialGrowth.integrable_comp_add_smul_stdGaussian`,
  `HasPolynomialGrowth.integrable_steinGradIntegrand`,
  `HasPolynomialGrowth.integrable_steinGradAntithetic`,
  `HasPolynomialGrowth.integrable_steinHessianIntegrand`,
  `HasPolynomialGrowth.integrable_steinHessianAntithetic`,
  `HasPolynomialGrowth.integrable_steinLaplacianIntegrand`,
  `HasPolynomialGrowth.integrable_steinLaplacianAntithetic`.
- **Exact Stein derivative identities and $C^2$ smoothness (`ProbabilityTheory`)**:
  `hasGradientAt_gaussianSmooth`, `gradient_gaussianSmooth`,
  `gradient_gaussianSmooth_eq_antithetic`, `hasFDerivAt_gradient_gaussianSmooth`,
  `hessianOperator_gaussianSmooth`, `hessianOperator_gaussianSmooth_eq_antithetic`,
  `hessianMatrix_gaussianSmooth`, `hessianMatrix_gaussianSmooth_eq_antithetic`,
  `contDiff_two_gaussianSmooth`, `laplacian_gaussianSmooth`,
  `laplacian_gaussianSmooth_eq_antithetic`.
- **Variance reduction and `[Nontrivial E]` sharpness witnesses (`ProbabilityTheory`)**:
  `steinGradAntithetic_add_const`, `steinGradAntithetic_const`,
  `integral_norm_sq_steinGradIntegrand_const`, `integral_norm_sq_steinGradIntegrand_const_pos`,
  `steinHessianAntithetic_add_affine`, `steinHessianAntithetic_const_add_inner`,
  `steinLaplacianAntithetic_add_affine`, `steinLaplacianAntithetic_const_add_inner`,
  `integral_sq_steinLaplacianIntegrand_const`, `integral_sq_steinLaplacianIntegrand_const_pos`.

## References

* Zheyuan Hu, Zhouhao Yang, Yezhen Wang, George Em Karniadakis, Kenji Kawaguchi, *Bias-Variance
  Trade-Off in Physics-Informed Neural Networks with Randomized Smoothing for High-Dimensional
  PDEs*, arXiv:2311.15283 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped ContDiff Matrix MatrixOrder ENNReal NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. Laplacian–Hessian trace bridge and second-order Stein score operator -/

section LaplacianTraceBridge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- In any orthonormal basis `b`, `Laplacian.laplacian g x` equals the matrix trace of
`TauCeti.hessianMatrix b g x`, with no regularity assumptions on `g`. -/
theorem laplacian_eq_trace_orthonormalBasis_hessianMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ E) (g : E → ℝ) (x : E) :
    Laplacian.laplacian g x = Matrix.trace (TauCeti.hessianMatrix b g x) := by
  rw [TauCeti.laplacian_eq_trace_fderiv_gradient, TauCeti.fderiv_gradient,
    LinearMap.trace_eq_sum_inner _ b, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, TauCeti.hessianMatrix_apply, ← TauCeti.inner_hessianOperator_left,
    real_inner_comm]
  rfl

end LaplacianTraceBridge

section SteinScoreOperator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The second-order Stein score operator $S_2(z)v = \langle z, v \rangle z - v$ on $E$. -/
noncomputable def steinScoreTwo (z : E) : E →L[ℝ] E :=
  (innerSL ℝ z).smulRight z - ContinuousLinearMap.id ℝ E

/-- Definitional unfolding of `steinScoreTwo`. -/
theorem steinScoreTwo_def (z : E) :
    steinScoreTwo z = (innerSL ℝ z).smulRight z - ContinuousLinearMap.id ℝ E := by rfl

@[simp, grind =]
theorem steinScoreTwo_apply (z v : E) : steinScoreTwo z v = ⟪z, v⟫_ℝ • z - v := by rfl

/-- Evenness of `steinScoreTwo` under negation. -/
@[simp]
theorem steinScoreTwo_neg (z : E) : steinScoreTwo (-z) = steinScoreTwo z := by
  ext v; simp [inner_neg_left, neg_smul, smul_neg]

/-- Evaluation of `steinScoreTwo` at the origin. -/
@[simp]
theorem steinScoreTwo_zero : steinScoreTwo (0 : E) = -ContinuousLinearMap.id ℝ E := by
  ext v; simp

/-- Bilinear pairing formula for `steinScoreTwo`. -/
theorem inner_steinScoreTwo_apply (z u v : E) :
    ⟪u, steinScoreTwo z v⟫_ℝ = ⟪z, u⟫_ℝ * ⟪z, v⟫_ℝ - ⟪u, v⟫_ℝ := by
  rw [steinScoreTwo_apply, inner_sub_right, real_inner_smul_right, real_inner_comm u z, mul_comm]

private lemma continuous_steinScoreTwo : Continuous (steinScoreTwo (E := E)) := by
  have h1 :
      Continuous (fun z : E ↦ (ContinuousLinearMap.smulRightL ℝ ℝ ℝ E E (innerSL ℝ z)) z) :=
    ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ E E).continuous₂).comp
      ((innerSL ℝ).continuous.prodMk continuous_id)
  exact h1.sub continuous_const

private lemma norm_steinScoreTwo_le (z : E) : ‖steinScoreTwo z‖ ≤ 1 + ‖z‖ ^ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  calc ‖⟪z, v⟫_ℝ • z - v‖ ≤ ‖⟪z, v⟫_ℝ • z‖ + ‖v‖ := norm_sub_le _ _
    _ = |⟪z, v⟫_ℝ| * ‖z‖ + ‖v‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ (‖z‖ * ‖v‖) * ‖z‖ + ‖v‖ := by gcongr; exact abs_real_inner_le_norm z v
    _ = (1 + ‖z‖ ^ 2) * ‖v‖ := by ring

/-- The linear-algebraic trace of `steinScoreTwo z` equals `‖z‖ ^ 2 - finrank ℝ E`. -/
theorem trace_steinScoreTwo [FiniteDimensional ℝ E] (z : E) :
    LinearMap.trace ℝ E (steinScoreTwo z).toLinearMap = ‖z‖ ^ 2 - (Module.finrank ℝ E : ℝ) := by
  let b := stdOrthonormalBasis ℝ E
  rw [LinearMap.trace_eq_sum_inner _ b]
  have hterm : ∀ i : Fin (Module.finrank ℝ E),
      ⟪b i, (steinScoreTwo z).toLinearMap (b i)⟫_ℝ = ⟪z, b i⟫_ℝ ^ 2 - 1 := fun i ↦ by
    rw [ContinuousLinearMap.coe_coe, inner_steinScoreTwo_apply, real_inner_self_eq_norm_sq,
      b.orthonormal.1 i, one_pow, sq]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, b.sum_sq_inner_left]

private noncomputable def traceCLM [FiniteDimensional ℝ E] : (E →L[ℝ] E) →L[ℝ] ℝ :=
  ∑ i : Fin (Module.finrank ℝ E),
    (innerSL ℝ (stdOrthonormalBasis ℝ E i)).comp
      (ContinuousLinearMap.apply ℝ E (stdOrthonormalBasis ℝ E i))

private lemma traceCLM_apply [FiniteDimensional ℝ E] (A : E →L[ℝ] E) :
    traceCLM A = LinearMap.trace ℝ E A.toLinearMap := by
  rw [LinearMap.trace_eq_sum_inner A.toLinearMap (stdOrthonormalBasis ℝ E)]
  simp [traceCLM, innerSL_apply_apply]

end SteinScoreOperator

/-! ### 2. Gaussian moments of the Stein score operator -/

section SteinScoreMoments

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma integrable_norm_pow_stdGaussian (m : ℕ) :
    Integrable (fun z : E ↦ ‖z‖ ^ m) (stdGaussian E) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · exact (IsGaussian.memLp_id (stdGaussian E) m (by simp)).integrable_norm_pow hm.ne'

private lemma integrable_comp_neg_stdGaussian {F : Type*} [NormedAddCommGroup F] {g : E → F}
    (hg : Integrable g (stdGaussian E)) : Integrable (fun z ↦ g (-z)) (stdGaussian E) := by
  have hneg : (stdGaussian E).map (MeasurableEquiv.neg E) = stdGaussian E :=
    IsGaussian.map_neg_eq_self (stdGaussian E) integral_id_stdGaussian
  exact (integrable_map_equiv (MeasurableEquiv.neg E) g).mp (hneg.symm ▸ hg)

private lemma integral_comp_neg_stdGaussian {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : E → F) : ∫ z, g (-z) ∂(stdGaussian E) = ∫ z, g z ∂(stdGaussian E) := by
  have hneg : (stdGaussian E).map (MeasurableEquiv.neg E) = stdGaussian E :=
    IsGaussian.map_neg_eq_self (stdGaussian E) integral_id_stdGaussian
  calc ∫ z, g (MeasurableEquiv.neg E z) ∂(stdGaussian E)
      = ∫ y, g y ∂((stdGaussian E).map (MeasurableEquiv.neg E)) :=
          (integral_map_equiv (MeasurableEquiv.neg E) g).symm
    _ = ∫ y, g y ∂(stdGaussian E) := by rw [hneg]

private lemma integral_inner_mul_inner_stdGaussian (u v : E) :
    ∫ z : E, ⟪z, u⟫_ℝ * ⟪z, v⟫_ℝ ∂(stdGaussian E) = ⟪u, v⟫_ℝ := by
  have h := covarianceBilin_apply (μ := stdGaussian E) IsGaussian.memLp_two_id u v
  rw [covarianceBilin_stdGaussian, innerSL_apply_apply] at h
  simp only [id_eq, integral_id_stdGaussian, sub_zero] at h
  rw [h]
  exact integral_congr_ae (ae_of_all _ fun z ↦ by
    dsimp only; rw [real_inner_comm z u, real_inner_comm z v])

private lemma integrable_inner_mul_inner_stdGaussian (u v : E) :
    Integrable (fun z : E ↦ ⟪z, u⟫_ℝ * ⟪z, v⟫_ℝ) (stdGaussian E) := by
  have hu : MemLp (fun z : E ↦ ⟪z, u⟫_ℝ) 2 (stdGaussian E) := by
    simpa [real_inner_comm] using (innerSL ℝ u).comp_memLp' IsGaussian.memLp_two_id
  have hv : MemLp (fun z : E ↦ ⟪z, v⟫_ℝ) 2 (stdGaussian E) := by
    simpa [real_inner_comm] using (innerSL ℝ v).comp_memLp' IsGaussian.memLp_two_id
  exact hu.integrable_mul hv

/-- `steinScoreTwo` is Bochner-integrable with respect to `stdGaussian E`. -/
theorem integrable_steinScoreTwo_stdGaussian :
    Integrable (steinScoreTwo (E := E)) (stdGaussian E) :=
  ((integrable_const (1 : ℝ)).add (integrable_norm_pow_stdGaussian (E := E) 2)).mono'
    continuous_steinScoreTwo.aestronglyMeasurable (ae_of_all _ norm_steinScoreTwo_le)

/-- The second-order Stein score operator has expectation zero under `stdGaussian E`. -/
@[simp]
theorem integral_steinScoreTwo_stdGaussian :
    ∫ z : E, steinScoreTwo z ∂(stdGaussian E) = 0 := by
  ext v
  refine ext_inner_left ℝ fun u ↦ ?_
  let L : (E →L[ℝ] E) →L[ℝ] ℝ := (innerSL ℝ u).comp (ContinuousLinearMap.apply ℝ E v)
  have hcomm := (L.integral_comp_comm integrable_steinScoreTwo_stdGaussian).symm
  change L (∫ z : E, steinScoreTwo z ∂(stdGaussian E)) = ⟪u, (0 : E →L[ℝ] E) v⟫_ℝ
  rw [hcomm]
  simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    innerSL_apply_apply, inner_steinScoreTwo_apply, zero_apply, inner_zero_right]
  rw [integral_sub (integrable_inner_mul_inner_stdGaussian u v) (integrable_const _),
    integral_inner_mul_inner_stdGaussian, integral_const]
  simp

/-- The centered squared norm `‖z‖ ^ 2 - finrank ℝ E` has expectation zero under `stdGaussian E`. -/
theorem integral_norm_sq_sub_finrank_stdGaussian :
    ∫ z : E, (‖z‖ ^ 2 - (Module.finrank ℝ E : ℝ)) ∂(stdGaussian E) = 0 := by
  have h := (traceCLM (E := E)).integral_comp_comm integrable_steinScoreTwo_stdGaussian
  rw [integral_steinScoreTwo_stdGaussian, map_zero] at h
  simpa only [traceCLM_apply, trace_steinScoreTwo] using h

/-- Expected squared centered norm `∫ (‖z‖ ^ 2 - d) ^ 2 dγ` on `E` equals `2 * finrank ℝ E`. -/
theorem integral_sq_norm_sq_sub_finrank_stdGaussian :
    ∫ z : E, (‖z‖ ^ 2 - (Module.finrank ℝ E : ℝ)) ^ 2 ∂(stdGaussian E) =
      2 * (Module.finrank ℝ E : ℝ) := by
  let d := Module.finrank ℝ E
  let e : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] E := (stdOrthonormalBasis ℝ E).repr.symm
  let em : EuclideanSpace ℝ (Fin d) ≃ᵐ E := e.toHomeomorph.toMeasurableEquiv
  have hem : (stdGaussian (EuclideanSpace ℝ (Fin d))).map em = stdGaussian E := stdGaussian_map e
  rw [← hem, integral_map_equiv em]
  have hvar := variance_norm_sq_stdGaussian (ι := Fin d)
  rw [variance_eq_integral (by fun_prop), integral_norm_sq_stdGaussian] at hvar
  simpa [em, e.norm_map, d] using hvar

end SteinScoreMoments

/-! ### 3. Scale symmetry, heat-semigroup, affine, and quadratic smoothing bridges -/

section GaussianSmoothBridges

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]

/-- Reflection invariance
`PaperLib.Optimization.gaussianSmooth (-σ) f x = PaperLib.Optimization.gaussianSmooth σ f x`. -/
theorem gaussianSmooth_neg_scale [BorelSpace E] (σ : ℝ) (f : E → ℝ) (x : E) :
    PaperLib.Optimization.gaussianSmooth (-σ) f x = PaperLib.Optimization.gaussianSmooth σ f x := by
  simp_rw [PaperLib.Optimization.gaussianSmooth_def, neg_smul, ← smul_neg]
  exact integral_comp_neg_stdGaussian (fun z ↦ f (x + σ • z))

/-- Scale-modulus invariance
`PaperLib.Optimization.gaussianSmooth |σ| f x = PaperLib.Optimization.gaussianSmooth σ f x`. -/
theorem gaussianSmooth_abs_scale [BorelSpace E] (σ : ℝ) (f : E → ℝ) (x : E) :
    PaperLib.Optimization.gaussianSmooth |σ| f x = PaperLib.Optimization.gaussianSmooth σ f x := by
  rcases abs_cases σ with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]
  · rw [h, gaussianSmooth_neg_scale]

/-- Exact bridge identifying `PaperLib.Optimization.gaussianSmooth σ f x` with
`gaussianHeatSemigroup (σ ^ 2) f x` for every real scale `σ : ℝ`. -/
theorem gaussianSmooth_eq_gaussianHeatSemigroup [BorelSpace E] (σ : ℝ) (f : E → ℝ) (x : E) :
    PaperLib.Optimization.gaussianSmooth σ f x = gaussianHeatSemigroup (σ ^ 2) f x := by
  rw [gaussianHeatSemigroup_def, Real.sqrt_sq_eq_abs, ← PaperLib.Optimization.gaussianSmooth_def,
    gaussianSmooth_abs_scale]

/-- Affine functions `y ↦ c + ⟪v, y⟫_ℝ` are harmonic and fixed by
`PaperLib.Optimization.gaussianSmooth`. -/
theorem gaussianSmooth_const_add_inner [BorelSpace E] (σ : ℝ) (c : ℝ) (v x : E) :
    PaperLib.Optimization.gaussianSmooth σ (fun y ↦ c + ⟪v, y⟫_ℝ) x = c + ⟪v, x⟫_ℝ := by
  rw [gaussianSmooth_eq_gaussianHeatSemigroup, gaussianHeatSemigroup_const_add_inner]

/-- Gaussian smoothing of the squared norm `y ↦ ‖y‖ ^ 2` shifts by `σ ^ 2 * finrank ℝ E`. -/
theorem gaussianSmooth_norm_sq [BorelSpace E] (σ : ℝ) (x : E) :
    PaperLib.Optimization.gaussianSmooth σ (fun y ↦ ‖y‖ ^ 2) x =
      ‖x‖ ^ 2 + σ ^ 2 * (Module.finrank ℝ E : ℝ) := by
  have htwo : (fun y : E ↦ ‖y‖ ^ 2) = fun y : E ↦ (2 : ℝ) * (‖y‖ ^ 2 / 2) :=
    funext fun y ↦ by ring
  rw [htwo, PaperLib.Optimization.gaussianSmooth_const_mul,
    PaperLib.Optimization.gaussianSmooth_half_norm_sq]
  ring

end GaussianSmoothBridges

/-! ### 4. Single-sample Stein integrands and polynomial-growth Gaussian integrability -/

section SteinIntegrands

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Vanilla first-order Stein gradient integrand $(\sigma^{-1} f(x + \sigma z)) z$. -/
noncomputable def steinGradIntegrand (σ : ℝ) (f : E → ℝ) (x z : E) : E :=
  (σ⁻¹ * f (x + σ • z)) • z

/-- Definitional unfolding of `steinGradIntegrand`. -/
theorem steinGradIntegrand_def (σ : ℝ) (f : E → ℝ) (x z : E) :
    steinGradIntegrand σ f x z = (σ⁻¹ * f (x + σ • z)) • z := by rfl

@[simp, grind =]
theorem steinGradIntegrand_apply (σ : ℝ) (f : E → ℝ) (x z : E) :
    steinGradIntegrand σ f x z = (σ⁻¹ * f (x + σ • z)) • z := by rfl

/-- Antithetic first-order Stein gradient integrand
$((2\sigma)^{-1}(f(x + \sigma z) - f(x - \sigma z))) z$. -/
noncomputable def steinGradAntithetic (σ : ℝ) (f : E → ℝ) (x z : E) : E :=
  ((2 * σ)⁻¹ * (f (x + σ • z) - f (x - σ • z))) • z

/-- Definitional unfolding of `steinGradAntithetic`. -/
theorem steinGradAntithetic_def (σ : ℝ) (f : E → ℝ) (x z : E) :
    steinGradAntithetic σ f x z = ((2 * σ)⁻¹ * (f (x + σ • z) - f (x - σ • z))) • z := by rfl

@[simp, grind =]
theorem steinGradAntithetic_apply (σ : ℝ) (f : E → ℝ) (x z : E) :
    steinGradAntithetic σ f x z = ((2 * σ)⁻¹ * (f (x + σ • z) - f (x - σ • z))) • z := by rfl

/-- Vanilla second-order Stein Hessian operator integrand $\sigma^{-2} f(x + \sigma z) S_2(z)$. -/
noncomputable def steinHessianIntegrand (σ : ℝ) (f : E → ℝ) (x z : E) : E →L[ℝ] E :=
  (σ ^ 2)⁻¹ • (f (x + σ • z) • steinScoreTwo z)

/-- Definitional unfolding of `steinHessianIntegrand`. -/
theorem steinHessianIntegrand_def (σ : ℝ) (f : E → ℝ) (x z : E) :
    steinHessianIntegrand σ f x z = (σ ^ 2)⁻¹ • (f (x + σ • z) • steinScoreTwo z) := by rfl

@[simp, grind =]
theorem steinHessianIntegrand_apply (σ : ℝ) (f : E → ℝ) (x z v : E) :
    steinHessianIntegrand σ f x z v = (σ ^ 2)⁻¹ • (f (x + σ • z) • (⟪z, v⟫_ℝ • z - v)) := by rfl

/-- Antithetic control-variate second-order Stein Hessian operator integrand
$(2\sigma^2)^{-1}(f(x + \sigma z) + f(x - \sigma z) - 2 f(x)) S_2(z)$. -/
noncomputable def steinHessianAntithetic (σ : ℝ) (f : E → ℝ) (x z : E) : E →L[ℝ] E :=
  (2 * σ ^ 2)⁻¹ • ((f (x + σ • z) + f (x - σ • z) - 2 * f x) • steinScoreTwo z)

/-- Definitional unfolding of `steinHessianAntithetic`. -/
theorem steinHessianAntithetic_def (σ : ℝ) (f : E → ℝ) (x z : E) :
    steinHessianAntithetic σ f x z =
      (2 * σ ^ 2)⁻¹ • ((f (x + σ • z) + f (x - σ • z) - 2 * f x) • steinScoreTwo z) := by rfl

@[simp, grind =]
theorem steinHessianAntithetic_apply (σ : ℝ) (f : E → ℝ) (x z v : E) :
    steinHessianAntithetic σ f x z v =
      (2 * σ ^ 2)⁻¹ • ((f (x + σ • z) + f (x - σ • z) - 2 * f x) • (⟪z, v⟫_ℝ • z - v)) := by rfl

/-- Vanilla second-order Stein Laplacian integrand
$\sigma^{-2} f(x + \sigma z)(\|z\|^2 - \dim_{\mathbb{R}} E)$. -/
noncomputable def steinLaplacianIntegrand (σ : ℝ) (f : E → ℝ) (x z : E) : ℝ :=
  (σ ^ 2)⁻¹ * (f (x + σ • z) * (‖z‖ ^ 2 - (Module.finrank ℝ E : ℝ)))

/-- Definitional unfolding of `steinLaplacianIntegrand`. -/
theorem steinLaplacianIntegrand_def (σ : ℝ) (f : E → ℝ) (x z : E) :
    steinLaplacianIntegrand σ f x z =
      (σ ^ 2)⁻¹ * (f (x + σ • z) * (‖z‖ ^ 2 - (Module.finrank ℝ E : ℝ))) := by rfl

@[simp, grind =]
theorem steinLaplacianIntegrand_apply (σ : ℝ) (f : E → ℝ) (x z : E) :
    steinLaplacianIntegrand σ f x z =
      (σ ^ 2)⁻¹ * (f (x + σ • z) * (‖z‖ ^ 2 - (Module.finrank ℝ E : ℝ))) := by rfl

/-- Antithetic control-variate second-order Stein Laplacian integrand
$(2\sigma^2)^{-1}(f(x + \sigma z) + f(x - \sigma z) - 2 f(x))(\|z\|^2 - \dim_{\mathbb{R}} E)$. -/
noncomputable def steinLaplacianAntithetic (σ : ℝ) (f : E → ℝ) (x z : E) : ℝ :=
  (2 * σ ^ 2)⁻¹ *
    ((f (x + σ • z) + f (x - σ • z) - 2 * f x) * (‖z‖ ^ 2 - (Module.finrank ℝ E : ℝ)))

/-- Definitional unfolding of `steinLaplacianAntithetic`. -/
theorem steinLaplacianAntithetic_def (σ : ℝ) (f : E → ℝ) (x z : E) :
    steinLaplacianAntithetic σ f x z =
      (2 * σ ^ 2)⁻¹ *
        ((f (x + σ • z) + f (x - σ • z) - 2 * f x) * (‖z‖ ^ 2 - (Module.finrank ℝ E : ℝ))) := by rfl

@[simp, grind =]
theorem steinLaplacianAntithetic_apply (σ : ℝ) (f : E → ℝ) (x z : E) :
    steinLaplacianAntithetic σ f x z =
      (2 * σ ^ 2)⁻¹ *
        ((f (x + σ • z) + f (x - σ • z) - 2 * f x) * (‖z‖ ^ 2 - (Module.finrank ℝ E : ℝ))) := by
  rfl

private lemma steinGradAntithetic_eq_half_add_neg (σ : ℝ) (f : E → ℝ) (x z : E) :
    steinGradAntithetic σ f x z =
      (1 / 2 : ℝ) • (steinGradIntegrand σ f x z + steinGradIntegrand σ f x (-z)) := by
  have hc : (2 * σ)⁻¹ * (f (x + σ • z) - f (x - σ • z)) =
      (1 / 2 : ℝ) * (σ⁻¹ * f (x + σ • z) - σ⁻¹ * f (x - σ • z)) := by
    rw [mul_inv_rev]; ring
  rw [steinGradAntithetic_apply, steinGradIntegrand_apply, steinGradIntegrand_apply, smul_neg,
    ← sub_eq_add_neg, smul_neg, ← sub_eq_add_neg, ← sub_smul, smul_smul, hc]

private lemma steinHessianAntithetic_eq_decomp (σ : ℝ) (f : E → ℝ) (x z : E) :
    steinHessianAntithetic σ f x z =
      (1 / 2 : ℝ) • (steinHessianIntegrand σ f x z + steinHessianIntegrand σ f x (-z)) -
        ((σ ^ 2)⁻¹ * f x) • steinScoreTwo z := by
  have hc : (2 * σ ^ 2)⁻¹ * (f (x + σ • z) + f (x - σ • z) - 2 * f x) =
      (1 / 2 : ℝ) * ((σ ^ 2)⁻¹ * f (x + σ • z) + (σ ^ 2)⁻¹ * f (x - σ • z)) -
        (σ ^ 2)⁻¹ * f x := by
    rw [mul_inv_rev]; ring
  rw [steinHessianAntithetic_def, steinHessianIntegrand_def, steinHessianIntegrand_def,
    steinScoreTwo_neg, smul_neg, ← sub_eq_add_neg, smul_smul, smul_smul, smul_smul, ← add_smul,
    smul_smul, ← sub_smul, hc]

end SteinIntegrands

section SteinIntegrability

private lemma one_add_pow_le_two_pow_mul {r : ℝ} (hr : 0 ≤ r) (k : ℕ) :
    (1 + r) ^ k ≤ 2 ^ k * (1 + r ^ k) := by
  by_cases hr1 : r ≤ 1
  · calc (1 + r) ^ k ≤ 2 ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
      _ ≤ 2 ^ k * (1 + r ^ k) :=
          le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg hr k])
  · push Not at hr1
    calc (1 + r) ^ k ≤ (2 * r) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
      _ = 2 ^ k * r ^ k := mul_pow 2 r k
      _ ≤ 2 ^ k * (1 + r ^ k) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

private lemma mul_one_add_pow_le_four_mul {r : ℝ} (hr : 0 ≤ r) (k m : ℕ) :
    (1 + r ^ k) * (1 + r ^ m) ≤ 4 * (1 + r ^ (k + m)) := by
  by_cases hr1 : r ≤ 1
  · have hk : r ^ k ≤ 1 := pow_le_one₀ hr hr1
    have hm : r ^ m ≤ 1 := pow_le_one₀ hr hr1
    have h12 : (1 + r ^ k) * (1 + r ^ m) ≤ 2 * 2 :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    linarith [pow_nonneg hr (k + m)]
  · push Not at hr1
    have hk : r ^ k ≤ r ^ (k + m) := pow_le_pow_right₀ hr1.le (Nat.le_add_right k m)
    have hm : r ^ m ≤ r ^ (k + m) := pow_le_pow_right₀ hr1.le (Nat.le_add_left m k)
    have hprod : r ^ k * r ^ m = r ^ (k + m) := (pow_add r k m).symm
    nlinarith [pow_nonneg hr (k + m)]

private lemma poly_comp_add_smul_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : ℝ} {k : ℕ} (hC : 0 ≤ C) {f : E → ℝ} (hf : ∀ y, |f y| ≤ C * (1 + ‖y‖ ^ k))
    (σ : ℝ) (x z : E) :
    |f (x + σ • z)| ≤ C * (1 + (2 * (1 + ‖x‖ + |σ|)) ^ k) * (1 + ‖z‖ ^ k) := by
  let B : ℝ := 1 + ‖x‖ + |σ|
  have hB : 0 ≤ B := by positivity
  have hnorm : ‖x + σ • z‖ ≤ B * (1 + ‖z‖) := by
    calc ‖x + σ • z‖ ≤ ‖x‖ + ‖σ • z‖ := norm_add_le _ _
      _ = ‖x‖ + |σ| * ‖z‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ B * (1 + ‖z‖) := by dsimp only [B]; nlinarith [norm_nonneg x, abs_nonneg σ, norm_nonneg z]
  have hpow : ‖x + σ • z‖ ^ k ≤ (2 * B) ^ k * (1 + ‖z‖ ^ k) := by
    calc ‖x + σ • z‖ ^ k ≤ (B * (1 + ‖z‖)) ^ k := pow_le_pow_left₀ (norm_nonneg _) hnorm k
      _ = B ^ k * (1 + ‖z‖) ^ k := mul_pow B _ k
      _ ≤ B ^ k * (2 ^ k * (1 + ‖z‖ ^ k)) :=
          mul_le_mul_of_nonneg_left (one_add_pow_le_two_pow_mul (norm_nonneg z) k) (pow_nonneg hB k)
      _ = (2 * B) ^ k * (1 + ‖z‖ ^ k) := by rw [mul_pow]; ring
  calc |f (x + σ • z)| ≤ C * (1 + ‖x + σ • z‖ ^ k) := hf (x + σ • z)
    _ ≤ C * (1 + (2 * B) ^ k * (1 + ‖z‖ ^ k)) := mul_le_mul_of_nonneg_left (by linarith) hC
    _ ≤ C * (1 + (2 * B) ^ k) * (1 + ‖z‖ ^ k) := by
        rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ hC
        nlinarith [pow_nonneg (norm_nonneg z) k]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma aestronglyMeasurable_comp_add_smul_stdGaussian {f : E → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) (σ : ℝ) (x : E) :
    AEStronglyMeasurable (fun z : E ↦ f (x + σ • z)) (stdGaussian E) := by
  by_cases hσ : σ = 0
  · simp only [hσ, zero_smul, add_zero]; exact aestronglyMeasurable_const
  · have hq_aff : QuasiMeasurePreserving (fun z : E ↦ x + σ • z) volume volume :=
      ((measurePreserving_add_left volume x).quasiMeasurePreserving).comp
        (Measure.quasiMeasurePreserving_smul volume hσ)
    have hac : stdGaussian E ≪ volume := by
      rw [TauCeti.Probability.stdGaussian_eq_withDensity_norm E]
      exact withDensity_absolutelyContinuous volume _
    exact hf_meas.comp_quasiMeasurePreserving (hq_aff.mono_left hac)

private lemma integrable_mul_one_add_norm_pow_stdGaussian {f : E → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) (hf_poly : HasPolynomialGrowth f)
    (σ : ℝ) (x : E) (m : ℕ) :
    Integrable (fun z : E ↦ |f (x + σ • z)| * (1 + ‖z‖ ^ m)) (stdGaussian E) := by
  rw [hasPolynomialGrowth_real_iff] at hf_poly
  obtain ⟨C, k, hC, hf⟩ := hf_poly
  let A : ℝ := C * (1 + (2 * (1 + ‖x‖ + |σ|)) ^ k)
  have hA : 0 ≤ A := by positivity
  have hdom : Integrable (fun z : E ↦ (4 * A) * (1 + ‖z‖ ^ (k + m))) (stdGaussian E) :=
    ((integrable_const (1 : ℝ)).add (integrable_norm_pow_stdGaussian (k + m))).const_mul (4 * A)
  refine hdom.mono'
    ((aestronglyMeasurable_comp_add_smul_stdGaussian hf_meas σ x).norm.mul
      (by fun_prop : Continuous (fun z : E ↦ 1 + ‖z‖ ^ m)).aestronglyMeasurable)
    (ae_of_all _ fun z ↦ ?_)
  have hb := poly_comp_add_smul_bound hC hf σ x z
  have hm := mul_one_add_pow_le_four_mul (norm_nonneg z) k m
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (by positivity))]
  calc |f (x + σ • z)| * (1 + ‖z‖ ^ m)
      ≤ (A * (1 + ‖z‖ ^ k)) * (1 + ‖z‖ ^ m) := mul_le_mul_of_nonneg_right hb (by positivity)
    _ = A * ((1 + ‖z‖ ^ k) * (1 + ‖z‖ ^ m)) := by ring
    _ ≤ A * (4 * (1 + ‖z‖ ^ (k + m))) := mul_le_mul_of_nonneg_left hm hA
    _ = (4 * A) * (1 + ‖z‖ ^ (k + m)) := by ring

/-- Any Lebesgue-measurable function `f : E → ℝ` of polynomial growth has `stdGaussian`-integrable
affine shifts `z ↦ f (x + σ • z)` for every `σ : ℝ` and `x : E`. -/
theorem HasPolynomialGrowth.integrable_comp_add_smul_stdGaussian {f : E → ℝ}
    (hf_poly : HasPolynomialGrowth f) (hf_meas : AEStronglyMeasurable f volume)
    (σ : ℝ) (x : E) : Integrable (fun z : E ↦ f (x + σ • z)) (stdGaussian E) := by
  refine (integrable_mul_one_add_norm_pow_stdGaussian hf_meas hf_poly σ x 0).mono'
    (aestronglyMeasurable_comp_add_smul_stdGaussian hf_meas σ x)
    (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, pow_zero]; linarith [abs_nonneg (f (x + σ • z))]

/-- `steinGradIntegrand σ f x` is Bochner-integrable under `stdGaussian E` for every `σ : ℝ`. -/
theorem HasPolynomialGrowth.integrable_steinGradIntegrand {f : E → ℝ}
    (hf_poly : HasPolynomialGrowth f) (hf_meas : AEStronglyMeasurable f volume)
    (σ : ℝ) (x : E) : Integrable (steinGradIntegrand σ f x) (stdGaussian E) := by
  refine ((integrable_mul_one_add_norm_pow_stdGaussian hf_meas hf_poly σ x 1).const_mul |σ|⁻¹).mono'
    (((aestronglyMeasurable_comp_add_smul_stdGaussian hf_meas σ x).const_mul σ⁻¹).smul
      aestronglyMeasurable_id)
    (ae_of_all _ fun z ↦ ?_)
  rw [steinGradIntegrand_apply, norm_smul, Real.norm_eq_abs, abs_mul, abs_inv, pow_one]
  nlinarith [mul_nonneg (inv_nonneg.mpr (abs_nonneg σ)) (abs_nonneg (f (x + σ • z)))]

/-- `steinGradAntithetic σ f x` is Bochner-integrable under `stdGaussian E` for every `σ : ℝ`. -/
theorem HasPolynomialGrowth.integrable_steinGradAntithetic {f : E → ℝ}
    (hf_poly : HasPolynomialGrowth f) (hf_meas : AEStronglyMeasurable f volume)
    (σ : ℝ) (x : E) : Integrable (steinGradAntithetic σ f x) (stdGaussian E) := by
  have h1 := hf_poly.integrable_steinGradIntegrand hf_meas σ x
  have h2 := integrable_comp_neg_stdGaussian h1
  exact ((h1.fun_add h2).smul (1 / 2 : ℝ)).congr
    (ae_of_all _ fun z ↦ (steinGradAntithetic_eq_half_add_neg σ f x z).symm)

/-- `steinHessianIntegrand σ f x` is Bochner-integrable under `stdGaussian E` for every `σ : ℝ`. -/
theorem HasPolynomialGrowth.integrable_steinHessianIntegrand {f : E → ℝ}
    (hf_poly : HasPolynomialGrowth f) (hf_meas : AEStronglyMeasurable f volume)
    (σ : ℝ) (x : E) : Integrable (steinHessianIntegrand σ f x) (stdGaussian E) := by
  refine ((integrable_mul_one_add_norm_pow_stdGaussian hf_meas hf_poly σ x 2).const_mul
    (σ ^ 2)⁻¹).mono'
    (((aestronglyMeasurable_comp_add_smul_stdGaussian hf_meas σ x).smul
      continuous_steinScoreTwo.aestronglyMeasurable).const_smul (σ ^ 2)⁻¹)
    (ae_of_all _ fun z ↦ ?_)
  rw [steinHessianIntegrand_def, norm_smul, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg σ)), Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (norm_steinScoreTwo_le z) (abs_nonneg _))
    (inv_nonneg.mpr (sq_nonneg σ))

/-- `steinHessianAntithetic σ f x` is Bochner-integrable under `stdGaussian E` for every `σ : ℝ`. -/
theorem HasPolynomialGrowth.integrable_steinHessianAntithetic {f : E → ℝ}
    (hf_poly : HasPolynomialGrowth f) (hf_meas : AEStronglyMeasurable f volume)
    (σ : ℝ) (x : E) : Integrable (steinHessianAntithetic σ f x) (stdGaussian E) := by
  have h1 := hf_poly.integrable_steinHessianIntegrand hf_meas σ x
  have h2 := integrable_comp_neg_stdGaussian h1
  have h3 := (integrable_steinScoreTwo_stdGaussian (E := E)).smul ((σ ^ 2)⁻¹ * f x)
  exact (((h1.fun_add h2).smul (1 / 2 : ℝ)).sub h3).congr
    (ae_of_all _ fun z ↦ (steinHessianAntithetic_eq_decomp σ f x z).symm)

/-- `steinLaplacianIntegrand σ f x` is integrable under `stdGaussian E` for every `σ : ℝ`. -/
theorem HasPolynomialGrowth.integrable_steinLaplacianIntegrand {f : E → ℝ}
    (hf_poly : HasPolynomialGrowth f) (hf_meas : AEStronglyMeasurable f volume)
    (σ : ℝ) (x : E) : Integrable (steinLaplacianIntegrand σ f x) (stdGaussian E) := by
  refine ((traceCLM (E := E)).integrable_comp
    (hf_poly.integrable_steinHessianIntegrand hf_meas σ x)).congr (ae_of_all _ fun z ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [steinHessianIntegrand_def, steinLaplacianIntegrand_def, map_smul, map_smul, traceCLM_apply,
    trace_steinScoreTwo, smul_eq_mul, smul_eq_mul]

/-- `steinLaplacianAntithetic σ f x` is integrable under `stdGaussian E` for every `σ : ℝ`. -/
theorem HasPolynomialGrowth.integrable_steinLaplacianAntithetic {f : E → ℝ}
    (hf_poly : HasPolynomialGrowth f) (hf_meas : AEStronglyMeasurable f volume)
    (σ : ℝ) (x : E) : Integrable (steinLaplacianAntithetic σ f x) (stdGaussian E) := by
  refine ((traceCLM (E := E)).integrable_comp
    (hf_poly.integrable_steinHessianAntithetic hf_meas σ x)).congr (ae_of_all _ fun z ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [steinHessianAntithetic_def, steinLaplacianAntithetic_def, map_smul, map_smul, traceCLM_apply,
    trace_steinScoreTwo, smul_eq_mul, smul_eq_mul]

end SteinIntegrability

/-! ### 5. Exact Stein derivative identities and $C^2$ regularity -/

section SteinDerivatives

private lemma norm_le_add_one_of_mem_ball {E : Type*} [NormedAddCommGroup E] {x₀ x : E}
    (hx : x ∈ Metric.ball x₀ 1) : ‖x‖ ≤ ‖x₀‖ + 1 := by
  have hdist : ‖x - x₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hx
  calc ‖x‖ = ‖(x - x₀) + x₀‖ := by rw [sub_add_cancel]
    _ ≤ ‖x - x₀‖ + ‖x₀‖ := norm_add_le _ _
    _ ≤ ‖x₀‖ + 1 := by linarith

private noncomputable def gaussKernel {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (σ : ℝ) (u : E) : ℝ :=
  (2 * Real.pi * σ ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2) * Real.exp (-‖u‖ ^ 2 / (2 * σ ^ 2))

private lemma gaussKernel_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {σ : ℝ} (hσ : 0 < σ) (u : E) : 0 ≤ gaussKernel σ u := by
  unfold gaussKernel; positivity

private lemma continuous_gaussKernel {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (σ : ℝ) : Continuous (gaussKernel (E := E) σ) := by
  unfold gaussKernel; fun_prop

private lemma gaussKernel_le_of_norm_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {σ R : ℝ} (hσ : 0 < σ) {x y : E} (hx : ‖x‖ ≤ R) :
    gaussKernel σ (y - x) ≤
      ((2 * Real.pi * σ ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (R ^ 2 / (2 * σ ^ 2))) * Real.exp (-(1 / (4 * σ ^ 2)) * ‖y‖ ^ 2) := by
  have hnorm_sq : (1 / 2 : ℝ) * ‖y‖ ^ 2 - R ^ 2 ≤ ‖y - x‖ ^ 2 := by
    have h1 : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by simpa [sub_add_cancel] using norm_add_le (y - x) x
    nlinarith [sq_nonneg (‖y - x‖ - R), norm_nonneg y, norm_nonneg (y - x)]
  have hexp_arg : -‖y - x‖ ^ 2 / (2 * σ ^ 2) ≤
      R ^ 2 / (2 * σ ^ 2) + -(1 / (4 * σ ^ 2)) * ‖y‖ ^ 2 := by
    have h1 : -‖y - x‖ ^ 2 / (2 * σ ^ 2) ≤ (R ^ 2 - (1 / 2) * ‖y‖ ^ 2) / (2 * σ ^ 2) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have h2 : (R ^ 2 - (1 / 2) * ‖y‖ ^ 2) / (2 * σ ^ 2) =
        R ^ 2 / (2 * σ ^ 2) + -(1 / (4 * σ ^ 2)) * ‖y‖ ^ 2 := by field_simp [hσ.ne']; ring
    linarith
  calc gaussKernel σ (y - x)
      ≤ (2 * Real.pi * σ ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (R ^ 2 / (2 * σ ^ 2) + -(1 / (4 * σ ^ 2)) * ‖y‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_arg) (by positivity)
    _ = ((2 * Real.pi * σ ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (R ^ 2 / (2 * σ ^ 2))) * Real.exp (-(1 / (4 * σ ^ 2)) * ‖y‖ ^ 2) := by
        rw [Real.exp_add, ← mul_assoc]

private lemma poly_sub_dom_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {σ C R : ℝ} {k m : ℕ} (hσ : 0 < σ) (hC : 0 ≤ C) (hR : 0 ≤ R)
    {f : E → ℝ} (hf : ∀ y, |f y| ≤ C * (1 + ‖y‖ ^ k)) {x y : E} (hx : ‖x‖ ≤ R) :
    |f y| * (1 + ‖σ⁻¹ • (y - x)‖ ^ m) ≤
      (4 * C * (1 + (2 * (σ⁻¹ * (1 + R))) ^ m)) * (1 + ‖y‖ ^ (k + m)) := by
  let B : ℝ := σ⁻¹ * (1 + R)
  have hB : 0 ≤ B := by positivity
  have hnorm : ‖σ⁻¹ • (y - x)‖ ≤ B * (1 + ‖y‖) := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hσ.le)]
    have hsub : ‖y - x‖ ≤ ‖y‖ + R := (norm_sub_le y x).trans (by linarith)
    calc σ⁻¹ * ‖y - x‖ ≤ σ⁻¹ * (‖y‖ + R) := mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr hσ.le)
      _ ≤ σ⁻¹ * ((1 + R) * (1 + ‖y‖)) :=
          mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg y]) (inv_nonneg.mpr hσ.le)
      _ = B * (1 + ‖y‖) := by dsimp only [B]; ring
  have hpow : 1 + ‖σ⁻¹ • (y - x)‖ ^ m ≤ (1 + (2 * B) ^ m) * (1 + ‖y‖ ^ m) := by
    have h1 : ‖σ⁻¹ • (y - x)‖ ^ m ≤ (2 * B) ^ m * (1 + ‖y‖ ^ m) := by
      calc ‖σ⁻¹ • (y - x)‖ ^ m ≤ (B * (1 + ‖y‖)) ^ m := pow_le_pow_left₀ (norm_nonneg _) hnorm m
        _ = B ^ m * (1 + ‖y‖) ^ m := mul_pow B _ m
        _ ≤ B ^ m * (2 ^ m * (1 + ‖y‖ ^ m)) :=
            mul_le_mul_of_nonneg_left (one_add_pow_le_two_pow_mul (norm_nonneg y) m)
              (pow_nonneg hB m)
        _ = (2 * B) ^ m * (1 + ‖y‖ ^ m) := by rw [mul_pow (2 : ℝ) B m]; ring
    nlinarith [pow_nonneg (norm_nonneg y) m]
  have hm := mul_one_add_pow_le_four_mul (norm_nonneg y) k m
  calc |f y| * (1 + ‖σ⁻¹ • (y - x)‖ ^ m)
      ≤ (C * (1 + ‖y‖ ^ k)) * ((1 + (2 * B) ^ m) * (1 + ‖y‖ ^ m)) :=
        mul_le_mul (hf y) hpow (by positivity) (by positivity)
    _ = C * (1 + (2 * B) ^ m) * ((1 + ‖y‖ ^ k) * (1 + ‖y‖ ^ m)) := by ring
    _ ≤ C * (1 + (2 * B) ^ m) * (4 * (1 + ‖y‖ ^ (k + m))) :=
        mul_le_mul_of_nonneg_left hm (by positivity)
    _ = (4 * C * (1 + (2 * (σ⁻¹ * (1 + R))) ^ m)) * (1 + ‖y‖ ^ (k + m)) := by dsimp only [B]; ring

private lemma hasFDerivAt_gaussKernel_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {σ : ℝ} (hσ : 0 < σ) (y x : E) :
    HasFDerivAt (fun x' : E ↦ gaussKernel σ (y - x'))
      ((σ⁻¹ * gaussKernel σ (y - x)) • innerSL ℝ (σ⁻¹ • (y - x))) x := by
  have hsub : HasFDerivAt (fun x' : E ↦ y - x') (-ContinuousLinearMap.id ℝ E) x := by
    simpa using (hasFDerivAt_const y x).fun_sub (hasFDerivAt_id x)
  have hnorm : HasFDerivAt (fun x' : E ↦ ‖y - x'‖ ^ 2) ((-2 : ℝ) • innerSL ℝ (y - x)) x := by
    refine ((hasStrictFDerivAt_norm_sq (y - x)).hasFDerivAt.comp x hsub).congr_fderiv ?_
    ext v; simp [innerSL_apply_apply]
  have harg : HasFDerivAt (fun x' : E ↦ -‖y - x'‖ ^ 2 / (2 * σ ^ 2))
      ((σ ^ 2)⁻¹ • innerSL ℝ (y - x)) x := by
    have h1 := hnorm.const_mul (-(2 * σ ^ 2)⁻¹)
    have heq : (fun x' : E ↦ -‖y - x'‖ ^ 2 / (2 * σ ^ 2)) =
        fun x' : E ↦ -(2 * σ ^ 2)⁻¹ * ‖y - x'‖ ^ 2 := funext fun _ ↦ by ring
    rw [heq]; refine h1.congr_fderiv ?_
    ext v; simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]; field_simp [hσ.ne']
  refine (harg.exp.const_mul
    ((2 * Real.pi * σ ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2))).congr_fderiv ?_
  ext v
  simp only [gaussKernel, smul_apply, innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]
  field_simp [hσ.ne']

private lemma hasFDerivAt_gradGaussKernel_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {σ : ℝ} (hσ : 0 < σ) (y x : E) :
    HasFDerivAt (fun x' : E ↦ (σ⁻¹ * gaussKernel σ (y - x')) • (σ⁻¹ • (y - x')))
      (((σ ^ 2)⁻¹ * gaussKernel σ (y - x)) • steinScoreTwo (σ⁻¹ • (y - x))) x := by
  let u : E := σ⁻¹ • (y - x)
  have hsc : HasFDerivAt (fun x' : E ↦ σ⁻¹ * gaussKernel σ (y - x'))
      (σ⁻¹ • ((σ⁻¹ * gaussKernel σ (y - x)) • innerSL ℝ u)) x :=
    (hasFDerivAt_gaussKernel_sub hσ y x).const_mul σ⁻¹
  have hvec : HasFDerivAt (fun x' : E ↦ σ⁻¹ • (y - x'))
      ((-σ⁻¹) • ContinuousLinearMap.id ℝ E) x := by
    refine (((hasFDerivAt_const y x).fun_sub (hasFDerivAt_id x)).const_smul σ⁻¹).congr_fderiv ?_
    ext v; simp [neg_smul]
  refine (hsc.smul hvec).congr_fderiv ?_
  ext v
  simp only [steinScoreTwo_apply, add_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  change ((σ⁻¹ * gaussKernel σ (y - x)) • ((-σ⁻¹) • v)) +
      (σ⁻¹ * ((σ⁻¹ * gaussKernel σ (y - x)) * ⟪u, v⟫_ℝ)) • (σ⁻¹ • (y - x)) =
    ((σ ^ 2)⁻¹ * gaussKernel σ (y - x)) • (⟪u, v⟫_ℝ • (σ⁻¹ • (y - x)) - v)
  have c1 : σ⁻¹ * ((σ⁻¹ * gaussKernel σ (y - x)) * ⟪u, v⟫_ℝ) =
      ((σ ^ 2)⁻¹ * gaussKernel σ (y - x)) * ⟪u, v⟫_ℝ := by field_simp [hσ.ne']
  have c2 : (σ⁻¹ * gaussKernel σ (y - x)) * (-σ⁻¹) =
      -((σ ^ 2)⁻¹ * gaussKernel σ (y - x)) := by field_simp [hσ.ne']
  rw [smul_sub ((σ ^ 2)⁻¹ * gaussKernel σ (y - x)), smul_smul, smul_smul, smul_smul, smul_smul,
    c1, c2, neg_smul]
  abel

private lemma gradGaussKernel_dom_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {σ C R : ℝ} {k : ℕ} (hσ : 0 < σ) (hC : 0 ≤ C) (hR : 0 ≤ R)
    {f : E → ℝ} (hf : ∀ y, |f y| ≤ C * (1 + ‖y‖ ^ k)) {x y : E} (hx : ‖x‖ ≤ R) :
    σ⁻¹ * |f y| * gaussKernel σ (y - x) * ‖σ⁻¹ • (y - x)‖ ≤
      (σ⁻¹ * ((2 * Real.pi * σ ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (R ^ 2 / (2 * σ ^ 2))) * (4 * C * (1 + (2 * (σ⁻¹ * (1 + R))) ^ 1))) *
        ((1 + ‖y‖ ^ (k + 1)) * Real.exp (-(1 / (4 * σ ^ 2)) * ‖y‖ ^ 2)) := by
  let K0 := (2 * Real.pi * σ ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
    Real.exp (R ^ 2 / (2 * σ ^ 2))
  let P1 := 4 * C * (1 + (2 * (σ⁻¹ * (1 + R))) ^ 1)
  have hker := gaussKernel_le_of_norm_le hσ hx (y := y)
  have hpoly := poly_sub_dom_bound hσ hC hR hf hx (y := y) (m := 1)
  rw [pow_one] at hpoly
  have hu : ‖σ⁻¹ • (y - x)‖ ≤ 1 + ‖σ⁻¹ • (y - x)‖ := by linarith [norm_nonneg (σ⁻¹ • (y - x))]
  calc σ⁻¹ * |f y| * gaussKernel σ (y - x) * ‖σ⁻¹ • (y - x)‖
      ≤ σ⁻¹ * |f y| * (K0 * Real.exp (-(1 / (4 * σ ^ 2)) * ‖y‖ ^ 2)) *
          (1 + ‖σ⁻¹ • (y - x)‖) := by gcongr
    _ = σ⁻¹ * K0 * (|f y| * (1 + ‖σ⁻¹ • (y - x)‖)) *
          Real.exp (-(1 / (4 * σ ^ 2)) * ‖y‖ ^ 2) := by ring
    _ ≤ σ⁻¹ * K0 * (P1 * (1 + ‖y‖ ^ (k + 1))) *
          Real.exp (-(1 / (4 * σ ^ 2)) * ‖y‖ ^ 2) := by gcongr
    _ = (σ⁻¹ * K0 * P1) * ((1 + ‖y‖ ^ (k + 1)) * Real.exp (-(1 / (4 * σ ^ 2)) * ‖y‖ ^ 2)) := by
          ring

private lemma hessGaussKernel_dom_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {σ C R : ℝ} {k : ℕ} (hσ : 0 < σ) (hC : 0 ≤ C) (hR : 0 ≤ R)
    {f : E → ℝ} (hf : ∀ y, |f y| ≤ C * (1 + ‖y‖ ^ k)) {x y : E} (hx : ‖x‖ ≤ R) :
    ‖((σ ^ 2)⁻¹ * f y * gaussKernel σ (y - x)) • steinScoreTwo (σ⁻¹ • (y - x))‖ ≤
      ((σ ^ 2)⁻¹ * ((2 * Real.pi * σ ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (R ^ 2 / (2 * σ ^ 2))) * (4 * C * (1 + (2 * (σ⁻¹ * (1 + R))) ^ 2))) *
        ((1 + ‖y‖ ^ (k + 2)) * Real.exp (-(1 / (4 * σ ^ 2)) * ‖y‖ ^ 2)) := by
  let K0 := (2 * Real.pi * σ ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
    Real.exp (R ^ 2 / (2 * σ ^ 2))
  let P2 := 4 * C * (1 + (2 * (σ⁻¹ * (1 + R))) ^ 2)
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (sq_nonneg σ)), abs_of_nonneg (gaussKernel_nonneg hσ _)]
  have hker := gaussKernel_le_of_norm_le hσ hx (y := y)
  have hpoly := poly_sub_dom_bound hσ hC hR hf hx (y := y) (m := 2)
  have hscore := norm_steinScoreTwo_le (σ⁻¹ • (y - x))
  calc (σ ^ 2)⁻¹ * |f y| * gaussKernel σ (y - x) * ‖steinScoreTwo (σ⁻¹ • (y - x))‖
      ≤ (σ ^ 2)⁻¹ * |f y| * (K0 * Real.exp (-(1 / (4 * σ ^ 2)) * ‖y‖ ^ 2)) *
          (1 + ‖σ⁻¹ • (y - x)‖ ^ 2) := by gcongr
    _ = (σ ^ 2)⁻¹ * K0 * (|f y| * (1 + ‖σ⁻¹ • (y - x)‖ ^ 2)) *
          Real.exp (-(1 / (4 * σ ^ 2)) * ‖y‖ ^ 2) := by ring
    _ ≤ (σ ^ 2)⁻¹ * K0 * (P2 * (1 + ‖y‖ ^ (k + 2))) *
          Real.exp (-(1 / (4 * σ ^ 2)) * ‖y‖ ^ 2) := by gcongr
    _ = ((σ ^ 2)⁻¹ * K0 * P2) *
          ((1 + ‖y‖ ^ (k + 2)) * Real.exp (-(1 / (4 * σ ^ 2)) * ‖y‖ ^ 2)) := by ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma integrable_one_add_norm_pow_mul_exp {α : ℝ} (hα : 0 < α) (n : ℕ) :
    Integrable (fun y : E ↦ (1 + ‖y‖ ^ n) * Real.exp (-α * ‖y‖ ^ 2)) volume := by
  have hpow : ∀ m : ℕ, Integrable (fun y : E ↦ ‖y‖ ^ m * Real.exp (-α * ‖y‖ ^ 2)) volume :=
    fun m ↦ by
      have hstd := integrable_norm_pow_stdGaussian (E := E) m
      rw [TauCeti.Probability.stdGaussian_eq_withDensity_norm E] at hstd
      have hdens_meas : Measurable (fun y : E ↦ ENNReal.ofReal
          ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) * Real.exp (-‖y‖ ^ 2 / 2))) := by
        fun_prop
      rw [integrable_withDensity_iff hdens_meas (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
        at hstd
      have hc0 : 0 < (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) := by positivity
      have hhalf : Integrable (fun y : E ↦ ‖y‖ ^ m * Real.exp (-‖y‖ ^ 2 / 2)) volume := by
        have h1 : Integrable (fun y : E ↦ (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
            (‖y‖ ^ m * Real.exp (-‖y‖ ^ 2 / 2))) volume :=
          hstd.congr (ae_of_all _ fun y ↦ by
            dsimp only; rw [ENNReal.toReal_ofReal (by positivity)]; ring)
        simpa [inv_mul_cancel_left₀ hc0.ne'] using
          h1.const_mul ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2))⁻¹
      let c : ℝ := Real.sqrt (2 * α)
      have hc : 0 < c := Real.sqrt_pos.mpr (by positivity)
      have hbase := (integrable_comp_smul_iff (volume : Measure E)
        (fun y : E ↦ ‖y‖ ^ m * Real.exp (-‖y‖ ^ 2 / 2)) hc.ne').mpr hhalf
      have hscale : Integrable (fun y : E ↦ c ^ m * (‖y‖ ^ m * Real.exp (-α * ‖y‖ ^ 2))) volume :=
        hbase.congr (ae_of_all _ fun y ↦ by
          dsimp only
          rw [norm_smul, Real.norm_of_nonneg hc.le, mul_pow, mul_pow,
            Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * α)]
          have hexp : -(2 * α * ‖y‖ ^ 2) / 2 = -α * ‖y‖ ^ 2 := by ring
          rw [hexp, mul_assoc])
      simpa [inv_mul_cancel_left₀ (pow_pos hc m).ne'] using hscale.const_mul (c ^ m)⁻¹
  have h0 : Integrable (fun y : E ↦ Real.exp (-α * ‖y‖ ^ 2)) volume := by simpa using hpow 0
  exact (h0.add (hpow n)).congr (ae_of_all _ fun y ↦ by dsimp only [Pi.add_apply]; ring)

private lemma integral_stdGaussian_add_smul_eq_integral_gaussKernel {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {σ : ℝ} (hσ : 0 < σ) (G : E → F) (x : E) :
    ∫ z : E, G (x + σ • z) ∂(stdGaussian E) = ∫ y : E, gaussKernel σ (y - x) • G y := by
  rw [TauCeti.Probability.stdGaussian_eq_withDensity_norm E]
  have hdens_meas : Measurable (fun z : E ↦ ENNReal.ofReal
      ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / 2))) := by
    fun_prop
  rw [integral_withDensity_eq_integral_toReal_smul hdens_meas
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have htoReal : ∀ z : E,
      (ENNReal.ofReal ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-‖z‖ ^ 2 / 2))).toReal • G (x + σ • z) =
      (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) •
        (Real.exp (-‖σ • z‖ ^ 2 / (2 * σ ^ 2)) • G (x + σ • z)) := fun z ↦ by
    rw [ENNReal.toReal_ofReal (by positivity), smul_smul, norm_smul,
      Real.norm_of_nonneg hσ.le, mul_pow]
    congr 2; field_simp [hσ.ne']
  simp_rw [htoReal, integral_smul]
  rw [Measure.integral_comp_smul_of_nonneg (volume : Measure E)
    (fun u : E ↦ Real.exp (-‖u‖ ^ 2 / (2 * σ ^ 2)) • G (x + u)) σ (hR := hσ.le)]
  have hshift : (∫ u : E, Real.exp (-‖u‖ ^ 2 / (2 * σ ^ 2)) • G (x + u)) =
      ∫ y : E, Real.exp (-‖y - x‖ ^ 2 / (2 * σ ^ 2)) • G y := by
    rw [← integral_sub_right_eq_self
      (fun u : E ↦ Real.exp (-‖u‖ ^ 2 / (2 * σ ^ 2)) • G (x + u)) x]
    congr 1; ext y; rw [add_sub_cancel]
  rw [hshift, smul_smul]
  have hconst : (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
      (σ ^ Module.finrank ℝ E)⁻¹ =
      (2 * Real.pi * σ ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2) := by
    have hsq : σ = (σ ^ 2) ^ ((1 : ℝ) / 2) := by rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hσ.le]
    conv_lhs => rw [hsq]
    rw [← Real.rpow_natCast ((σ ^ 2) ^ _), ← Real.rpow_mul (sq_nonneg σ),
      ← Real.rpow_neg (sq_nonneg σ), Real.mul_rpow (by positivity) (sq_nonneg σ)]
    congr 2; ring
  rw [hconst, ← integral_smul]
  congr 1; ext y; simp only [gaussKernel, smul_smul]

private lemma hasFDerivAt_gaussianSmooth_kernel {σ : ℝ} (hσ : 0 < σ) {f : E → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) (hf_poly : HasPolynomialGrowth f) (x₀ : E) :
    HasFDerivAt (PaperLib.Optimization.gaussianSmooth σ f)
      (∫ y, (σ⁻¹ * f y * gaussKernel σ (y - x₀)) • innerSL ℝ (σ⁻¹ • (y - x₀))) x₀ := by
  rw [hasPolynomialGrowth_real_iff] at hf_poly
  obtain ⟨C, k, hC, hf⟩ := hf_poly
  have heq : PaperLib.Optimization.gaussianSmooth σ f =
      fun x ↦ ∫ y, f y * gaussKernel σ (y - x) := funext fun x ↦ by
    rw [PaperLib.Optimization.gaussianSmooth_def,
      integral_stdGaussian_add_smul_eq_integral_gaussKernel hσ f x]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ mul_comm _ _)
  rw [heq]
  let R := ‖x₀‖ + 1
  let K0 := (2 * Real.pi * σ ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
    Real.exp (R ^ 2 / (2 * σ ^ 2))
  let M := σ⁻¹ * K0 * (4 * C * (1 + (2 * (σ⁻¹ * (1 + R))) ^ 1))
  have hint0 : Integrable (fun y ↦ f y * gaussKernel σ (y - x₀)) volume := by
    refine ((integrable_one_add_norm_pow_mul_exp (E := E)
      (by positivity : (0 : ℝ) < 1 / (4 * σ ^ 2)) k).const_mul (C * K0)).mono'
      (hf_meas.fun_mul ((continuous_gaussKernel σ).comp
        (continuous_id.sub continuous_const)).aestronglyMeasurable)
      (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussKernel_nonneg hσ _)]
    have hker := gaussKernel_le_of_norm_le hσ (by linarith : ‖x₀‖ ≤ R) (y := y)
    calc |f y| * gaussKernel σ (y - x₀)
        ≤ (C * (1 + ‖y‖ ^ k)) * (K0 * Real.exp (-(1 / (4 * σ ^ 2)) * ‖y‖ ^ 2)) :=
          mul_le_mul (hf y) hker (gaussKernel_nonneg hσ _) (by positivity)
      _ = (C * K0) * ((1 + ‖y‖ ^ k) * Real.exp (-(1 / (4 * σ ^ 2)) * ‖y‖ ^ 2)) := by ring
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun x y ↦ f y * gaussKernel σ (y - x))
    (F' := fun x y ↦ (σ⁻¹ * f y * gaussKernel σ (y - x)) • innerSL ℝ (σ⁻¹ • (y - x)))
    (s := Metric.ball x₀ 1) (Metric.ball_mem_nhds x₀ zero_lt_one)
    (Eventually.of_forall fun x ↦ hf_meas.fun_mul ((continuous_gaussKernel σ).comp
      (continuous_id.sub continuous_const)).aestronglyMeasurable)
    hint0
    (((hf_meas.const_mul σ⁻¹).fun_mul ((continuous_gaussKernel σ).comp
      (continuous_id.sub continuous_const)).aestronglyMeasurable).fun_smul
      ((innerSL ℝ).continuous.comp
        (continuous_const.smul (continuous_id.sub continuous_const))).aestronglyMeasurable)
    (ae_of_all _ fun y x hx ↦ ?_)
    ((integrable_one_add_norm_pow_mul_exp (E := E)
      (by positivity : (0 : ℝ) < 1 / (4 * σ ^ 2)) (k + 1)).const_mul M)
    (ae_of_all _ fun y x _ ↦ ?_)
  · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr hσ.le),
      abs_of_nonneg (gaussKernel_nonneg hσ _), innerSL_apply_norm]
    exact gradGaussKernel_dom_bound hσ hC (by positivity) hf (norm_le_add_one_of_mem_ball hx)
  · convert (hasFDerivAt_gaussKernel_sub hσ y x).const_mul (f y) using 1
    ext v; simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]; ring

private lemma integrable_gradGaussKernel_mul {σ : ℝ} (hσ : 0 < σ) {f : E → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) (hf_poly : HasPolynomialGrowth f) (x : E) :
    Integrable (fun y ↦ (σ⁻¹ * f y * gaussKernel σ (y - x)) • (σ⁻¹ • (y - x))) volume := by
  rw [hasPolynomialGrowth_real_iff] at hf_poly
  obtain ⟨C, k, hC, hf⟩ := hf_poly
  let R := ‖x‖
  let M := σ⁻¹ * ((2 * Real.pi * σ ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
    Real.exp (R ^ 2 / (2 * σ ^ 2))) * (4 * C * (1 + (2 * (σ⁻¹ * (1 + R))) ^ 1))
  refine ((integrable_one_add_norm_pow_mul_exp (E := E)
    (by positivity : (0 : ℝ) < 1 / (4 * σ ^ 2)) (k + 1)).const_mul M).mono'
    (((hf_meas.const_mul σ⁻¹).fun_mul ((continuous_gaussKernel σ).comp
      (continuous_id.sub continuous_const)).aestronglyMeasurable).fun_smul
      (continuous_const.smul (continuous_id.sub continuous_const)).aestronglyMeasurable)
    (ae_of_all _ fun y ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr hσ.le),
    abs_of_nonneg (gaussKernel_nonneg hσ _)]
  exact gradGaussKernel_dom_bound hσ hC (norm_nonneg x) hf le_rfl

private lemma hasGradientAt_gaussianSmooth_kernel {σ : ℝ} (hσ : 0 < σ) {f : E → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) (hf_poly : HasPolynomialGrowth f) (x : E) :
    HasGradientAt (PaperLib.Optimization.gaussianSmooth σ f)
      (∫ y, (σ⁻¹ * f y * gaussKernel σ (y - x)) • (σ⁻¹ • (y - x))) x := by
  have hfderiv := hasFDerivAt_gaussianSmooth_kernel hσ hf_meas hf_poly x
  rw [hasGradientAt_iff_hasFDerivAt]
  have hint := integrable_gradGaussKernel_mul hσ hf_meas hf_poly x
  have hcomm := (InnerProductSpace.toDual ℝ E).toContinuousLinearMap.integral_comp_comm hint
  convert hfderiv using 1
  change (InnerProductSpace.toDual ℝ E).toContinuousLinearMap _ = _
  rw [← hcomm]; congr 1; ext y
  simp [map_smul, InnerProductSpace.toDual_apply_apply]

/-- **First-order Stein gradient identity (`HasGradientAt`)**: for `σ > 0` and any Lebesgue
measurable function `f : E → ℝ` of polynomial growth, `PaperLib.Optimization.gaussianSmooth σ f`
has gradient `∫ z, steinGradIntegrand σ f x z ∂(stdGaussian E)` at every `x : E`. -/
theorem hasGradientAt_gaussianSmooth {σ : ℝ} (hσ : 0 < σ) {f : E → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) (hf_poly : HasPolynomialGrowth f) (x : E) :
    HasGradientAt (PaperLib.Optimization.gaussianSmooth σ f)
      (∫ z, steinGradIntegrand σ f x z ∂(stdGaussian E)) x := by
  convert hasGradientAt_gaussianSmooth_kernel hσ hf_meas hf_poly x using 1
  have hcov := integral_stdGaussian_add_smul_eq_integral_gaussKernel hσ
    (fun y : E ↦ (σ⁻¹ * f y) • (σ⁻¹ • (y - x))) x
  have hlhs : (fun z : E ↦ (σ⁻¹ * f (x + σ • z)) • (σ⁻¹ • (x + σ • z - x))) =
      steinGradIntegrand σ f x := funext fun z ↦ by
    rw [add_sub_cancel_left, smul_smul (σ⁻¹) σ z, inv_mul_cancel₀ hσ.ne', one_smul]; rfl
  rw [hlhs] at hcov; rw [hcov]
  congr 1; ext y; rw [smul_smul, mul_comm (gaussKernel σ (y - x)), mul_assoc]

/-- **First-order Stein gradient formula**: for `σ > 0` and Lebesgue-measurable `f` of polynomial
growth, `gradient (PaperLib.Optimization.gaussianSmooth σ f) x` equals
`∫ z, steinGradIntegrand σ f x z ∂(stdGaussian E)`. -/
theorem gradient_gaussianSmooth {σ : ℝ} (hσ : 0 < σ) {f : E → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) (hf_poly : HasPolynomialGrowth f) (x : E) :
    gradient (PaperLib.Optimization.gaussianSmooth σ f) x =
      ∫ z, steinGradIntegrand σ f x z ∂(stdGaussian E) :=
  (hasGradientAt_gaussianSmooth hσ hf_meas hf_poly x).gradient

/-- **Antithetic first-order Stein gradient formula**: for `σ > 0` and Lebesgue-measurable `f` of
polynomial growth, `gradient (PaperLib.Optimization.gaussianSmooth σ f) x` equals the symmetric
finite-difference Stein expectation `∫ z, steinGradAntithetic σ f x z ∂(stdGaussian E)`. -/
theorem gradient_gaussianSmooth_eq_antithetic {σ : ℝ} (hσ : 0 < σ) {f : E → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) (hf_poly : HasPolynomialGrowth f) (x : E) :
    gradient (PaperLib.Optimization.gaussianSmooth σ f) x =
      ∫ z, steinGradAntithetic σ f x z ∂(stdGaussian E) := by
  rw [gradient_gaussianSmooth hσ hf_meas hf_poly x]
  have h1 := hf_poly.integrable_steinGradIntegrand hf_meas σ x
  have h2 := integrable_comp_neg_stdGaussian h1
  simp_rw [steinGradAntithetic_eq_half_add_neg]
  rw [integral_smul, integral_add h1 h2, integral_comp_neg_stdGaussian (steinGradIntegrand σ f x),
    ← two_smul ℝ, smul_smul]
  norm_num

private lemma hasFDerivAt_gradient_gaussianSmooth_kernel {σ : ℝ} (hσ : 0 < σ) {f : E → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) (hf_poly : HasPolynomialGrowth f) (x₀ : E) :
    HasFDerivAt (gradient (PaperLib.Optimization.gaussianSmooth σ f))
      (∫ y, ((σ ^ 2)⁻¹ * f y * gaussKernel σ (y - x₀)) • steinScoreTwo (σ⁻¹ • (y - x₀))) x₀ := by
  have hgrad : gradient (PaperLib.Optimization.gaussianSmooth σ f) =
      fun x ↦ ∫ y, (σ⁻¹ * f y * gaussKernel σ (y - x)) • (σ⁻¹ • (y - x)) :=
    funext fun x ↦ (hasGradientAt_gaussianSmooth_kernel hσ hf_meas hf_poly x).gradient
  rw [hgrad]
  have hpoly' := hf_poly
  rw [hasPolynomialGrowth_real_iff] at hpoly'
  obtain ⟨C, k, hC, hf⟩ := hpoly'
  let R := ‖x₀‖ + 1
  let M := (σ ^ 2)⁻¹ *
    ((2 * Real.pi * σ ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2) * Real.exp (R ^ 2 / (2 * σ ^ 2))) *
    (4 * C * (1 + (2 * (σ⁻¹ * (1 + R))) ^ 2))
  have hmeas_g : ∀ x : E, AEStronglyMeasurable
      (fun y ↦ (σ⁻¹ * f y * gaussKernel σ (y - x)) • (σ⁻¹ • (y - x))) volume := fun x ↦
    (((hf_meas.const_mul σ⁻¹).fun_mul ((continuous_gaussKernel σ).comp
      (continuous_id.sub continuous_const)).aestronglyMeasurable).fun_smul
      (continuous_const.smul (continuous_id.sub continuous_const)).aestronglyMeasurable)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun x y ↦ (σ⁻¹ * f y * gaussKernel σ (y - x)) • (σ⁻¹ • (y - x)))
    (F' := fun x y ↦ ((σ ^ 2)⁻¹ * f y * gaussKernel σ (y - x)) • steinScoreTwo (σ⁻¹ • (y - x)))
    (s := Metric.ball x₀ 1) (Metric.ball_mem_nhds x₀ zero_lt_one)
    (Eventually.of_forall hmeas_g)
    (integrable_gradGaussKernel_mul hσ hf_meas hf_poly x₀)
    (((hf_meas.const_mul (σ ^ 2)⁻¹).fun_mul ((continuous_gaussKernel σ).comp
      (continuous_id.sub continuous_const)).aestronglyMeasurable).fun_smul
      (continuous_steinScoreTwo.comp
        (continuous_const.smul (continuous_id.sub continuous_const))).aestronglyMeasurable)
    (ae_of_all _ fun y x hx ↦
      hessGaussKernel_dom_bound hσ hC (by positivity) hf (norm_le_add_one_of_mem_ball hx))
    ((integrable_one_add_norm_pow_mul_exp (E := E)
      (by positivity : (0 : ℝ) < 1 / (4 * σ ^ 2)) (k + 2)).const_mul M)
    (ae_of_all _ fun y x _ ↦ ?_)
  have hmul : (fun x' : E ↦ (σ⁻¹ * f y * gaussKernel σ (y - x')) • (σ⁻¹ • (y - x'))) =
      fun x' : E ↦ f y • ((σ⁻¹ * gaussKernel σ (y - x')) • (σ⁻¹ • (y - x'))) :=
    funext fun x' ↦ by symm; rw [smul_smul]; congr 1; ring
  rw [hmul]
  refine ((hasFDerivAt_gradGaussKernel_sub hσ y x).const_smul (f y)).congr_fderiv ?_
  rw [smul_smul]; congr 1; ring

/-- **Second-order Stein Hessian identity (`HasFDerivAt` of `gradient`)**: for `σ > 0` and any
Lebesgue-measurable function `f : E → ℝ` of polynomial growth,
`gradient (PaperLib.Optimization.gaussianSmooth σ f)` has Fréchet derivative
`∫ z, steinHessianIntegrand σ f x z ∂(stdGaussian E)` at every `x : E`. -/
theorem hasFDerivAt_gradient_gaussianSmooth {σ : ℝ} (hσ : 0 < σ) {f : E → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) (hf_poly : HasPolynomialGrowth f) (x : E) :
    HasFDerivAt (gradient (PaperLib.Optimization.gaussianSmooth σ f))
      (∫ z, steinHessianIntegrand σ f x z ∂(stdGaussian E)) x := by
  convert hasFDerivAt_gradient_gaussianSmooth_kernel hσ hf_meas hf_poly x using 1
  have hcov := integral_stdGaussian_add_smul_eq_integral_gaussKernel hσ
    (fun y : E ↦ (σ ^ 2)⁻¹ • (f y • steinScoreTwo (σ⁻¹ • (y - x)))) x
  have hlhs : (fun z : E ↦ (σ ^ 2)⁻¹ • (f (x + σ • z) • steinScoreTwo (σ⁻¹ • (x + σ • z - x)))) =
      steinHessianIntegrand σ f x := funext fun z ↦ by
    rw [add_sub_cancel_left, smul_smul (σ⁻¹) σ z, inv_mul_cancel₀ hσ.ne', one_smul]; rfl
  rw [hlhs] at hcov; rw [hcov]
  congr 1; ext y v
  simp only [smul_apply]
  rw [smul_smul, smul_smul]
  congr 1; ring

/-- **Second-order Stein Hessian operator formula**: for `σ > 0` and Lebesgue-measurable `f` of
polynomial growth, `TauCeti.hessianOperator (PaperLib.Optimization.gaussianSmooth σ f) x` equals
`∫ z, steinHessianIntegrand σ f x z ∂(stdGaussian E)`. -/
theorem hessianOperator_gaussianSmooth {σ : ℝ} (hσ : 0 < σ) {f : E → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) (hf_poly : HasPolynomialGrowth f) (x : E) :
    TauCeti.hessianOperator (PaperLib.Optimization.gaussianSmooth σ f) x =
      ∫ z, steinHessianIntegrand σ f x z ∂(stdGaussian E) := by
  rw [← TauCeti.fderiv_gradient]
  exact (hasFDerivAt_gradient_gaussianSmooth hσ hf_meas hf_poly x).fderiv

/-- **Antithetic control-variate second-order Stein Hessian operator formula**: for `σ > 0` and
Lebesgue-measurable `f` of polynomial growth,
`TauCeti.hessianOperator (PaperLib.Optimization.gaussianSmooth σ f) x` equals
`∫ z, steinHessianAntithetic σ f x z ∂(stdGaussian E)`. -/
theorem hessianOperator_gaussianSmooth_eq_antithetic {σ : ℝ} (hσ : 0 < σ) {f : E → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) (hf_poly : HasPolynomialGrowth f) (x : E) :
    TauCeti.hessianOperator (PaperLib.Optimization.gaussianSmooth σ f) x =
      ∫ z, steinHessianAntithetic σ f x z ∂(stdGaussian E) := by
  rw [hessianOperator_gaussianSmooth hσ hf_meas hf_poly x]
  have h1 := hf_poly.integrable_steinHessianIntegrand hf_meas σ x
  have h2 := integrable_comp_neg_stdGaussian h1
  have h12 : Integrable (fun z ↦ (1 / 2 : ℝ) •
      (steinHessianIntegrand σ f x z + steinHessianIntegrand σ f x (-z))) (stdGaussian E) :=
    (h1.fun_add h2).smul (1 / 2 : ℝ)
  have h3 : Integrable (fun z ↦ ((σ ^ 2)⁻¹ * f x) • steinScoreTwo z) (stdGaussian E) :=
    (integrable_steinScoreTwo_stdGaussian (E := E)).smul ((σ ^ 2)⁻¹ * f x)
  simp_rw [steinHessianAntithetic_eq_decomp]
  rw [integral_sub h12 h3, integral_smul, integral_add h1 h2,
    integral_comp_neg_stdGaussian (steinHessianIntegrand σ f x), integral_smul,
    integral_steinScoreTwo_stdGaussian, smul_zero, sub_zero, ← two_smul ℝ, smul_smul]
  norm_num

/-- **Orthonormal-basis Stein Hessian matrix formula**: for `σ > 0`, any orthonormal basis `b`, and
any Lebesgue-measurable `f` of polynomial growth, entry `(i, j)` of
`TauCeti.hessianMatrix b (PaperLib.Optimization.gaussianSmooth σ f) x` equals the coordinate
second-order Stein expectation. -/
theorem hessianMatrix_gaussianSmooth {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ E) {σ : ℝ} (hσ : 0 < σ) {f : E → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) (hf_poly : HasPolynomialGrowth f)
    (x : E) (i j : ι) :
    TauCeti.hessianMatrix b (PaperLib.Optimization.gaussianSmooth σ f) x i j =
      (σ ^ 2)⁻¹ * ∫ z, f (x + σ • z) *
        (⟪z, b i⟫_ℝ * ⟪z, b j⟫_ℝ - if i = j then 1 else 0) ∂(stdGaussian E) := by
  rw [TauCeti.hessianMatrix_apply, ← TauCeti.inner_hessianOperator_left, real_inner_comm,
    hessianOperator_gaussianSmooth hσ hf_meas hf_poly x]
  let L : (E →L[ℝ] E) →L[ℝ] ℝ := (innerSL ℝ (b i)).comp (ContinuousLinearMap.apply ℝ E (b j))
  have hcomm := (L.integral_comp_comm (hf_poly.integrable_steinHessianIntegrand hf_meas σ x)).symm
  change L _ = _
  rw [hcomm, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    innerSL_apply_apply, steinHessianIntegrand_def, smul_apply, real_inner_smul_right,
    inner_steinScoreTwo_apply, orthonormal_iff_ite.mp b.orthonormal i j]

/-- **Antithetic orthonormal-basis Stein Hessian matrix formula**: for `σ > 0`, any orthonormal
basis `b`, and any Lebesgue-measurable `f` of polynomial growth, entry `(i, j)` of
`TauCeti.hessianMatrix b (PaperLib.Optimization.gaussianSmooth σ f) x` equals the antithetic
control-variate coordinate Stein expectation. -/
theorem hessianMatrix_gaussianSmooth_eq_antithetic {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ E) {σ : ℝ} (hσ : 0 < σ) {f : E → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) (hf_poly : HasPolynomialGrowth f)
    (x : E) (i j : ι) :
    TauCeti.hessianMatrix b (PaperLib.Optimization.gaussianSmooth σ f) x i j =
      (2 * σ ^ 2)⁻¹ * ∫ z, (f (x + σ • z) + f (x - σ • z) - 2 * f x) *
        (⟪z, b i⟫_ℝ * ⟪z, b j⟫_ℝ - if i = j then 1 else 0) ∂(stdGaussian E) := by
  rw [TauCeti.hessianMatrix_apply, ← TauCeti.inner_hessianOperator_left, real_inner_comm,
    hessianOperator_gaussianSmooth_eq_antithetic hσ hf_meas hf_poly x]
  let L : (E →L[ℝ] E) →L[ℝ] ℝ := (innerSL ℝ (b i)).comp (ContinuousLinearMap.apply ℝ E (b j))
  have hcomm := (L.integral_comp_comm (hf_poly.integrable_steinHessianAntithetic hf_meas σ x)).symm
  change L _ = _
  rw [hcomm, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    innerSL_apply_apply, steinHessianAntithetic_def, smul_apply, real_inner_smul_right,
    inner_steinScoreTwo_apply, orthonormal_iff_ite.mp b.orthonormal i j]

private lemma contDiff_one_gradient_gaussianSmooth {σ : ℝ} (hσ : 0 < σ) {f : E → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) (hf_poly : HasPolynomialGrowth f) :
    ContDiff ℝ 1 (gradient (PaperLib.Optimization.gaussianSmooth σ f)) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun x ↦
    (hasFDerivAt_gradient_gaussianSmooth_kernel hσ hf_meas hf_poly x).differentiableAt, ?_⟩
  have hfderiv_eq : fderiv ℝ (gradient (PaperLib.Optimization.gaussianSmooth σ f)) =
      fun x ↦ ∫ y, ((σ ^ 2)⁻¹ * f y * gaussKernel σ (y - x)) • steinScoreTwo (σ⁻¹ • (y - x)) :=
    funext fun x ↦ (hasFDerivAt_gradient_gaussianSmooth_kernel hσ hf_meas hf_poly x).fderiv
  rw [hfderiv_eq, continuous_iff_continuousAt]
  rw [hasPolynomialGrowth_real_iff] at hf_poly
  obtain ⟨C, k, hC, hf⟩ := hf_poly
  intro x₀
  let R := ‖x₀‖ + 1
  let M := (σ ^ 2)⁻¹ *
    ((2 * Real.pi * σ ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2) * Real.exp (R ^ 2 / (2 * σ ^ 2))) *
    (4 * C * (1 + (2 * (σ⁻¹ * (1 + R))) ^ 2))
  have hmeas_H : ∀ x : E, AEStronglyMeasurable
      (fun y ↦ ((σ ^ 2)⁻¹ * f y * gaussKernel σ (y - x)) • steinScoreTwo (σ⁻¹ • (y - x)))
      volume := fun x ↦
    (((hf_meas.const_mul (σ ^ 2)⁻¹).fun_mul ((continuous_gaussKernel σ).comp
      (continuous_id.sub continuous_const)).aestronglyMeasurable).fun_smul
      (continuous_steinScoreTwo.comp
        (continuous_const.smul (continuous_id.sub continuous_const))).aestronglyMeasurable)
  refine continuousAt_of_dominated
    (F := fun x y ↦ ((σ ^ 2)⁻¹ * f y * gaussKernel σ (y - x)) • steinScoreTwo (σ⁻¹ • (y - x)))
    (bound := fun y ↦ M * ((1 + ‖y‖ ^ (k + 2)) * Real.exp (-(1 / (4 * σ ^ 2)) * ‖y‖ ^ 2)))
    (Eventually.of_forall hmeas_H) ?_
    ((integrable_one_add_norm_pow_mul_exp (E := E)
      (by positivity : (0 : ℝ) < 1 / (4 * σ ^ 2)) (k + 2)).const_mul M)
    (ae_of_all _ fun y ↦ ?_)
  · filter_upwards [Metric.ball_mem_nhds x₀ zero_lt_one] with x hx
    exact ae_of_all _ fun y ↦
      hessGaussKernel_dom_bound hσ hC (by positivity) hf (norm_le_add_one_of_mem_ball hx)
  · refine Continuous.continuousAt ?_
    exact (continuous_const.mul
      ((continuous_gaussKernel σ).comp (continuous_const.sub continuous_id))).smul
      (continuous_steinScoreTwo.comp (continuous_const.smul (continuous_const.sub continuous_id)))

/-- **$C^2$ regularity of multivariate Gaussian smoothing**: for `σ > 0` and any Lebesgue-measurable
function `f : E → ℝ` of polynomial growth, `PaperLib.Optimization.gaussianSmooth σ f` is
`ContDiff ℝ 2` on `E`. -/
theorem contDiff_two_gaussianSmooth {σ : ℝ} (hσ : 0 < σ) {f : E → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) (hf_poly : HasPolynomialGrowth f) :
    ContDiff ℝ 2 (PaperLib.Optimization.gaussianSmooth σ f) := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_fderiv]
  have hdiff : Differentiable ℝ (PaperLib.Optimization.gaussianSmooth σ f) :=
    fun x ↦ (hasGradientAt_gaussianSmooth hσ hf_meas hf_poly x).differentiableAt
  have hfderiv_eq : fderiv ℝ (PaperLib.Optimization.gaussianSmooth σ f) =
      ⇑(InnerProductSpace.toDual ℝ E).toContinuousLinearEquiv ∘
        gradient (PaperLib.Optimization.gaussianSmooth σ f) := by
    ext x v; simp [Function.comp_apply, gradient]
  refine ⟨hdiff, by simp, ?_⟩
  rw [hfderiv_eq]
  exact (InnerProductSpace.toDual ℝ E).toContinuousLinearEquiv.contDiff.comp
    (contDiff_one_gradient_gaussianSmooth hσ hf_meas hf_poly)

/-- **Vanilla Stein Laplacian formula**: for `σ > 0` and any Lebesgue-measurable `f : E → ℝ` of
polynomial growth, `Laplacian.laplacian (PaperLib.Optimization.gaussianSmooth σ f) x` equals
`∫ z, steinLaplacianIntegrand σ f x z ∂(stdGaussian E)`. -/
theorem laplacian_gaussianSmooth {σ : ℝ} (hσ : 0 < σ) {f : E → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) (hf_poly : HasPolynomialGrowth f) (x : E) :
    Laplacian.laplacian (PaperLib.Optimization.gaussianSmooth σ f) x =
      ∫ z, steinLaplacianIntegrand σ f x z ∂(stdGaussian E) := by
  rw [TauCeti.laplacian_eq_trace_fderiv_gradient, TauCeti.fderiv_gradient, ← traceCLM_apply,
    hessianOperator_gaussianSmooth hσ hf_meas hf_poly x,
    ← (traceCLM (E := E)).integral_comp_comm (hf_poly.integrable_steinHessianIntegrand hf_meas σ x)]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only
  rw [steinHessianIntegrand_def, steinLaplacianIntegrand_def, map_smul, map_smul, traceCLM_apply,
    trace_steinScoreTwo, smul_eq_mul, smul_eq_mul]

/-- **Antithetic control-variate Stein Laplacian formula**: for `σ > 0` and any Lebesgue-measurable
`f : E → ℝ` of polynomial growth,
`Laplacian.laplacian (PaperLib.Optimization.gaussianSmooth σ f) x` equals
`∫ z, steinLaplacianAntithetic σ f x z ∂(stdGaussian E)`. -/
theorem laplacian_gaussianSmooth_eq_antithetic {σ : ℝ} (hσ : 0 < σ) {f : E → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) (hf_poly : HasPolynomialGrowth f) (x : E) :
    Laplacian.laplacian (PaperLib.Optimization.gaussianSmooth σ f) x =
      ∫ z, steinLaplacianAntithetic σ f x z ∂(stdGaussian E) := by
  rw [TauCeti.laplacian_eq_trace_fderiv_gradient, TauCeti.fderiv_gradient, ← traceCLM_apply,
    hessianOperator_gaussianSmooth_eq_antithetic hσ hf_meas hf_poly x,
    ← (traceCLM (E := E)).integral_comp_comm
      (hf_poly.integrable_steinHessianAntithetic hf_meas σ x)]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only
  rw [steinHessianAntithetic_def, steinLaplacianAntithetic_def, map_smul, map_smul, traceCLM_apply,
    trace_steinScoreTwo, smul_eq_mul, smul_eq_mul]

end SteinDerivatives

/-! ### 6. Variance reduction and `[Nontrivial E]` sharpness witnesses -/

section VarianceReductionAndWitnesses

section AlgebraicAnnihilation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Constant-shift invariance of `steinGradAntithetic`. -/
theorem steinGradAntithetic_add_const (σ : ℝ) (f : E → ℝ) (c : ℝ) (x z : E) :
    steinGradAntithetic σ (fun y ↦ f y + c) x z = steinGradAntithetic σ f x z := by
  simp

/-- On any constant function `y ↦ c`, the antithetic gradient integrand vanishes identically. -/
theorem steinGradAntithetic_const (σ : ℝ) (c : ℝ) (x z : E) :
    steinGradAntithetic σ (fun _ : E ↦ c) x z = 0 := by
  simp

/-- Affine-shift invariance of `steinHessianAntithetic`: adding `y ↦ c + ⟪v, y⟫_ℝ` leaves the
antithetic control-variate Hessian integrand unchanged. -/
@[simp]
theorem steinHessianAntithetic_add_affine (σ : ℝ) (f : E → ℝ) (c : ℝ) (v x z : E) :
    steinHessianAntithetic σ (fun y ↦ f y + (c + ⟪v, y⟫_ℝ)) x z =
      steinHessianAntithetic σ f x z := by
  have hdiff : (f (x + σ • z) + (c + ⟪v, x + σ • z⟫_ℝ)) +
      (f (x - σ • z) + (c + ⟪v, x - σ • z⟫_ℝ)) - 2 * (f x + (c + ⟪v, x⟫_ℝ)) =
      f (x + σ • z) + f (x - σ • z) - 2 * f x := by
    rw [inner_add_right, inner_sub_right, real_inner_smul_right]; ring
  rw [steinHessianAntithetic_def, steinHessianAntithetic_def, hdiff]

/-- Every affine function `y ↦ c + ⟪v, y⟫_ℝ` is annihilated pointwise by
`steinHessianAntithetic`. -/
@[simp]
theorem steinHessianAntithetic_const_add_inner (σ : ℝ) (c : ℝ) (v x z : E) :
    steinHessianAntithetic σ (fun y ↦ c + ⟪v, y⟫_ℝ) x z = 0 := by
  have h := steinHessianAntithetic_add_affine σ (fun _ ↦ 0) c v x z
  simp only [zero_add] at h
  rw [h, steinHessianAntithetic_def]
  simp

@[simp]
theorem steinHessianAntithetic_const (σ : ℝ) (c : ℝ) (x z : E) :
    steinHessianAntithetic σ (fun _ : E ↦ c) x z = 0 := by
  simpa using steinHessianAntithetic_const_add_inner σ c 0 x z

/-- Affine-shift invariance of `steinLaplacianAntithetic`: adding `y ↦ c + ⟪v, y⟫_ℝ` leaves the
antithetic control-variate Laplacian integrand unchanged. -/
theorem steinLaplacianAntithetic_add_affine (σ : ℝ) (f : E → ℝ) (c : ℝ) (v x z : E) :
    steinLaplacianAntithetic σ (fun y ↦ f y + (c + ⟪v, y⟫_ℝ)) x z =
      steinLaplacianAntithetic σ f x z := by
  have hdiff : (f (x + σ • z) + (c + ⟪v, x + σ • z⟫_ℝ)) +
      (f (x - σ • z) + (c + ⟪v, x - σ • z⟫_ℝ)) - 2 * (f x + (c + ⟪v, x⟫_ℝ)) =
      f (x + σ • z) + f (x - σ • z) - 2 * f x := by
    rw [inner_add_right, inner_sub_right, real_inner_smul_right]; ring
  rw [steinLaplacianAntithetic_def, steinLaplacianAntithetic_def, hdiff]

/-- Every affine function `y ↦ c + ⟪v, y⟫_ℝ` is annihilated pointwise by
`steinLaplacianAntithetic`. -/
theorem steinLaplacianAntithetic_const_add_inner (σ : ℝ) (c : ℝ) (v x z : E) :
    steinLaplacianAntithetic σ (fun y ↦ c + ⟪v, y⟫_ℝ) x z = 0 := by
  have h := steinLaplacianAntithetic_add_affine σ (fun _ ↦ 0) c v x z
  simp only [zero_add] at h
  rw [h, steinLaplacianAntithetic_def]
  simp

/-- On any constant function `y ↦ c`, the antithetic Laplacian integrand vanishes identically. -/
theorem steinLaplacianAntithetic_const (σ : ℝ) (c : ℝ) (x z : E) :
    steinLaplacianAntithetic σ (fun _ : E ↦ c) x z = 0 := by
  simpa using steinLaplacianAntithetic_const_add_inner σ c 0 x z

end AlgebraicAnnihilation

section Moments

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Second moment of `steinGradIntegrand` on a constant function `y ↦ c`:
`∫ ‖steinGradIntegrand σ (fun _ ↦ c) x z‖ ^ 2 dγ = (c ^ 2 / σ ^ 2) * finrank ℝ E`. -/
theorem integral_norm_sq_steinGradIntegrand_const (σ : ℝ) (c : ℝ) (x : E) :
    ∫ z : E, ‖steinGradIntegrand σ (fun _ : E ↦ c) x z‖ ^ 2 ∂(stdGaussian E) =
      (c ^ 2 / σ ^ 2) * (Module.finrank ℝ E : ℝ) := by
  have hpt : ∀ z : E, ‖steinGradIntegrand σ (fun _ : E ↦ c) x z‖ ^ 2 =
      (c ^ 2 / σ ^ 2) * ‖z‖ ^ 2 := fun z ↦ by
    rw [steinGradIntegrand_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; ring
  simp_rw [hpt, integral_const_mul, TauCeti.Probability.integral_norm_sq_stdGaussian]

/-- `[Nontrivial E]` sharpness witness: on `y ↦ c` (`c ≠ 0`) at scale `σ > 0`, `steinGradIntegrand`
has strictly positive second moment `(c ^ 2 / σ ^ 2) * d > 0` despite estimating `0`, whereas
`steinGradAntithetic` vanishes identically. -/
theorem integral_norm_sq_steinGradIntegrand_const_pos [Nontrivial E] {σ c : ℝ}
    (hσ : 0 < σ) (hc : c ≠ 0) (x : E) :
    0 < ∫ z : E, ‖steinGradIntegrand σ (fun _ : E ↦ c) x z‖ ^ 2 ∂(stdGaussian E) := by
  rw [integral_norm_sq_steinGradIntegrand_const]
  exact mul_pos (div_pos (sq_pos_of_ne_zero hc) (sq_pos_of_pos hσ))
    (Nat.cast_pos.mpr Module.finrank_pos)

/-- Second moment of `steinLaplacianIntegrand` on a constant function `y ↦ c`:
`∫ (steinLaplacianIntegrand σ (fun _ ↦ c) x z) ^ 2 dγ = 2 * (c ^ 2 / σ ^ 4) * finrank ℝ E`. -/
theorem integral_sq_steinLaplacianIntegrand_const (σ : ℝ) (c : ℝ) (x : E) :
    ∫ z : E, (steinLaplacianIntegrand σ (fun _ : E ↦ c) x z) ^ 2 ∂(stdGaussian E) =
      2 * (c ^ 2 / σ ^ 4) * (Module.finrank ℝ E : ℝ) := by
  have hpt : ∀ z : E, (steinLaplacianIntegrand σ (fun _ : E ↦ c) x z) ^ 2 =
      (c ^ 2 / σ ^ 4) * (‖z‖ ^ 2 - (Module.finrank ℝ E : ℝ)) ^ 2 := fun z ↦ by
    rw [steinLaplacianIntegrand_apply]; ring
  simp_rw [hpt, integral_const_mul, integral_sq_norm_sq_sub_finrank_stdGaussian]
  ring

/-- `[Nontrivial E]` sharpness witness: on `y ↦ c` (`c ≠ 0`) at scale `σ > 0`,
`steinLaplacianIntegrand` has strictly positive second moment `2 * (c ^ 2 / σ ^ 4) * d > 0`
despite estimating `0`, whereas `steinLaplacianAntithetic` vanishes on all affine functions. -/
theorem integral_sq_steinLaplacianIntegrand_const_pos [Nontrivial E] {σ c : ℝ}
    (hσ : 0 < σ) (hc : c ≠ 0) (x : E) :
    0 < ∫ z : E, (steinLaplacianIntegrand σ (fun _ : E ↦ c) x z) ^ 2 ∂(stdGaussian E) := by
  rw [integral_sq_steinLaplacianIntegrand_const]
  have hd : 0 < (Module.finrank ℝ E : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hcs : 0 < c ^ 2 / σ ^ 4 := div_pos (sq_pos_of_ne_zero hc) (pow_pos hσ 4)
  positivity

end Moments

end VarianceReductionAndWitnesses

end ProbabilityTheory
