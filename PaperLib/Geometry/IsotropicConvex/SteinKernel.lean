module

public import PaperLib.Geometry.IsotropicConvex.LogConcaveIsotropic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Moments.Covariance.Basic
public import TauCeti.Probability.Moments.Covariance.InfiniteMeasure

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Basic
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Linear
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Centered/Isotropic Measures, Stein Kernels, Third-Moment Tensors, and Thin-Shell Sharpness

Coordinate-free, proved under standard Lean axioms theory of centered and probabilistically
isotropic probability
measures, exact Gaussian quadratic variance, the product centered exponential sharpness witness,
the $H^{-1}$ seminorm, Stein kernels, third-moment matrices $\mathbb{E}[\langle X, \theta\rangle
X \otimes X]$, and canonical (under standard Lean axioms) external-pillar interfaces for thin-shell
and
stochastic-localization gauge comparison estimates.

## Main declarations

- `MeasureTheory.IsCenteredMeasure`, `MeasureTheory.measureCovarianceOp`,
  `MeasureTheory.toMatrix_measureCovarianceOp_eq_covMatrix`,
  `MeasureTheory.measureCovarianceOp_uniformBodyMeasure`, `MeasureTheory.IsProbIsotropicMeasure`,
  `MeasureTheory.IsProbIsotropicMeasure.integral_norm_sq`,
  `MeasureTheory.isProbIsotropicMeasure_stdGaussian`,
  `MeasureTheory.isProbIsotropicMeasure_uniformBodyMeasure_iff`.
- `ProbabilityTheory.variance_norm_sq_linearMap_stdGaussian`.
- `MeasureTheory.centeredExpMeasure1D`, `MeasureTheory.centeredExpMeasure`,
  `MeasureTheory.isLogConcaveMeasure_centeredExpMeasure`,
  `MeasureTheory.isProbIsotropicMeasure_centeredExpMeasure`,
  `MeasureTheory.variance_weighted_norm_sq_centeredExpMeasure`,
  `MeasureTheory.variance_norm_sq_diag_centeredExpMeasure`,
  `MeasureTheory.variance_norm_sq_centeredExpMeasure`.
- `MeasureTheory.hMinusOneNormSq`, `MeasureTheory.hMinusOneNormSq_const_mul`,
  `MeasureTheory.IsSteinKernel`, `MeasureTheory.IsSteinKernel.hMinusOneNormSq_coord_le`,
  `MeasureTheory.IsSteinKernel.sum_hMinusOneNormSq_le`,
  `MeasureTheory.isSteinKernel_id_stdGaussian`, `MeasureTheory.not_isSteinKernel_zero_stdGaussian`.
- `MeasureTheory.thirdMomentMatrix`, `MeasureTheory.thirdMomentMatrix_stdGaussian`,
  `MeasureTheory.hsNormSq_thirdMomentMatrix_eq_integral`,
  `MeasureTheory.sum_hsNormSq_thirdMomentMatrix_eq_integral_inner_cube`,
  `MeasureTheory.thirdMomentParam`.
- Canonical external-pillar interfaces: `MeasureTheory.HasLogConcaveHMinusOne`,
  `MeasureTheory.HasLogConcaveHMinusOne.variance_norm_sq_le`,
  `MeasureTheory.HasLogConcaveSteinKernelBound`, `MeasureTheory.HasAnisotropicThinShellBound`,
  `MeasureTheory.hasAnisotropicThinShellBound_of_hMinusOne_and_steinKernel`,
  `MeasureTheory.not_hasAnisotropicThinShellBound_of_lt_eight`,
  `MeasureTheory.HasStochasticLocGaugeComparison`.

## References

* Jinshuo Dong, Weijie J. Su, Linjun Zhang, *A Central Limit Theorem for Differentially Private
  Query Answering*, arXiv:2103.08721 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

/-! ### 1. Centered Measures, Measure Covariance Operator, and Probabilistic Isotropy -/

namespace MeasureTheory

private lemma integrable_norm_pow_of_memLp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} {k : ℕ} (hk : k ≠ 0) (hμ : MemLp (id : E → E) k μ) :
    Integrable (fun x : E ↦ ‖x‖ ^ k) μ := by
  have hk' : (k : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hk
  simpa [ENNReal.toReal_natCast, Real.rpow_natCast] using
    (integrable_norm_rpow_iff aestronglyMeasurable_id hk' (ENNReal.natCast_ne_top k)).mpr hμ

section CenteredDef
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- A measure $\mu$ on $E$ is **centered** if it is a probability measure with integrable identity
and mean zero: $\int x\,d\mu(x) = 0$. -/
def IsCenteredMeasure (μ : Measure E) : Prop :=
  IsProbabilityMeasure μ ∧ Integrable (id : E → E) μ ∧ ∫ x, x ∂μ = 0

/-- Definitional unfolding of `MeasureTheory.IsCenteredMeasure`. -/
theorem isCenteredMeasure_def (μ : Measure E) :
    IsCenteredMeasure μ ↔ IsProbabilityMeasure μ ∧ Integrable (id : E → E) μ ∧ ∫ x, x ∂μ = 0 :=
  Iff.rfl

@[simp, grind =]
theorem isCenteredMeasure_iff {μ : Measure E} :
    IsCenteredMeasure μ ↔ IsProbabilityMeasure μ ∧ Integrable (id : E → E) μ ∧ ∫ x, x ∂μ = 0 :=
  Iff.rfl

theorem IsCenteredMeasure.isProbabilityMeasure {μ : Measure E} (hμ : IsCenteredMeasure μ) :
    IsProbabilityMeasure μ := hμ.1

theorem IsCenteredMeasure.integrable_id {μ : Measure E} (hμ : IsCenteredMeasure μ) :
    Integrable (id : E → E) μ := hμ.2.1

theorem IsCenteredMeasure.integral_id {μ : Measure E} (hμ : IsCenteredMeasure μ) :
    ∫ x, x ∂μ = 0 := hμ.2.2

end CenteredDef

section CenteredAndIsotropic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [BorelSpace E] in
/-- Every linear functional has mean zero under a centered measure. -/
theorem IsCenteredMeasure.integral_inner {μ : Measure E} (hμ : IsCenteredMeasure μ) (v : E) :
    ∫ x, ⟪x, v⟫ ∂μ = 0 := by
  simpa [innerSL_apply_apply, real_inner_comm, hμ.integral_id] using
    (innerSL ℝ v).integral_comp_comm hμ.integrable_id

/-- Linear pushforward preserves centered probability measures. -/
theorem IsCenteredMeasure.map_linearMap {μ : Measure E} (hμ : IsCenteredMeasure μ)
    (T : E →ₗ[ℝ] E) : IsCenteredMeasure (μ.map T) := by
  let Tc := T.toContinuousLinearMap
  have hm : AEMeasurable T μ := Tc.continuous.measurable.aemeasurable
  refine ⟨(Measure.isProbabilityMeasure_map_iff hm).mpr hμ.isProbabilityMeasure,
    (integrable_map_measure aestronglyMeasurable_id hm).mpr (Tc.integrable_comp hμ.integrable_id),
    ?_⟩
  rw [show (∫ x, x ∂μ.map T) = ∫ x, id x ∂μ.map T from rfl,
    integral_map hm aestronglyMeasurable_id]
  simpa [Tc, hμ.integral_id] using Tc.integral_comp_comm hμ.integrable_id

private lemma integrable_inner_smul_of_memLp_two {μ : Measure E} (hμ : MemLp (id : E → E) 2 μ)
    (v : E) : Integrable (fun x : E ↦ ⟪x, v⟫ • x) μ := by
  refine ((integrable_norm_pow_of_memLp two_ne_zero hμ).const_mul ‖v‖).mono' (by fun_prop)
    (ae_of_all _ fun x ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs]
  calc |⟪x, v⟫| * ‖x‖ ≤ (‖x‖ * ‖v‖) * ‖x‖ :=
        mul_le_mul_of_nonneg_right (abs_real_inner_le_norm x v) (norm_nonneg x)
    _ = ‖v‖ * ‖x‖ ^ 2 := by ring

/-- The **second-moment (covariance) operator** $\Sigma_\mu(v) = \int \langle x, v\rangle x\,d\mu$
of a measure $\mu$ on $E$ with finite second moment (zero otherwise). -/
def measureCovarianceOp (μ : Measure E) : E →ₗ[ℝ] E := by
  classical
  exact if h : MemLp (id : E → E) 2 μ then
    { toFun := fun v ↦ ∫ x, ⟪x, v⟫ • x ∂μ
      map_add' := fun u v ↦ by
        simp_rw [inner_add_right, add_smul]
        exact integral_add (integrable_inner_smul_of_memLp_two h u)
          (integrable_inner_smul_of_memLp_two h v)
      map_smul' := fun c v ↦ by
        simp only [inner_smul_right, RingHom.id_apply]; simp_rw [mul_smul]; rw [integral_smul] }
  else 0

/-- Definitional unfolding of `MeasureTheory.measureCovarianceOp`. -/
theorem measureCovarianceOp_def (μ : Measure E) (hμ : MemLp (id : E → E) 2 μ) (v : E) :
    measureCovarianceOp μ v = ∫ x, ⟪x, v⟫ • x ∂μ := by classical simp [measureCovarianceOp, hμ]

/-- Bilinear form of `measureCovarianceOp`: $\langle \Sigma_\mu v, w\rangle = \int \langle x, v
\rangle \langle x, w\rangle\,d\mu$. -/
theorem inner_measureCovarianceOp {μ : Measure E} (hμ : MemLp (id : E → E) 2 μ) (v w : E) :
    ⟪measureCovarianceOp μ v, w⟫ = ∫ x, ⟪x, v⟫ * ⟪x, w⟫ ∂μ := by
  rw [measureCovarianceOp_def μ hμ, real_inner_comm]
  simpa [innerSL_apply_apply, inner_smul_right, real_inner_comm, mul_comm] using
    ((innerSL ℝ w).integral_comp_comm (integrable_inner_smul_of_memLp_two hμ v)).symm

/-- `measureCovarianceOp μ` is self-adjoint. -/
theorem measureCovarianceOp_isSymmetric (μ : Measure E) :
    (measureCovarianceOp μ).IsSymmetric := by
  classical
  by_cases hμ : MemLp (id : E → E) 2 μ
  · intro u v; rw [inner_measureCovarianceOp hμ, real_inner_comm, inner_measureCovarianceOp hμ]
    congr 1; ext x; ring
  · simp [measureCovarianceOp, hμ]

/-- Linear pushforward of the covariance operator: $\Sigma_{T_\# \mu} = T \Sigma_\mu T^*$. -/
theorem measureCovarianceOp_map_linearMap {μ : Measure E} (hμ : MemLp (id : E → E) 2 μ)
    (T : E →ₗ[ℝ] E) :
    measureCovarianceOp (μ.map T) = T ∘ₗ measureCovarianceOp μ ∘ₗ LinearMap.adjoint T := by
  let Tc := T.toContinuousLinearMap
  have hm : AEMeasurable T μ := Tc.continuous.measurable.aemeasurable
  have h2m : MemLp (id : E → E) 2 (μ.map T) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hm).mpr (hμ.continuousLinearMap_comp Tc)
  ext u; apply ext_inner_right ℝ; intro v
  rw [inner_measureCovarianceOp h2m, LinearMap.comp_apply, LinearMap.comp_apply,
    ← LinearMap.adjoint_inner_right T, inner_measureCovarianceOp hμ, integral_map hm (by fun_prop)]
  congr 1; ext x; simp [LinearMap.adjoint_inner_right]

/-- Trace of `measureCovarianceOp μ` equals $\int \|x\|^2\,d\mu$. -/
theorem trace_measureCovarianceOp {μ : Measure E} (hμ : MemLp (id : E → E) 2 μ) :
    LinearMap.trace ℝ E (measureCovarianceOp μ) = ∫ x, ‖x‖ ^ 2 ∂μ := by
  let b := stdOrthonormalBasis ℝ E
  have hci (i : Fin (Module.finrank ℝ E)) : Integrable (fun x : E ↦ ⟪x, b i⟫ ^ 2) μ := by
    refine (integrable_norm_pow_of_memLp two_ne_zero hμ).mono' (by fun_prop)
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hle := abs_real_inner_le_norm x (b i); rw [b.orthonormal.1 i, mul_one] at hle
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hle 2
  rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis, Matrix.trace]
  calc ∑ i, (LinearMap.toMatrix b.toBasis b.toBasis (measureCovarianceOp μ)) i i
      = ∑ i, ∫ x, ⟪x, b i⟫ ^ 2 ∂μ := Finset.sum_congr rfl fun i _ ↦ by
        rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
          OrthonormalBasis.repr_apply_apply, OrthonormalBasis.coe_toBasis, real_inner_comm,
          inner_measureCovarianceOp hμ]; simp [sq]
    _ = ∫ x, ∑ i, ⟪x, b i⟫ ^ 2 ∂μ := (integral_finsetSum _ fun i _ ↦ hci i).symm
    _ = ∫ x, ‖x‖ ^ 2 ∂μ := by congr 1; ext x; simpa [real_inner_comm] using b.sum_sq_inner_right x

/-- Bridge to `Convex.covarianceOp`: for a centered finite-volume body $K$ with `L²`-integrability,
`measureCovarianceOp (Convex.uniformBodyMeasure K) = Convex.covarianceOp K`. -/
theorem measureCovarianceOp_uniformBodyMeasure {K : Set E} (hvol : 0 < volume.real K)
    (hfin : volume K ≠ ⊤) (hbar : Convex.barycenter K = 0)
    (hsq : IntegrableOn (fun x : E ↦ ‖x‖ ^ 2) K) :
    measureCovarianceOp (Convex.uniformBodyMeasure K) = Convex.covarianceOp K := by
  have h2 : MemLp (id : E → E) 2 (Convex.uniformBodyMeasure K) := by
    rw [← integrable_norm_rpow_iff aestronglyMeasurable_id two_ne_zero ENNReal.ofNat_ne_top]
    simpa [ENNReal.toReal_ofNat, Real.rpow_two, Convex.uniformBodyMeasure_def] using
      hsq.smul_measure (ENNReal.inv_ne_top.mpr (ENNReal.toReal_pos_iff.mp hvol).1.ne')
  ext u; apply ext_inner_right ℝ; intro v
  rw [inner_measureCovarianceOp h2, Convex.integral_uniformBodyMeasure_eq, smul_eq_mul]
  have h1 := Convex.inner_covarianceOp_self hfin hsq (u + v)
  have h2u := Convex.inner_covarianceOp_self hfin hsq u
  have h2v := Convex.inner_covarianceOp_self hfin hsq v
  have hadd : ⟪Convex.covarianceOp K (u + v), u + v⟫ =
      ⟪Convex.covarianceOp K u, u⟫ + 2 * ⟪Convex.covarianceOp K u, v⟫ +
        ⟪Convex.covarianceOp K v, v⟫ := by
    have hsym := Convex.covarianceOp_isSymmetric K u v
    rw [map_add, inner_add_left, inner_add_right, inner_add_right,
      real_inner_comm u (Convex.covarianceOp K v), ← hsym]; ring
  have hint_prod (a b : E) : IntegrableOn (fun x : E ↦ ⟪x, a⟫ * ⟪x, b⟫) K :=
    (hsq.const_mul (‖a‖ * ‖b‖)).mono' (by fun_prop) (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      calc |⟪x, a⟫| * |⟪x, b⟫| ≤ (‖x‖ * ‖a‖) * (‖x‖ * ‖b‖) :=
            mul_le_mul (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
              (abs_nonneg _) (by positivity)
        _ = ‖a‖ * ‖b‖ * ‖x‖ ^ 2 := by ring)
  have hu2 : IntegrableOn (fun x : E ↦ ⟪x, u⟫ ^ 2) K := by simpa [sq] using hint_prod u u
  have hv2 : IntegrableOn (fun x : E ↦ ⟪x, v⟫ ^ 2) K := by simpa [sq] using hint_prod v v
  have h2uv : IntegrableOn (fun x : E ↦ 2 * (⟪x, u⟫ * ⟪x, v⟫)) K := (hint_prod u v).const_mul 2
  have h12 : IntegrableOn (fun x : E ↦ ⟪x, u⟫ ^ 2 + 2 * (⟪x, u⟫ * ⟪x, v⟫)) K := hu2.add h2uv
  have hsq_exp : ∫ x in K, ⟪x, u + v⟫ ^ 2 =
      (∫ x in K, ⟪x, u⟫ ^ 2) + 2 * (∫ x in K, ⟪x, u⟫ * ⟪x, v⟫) + ∫ x in K, ⟪x, v⟫ ^ 2 := by
    calc ∫ x in K, ⟪x, u + v⟫ ^ 2
        = ∫ x in K, (⟪x, u⟫ ^ 2 + 2 * (⟪x, u⟫ * ⟪x, v⟫)) + ⟪x, v⟫ ^ 2 :=
          integral_congr_ae (ae_of_all _ fun x ↦ by dsimp; rw [inner_add_right]; ring)
      _ = (∫ x in K, ⟪x, u⟫ ^ 2 + 2 * (⟪x, u⟫ * ⟪x, v⟫)) + ∫ x in K, ⟪x, v⟫ ^ 2 :=
          integral_add h12 hv2
      _ = (∫ x in K, ⟪x, u⟫ ^ 2) + 2 * (∫ x in K, ⟪x, u⟫ * ⟪x, v⟫) + ∫ x in K, ⟪x, v⟫ ^ 2 := by
          rw [integral_add hu2 h2uv, integral_const_mul]
  rw [hbar] at h1 h2u h2v; simp only [sub_zero] at h1 h2u h2v; rw [hsq_exp] at h1; linarith

end CenteredAndIsotropic

section IsotropicDef
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- A measure $\mu$ on $E$ is **probabilistically isotropic** if it is a centered probability
measure with finite second moment and $\int \langle x, v\rangle^2\,d\mu = \|v\|^2$ for all $v$. -/
def IsProbIsotropicMeasure (μ : Measure E) : Prop :=
  IsCenteredMeasure μ ∧ MemLp (id : E → E) 2 μ ∧ ∀ v : E, ∫ x, ⟪x, v⟫ ^ 2 ∂μ = ‖v‖ ^ 2

/-- Definitional unfolding of `MeasureTheory.IsProbIsotropicMeasure`. -/
theorem isProbIsotropicMeasure_def (μ : Measure E) :
    IsProbIsotropicMeasure μ ↔
      IsCenteredMeasure μ ∧ MemLp (id : E → E) 2 μ ∧ ∀ v : E, ∫ x, ⟪x, v⟫ ^ 2 ∂μ = ‖v‖ ^ 2 :=
  Iff.rfl

@[simp, grind =]
theorem isProbIsotropicMeasure_iff {μ : Measure E} :
    IsProbIsotropicMeasure μ ↔
      IsCenteredMeasure μ ∧ MemLp (id : E → E) 2 μ ∧ ∀ v : E, ∫ x, ⟪x, v⟫ ^ 2 ∂μ = ‖v‖ ^ 2 :=
  Iff.rfl

theorem IsProbIsotropicMeasure.isCenteredMeasure {μ : Measure E}
    (hμ : IsProbIsotropicMeasure μ) : IsCenteredMeasure μ := hμ.1

theorem IsProbIsotropicMeasure.isProbabilityMeasure {μ : Measure E}
    (hμ : IsProbIsotropicMeasure μ) : IsProbabilityMeasure μ := hμ.1.1

theorem IsProbIsotropicMeasure.memLp_two_id {μ : Measure E}
    (hμ : IsProbIsotropicMeasure μ) : MemLp (id : E → E) 2 μ := hμ.2.1

end IsotropicDef

section IsotropicProps
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- An isotropic probability measure has identity covariance operator. -/
theorem IsProbIsotropicMeasure.measureCovarianceOp_eq_id {μ : Measure E}
    (hμ : IsProbIsotropicMeasure μ) : measureCovarianceOp μ = LinearMap.id := by
  let D : E →ₗ[ℝ] E := measureCovarianceOp μ - LinearMap.id
  have hsym : D.IsSymmetric := (measureCovarianceOp_isSymmetric μ).sub (fun _ _ ↦ rfl)
  have hq (v : E) : ⟪D v, v⟫ = 0 := by
    rw [LinearMap.sub_apply, inner_sub_left, inner_measureCovarianceOp hμ.memLp_two_id,
      LinearMap.id_apply, real_inner_self_eq_norm_sq, show (fun x : E ↦ ⟪x, v⟫ * ⟪x, v⟫) =
        fun x ↦ ⟪x, v⟫ ^ 2 by ext x; ring, hμ.2.2 v, sub_self]
  ext u; apply ext_inner_right ℝ; intro v
  have hpol := hq (u + v)
  have hduv : ⟪D u, v⟫ = ⟪D v, u⟫ := by rw [hsym u v, real_inner_comm]
  rw [map_add, inner_add_left, inner_add_right, inner_add_right, hq u, hq v, hduv] at hpol
  have hzero : ⟪D u, v⟫ = 0 := by linarith
  rwa [LinearMap.sub_apply, inner_sub_left, sub_eq_zero] at hzero

/-- For a probabilistically isotropic measure $\mu$ on $E$, $\int \|x\|^2\,d\mu = \dim E$. -/
theorem IsProbIsotropicMeasure.integral_norm_sq {μ : Measure E}
    (hμ : IsProbIsotropicMeasure μ) : ∫ x, ‖x‖ ^ 2 ∂μ = Module.finrank ℝ E := by
  rw [← trace_measureCovarianceOp hμ.memLp_two_id, hμ.measureCovarianceOp_eq_id, LinearMap.trace_id]

/-- Linear isometries preserve probabilistic isotropy of probability measures. -/
theorem IsProbIsotropicMeasure.map_linearIsometryEquiv {μ : Measure E}
    (hμ : IsProbIsotropicMeasure μ) (e : E ≃ₗᵢ[ℝ] E) : IsProbIsotropicMeasure (μ.map e) := by
  have hm : AEMeasurable e μ := e.continuous.measurable.aemeasurable
  refine ⟨hμ.isCenteredMeasure.map_linearMap e.toLinearEquiv.toLinearMap,
    (memLp_map_measure_iff aestronglyMeasurable_id hm).mpr
      (hμ.memLp_two_id.continuousLinearMap_comp e.toContinuousLinearMap), fun v ↦ ?_⟩
  rw [integral_map hm (by fun_prop), show (fun x : E ↦ ⟪e x, v⟫ ^ 2) =
    fun x ↦ ⟪x, e.symm v⟫ ^ 2 by ext x; rw [e.inner_map_eq_flip], hμ.2.2 (e.symm v),
    e.symm.norm_map]

/-- Bridge between `Convex.IsProbIsotropic` and `MeasureTheory.IsProbIsotropicMeasure`. -/
theorem isProbIsotropicMeasure_uniformBodyMeasure_iff {K : Set E}
    (hsq : IntegrableOn (fun x : E ↦ ‖x‖ ^ 2) K) :
    IsProbIsotropicMeasure (Convex.uniformBodyMeasure K) ↔ Convex.IsProbIsotropic K := by
  rw [Convex.isProbIsotropic_iff_forall_inner_sq hsq]
  constructor
  · rintro ⟨⟨hprob, _, hmean⟩, _, hsec⟩
    have hu := hprob.measure_univ
    rw [Convex.uniformBodyMeasure_def, smul_apply, Measure.restrict_apply_univ, smul_eq_mul] at hu
    have hv0 : volume K ≠ 0 := by intro h0; simp [h0] at hu
    have hvT : volume K ≠ ⊤ := by intro ht; simp [ht] at hu
    refine ⟨ENNReal.toReal_pos hv0 hvT, hvT, ?_, fun θ ↦ ?_⟩
    · rwa [Convex.integral_uniformBodyMeasure_eq, ← Convex.barycenter_def] at hmean
    · simpa [Convex.integral_uniformBodyMeasure_eq, smul_eq_mul] using hsec θ
  · rintro ⟨hvol, hfin, hbar, hsec⟩
    have hv0 : volume K ≠ 0 := (ENNReal.toReal_pos_iff.mp hvol).1.ne'
    have : IsProbabilityMeasure (Convex.uniformBodyMeasure K) :=
      Convex.isProbabilityMeasure_uniformBodyMeasure hv0 hfin
    have h2 : MemLp (id : E → E) 2 (Convex.uniformBodyMeasure K) := by
      rw [← integrable_norm_rpow_iff aestronglyMeasurable_id two_ne_zero ENNReal.ofNat_ne_top]
      simpa [ENNReal.toReal_ofNat, Real.rpow_two, Convex.uniformBodyMeasure_def] using
        hsq.smul_measure (ENNReal.inv_ne_top.mpr hv0)
    refine ⟨⟨this, h2.integrable one_le_two, ?_⟩, h2, fun v ↦ ?_⟩
    · rw [Convex.integral_uniformBodyMeasure_eq, ← Convex.barycenter_def, hbar]
    · simpa [Convex.integral_uniformBodyMeasure_eq, smul_eq_mul] using hsec v

end IsotropicProps

/-- On `EuclideanSpace ℝ ι`, for a centered measure with finite second moment, the matrix of
`measureCovarianceOp μ` in the standard basis equals `TauCeti.covMatrix μ`. -/
theorem toMatrix_measureCovarianceOp_eq_covMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Measure (EuclideanSpace ℝ ι)} (hc : IsCenteredMeasure μ)
    (h2 : MemLp (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) 2 μ) :
    LinearMap.toMatrix (EuclideanSpace.basisFun ι ℝ).toBasis
      (EuclideanSpace.basisFun ι ℝ).toBasis (measureCovarianceOp μ) = TauCeti.covMatrix μ := by
  have hi (x : EuclideanSpace ℝ ι) (k : ι) : ⟪x, EuclideanSpace.single k (1 : ℝ)⟫ = x k := by
    simp [EuclideanSpace.inner_single_right]
  ext i j
  rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply, OrthonormalBasis.coe_toBasis, real_inner_comm,
    inner_measureCovarianceOp h2, TauCeti.covMatrix_apply, covariance]
  have hm (k : ι) : ∫ x, x k ∂μ = 0 := by
    simpa [hi] using hc.integral_inner (EuclideanSpace.single k (1 : ℝ))
  simp [EuclideanSpace.basisFun_apply, hi, hm, mul_comm]

/-- Positive witness: `stdGaussian E` is centered. -/
theorem isCenteredMeasure_stdGaussian (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    IsCenteredMeasure (stdGaussian E) :=
  ⟨inferInstance, IsGaussian.integrable_id, integral_id_stdGaussian⟩

/-- Positive witness: `stdGaussian E` is probabilistically isotropic. -/
theorem isProbIsotropicMeasure_stdGaussian (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    IsProbIsotropicMeasure (stdGaussian E) := by
  refine ⟨isCenteredMeasure_stdGaussian E, IsGaussian.memLp_two_id, fun v ↦ ?_⟩
  have hv := variance_dual_stdGaussian (innerSL ℝ v)
  have hmem : MemLp (innerSL ℝ v) 2 (stdGaussian E) :=
    IsGaussian.memLp_two_id.continuousLinearMap_comp (innerSL ℝ v)
  rw [variance_eq_sub hmem, integral_strongDual_stdGaussian, zero_pow two_ne_zero, sub_zero,
    innerSL_apply_norm] at hv
  simpa [innerSL_apply_apply, real_inner_comm] using hv

end MeasureTheory

/-! ### 2. Exact Gaussian Quadratic Variance -/

namespace ProbabilityTheory

/-- **Exact Gaussian quadratic variance**: for any linear endomorphism $A \colon E \to E$ and
$G \sim \mathrm{stdGaussian}(E)$, $\mathrm{Var}(\|A G\|^2) = 2 \|A^* A\|_{\mathrm{HS}}^2$. -/
theorem variance_norm_sq_linearMap_stdGaussian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (A : E →ₗ[ℝ] E) :
    variance (fun x : E ↦ ‖A x‖ ^ 2) (stdGaussian E) =
      2 * (LinearMap.adjoint A ∘ₗ A).hsNormSq := by
  let S : E →ₗ[ℝ] E := LinearMap.adjoint A ∘ₗ A
  have hS_sym : S.IsSymmetric := fun u v ↦ by
    simp only [S, LinearMap.comp_apply, LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_right]
  set d := Module.finrank ℝ E
  let b : OrthonormalBasis (Fin d) ℝ E := hS_sym.eigenvectorBasis rfl
  let ev : Fin d → ℝ := hS_sym.eigenvalues rfl
  have hhs : S.hsNormSq = ∑ i : Fin d, ev i ^ 2 := by
    rw [S.hsNormSq_eq_sum_sq_basis b]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [hS_sym.apply_eigenvectorBasis rfl i, norm_smul, b.orthonormal.1 i, mul_one,
        RCLike.ofReal_real_eq_id, id_eq, Real.norm_eq_abs, sq_abs]
  rw [stdGaussian_eq_map_pi_orthonormalBasis b,
    variance_map (by fun_prop) (Measurable.aemeasurable (Finset.measurable_sum _ (by fun_prop)))]
  have hcomp : ((fun x : E ↦ ‖A x‖ ^ 2) ∘ fun y : Fin d → ℝ ↦ ∑ i, y i • b i) =
      ∑ i : Fin d, fun y : Fin d → ℝ ↦ ev i * (y i) ^ 2 := by
    ext y; simp only [Function.comp_apply, Finset.sum_apply]
    rw [← real_inner_self_eq_norm_sq, show ⟪A (∑ i, y i • b i), A (∑ i, y i • b i)⟫ =
      ⟪S (∑ i, y i • b i), ∑ i, y i • b i⟫ from (LinearMap.adjoint_inner_left A _ _).symm,
      map_sum, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, hS_sym.apply_eigenvectorBasis rfl i, inner_smul_left, inner_smul_left,
      inner_sum, Finset.sum_eq_single i]
    · rw [inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one,
        RCLike.ofReal_real_eq_id, id_eq, starRingEnd_apply, star_trivial, starRingEnd_apply,
        star_trivial]; ring
    · intro j _ hji; rw [inner_smul_right, b.orthonormal.2 hji.symm, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hstd1 : stdGaussian ℝ = gaussianReal 0 1 := by
    apply Measure.ext_of_charFun; ext t
    simp [charFun_stdGaussian, charFun_gaussianReal, neg_div, ← Complex.ofReal_pow, sq_abs]
  have hmem2 : MemLp (fun t : ℝ ↦ t ^ 2) 2 (gaussianReal 0 1) := by
    rw [← integrable_norm_rpow_iff (by fun_prop) two_ne_zero ENNReal.ofNat_ne_top]
    refine (hstd1 ▸ (isLogConcaveMeasure_stdGaussian ℝ).integrable_norm_pow 4).congr
      (ae_of_all _ fun t ↦ ?_)
    simp [ENNReal.toReal_ofNat, show |t| ^ 4 = (|t| ^ 2) ^ 2 by ring]
  have hv1 : variance (fun t : ℝ ↦ t ^ 2) (gaussianReal 0 1) = 2 := by
    rw [variance_eq_sub hmem2]
    have hsq := TauCeti.Probability.integral_sq_gaussianReal (m := 0) (v := 1)
    have h4 := TauCeti.Probability.integral_sub_pow_four_gaussianReal (m := 0) (v := 1)
    simp only [sub_zero, NNReal.coe_one, zero_pow two_ne_zero, add_zero, one_pow, mul_one] at hsq h4
    simp only [Pi.pow_apply, show ∀ t : ℝ, (t ^ 2) ^ 2 = t ^ 4 from fun t ↦ by ring, h4, hsq]
    norm_num
  rw [hcomp, variance_sum_pi (fun i ↦ hmem2.const_mul (ev i)), hhs, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [variance_const_mul, hv1, mul_comm]

end ProbabilityTheory

/-! ### 3. Centered Exponential Sharpness Witness -/

namespace MeasureTheory

/-- The 1D **centered unit-variance exponential probability measure** with density
$e^{-(t+1)} \mathbf{1}_{t > -1}$. -/
def centeredExpMeasure1D : Measure ℝ := (expMeasure 1).map (fun t : ℝ ↦ t - 1)

/-- Definitional unfolding of `MeasureTheory.centeredExpMeasure1D`. -/
theorem centeredExpMeasure1D_def :
    centeredExpMeasure1D = (expMeasure 1).map (fun t : ℝ ↦ t - 1) := rfl

instance isProbabilityMeasure_centeredExpMeasure1D : IsProbabilityMeasure centeredExpMeasure1D :=
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr this

private def centeredExpPDF (t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (if (-1 : ℝ) ≤ t then Real.exp (-(t + 1)) else 0)

private lemma measurable_centeredExpPDF : Measurable centeredExpPDF :=
  (Measurable.ite measurableSet_Ici (by fun_prop) measurable_const).ennreal_ofReal

private lemma logConcave_centeredExpPDF : TauCeti.LogConcave centeredExpPDF := by
  have heq : centeredExpPDF =
      (Ici (-1 : ℝ)).indicator (fun _ ↦ 1) * (fun t ↦ ENNReal.ofReal (Real.exp (-(t + 1)))) := by
    ext t; unfold centeredExpPDF; by_cases ht : -1 ≤ t <;> simp [ht]
  rw [heq]
  exact ((convex_Ici (-1 : ℝ)).logConcave_indicator 1).mul
    (TauCeti.logConcave_ofReal_exp_iff.mpr ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ by
      simp only [smul_eq_mul]; linarith⟩)

private lemma centeredExpMeasure1D_eq_withDensity :
    centeredExpMeasure1D = volume.withDensity centeredExpPDF := by
  rw [centeredExpMeasure1D_def, TauCeti.Probability.expMeasure_eq_withDensity,
    show (fun t : ℝ ↦ t - 1) = (· + (-1 : ℝ)) by ext; ring,
    Measure.map_add_right_withDensity volume (exponentialPDF 1) (-1 : ℝ)]
  congr 1; ext t; rw [exponentialPDF_eq]; unfold centeredExpPDF
  have hiff : (0 : ℝ) ≤ t + 1 ↔ -1 ≤ t := by constructor <;> intro h <;> linarith
  simp [sub_neg_eq_add, hiff]

private lemma integrable_pow_centeredExpMeasure1D (k : ℕ) :
    Integrable (fun t : ℝ ↦ t ^ k) centeredExpMeasure1D := by
  rw [centeredExpMeasure1D_def, integrable_map_measure (by fun_prop) (by fun_prop)]
  refine (integrable_finsetSum (Finset.range (k + 1)) fun j _ ↦
    (TauCeti.Probability.integrable_pow_expMeasure zero_lt_one j).const_mul
      ((-1 : ℝ) ^ (k - j) * (Nat.choose k j : ℝ))).congr (ae_of_all _ fun t ↦ ?_)
  dsimp only [Function.comp_apply]
  have hb := add_pow t (-1 : ℝ) k; rw [← sub_eq_add_neg] at hb; rw [hb]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma integral_centeredExpMeasure1D_moments :
    (∫ t : ℝ, t ∂centeredExpMeasure1D = 0) ∧ (∫ t : ℝ, t ^ 2 ∂centeredExpMeasure1D = 1) ∧
    (∫ t : ℝ, t ^ 4 ∂centeredExpMeasure1D = 9) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hm (k : ℕ) : ∫ t : ℝ, t ^ k ∂(expMeasure 1) = (k.factorial : ℝ) := by
    simp [TauCeti.Probability.integral_pow_expMeasure zero_lt_one k]
  have hi (k : ℕ) : Integrable (fun t : ℝ ↦ t ^ k) (expMeasure 1) :=
    TauCeti.Probability.integrable_pow_expMeasure zero_lt_one k
  have h1 : ∫ t : ℝ, t ∂(expMeasure 1) = 1 := by
    simpa only [pow_one] using (hm 1).trans (by norm_num [Nat.factorial])
  have h2 : ∫ t : ℝ, t ^ 2 ∂(expMeasure 1) = 2 := (hm 2).trans (by norm_num [Nat.factorial])
  have h3 : ∫ t : ℝ, t ^ 3 ∂(expMeasure 1) = 6 := (hm 3).trans (by norm_num [Nat.factorial])
  have h4 : ∫ t : ℝ, t ^ 4 ∂(expMeasure 1) = 24 := (hm 4).trans (by norm_num [Nat.factorial])
  have hi1 : Integrable (fun t : ℝ ↦ t) (expMeasure 1) := by simpa using hi 1
  refine ⟨?_, ?_, ?_⟩
  · rw [centeredExpMeasure1D_def, integral_map (by fun_prop) (by fun_prop),
      integral_sub hi1 (integrable_const _), h1]; simp
  · rw [centeredExpMeasure1D_def, integral_map (by fun_prop) (by fun_prop),
      show (fun t : ℝ ↦ (t - 1) ^ 2) = fun t ↦ (t ^ 2 - 2 * t) + 1 by ext; ring]
    have h21 : Integrable (fun t : ℝ ↦ t ^ 2 - 2 * t) (expMeasure 1) := (hi 2).sub (hi1.const_mul 2)
    rw [integral_add h21 (integrable_const _), integral_sub (hi 2) (hi1.const_mul 2),
      integral_const_mul, h1, h2]; simp
  · rw [centeredExpMeasure1D_def, integral_map (by fun_prop) (by fun_prop),
      show (fun t : ℝ ↦ (t - 1) ^ 4) =
        fun t ↦ (((t ^ 4 - 4 * t ^ 3) + 6 * t ^ 2) - 4 * t) + 1 by ext; ring]
    have ha : Integrable (fun t : ℝ ↦ t ^ 4 - 4 * t ^ 3) (expMeasure 1) :=
      (hi 4).sub ((hi 3).const_mul 4)
    have hb : Integrable (fun t : ℝ ↦ (t ^ 4 - 4 * t ^ 3) + 6 * t ^ 2) (expMeasure 1) :=
      ha.add ((hi 2).const_mul 6)
    have hc : Integrable (fun t : ℝ ↦ ((t ^ 4 - 4 * t ^ 3) + 6 * t ^ 2) - 4 * t) (expMeasure 1) :=
      hb.sub (hi1.const_mul 4)
    rw [integral_add hc (integrable_const _), integral_sub hb (hi1.const_mul 4),
      integral_add ha ((hi 2).const_mul 6), integral_sub (hi 4) ((hi 3).const_mul 4),
      integral_const_mul, integral_const_mul, integral_const_mul, h1, h2, h3, h4]; simp; norm_num

/-- The $n$-dimensional **product centered exponential probability measure** on
`EuclideanSpace ℝ (Fin n)`. -/
def centeredExpMeasure (n : ℕ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  (Measure.pi fun _ : Fin n ↦ centeredExpMeasure1D).map (WithLp.toLp 2)

/-- Definitional unfolding of `MeasureTheory.centeredExpMeasure`. -/
theorem centeredExpMeasure_def (n : ℕ) :
    centeredExpMeasure n =
      (Measure.pi fun _ : Fin n ↦ centeredExpMeasure1D).map (WithLp.toLp 2) := rfl

instance isProbabilityMeasure_centeredExpMeasure (n : ℕ) :
    IsProbabilityMeasure (centeredExpMeasure n) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

private instance sigmaFinite_withDensity_centeredExpPDF :
    SigmaFinite (volume.withDensity centeredExpPDF) := by
  rw [← centeredExpMeasure1D_eq_withDensity]; infer_instance

/-- The product centered exponential measure is log-concave. -/
theorem isLogConcaveMeasure_centeredExpMeasure (n : ℕ) :
    IsLogConcaveMeasure (centeredExpMeasure n) := by
  have hpi : (Measure.pi fun _ : Fin n ↦ centeredExpMeasure1D) =
      (volume : Measure (Fin n → ℝ)).withDensity (fun y ↦ ∏ i : Fin n, centeredExpPDF (y i)) := by
    simp_rw [centeredExpMeasure1D_eq_withDensity]
    exact TauCeti.pi_withDensity (fun _ ↦ volume) (fun _ ↦ measurable_centeredExpPDF)
  have hdens : centeredExpMeasure n =
      volume.withDensity
        (fun x : EuclideanSpace ℝ (Fin n) ↦ ∏ i : Fin n, centeredExpPDF (x i)) := by
    rw [centeredExpMeasure_def, hpi]
    have hmp := PiLp.volume_preserving_toLp (Fin n)
    have hemb : MeasurableEmbedding (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) :=
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding
    ext s hs
    rw [Measure.map_apply hemb.measurable hs, withDensity_apply _ (hemb.measurable hs),
      withDensity_apply _ hs]
    exact hmp.setLIntegral_comp_preimage_emb hemb
      (fun x : EuclideanSpace ℝ (Fin n) ↦ ∏ i : Fin n, centeredExpPDF (x i)) s
  refine ⟨inferInstance, fun x ↦ ∏ i : Fin n, centeredExpPDF (x i),
    Finset.measurable_prod _ fun i _ ↦ measurable_centeredExpPDF.comp (by fun_prop), ?_, hdens⟩
  suffices ∀ (s : Finset (Fin n)),
      TauCeti.LogConcave (fun x : EuclideanSpace ℝ (Fin n) ↦ ∏ i ∈ s, centeredExpPDF (x i)) from
    this Finset.univ
  classical intro s; induction s using Finset.induction_on with
  | empty => simpa using TauCeti.logConcave_const (1 : ℝ≥0∞)
  | insert a s ha ih =>
    rw [show (fun x : EuclideanSpace ℝ (Fin n) ↦ ∏ i ∈ insert a s, centeredExpPDF (x i)) =
      (fun x ↦ centeredExpPDF (x a)) * (fun x ↦ ∏ i ∈ s, centeredExpPDF (x i)) by
        ext x; simp [Finset.prod_insert ha]]
    exact (TauCeti.logConcave_def.mpr fun x y α β hα hβ hαβ ↦
      logConcave_centeredExpPDF.rpow_mul_rpow_le (x := x a) (y := y a) hα hβ hαβ).mul ih

/-- The product centered exponential measure is probabilistically isotropic. -/
theorem isProbIsotropicMeasure_centeredExpMeasure (n : ℕ) :
    IsProbIsotropicMeasure (centeredExpMeasure n) := by
  have hlc := isLogConcaveMeasure_centeredExpMeasure n
  let μp : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ centeredExpMeasure1D
  have heval (i : Fin n) := measurePreserving_eval (fun _ : Fin n ↦ centeredExpMeasure1D) i
  have h1d : MemLp (id : ℝ → ℝ) 2 centeredExpMeasure1D := by
    rw [← integrable_norm_rpow_iff aestronglyMeasurable_id two_ne_zero ENNReal.ofNat_ne_top]
    simpa [ENNReal.toReal_ofNat, Real.rpow_two] using integrable_pow_centeredExpMeasure1D 2
  have hcm (i : Fin n) : ∫ y : Fin n → ℝ, y i ∂μp = 0 := by
    have h1 := integral_map (μ := μp) (φ := fun y : Fin n → ℝ ↦ y i)
      (measurable_pi_apply i).aemeasurable (f := fun t : ℝ ↦ t) aestronglyMeasurable_id
    change ∫ t : ℝ, t ∂(μp.map (Function.eval i)) = ∫ y : Fin n → ℝ, y i ∂μp at h1
    rw [← h1, (heval i).map_eq, integral_centeredExpMeasure1D_moments.1]
  have hcsq (i : Fin n) : ∫ y : Fin n → ℝ, (y i) ^ 2 ∂μp = 1 := by
    rw [← integral_centeredExpMeasure1D_moments.2.1, ← (heval i).map_eq,
      integral_map (measurable_pi_apply i).aemeasurable (by fun_prop)]
  have hmean : ∫ x, x ∂centeredExpMeasure n = 0 := by
    apply ext_inner_right ℝ; intro v
    have hcomm := (innerSL ℝ v).integral_comp_comm hlc.integrable_id
    rw [inner_zero_left, real_inner_comm, show ⟪v, ∫ x, x ∂centeredExpMeasure n⟫ =
      (innerSL ℝ v) (∫ x, id x ∂centeredExpMeasure n) from rfl, ← hcomm, centeredExpMeasure_def,
      integral_map (by fun_prop) (by fun_prop)]
    change ∫ y : Fin n → ℝ, (innerSL ℝ v) (WithLp.toLp 2 y) ∂μp = 0
    have hint_yi (i : Fin n) : Integrable (fun y : Fin n → ℝ ↦ v i * y i) μp :=
      (((h1d.comp_measurePreserving (heval i)).integrable one_le_two :
        Integrable (fun y : Fin n → ℝ ↦ y i) μp).const_mul (v i))
    rw [show (fun y : Fin n → ℝ ↦ (innerSL ℝ v) (WithLp.toLp 2 y)) =
        fun y ↦ ∑ i : Fin n, v i * y i by ext y; simp [innerSL_apply_apply, PiLp.inner_apply,
          mul_comm],
      integral_finsetSum _ fun i _ ↦ hint_yi i]
    simp [integral_const_mul, hcm]
  refine ⟨⟨inferInstance, hlc.integrable_id, hmean⟩, hlc.memLp_id_nat 2, fun v ↦ ?_⟩
  rw [centeredExpMeasure_def, integral_map (by fun_prop) (by fun_prop)]
  have hexp : (fun y : Fin n → ℝ ↦ ⟪WithLp.toLp 2 y, v⟫ ^ 2) =
      fun y ↦ ∑ i : Fin n, ∑ j : Fin n, (v i * v j) * (y i * y j) := by
    ext y; rw [show ⟪WithLp.toLp 2 y, v⟫ = ∑ i : Fin n, v i * y i by
      simp [PiLp.inner_apply, mul_comm], sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hint_ij (i j : Fin n) : Integrable (fun y : Fin n → ℝ ↦ (v i * v j) * (y i * y j)) μp :=
    ((h1d.comp_measurePreserving (heval i)).integrable_mul
      (h1d.comp_measurePreserving (heval j))).const_mul _
  rw [hexp, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_ij i j]
  calc ∑ i : Fin n, ∫ y, ∑ j : Fin n, (v i * v j) * (y i * y j) ∂μp
      = ∑ i : Fin n, ∑ j : Fin n, (v i * v j) * ∫ y, y i * y j ∂μp :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [integral_finsetSum _ fun j _ ↦ hint_ij i j]
          exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
    _ = ∑ i : Fin n, v i ^ 2 := Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.sum_eq_single i]
        · rw [show (fun y : Fin n → ℝ ↦ y i * y i) = fun y ↦ (y i) ^ 2 by ext; ring,
            hcsq i, mul_one, sq]
        · intro j _ hji
          have hind : (fun y : Fin n → ℝ ↦ y i) ⟂ᵢ[μp] (fun y ↦ y j) :=
            (iIndepFun_pi (μ := fun _ : Fin n ↦ centeredExpMeasure1D)
              (X := fun _ t ↦ t) (fun _ ↦ aemeasurable_id)).indepFun hji.symm
          rw [hind.integral_fun_mul_eq_mul_integral (measurable_pi_apply i).aestronglyMeasurable
            (measurable_pi_apply j).aestronglyMeasurable, hcm i, zero_mul, mul_zero]
        · intro hi; exact absurd (Finset.mem_univ i) hi
    _ = ‖v‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp [sq_abs]

/-- **Exact sharpness of the constant $8$**: for any weights $w \colon \mathrm{Fin}\,n \to
\mathbb{R}$, $\mathrm{Var}_{X \sim \mathrm{centeredExpMeasure}\,n}(\sum_i w_i X_i^2) =
8 \sum_i w_i^2$. -/
theorem variance_weighted_norm_sq_centeredExpMeasure (n : ℕ) (w : Fin n → ℝ) :
    variance (fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ i, w i * (x i) ^ 2)
      (centeredExpMeasure n) = 8 * ∑ i, (w i) ^ 2 := by
  have hmem2 : MemLp (fun t : ℝ ↦ t ^ 2) 2 centeredExpMeasure1D := by
    rw [← integrable_norm_rpow_iff (by fun_prop) two_ne_zero ENNReal.ofNat_ne_top]
    refine (integrable_pow_centeredExpMeasure1D 4).mono' (by fun_prop) (ae_of_all _ fun t ↦ ?_)
    rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg (sq_nonneg _)]; ring_nf; exact le_rfl
  have hv8 : variance (fun t : ℝ ↦ t ^ 2) centeredExpMeasure1D = 8 := by
    rw [variance_eq_sub hmem2]
    simp only [Pi.pow_apply, show ∀ t : ℝ, (t ^ 2) ^ 2 = t ^ 4 from fun t ↦ by ring,
      integral_centeredExpMeasure1D_moments.2.2, integral_centeredExpMeasure1D_moments.2.1]
    norm_num
  rw [centeredExpMeasure_def, variance_map (by fun_prop) (by fun_prop),
    show ((fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ i, w i * (x i) ^ 2) ∘ WithLp.toLp 2) =
      ∑ i : Fin n, fun y : Fin n → ℝ ↦ w i * (y i) ^ 2 by ext y; simp,
    variance_sum_pi (fun i ↦ hmem2.const_mul (w i)), Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [variance_const_mul, hv8, mul_comm]

/-- **Diagonal positive-semidefinite sharpness**: for $d_i \ge 0$ and
$D = \mathrm{diag}(\sqrt{d_i})$ with $\Sigma = D^* D = \mathrm{diag}(d_i)$,
$\mathrm{Var}_{X \sim \mathrm{centeredExpMeasure}\,n}(\|D X\|^2) = 8 \|\Sigma\|_{\mathrm{HS}}^2$. -/
theorem variance_norm_sq_diag_centeredExpMeasure (n : ℕ) (d : Fin n → ℝ) (hd : ∀ i, 0 ≤ d i) :
    let D : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
      (Matrix.diagonal (fun i ↦ Real.sqrt (d i))).toEuclideanLin
    variance (fun x ↦ ‖D x‖ ^ 2) (centeredExpMeasure n) =
      8 * (LinearMap.adjoint D ∘ₗ D).hsNormSq := by
  intro D
  have hnorm (x : EuclideanSpace ℝ (Fin n)) : ‖D x‖ ^ 2 = ∑ i, d i * (x i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [D, Matrix.toLpLin_apply, Matrix.mulVec_diagonal, Real.norm_eq_abs, sq_abs, mul_pow,
      Real.sq_sqrt (hd i)]
  have hhs : (LinearMap.adjoint D ∘ₗ D).hsNormSq = ∑ i, (d i) ^ 2 := by
    rw [LinearMap.hsNormSq_eq_sum_sq_basis _ (EuclideanSpace.basisFun (Fin n) ℝ)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hDi : (LinearMap.adjoint D ∘ₗ D) (EuclideanSpace.basisFun (Fin n) ℝ i) =
        d i • EuclideanSpace.basisFun (Fin n) ℝ i := by
      have hDe : D (EuclideanSpace.single i (1 : ℝ)) = Real.sqrt (d i) •
          EuclideanSpace.single i (1 : ℝ) := by
        ext j; by_cases hji : j = i <;> simp [D, Matrix.toLpLin_apply, hji]
      apply ext_inner_right ℝ; intro v
      rw [LinearMap.comp_apply, LinearMap.adjoint_inner_left, EuclideanSpace.basisFun_apply,
        hDe, inner_smul_left, inner_smul_left, real_inner_comm (D v) _,
        EuclideanSpace.inner_single_right, real_inner_comm v _, EuclideanSpace.inner_single_right]
      simp only [D, Matrix.toLpLin_apply, Matrix.mulVec_diagonal, RCLike.conj_to_real, one_mul,
        WithLp.ofLp_toLp]
      rw [← mul_assoc, Real.mul_self_sqrt (hd i)]
    rw [hDi, norm_smul, (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.1 i, mul_one,
      Real.norm_eq_abs, sq_abs]
  rw [show (fun x ↦ ‖D x‖ ^ 2) = fun x ↦ ∑ i, d i * (x i) ^ 2 from funext hnorm, hhs]
  exact variance_weighted_norm_sq_centeredExpMeasure n d

/-- **Isotropic thin-shell sharpness**: $\mathrm{Var}_{X \sim \mathrm{centeredExpMeasure}\,n}
(\|X\|^2) = 8 n$. -/
theorem variance_norm_sq_centeredExpMeasure (n : ℕ) :
    variance (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2) (centeredExpMeasure n) = 8 * n := by
  have h1 : (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2) =
      fun x ↦ ∑ i : Fin n, (1 : ℝ) * (x i) ^ 2 := by
    ext x; rw [EuclideanSpace.norm_sq_eq]; simp [sq_abs]
  rw [h1, variance_weighted_norm_sq_centeredExpMeasure]; simp

/-! ### 4. $H^{-1}$ Seminorm, Stein Kernels, and Duality -/

private lemma fderiv_eq_zero_of_not_mem_tsupport {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E}
    (hx : x ∉ tsupport f) : fderiv ℝ f x = 0 :=
  HasFDerivAt.fderiv ((hasFDerivAt_const (0 : F) x).congr_of_eventuallyEq
    ((isOpen_compl_iff.mpr (isClosed_tsupport f)).eventually_mem hx |>.mono fun _ hy ↦
      by_contra fun hne ↦ hy (subset_tsupport f hne)))

section HMinusOneDef
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E]

/-- The **squared $H^{-1}(\mu)$ seminorm** of $f \colon E \to \mathbb{R}$:
$\|f\|_{H^{-1}(\mu)}^2 = \sup\{(\int f g\,d\mu)^2 : g \in C_c^\infty(E),\
\int \|\nabla g\|^2\,d\mu \le 1\} \in [0, \infty]$. -/
def hMinusOneNormSq (μ : Measure E) (f : E → ℝ) : ℝ≥0∞ :=
  ⨆ (g : E → ℝ) (_ : ContDiff ℝ ∞ g) (_ : HasCompactSupport g)
    (_ : ∫ x, ‖gradient g x‖ ^ 2 ∂μ ≤ 1), ENNReal.ofReal ((∫ x, f x * g x ∂μ) ^ 2)

/-- Definitional unfolding of `MeasureTheory.hMinusOneNormSq`. -/
theorem hMinusOneNormSq_def (μ : Measure E) (f : E → ℝ) :
    hMinusOneNormSq μ f =
      ⨆ (g : E → ℝ) (_ : ContDiff ℝ ∞ g) (_ : HasCompactSupport g)
        (_ : ∫ x, ‖gradient g x‖ ^ 2 ∂μ ≤ 1), ENNReal.ofReal ((∫ x, f x * g x ∂μ) ^ 2) := rfl

/-- Homogeneous scaling of the squared $H^{-1}(\mu)$ seminorm. -/
theorem hMinusOneNormSq_const_mul (μ : Measure E) (c : ℝ) (f : E → ℝ) :
    hMinusOneNormSq μ (fun x ↦ c * f x) = ENNReal.ofReal (c ^ 2) * hMinusOneNormSq μ f := by
  unfold hMinusOneNormSq; simp_rw [ENNReal.mul_iSup]
  refine iSup_congr fun g ↦ iSup_congr fun _ ↦ iSup_congr fun _ ↦ iSup_congr fun _ ↦ ?_
  rw [← ENNReal.ofReal_mul (sq_nonneg c), ← mul_pow, ← integral_const_mul]
  congr 2; exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)

end HMinusOneDef

section SteinDef
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]

/-- A square-integrable operator field $\tau \colon E \to (E \to_{\mathbb{R}} E)$ is a **Stein
kernel** for $\mu$ if $\mu$ is a probability measure, $x \mapsto \tau(x) v$ is a.e. strongly
measurable for all $v$, $\int \|\tau(x)\|_{\mathrm{HS}}^2\,d\mu < \infty$, and for every
$F \in C_c^\infty(E; E)$, $\int \langle x, F(x)\rangle\,d\mu = \int \mathrm{tr}(\tau(x)^*
DF(x))\,d\mu$. -/
def IsSteinKernel (μ : Measure E) (τ : E → E →ₗ[ℝ] E) : Prop :=
  IsProbabilityMeasure μ ∧ (∀ v : E, AEStronglyMeasurable (fun x ↦ τ x v) μ) ∧
    Integrable (fun x ↦ (τ x).hsNormSq) μ ∧
    ∀ F : E → E, ContDiff ℝ ∞ F → HasCompactSupport F →
      ∫ x, ⟪x, F x⟫ ∂μ =
        ∫ x, LinearMap.trace ℝ E (LinearMap.adjoint (τ x) ∘ₗ (fderiv ℝ F x).toLinearMap) ∂μ

/-- Definitional unfolding of `MeasureTheory.IsSteinKernel`. -/
theorem isSteinKernel_def (μ : Measure E) (τ : E → E →ₗ[ℝ] E) :
    IsSteinKernel μ τ ↔
      IsProbabilityMeasure μ ∧ (∀ v : E, AEStronglyMeasurable (fun x ↦ τ x v) μ) ∧
        Integrable (fun x ↦ (τ x).hsNormSq) μ ∧
        ∀ F : E → E, ContDiff ℝ ∞ F → HasCompactSupport F →
          ∫ x, ⟪x, F x⟫ ∂μ =
            ∫ x, LinearMap.trace ℝ E (LinearMap.adjoint (τ x) ∘ₗ (fderiv ℝ F x).toLinearMap) ∂μ :=
  Iff.rfl

end SteinDef

section HMinusOneAndStein
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [BorelSpace E] in
private lemma integrable_norm_adjoint_sq {μ : Measure E} {τ : E → E →ₗ[ℝ] E}
    (hτ : IsSteinKernel μ τ) (v : E) :
    Integrable (fun x ↦ ‖LinearMap.adjoint (τ x) v‖ ^ 2) μ := by
  let b := stdOrthonormalBasis ℝ E
  have hmeas : AEStronglyMeasurable (fun x ↦ ‖LinearMap.adjoint (τ x) v‖ ^ 2) μ := by
    rw [show (fun x : E ↦ ‖LinearMap.adjoint (τ x) v‖ ^ 2) = fun x ↦ ∑ i, ⟪τ x (b i), v⟫ ^ 2 by
      ext x; rw [← b.sum_sq_inner_right (LinearMap.adjoint (τ x) v)]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [LinearMap.adjoint_inner_right]]
    exact Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
      ((hτ.2.1 (b i)).inner (𝕜 := ℝ) aestronglyMeasurable_const).pow 2
  refine (hτ.2.2.1.const_mul (‖v‖ ^ 2)).mono' hmeas (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), ← b.sum_sq_inner_right (LinearMap.adjoint (τ x) v),
    (τ x).hsNormSq_eq_sum_sq_basis b, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [LinearMap.adjoint_inner_right, mul_comm (‖v‖ ^ 2)]
  simpa [sq_abs, mul_pow] using
    pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (τ x (b i)) v) 2

/-- **Unconditional Stein-kernel-to-$H^{-1}$ duality**: for every Stein kernel $\tau$ for $\mu$
and direction $v \in E$,
$\|\langle \cdot, v\rangle\|_{H^{-1}(\mu)}^2 \le \int \|\tau(x)^* v\|^2\,d\mu(x)$. -/
theorem IsSteinKernel.hMinusOneNormSq_coord_le {μ : Measure E} {τ : E → E →ₗ[ℝ] E}
    (hτ : IsSteinKernel μ τ) (v : E) :
    hMinusOneNormSq μ (fun x ↦ ⟪x, v⟫) ≤
      ENNReal.ofReal (∫ x, ‖LinearMap.adjoint (τ x) v‖ ^ 2 ∂μ) := by
  have := hτ.1
  rw [hMinusOneNormSq_def]
  refine iSup₂_le fun g hg ↦ iSup₂_le fun hsupp hgrad ↦ ENNReal.ofReal_le_ofReal ?_
  let F : E → E := fun x ↦ g x • v
  have htrace (x : E) :
      LinearMap.trace ℝ E (LinearMap.adjoint (τ x) ∘ₗ (fderiv ℝ F x).toLinearMap) =
        ⟪gradient g x, LinearMap.adjoint (τ x) v⟫ := by
    let b := stdOrthonormalBasis ℝ E
    have hdf : fderiv ℝ F x = (fderiv ℝ g x).smulRight v := by
      simpa [F] using ((hg.differentiable (by simp) x).hasFDerivAt.smul_const v).fderiv
    rw [LinearMap.trace_adjoint_comp_eq_sum_inner b (τ x)]
    have hterm (i : Fin (Module.finrank ℝ E)) :
        ⟪τ x (b i), (fderiv ℝ F x).toLinearMap (b i)⟫ =
          ⟪b i, gradient g x⟫ * ⟪b i, LinearMap.adjoint (τ x) v⟫ := by
      rw [ContinuousLinearMap.coe_coe, hdf, ContinuousLinearMap.smulRight_apply, inner_smul_right,
        LinearMap.adjoint_inner_right, real_inner_comm (gradient g x) (b i), gradient,
        InnerProductSpace.toDual_symm_apply]
    simp_rw [hterm]
    simpa [real_inner_comm] using b.sum_inner_mul_inner (gradient g x) (LinearMap.adjoint (τ x) v)
  have hlhs : ∫ x, ⟪x, v⟫ * g x ∂μ = ∫ x, ⟪gradient g x, LinearMap.adjoint (τ x) v⟫ ∂μ := by
    rw [show (fun x : E ↦ ⟪x, v⟫ * g x) = fun x ↦ ⟪x, F x⟫ by
      ext x; simp [F, inner_smul_right, mul_comm],
      hτ.2.2.2 F (hg.smul contDiff_const) hsupp.smul_right]
    exact integral_congr_ae (ae_of_all _ htrace)
  have hg_cont : Continuous (fun x ↦ ‖gradient g x‖) :=
    ((InnerProductSpace.toDual ℝ E).symm.continuous.comp (hg.continuous_fderiv (by simp))).norm
  have hmem_g : MemLp (fun x ↦ ‖gradient g x‖) 2 μ := by
    have hgs : HasCompactSupport (fun x ↦ ‖gradient g x‖ ^ 2) :=
      HasCompactSupport.of_support_subset_isCompact hsupp.isCompact fun x hx ↦
        by_contra fun hxc ↦ by
          simp only [Function.mem_support, ne_eq, sq_eq_zero_iff, norm_eq_zero, gradient,
            fderiv_eq_zero_of_not_mem_tsupport hxc, map_zero, not_true_eq_false] at hx
    have hint_g : Integrable (fun x ↦ ‖gradient g x‖ ^ 2) μ :=
      ((continuous_pow 2).comp hg_cont).integrable_of_hasCompactSupport hgs
    rw [← integrable_norm_rpow_iff hg_cont.aestronglyMeasurable two_ne_zero ENNReal.ofNat_ne_top]
    simpa [ENNReal.toReal_ofNat, Real.rpow_two] using hint_g
  have hmem_τv : MemLp (fun x ↦ ‖LinearMap.adjoint (τ x) v‖) 2 μ := by
    have hint_τv := integrable_norm_adjoint_sq hτ v
    have hmn : AEStronglyMeasurable (fun x ↦ ‖LinearMap.adjoint (τ x) v‖) μ := by
      rw [show (fun x : E ↦ ‖LinearMap.adjoint (τ x) v‖) =
        fun x ↦ Real.sqrt (‖LinearMap.adjoint (τ x) v‖ ^ 2) by
          ext x; exact (Real.sqrt_sq (norm_nonneg _)).symm]
      exact Real.continuous_sqrt.comp_aestronglyMeasurable hint_τv.aestronglyMeasurable
    rw [← integrable_norm_rpow_iff hmn two_ne_zero ENNReal.ofNat_ne_top]
    simpa [ENNReal.toReal_ofNat, Real.rpow_two] using hint_τv
  have hcs := real_inner_le_norm (hmem_g.toLp _) (hmem_τv.toLp _)
  have hinner_lp : ⟪hmem_g.toLp _, hmem_τv.toLp _⟫ =
      ∫ x, ‖gradient g x‖ * ‖LinearMap.adjoint (τ x) v‖ ∂μ := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hmem_g.coeFn_toLp, hmem_τv.coeFn_toLp] with x h1 h2; simp [h1, h2, mul_comm]
  rw [hinner_lp] at hcs
  have hnorm_lp {f : E → ℝ} (hf : MemLp f 2 μ) : ‖hf.toLp f‖ ^ 2 = ∫ x, f x ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_; filter_upwards [hf.coeFn_toLp] with x hx; simp [hx, sq]
  have habs : |∫ x, ⟪gradient g x, LinearMap.adjoint (τ x) v⟫ ∂μ| ≤
      ∫ x, ‖gradient g x‖ * ‖LinearMap.adjoint (τ x) v‖ ∂μ :=
    (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans
      (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
        (hmem_g.integrable_mul hmem_τv) (ae_of_all _ fun _ ↦ abs_real_inner_le_norm _ _))
  rw [hlhs]
  calc (∫ x, ⟪gradient g x, LinearMap.adjoint (τ x) v⟫ ∂μ) ^ 2
      = |∫ x, ⟪gradient g x, LinearMap.adjoint (τ x) v⟫ ∂μ| ^ 2 := (sq_abs _).symm
    _ ≤ (∫ x, ‖gradient g x‖ * ‖LinearMap.adjoint (τ x) v‖ ∂μ) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) habs 2
    _ ≤ (‖hmem_g.toLp _‖ * ‖hmem_τv.toLp _‖) ^ 2 :=
        pow_le_pow_left₀ (integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)) hcs 2
    _ = (∫ x, ‖gradient g x‖ ^ 2 ∂μ) * (∫ x, ‖LinearMap.adjoint (τ x) v‖ ^ 2 ∂μ) := by
        rw [mul_pow, hnorm_lp hmem_g, hnorm_lp hmem_τv]
    _ ≤ 1 * (∫ x, ‖LinearMap.adjoint (τ x) v‖ ^ 2 ∂μ) :=
        mul_le_mul_of_nonneg_right hgrad (integral_nonneg fun _ ↦ sq_nonneg _)
    _ = ∫ x, ‖LinearMap.adjoint (τ x) v‖ ^ 2 ∂μ := one_mul _

/-- **Summed Stein-kernel-to-$H^{-1}$ duality**: for any orthonormal basis $b$ and Stein kernel
$\tau$ for $\mu$,
$\sum_i \|\langle \cdot, b_i\rangle\|_{H^{-1}(\mu)}^2 \le \int \|\tau(x)\|_{\mathrm{HS}}^2\,d\mu$.
-/
theorem IsSteinKernel.sum_hMinusOneNormSq_le {ι : Type*} [Fintype ι]
    {μ : Measure E} {τ : E → E →ₗ[ℝ] E} (hτ : IsSteinKernel μ τ)
    (b : OrthonormalBasis ι ℝ E) :
    ∑ i, hMinusOneNormSq μ (fun x ↦ ⟪x, b i⟫) ≤ ENNReal.ofReal (∫ x, (τ x).hsNormSq ∂μ) := by
  calc ∑ i, hMinusOneNormSq μ (fun x ↦ ⟪x, b i⟫)
      ≤ ∑ i, ENNReal.ofReal (∫ x, ‖LinearMap.adjoint (τ x) (b i)‖ ^ 2 ∂μ) :=
        Finset.sum_le_sum fun i _ ↦ hτ.hMinusOneNormSq_coord_le (b i)
    _ = ENNReal.ofReal (∑ i, ∫ x, ‖LinearMap.adjoint (τ x) (b i)‖ ^ 2 ∂μ) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ integral_nonneg fun _ ↦ sq_nonneg _]
    _ = ENNReal.ofReal (∫ x, ∑ i, ‖LinearMap.adjoint (τ x) (b i)‖ ^ 2 ∂μ) := by
        rw [integral_finsetSum _ fun i _ ↦ integrable_norm_adjoint_sq hτ (b i)]
    _ = ENNReal.ofReal (∫ x, (τ x).hsNormSq ∂μ) := by
        congr 2; ext x; rw [← (LinearMap.adjoint (τ x)).hsNormSq_eq_sum_sq_basis b,
          LinearMap.hsNormSq_adjoint]

/-- Negative witness: on any nontrivial space $E$, the zero field is not a Stein kernel for
`stdGaussian E`. -/
theorem not_isSteinKernel_zero_stdGaussian [Nontrivial E] :
    ¬ IsSteinKernel (stdGaussian E) (fun _ ↦ 0) := by
  intro hτ
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let φ : ContDiffBump (0 : E) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hstein := hτ.2.2.2 (fun x ↦ φ x • x) (φ.contDiff.smul contDiff_id)
    φ.hasCompactSupport.smul_right
  simp only [map_zero, LinearMap.zero_comp, integral_zero, inner_smul_right,
    real_inner_self_eq_norm_sq] at hstein
  have hint : Integrable (fun x : E ↦ φ x * ‖x‖ ^ 2) (stdGaussian E) :=
    (φ.continuous.mul (continuous_norm.pow 2)).integrable_of_hasCompactSupport
      φ.hasCompactSupport.mul_right
  let u : E := (1 / (2 * ‖v‖)) • v
  have hu : ‖u‖ = 1 / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div, mul_inv, mul_assoc,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv), mul_one, one_div]
  have hsub : Metric.ball u (1 / 4) ⊆ Metric.closedBall (0 : E) 1 := fun x hx ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    have : ‖x - u‖ < 1 / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hx
    linarith [norm_le_norm_sub_add x u]
  have hmb : 0 < (stdGaussian E).real (Metric.ball u (1 / 4)) := by
    refine ENNReal.toReal_pos (ne_of_gt ?_) (measure_ne_top _ _)
    rw [TauCeti.Probability.stdGaussian_eq_withDensity_norm E,
      withDensity_apply _ measurableSet_ball]
    set c := (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) * Real.exp (-(1 : ℝ) / 2)
    calc (0 : ℝ≥0∞) < ENNReal.ofReal c * volume (Metric.ball u (1 / 4)) :=
          ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne'
            (Metric.isOpen_ball.measure_pos volume ⟨u, Metric.mem_ball_self (by positivity)⟩).ne'
      _ = ∫⁻ _ in Metric.ball u (1 / 4), ENNReal.ofReal c := (setLIntegral_const _ _).symm
      _ ≤ _ := setLIntegral_mono' measurableSet_ball fun x hx ↦ ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
              have hx1 : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hsub hx
              nlinarith [norm_nonneg x])) (by positivity))
  have hge : (1 / 16 : ℝ) * (stdGaussian E).real (Metric.ball u (1 / 4)) ≤
      ∫ x in Metric.ball u (1 / 4), φ x * ‖x‖ ^ 2 ∂(stdGaussian E) := by
    rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
    refine setIntegral_mono_on (integrableOn_const (measure_ne_top _ _)) hint.integrableOn
      measurableSet_ball fun x hx ↦ ?_
    have : ‖x - u‖ < 1 / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hx
    have hnx : 1 / 4 ≤ ‖x‖ := by have := norm_sub_norm_le u x; rw [norm_sub_rev] at this; linarith
    rw [φ.one_of_mem_closedBall (hsub hx), one_mul]; nlinarith
  have hle := setIntegral_le_integral (s := Metric.ball u (1 / 4)) hint
    (ae_of_all _ fun _ ↦ mul_nonneg φ.nonneg (sq_nonneg _))
  linarith

end HMinusOneAndStein

/-- **Gaussian Stein kernel witness**: the constant identity operator `fun _ ↦ LinearMap.id` is a
Stein kernel for `stdGaussian E` (multivariate Gaussian integration by parts). -/
theorem isSteinKernel_id_stdGaussian (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    IsSteinKernel (stdGaussian E) (fun _ ↦ LinearMap.id) := by
  refine ⟨inferInstance, fun _ ↦ aestronglyMeasurable_const, integrable_const _,
    fun F hF hsupp ↦ ?_⟩
  cases hd : Module.finrank ℝ E with
  | zero =>
    have : Subsingleton E := Module.finrank_zero_iff.mp hd
    have h0 : ∀ x : E, x = 0 := fun x ↦ Subsingleton.elim x 0
    simp [h0]
  | succ m =>
    let b : OrthonormalBasis (Fin (m + 1)) ℝ E :=
      (stdOrthonormalBasis ℝ E).reindex (finCongr hd)
    let φ : (Fin (m + 1) → ℝ) → E := fun y ↦ ∑ j, y j • b j
    have hφ_cont : Continuous φ := by fun_prop
    let hφ_homeo : (Fin (m + 1) → ℝ) ≃ₜ E :=
      (WithLp.linearEquiv 2 ℝ (Fin (m + 1) → ℝ)).symm.toContinuousLinearEquiv.toHomeomorph.trans
        b.repr.symm.toHomeomorph
    have hφ_eq : φ = hφ_homeo := by
      ext y; apply b.repr.injective; ext j
      simp [φ, hφ_homeo, Pi.single_apply]
    have hsupp_comp : HasCompactSupport (F ∘ φ) := hφ_eq ▸ hsupp.comp_homeomorph hφ_homeo
    have htr_fn : (fun x : E ↦ LinearMap.trace ℝ E (LinearMap.adjoint (LinearMap.id : E →ₗ[ℝ] E) ∘ₗ
        (fderiv ℝ F x).toLinearMap)) = fun x ↦ ∑ i, ⟪b i, fderiv ℝ F x (b i)⟫ := by
      ext x; rw [LinearMap.trace_adjoint_comp_eq_sum_inner b LinearMap.id]; simp
    have hcont_df (i : Fin (m + 1)) : Continuous (fun y ↦ ⟪b i, fderiv ℝ F (φ y) (b i)⟫) :=
      continuous_const.inner
        (((hF.continuous_fderiv (by simp)).comp hφ_cont).clm_apply continuous_const)
    have hsupp_df (i : Fin (m + 1)) :
        HasCompactSupport (fun y ↦ ⟪b i, fderiv ℝ F (φ y) (b i)⟫) :=
      HasCompactSupport.of_support_subset_isCompact hsupp_comp.isCompact fun y hy ↦
        by_contra fun hny ↦ by
          have hny' : φ y ∉ tsupport F := by
            rw [hφ_eq] at hny ⊢; rwa [tsupport_comp_eq_preimage F hφ_homeo] at hny
          simp [fderiv_eq_zero_of_not_mem_tsupport hny'] at hy
    let μg : Measure (Fin (m + 1) → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
    have hsupp_g (i : Fin (m + 1)) : HasCompactSupport (fun y ↦ ⟪b i, F (φ y)⟫) :=
      hsupp_comp.comp_left (g := fun v ↦ ⟪b i, v⟫) (inner_zero_right (b i))
    have hint_l (i : Fin (m + 1)) : Integrable (fun y ↦ y i * ⟪b i, F (φ y)⟫) μg :=
      ((continuous_apply i).mul (continuous_const.inner (hF.continuous.comp hφ_cont)))
        |>.integrable_of_hasCompactSupport (hsupp_g i).mul_left
    have hint_r (i : Fin (m + 1)) : Integrable (fun y ↦ ⟪b i, fderiv ℝ F (φ y) (b i)⟫) μg :=
      (hcont_df i).integrable_of_hasCompactSupport (hsupp_df i)
    have htr_cont : Continuous (fun x : E ↦ ∑ i, ⟪b i, fderiv ℝ F x (b i)⟫) := by
      have hdf_cont : Continuous (fderiv ℝ F) := hF.continuous_fderiv (by simp)
      fun_prop
    rw [stdGaussian_eq_map_pi_orthonormalBasis b, htr_fn,
      integral_map hφ_cont.measurable.aemeasurable
        (continuous_id.inner hF.continuous).aestronglyMeasurable,
      integral_map hφ_cont.measurable.aemeasurable htr_cont.aestronglyMeasurable]
    simp_rw [show ∀ y : Fin (m + 1) → ℝ, ⟪φ y, F (φ y)⟫ = ∑ i, y i * ⟪b i, F (φ y)⟫ from
      fun y ↦ by simp only [φ, sum_inner, inner_smul_left, RCLike.conj_to_real]]
    rw [integral_finsetSum (f := fun i y ↦ y i * ⟪b i, F (φ y)⟫) _ fun i _ ↦ hint_l i,
      integral_finsetSum (f := fun i y ↦ ⟪b i, fderiv ℝ F (φ y) (b i)⟫) _ fun i _ ↦ hint_r i]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    let μr : Measure (Fin m → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
    let inv := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i).symm
    have hmp : MeasurePreserving inv ((gaussianReal 0 1).prod μr) μg :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ gaussianReal 0 1) i).symm
    have hint_l' : Integrable (fun x : ℝ × (Fin m → ℝ) ↦ inv x i * ⟪b i, F (φ (inv x))⟫)
        ((gaussianReal 0 1).prod μr) :=
      (hmp.integrable_comp_emb inv.measurableEmbedding).mpr (hint_l i)
    have hint_r' : Integrable (fun x : ℝ × (Fin m → ℝ) ↦ ⟪b i, fderiv ℝ F (φ (inv x)) (b i)⟫)
        ((gaussianReal 0 1).prod μr) :=
      (hmp.integrable_comp_emb inv.measurableEmbedding).mpr (hint_r i)
    rw [← hmp.integral_comp' (g := fun y ↦ y i * ⟪b i, F (φ y)⟫),
      ← hmp.integral_comp' (g := fun y ↦ ⟪b i, fderiv ℝ F (φ y) (b i)⟫),
      integral_prod_symm _ hint_l', integral_prod_symm _ hint_r']
    obtain ⟨M1, hM1⟩ := (hsupp_g i).exists_bound_of_continuous
      (continuous_const.inner (hF.continuous.comp hφ_cont))
    obtain ⟨M2, hM2⟩ := (hsupp_df i).exists_bound_of_continuous (hcont_df i)
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    let h1d : ℝ → ℝ := fun t ↦ ⟪b i, F (φ (i.insertNth t z))⟫
    have hlin (t s : ℝ) : φ (i.insertNth s z) = φ (i.insertNth t z) + (s - t) • b i := by
      refine eq_add_of_sub_eq' ?_
      simp only [φ, ← Finset.sum_sub_distrib, ← sub_smul]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji; simp [Fin.insertNth_apply_succAbove]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hderiv (t : ℝ) : HasDerivAt h1d ⟪b i, fderiv ℝ F (φ (i.insertNth t z)) (b i)⟫ t := by
      have hupd : HasDerivAt (fun s : ℝ ↦ φ (i.insertNth s z)) (b i) t := by
        rw [funext (hlin t)]
        simpa using ((hasDerivAt_id t).sub_const t |>.smul_const (b i)).const_add
          (φ (i.insertNth t z))
      have hF' := ((hF.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt t hupd
      exact (hasDerivAt_const t (b i)).inner ℝ hF' |>.congr_deriv (by simp)
    have hh_diff : Differentiable ℝ h1d := fun t ↦ (hderiv t).differentiableAt
    have hibp := TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal h1d hh_diff
      (((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul M1).mono'
        (measurable_id.aestronglyMeasurable.mul hh_diff.continuous.aestronglyMeasurable)
        (ae_of_all _ fun t ↦ by
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm M1]
          exact mul_le_mul_of_nonneg_left (by simpa [h1d] using hM1 (i.insertNth t z))
            (abs_nonneg t)))
      ((integrable_const M2).mono' (measurable_deriv h1d).aestronglyMeasurable
        (ae_of_all _ fun t ↦ by
          rw [Real.norm_eq_abs, (hderiv t).deriv]; simpa using hM2 (i.insertNth t z)))
    simpa [inv, h1d, fun t ↦ (hderiv t).deriv, Fin.insertNth_apply_same] using hibp

/-! ### 5. Third-Moment Matrix and Parameter $\kappa_n$ -/

section ThirdMoment
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma integrable_third_smul_of_memLp_three {μ : Measure E} (hμ : MemLp (id : E → E) 3 μ)
    (θ v : E) : Integrable (fun x : E ↦ (⟪x, θ⟫ * ⟪x, v⟫) • x) μ := by
  refine ((integrable_norm_pow_of_memLp (by norm_num) hμ).const_mul (‖θ‖ * ‖v‖)).mono'
    (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_mul]
  calc |⟪x, θ⟫| * |⟪x, v⟫| * ‖x‖ ≤ (‖x‖ * ‖θ‖) * (‖x‖ * ‖v‖) * ‖x‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul (abs_real_inner_le_norm x θ)
          (abs_real_inner_le_norm x v) (abs_nonneg _) (by positivity)) (norm_nonneg x)
    _ = ‖θ‖ * ‖v‖ * ‖x‖ ^ 3 := by ring

/-- The **third-moment matrix** $M_3(\mu, \theta) = \mathbb{E}[\langle X, \theta\rangle
X \otimes X]$ as $v \mapsto \int \langle x, \theta\rangle \langle x, v\rangle x\,d\mu(x)$ when
`MemLp id 3 μ` (zero otherwise). -/
def thirdMomentMatrix (μ : Measure E) (θ : E) : E →ₗ[ℝ] E := by
  classical
  exact if h : MemLp (id : E → E) 3 μ then
    { toFun := fun v ↦ ∫ x, (⟪x, θ⟫ * ⟪x, v⟫) • x ∂μ
      map_add' := fun u v ↦ by
        simp_rw [inner_add_right, mul_add, add_smul]
        exact integral_add (integrable_third_smul_of_memLp_three h θ u)
          (integrable_third_smul_of_memLp_three h θ v)
      map_smul' := fun c v ↦ by
        simp only [inner_smul_right, mul_left_comm, RingHom.id_apply]
        simp_rw [mul_smul]; rw [integral_smul] }
  else 0

/-- Definitional unfolding of `MeasureTheory.thirdMomentMatrix`. -/
theorem thirdMomentMatrix_def (μ : Measure E) (hμ : MemLp (id : E → E) 3 μ) (θ v : E) :
    thirdMomentMatrix μ θ v = ∫ x, (⟪x, θ⟫ * ⟪x, v⟫) • x ∂μ := by
  classical simp [thirdMomentMatrix, hμ]

/-- Trilinear evaluation: $\langle M_3(\mu, \theta) v, w\rangle = \int \langle x, \theta\rangle
\langle x, v\rangle \langle x, w\rangle\,d\mu$. -/
theorem inner_thirdMomentMatrix {μ : Measure E} (hμ : MemLp (id : E → E) 3 μ) (θ v w : E) :
    ⟪thirdMomentMatrix μ θ v, w⟫ = ∫ x, ⟪x, θ⟫ * ⟪x, v⟫ * ⟪x, w⟫ ∂μ := by
  rw [thirdMomentMatrix_def μ hμ, real_inner_comm]
  simpa [innerSL_apply_apply, inner_smul_right, real_inner_comm, mul_assoc, mul_comm, mul_left_comm]
    using ((innerSL ℝ w).integral_comp_comm (integrable_third_smul_of_memLp_three hμ θ v)).symm

/-- `thirdMomentMatrix μ θ` is symmetric. -/
theorem thirdMomentMatrix_isSymmetric (μ : Measure E) (θ : E) :
    (thirdMomentMatrix μ θ).IsSymmetric := by
  classical
  by_cases hμ : MemLp (id : E → E) 3 μ
  · intro u v; rw [inner_thirdMomentMatrix hμ, real_inner_comm, inner_thirdMomentMatrix hμ]
    congr 1; ext x; ring
  · simp [thirdMomentMatrix, hμ]

/-- Every symmetric (negation-invariant) measure has vanishing third-moment matrix. -/
theorem thirdMomentMatrix_eq_zero_of_isNegInvariant {μ : Measure E}
    (hneg : μ.map Neg.neg = μ) (θ : E) : thirdMomentMatrix μ θ = 0 := by
  classical
  by_cases hμ : MemLp (id : E → E) 3 μ
  · ext v; apply ext_inner_right ℝ; intro w
    rw [inner_thirdMomentMatrix hμ, LinearMap.zero_apply, inner_zero_left]
    have h1 : ∫ x, ⟪x, θ⟫ * ⟪x, v⟫ * ⟪x, w⟫ ∂μ = ∫ x, ⟪-x, θ⟫ * ⟪-x, v⟫ * ⟪-x, w⟫ ∂μ := by
      conv_lhs => rw [← hneg]
      rw [integral_map (by fun_prop) (by fun_prop)]
    simp_rw [inner_neg_left, neg_mul, mul_neg, neg_neg, neg_mul] at h1
    rw [integral_neg] at h1; linarith
  · simp [thirdMomentMatrix, hμ]

/-- Positive witness: `stdGaussian E` has vanishing third-moment matrix. -/
@[simp, grind =]
theorem thirdMomentMatrix_stdGaussian (θ : E) : thirdMomentMatrix (stdGaussian E) θ = 0 :=
  thirdMomentMatrix_eq_zero_of_isNegInvariant
    (stdGaussian_map (LinearIsometryEquiv.neg ℝ : E ≃ₗᵢ[ℝ] E)) θ

/-- Quadratic-form integral identity: $\|M_3(\mu, \theta)\|_{\mathrm{HS}}^2 = \int \langle x, \theta
\rangle \langle M_3(\mu, \theta) x, x\rangle\,d\mu(x)$. -/
theorem hsNormSq_thirdMomentMatrix_eq_integral {μ : Measure E} (hμ : MemLp (id : E → E) 3 μ)
    (θ : E) :
    (thirdMomentMatrix μ θ).hsNormSq = ∫ x, ⟪x, θ⟫ * ⟪thirdMomentMatrix μ θ x, x⟫ ∂μ := by
  let B := thirdMomentMatrix μ θ
  let b := stdOrthonormalBasis ℝ E
  have h3 := integrable_norm_pow_of_memLp (by norm_num) hμ
  have hle (x : E) (l : Fin (Module.finrank ℝ E)) : |⟪x, b l⟫| ≤ ‖x‖ := by
    simpa [b.orthonormal.1 l] using abs_real_inner_le_norm x (b l)
  have hint (i j : Fin (Module.finrank ℝ E)) :
      Integrable (fun x : E ↦ ⟪B (b i), b j⟫ * (⟪x, θ⟫ * ⟪x, b i⟫ * ⟪x, b j⟫)) μ :=
    (h3.const_mul (|⟪B (b i), b j⟫| * ‖θ‖)).mono' (by fun_prop) (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
      calc |⟪B (b i), b j⟫| * (|⟪x, θ⟫| * |⟪x, b i⟫| * |⟪x, b j⟫|)
          ≤ |⟪B (b i), b j⟫| * ((‖x‖ * ‖θ‖) * ‖x‖ * ‖x‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul (abs_real_inner_le_norm x θ)
              (hle x i) (abs_nonneg _) (by positivity)) (hle x j) (abs_nonneg _) (by positivity))
              (abs_nonneg _)
        _ = |⟪B (b i), b j⟫| * ‖θ‖ * ‖x‖ ^ 3 := by ring)
  have hexp (x : E) : ⟪x, θ⟫ * ⟪B x, x⟫ =
      ∑ i, ∑ j, ⟪B (b i), b j⟫ * (⟪x, θ⟫ * ⟪x, b i⟫ * ⟪x, b j⟫) := by
    have hx : x = ∑ i, ⟪x, b i⟫ • b i := by simpa [real_inner_comm] using (b.sum_repr' x).symm
    have hBxx : ⟪B x, x⟫ = ∑ i, ∑ j, ⟪B (b i), b j⟫ * (⟪x, b i⟫ * ⟪x, b j⟫) := by
      conv_lhs => rw [hx, map_sum, sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, inner_smul_left, RCLike.conj_to_real, inner_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [inner_smul_right]; ring
    rw [hBxx, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [B.hsNormSq_eq_sum_sq_basis b, funext hexp,
    integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← b.sum_sq_inner_right (B (b i)), integral_finsetSum _ fun j _ ↦ hint i j]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [integral_const_mul, ← inner_thirdMomentMatrix hμ θ (b i) (b j),
      real_inner_comm (B (b i)), sq]

/-- **Algebraic third-moment identity**: for any orthonormal basis $b$ and probability measure $\mu$
with `MemLp id 3 μ`,
$\sum_i \|M_3(\mu, b_i)\|_{\mathrm{HS}}^2 = \iint \langle x, y\rangle^3\,d\mu(x)\,d\mu(y)$. -/
theorem sum_hsNormSq_thirdMomentMatrix_eq_integral_inner_cube {ι : Type*} [Fintype ι]
    {μ : Measure E} [IsProbabilityMeasure μ] (hμ : MemLp (id : E → E) 3 μ)
    (b : OrthonormalBasis ι ℝ E) :
    ∑ i, (thirdMomentMatrix μ (b i)).hsNormSq = ∫ p : E × E, ⟪p.1, p.2⟫ ^ 3 ∂(μ.prod μ) := by
  have hcoord3 (i j k : ι) : Integrable (fun x : E ↦ ⟪x, b i⟫ * ⟪x, b j⟫ * ⟪x, b k⟫) μ :=
    (integrable_norm_pow_of_memLp (by norm_num) hμ).mono' (by fun_prop) (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have hle (l : ι) : |⟪x, b l⟫| ≤ ‖x‖ := by
        simpa [b.orthonormal.1 l] using abs_real_inner_le_norm x (b l)
      calc |⟪x, b i⟫| * |⟪x, b j⟫| * |⟪x, b k⟫| ≤ ‖x‖ * ‖x‖ * ‖x‖ :=
            mul_le_mul (mul_le_mul (hle i) (hle j) (abs_nonneg _) (norm_nonneg _)) (hle k)
              (abs_nonneg _) (by positivity)
        _ = ‖x‖ ^ 3 := by ring)
  have hpi (i j k : ι) := (hcoord3 i j k).mul_prod (hcoord3 i j k)
  calc ∑ i, (thirdMomentMatrix μ (b i)).hsNormSq
      = ∑ i, ∑ j, ∑ k, (∫ x, ⟪x, b i⟫ * ⟪x, b j⟫ * ⟪x, b k⟫ ∂μ) ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [(thirdMomentMatrix μ (b i)).hsNormSq_eq_sum_sq_basis b]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← b.sum_sq_inner_right (thirdMomentMatrix μ (b i) (b j))]
          exact Finset.sum_congr rfl fun k _ ↦ by
            rw [real_inner_comm ((thirdMomentMatrix μ (b i)) (b j)) (b k),
              inner_thirdMomentMatrix hμ]
    _ = ∑ i, ∑ j, ∑ k, ∫ p : E × E, (⟪p.1, b i⟫ * ⟪p.1, b j⟫ * ⟪p.1, b k⟫) *
          (⟪p.2, b i⟫ * ⟪p.2, b j⟫ * ⟪p.2, b k⟫) ∂(μ.prod μ) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
          Finset.sum_congr rfl fun k _ ↦ by rw [sq, ← integral_prod_mul]
    _ = ∫ p : E × E, ∑ i, ∑ j, ∑ k, (⟪p.1, b i⟫ * ⟪p.1, b j⟫ * ⟪p.1, b k⟫) *
          (⟪p.2, b i⟫ * ⟪p.2, b j⟫ * ⟪p.2, b k⟫) ∂(μ.prod μ) := by
        rw [integral_finsetSum _ fun i _ ↦
          integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hpi i j k]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hpi i j k]
        exact Finset.sum_congr rfl fun j _ ↦ (integral_finsetSum _ fun k _ ↦ hpi i j k).symm
    _ = ∫ p : E × E, ⟪p.1, p.2⟫ ^ 3 ∂(μ.prod μ) := by
        congr 1; ext ⟨x, y⟩
        have hxy : ⟪x, y⟫ = ∑ i, ⟪x, b i⟫ * ⟪y, b i⟫ := by
          simpa [real_inner_comm] using (b.sum_inner_mul_inner x y).symm
        rw [hxy, pow_three, Finset.sum_mul_sum]; simp_rw [Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
          Finset.sum_congr rfl fun k _ ↦ by ring

end ThirdMoment

/-- The **third-moment parameter** $\kappa_n = \sup_{\mu, \|\theta\|=1}
\|M_3(\mu, \theta)\|_{\mathrm{HS}} \in [0, \infty]$ over all isotropic log-concave probability
measures $\mu$ on $\mathbb{R}^n$. -/
def thirdMomentParam (n : ℕ) : ℝ≥0∞ :=
  ⨆ (μ : Measure (EuclideanSpace ℝ (Fin n))) (_ : IsLogConcaveMeasure μ)
    (_ : IsProbIsotropicMeasure μ) (θ : EuclideanSpace ℝ (Fin n)) (_ : ‖θ‖ = 1),
    ENNReal.ofReal (Real.sqrt (thirdMomentMatrix μ θ).hsNormSq)

/-- Definitional unfolding of `MeasureTheory.thirdMomentParam`. -/
theorem thirdMomentParam_def (n : ℕ) :
    thirdMomentParam n =
      ⨆ (μ : Measure (EuclideanSpace ℝ (Fin n))) (_ : IsLogConcaveMeasure μ)
        (_ : IsProbIsotropicMeasure μ) (θ : EuclideanSpace ℝ (Fin n)) (_ : ‖θ‖ = 1),
        ENNReal.ofReal (Real.sqrt (thirdMomentMatrix μ θ).hsNormSq) := rfl

/-- Any isotropic log-concave measure and unit direction bound `thirdMomentParam` from below. -/
theorem le_thirdMomentParam {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hlc : IsLogConcaveMeasure μ) (hiso : IsProbIsotropicMeasure μ)
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : ‖θ‖ = 1) :
    ENNReal.ofReal (Real.sqrt (thirdMomentMatrix μ θ).hsNormSq) ≤ thirdMomentParam n :=
  le_iSup_of_le μ (le_iSup_of_le hlc (le_iSup_of_le hiso (le_iSup_of_le θ
    (le_iSup_of_le hθ le_rfl))))

/-! ### 6. Canonical standard Lean axioms External-Pillar Interfaces -/

section ExternalPillarInterfaces
variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Log-concave $H^{-1}$ inequality interface** (Klartag / Barthe--Klartag):
$\mathrm{Var}_\mu(f) \le \sum_i \|\langle \nabla f, b_i\rangle\|_{H^{-1}(\mu)}^2$. -/
def HasLogConcaveHMinusOne : Prop :=
  ∀ (μ : Measure E), IsLogConcaveMeasure μ → IsCenteredMeasure μ →
    ∀ (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E) (f : E → ℝ),
      ContDiff ℝ 1 f → MemLp f 2 μ → MemLp (gradient f) 2 μ →
      ENNReal.ofReal (variance f μ) ≤ ∑ i, hMinusOneNormSq μ (fun x ↦ ⟪gradient f x, b i⟫)

/-- Definitional unfolding of `MeasureTheory.HasLogConcaveHMinusOne`. -/
theorem hasLogConcaveHMinusOne_def :
    HasLogConcaveHMinusOne E ↔
      ∀ (μ : Measure E), IsLogConcaveMeasure μ → IsCenteredMeasure μ →
        ∀ (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E) (f : E → ℝ),
          ContDiff ℝ 1 f → MemLp f 2 μ → MemLp (gradient f) 2 μ →
          ENNReal.ofReal (variance f μ) ≤ ∑ i, hMinusOneNormSq μ (fun x ↦ ⟪gradient f x, b i⟫) :=
  Iff.rfl

/-- **Chen--Klartag moment-measure Stein kernel bound interface**: every centered log-concave
probability measure admits a Stein kernel $\tau$ with
$\int \|\tau(x)\|_{\mathrm{HS}}^2\,d\mu \le 2 \|\Sigma_\mu\|_{\mathrm{HS}}^2$. -/
def HasLogConcaveSteinKernelBound : Prop :=
  ∀ (μ : Measure E), IsLogConcaveMeasure μ → IsCenteredMeasure μ →
    ∃ τ : E → E →ₗ[ℝ] E, IsSteinKernel μ τ ∧
      ∫ x, (τ x).hsNormSq ∂μ ≤ 2 * (measureCovarianceOp μ).hsNormSq

/-- Definitional unfolding of `MeasureTheory.HasLogConcaveSteinKernelBound`. -/
theorem hasLogConcaveSteinKernelBound_def :
    HasLogConcaveSteinKernelBound E ↔
      ∀ (μ : Measure E), IsLogConcaveMeasure μ → IsCenteredMeasure μ →
        ∃ τ : E → E →ₗ[ℝ] E, IsSteinKernel μ τ ∧
          ∫ x, (τ x).hsNormSq ∂μ ≤ 2 * (measureCovarianceOp μ).hsNormSq := Iff.rfl

/-- **Anisotropic thin-shell bound interface** parameterized by constant $C \in \mathbb{R}$:
$\mathrm{Var}_\mu(\|X\|^2) \le C \|\Sigma_\mu\|_{\mathrm{HS}}^2$. -/
def HasAnisotropicThinShellBound (C : ℝ) : Prop :=
  ∀ (μ : Measure E), IsLogConcaveMeasure μ → IsCenteredMeasure μ →
    variance (fun x : E ↦ ‖x‖ ^ 2) μ ≤ C * (measureCovarianceOp μ).hsNormSq

/-- Definitional unfolding of `MeasureTheory.HasAnisotropicThinShellBound`. -/
theorem hasAnisotropicThinShellBound_def (C : ℝ) :
    HasAnisotropicThinShellBound E C ↔
      ∀ (μ : Measure E), IsLogConcaveMeasure μ → IsCenteredMeasure μ →
        variance (fun x : E ↦ ‖x‖ ^ 2) μ ≤ C * (measureCovarianceOp μ).hsNormSq := Iff.rfl

end ExternalPillarInterfaces

/-- Specialization of `HasLogConcaveHMinusOne` to $f(x) = \|x\|^2$. -/
theorem HasLogConcaveHMinusOne.variance_norm_sq_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hH1 : HasLogConcaveHMinusOne E) {μ : Measure E} (hlc : IsLogConcaveMeasure μ)
    (hc : IsCenteredMeasure μ) (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E) :
    ENNReal.ofReal (variance (fun x : E ↦ ‖x‖ ^ 2) μ) ≤
      4 * ∑ i, hMinusOneNormSq μ (fun x ↦ ⟪x, b i⟫) := by
  have hsq : (fun x : E ↦ ‖x‖ ^ 2) = fun x ↦ ⟪x, x⟫ :=
    funext fun x ↦ (real_inner_self_eq_norm_sq x).symm
  have hgrad (x : E) : gradient (fun y : E ↦ ‖y‖ ^ 2) x = (2 : ℝ) • x := by
    apply ext_inner_right ℝ; intro v
    have hd : HasFDerivAt (fun y : E ↦ ⟪y, y⟫)
        (fderivInnerCLM ℝ (x, x) ∘L (ContinuousLinearMap.id ℝ E).prod (ContinuousLinearMap.id ℝ E))
        x := (hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)
    rw [gradient, InnerProductSpace.toDual_symm_apply, hsq, hd.fderiv]
    simp [fderivInnerCLM_apply, inner_smul_left, real_inner_comm, two_mul]
  have hf_mem : MemLp (fun x : E ↦ ‖x‖ ^ 2) 2 μ := by
    rw [← integrable_norm_rpow_iff (by fun_prop) two_ne_zero ENNReal.ofNat_ne_top]
    simpa [ENNReal.toReal_ofNat, Real.rpow_two, ← pow_mul] using hlc.integrable_norm_pow 4
  have h := hH1 μ hlc hc b (fun x : E ↦ ‖x‖ ^ 2) (hsq ▸ contDiff_id.inner ℝ contDiff_id) hf_mem
    (funext hgrad ▸ (hlc.memLp_id_nat 2).const_smul (2 : ℝ))
  rw [Finset.mul_sum]
  exact h.trans_eq (Finset.sum_congr rfl fun i _ ↦ by
    rw [show (fun x : E ↦ ⟪gradient (fun y : E ↦ ‖y‖ ^ 2) x, b i⟫) = fun x ↦ 2 * ⟪x, b i⟫ by
      ext x; rw [hgrad x, inner_smul_left]; simp, hMinusOneNormSq_const_mul]; norm_num)

/-- **Conditional thin-shell bridge**: combining `HasLogConcaveHMinusOne` and
`HasLogConcaveSteinKernelBound` yields `HasAnisotropicThinShellBound E 8`. -/
theorem hasAnisotropicThinShellBound_of_hMinusOne_and_steinKernel {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (hH1 : HasLogConcaveHMinusOne E) (hSK : HasLogConcaveSteinKernelBound E) :
    HasAnisotropicThinShellBound E 8 := by
  intro μ hlc hc
  obtain ⟨τ, hτ, hE⟩ := hSK μ hlc hc
  have h3 : ENNReal.ofReal (variance (fun x : E ↦ ‖x‖ ^ 2) μ) ≤
      ENNReal.ofReal (4 * ∫ x, (τ x).hsNormSq ∂μ) := by
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), show ENNReal.ofReal 4 = 4 by norm_num]
    exact (hH1.variance_norm_sq_le hlc hc (stdOrthonormalBasis ℝ E)).trans
      (mul_le_mul' le_rfl (hτ.sum_hMinusOneNormSq_le (stdOrthonormalBasis ℝ E)))
  have h4 := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num)
    (integral_nonneg fun x ↦ (τ x).hsNormSq_nonneg))).mp h3
  linarith

/-- **Sharpness of the constant $8$ in `HasAnisotropicThinShellBound`**: for every $n > 0$ and
every $C < 8$, `HasAnisotropicThinShellBound (EuclideanSpace ℝ (Fin n)) C` is false. -/
theorem not_hasAnisotropicThinShellBound_of_lt_eight {n : ℕ} (hn : 0 < n) {C : ℝ} (hC : C < 8) :
    ¬ HasAnisotropicThinShellBound (EuclideanSpace ℝ (Fin n)) C := by
  intro hbound
  have hiso := isProbIsotropicMeasure_centeredExpMeasure n
  have hle := hbound (centeredExpMeasure n) (isLogConcaveMeasure_centeredExpMeasure n)
    hiso.isCenteredMeasure
  rw [variance_norm_sq_centeredExpMeasure n, hiso.measureCovarianceOp_eq_id, LinearMap.hsNormSq_id,
    finrank_euclideanSpace_fin] at hle
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  nlinarith

/-- **Stochastic-localization gauge comparison interface** (Eldan--Lehec / Bizeul--Klartag,
parameterized by $\kappa \ge 1$ with $\kappa_n \le \kappa$): for every $n \ge 2$, isotropic
log-concave $\mu$ on $\mathbb{R}^n$, and compact convex body $K$ with $0 \in \mathrm{int}(K)$,
$\mathbb{E}\|G\|_K / (C \kappa \sqrt{\log n}) \le \mathbb{E}\|X\|_K \le
C \kappa \sqrt{\log n}\,\mathbb{E}\|G\|_K$. -/
def HasStochasticLocGaugeComparison : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 2 ≤ n → ∀ κ : ℝ, 1 ≤ κ →
    thirdMomentParam n ≤ ENNReal.ofReal κ →
    ∀ (μ : Measure (EuclideanSpace ℝ (Fin n))),
      IsLogConcaveMeasure μ → IsProbIsotropicMeasure μ →
    ∀ (K : Set (EuclideanSpace ℝ (Fin n))),
      Convex ℝ K → IsCompact K → (0 : EuclideanSpace ℝ (Fin n)) ∈ interior K →
      (∫ x, gauge K x ∂(stdGaussian (EuclideanSpace ℝ (Fin n)))) /
          (C * κ * Real.sqrt (Real.log n)) ≤ ∫ x, gauge K x ∂μ ∧
        ∫ x, gauge K x ∂μ ≤
          (C * κ * Real.sqrt (Real.log n)) *
            ∫ x, gauge K x ∂(stdGaussian (EuclideanSpace ℝ (Fin n)))

/-- Definitional unfolding of `MeasureTheory.HasStochasticLocGaugeComparison`. -/
theorem hasStochasticLocGaugeComparison_def :
    HasStochasticLocGaugeComparison ↔
      ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 2 ≤ n → ∀ κ : ℝ, 1 ≤ κ →
        thirdMomentParam n ≤ ENNReal.ofReal κ →
        ∀ (μ : Measure (EuclideanSpace ℝ (Fin n))),
          IsLogConcaveMeasure μ → IsProbIsotropicMeasure μ →
        ∀ (K : Set (EuclideanSpace ℝ (Fin n))),
          Convex ℝ K → IsCompact K → (0 : EuclideanSpace ℝ (Fin n)) ∈ interior K →
          (∫ x, gauge K x ∂(stdGaussian (EuclideanSpace ℝ (Fin n)))) /
              (C * κ * Real.sqrt (Real.log n)) ≤ ∫ x, gauge K x ∂μ ∧
            ∫ x, gauge K x ∂μ ≤
              (C * κ * Real.sqrt (Real.log n)) *
                ∫ x, gauge K x ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) := Iff.rfl

end MeasureTheory
