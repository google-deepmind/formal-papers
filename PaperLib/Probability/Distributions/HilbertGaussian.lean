/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass
public import Mathlib.Probability.Distributions.Gaussian.CharFun
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import TauCeti.Analysis.Normed.Lp.Diagonal.Positive
public import TauCeti.Probability.Distributions.Gaussian.Support

import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Positive
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.Probability.Independence.InfinitePi

/-!
# Hilbert-Space Gaussian Measures, Centered Covariance Operators, and Karhunen–Loève Expansions

This module develops second-order and Gaussian Borel probability measure theory on real Hilbert
spaces:

1. **Centered covariance operator** (`ProbabilityTheory.centeredCovarianceOperator`): the bounded
   self-adjoint positive trace-class Riesz operator `C_μ : H →L[ℝ] H` representing Mathlib's
   centered `ProbabilityTheory.covarianceBilin μ` (distinct from Mathlib's uncentered
   `ProbabilityTheory.covarianceOperator μ`), with isometric difference identity, Ky Fan / Bessel
   trace-class bound, and Parseval trace formula `C_μ.operatorTrace = ∫ z, ‖z - μ[id]‖ ^ 2 ∂μ`.
2. **Diagonal covariance operators** (`ProbabilityTheory.hilbertBasisDiagCLM`): canonical bounded,
   self-adjoint, positive, and trace-class diagonal operators along an arbitrary `HilbertBasis`.
3. **Karhunen–Loève expansions and `hilbertGaussian m C`**: unconditional `L²` convergence of
   Karhunen–Loève partial sums, characteristic-function identification, top-down orthogonal
   eigenfunction coordinates, and canonical construction with existence and uniqueness of
   `hilbertGaussian m C` for every `m : H` and positive trace-class `C : H →L[ℝ] H`.
4. **Topological support and infinite-dimensional Cameron–Martin nullity**: nondegenerate Gaussian
   measures (`ker C_μ = ⊥`) on separable real Hilbert spaces satisfy `μ.IsOpenPosMeasure` and
   `μ.support = Set.univ`, whereas along any infinite orthonormal eigenvector sequence with
   strictly positive eigenvalues the Cameron–Martin weighted series
   `∑ (lam n)⁻¹ * ⟪x - μ[id], e n⟫ ^ 2` converges only on a `μ`-null set.

## Main declarations

- `ProbabilityTheory.centeredCovarianceOperator`,
  `ProbabilityTheory.norm_centeredCovarianceOperator`,
  `ProbabilityTheory.inner_centeredCovarianceOperator`,
  `ProbabilityTheory.norm_centeredCovarianceOperator_sub`,
  `ProbabilityTheory.isSelfAdjoint_centeredCovarianceOperator`,
  `ProbabilityTheory.isPositive_centeredCovarianceOperator`,
  `ProbabilityTheory.nuclearENorm_centeredCovarianceOperator_le`,
  `ProbabilityTheory.centeredCovarianceOperator_mem_traceClass`,
  `ProbabilityTheory.tsum_inner_centeredCovarianceOperator_eq_integral_norm_sq`,
  `ProbabilityTheory.operatorTrace_centeredCovarianceOperator`.
- `ProbabilityTheory.hilbertBasisDiagCLM`, `ProbabilityTheory.hilbertBasisDiagCLM_apply_basis`,
  `ProbabilityTheory.isSelfAdjoint_hilbertBasisDiagCLM`,
  `ProbabilityTheory.isPositive_hilbertBasisDiagCLM`,
  `ProbabilityTheory.ker_hilbertBasisDiagCLM_eq_bot_iff`,
  `ProbabilityTheory.hilbertBasisDiagCLM_mem_traceClass`,
  `ProbabilityTheory.operatorTrace_hilbertBasisDiagCLM`.
- `ProbabilityTheory.IsGaussian.charFun_inner_eq`, `ProbabilityTheory.exists_karhunenLoeve_limit`,
  `ProbabilityTheory.IsGaussian.ext_centeredCovarianceOperator`,
  `ProbabilityTheory.IsGaussian.ext_iff_centeredCovarianceOperator`,
  `ProbabilityTheory.exists_karhunenLoeve_limit_nat`, `ProbabilityTheory.hilbertGaussian`,
  `ProbabilityTheory.instIsGaussianHilbertGaussian`, `ProbabilityTheory.charFun_hilbertGaussian`,
  `ProbabilityTheory.integral_id_hilbertGaussian`,
  `ProbabilityTheory.centeredCovarianceOperator_hilbertGaussian`,
  `ProbabilityTheory.existsUnique_isGaussian_mean_centeredCovarianceOperator`,
  `ProbabilityTheory.IsGaussian.hasLaw_inv_sqrt_mul_inner_sub_mean_of_eigenvector`,
  `ProbabilityTheory.IsGaussian.iIndepFun_inner_sub_mean_of_pairwise_cov_zero`,
  `ProbabilityTheory.IsGaussian.iIndepFun_inner_sub_mean_of_pairwise_ortho`.
- `ProbabilityTheory.ker_centeredCovarianceOperator_eq_bot_iff`,
  `ProbabilityTheory.IsGaussian.isOpenPosMeasure_of_ker_centeredCovarianceOperator_eq_bot`,
  `ProbabilityTheory.IsGaussian.measure_ball_pos_of_ker_centeredCovarianceOperator_eq_bot`,
  `ProbabilityTheory.IsGaussian.support_eq_univ_of_ker_centeredCovarianceOperator_eq_bot`,
  `ProbabilityTheory.IsGaussian.measure_summable_inv_mul_inner_sub_mean_sq_eq_zero`,
  `ProbabilityTheory.IsGaussian.measure_summable_inv_mul_inner_sq_eq_zero`,
  `ProbabilityTheory.exists_hilbertGaussian_support_eq_univ_l2Nat`,
  `ProbabilityTheory.support_dirac_zero_ne_univ`.

## References

* Heiko Gimperlein, Michael Oberguggenberger, *A pedestrian's approach to Bayesian methods for
  inverse problems*, arXiv:2610.18468 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset MeasureTheory InnerProductSpace ContinuousLinearMap Complex
open scoped ENNReal NNReal Topology RealInnerProductSpace lp ProbabilityTheory

namespace ProbabilityTheory

/-! ### Centered covariance operator and Parseval trace-class identity -/

section BilinNormHelper

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem countable_of_hilbertBasis {ι : Type*} [TopologicalSpace.SeparableSpace H]
    (b : HilbertBasis ι ℝ H) : Countable ι := by
  refine Pairwise.countable_of_isOpen_disjoint (s := fun i ↦ Metric.ball (b i) (2⁻¹ : ℝ)) ?_
    (fun _ ↦ Metric.isOpen_ball) (fun i ↦ ⟨b i, Metric.mem_ball_self (by norm_num)⟩)
  intro i j hij
  refine Metric.ball_disjoint_ball ?_
  have hsq : dist (b i) (b j) ^ 2 = 2 := by
    rw [dist_eq_norm, @norm_sub_sq ℝ, b.orthonormal.1 i, b.orthonormal.1 j, b.orthonormal.2 hij]
    norm_num
  nlinarith [dist_nonneg (x := b i) (y := b j)]

private theorem norm_continuousLinearMapOfBilin_eq [CompleteSpace H] (B : H →L[ℝ] H →L[ℝ] ℝ) :
    ‖InnerProductSpace.continuousLinearMapOfBilin B‖ = ‖B‖ := by
  let T := InnerProductSpace.continuousLinearMapOfBilin B
  have hpt (x : H) : ‖T x‖ = ‖B x‖ := by
    have hdual : InnerProductSpace.toDual ℝ H (T x) = B x := by
      ext y; exact InnerProductSpace.continuousLinearMapOfBilin_apply B x y
    rw [← hdual, LinearIsometryEquiv.norm_map]
  exact le_antisymm
    (opNorm_le_bound _ (norm_nonneg B) fun x ↦ (hpt x).trans_le (B.le_opNorm x))
    (opNorm_le_bound _ (norm_nonneg T) fun x ↦ (hpt x).symm.trans_le (T.le_opNorm x))

end BilinNormHelper

section CenteredCovarianceOperator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H]

/-- **Centered covariance operator** of a Borel measure `μ` on a real Hilbert space `H`: the
bounded linear operator `C_μ : H →L[ℝ] H` representing Mathlib's centered `covarianceBilin μ` via
Riesz duality (`⟪centeredCovarianceOperator μ x, y⟫_ℝ = covarianceBilin μ x y`). -/
noncomputable def centeredCovarianceOperator (μ : Measure H) : H →L[ℝ] H :=
  InnerProductSpace.continuousLinearMapOfBilin (covarianceBilin μ)

theorem centeredCovarianceOperator_def (μ : Measure H) :
    centeredCovarianceOperator μ =
      InnerProductSpace.continuousLinearMapOfBilin (covarianceBilin μ) := (rfl)

/-- Riesz characterization `⟪centeredCovarianceOperator μ x, y⟫_ℝ = covarianceBilin μ x y`. -/
@[grind =]
theorem inner_centeredCovarianceOperator (μ : Measure H) (x y : H) :
    ⟪centeredCovarianceOperator μ x, y⟫_ℝ = covarianceBilin μ x y :=
  InnerProductSpace.continuousLinearMapOfBilin_apply (covarianceBilin μ) x y

private lemma inner_centeredCovarianceOperator_right (μ : Measure H) (x y : H) :
    ⟪x, centeredCovarianceOperator μ y⟫_ℝ = covarianceBilin μ x y := by
  rw [real_inner_comm, inner_centeredCovarianceOperator, covarianceBilin_comm]

@[simp]
theorem centeredCovarianceOperator_zero : centeredCovarianceOperator (0 : Measure H) = 0 := by
  simp [centeredCovarianceOperator_def]

theorem centeredCovarianceOperator_of_not_memLp {μ : Measure H} (h : ¬ MemLp id 2 μ) :
    centeredCovarianceOperator μ = 0 := by simp [centeredCovarianceOperator_def, h]

/-- Two measures have equal centered covariance operators iff their `covarianceBilin` agree. -/
theorem centeredCovarianceOperator_eq_iff {μ ν : Measure H} :
    centeredCovarianceOperator μ = centeredCovarianceOperator ν ↔
      covarianceBilin μ = covarianceBilin ν := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [centeredCovarianceOperator_def, h]⟩
  ext x y
  simpa [inner_centeredCovarianceOperator] using congrArg (fun T : H →L[ℝ] H ↦ ⟪T x, y⟫_ℝ) h

/-- The operator norm of `centeredCovarianceOperator μ` equals `‖covarianceBilin μ‖`. -/
theorem norm_centeredCovarianceOperator (μ : Measure H) :
    ‖centeredCovarianceOperator μ‖ = ‖covarianceBilin μ‖ :=
  norm_continuousLinearMapOfBilin_eq (covarianceBilin μ)

/-- Isometric Riesz identity for differences of centered covariance operators. -/
theorem norm_centeredCovarianceOperator_sub (μ ν : Measure H) :
    ‖centeredCovarianceOperator μ - centeredCovarianceOperator ν‖ =
      ‖covarianceBilin μ - covarianceBilin ν‖ := by
  rw [show centeredCovarianceOperator μ - centeredCovarianceOperator ν =
      InnerProductSpace.continuousLinearMapOfBilin (covarianceBilin μ - covarianceBilin ν) by
    ext x; refine ext_inner_right ℝ fun y ↦ ?_
    simp [inner_sub_left, inner_centeredCovarianceOperator],
    norm_continuousLinearMapOfBilin_eq]

private lemma inner_centeredCovarianceOperator_eq_integral' {μ : Measure H} [IsFiniteMeasure μ]
    (h : MemLp id 2 μ) (x y : H) :
    ⟪centeredCovarianceOperator μ x, y⟫_ℝ = ∫ z, ⟪x, z - μ[id]⟫_ℝ * ⟪y, z - μ[id]⟫_ℝ ∂μ := by
  rw [inner_centeredCovarianceOperator, covarianceBilin_apply h]

theorem inner_centeredCovarianceOperator_eq_integral {μ : Measure H} [IsFiniteMeasure μ]
    (h : MemLp id 2 μ) (x y : H) :
    ⟪centeredCovarianceOperator μ x, y⟫_ℝ = ∫ z, ⟪z - μ[id], x⟫_ℝ * ⟪z - μ[id], y⟫_ℝ ∂μ := by
  simp_rw [inner_centeredCovarianceOperator_eq_integral' h, real_inner_comm]

private lemma inner_centeredCovarianceOperator_self_eq_variance {μ : Measure H} [IsFiniteMeasure μ]
    (h : MemLp id 2 μ) (x : H) :
    ⟪centeredCovarianceOperator μ x, x⟫_ℝ = Var[fun z ↦ ⟪x, z⟫_ℝ; μ] := by
  rw [inner_centeredCovarianceOperator, covarianceBilin_self h]

private lemma inner_centeredCovarianceOperator_eq_cov {μ : Measure H} [IsFiniteMeasure μ]
    (h : MemLp id 2 μ) (x y : H) :
    ⟪centeredCovarianceOperator μ x, y⟫_ℝ = cov[fun z ↦ ⟪x, z⟫_ℝ, fun z ↦ ⟪y, z⟫_ℝ; μ] := by
  rw [inner_centeredCovarianceOperator, covarianceBilin_apply_eq_cov h]

/-- Bochner-integral action of `centeredCovarianceOperator μ`. -/
theorem centeredCovarianceOperator_apply {μ : Measure H} [IsFiniteMeasure μ]
    (h : MemLp id 2 μ) (x : H) :
    centeredCovarianceOperator μ x = ∫ z, ⟪z - μ[id], x⟫_ℝ • (z - μ[id]) ∂μ := by
  have hsub : MemLp (fun z : H ↦ z - μ[id]) 2 μ := h.sub (memLp_const _)
  have hint : Integrable (fun z : H ↦ ⟪z - μ[id], x⟫_ℝ • (z - μ[id])) μ :=
    memLp_one_iff_integrable.1 ((hsub.inner_const x).smul hsub)
  refine ext_inner_right ℝ fun y ↦ ?_
  rw [inner_centeredCovarianceOperator_eq_integral h,
    real_inner_comm y (∫ z, ⟪z - μ[id], x⟫_ℝ • (z - μ[id]) ∂μ), ← integral_inner hint y]
  exact integral_congr_ae (ae_of_all _ fun z ↦ by
    dsimp only; rw [inner_smul_right, real_inner_comm y (z - μ[id])])

/-- The centered covariance operator is symmetric for every Borel measure `μ`. -/
theorem isSymmetric_centeredCovarianceOperator (μ : Measure H) :
    (centeredCovarianceOperator μ : H →ₗ[ℝ] H).IsSymmetric := fun x y ↦ by
  simp [inner_centeredCovarianceOperator, inner_centeredCovarianceOperator_right]

/-- The centered covariance operator is self-adjoint (`IsSelfAdjoint`). -/
theorem isSelfAdjoint_centeredCovarianceOperator (μ : Measure H) :
    IsSelfAdjoint (centeredCovarianceOperator μ) :=
  (isSelfAdjoint_iff_isSymmetric).2 (isSymmetric_centeredCovarianceOperator μ)

/-- The centered covariance operator is positive (`ContinuousLinearMap.IsPositive`). -/
theorem isPositive_centeredCovarianceOperator (μ : Measure H) :
    (centeredCovarianceOperator μ).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff]
  exact ⟨isSymmetric_centeredCovarianceOperator μ,
    fun _ ↦ by simp [inner_centeredCovarianceOperator]⟩

@[simp]
theorem centeredCovarianceOperator_dirac (a : H) :
    centeredCovarianceOperator (Measure.dirac a) = 0 := by
  ext x; refine ext_inner_right ℝ fun y ↦ ?_
  rw [inner_centeredCovarianceOperator_eq_integral (memLp_dirac (by norm_num)), zero_apply,
    inner_zero_left, integral_dirac, integral_dirac, id_eq, sub_self, inner_zero_left, zero_mul]

/-- **Ky Fan / Bessel nuclear-gauge bound for `centeredCovarianceOperator`.** For any finite Borel
measure `μ` with `MemLp id 2 μ`, `(centeredCovarianceOperator μ).nuclearENorm ≤
ENNReal.ofReal (∫ z, ‖z - μ[id]‖ ^ 2 ∂μ)`. -/
theorem nuclearENorm_centeredCovarianceOperator_le {μ : Measure H} [IsFiniteMeasure μ]
    (h : MemLp id 2 μ) :
    (centeredCovarianceOperator μ).nuclearENorm ≤ ENNReal.ofReal (∫ z, ‖z - μ[id]‖ ^ 2 ∂μ) := by
  have hsub : MemLp (fun z : H ↦ z - μ[id]) 2 μ := h.sub (memLp_const _)
  rw [nuclearENorm_eq_iSup_kyFanGauge]; refine iSup_le fun k ↦ ?_
  rw [← ENNReal.ofReal_coe_nnreal]
  refine ENNReal.ofReal_le_ofReal (((isPositive_centeredCovarianceOperator μ).kyFanGauge_le_iff).2
    fun m _ v hv ↦ ?_)
  have hterm (i : Fin m) :
      RCLike.re ⟪v i, centeredCovarianceOperator μ (v i)⟫_ℝ = ∫ z, ‖⟪v i, z - μ[id]⟫_ℝ‖ ^ 2 ∂μ := by
    rw [RCLike.re_to_real, inner_centeredCovarianceOperator_right, covarianceBilin_apply h]
    exact integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only; rw [Real.norm_eq_abs, sq_abs, sq])
  have hint_i (i : Fin m) : Integrable (fun z : H ↦ ‖⟪v i, z - μ[id]⟫_ℝ‖ ^ 2) μ :=
    (hsub.const_inner (v i)).integrable_norm_pow (by norm_num)
  simp_rw [hterm]; rw [← integral_finsetSum _ fun i _ ↦ hint_i i]
  exact integral_mono (integrable_finsetSum _ fun i _ ↦ hint_i i)
    (hsub.integrable_norm_pow (by norm_num)) fun z ↦ hv.sum_inner_products_le (z - μ[id])

/-- Every finite second-moment Borel measure has finite nuclear gauge for `C_μ`. -/
theorem nuclearENorm_centeredCovarianceOperator_lt_top {μ : Measure H} [IsFiniteMeasure μ]
    (h : MemLp id 2 μ) : (centeredCovarianceOperator μ).nuclearENorm < ∞ :=
  (nuclearENorm_centeredCovarianceOperator_le h).trans_lt ENNReal.ofReal_lt_top

/-- **Trace-class membership of `centeredCovarianceOperator`.** For any finite Borel measure `μ`
with `MemLp id 2 μ`, `centeredCovarianceOperator μ` belongs to the trace-class ideal. -/
theorem centeredCovarianceOperator_mem_traceClass {μ : Measure H} [IsFiniteMeasure μ]
    (h : MemLp id 2 μ) :
    centeredCovarianceOperator μ ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule := by
  simpa [TauCeti.OperatorGauge.mem_finiteSubmodule] using
    nuclearENorm_centeredCovarianceOperator_lt_top h

/-- **Hilbert-basis Parseval trace identity for `centeredCovarianceOperator`.** On a
second-countable complete real Hilbert space `H`, for any finite Borel measure `μ` with
`MemLp id 2 μ` and any `b : HilbertBasis ι ℝ H`,
`∑' i, ⟪centeredCovarianceOperator μ (b i), b i⟫_ℝ = ∫ z, ‖z - μ[id]‖ ^ 2 ∂μ`. -/
theorem tsum_inner_centeredCovarianceOperator_eq_integral_norm_sq {ι : Type*}
    [SecondCountableTopology H] {μ : Measure H} [IsFiniteMeasure μ] (h : MemLp id 2 μ)
    (b : HilbertBasis ι ℝ H) :
    (∑' i, ⟪centeredCovarianceOperator μ (b i), b i⟫_ℝ) = ∫ z, ‖z - μ[id]‖ ^ 2 ∂μ := by
  have : Countable ι := countable_of_hilbertBasis b
  have hsub : MemLp (fun z : H ↦ z - μ[id]) 2 μ := h.sub (memLp_const _)
  have hint_norm : Integrable (fun z : H ↦ ‖z - μ[id]‖ ^ 2) μ :=
    hsub.integrable_norm_pow (by norm_num)
  have hm_sub : Measurable (fun z : H ↦ z - μ[id]) := measurable_id.sub measurable_const
  have h_ennreal :
      (∑' i, ENNReal.ofReal ⟪centeredCovarianceOperator μ (b i), b i⟫_ℝ) =
        ENNReal.ofReal (∫ z, ‖z - μ[id]‖ ^ 2 ∂μ) := by
    have hterm (i : ι) : ENNReal.ofReal ⟪centeredCovarianceOperator μ (b i), b i⟫_ℝ =
        ∫⁻ z, ‖⟪b i, z - μ[id]⟫_ℝ‖ₑ ^ 2 ∂μ := by
      have hi_int : Integrable (fun z : H ↦ ‖⟪b i, z - μ[id]⟫_ℝ‖ ^ 2) μ :=
        (hsub.const_inner (b i)).integrable_norm_pow (by norm_num)
      rw [inner_centeredCovarianceOperator, covarianceBilin_apply h,
        show (fun z : H ↦ ⟪b i, z - μ[id]⟫_ℝ * ⟪b i, z - μ[id]⟫_ℝ) =
          fun z ↦ ‖⟪b i, z - μ[id]⟫_ℝ‖ ^ 2 by ext z; rw [Real.norm_eq_abs, sq_abs, sq],
        ofReal_integral_eq_lintegral_ofReal hi_int (ae_of_all _ fun _ ↦ sq_nonneg _)]
      exact lintegral_congr fun z ↦ by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    have hmeas_i (i : ι) : AEMeasurable (fun z : H ↦ ‖⟪b i, z - μ[id]⟫_ℝ‖ₑ ^ 2) μ :=
      ((((continuous_const.inner continuous_id).measurable.comp hm_sub).eNorm).pow_const
        2).aemeasurable
    simp_rw [hterm]; rw [← lintegral_tsum hmeas_i]; simp_rw [b.tsum_eNorm_inner_sq]
    rw [ofReal_integral_eq_lintegral_ofReal hint_norm (ae_of_all _ fun _ ↦ sq_nonneg _)]
    exact lintegral_congr fun z ↦ by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hsum_real : Summable fun i ↦ ⟪centeredCovarianceOperator μ (b i), b i⟫_ℝ :=
    .of_norm <| (summable_norm_inner_apply_of_mem_traceClass
      (centeredCovarianceOperator_mem_traceClass h) b).congr fun i ↦ by rw [real_inner_comm (b i)]
  have hnonneg (i : ι) : 0 ≤ ⟪centeredCovarianceOperator μ (b i), b i⟫_ℝ := by
    simp [inner_centeredCovarianceOperator]
  rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg hsum_real] at h_ennreal
  exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg hnonneg)
    (integral_nonneg fun _ ↦ sq_nonneg _)).1 h_ennreal

/-- **Canonical trace of `centeredCovarianceOperator`.** On a second-countable complete real Hilbert
space `H`, `(centeredCovarianceOperator μ).operatorTrace = ∫ z, ‖z - μ[id]‖ ^ 2 ∂μ`. -/
theorem operatorTrace_centeredCovarianceOperator [SecondCountableTopology H] {μ : Measure H}
    [IsFiniteMeasure μ] (h : MemLp id 2 μ) :
    (centeredCovarianceOperator μ).operatorTrace = ∫ z, ‖z - μ[id]‖ ^ 2 ∂μ := by
  let b := (exists_hilbertBasis ℝ H).choose_spec.choose
  rw [← tsum_inner_apply_eq_operatorTrace_of_mem_traceClass
    (centeredCovarianceOperator_mem_traceClass h) b]
  exact (tsum_congr fun _ ↦ real_inner_comm _ _).trans
    (tsum_inner_centeredCovarianceOperator_eq_integral_norm_sq h b)

/-- Exact nuclear gauge of `centeredCovarianceOperator μ` on a second-countable Hilbert space. -/
theorem nuclearENorm_centeredCovarianceOperator [SecondCountableTopology H] {μ : Measure H}
    [IsFiniteMeasure μ] (h : MemLp id 2 μ) :
    (centeredCovarianceOperator μ).nuclearENorm = ENNReal.ofReal (∫ z, ‖z - μ[id]‖ ^ 2 ∂μ) := by
  refine le_antisymm (nuclearENorm_centeredCovarianceOperator_le h) ?_
  have hle := norm_operatorTrace_le_nuclearENorm (centeredCovarianceOperator_mem_traceClass h)
  rw [operatorTrace_centeredCovarianceOperator h,
    Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at hle
  exact (ENNReal.ofReal_le_ofReal hle).trans_eq
    (ENNReal.ofReal_toReal (nuclearENorm_centeredCovarianceOperator_lt_top h).ne)

end CenteredCovarianceOperator

/-! ### Diagonal covariance operators along a `HilbertBasis` -/

section HilbertBasisDiagCLM

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Bounded diagonal operator along a `HilbertBasis`.** Given `b : HilbertBasis ι ℝ H` and a real
scalar family `lam : ι → ℝ`, `hilbertBasisDiagCLM b lam : H →L[ℝ] H` conjugates `TauCeti`'s bounded
`ℓ²` multiplier `lp.diagonalCLM (p := 2) ⟨lam, h⟩` by `b.repr : H ≃ₗᵢ[ℝ] ℓ^2(ι, ℝ)` whenever
`Memℓp lam ∞`, and totalizes to `0` otherwise. -/
noncomputable def hilbertBasisDiagCLM (b : HilbertBasis ι ℝ H) (lam : ι → ℝ) : H →L[ℝ] H :=
  @dite _ (Memℓp lam ∞) (Classical.propDecidable _)
    (fun h ↦ b.repr.symm.toLinearIsometry.toContinuousLinearMap ∘L
      lp.diagonalCLM (p := 2) ⟨lam, h⟩ ∘L b.repr.toLinearIsometry.toContinuousLinearMap)
    (fun _ ↦ 0)

theorem hilbertBasisDiagCLM_def (b : HilbertBasis ι ℝ H) (lam : ι → ℝ) :
    hilbertBasisDiagCLM b lam =
      @dite _ (Memℓp lam ∞) (Classical.propDecidable _)
        (fun h ↦ b.repr.symm.toLinearIsometry.toContinuousLinearMap ∘L
          lp.diagonalCLM (p := 2) ⟨lam, h⟩ ∘L b.repr.toLinearIsometry.toContinuousLinearMap)
        (fun _ ↦ 0) := (rfl)

/-- Explicit conjugation formula for `hilbertBasisDiagCLM b lam` when `Memℓp lam ∞`. -/
theorem hilbertBasisDiagCLM_of_memℓp (b : HilbertBasis ι ℝ H) {lam : ι → ℝ} (h : Memℓp lam ∞) :
    hilbertBasisDiagCLM b lam =
      b.repr.symm.toLinearIsometry.toContinuousLinearMap ∘L
        lp.diagonalCLM (p := 2) ⟨lam, h⟩ ∘L b.repr.toLinearIsometry.toContinuousLinearMap :=
  dite_eq_left h

@[simp]
theorem hilbertBasisDiagCLM_of_not_memℓp (b : HilbertBasis ι ℝ H) {lam : ι → ℝ}
    (h : ¬ Memℓp lam ∞) : hilbertBasisDiagCLM b lam = 0 :=
  dite_eq_right h

@[simp]
theorem hilbertBasisDiagCLM_zero (b : HilbertBasis ι ℝ H) :
    hilbertBasisDiagCLM b (0 : ι → ℝ) = 0 := by
  rw [hilbertBasisDiagCLM_of_memℓp b (zero_memℓp (p := ∞))]
  ext x; simp [show (⟨(0 : ι → ℝ), zero_memℓp (p := ∞)⟩ : ℓ^∞(ι, ℝ)) = 0 from rfl]

private theorem memℓp_infty_of_summable_abs {lam : ι → ℝ} (hsum : Summable fun i ↦ |lam i|) :
    Memℓp lam ∞ := by
  rw [memℓp_infty_iff]; refine ⟨∑' j, |lam j|, ?_⟩; rintro _ ⟨i, rfl⟩
  simpa only [Real.norm_eq_abs] using hsum.le_tsum i fun _ _ ↦ abs_nonneg _

@[simp, grind =]
theorem repr_hilbertBasisDiagCLM_apply (b : HilbertBasis ι ℝ H) {lam : ι → ℝ} (h : Memℓp lam ∞)
    (x : H) (i : ι) : b.repr (hilbertBasisDiagCLM b lam x) i = lam i * b.repr x i := by
  rw [hilbertBasisDiagCLM_of_memℓp b h]; simp

/-- **Eigenvalue action of `hilbertBasisDiagCLM` on the Hilbert basis `b`.** Whenever
`Memℓp lam ∞`, `hilbertBasisDiagCLM b lam (b i) = lam i • b i`. -/
@[simp, grind =]
theorem hilbertBasisDiagCLM_apply_basis (b : HilbertBasis ι ℝ H) {lam : ι → ℝ} (h : Memℓp lam ∞)
    (i : ι) : hilbertBasisDiagCLM b lam (b i) = lam i • b i := by
  apply b.repr.injective; ext j
  rw [repr_hilbertBasisDiagCLM_apply b h, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    b.repr_apply_apply]
  by_cases hji : j = i
  · subst hji; rfl
  · simp [b.orthonormal.2 hji]

/-- Inner-product expansion of `hilbertBasisDiagCLM b lam` along `b`. -/
theorem inner_hilbertBasisDiagCLM (b : HilbertBasis ι ℝ H) {lam : ι → ℝ} (h : Memℓp lam ∞)
    (x y : H) : ⟪hilbertBasisDiagCLM b lam x, y⟫_ℝ = ∑' i, lam i * ⟪b i, x⟫_ℝ * ⟪b i, y⟫_ℝ := by
  rw [← b.repr.inner_map_map, lp.inner_eq_tsum]; refine tsum_congr fun i ↦ ?_
  rw [repr_hilbertBasisDiagCLM_apply b h, b.repr_apply_apply, b.repr_apply_apply,
    RCLike.inner_apply, conj_trivial]; ring

/-- `hilbertBasisDiagCLM b lam` is symmetric unconditionally for every `b` and `lam`. -/
theorem isSymmetric_hilbertBasisDiagCLM (b : HilbertBasis ι ℝ H) (lam : ι → ℝ) :
    (hilbertBasisDiagCLM b lam : H →ₗ[ℝ] H).IsSymmetric := fun x y ↦ by
  by_cases h : Memℓp lam ∞
  · simp only [ContinuousLinearMap.coe_coe]
    rw [inner_hilbertBasisDiagCLM b h, real_inner_comm (hilbertBasisDiagCLM b lam y) x,
      inner_hilbertBasisDiagCLM b h]
    exact tsum_congr fun _ ↦ by ring
  · simp [hilbertBasisDiagCLM_of_not_memℓp b h]

/-- **Kernel characterization of `hilbertBasisDiagCLM`.** For any `Memℓp lam ∞`,
`hilbertBasisDiagCLM b lam` has trivial kernel iff every eigenvalue `lam i` is nonzero. -/
@[simp]
theorem ker_hilbertBasisDiagCLM_eq_bot_iff (b : HilbertBasis ι ℝ H) {lam : ι → ℝ}
    (h : Memℓp lam ∞) :
    LinearMap.ker (hilbertBasisDiagCLM b lam : H →ₗ[ℝ] H) = ⊥ ↔ ∀ i, lam i ≠ 0 := by
  refine ⟨fun hker i h0 ↦ ?_, fun hne ↦ ?_⟩
  · have hmem : b i ∈ LinearMap.ker (hilbertBasisDiagCLM b lam : H →ₗ[ℝ] H) := by
      simp [LinearMap.mem_ker, hilbertBasisDiagCLM_apply_basis b h i, h0]
    rw [hker, Submodule.mem_bot] at hmem
    have hnorm := b.orthonormal.1 i; simp [hmem] at hnorm
  · rw [Submodule.eq_bot_iff]; intro x hx
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hx
    apply b.repr.injective; ext i
    have hi : b.repr (hilbertBasisDiagCLM b lam x) i = 0 := by simp [hx]
    rw [repr_hilbertBasisDiagCLM_apply b h] at hi; simpa [hne i] using hi

/-- **Exact nuclear gauge of `hilbertBasisDiagCLM`.** Whenever `Summable fun i ↦ |lam i|`,
`(hilbertBasisDiagCLM b lam).nuclearENorm = ENNReal.ofReal (∑' i, |lam i|)`. -/
theorem nuclearENorm_hilbertBasisDiagCLM (b : HilbertBasis ι ℝ H) {lam : ι → ℝ}
    (hsum : Summable fun i ↦ |lam i|) :
    (hilbertBasisDiagCLM b lam).nuclearENorm = ENNReal.ofReal (∑' i, |lam i|) := by
  have h_bdd : Memℓp lam ∞ := memℓp_infty_of_summable_abs hsum
  set T := hilbertBasisDiagCLM b lam
  have horth : Pairwise fun i j ↦ ⟪T (b i), T (b j)⟫_ℝ = 0 := fun i j hij ↦ by
    simp [T, hilbertBasisDiagCLM_apply_basis b h_bdd, inner_smul_left, inner_smul_right,
      b.orthonormal.2 hij]
  have hnorm (i : ι) : ‖T (b i)‖ = |lam i| := by
    simp [T, hilbertBasisDiagCLM_apply_basis b h_bdd, norm_smul, b.orthonormal.1 i]
  have hsing (n : ℕ) : (T.singularValue n : ℝ≥0∞) =
      ENNReal.ofReal (TauCeti.decreasingRearrangement (fun i ↦ |lam i|) n) := by
    rw [← ENNReal.ofReal_coe_nnreal]; congr 1
    rw [b.singularValue_eq_decreasingRearrangement horth n, funext hnorm]
  rw [nuclearENorm_def]; simp_rw [hsing]
  rw [TauCeti.tsum_ofReal_decreasingRearrangement (fun _ ↦ abs_nonneg _) hsum.tendsto_cofinite_zero,
    ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ abs_nonneg _) hsum]

/-- `hilbertBasisDiagCLM b lam` is positive whenever `0 ≤ lam i` for every `i`. -/
theorem isPositive_hilbertBasisDiagCLM (b : HilbertBasis ι ℝ H) {lam : ι → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) : (hilbertBasisDiagCLM b lam).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff]
  refine ⟨isSymmetric_hilbertBasisDiagCLM b lam, fun x ↦ ?_⟩
  by_cases h : Memℓp lam ∞
  · rw [inner_hilbertBasisDiagCLM b h]
    exact tsum_nonneg fun i ↦ by nlinarith [hlam i, mul_self_nonneg ⟪b i, x⟫_ℝ]
  · simp [hilbertBasisDiagCLM_of_not_memℓp b h]

@[simp]
theorem isPositive_hilbertBasisDiagCLM_iff (b : HilbertBasis ι ℝ H) {lam : ι → ℝ}
    (h : Memℓp lam ∞) : (hilbertBasisDiagCLM b lam).IsPositive ↔ ∀ i, 0 ≤ lam i := by
  refine ⟨fun hpos i ↦ ?_, isPositive_hilbertBasisDiagCLM b⟩
  have hi := hpos.re_inner_nonneg_right (b i)
  rw [RCLike.re_to_real, hilbertBasisDiagCLM_apply_basis b h i, inner_smul_right,
    real_inner_self_eq_norm_sq, b.orthonormal.1 i] at hi; linarith

variable [CompleteSpace H]

/-- `hilbertBasisDiagCLM b lam` is self-adjoint (`IsSelfAdjoint`) unconditionally. -/
theorem isSelfAdjoint_hilbertBasisDiagCLM (b : HilbertBasis ι ℝ H) (lam : ι → ℝ) :
    IsSelfAdjoint (hilbertBasisDiagCLM b lam) :=
  (isSelfAdjoint_iff_isSymmetric).2 (isSymmetric_hilbertBasisDiagCLM b lam)

/-- **Trace-class membership of `hilbertBasisDiagCLM`** when `Summable fun i ↦ |lam i|`. -/
theorem hilbertBasisDiagCLM_mem_traceClass (b : HilbertBasis ι ℝ H)
    {lam : ι → ℝ} (hsum : Summable fun i ↦ |lam i|) :
    hilbertBasisDiagCLM b lam ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule := by
  rw [TauCeti.OperatorGauge.mem_finiteSubmodule, TauCeti.OperatorIdealFamily.operatorGauge_apply,
    TauCeti.OperatorIdealFamily.gauge_traceClass, nuclearENorm_hilbertBasisDiagCLM b hsum]
  exact ENNReal.ofReal_lt_top

/-- **Canonical trace of `hilbertBasisDiagCLM`.** Whenever `Summable fun i ↦ |lam i|`,
`(hilbertBasisDiagCLM b lam).operatorTrace = ∑' i, lam i`. -/
theorem operatorTrace_hilbertBasisDiagCLM (b : HilbertBasis ι ℝ H)
    {lam : ι → ℝ} (hsum : Summable fun i ↦ |lam i|) :
    (hilbertBasisDiagCLM b lam).operatorTrace = ∑' i, lam i := by
  have h_bdd : Memℓp lam ∞ := memℓp_infty_of_summable_abs hsum
  rw [← tsum_inner_apply_eq_operatorTrace_of_mem_traceClass
    (hilbertBasisDiagCLM_mem_traceClass b hsum) b]
  refine tsum_congr fun i ↦ ?_
  rw [hilbertBasisDiagCLM_apply_basis b h_bdd i, inner_smul_right, real_inner_self_eq_norm_sq,
    b.orthonormal.1 i]; ring

end HilbertBasisDiagCLM

/-! ### Characteristic function, Karhunen–Loève expansions, and `hilbertGaussian` -/

section CharFunAndUniqueness

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]

/-- **Characteristic function of a Hilbert-space Gaussian measure.** On a second-countable complete
real Hilbert space `H`, every Gaussian Borel measure `μ` satisfies
`charFun μ t = exp (⟪t, μ[id]⟫_ℝ * I - ⟪centeredCovarianceOperator μ t, t⟫_ℝ / 2)`. -/
theorem IsGaussian.charFun_inner_eq {μ : Measure H} [IsGaussian μ] (t : H) :
    charFun μ t = exp (⟪t, μ[id]⟫_ℝ * I - ⟪centeredCovarianceOperator μ t, t⟫_ℝ / 2) := by
  rw [IsGaussian.charFun_eq', inner_centeredCovarianceOperator]

private theorem isGaussian_and_moments_of_charFun {μ : Measure H} [IsFiniteMeasure μ]
    (m : H) {C : H →L[ℝ] H} (hpos : C.IsPositive)
    (hchar : ∀ t : H, charFun μ t = exp (⟪t, m⟫_ℝ * I - ⟪C t, t⟫_ℝ / 2)) :
    IsGaussian μ ∧ μ[id] = m ∧ centeredCovarianceOperator μ = C := by
  let f : H →L[ℝ] H →L[ℝ] ℝ :=
    (InnerProductSpace.toDualMap ℝ H).toContinuousLinearMap.comp C
  have hf_psd : f.toBilinForm.IsPosSemidef :=
    ⟨⟨fun x y ↦ (hpos.isSymmetric x y).trans (real_inner_comm (C y) x)⟩,
      ⟨fun x ↦ by change 0 ≤ ⟪C x, x⟫_ℝ; simpa using hpos.re_inner_nonneg_left x⟩⟩
  have hchar' (t : H) : charFun μ t = exp (⟪t, m⟫_ℝ * I - f t t / 2) := hchar t
  obtain ⟨hm, hcov⟩ := gaussian_charFun_congr m f hf_psd hchar'
  refine ⟨isGaussian_iff_gaussian_charFun.2 ⟨m, f, hf_psd, hchar'⟩, hm.symm, ?_⟩
  ext x; refine ext_inner_right ℝ fun y ↦ ?_
  rw [inner_centeredCovarianceOperator, ← hcov]; rfl

/-- Two Gaussian Borel measures on a second-countable complete real Hilbert space are equal if they
have the same mean and the same `centeredCovarianceOperator`. -/
theorem IsGaussian.ext_centeredCovarianceOperator {μ ν : Measure H} [IsGaussian μ] [IsGaussian ν]
    (hm : μ[id] = ν[id]) (hc : centeredCovarianceOperator μ = centeredCovarianceOperator ν) :
    μ = ν :=
  IsGaussian.ext hm (centeredCovarianceOperator_eq_iff.1 hc)

/-- Two Gaussian Borel measures on a second-countable complete real Hilbert space are equal iff
they have the same mean and the same `centeredCovarianceOperator`. -/
theorem IsGaussian.ext_iff_centeredCovarianceOperator {μ ν : Measure H}
    [IsGaussian μ] [IsGaussian ν] :
    μ = ν ↔ μ[id] = ν[id] ∧ centeredCovarianceOperator μ = centeredCovarianceOperator ν :=
  IsGaussian.ext_iff.trans (and_congr_right' centeredCovarianceOperator_eq_iff.symm)

end CharFunAndUniqueness

section KarhunenLoeveBottomUp

variable {Ω H ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Bottom-up Karhunen–Loève `L²` convergence.** Let `φ : ι → H` be an orthonormal family in a
complete real Hilbert space `H`, `lam : ι → ℝ` a summable nonnegative family, and `ξ : ι → Ω → ℝ`
square-integrable random variables on `(Ω, P)` with `∫ ω, ξ i ω ^ 2 ∂P ≤ M`. Then the partial sums
`ω ↦ m + ∑ i ∈ s, (√(lam i) * ξ i ω) • φ i` converge unconditionally in `L²(Ω, P; H)` (both in
`eLpNorm · 2 P` and in mean-square norm) to `Θ : Ω → H` with `MemLp Θ 2 P` satisfying
`(fun ω ↦ ⟪Θ ω - m, φ i⟫_ℝ) =ᵐ[P] fun ω ↦ √(lam i) * ξ i ω` for every `i`. -/
theorem exists_karhunenLoeve_limit (m : H) {φ : ι → H} (hφ : Orthonormal ℝ φ)
    {lam : ι → ℝ} (hlam : ∀ i, 0 ≤ lam i) (hsum : Summable lam)
    {ξ : ι → Ω → ℝ} (hξ : ∀ i, MemLp (ξ i) 2 P) {M : ℝ}
    (hξ_sq : ∀ i, ∫ ω, ξ i ω ^ 2 ∂P ≤ M) :
    ∃ Θ : Ω → H, MemLp Θ 2 P ∧
      Tendsto (fun s : Finset ι ↦
        eLpNorm ((fun ω ↦ m + ∑ i ∈ s, (√(lam i) * ξ i ω) • φ i) - Θ) 2 P) atTop (𝓝 0) ∧
      Tendsto (fun s : Finset ι ↦
        ∫ ω, ‖(m + ∑ i ∈ s, (√(lam i) * ξ i ω) • φ i) - Θ ω‖ ^ 2 ∂P) atTop (𝓝 0) ∧
      ∀ i, (fun ω ↦ ⟪Θ ω - m, φ i⟫_ℝ) =ᵐ[P] fun ω ↦ √(lam i) * ξ i ω := by
  let g : ι → Ω → H := fun i ω ↦ (√(lam i) * ξ i ω) • φ i
  have hg (i : ι) : MemLp (g i) 2 P :=
    (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (φ i)).comp_memLp'
      ((hξ i).const_mul (√(lam i)))
  let u : ι → Lp H 2 P := fun i ↦ (hg i).toLp (g i)
  have hu_sum_ae (t : Finset ι) :
      ((∑ i ∈ t, u i : Lp H 2 P) : Ω → H) =ᵐ[P] fun ω ↦ ∑ i ∈ t, g i ω := by
    filter_upwards [Lp.coeFn_finsetSum t u,
      (ae_ball_iff t.countable_toSet).2 fun i _ ↦ (hg i).coeFn_toLp] with ω hω1 hω2
    rw [hω1, Finset.sum_apply]; exact Finset.sum_congr rfl hω2
  let K : ℝ := max M 0 + 1
  have hK_pos : 0 < K := by positivity
  have hu_norm_sq (t : Finset ι) : ‖∑ i ∈ t, u i‖ ^ 2 ≤ K * ∑ i ∈ t, lam i := by
    have hpt (ω : Ω) : ‖∑ i ∈ t, g i ω‖ ^ 2 = ∑ i ∈ t, lam i * ξ i ω ^ 2 := by
      have horth_ω : Pairwise fun i j ↦ ⟪g i ω, g j ω⟫_ℝ = 0 := fun i j hij ↦ by
        simp [g, inner_smul_left, inner_smul_right, hφ.2 hij]
      rw [TauCeti.norm_sum_sq_eq_sum_norm_sq_of_pairwise_inner_eq_zero (horth_ω.set_pairwise _)]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [norm_smul, hφ.1 i, mul_one, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (hlam i)]
    have hconv : ∫ ω, ‖(∑ i ∈ t, u i : Lp H 2 P) ω‖ ^ 2 ∂P = ∫ ω, ∑ i ∈ t, lam i * ξ i ω ^ 2 ∂P :=
      integral_congr_ae ((hu_sum_ae t).mono fun ω hω ↦ by dsimp only at hω ⊢; rw [hω, hpt])
    rw [← Lp.integral_norm_sq_eq_norm_sq, hconv, integral_finsetSum t fun i _ ↦ by
      simpa only [Real.norm_eq_abs, sq_abs] using
        ((hξ i).integrable_norm_pow (by norm_num)).const_mul (lam i), Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [integral_const_mul]
    have hle : ∫ ω, ξ i ω ^ 2 ∂P ≤ K := (hξ_sq i).trans ((le_max_left M 0).trans (by linarith))
    nlinarith [hlam i]
  have hu_summable : Summable u := summable_iff_vanishing_norm.2 fun ε hε ↦ by
    obtain ⟨s₀, hs₀⟩ := summable_iff_vanishing_norm.1 hsum (ε ^ 2 / K) (by positivity)
    refine ⟨s₀, fun t hdisj ↦ ?_⟩
    have ht_lt : ∑ i ∈ t, lam i < ε ^ 2 / K := by
      simpa [Real.norm_of_nonneg (Finset.sum_nonneg fun i _ ↦ hlam i)] using hs₀ t hdisj
    have hsq_lt : ‖∑ i ∈ t, u i‖ ^ 2 < ε ^ 2 :=
      (hu_norm_sq t).trans_lt ((mul_lt_mul_of_pos_left ht_lt hK_pos).trans_eq
        (mul_div_cancel₀ _ hK_pos.ne'))
    nlinarith [norm_nonneg (∑ i ∈ t, u i)]
  let mLp : Lp H 2 P := (memLp_const m : MemLp (fun _ : Ω ↦ m) 2 P).toLp (fun _ ↦ m)
  let U : Lp H 2 P := mLp + ∑' i, u i
  let Θ : Ω → H := U
  have hΘ_lp : MemLp Θ 2 P := Lp.memLp U
  let S : Finset ι → Ω → H := fun s ω ↦ m + ∑ i ∈ s, g i ω
  let UL : Finset ι → Lp H 2 P := fun s ↦ mLp + ∑ i ∈ s, u i
  have hUL_sub_ae (s : Finset ι) : ((UL s - U : Lp H 2 P) : Ω → H) =ᵐ[P] S s - Θ := by
    filter_upwards [Lp.coeFn_sub (UL s) U, Lp.coeFn_add mLp (∑ i ∈ s, u i),
      (memLp_const m : MemLp (fun _ : Ω ↦ m) 2 P).coeFn_toLp, hu_sum_ae s] with ω hs ha hm huω
    simp only [Θ, S, Pi.sub_apply]; rw [hs, Pi.sub_apply, ha, Pi.add_apply, hm, huω]
  have hUL_tendsto : Tendsto (fun s : Finset ι ↦ UL s - U) atTop (𝓝 0) := by
    have hu := hu_summable.hasSum
    rw [HasSum, SummationFilter.unconditional_filter] at hu
    have hlim := ((tendsto_const_nhds (x := mLp)).add hu).sub (tendsto_const_nhds (x := U))
    rwa [sub_self] at hlim
  have heLp : Tendsto (fun s : Finset ι ↦ eLpNorm (S s - Θ) 2 P) atTop (𝓝 0) := by
    have hcongr (s : Finset ι) : eLpNorm (S s - Θ) 2 P = ‖UL s - U‖ₑ := by
      rw [Lp.eNorm_def, eLpNorm_congr_ae (hUL_sub_ae s)]
    simp_rw [hcongr]; exact (continuous_eNorm.tendsto' 0 0 eNorm_zero).comp hUL_tendsto
  have hint_sq : Tendsto (fun s : Finset ι ↦ ∫ ω, ‖S s ω - Θ ω‖ ^ 2 ∂P) atTop (𝓝 0) := by
    have hcongr (s : Finset ι) : ∫ ω, ‖S s ω - Θ ω‖ ^ 2 ∂P = ‖UL s - U‖ ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq]
      exact integral_congr_ae ((hUL_sub_ae s).mono fun ω hω ↦ by dsimp only at hω ⊢; rw [hω]; rfl)
    simp_rw [hcongr]; simpa using hUL_tendsto.norm.pow 2
  refine ⟨Θ, hΘ_lp, heLp, hint_sq, fun j ↦ ?_⟩
  let diff_j : Ω → ℝ := fun ω ↦ ⟪Θ ω - m, φ j⟫_ℝ - √(lam j) * ξ j ω
  have hdiff_meas : AEStronglyMeasurable diff_j P :=
    ((hΘ_lp.sub (memLp_const m)).inner_const (φ j)).aestronglyMeasurable.sub
      ((hξ j).const_mul (√(lam j))).aestronglyMeasurable
  have heLp_zero : eLpNorm diff_j 2 P = 0 := by
    refine tendsto_nhds_unique (f := fun _ : Finset ι ↦ eLpNorm diff_j 2 P) (l := atTop)
      tendsto_const_nhds <| tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds heLp
        (Eventually.of_forall fun _ ↦ bot_le) ?_
    filter_upwards [eventually_ge_atTop {j}] with s hs
    have hj_mem : j ∈ s := hs (Finset.mem_singleton_self j)
    refine eLpNorm_mono_ae hdiff_meas (ae_of_all _ fun ω ↦ ?_)
    have hS_inner : ⟪S s ω - m, φ j⟫_ℝ = √(lam j) * ξ j ω := by
      simp only [S, g, add_sub_cancel_left, sum_inner, inner_smul_left, RCLike.conj_to_real]
      rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [hφ.2 hij]) (fun hj' ↦ (hj' hj_mem).elim)]
      simp [hφ.1 j]
    have hsub_inner : diff_j ω = ⟪Θ ω - S s ω, φ j⟫_ℝ := by
      simp only [diff_j, ← hS_inner, ← inner_sub_left]; congr 1; abel
    rw [hsub_inner]
    exact (norm_inner_le_norm _ _).trans_eq (by rw [hφ.1 j, mul_one, Pi.sub_apply, norm_sub_rev])
  filter_upwards [(eLpNorm_eq_zero_iff (by norm_num)).1 heLp_zero] with ω hω using sub_eq_zero.1 hω

/-- **`ℕ`-indexed Karhunen–Loève `L²` convergence.** Prefix sums along `Finset.range N` converge in
both `eLpNorm · 2 P` and mean-square norm `∫ ω, ‖·‖ ^ 2 ∂P` to the Karhunen–Loève limit `Θ`. -/
theorem exists_karhunenLoeve_limit_nat (m : H) {φ : ℕ → H} (hφ : Orthonormal ℝ φ)
    {lam : ℕ → ℝ} (hlam : ∀ n, 0 ≤ lam n) (hsum : Summable lam)
    {ξ : ℕ → Ω → ℝ} (hξ : ∀ n, MemLp (ξ n) 2 P) {M : ℝ}
    (hξ_sq : ∀ n, ∫ ω, ξ n ω ^ 2 ∂P ≤ M) :
    ∃ Θ : Ω → H, MemLp Θ 2 P ∧
      Tendsto (fun N : ℕ ↦
        eLpNorm ((fun ω ↦ m + ∑ n ∈ Finset.range N, (√(lam n) * ξ n ω) • φ n) - Θ) 2 P)
        atTop (𝓝 0) ∧
      Tendsto (fun N : ℕ ↦
        ∫ ω, ‖(m + ∑ n ∈ Finset.range N, (√(lam n) * ξ n ω) • φ n) - Θ ω‖ ^ 2 ∂P)
        atTop (𝓝 0) ∧
      ∀ n, (fun ω ↦ ⟪Θ ω - m, φ n⟫_ℝ) =ᵐ[P] fun ω ↦ √(lam n) * ξ n ω := by
  obtain ⟨Θ, hΘ, heLp, hint, hcoord⟩ := exists_karhunenLoeve_limit m hφ hlam hsum hξ hξ_sq
  exact ⟨Θ, hΘ, heLp.comp tendsto_finset_range, hint.comp tendsto_finset_range, hcoord⟩

end KarhunenLoeveBottomUp

section CharFunPartialSumHelper

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem norm_cexp_ofReal_mul_I_sub_le (a b : ℝ) :
    ‖exp ((a : ℂ) * I) - exp ((b : ℂ) * I)‖ ≤ |a - b| := by
  rw [show exp ((a : ℂ) * I) - exp ((b : ℂ) * I) =
      exp ((b : ℂ) * I) * (exp (((a - b : ℝ) : ℂ) * I) - 1) by
    rw [mul_sub, mul_one, ← Complex.exp_add, ← add_mul, ← ofReal_add, add_sub_cancel],
    norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  let u : ℝ := a - b
  have hsq : ‖exp ((u : ℂ) * I) - 1‖ ^ 2 = 4 * Real.sin (u / 2) ^ 2 := by
    rw [Complex.exp_mul_I, Complex.sq_norm, Complex.normSq_apply]
    simp only [sub_re, add_re, cos_ofReal_re, mul_re, sin_ofReal_re, I_re, mul_zero,
      sin_ofReal_im, I_im, mul_one, sub_zero, add_zero, one_re, sub_im, add_im, cos_ofReal_im,
      mul_im, zero_add, one_im]
    have h2 := Real.cos_two_mul (u / 2)
    have hsc := Real.sin_sq_add_cos_sq (u / 2)
    ring_nf at h2 hsc ⊢; nlinarith [Real.sin_sq_add_cos_sq u]
  have h1 : |Real.sin (u / 2)| ^ 2 ≤ |u / 2| ^ 2 := sq_le_sq.2 (by simpa using Real.abs_sin_le_abs)
  have h2 : 4 * |u / 2| ^ 2 = |u| ^ 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
  rw [← sq_abs (Real.sin (u / 2))] at hsq
  nlinarith [norm_nonneg (exp ((u : ℂ) * I) - 1), abs_nonneg u]

private theorem integral_cexp_karhunenLoeve_partialSum {ι : Type*} (m t : H) (φ : ι → H)
    {lam : ι → ℝ} (hlam : ∀ i, 0 ≤ lam i) (F : Finset ι) :
    ∫ ω : ι → ℝ, exp ((⟪t, m + ∑ i ∈ F, (√(lam i) * ω i) • φ i⟫_ℝ : ℂ) * I)
      ∂(Measure.infinitePi fun _ : ι ↦ gaussianReal 0 1) =
        exp ((⟪t, m⟫_ℝ : ℂ) * I - (∑ i ∈ F, lam i * ⟪t, φ i⟫_ℝ ^ 2 : ℝ) / 2) := by
  let P : Measure (ι → ℝ) := Measure.infinitePi fun _ : ι ↦ gaussianReal 0 1
  have hind : iIndepFun
      (fun (i : F) (ω : ι →
          ℝ) ↦ exp ((((√(lam i.val) * ⟪t, φ i.val⟫_ℝ) * ω i.val : ℝ) : ℂ) * I)) P :=
    ((TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ι ↦ gaussianReal 0 1)).precomp
      Subtype.val_injective).comp
      (fun (i : F) (u : ℝ) ↦ exp ((((√(lam i.val) * ⟪t, φ i.val⟫_ℝ) * u : ℝ) : ℂ) * I))
      (fun _ ↦ by fun_prop)
  have hpt (ω : ι → ℝ) : exp ((⟪t, m + ∑ i ∈ F, (√(lam i) * ω i) • φ i⟫_ℝ : ℂ) * I) =
      exp ((⟪t, m⟫_ℝ : ℂ) * I) *
        ∏ i : F, exp ((((√(lam i.val) * ⟪t, φ i.val⟫_ℝ) * ω i.val : ℝ) : ℂ) * I) := by
    simp only [inner_add_right, inner_sum, inner_smul_right]
    rw [ofReal_add, add_mul, Complex.exp_add, ← Finset.sum_attach F, ← Complex.exp_sum]
    congr 2; rw [ofReal_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring
  simp_rw [hpt]
  rw [integral_const_mul, hind.integral_fun_prod_eq_prod_integral (fun i ↦
    ((Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul
        continuous_const)).measurable.comp (measurable_pi_apply i.val)).aestronglyMeasurable)]
  have hfac (i : F) : ∫ ω, exp ((((√(lam i.val) * ⟪t, φ i.val⟫_ℝ) * ω i.val : ℝ) : ℂ) * I) ∂P =
      exp (- (((lam i.val * ⟪t, φ i.val⟫_ℝ ^ 2 : ℝ) : ℂ) / 2)) := by
    have hcf : ∫ ω, exp ((((√(lam i.val) * ⟪t, φ i.val⟫_ℝ) * ω i.val : ℝ) : ℂ) * I) ∂P =
        charFun (P.map (fun ω : ι → ℝ ↦ ω i.val)) (√(lam i.val) * ⟪t, φ i.val⟫_ℝ) := by
      rw [charFun_apply_real, integral_map (measurable_pi_apply i.val).aemeasurable (by fun_prop)]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ by simp [ofReal_mul])
    rw [hcf, Measure.infinitePi_map_eval _ i.val, charFun_gaussianReal]
    congr 1; rw [← ofReal_pow, mul_pow, Real.sq_sqrt (hlam i.val)]; push_cast; ring
  simp_rw [hfac]; rw [← Complex.exp_sum, ← Complex.exp_add]; congr 1
  rw [Finset.sum_coe_sort F (fun j ↦ - (((lam j * ⟪t, φ j⟫_ℝ ^ 2 : ℝ) : ℂ) / 2)),
    Finset.sum_neg_distrib, ← Finset.sum_div, ofReal_sum, sub_eq_add_neg]

end CharFunPartialSumHelper

section HilbertGaussian

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]

/-- **Top-down Karhunen–Loève coordinate law.** For a Gaussian Borel measure `μ` on a
second-countable complete real Hilbert space `H` and any unit eigenvector `e` of
`centeredCovarianceOperator μ` with `0 < lam`, the normalized projection
`z ↦ (√lam)⁻¹ * ⟪z - μ[id], e⟫_ℝ` has law `gaussianReal 0 1` under `μ`. -/
theorem IsGaussian.hasLaw_inv_sqrt_mul_inner_sub_mean_of_eigenvector {μ : Measure H}
    [IsGaussian μ] {e : H} {lam : ℝ} (he : ‖e‖ = 1) (hlam : 0 < lam)
    (heig : centeredCovarianceOperator μ e = lam • e) :
    HasLaw (fun z : H ↦ (√lam)⁻¹ * ⟪z - μ[id], e⟫_ℝ) (gaussianReal 0 1) μ := by
  let L : H →L[ℝ] ℝ := (√lam)⁻¹ • innerSL ℝ e
  have hsub := gaussianReal_sub_const
    (⟨by fun_prop, IsGaussian.map_eq_gaussianReal L⟩ :
      HasLaw L (gaussianReal (μ[L]) (Var[L; μ]).toNNReal) μ) (L (μ[id]))
  have hfun : (fun z : H ↦ L z - L (μ[id])) = fun z ↦ (√lam)⁻¹ * ⟪z - μ[id], e⟫_ℝ := by
    ext z; simp [L, real_inner_comm, inner_sub_left, mul_sub]
  have hmean : μ[L] - L (μ[id]) = 0 := by
    simp [L.integral_comp_id_comm (IsGaussian.integrable_id (μ := μ))]
  have hv : Var[L; μ] = 1 := by
    rw [show (L : H → ℝ) = fun z ↦ (√lam)⁻¹ * ⟪e, z⟫_ℝ from rfl, variance_const_mul,
      ← inner_centeredCovarianceOperator_self_eq_variance (IsGaussian.memLp_two_id (μ := μ)),
      heig, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, he, inv_pow,
      Real.sq_sqrt hlam.le]; field_simp [hlam.ne']
  rwa [hfun, hmean, hv, Real.toNNReal_one] at hsub

/-- **Mutual independence of covariance-orthogonal centered projections.** Under a Gaussian Borel
measure `μ` on a second-countable complete real Hilbert space `H`, for any family `v : ι → H`
satisfying `Pairwise fun i j ↦ ⟪centeredCovarianceOperator μ (v i), v j⟫_ℝ = 0`, the centered
projections `i ↦ (fun z ↦ ⟪z - μ[id], v i⟫_ℝ)` are mutually independent (`iIndepFun`). -/
theorem IsGaussian.iIndepFun_inner_sub_mean_of_pairwise_cov_zero
    {ι : Type*} {μ : Measure H} [IsGaussian μ] {v : ι → H}
    (horth : Pairwise fun i j ↦ ⟪centeredCovarianceOperator μ (v i), v j⟫_ℝ = 0) :
    iIndepFun (fun i (z : H) ↦ ⟪z - μ[id], v i⟫_ℝ) μ := by
  rw [iIndepFun_iff_finset]; intro s
  let Φ : H →L[ℝ] (s → ℝ) := ContinuousLinearMap.pi fun i : s ↦ innerSL ℝ (v i.val)
  have hΦ : HasGaussianLaw (fun z ↦ Φ z) μ := (IsGaussian.hasGaussianLaw_id (μ := μ)).map_fun Φ
  have hind : iIndepFun (fun (i : s) (z : H) ↦ ⟪v i.val, z⟫_ℝ) μ :=
    hΦ.iIndepFun_of_covariance_eq_zero fun i j hij ↦ by
      dsimp only [Φ, ContinuousLinearMap.pi_apply, innerSL_apply_apply]
      rw [← inner_centeredCovarianceOperator_eq_cov (IsGaussian.memLp_two_id (μ := μ))]
      exact horth (Subtype.coe_ne_coe.mpr hij)
  refine (hind.comp (fun (i : s) (u : ℝ) ↦ u - ⟪v i.val, μ[id]⟫_ℝ) (fun _ ↦ by fun_prop)).congr
    fun i ↦ ae_of_all _ fun z ↦ ?_
  dsimp only [Function.comp_apply, Finset.restrict_def]; rw [← inner_sub_right, real_inner_comm]

/-- **Top-down Karhunen–Loève mutual independence of orthogonal eigenvector coordinates.** For any
Gaussian Borel measure `μ` on a second-countable complete real Hilbert space `H` and any pairwise
orthogonal family `v : ι → H` of eigenvectors `centeredCovarianceOperator μ (v i) = lam i • v i`,
the centered projections `i ↦ (fun z ↦ ⟪z - μ[id], v i⟫_ℝ)` are mutually independent. -/
theorem IsGaussian.iIndepFun_inner_sub_mean_of_pairwise_ortho {ι : Type*} {μ : Measure H}
    [IsGaussian μ] {v : ι → H} {lam : ι → ℝ}
    (heig : ∀ i, centeredCovarianceOperator μ (v i) = lam i • v i)
    (horth : Pairwise fun i j ↦ ⟪v i, v j⟫_ℝ = 0) :
    iIndepFun (fun i (z : H) ↦ ⟪z - μ[id], v i⟫_ℝ) μ :=
  IsGaussian.iIndepFun_inner_sub_mean_of_pairwise_cov_zero fun i j hij ↦ by
    dsimp only; rw [heig i, inner_smul_left, RCLike.conj_to_real, horth hij, mul_zero]

private noncomputable def mkHilbertGaussianAux (m : H) {C : H →L[ℝ] H}
    (hpos : C.IsPositive) (hfin : C.nuclearENorm < ∞) :
    {μ : Measure H // IsGaussian μ ∧ μ[id] = m ∧ centeredCovarianceOperator μ = C} :=
  let spec := exists_hilbertBasis_forall_hasEigenvector
    (C.isCompactOperator_of_nuclearENorm_ne_top hfin.ne) hpos.isSymmetric
  let s := spec.choose; let b := spec.choose_spec.choose
  let lam := spec.choose_spec.choose_spec.choose
  let hspec := spec.choose_spec.choose_spec.choose_spec
  let P : Measure (s → ℝ) := Measure.infinitePi fun _ : s ↦ gaussianReal 0 1
  have : IsProbabilityMeasure P := inferInstance
  have hC_apply (i : s) : C (b i) = lam i • b i :=
    congrFun hspec.1 i ▸ (hspec.2 i).apply_eq_smul
  have hlam_nonneg (i : s) : 0 ≤ lam i := by
    have hi := hpos.re_inner_nonneg_right (b i)
    rw [RCLike.re_to_real, hC_apply i, inner_smul_right, real_inner_self_eq_norm_sq,
      b.orthonormal.1 i] at hi; linarith
  have htc :
      C ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule := by
    rwa [TauCeti.OperatorGauge.mem_finiteSubmodule,
      TauCeti.OperatorIdealFamily.operatorGauge_apply,
      TauCeti.OperatorIdealFamily.gauge_traceClass]
  have hlam_sum : Summable lam := .of_norm <|
    (summable_norm_inner_apply_of_mem_traceClass htc b).congr fun i ↦ by
      rw [hC_apply i, inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow,
        mul_one]
  have hξ_lp (i : s) : MemLp (fun ω : s → ℝ ↦ ω i) 2 P := by
    have hid : MemLp (id : ℝ → ℝ) 2 (P.map (fun ω : s → ℝ ↦ ω i)) := by
      rw [Measure.infinitePi_map_eval _ i]; simpa using memLp_id_gaussianReal (2 : ℝ≥0)
    exact (memLp_map_measure_iff aestronglyMeasurable_id
      (measurable_pi_apply i).aemeasurable).1 hid
  have hξ_sq (i : s) : ∫ ω : s → ℝ, (ω i) ^ 2 ∂P ≤ ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1) := by
    rw [← Measure.infinitePi_map_eval (fun _ : s ↦ gaussianReal 0 1) i,
      integral_map (measurable_pi_apply i).aemeasurable (by fun_prop)]
  let kl := exists_karhunenLoeve_limit m b.orthonormal hlam_nonneg hlam_sum hξ_lp hξ_sq
  let Θ : (s → ℝ) → H := kl.choose
  ⟨P.map Θ, by
    have hΘ_lp : MemLp Θ 2 P := kl.choose_spec.1
    let S : Finset s → (s → ℝ) → H := fun F ω ↦ m + ∑ i ∈ F, (√(lam i) * ω i) • b i
    have hint_sq : Tendsto (fun F : Finset s ↦ ∫ ω, ‖S F ω - Θ ω‖ ^ 2 ∂P) atTop (𝓝 0) :=
      kl.choose_spec.2.2.1
    refine isGaussian_and_moments_of_charFun m hpos fun t ↦ ?_
    have hchar_Θ : charFun (P.map Θ) t = ∫ ω, exp ((⟪t, Θ ω⟫_ℝ : ℂ) * I) ∂P := by
      rw [charFun_apply, integral_map hΘ_lp.aemeasurable (by fun_prop)]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only; rw [real_inner_comm])
    have hexp_cont : Continuous fun x : H ↦ exp ((⟪t, x⟫_ℝ : ℂ) * I) :=
      Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)).mul
          continuous_const)
    have hint2 : Integrable (fun ω ↦ exp ((⟪t, Θ ω⟫_ℝ : ℂ) * I)) P :=
      Integrable.of_bound
        (hexp_cont.measurable.comp_aemeasurable hΘ_lp.aemeasurable).aestronglyMeasurable 1
        (ae_of_all _ fun _ ↦ (Complex.norm_exp_ofReal_mul_I _).le)
    have hS_lim1 : Tendsto (fun F : Finset s ↦ ∫ ω, exp ((⟪t, S F ω⟫_ℝ : ℂ) * I) ∂P) atTop
        (𝓝 (∫ ω, exp ((⟪t, Θ ω⟫_ℝ : ℂ) * I) ∂P)) :=
      Metric.tendsto_nhds.2 fun ε hε ↦ by
        let K : ℝ := (‖t‖ ^ 2 + 1) / ε
        have hK : 0 < K := by positivity
        filter_upwards [hint_sq.eventually (gt_mem_nhds (div_pos (half_pos hε) hK))] with F hF
        have hSF_lp : MemLp (S F) 2 P := (memLp_const m).add (memLp_finsetSum F fun i _ ↦
          (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (b i)).comp_memLp'
            ((hξ_lp i).const_mul (√(lam i))))
        have hint1 : Integrable (fun ω ↦ exp ((⟪t, S F ω⟫_ℝ : ℂ) * I)) P :=
          Integrable.of_bound
            (hexp_cont.measurable.comp_aemeasurable hSF_lp.aemeasurable).aestronglyMeasurable 1
            (ae_of_all _ fun _ ↦ (Complex.norm_exp_ofReal_mul_I _).le)
        have hint_u2 : Integrable (fun ω ↦ ‖S F ω - Θ ω‖ ^ 2) P :=
          (hSF_lp.sub hΘ_lp).integrable_norm_pow (by norm_num)
        rw [dist_eq_norm, ← integral_sub hint1 hint2]
        have hle : ‖∫ ω, (exp ((⟪t, S F ω⟫_ℝ : ℂ) * I) - exp ((⟪t, Θ ω⟫_ℝ : ℂ) * I)) ∂P‖ ≤
            ε / 2 + K * ∫ ω, ‖S F ω - Θ ω‖ ^ 2 ∂P := by
          refine (norm_integral_le_integral_norm _).trans ((integral_mono (hint1.sub hint2).norm
            ((integrable_const (ε / 2)).add (hint_u2.const_mul K)) fun ω ↦ ?_).trans ?_)
          · have h1 : ‖exp ((⟪t, S F ω⟫_ℝ : ℂ) * I) - exp ((⟪t, Θ ω⟫_ℝ : ℂ) * I)‖ ≤
                ‖t‖ * ‖S F ω - Θ ω‖ := (norm_cexp_ofReal_mul_I_sub_le _ _).trans <| by
              rw [← inner_sub_right, ← Real.norm_eq_abs]; exact norm_inner_le_norm t (S F ω - Θ ω)
            refine h1.trans (le_of_mul_le_mul_left ?_ hε)
            have hK_mul : ε * K = ‖t‖ ^ 2 + 1 := mul_div_cancel₀ _ hε.ne'
            dsimp only [Pi.add_apply]
            nlinarith [sq_nonneg (‖t‖ * ‖S F ω - Θ ω‖ - ε / 2), sq_nonneg ‖S F ω - Θ ω‖]
          · dsimp only [Pi.add_apply]
            rw [integral_add (integrable_const _) (hint_u2.const_mul K), integral_const_mul,
              integral_const, probReal_univ, one_smul]
        have hKF : K * ∫ ω, ‖S F ω - Θ ω‖ ^ 2 ∂P < ε / 2 :=
          (mul_lt_mul_of_pos_left hF hK).trans_eq (mul_div_cancel₀ _ hK.ne')
        linarith
    have hS_lim2 : Tendsto (fun F : Finset s ↦ ∫ ω, exp ((⟪t, S F ω⟫_ℝ : ℂ) * I) ∂P) atTop
        (𝓝 (exp ((⟪t, m⟫_ℝ : ℂ) * I - ⟪C t, t⟫_ℝ / 2))) := by
      have hF_eq (F : Finset s) : ∫ ω, exp ((⟪t, S F ω⟫_ℝ : ℂ) * I) ∂P =
          exp ((⟪t, m⟫_ℝ : ℂ) * I - (∑ i ∈ F, lam i * ⟪t, b i⟫_ℝ ^ 2 : ℝ) / 2) :=
        integral_cexp_karhunenLoeve_partialSum m t b hlam_nonneg F
      simp_rw [hF_eq]
      have hhas : HasSum (fun i : s ↦ lam i * ⟪t, b i⟫_ℝ ^ 2) ⟪C t, t⟫_ℝ := by
        have hin : HasSum (fun i : s ↦ ⟪t, lam i • (b.repr t i) • b i⟫_ℝ) ⟪C t, t⟫_ℝ :=
          real_inner_comm (C t) t ▸
            (innerSL ℝ t).hasSum (C.hasSum_smul_repr_of_apply_eq_smul b lam hC_apply t)
        refine hin.congr_fun fun i ↦ ?_
        rw [b.repr_apply_apply, inner_smul_right, inner_smul_right, real_inner_comm (b i) t]; ring
      rw [HasSum, SummationFilter.unconditional_filter] at hhas
      exact ((Complex.continuous_exp.comp
        (continuous_const.sub (Complex.continuous_ofReal.div_const 2))).tendsto _).comp hhas
    rw [hchar_Θ]; exact tendsto_nhds_unique hS_lim1 hS_lim2⟩

/-- **Hilbert-space Gaussian measure `hilbertGaussian m C`.** For any mean `m : H` and bounded
operator `C : H →L[ℝ] H` on a second-countable complete real Hilbert space `H`,
`hilbertGaussian m C` is the unique Gaussian Borel probability measure with mean `m` and centered
covariance operator `C` whenever `C` is positive and trace-class (`C.nuclearENorm < ∞`), and
totalizes to `Measure.dirac m` otherwise. -/
noncomputable def hilbertGaussian (m : H) (C : H →L[ℝ] H) : Measure H :=
  @dite _ (C.IsPositive ∧ C.nuclearENorm < ∞) (Classical.propDecidable _)
    (fun h ↦ (mkHilbertGaussianAux m h.1 h.2).val) (fun _ ↦ Measure.dirac m)

@[simp]
theorem hilbertGaussian_of_not (m : H) {C : H →L[ℝ] H}
    (h : ¬ (C.IsPositive ∧ C.nuclearENorm < ∞)) : hilbertGaussian m C = Measure.dirac m :=
  dite_eq_right h

/-- `hilbertGaussian m C` is a Gaussian Borel probability measure unconditionally. -/
instance instIsGaussianHilbertGaussian (m : H) (C : H →L[ℝ] H) :
    IsGaussian (hilbertGaussian m C) := by
  by_cases h : C.IsPositive ∧ C.nuclearENorm < ∞
  · rw [show hilbertGaussian m C = (mkHilbertGaussianAux m h.1 h.2).val from dite_eq_left h]
    exact (mkHilbertGaussianAux m h.1 h.2).property.1
  · rw [hilbertGaussian_of_not m h]; infer_instance

/-- The Bochner mean `(hilbertGaussian m C)[id]` equals `m` unconditionally. -/
@[grind =]
theorem integral_id_hilbertGaussian (m : H) (C : H →L[ℝ] H) : (hilbertGaussian m C)[id] = m := by
  by_cases h : C.IsPositive ∧ C.nuclearENorm < ∞
  · rw [show hilbertGaussian m C = (mkHilbertGaussianAux m h.1 h.2).val from dite_eq_left h]
    exact (mkHilbertGaussianAux m h.1 h.2).property.2.1
  · rw [hilbertGaussian_of_not m h]; exact integral_dirac id m

/-- The Bochner mean `∫ x, x ∂hilbertGaussian m C` equals `m` unconditionally. -/
@[simp, grind =]
theorem integral_hilbertGaussian (m : H) (C : H →L[ℝ] H) : ∫ x, x ∂hilbertGaussian m C = m :=
  integral_id_hilbertGaussian m C

/-- **Centered covariance operator of `hilbertGaussian m C`.** Whenever `C` is positive and belongs
to the trace-class ideal, `centeredCovarianceOperator (hilbertGaussian m C) = C`. -/
@[simp, grind =]
theorem centeredCovarianceOperator_hilbertGaussian (m : H) {C : H →L[ℝ] H} (hpos : C.IsPositive)
    (htc : C ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule) :
    centeredCovarianceOperator (hilbertGaussian m C) = C := by
  have hfin : C.nuclearENorm < ∞ := by
    rwa [TauCeti.OperatorGauge.mem_finiteSubmodule,
      TauCeti.OperatorIdealFamily.operatorGauge_apply,
      TauCeti.OperatorIdealFamily.gauge_traceClass] at htc
  rw [show hilbertGaussian m C = (mkHilbertGaussianAux m hpos hfin).val from
    dite_eq_left ⟨hpos, hfin⟩]
  exact (mkHilbertGaussianAux m hpos hfin).property.2.2

/-- **Characteristic function of `hilbertGaussian m C`.** Whenever `C` is positive and trace-class,
`charFun (hilbertGaussian m C) t = exp (⟪t, m⟫_ℝ * I - ⟪C t, t⟫_ℝ / 2)`. -/
@[simp]
theorem charFun_hilbertGaussian (m : H) {C : H →L[ℝ] H} (hpos : C.IsPositive)
    (htc : C ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule)
    (t : H) : charFun (hilbertGaussian m C) t = exp (⟪t, m⟫_ℝ * I - ⟪C t, t⟫_ℝ / 2) := by
  rw [IsGaussian.charFun_inner_eq, integral_id_hilbertGaussian,
    centeredCovarianceOperator_hilbertGaussian m hpos htc]

@[simp]
theorem hilbertGaussian_zero (m : H) : hilbertGaussian m 0 = Measure.dirac m := by
  refine IsGaussian.ext_centeredCovarianceOperator (by simp) ?_
  rw [centeredCovarianceOperator_hilbertGaussian m ContinuousLinearMap.isPositive_zero
    (Submodule.zero_mem _), centeredCovarianceOperator_dirac]

/-- **Da Prato's existence and uniqueness theorem for Hilbert-space Gaussian measures.** On a
second-countable complete real Hilbert space `H`, for every `m : H` and every positive trace-class
operator `C : H →L[ℝ] H`, there exists a unique Borel measure `μ` on `H` such that `IsGaussian μ`,
`μ[id] = m`, and `centeredCovarianceOperator μ = C`. -/
theorem existsUnique_isGaussian_mean_centeredCovarianceOperator
    (m : H) {C : H →L[ℝ] H} (hpos : C.IsPositive)
    (htc : C ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule) :
    ∃! μ : Measure H, IsGaussian μ ∧ μ[id] = m ∧ centeredCovarianceOperator μ = C := by
  refine ⟨hilbertGaussian m C,
    ⟨inferInstance, integral_id_hilbertGaussian m C,
      centeredCovarianceOperator_hilbertGaussian m hpos htc⟩, ?_⟩
  rintro ν ⟨hν, hm, hc⟩; have : IsGaussian ν := hν
  exact IsGaussian.ext_centeredCovarianceOperator
    (hm.trans (integral_id_hilbertGaussian m C).symm)
    (hc.trans (centeredCovarianceOperator_hilbertGaussian m hpos htc).symm)

end HilbertGaussian

/-! ### Full topological support and infinite-dimensional Cameron–Martin nullity -/

section KerCenteredCovariance

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H]

private theorem apply_eq_zero_iff_inner_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {T : E →L[ℝ] E} (hT : T.IsPositive) (x : E) :
    T x = 0 ↔ ⟪T x, x⟫_ℝ = 0 := by
  refine ⟨fun hx ↦ by simp [hx], fun hx ↦ ?_⟩
  let y := T x; let D : ℝ := ⟪T y, y⟫_ℝ + 1
  have hTy_nn : 0 ≤ ⟪T y, y⟫_ℝ := by simpa using hT.re_inner_nonneg_left y
  have hD_pos : 0 < D := by positivity
  let t : ℝ := - ‖y‖ ^ 2 / D
  have hquad : 0 ≤ ⟪T (x + t • y), x + t • y⟫_ℝ := by
    simpa using hT.re_inner_nonneg_left (x + t • y)
  have hsym : ⟪T y, x⟫_ℝ = ‖y‖ ^ 2 := (hT.isSymmetric y x).trans (real_inner_self_eq_norm_sq y)
  have hTx : ⟪T x, y⟫_ℝ = ‖y‖ ^ 2 := real_inner_self_eq_norm_sq y
  rw [show ⟪T (x + t • y), x + t • y⟫_ℝ = 2 * t * ‖y‖ ^ 2 + t ^ 2 * ⟪T y, y⟫_ℝ by
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real, hx, hsym, hTx]; ring] at hquad
  have h1 : 0 ≤ D ^ 2 * (2 * t * ‖y‖ ^ 2 + t ^ 2 * ⟪T y, y⟫_ℝ) := mul_nonneg (sq_nonneg D) hquad
  have h2 : D ^ 2 * (2 * t * ‖y‖ ^ 2 + t ^ 2 * ⟪T y, y⟫_ℝ) = - (‖y‖ ^ 2) ^ 2 * (D + 1) := by
    rw [show ⟪T y, y⟫_ℝ = D - 1 by simp [D]]; dsimp only [t]; field_simp [hD_pos.ne']; ring
  exact norm_eq_zero.1 (sq_eq_zero_iff.1 (by nlinarith [sq_nonneg (‖y‖ ^ 2)]))

/-- **Kernel characterization of `centeredCovarianceOperator`.** The centered covariance operator of
a Borel measure `μ` on a complete real Hilbert space `H` is injective (`ker = ⊥`) iff its quadratic
form is strictly positive on every nonzero vector `x ≠ 0`. -/
theorem ker_centeredCovarianceOperator_eq_bot_iff (μ : Measure H) :
    LinearMap.ker (centeredCovarianceOperator μ : H →ₗ[ℝ] H) = ⊥ ↔
      ∀ x : H, x ≠ 0 → 0 < ⟪centeredCovarianceOperator μ x, x⟫_ℝ := by
  rw [Submodule.eq_bot_iff]
  refine ⟨fun h x hx ↦ lt_of_le_of_ne (by simp [inner_centeredCovarianceOperator])
    (fun h0 ↦ hx (h x ((apply_eq_zero_iff_inner_eq_zero (isPositive_centeredCovarianceOperator μ)
      x).2 h0.symm))), fun h x hx ↦ ?_⟩
  by_contra hx0
  have hpos := h x hx0
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hx; simp [hx] at hpos

end KerCenteredCovariance

section OrthProjHelper

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private noncomputable def basisProjCLM (b : HilbertBasis ι ℝ H) (F : Finset ι) : H →L[ℝ] H :=
  ∑ i ∈ F, (innerSL ℝ (b i)).smulRight (b i)

private noncomputable def basisRemCLM (b : HilbertBasis ι ℝ H) (F : Finset ι) : H →L[ℝ] H :=
  ContinuousLinearMap.id ℝ H - basisProjCLM b F

private theorem basisProjCLM_apply (b : HilbertBasis ι ℝ H) (F : Finset ι) (x : H) :
    basisProjCLM b F x = ∑ i ∈ F, ⟪b i, x⟫_ℝ • b i := by simp [basisProjCLM, sum_apply]

private theorem inner_basisProjCLM_of_mem (b : HilbertBasis ι ℝ H) {F : Finset ι} {j : ι}
    (hj : j ∈ F) (x : H) : ⟪b j, basisProjCLM b F x⟫_ℝ = ⟪b j, x⟫_ℝ := by
  rw [basisProjCLM_apply, inner_sum]; simp_rw [inner_smul_right]
  rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [b.orthonormal.2 hij.symm])
    (fun h ↦ (h hj).elim)]; simp [b.orthonormal.1 j]

private theorem inner_basisRemCLM_of_mem (b : HilbertBasis ι ℝ H) {F : Finset ι} {j : ι}
    (hj : j ∈ F) (x : H) : ⟪b j, basisRemCLM b F x⟫_ℝ = 0 := by
  simp [basisRemCLM, inner_sub_right, inner_basisProjCLM_of_mem b hj]

private theorem inner_basisProjCLM_symm (b : HilbertBasis ι ℝ H) (F : Finset ι) (x y : H) :
    ⟪x, basisProjCLM b F y⟫_ℝ = ⟪basisProjCLM b F x, y⟫_ℝ := by
  simp only [basisProjCLM_apply, inner_sum, sum_inner, inner_smul_right, inner_smul_left,
    RCLike.conj_to_real]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [real_inner_comm (b i) x, real_inner_comm y (b i), mul_comm]

private theorem inner_basisRemCLM_symm (b : HilbertBasis ι ℝ H) (F : Finset ι) (x y : H) :
    ⟪x, basisRemCLM b F y⟫_ℝ = ⟪basisRemCLM b F x, y⟫_ℝ := by
  simp [basisRemCLM, inner_sub_right, inner_sub_left, inner_basisProjCLM_symm]

private theorem norm_basisRemCLM_sq (b : HilbertBasis ι ℝ H) (F : Finset ι) (x : H) :
    ‖basisRemCLM b F x‖ ^ 2 = ‖x‖ ^ 2 - ∑ i ∈ F, ⟪b i, x⟫_ℝ ^ 2 := by
  have horth : ⟪basisProjCLM b F x, basisRemCLM b F x⟫_ℝ = 0 := by
    rw [basisProjCLM_apply, sum_inner]; exact Finset.sum_eq_zero fun i hi ↦ by
      rw [inner_smul_left, RCLike.conj_to_real, inner_basisRemCLM_of_mem b hi, mul_zero]
  have hP_sq : ‖basisProjCLM b F x‖ ^ 2 = ∑ i ∈ F, ⟪b i, x⟫_ℝ ^ 2 := by
    rw [basisProjCLM_apply, TauCeti.norm_sum_sq_eq_sum_norm_sq_of_pairwise_inner_eq_zero (𝕜 := ℝ)
      fun i _ j _ hij ↦ by
        dsimp only; rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
          b.orthonormal.2 hij, mul_zero, mul_zero]]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [norm_smul, b.orthonormal.1 i, mul_one, Real.norm_eq_abs, sq_abs]
  have hpyth := @norm_add_sq_real H _ _ (basisProjCLM b F x) (basisRemCLM b F x)
  rw [show basisProjCLM b F x + basisRemCLM b F x = x by simp [basisRemCLM], horth, hP_sq] at hpyth
  linarith

private theorem tendsto_norm_basisRemCLM (b : HilbertBasis ι ℝ H) (x : H) :
    Tendsto (fun F : Finset ι ↦ ‖basisRemCLM b F x‖) atTop (𝓝 0) := by
  have hrepr : HasSum (fun i : ι ↦ ⟪b i, x⟫_ℝ • b i) x :=
    (b.hasSum_repr x).congr_fun fun i ↦ by rw [b.repr_apply_apply]
  rw [HasSum, SummationFilter.unconditional_filter] at hrepr
  have hQ := (tendsto_const_nhds (x := x)).sub
    (by simpa only [basisProjCLM_apply] using hrepr : Tendsto (fun F ↦ basisProjCLM b F x) _ _)
  rw [sub_self] at hQ
  simpa only [basisRemCLM, sub_apply, ContinuousLinearMap.id_apply, norm_zero] using hQ.norm

end OrthProjHelper

section SupportAndCameronMartin

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]

private theorem tendsto_integral_norm_basisRemCLM_sq {ι : Type*} {μ : Measure H} [IsFiniteMeasure μ]
    (hLp : MemLp id 2 μ) (b : HilbertBasis ι ℝ H) {lam : ι → ℝ}
    (hC_apply : ∀ i, centeredCovarianceOperator μ (b i) = lam i • b i) :
    Tendsto (fun F : Finset ι ↦ ∫ z, ‖basisRemCLM b F (z - μ[id])‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  have hsub : MemLp (fun z : H ↦ z - μ[id]) 2 μ := hLp.sub (memLp_const _)
  have hint_z : Integrable (fun z : H ↦ ‖z - μ[id]‖ ^ 2) μ :=
    hsub.integrable_norm_pow (by norm_num)
  have hint_i (i : ι) : Integrable (fun z : H ↦ ⟪b i, z - μ[id]⟫_ℝ ^ 2) μ := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      (hsub.const_inner (𝕜 := ℝ) (b i)).integrable_norm_pow (p := 2) (by norm_num)
  have hQ_eq (F : Finset ι) :
      (∫ z, ‖basisRemCLM b F (z - μ[id])‖ ^ 2 ∂μ) = (∫ z, ‖z - μ[id]‖ ^ 2 ∂μ) - ∑ i ∈ F, lam i := by
    simp_rw [norm_basisRemCLM_sq]
    rw [integral_sub hint_z (integrable_finsetSum F fun i _ ↦ hint_i i),
      integral_finsetSum F fun i _ ↦ hint_i i]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hlam_eq : ⟪centeredCovarianceOperator μ (b i), b i⟫_ℝ = lam i := by
      rw [hC_apply i, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
        b.orthonormal.1 i, one_pow, mul_one]
    rw [← hlam_eq, inner_centeredCovarianceOperator_eq_integral' hLp]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only; rw [sq])
  have hs : Summable lam := .of_norm <|
    (summable_norm_inner_apply_of_mem_traceClass
      (centeredCovarianceOperator_mem_traceClass hLp) b).congr fun i ↦ by
        rw [hC_apply i, inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow,
          mul_one]
  have htsum : (∑' i, lam i) = ∫ z, ‖z - μ[id]‖ ^ 2 ∂μ := by
    rw [← tsum_inner_centeredCovarianceOperator_eq_integral_norm_sq hLp b]
    exact tsum_congr fun i ↦ by
      rw [hC_apply i, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
        b.orthonormal.1 i, one_pow, mul_one]
  have hlam_has : HasSum lam (∫ z, ‖z - μ[id]‖ ^ 2 ∂μ) := htsum ▸ hs.hasSum
  rw [HasSum, SummationFilter.unconditional_filter] at hlam_has; simp_rw [hQ_eq]
  have hlim := (tendsto_const_nhds (x := ∫ z, ‖z - μ[id]‖ ^ 2 ∂μ)).sub hlam_has
  rwa [sub_self] at hlim

/-- **Strict positivity on metric balls.** Every Gaussian Borel measure `μ` on a second-countable
complete real Hilbert space `H` with injective centered covariance operator
(`LinearMap.ker (centeredCovarianceOperator μ : H →ₗ[ℝ] H) = ⊥`) assigns strictly positive measure
to every open metric ball `Metric.ball a r` (`0 < r`). -/
theorem IsGaussian.measure_ball_pos_of_ker_centeredCovarianceOperator_eq_bot {μ : Measure H}
    [IsGaussian μ] (hker : LinearMap.ker (centeredCovarianceOperator μ : H →ₗ[ℝ] H) = ⊥)
    (a : H) {r : ℝ} (hr : 0 < r) : 0 < μ (Metric.ball a r) := by
  let m : H := μ[id]; let a₀ : H := a - m; let C : H →L[ℝ] H := centeredCovarianceOperator μ
  have hLp : MemLp id 2 μ := IsGaussian.memLp_two_id (μ := μ)
  have hpos : C.IsPositive := isPositive_centeredCovarianceOperator μ
  obtain ⟨s, b, lam, hb_coe, hlam_ne, hev⟩ :=
    exists_hilbertBasis_forall_hasEigenvector_ne_zero
      (C.isCompactOperator_of_nuclearENorm_ne_top
        (nuclearENorm_centeredCovarianceOperator_lt_top hLp).ne) hpos.isSymmetric hker
  have hC_apply (i : s) : C (b i) = lam i • b i := by
    rw [congrFun hb_coe i]; exact (hev i).apply_eq_smul
  have hlam_pos (i : s) : 0 < lam i := by
    have hi := hpos.re_inner_nonneg_right (b i)
    rw [RCLike.re_to_real, hC_apply i, inner_smul_right, real_inner_self_eq_norm_sq,
      b.orthonormal.1 i] at hi
    exact lt_of_le_of_ne (by linarith) (hlam_ne i).symm
  obtain ⟨F, hQa_lt, hQint_lt⟩ :=
    (((tendsto_norm_basisRemCLM b a₀).eventually (gt_mem_nhds (by positivity : 0 < r / 3))).and
      ((tendsto_integral_norm_basisRemCLM_sq hLp b hC_apply).eventually
        (gt_mem_nhds (by positivity : 0 < (r / 3) ^ 2 / 2)))).exists
  let X : H → H := fun z ↦ basisProjCLM b F (z - m)
  let Y : H → H := fun z ↦ basisRemCLM b F (z - m)
  have hXY_indep : IndepFun X Y μ := by
    have hPQ_gauss : HasGaussianLaw (fun z ↦ (basisProjCLM b F z, basisRemCLM b F z)) μ :=
      (IsGaussian.hasGaussianLaw_id (μ := μ)).map_fun ((basisProjCLM b F).prod (basisRemCLM b F))
    have hPQ_indep : IndepFun (basisProjCLM b F) (basisRemCLM b F) μ :=
      hPQ_gauss.indepFun_of_covariance_inner fun x y ↦ by
        simp_rw [inner_basisProjCLM_symm b F x, inner_basisRemCLM_symm b F y,
          ← inner_centeredCovarianceOperator_eq_cov hLp]
        rw [basisProjCLM_apply, map_sum, sum_inner]; refine Finset.sum_eq_zero fun i hi ↦ ?_
        rw [map_smul, hC_apply i, smul_smul, inner_smul_left, RCLike.conj_to_real,
          inner_basisRemCLM_of_mem b hi, mul_zero]
    rw [show X = (fun u ↦ u - basisProjCLM b F m) ∘ basisProjCLM b F by ext z; simp [X, map_sub],
      show Y = (fun u ↦ u - basisRemCLM b F m) ∘ basisRemCLM b F by ext z; simp [Y, map_sub]]
    exact hPQ_indep.comp (by fun_prop) (by fun_prop)
  let δ : ℝ := r / (3 * ((F.card : ℝ) + 1))
  have hδ_pos : 0 < δ := by positivity
  let U_A : Set H := ⋂ i ∈ F, {x : H | |⟪b i, x⟫_ℝ - ⟪b i, a₀⟫_ℝ| < δ}
  have hUA_meas : MeasurableSet U_A := Finset.measurableSet_biInter F fun _ _ ↦
    (isOpen_lt (by fun_prop) continuous_const).measurableSet
  have hA_ne : μ (X ⁻¹' U_A) ≠ 0 := by
    have hpre_A :
        X ⁻¹' U_A = ⋂ i ∈ F, (fun z : H ↦ ⟪z - m, b i⟫_ℝ) ⁻¹' Metric.ball ⟪b i, a₀⟫_ℝ δ := by
      ext z; simp only [U_A, Set.mem_preimage, Set.mem_iInter, Set.mem_ofPred_eq, Metric.mem_ball,
        Real.dist_eq]
      exact forall₂_congr fun i hi ↦ by
        rw [show X z = basisProjCLM b F (z - m) from rfl, inner_basisProjCLM_of_mem b hi,
          real_inner_comm (z - m) (b i)]
    rw [hpre_A, (IsGaussian.iIndepFun_inner_sub_mean_of_pairwise_ortho hC_apply
      (fun i j hij ↦ b.orthonormal.2 hij)).measure_inter_preimage_eq_mul F
      (fun _ _ ↦ Metric.isOpen_ball.measurableSet), Finset.prod_ne_zero_iff]
    intro i _
    let Z : H → ℝ := fun z ↦ (√(lam i))⁻¹ * ⟪z - m, b i⟫_ℝ
    have hZ_law := IsGaussian.hasLaw_inv_sqrt_mul_inner_sub_mean_of_eigenvector
      (b.orthonormal.1 i) (hlam_pos i) (hC_apply i)
    have hinv_pos : 0 < (√(lam i))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 (hlam_pos i))
    let c : ℝ := (√(lam i))⁻¹ * ⟪b i, a₀⟫_ℝ; let ρ : ℝ := (√(lam i))⁻¹ * δ
    have hsub_Z :
        Z ⁻¹' Metric.ball c ρ ⊆ (fun z : H ↦ ⟪z - m, b i⟫_ℝ) ⁻¹' Metric.ball ⟪b i, a₀⟫_ℝ δ :=
      fun z hz ↦ by
        simp only [Z, c, ρ, Set.mem_preimage, Metric.mem_ball, Real.dist_eq, ← mul_sub, abs_mul,
          abs_of_pos hinv_pos] at hz ⊢
        exact lt_of_mul_lt_mul_left hz hinv_pos.le
    have hball_pos : 0 < μ (Z ⁻¹' Metric.ball c ρ) := by
      rw [← Measure.map_apply (by fun_prop) Metric.isOpen_ball.measurableSet, hZ_law.map_eq]
      have hmem : c ∈ (gaussianReal 0 1).support := by
        rw [TauCeti.Probability.support_gaussianReal 0 1]; simp
      exact (Measure.mem_support_iff_forall c).1 hmem _
        (Metric.ball_mem_nhds c (mul_pos hinv_pos hδ_pos))
    exact (hball_pos.trans_le (measure_mono hsub_Z)).ne'
  have hB_ne : μ (Y ⁻¹' Metric.ball 0 (r / 3)) ≠ 0 := fun hB0 ↦ by
    let B : Set H := Y ⁻¹' Metric.ball 0 (r / 3)
    have hB_meas : MeasurableSet B := Metric.isOpen_ball.measurableSet.preimage (by fun_prop)
    have hBc : μ Bᶜ = 1 := by rw [prob_compl_eq_one_sub hB_meas, hB0, tsub_zero]
    have hint_Y : Integrable (fun z : H ↦ ‖Y z‖ ^ 2) μ :=
      ((basisRemCLM b F).comp_memLp' (hLp.sub (memLp_const m))).integrable_norm_pow (by norm_num)
    have h1 : (r / 3) ^ 2 ≤ ∫ z in Bᶜ, ‖Y z‖ ^ 2 ∂μ := by
      rw [← show ∫ _ in Bᶜ, (r / 3) ^ 2 ∂μ = (r / 3) ^ 2 by simp [Measure.real, hBc]]
      refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μ Bᶜ))
        hint_Y.integrableOn hB_meas.compl fun z hz ↦ sq_le_sq' (by linarith [norm_nonneg (Y z)]) ?_
      simpa only [B, Set.mem_compl_iff, Set.mem_preimage, Metric.mem_ball, dist_zero_right,
        not_lt] using hz
    have h2 := setIntegral_le_integral hint_Y (ae_of_all _ fun _ ↦ sq_nonneg _) (s := Bᶜ)
    linarith [sq_pos_of_pos (by positivity : 0 < r / 3)]
  have hsub_ball : X ⁻¹' U_A ∩ Y ⁻¹' Metric.ball 0 (r / 3) ⊆ Metric.ball a r := by
    rintro z ⟨hzA, hzB⟩
    simp only [U_A, Set.mem_preimage, Set.mem_iInter, Set.mem_ofPred_eq] at hzA
    have hA_coord (i : s) (hi : i ∈ F) : |⟪b i, z - m⟫_ℝ - ⟪b i, a₀⟫_ℝ| ≤ δ := by
      have hi' := hzA i hi
      rw [show X z = basisProjCLM b F (z - m) from rfl, inner_basisProjCLM_of_mem b hi] at hi'
      exact hi'.le
    have hB_norm : ‖Y z‖ < r / 3 := by
      simpa only [Set.mem_preimage, Metric.mem_ball, dist_zero_right] using hzB
    have hP_diff : ‖X z - basisProjCLM b F a₀‖ < r / 3 := by
      have hle1 : ‖X z - basisProjCLM b F a₀‖ ≤ (F.card : ℝ) * δ := by
        rw [show X z - basisProjCLM b F a₀ = ∑ i ∈ F, (⟪b i, z - m⟫_ℝ - ⟪b i, a₀⟫_ℝ) • b i by
          simp only [X, basisProjCLM_apply, ← Finset.sum_sub_distrib, sub_smul]]
        refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i hi ↦ ?_).trans_eq
          (by rw [Finset.sum_const, nsmul_eq_mul]))
        rw [norm_smul, b.orthonormal.1 i, mul_one, Real.norm_eq_abs]; exact hA_coord i hi
      have heq : ((F.card : ℝ) + 1) * δ = r / 3 := by dsimp only [δ]; field_simp
      exact hle1.trans_lt (by nlinarith)
    rw [Metric.mem_ball, dist_eq_norm,
      show z - a = (X z - basisProjCLM b F a₀) + Y z - basisRemCLM b F a₀ by
        simp only [X, Y, basisRemCLM, a₀, sub_apply, ContinuousLinearMap.id_apply]; abel]
    linarith [norm_sub_le ((X z - basisProjCLM b F a₀) + Y z) (basisRemCLM b F a₀),
      norm_add_le (X z - basisProjCLM b F a₀) (Y z)]
  have hinter_pos : 0 < μ (X ⁻¹' U_A ∩ Y ⁻¹' Metric.ball 0 (r / 3)) := by
    rw [hXY_indep.measure_inter_preimage_eq_mul U_A (Metric.ball 0 (r / 3)) hUA_meas
      Metric.isOpen_ball.measurableSet]; exact ENNReal.mul_pos hA_ne hB_ne
  exact hinter_pos.trans_le (measure_mono hsub_ball)

/-- **Da Prato's full-support characterization (`IsOpenPosMeasure` form).** Every Gaussian Borel
measure `μ` on a second-countable complete real Hilbert space `H` with injective centered covariance
operator satisfies `μ.IsOpenPosMeasure`. -/
theorem IsGaussian.isOpenPosMeasure_of_ker_centeredCovarianceOperator_eq_bot {μ : Measure H}
    [IsGaussian μ] (hker : LinearMap.ker (centeredCovarianceOperator μ : H →ₗ[ℝ] H) = ⊥) :
    μ.IsOpenPosMeasure := ⟨fun U hU ⟨a, ha⟩ ↦ by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU a ha
  exact ((IsGaussian.measure_ball_pos_of_ker_centeredCovarianceOperator_eq_bot hker a hr).trans_le
    (measure_mono hball)).ne'⟩

/-- **Da Prato's full topological support theorem.** Every Gaussian Borel measure `μ` on a
second-countable complete real Hilbert space `H` with injective centered covariance operator has
full topological support `μ.support = Set.univ`. -/
theorem IsGaussian.support_eq_univ_of_ker_centeredCovarianceOperator_eq_bot {μ : Measure H}
    [IsGaussian μ] (hker : LinearMap.ker (centeredCovarianceOperator μ : H →ₗ[ℝ] H) = ⊥) :
    μ.support = Set.univ := by
  have := IsGaussian.isOpenPosMeasure_of_ker_centeredCovarianceOperator_eq_bot hker
  exact Measure.support_eq_univ

private theorem integral_exp_neg_half_sq_gaussianReal :
    ∫ u : ℝ, Real.exp (-(1 / 2) * u ^ 2) ∂(gaussianReal 0 1) = (√2)⁻¹ := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hpt (u : ℝ) : gaussianPDFReal 0 1 u • Real.exp (-(1 / 2) * u ^ 2) =
      (√(2 * Real.pi))⁻¹ * Real.exp (-1 * u ^ 2) := by
    simp only [gaussianPDFReal, smul_eq_mul, NNReal.coe_one, mul_one, sub_zero]
    rw [mul_assoc, ← Real.exp_add]; exact congrArg _ (congrArg Real.exp (by ring))
  simp_rw [hpt]; rw [integral_const_mul, integral_gaussian (1 : ℝ), div_one,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), mul_inv]
  have hpi : √Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'; field_simp [hpi]

/-- **Infinite-dimensional Cameron–Martin measure-zero theorem.** Let `μ` be a Gaussian Borel
measure on a second-countable complete real Hilbert space `H`, and let `e : ℕ → H` be an orthonormal
sequence of eigenvectors of `centeredCovarianceOperator μ` with strictly positive eigenvalues
`0 < lam n`. Then `{x : H | Summable fun n : ℕ ↦ (lam n)⁻¹ * ⟪x - μ[id], e n⟫_ℝ ^ 2}` has
`μ`-measure zero. -/
theorem IsGaussian.measure_summable_inv_mul_inner_sub_mean_sq_eq_zero {μ : Measure H}
    [IsGaussian μ] {e : ℕ → H} (he : Orthonormal ℝ e) {lam : ℕ → ℝ} (hlam : ∀ n, 0 < lam n)
    (heig : ∀ n, centeredCovarianceOperator μ (e n) = lam n • e n) :
    μ {x : H | Summable fun n : ℕ ↦ (lam n)⁻¹ * ⟪x - μ[id], e n⟫_ℝ ^ 2} = 0 := by
  let f : ℕ → H → ℝ := fun n x ↦ (lam n)⁻¹ * ⟪x - μ[id], e n⟫_ℝ ^ 2
  let Z : ℕ → H → ℝ := fun n x ↦ (√(lam n))⁻¹ * ⟪x - μ[id], e n⟫_ℝ
  have hf_eq (n : ℕ) (x : H) : f n x = (Z n x) ^ 2 := by
    simp [f, Z, mul_pow, inv_pow, Real.sq_sqrt (hlam n).le]
  have hf_nn (n : ℕ) (x : H) : 0 ≤ f n x := by rw [hf_eq]; exact sq_nonneg _
  have hlaplace (N : ℕ) :
      ∫ x, Real.exp (-(1 / 2) * ∑ n ∈ Finset.range N, f n x) ∂μ = ((√2)⁻¹) ^ N := by
    have hind : iIndepFun (fun (n : Fin N) (x : H) ↦ Real.exp (-(1 / 2) * (Z n.val x) ^ 2)) μ :=
      ((IsGaussian.iIndepFun_inner_sub_mean_of_pairwise_ortho heig he.2).precomp
        Fin.val_injective).comp
        (fun (n : Fin N) (u : ℝ) ↦ Real.exp (-(1 / 2) * ((√(lam n.val))⁻¹ * u) ^ 2))
        (fun _ ↦ by fun_prop)
    simp_rw [show ∀ x : H, Real.exp (-(1 / 2) * ∑ n ∈ Finset.range N, f n x) =
        ∏ n : Fin N, Real.exp (-(1 / 2) * (Z n.val x) ^ 2) from fun x ↦ by
      rw [← Real.exp_sum, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
      exact congrArg Real.exp (Finset.sum_congr rfl fun n _ ↦ by rw [hf_eq])]
    rw [hind.integral_fun_prod_eq_prod_integral (fun _ ↦ by fun_prop)]
    have hfac (n : Fin N) : ∫ x, Real.exp (-(1 / 2) * (Z n.val x) ^ 2) ∂μ = (√2)⁻¹ := by
      have hlaw := IsGaussian.hasLaw_inv_sqrt_mul_inner_sub_mean_of_eigenvector
        (he.1 n.val) (hlam n.val) (heig n.val)
      rw [← integral_map hlaw.aemeasurable
        (f := fun u : ℝ ↦ Real.exp (-(1 / 2) * u ^ 2)) (by fun_prop), hlaw.map_eq]
      exact integral_exp_neg_half_sq_gaussianReal
    simp_rw [hfac]; rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  let S_bdd : ℕ → Set H := fun M ↦ ⋂ N : ℕ, {x : H | ∑ n ∈ Finset.range N, f n x ≤ (M : ℝ)}
  have hcover : {x : H | Summable fun n : ℕ ↦ f n x} ⊆ ⋃ M : ℕ, S_bdd M := fun x hx ↦
    Set.mem_iUnion.2 ⟨⌈∑' n, f n x⌉₊, Set.mem_iInter.2 fun N ↦
      (hx.sum_le_tsum (Finset.range N) fun n _ ↦ hf_nn n x).trans (Nat.le_ceil _)⟩
  refine measure_mono_null hcover (measure_iUnion_null fun M ↦ ?_)
  rw [← measureReal_eq_zero_iff]; refine le_antisymm ?_ measureReal_nonneg
  have hbound (N : ℕ) : μ.real (S_bdd M) ≤ Real.exp ((1 / 2) * (M : ℝ)) * ((√2)⁻¹) ^ N := by
    let A : Set H := {x : H | ∑ n ∈ Finset.range N, f n x ≤ (M : ℝ)}
    have hA_meas : MeasurableSet A := (isClosed_le (by fun_prop) continuous_const).measurableSet
    have hint_exp : Integrable (fun x : H ↦ Real.exp (-(1 / 2) * ∑ n ∈ Finset.range N, f n x)) μ :=
      Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
        linarith [Finset.sum_nonneg fun n (_ : n ∈ Finset.range N) ↦ hf_nn n x])
    have hmarkov : μ.real A * Real.exp (-(1 / 2) * (M : ℝ)) ≤ ((√2)⁻¹) ^ N := by
      rw [show μ.real A * Real.exp (-(1 / 2) * (M : ℝ)) =
          ∫ _ in A, Real.exp (-(1 / 2) * (M : ℝ)) ∂μ by simp, ← hlaplace N]
      exact (setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μ A))
        hint_exp.integrableOn hA_meas fun x hx ↦ Real.exp_le_exp.2 (by
          have hx' : ∑ n ∈ Finset.range N, f n x ≤ (M : ℝ) := hx; linarith)).trans
        (setIntegral_le_integral hint_exp (ae_of_all _ fun _ ↦ (Real.exp_pos _).le))
    refine (measureReal_mono (Set.iInter_subset _ N)).trans ?_
    have hmul := mul_le_mul_of_nonneg_left hmarkov (Real.exp_pos ((1 / 2) * (M : ℝ))).le
    have hcancel : Real.exp ((1 / 2) * (M : ℝ)) * (μ.real A * Real.exp (-(1 / 2) * (M : ℝ))) =
        μ.real A := by rw [mul_comm (μ.real A), ← mul_assoc, ← Real.exp_add]; simp
    linarith
  have hlt1 : (√2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by rw [Real.lt_sqrt (by norm_num)]; norm_num)
  have hpow_lim :
      Tendsto (fun N : ℕ ↦ Real.exp ((1 / 2) * (M : ℝ)) * ((√2)⁻¹) ^ N) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hlt1).const_mul _
  exact ge_of_tendsto' hpow_lim hbound

/-- **Centered infinite-dimensional Cameron–Martin measure-zero theorem.** For a centered Gaussian
Borel measure (`μ[id] = 0`) on a second-countable complete real Hilbert space `H` and any
orthonormal eigenvector sequence `e : ℕ → H` of `centeredCovarianceOperator μ` with strictly
positive eigenvalues `0 < lam n`, `{x : H | Summable fun n ↦ (lam n)⁻¹ * ⟪x, e n⟫_ℝ ^ 2}` has
`μ`-measure zero. -/
theorem IsGaussian.measure_summable_inv_mul_inner_sq_eq_zero {μ : Measure H} [IsGaussian μ]
    (hmean : μ[id] = 0) {e : ℕ → H} (he : Orthonormal ℝ e) {lam : ℕ → ℝ} (hlam : ∀ n, 0 < lam n)
    (heig : ∀ n, centeredCovarianceOperator μ (e n) = lam n • e n) :
    μ {x : H | Summable fun n : ℕ ↦ (lam n)⁻¹ * ⟪x, e n⟫_ℝ ^ 2} = 0 := by
  have h := IsGaussian.measure_summable_inv_mul_inner_sub_mean_sq_eq_zero he hlam heig
  simp_rw [hmean, sub_zero] at h; exact h

end SupportAndCameronMartin

section Witnesses

/-- **Infinite-dimensional positive witness on `ℓ²(ℕ, ℝ)`.** Equipping `ℓ²(ℕ, ℝ)` with its Borel
σ-algebra, the diagonal operator with eigenvalues `2^{-(n+1)}` generates a centered Gaussian Borel
probability measure `hilbertGaussian 0 C` whose topological support is all of `ℓ²(ℕ, ℝ)`, while its
Cameron–Martin subspace `{x | Summable fun n ↦ 2 ^ (n + 1) * (x n) ^ 2}` has measure zero. -/
theorem exists_hilbertGaussian_support_eq_univ_l2Nat :
    let _ : MeasurableSpace ℓ^2(ℕ, ℝ) := borel ℓ^2(ℕ, ℝ)
    have : BorelSpace ℓ^2(ℕ, ℝ) := ⟨rfl⟩
    have : TopologicalSpace.SeparableSpace ℓ^2(ℕ, ℝ) := lp.separableSpace (by norm_num)
    ∃ C : ℓ^2(ℕ, ℝ) →L[ℝ] ℓ^2(ℕ, ℝ), C.IsPositive ∧
      C ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge
        ℓ^2(ℕ, ℝ) ℓ^2(ℕ, ℝ)).finiteSubmodule ∧
      LinearMap.ker (C : ℓ^2(ℕ, ℝ) →ₗ[ℝ] ℓ^2(ℕ, ℝ)) = ⊥ ∧
      (hilbertGaussian 0 C).support = Set.univ ∧
      hilbertGaussian 0 C {x : ℓ^2(ℕ, ℝ) | Summable fun n : ℕ ↦ (2 : ℝ) ^ (n + 1) * (x n) ^ 2} =
        0 := by
  let _ : MeasurableSpace ℓ^2(ℕ, ℝ) := borel ℓ^2(ℕ, ℝ)
  have : BorelSpace ℓ^2(ℕ, ℝ) := ⟨rfl⟩
  have : TopologicalSpace.SeparableSpace ℓ^2(ℕ, ℝ) := lp.separableSpace (by norm_num)
  let b : HilbertBasis ℕ ℝ ℓ^2(ℕ, ℝ) := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ ℓ^2(ℕ, ℝ))
  let lam : ℕ → ℝ := fun n ↦ ((2 : ℝ)⁻¹) ^ (n + 1)
  have hlam_pos (n : ℕ) : 0 < lam n := by positivity
  have hsum_abs : Summable fun n : ℕ ↦ |lam n| :=
    ((summable_geometric_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)).mul_left
      (2 : ℝ)⁻¹).congr fun n ↦ by rw [abs_of_pos (hlam_pos n)]; dsimp only [lam]; ring
  have h_bdd : Memℓp lam ∞ := memℓp_infty_of_summable_abs hsum_abs
  let C := hilbertBasisDiagCLM b lam
  have hpos : C.IsPositive := isPositive_hilbertBasisDiagCLM b fun n ↦ (hlam_pos n).le
  have htc : C ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge
      ℓ^2(ℕ, ℝ) ℓ^2(ℕ, ℝ)).finiteSubmodule := hilbertBasisDiagCLM_mem_traceClass b hsum_abs
  have hker : LinearMap.ker (C : ℓ^2(ℕ, ℝ) →ₗ[ℝ] ℓ^2(ℕ, ℝ)) = ⊥ :=
    (ker_hilbertBasisDiagCLM_eq_bot_iff b h_bdd).2 fun n ↦ (hlam_pos n).ne'
  have hcov : centeredCovarianceOperator (hilbertGaussian 0 C) = C :=
    centeredCovarianceOperator_hilbertGaussian 0 hpos htc
  refine ⟨C, hpos, htc, hker,
    IsGaussian.support_eq_univ_of_ker_centeredCovarianceOperator_eq_bot (by rwa [hcov]), ?_⟩
  have heig (n : ℕ) : centeredCovarianceOperator (hilbertGaussian 0 C) (b n) = lam n • b n := by
    rw [hcov]; exact hilbertBasisDiagCLM_apply_basis b h_bdd n
  have hnull := IsGaussian.measure_summable_inv_mul_inner_sq_eq_zero
    (integral_id_hilbertGaussian 0 C) b.orthonormal hlam_pos heig
  refine hnull.symm ▸ congrArg (hilbertGaussian 0 C) (Set.ext fun x ↦ summable_congr fun n ↦ ?_)
  have hcoord : ⟪x, b n⟫_ℝ = x n := by rw [real_inner_comm, ← b.repr_apply_apply]; rfl
  rw [hcoord]; dsimp only [lam]; rw [inv_pow, inv_inv]

/-- **Degenerate negative witness.** On any nontrivial normed space `H`, the degenerate Gaussian
Dirac measure `Measure.dirac (0 : H)` (`centeredCovarianceOperator = 0`, `ker = ⊤ ≠ ⊥`) does not
have full topological support (`(Measure.dirac (0 : H)).support ≠ Set.univ`). -/
theorem support_dirac_zero_ne_univ {H : Type*} [NormedAddCommGroup H] [Nontrivial H]
    [MeasurableSpace H] [BorelSpace H] :
    (Measure.dirac (0 : H)).support ≠ Set.univ := by
  rw [Measure.support_dirac, closure_singleton]
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  exact fun huniv ↦ hx (Set.mem_singleton_iff.1 (huniv ▸ Set.mem_univ x))

end Witnesses

end ProbabilityTheory
