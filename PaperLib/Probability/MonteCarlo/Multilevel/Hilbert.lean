module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Probability.Moments.Variance
public import PaperLib.Probability.MonteCarlo.Multilevel.Basic

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Hilbert-Space Multi-Level Monte Carlo Moments, Telescoping, and Variance Decomposition

This module develops bias, mean squared error (MSE), variance, orthogonality and independence
additivity, and Multi-Level Monte Carlo (MLMC) telescoping and MSE decomposition for random
variables taking values in a general real Hilbert space $H$, following Bierig and Chernov (2015)
and the consistent-space Hilbert MLMC framework:

1. **Hilbert-space estimator moments and bias--variance decomposition**:
   `ProbabilityTheory.hilbertBias`, `ProbabilityTheory.hilbertMSE`, and
   `ProbabilityTheory.hilbertVariance`, with nonnegativity, scaling, shift invariance, the
   second-moment identity `ProbabilityTheory.hilbertVariance_eq_integral_norm_sq_sub`,
   `ProbabilityTheory.hilbertMSE_eq_hilbertVariance_add_norm_sq_bias`, and
   `ProbabilityTheory.hilbertMSE_integral_eq_hilbertVariance`.
2. **Continuous linear operators and isometry invariance**:
   `ProbabilityTheory.hilbertBias_comp_continuousLinearMap`,
   `ProbabilityTheory.hilbertVariance_continuousLinearMap_comp_le`,
   `ProbabilityTheory.hilbertMSE_continuousLinearMap_comp_le`,
   `ProbabilityTheory.hilbertBias_isometry_comp`,
   `ProbabilityTheory.hilbertVariance_isometry_comp`, and
   `ProbabilityTheory.hilbertMSE_isometry_comp`.
3. **Orthogonality and independence additivity**:
   bilinear expansions (`ProbabilityTheory.hilbertVariance_add_eq`,
   `ProbabilityTheory.hilbertVariance_sum_eq_sum_sum`), orthogonal additivity
   (`ProbabilityTheory.hilbertVariance_add_of_integral_inner_eq_zero`,
   `ProbabilityTheory.hilbertVariance_sum_of_integral_inner_eq_zero`), independence factorization
   (`ProbabilityTheory.integral_inner_eq_inner_integral_of_indepFun`,
   `ProbabilityTheory.integral_inner_sub_mean_eq_zero_of_indepFun`), and Bienaymé additivity
   (`ProbabilityTheory.hilbertVariance_add_of_indepFun`,
   `ProbabilityTheory.hilbertVariance_sum_of_pairwise_indepFun`).
4. **Hilbert-space MLMC estimators, telescoping, and MSE decomposition**:
   `ProbabilityTheory.hilbertMLMCLevelDiff`, `ProbabilityTheory.hilbertMLMCEstimator`, and
   `ProbabilityTheory.hilbertRandomMLMCEstimator`, pointwise and Bochner telescoping, $L^p(\mu)$
   closure, unbiasedness, level-wise variance decomposition
   (`ProbabilityTheory.hilbertVariance_hilbertRandomMLMCEstimator_eq`), and MLMC MSE decomposition
   (`ProbabilityTheory.hilbertMSE_hilbertRandomMLMCEstimator_eq`).
5. **Scalar bridges and Euclidean witnesses**:
   identifications at $H = \mathbb{R}$ (`ProbabilityTheory.hilbertBias_real_eq_estimatorBias`,
   `ProbabilityTheory.hilbertMSE_real_eq_meanSquaredError`,
   `ProbabilityTheory.hilbertVariance_real_eq_variance`,
   `ProbabilityTheory.hilbertMLMCLevelDiff_real_eq_mlmcLevelDiff`,
   `ProbabilityTheory.hilbertRandomMLMCEstimator_real_eq_randomMLMCEstimator`), and concrete
   non-degenerate Rademacher product witnesses on `EuclideanSpace ℝ (Fin 2)`
   (`ProbabilityTheory.hilbert_variance_decomposition_witness`,
   `ProbabilityTheory.hilbert_mlmc_two_level_witness`).

## Main declarations

- `ProbabilityTheory.hilbertBias`, `ProbabilityTheory.hilbertMSE`,
  `ProbabilityTheory.hilbertVariance`, `ProbabilityTheory.hilbertMLMCLevelDiff`,
  `ProbabilityTheory.hilbertMLMCEstimator`, `ProbabilityTheory.hilbertRandomMLMCEstimator`
- `ProbabilityTheory.hilbertVariance_eq_integral_norm_sq_sub`,
  `ProbabilityTheory.hilbertMSE_eq_hilbertVariance_add_norm_sq_bias`,
  `ProbabilityTheory.hilbertMSE_integral_eq_hilbertVariance`
- `ProbabilityTheory.hilbertBias_comp_continuousLinearMap`,
  `ProbabilityTheory.hilbertVariance_isometry_comp`
- `ProbabilityTheory.integral_inner_eq_inner_integral_of_indepFun`,
  `ProbabilityTheory.integral_inner_sub_mean_eq_zero_of_indepFun`,
  `ProbabilityTheory.hilbertVariance_add_of_integral_inner_eq_zero`,
  `ProbabilityTheory.hilbertVariance_add_of_indepFun`,
  `ProbabilityTheory.hilbertVariance_sum_of_pairwise_indepFun`
- `ProbabilityTheory.sum_hilbertMLMCLevelDiff_eq`,
  `ProbabilityTheory.integral_sum_hilbertMLMCLevelDiff_eq`,
  `ProbabilityTheory.integral_hilbertRandomMLMCEstimator_eq`,
  `ProbabilityTheory.hilbertVariance_hilbertRandomMLMCEstimator_eq`,
  `ProbabilityTheory.hilbertMSE_hilbertRandomMLMCEstimator_eq`
- `ProbabilityTheory.hilbertVariance_real_eq_variance`,
  `ProbabilityTheory.hilbertMSE_real_eq_meanSquaredError`
- `ProbabilityTheory.hilbert_variance_decomposition_witness`,
  `ProbabilityTheory.hilbert_mlmc_two_level_witness`

## References

* Jérémy Briant, Paul Mycek, Mayeul Destouches, Olivier Goux, Serge Gratton, et al., *A filtered
  multilevel Monte Carlo method for estimating the expectation of cell-centered discretized
  random fields*, arXiv:2311.06069 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

section HilbertEstimatorMoments

open Finset MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

section MSEBasic

variable {H : Type*} [NormedAddCommGroup H]

/-- The normwise mean squared error
$\mathrm{MSE}(Y, q; \mu) = \int_\Omega \|Y(\omega) - q\|_H^2\,\mathrm{d}\mu(\omega)$ of an
$H$-valued estimator $Y : \Omega \to H$ with respect to $q \in H$ under $\mu$. -/
noncomputable def hilbertMSE (Y : Ω → H) (q : H) (μ : Measure Ω) : ℝ :=
  ∫ ω, ‖Y ω - q‖ ^ 2 ∂μ

/-- Definitional expansion of `ProbabilityTheory.hilbertMSE`. -/
lemma hilbertMSE_def (Y : Ω → H) (q : H) (μ : Measure Ω) :
    hilbertMSE Y q μ = ∫ ω, ‖Y ω - q‖ ^ 2 ∂μ := rfl

/-- Definitional evaluation formula for `ProbabilityTheory.hilbertMSE`. -/
@[simp, grind =]
lemma hilbertMSE_apply (Y : Ω → H) (q : H) (μ : Measure Ω) :
    hilbertMSE Y q μ = ∫ ω, ‖Y ω - q‖ ^ 2 ∂μ := rfl

/-- Nonnegativity of `ProbabilityTheory.hilbertMSE`. -/
theorem hilbertMSE_nonneg (Y : Ω → H) (q : H) (μ : Measure Ω) :
    0 ≤ hilbertMSE Y q μ :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Almost-everywhere equality preserves `ProbabilityTheory.hilbertMSE`. -/
lemma hilbertMSE_congr_ae {X Y : Ω → H} (h : X =ᵐ[μ] Y) (q : H) :
    hilbertMSE X q μ = hilbertMSE Y q μ := by
  rw [hilbertMSE_apply, hilbertMSE_apply]
  refine integral_congr_ae ?_
  filter_upwards [h] with ω hω
  rw [hω]

end MSEBasic

section NormedMoments

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- The bias $\mathrm{Bias}(Y, q; \mu) = (\int_\Omega Y\,\mathrm{d}\mu) - q \in H$ of an
$H$-valued estimator $Y : \Omega \to H$ with respect to $q \in H$ under $\mu$. -/
noncomputable def hilbertBias (Y : Ω → H) (q : H) (μ : Measure Ω) : H :=
  (∫ ω, Y ω ∂μ) - q

/-- Definitional expansion of `ProbabilityTheory.hilbertBias`. -/
lemma hilbertBias_def (Y : Ω → H) (q : H) (μ : Measure Ω) :
    hilbertBias Y q μ = (∫ ω, Y ω ∂μ) - q := rfl

/-- Definitional evaluation formula for `ProbabilityTheory.hilbertBias`. -/
@[simp, grind =]
lemma hilbertBias_apply (Y : Ω → H) (q : H) (μ : Measure Ω) :
    hilbertBias Y q μ = (∫ ω, Y ω ∂μ) - q := rfl

/-- The Hilbert-space total variance
$\mathcal{V}(Y; \mu) = \int_\Omega \|Y(\omega) - \int Y\,\mathrm{d}\mu\|_H^2\,\mathrm{d}\mu$
of an $H$-valued random variable $Y : \Omega \to H$ under $\mu$. -/
noncomputable def hilbertVariance (Y : Ω → H) (μ : Measure Ω) : ℝ :=
  ∫ ω, ‖Y ω - ∫ ω', Y ω' ∂μ‖ ^ 2 ∂μ

/-- Definitional expansion of `ProbabilityTheory.hilbertVariance`. -/
lemma hilbertVariance_def (Y : Ω → H) (μ : Measure Ω) :
    hilbertVariance Y μ = ∫ ω, ‖Y ω - ∫ ω', Y ω' ∂μ‖ ^ 2 ∂μ := rfl

/-- Definitional evaluation formula for `ProbabilityTheory.hilbertVariance`. -/
@[simp, grind =]
lemma hilbertVariance_apply (Y : Ω → H) (μ : Measure Ω) :
    hilbertVariance Y μ = ∫ ω, ‖Y ω - ∫ ω', Y ω' ∂μ‖ ^ 2 ∂μ := rfl

/-- When the target parameter is $\int_\Omega Q\,\mathrm{d}\mu$, the Hilbert bias of an
integrable estimator $Y$ equals $\int_\Omega (Y - Q)\,\mathrm{d}\mu$. -/
lemma hilbertBias_eq_integral_sub {Y Q : Ω → H} (hY : Integrable Y μ) (hQ : Integrable Q μ) :
    hilbertBias Y (∫ ω, Q ω ∂μ) μ = ∫ ω, (Y ω - Q ω) ∂μ := by
  rw [hilbertBias_apply, ← integral_sub hY hQ]

/-- Almost-everywhere equality preserves `ProbabilityTheory.hilbertBias`. -/
lemma hilbertBias_congr_ae {X Y : Ω → H} (h : X =ᵐ[μ] Y) (q : H) :
    hilbertBias X q μ = hilbertBias Y q μ := by
  rw [hilbertBias_apply, hilbertBias_apply, integral_congr_ae h]

/-- Homogeneous scaling of `ProbabilityTheory.hilbertBias` by $c \in \mathbb{R}$. -/
lemma hilbertBias_smul (c : ℝ) (Y : Ω → H) (q : H) (μ : Measure Ω) :
    hilbertBias (fun ω ↦ c • Y ω) (c • q) μ = c • hilbertBias Y q μ := by
  rw [hilbertBias_apply, hilbertBias_apply, integral_smul, smul_sub]

/-- Quadratic scaling of `ProbabilityTheory.hilbertMSE` under $Y \mapsto c \bullet Y$. -/
lemma hilbertMSE_smul (c : ℝ) (Y : Ω → H) (q : H) (μ : Measure Ω) :
    hilbertMSE (fun ω ↦ c • Y ω) (c • q) μ = c ^ 2 * hilbertMSE Y q μ := by
  rw [hilbertMSE_apply, hilbertMSE_apply]
  simp_rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, integral_const_mul]

/-- The Hilbert MSE of $Y$ about its own Bochner expectation $\int_\Omega Y\,\mathrm{d}\mu$
coincides with `ProbabilityTheory.hilbertVariance`. -/
theorem hilbertMSE_integral_eq_hilbertVariance (Y : Ω → H) (μ : Measure Ω) :
    hilbertMSE Y (∫ ω, Y ω ∂μ) μ = hilbertVariance Y μ := rfl

/-- Unbiasedness specialization: if $\int_\Omega Y\,\mathrm{d}\mu = q$, then
$\mathrm{MSE}(Y, q; \mu) = \mathcal{V}(Y; \mu)$. -/
theorem hilbertMSE_eq_hilbertVariance_of_integral_eq {Y : Ω → H} {q : H}
    (hq : ∫ ω, Y ω ∂μ = q) :
    hilbertMSE Y q μ = hilbertVariance Y μ := by
  rw [← hq, hilbertMSE_integral_eq_hilbertVariance]

/-- Unbiasedness specialization: if $\mathrm{Bias}(Y, q; \mu) = 0$, then
$\mathrm{MSE}(Y, q; \mu) = \mathcal{V}(Y; \mu)$. -/
theorem hilbertMSE_eq_hilbertVariance_of_hilbertBias_eq_zero {Y : Ω → H} {q : H}
    (hb : hilbertBias Y q μ = 0) :
    hilbertMSE Y q μ = hilbertVariance Y μ :=
  hilbertMSE_eq_hilbertVariance_of_integral_eq (sub_eq_zero.mp (hilbertBias_apply Y q μ ▸ hb))

/-- Nonnegativity of `ProbabilityTheory.hilbertVariance`. -/
theorem hilbertVariance_nonneg (Y : Ω → H) (μ : Measure Ω) :
    0 ≤ hilbertVariance Y μ :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Almost-everywhere equality preserves `ProbabilityTheory.hilbertVariance`. -/
lemma hilbertVariance_congr_ae {X Y : Ω → H} (h : X =ᵐ[μ] Y) :
    hilbertVariance X μ = hilbertVariance Y μ := by
  rw [hilbertVariance_apply, hilbertVariance_apply, integral_congr_ae h]
  refine integral_congr_ae ?_
  filter_upwards [h] with ω hω
  rw [hω]

/-- Vanishing of `ProbabilityTheory.hilbertVariance` for the zero random variable. -/
lemma hilbertVariance_zero (μ : Measure Ω) :
    hilbertVariance (fun _ : Ω ↦ (0 : H)) μ = 0 := by
  simp [hilbertVariance_apply]

/-- Quadratic scaling of `ProbabilityTheory.hilbertVariance` under $Y \mapsto c \bullet Y$:
$\mathcal{V}(c \bullet Y; \mu) = c^2 \mathcal{V}(Y; \mu)$. -/
theorem hilbertVariance_smul (c : ℝ) (Y : Ω → H) (μ : Measure Ω) :
    hilbertVariance (fun ω ↦ c • Y ω) μ = c ^ 2 * hilbertVariance Y μ := by
  rw [hilbertVariance_apply, hilbertVariance_apply]
  simp_rw [integral_smul, ← smul_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    integral_const_mul]

/-- Sign-flip invariance of `ProbabilityTheory.hilbertVariance`. -/
lemma hilbertVariance_neg (Y : Ω → H) (μ : Measure Ω) :
    hilbertVariance (fun ω ↦ -Y ω) μ = hilbertVariance Y μ := by
  have h := hilbertVariance_smul (-1 : ℝ) Y μ
  simpa only [neg_one_smul, neg_sq, one_pow, one_mul] using h

/-- On a finite measure space, any `AEStronglyMeasurable` variable outside $L^2(\mu)$ has
totalized Bochner `hilbertVariance` equal to $0$. -/
lemma hilbertVariance_of_not_memLp [IsFiniteMeasure μ] {Y : Ω → H}
    (hY : AEStronglyMeasurable Y μ) (hnot : ¬ MemLp Y 2 μ) :
    hilbertVariance Y μ = 0 := by
  rw [hilbertVariance_apply, integral_undef]
  intro hint
  have hsub_mem : MemLp (fun ω ↦ Y ω - ∫ ω', Y ω' ∂μ) 2 μ :=
    (memLp_two_iff_integrable_sq_norm (hY.sub aestronglyMeasurable_const)).2 hint
  have hY_mem : MemLp Y 2 μ := by
    have heq : Y = fun ω ↦ (Y ω - ∫ ω', Y ω' ∂μ) + ∫ ω', Y ω' ∂μ := by ext ω; abel
    rw [heq]
    exact hsub_mem.add (memLp_const _)
  exact hnot hY_mem

/-- On a finite measure space, nonzero `hilbertVariance` implies $L^2(\mu)$ membership for
`AEStronglyMeasurable` variables. -/
lemma memLp_two_of_hilbertVariance_ne_zero [IsFiniteMeasure μ] {Y : Ω → H}
    (hY : AEStronglyMeasurable Y μ) (hne : hilbertVariance Y μ ≠ 0) :
    MemLp Y 2 μ := by
  by_contra hnot
  exact hne (hilbertVariance_of_not_memLp hY hnot)

section ProbabilityShiftNormalization

variable [CompleteSpace H] [IsProbabilityMeasure μ]

/-- On a probability space, a deterministic constant has zero `hilbertBias` relative to itself. -/
lemma hilbertBias_const (q : H) : hilbertBias (fun _ : Ω ↦ q) q μ = 0 := by
  simp [hilbertBias_apply, integral_const, probReal_univ]

/-- Translation of an integrable estimator shifts `hilbertBias` by the shift vector on a
probability space. -/
lemma hilbertBias_add_const {Y : Ω → H} (hY : Integrable Y μ) (c q : H) :
    hilbertBias (fun ω ↦ Y ω + c) q μ = hilbertBias Y q μ + c := by
  rw [hilbertBias_apply, hilbertBias_apply, integral_add hY (integrable_const c),
    integral_const, probReal_univ, one_smul]
  abel

/-- Vanishing of `ProbabilityTheory.hilbertVariance` for deterministic constants on a probability
space. -/
theorem hilbertVariance_const (c : H) :
    hilbertVariance (fun _ : Ω ↦ c) μ = 0 := by
  simp [hilbertVariance_apply, integral_const, probReal_univ]

/-- Right-shift invariance of `ProbabilityTheory.hilbertVariance` for
`AEStronglyMeasurable` $H$-valued variables on a probability space. -/
theorem hilbertVariance_add_const {Y : Ω → H} (hY : AEStronglyMeasurable Y μ) (c : H) :
    hilbertVariance (fun ω ↦ Y ω + c) μ = hilbertVariance Y μ := by
  by_cases hY_Lp : MemLp Y 2 μ
  · have hY1 : Integrable Y μ := hY_Lp.integrable one_le_two
    rw [hilbertVariance_apply, hilbertVariance_apply,
      integral_add hY1 (integrable_const c), integral_const, probReal_univ, one_smul]
    congr 1; ext ω
    rw [show Y ω + c - ((∫ ω', Y ω' ∂μ) + c) = Y ω - ∫ ω', Y ω' ∂μ by abel]
  · have hYc_not : ¬ MemLp (fun ω ↦ Y ω + c) 2 μ := by
      intro hmem
      apply hY_Lp
      have heq : Y = (fun ω ↦ Y ω + c) - fun _ ↦ c := by ext ω; simp
      rw [heq]
      exact hmem.sub (memLp_const c)
    rw [hilbertVariance_of_not_memLp (hY.add_const c) hYc_not,
      hilbertVariance_of_not_memLp hY hY_Lp]

/-- Left-shift invariance of `ProbabilityTheory.hilbertVariance` on a probability space. -/
lemma hilbertVariance_const_add {Y : Ω → H} (hY : AEStronglyMeasurable Y μ) (c : H) :
    hilbertVariance (fun ω ↦ c + Y ω) μ = hilbertVariance Y μ := by
  simp_rw [add_comm c, hilbertVariance_add_const hY c]

/-- Subtraction-by-constant invariance of `ProbabilityTheory.hilbertVariance` on a probability
space. -/
theorem hilbertVariance_sub_const {Y : Ω → H} (hY : AEStronglyMeasurable Y μ) (c : H) :
    hilbertVariance (fun ω ↦ Y ω - c) μ = hilbertVariance Y μ := by
  simp_rw [sub_eq_add_neg, hilbertVariance_add_const hY (-c)]

/-- Constant-minus-variable invariance of `ProbabilityTheory.hilbertVariance` on a probability
space. -/
lemma hilbertVariance_const_sub {Y : Ω → H} (hY : AEStronglyMeasurable Y μ) (c : H) :
    hilbertVariance (fun ω ↦ c - Y ω) μ = hilbertVariance Y μ := by
  have hneg : AEStronglyMeasurable (fun ω ↦ -Y ω) μ := hY.neg
  rw [show (fun ω ↦ c - Y ω) = (fun ω ↦ c + (-Y ω)) by ext ω; rw [sub_eq_add_neg],
    hilbertVariance_const_add hneg c, hilbertVariance_neg]

end ProbabilityShiftNormalization

end NormedMoments

section HilbertBiasVarianceDecomposition

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [IsProbabilityMeasure μ]

/-- Second-moment Hilbert variance identity on a probability space: for $Y \in L^2(\mu; H)$,
$\mathcal{V}(Y; \mu) = \int_\Omega \|Y\|_H^2\,\mathrm{d}\mu -
\|\int_\Omega Y\,\mathrm{d}\mu\|_H^2$. -/
theorem hilbertVariance_eq_integral_norm_sq_sub {Y : Ω → H} (hY : MemLp Y 2 μ) :
    hilbertVariance Y μ = (∫ ω, ‖Y ω‖ ^ 2 ∂μ) - ‖∫ ω, Y ω ∂μ‖ ^ 2 := by
  set m : H := ∫ ω', Y ω' ∂μ
  have hY1 : Integrable Y μ := hY.integrable one_le_two
  have hY_sq : Integrable (fun ω ↦ ‖Y ω‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hY.aestronglyMeasurable).mp hY
  have hY_inner : Integrable (fun ω ↦ 2 * ⟪Y ω, m⟫) μ := (hY1.inner_const m).const_mul 2
  have h_sub : Integrable (fun ω ↦ ‖Y ω‖ ^ 2 - 2 * ⟪Y ω, m⟫) μ := hY_sq.sub hY_inner
  have hpt : (fun ω ↦ ‖Y ω - m‖ ^ 2) =
      fun ω ↦ (‖Y ω‖ ^ 2 - 2 * ⟪Y ω, m⟫) + ‖m‖ ^ 2 := by
    ext ω; rw [norm_sub_sq_real]
  have hmean_inner : ∫ ω, ⟪Y ω, m⟫ ∂μ = ‖m‖ ^ 2 := by
    rw [integral_inner_left hY1 m, real_inner_self_eq_norm_sq]
  rw [hilbertVariance_apply, hpt, integral_add h_sub (integrable_const _),
    integral_sub hY_sq hY_inner, integral_const_mul, hmean_inner,
    integral_const, probReal_univ, smul_eq_mul, one_mul]
  ring

/-- Bias--variance decomposition of normwise MSE in a real Hilbert space: on a probability space,
for $Y \in L^2(\mu; H)$ and $q \in H$,
$\mathrm{MSE}(Y, q; \mu) = \mathcal{V}(Y; \mu) + \|\mathrm{Bias}(Y, q; \mu)\|_H^2$. -/
theorem hilbertMSE_eq_hilbertVariance_add_norm_sq_bias {Y : Ω → H} (hY : MemLp Y 2 μ)
    (q : H) :
    hilbertMSE Y q μ = hilbertVariance Y μ + ‖hilbertBias Y q μ‖ ^ 2 := by
  set m : H := ∫ ω', Y ω' ∂μ
  let Yc : Ω → H := fun ω ↦ Y ω - m
  have hYc : MemLp Yc 2 μ := hY.sub (memLp_const m)
  have hYc1 : Integrable Yc μ := hYc.integrable one_le_two
  have hYc_sq : Integrable (fun ω ↦ ‖Yc ω‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hYc.aestronglyMeasurable).mp hYc
  have h_cross : Integrable (fun ω ↦ 2 * ⟪Yc ω, m - q⟫) μ :=
    (hYc1.inner_const (m - q)).const_mul 2
  have h_sum : Integrable (fun ω ↦ ‖Yc ω‖ ^ 2 + 2 * ⟪Yc ω, m - q⟫) μ := hYc_sq.add h_cross
  have h_mean_Yc : ∫ ω, Yc ω ∂μ = 0 := by
    rw [integral_sub (hY.integrable one_le_two) (integrable_const m),
      integral_const, probReal_univ, one_smul, sub_self]
  have h_cross_zero : ∫ ω, ⟪Yc ω, m - q⟫ ∂μ = 0 := by
    rw [integral_inner_left hYc1 (m - q), h_mean_Yc, inner_zero_left]
  have hpt : (fun ω ↦ ‖Y ω - q‖ ^ 2) =
      fun ω ↦ (‖Yc ω‖ ^ 2 + 2 * ⟪Yc ω, m - q⟫) + ‖m - q‖ ^ 2 := by
    ext ω
    have hsplit : Y ω - q = Yc ω + (m - q) := by simp only [Yc]; abel
    rw [hsplit, norm_add_sq_real]
  rw [hilbertMSE_apply, hilbertVariance_apply, hilbertBias_apply, hpt,
    integral_add h_sum (integrable_const _), integral_add hYc_sq h_cross, integral_const_mul,
    h_cross_zero, integral_const, probReal_univ, smul_eq_mul, one_mul]
  simp only [Yc, mul_zero, add_zero, m]

/-- Bias--variance decomposition of Hilbert MSE relative to $\int_\Omega Q\,\mathrm{d}\mu$ on a
probability space. -/
theorem hilbertMSE_eq_hilbertVariance_add_norm_sq_integral_sub {Y Q : Ω → H}
    (hY : MemLp Y 2 μ) (hQ : Integrable Q μ) :
    hilbertMSE Y (∫ ω, Q ω ∂μ) μ =
      hilbertVariance Y μ + ‖∫ ω, (Y ω - Q ω) ∂μ‖ ^ 2 := by
  rw [hilbertMSE_eq_hilbertVariance_add_norm_sq_bias hY (∫ ω, Q ω ∂μ),
    hilbertBias_eq_integral_sub (hY.integrable one_le_two) hQ]

end HilbertBiasVarianceDecomposition

end ProbabilityTheory

end HilbertEstimatorMoments

section HilbertLinearOperators

open MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

section BoundedOperatorPullout

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
variable {H' : Type*} [NormedAddCommGroup H'] [NormedSpace ℝ H'] [CompleteSpace H']

/-- Continuous linear operator pullout for `ProbabilityTheory.hilbertBias`: for an integrable
$H$-valued estimator $Y$ and $T : H \to_L H'$,
$\mathrm{Bias}(T \circ Y, T(q); \mu) = T(\mathrm{Bias}(Y, q; \mu))$. -/
theorem hilbertBias_comp_continuousLinearMap (T : H →L[ℝ] H') {Y : Ω → H}
    (hY : Integrable Y μ) (q : H) :
    hilbertBias (T ∘ Y) (T q) μ = T (hilbertBias Y q μ) := by
  rw [hilbertBias_apply, hilbertBias_apply, Function.comp_def, T.integral_comp_comm hY, map_sub]

/-- Continuous linear operator variance bound on a finite measure space: for $Y \in L^2(\mu; H)$
and $T : H \to_L H'$, $\mathcal{V}(T \circ Y; \mu) \le \|T\|^2 \mathcal{V}(Y; \mu)$. -/
theorem hilbertVariance_continuousLinearMap_comp_le [IsFiniteMeasure μ] (T : H →L[ℝ] H')
    {Y : Ω → H} (hY : MemLp Y 2 μ) :
    hilbertVariance (T ∘ Y) μ ≤ ‖T‖ ^ 2 * hilbertVariance Y μ := by
  have hY1 : Integrable Y μ := hY.integrable one_le_two
  have hYc : MemLp (fun ω ↦ Y ω - ∫ ω', Y ω' ∂μ) 2 μ := hY.sub (memLp_const _)
  have hYc_sq : Integrable (fun ω ↦ ‖Y ω - ∫ ω', Y ω' ∂μ‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hYc.aestronglyMeasurable).mp hYc
  have hTYc : MemLp (fun ω ↦ T (Y ω - ∫ ω', Y ω' ∂μ)) 2 μ := T.comp_memLp' hYc
  have hTYc_sq : Integrable (fun ω ↦ ‖T (Y ω - ∫ ω', Y ω' ∂μ)‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hTYc.aestronglyMeasurable).mp hTYc
  rw [hilbertVariance_apply, hilbertVariance_apply, ← integral_const_mul]
  simp_rw [Function.comp_def, T.integral_comp_comm hY1, ← map_sub]
  refine integral_mono hTYc_sq (hYc_sq.const_mul (‖T‖ ^ 2)) fun ω ↦ ?_
  calc ‖T (Y ω - ∫ ω', Y ω' ∂μ)‖ ^ 2
      ≤ (‖T‖ * ‖Y ω - ∫ ω', Y ω' ∂μ‖) ^ 2 := by gcongr; exact T.le_opNorm _
    _ = ‖T‖ ^ 2 * ‖Y ω - ∫ ω', Y ω' ∂μ‖ ^ 2 := mul_pow _ _ 2

/-- Isometric invariance of `ProbabilityTheory.hilbertBias`: for any norm-preserving continuous
linear map $T : H \to_L H'$ ($\|T(x)\|_{H'} = \|x\|_H$),
$\mathrm{Bias}(T \circ Y, T(q); \mu) = T(\mathrm{Bias}(Y, q; \mu))$ holds unconditionally. -/
theorem hilbertBias_isometry_comp (T : H →L[ℝ] H') (hT : ∀ x : H, ‖T x‖ = ‖x‖)
    (Y : Ω → H) (q : H) (μ : Measure Ω) :
    hilbertBias (T ∘ Y) (T q) μ = T (hilbertBias Y q μ) := by
  let L : H →ₗᵢ[ℝ] H' := { toLinearMap := T.toLinearMap, norm_map' := hT }
  have hcomm : ∫ ω, T (Y ω) ∂μ = T (∫ ω, Y ω ∂μ) := L.integral_comp_comm Y
  rw [hilbertBias_apply, hilbertBias_apply, Function.comp_def, hcomm, map_sub]

/-- Isometric invariance of `ProbabilityTheory.hilbertVariance`: for any norm-preserving
continuous linear map $T : H \to_L H'$ ($\|T(x)\|_{H'} = \|x\|_H$),
$\mathcal{V}(T \circ Y; \mu) = \mathcal{V}(Y; \mu)$. -/
theorem hilbertVariance_isometry_comp (T : H →L[ℝ] H') (hT : ∀ x : H, ‖T x‖ = ‖x‖)
    (Y : Ω → H) (μ : Measure Ω) :
    hilbertVariance (T ∘ Y) μ = hilbertVariance Y μ := by
  let L : H →ₗᵢ[ℝ] H' := { toLinearMap := T.toLinearMap, norm_map' := hT }
  have hcomm : ∫ ω, T (Y ω) ∂μ = T (∫ ω, Y ω ∂μ) := L.integral_comp_comm Y
  rw [hilbertVariance_apply, hilbertVariance_apply]
  simp_rw [Function.comp_def, hcomm, ← map_sub, hT]

end BoundedOperatorPullout

section MSEOperatorBounds

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
variable {H' : Type*} [NormedAddCommGroup H'] [NormedSpace ℝ H']

/-- Continuous linear operator MSE bound: for $T : H \to_L H'$ and $Y \in L^2(\mu; H)$ on a
finite measure space,
$\mathrm{MSE}(T \circ Y, T(q); \mu) \le \|T\|^2\,\mathrm{MSE}(Y, q; \mu)$. -/
theorem hilbertMSE_continuousLinearMap_comp_le [IsFiniteMeasure μ] (T : H →L[ℝ] H')
    {Y : Ω → H} (hY : MemLp Y 2 μ) (q : H) :
    hilbertMSE (T ∘ Y) (T q) μ ≤ ‖T‖ ^ 2 * hilbertMSE Y q μ := by
  have hYq : MemLp (fun ω ↦ Y ω - q) 2 μ := hY.sub (memLp_const q)
  have hYq_sq : Integrable (fun ω ↦ ‖Y ω - q‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hYq.aestronglyMeasurable).mp hYq
  have hTYq : MemLp (fun ω ↦ T (Y ω - q)) 2 μ := T.comp_memLp' hYq
  have hTYq_sq : Integrable (fun ω ↦ ‖T (Y ω - q)‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hTYq.aestronglyMeasurable).mp hTYq
  rw [hilbertMSE_apply, hilbertMSE_apply, ← integral_const_mul]
  simp_rw [Function.comp_def, ← map_sub]
  refine integral_mono hTYq_sq (hYq_sq.const_mul (‖T‖ ^ 2)) fun ω ↦ ?_
  calc ‖T (Y ω - q)‖ ^ 2
      ≤ (‖T‖ * ‖Y ω - q‖) ^ 2 := by gcongr; exact T.le_opNorm _
    _ = ‖T‖ ^ 2 * ‖Y ω - q‖ ^ 2 := mul_pow _ _ 2

/-- Isometric invariance of `ProbabilityTheory.hilbertMSE`: for any norm-preserving continuous
linear map $T : H \to_L H'$ ($\|T(x)\|_{H'} = \|x\|_H$),
$\mathrm{MSE}(T \circ Y, T(q); \mu) = \mathrm{MSE}(Y, q; \mu)$. -/
theorem hilbertMSE_isometry_comp (T : H →L[ℝ] H') (hT : ∀ x : H, ‖T x‖ = ‖x‖)
    (Y : Ω → H) (q : H) (μ : Measure Ω) :
    hilbertMSE (T ∘ Y) (T q) μ = hilbertMSE Y q μ := by
  rw [hilbertMSE_apply, hilbertMSE_apply]
  simp_rw [Function.comp_def, ← map_sub, hT]

end MSEOperatorBounds

end ProbabilityTheory

end HilbertLinearOperators

section HilbertOrthogonalityAndIndependence

open Finset MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Bilinear expansion of `ProbabilityTheory.hilbertVariance` for two $L^2(\mu; H)$ variables on
a probability space:
$\mathcal{V}(X + Y; \mu) = \mathcal{V}(X; \mu) + 2\int_\Omega \langle X - \mathbb{E}[X],
Y - \mathbb{E}[Y]\rangle_H\,\mathrm{d}\mu + \mathcal{V}(Y; \mu)$. -/
theorem hilbertVariance_add_eq [IsProbabilityMeasure μ] {X Y : Ω → H}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    hilbertVariance (X + Y) μ =
      hilbertVariance X μ +
        2 * ∫ ω, ⟪X ω - ∫ ω', X ω' ∂μ, Y ω - ∫ ω', Y ω' ∂μ⟫ ∂μ +
        hilbertVariance Y μ := by
  set mX : H := ∫ ω', X ω' ∂μ
  set mY : H := ∫ ω', Y ω' ∂μ
  let Xc : Ω → H := fun ω ↦ X ω - mX
  let Yc : Ω → H := fun ω ↦ Y ω - mY
  have hXc : MemLp Xc 2 μ := hX.sub (memLp_const mX)
  have hYc : MemLp Yc 2 μ := hY.sub (memLp_const mY)
  have hXc_sq : Integrable (fun ω ↦ ‖Xc ω‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hXc.aestronglyMeasurable).mp hXc
  have hYc_sq : Integrable (fun ω ↦ ‖Yc ω‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hYc.aestronglyMeasurable).mp hYc
  have h_cross : Integrable (fun ω ↦ 2 * ⟪Xc ω, Yc ω⟫) μ :=
    (hXc.integrable_inner hYc).const_mul 2
  have h_sum : Integrable (fun ω ↦ ‖Xc ω‖ ^ 2 + 2 * ⟪Xc ω, Yc ω⟫) μ := hXc_sq.add h_cross
  have hm : ∫ ω', (X + Y) ω' ∂μ = mX + mY :=
    integral_add (hX.integrable one_le_two) (hY.integrable one_le_two)
  have hpt : (fun ω ↦ ‖(X + Y) ω - ∫ ω', (X + Y) ω' ∂μ‖ ^ 2) =
      fun ω ↦ (‖Xc ω‖ ^ 2 + 2 * ⟪Xc ω, Yc ω⟫) + ‖Yc ω‖ ^ 2 := by
    ext ω
    have hsplit : (X + Y) ω - ∫ ω', (X + Y) ω' ∂μ = Xc ω + Yc ω := by
      rw [hm, Pi.add_apply]; simp only [Xc, Yc]; abel
    rw [hsplit, norm_add_sq_real]
  rw [hilbertVariance_apply, hpt, integral_add h_sum hYc_sq,
    integral_add hXc_sq h_cross, integral_const_mul]
  rfl

/-- Orthogonal additivity of `ProbabilityTheory.hilbertVariance` for two $L^2(\mu; H)$ random
variables with vanishing centered cross-inner-product on a probability space. -/
theorem hilbertVariance_add_of_integral_inner_eq_zero [IsProbabilityMeasure μ] {X Y : Ω → H}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (hXY : ∫ ω, ⟪X ω - ∫ ω', X ω' ∂μ, Y ω - ∫ ω', Y ω' ∂μ⟫ ∂μ = 0) :
    hilbertVariance (X + Y) μ = hilbertVariance X μ + hilbertVariance Y μ := by
  rw [hilbertVariance_add_eq hX hY, hXY, mul_zero, add_zero]

/-- Double-sum bilinear expansion of `ProbabilityTheory.hilbertVariance` for a finite sum of
$L^2(\mu; H)$ random variables on a probability space. -/
theorem hilbertVariance_sum_eq_sum_sum [IsProbabilityMeasure μ] {ι : Type*} {s : Finset ι}
    {X : ι → Ω → H} (hX : ∀ i ∈ s, MemLp (X i) 2 μ) :
    hilbertVariance (∑ i ∈ s, X i) μ =
      ∑ i ∈ s, ∑ j ∈ s,
        ∫ ω, ⟪X i ω - ∫ ω', X i ω' ∂μ, X j ω - ∫ ω', X j ω' ∂μ⟫ ∂μ := by
  let m : ι → H := fun i ↦ ∫ ω', X i ω' ∂μ
  let Xc : ι → Ω → H := fun i ω ↦ X i ω - m i
  have hXc : ∀ i ∈ s, MemLp (Xc i) 2 μ := fun i hi ↦ (hX i hi).sub (memLp_const (m i))
  have hint_sum : ∫ ω', (∑ i ∈ s, X i) ω' ∂μ = ∑ i ∈ s, m i := by
    simp only [Finset.sum_apply]
    exact integral_finsetSum s fun i hi ↦ (hX i hi).integrable one_le_two
  have hint_inner : ∀ i ∈ s, ∀ j ∈ s, Integrable (fun ω ↦ ⟪Xc i ω, Xc j ω⟫) μ :=
    fun i hi j hj ↦ (hXc i hi).integrable_inner (hXc j hj)
  have hpt : (fun ω ↦ ‖(∑ i ∈ s, X i) ω - ∫ ω', (∑ i ∈ s, X i) ω' ∂μ‖ ^ 2) =
      fun ω ↦ ∑ i ∈ s, ∑ j ∈ s, ⟪Xc i ω, Xc j ω⟫ := by
    ext ω
    have hdiff : (∑ i ∈ s, X i) ω - ∫ ω', (∑ i ∈ s, X i) ω' ∂μ = ∑ i ∈ s, Xc i ω := by
      rw [hint_sum, Finset.sum_apply, ← Finset.sum_sub_distrib]
    rw [hdiff, ← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
  rw [hilbertVariance_apply, hpt,
    integral_finsetSum s fun i hi ↦ integrable_finsetSum s fun j hj ↦ hint_inner i hi j hj]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  exact integral_finsetSum s fun j hj ↦ hint_inner i hi j hj

/-- Pairwise centered-orthogonal additivity of `ProbabilityTheory.hilbertVariance` for finite
sums of $L^2(\mu; H)$ random variables on a probability space. -/
theorem hilbertVariance_sum_of_integral_inner_eq_zero [IsProbabilityMeasure μ] {ι : Type*}
    {s : Finset ι} {X : ι → Ω → H} (hX : ∀ i ∈ s, MemLp (X i) 2 μ)
    (hpair : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      ∫ ω, ⟪X i ω - ∫ ω', X i ω' ∂μ, X j ω - ∫ ω', X j ω' ∂μ⟫ ∂μ = 0) :
    hilbertVariance (∑ i ∈ s, X i) μ = ∑ i ∈ s, hilbertVariance (X i) μ := by
  rw [hilbertVariance_sum_eq_sum_sum hX]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.sum_eq_single_of_mem i hi fun j hj hij ↦ hpair i hi j hj hij.symm,
    hilbertVariance_apply]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ real_inner_self_eq_norm_sq _)

section BorelIndependence

variable [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]

/-- Factorization of the expected inner product of two independent integrable $H$-valued random
variables: $\int_\Omega \langle X, Y \rangle_H\,\mathrm{d}\mu =
\langle \int_\Omega X\,\mathrm{d}\mu, \int_\Omega Y\,\mathrm{d}\mu \rangle_H$. -/
theorem integral_inner_eq_inner_integral_of_indepFun {X Y : Ω → H}
    (hXY : IndepFun X Y μ) (hX : Integrable X μ) (hY : Integrable Y μ) :
    ∫ ω, ⟪X ω, Y ω⟫ ∂μ = ⟪∫ ω, X ω ∂μ, ∫ ω, Y ω ∂μ⟫ :=
  hXY.integral_bilin hX hY (innerSL ℝ)

/-- Vanishing of the centered cross-inner-product expectation for independent $L^2(\mu; H)$
random variables: $\int_\Omega \langle X - \int X, Y - \int Y \rangle_H\,\mathrm{d}\mu = 0$. -/
theorem integral_inner_sub_mean_eq_zero_of_indepFun {X Y : Ω → H}
    (hXY : IndepFun X Y μ) (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    ∫ ω, ⟪X ω - ∫ ω', X ω' ∂μ, Y ω - ∫ ω', Y ω' ∂μ⟫ ∂μ = 0 := by
  by_cases hX0 : ∀ᵐ ω ∂μ, X ω = 0
  · have hmX : ∫ ω', X ω' ∂μ = 0 := by rw [integral_congr_ae hX0, integral_zero]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hX0] with ω hω
    simp [hω, hmX]
  · have _hprob : IsProbabilityMeasure μ :=
      MemLp.isProbabilityMeasure_of_indepFun X Y (p := 2) (by norm_num) ENNReal.ofNat_ne_top
        hX hX0 hXY
    set mX : H := ∫ ω', X ω' ∂μ
    set mY : H := ∫ ω', Y ω' ∂μ
    have hXc_indep : IndepFun (fun ω ↦ X ω - mX) (fun ω ↦ Y ω - mY) μ :=
      hXY.comp (continuous_sub_right mX).measurable (continuous_sub_right mY).measurable
    have hXc1 : Integrable (fun ω ↦ X ω - mX) μ :=
      (hX.integrable one_le_two).sub (integrable_const mX)
    have hYc1 : Integrable (fun ω ↦ Y ω - mY) μ :=
      (hY.integrable one_le_two).sub (integrable_const mY)
    rw [integral_inner_eq_inner_integral_of_indepFun hXc_indep hXc1 hYc1]
    have hmeanX : ∫ ω, (X ω - mX) ∂μ = 0 := by
      rw [integral_sub (hX.integrable one_le_two) (integrable_const mX),
        integral_const, probReal_univ, one_smul, sub_self]
    rw [hmeanX, inner_zero_left]

/-- Bienaymé additivity of `ProbabilityTheory.hilbertVariance` for two independent
$L^2(\mu; H)$ random variables: $\mathcal{V}(X + Y; \mu) = \mathcal{V}(X; \mu) +
\mathcal{V}(Y; \mu)$. -/
theorem hilbertVariance_add_of_indepFun {X Y : Ω → H}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) (hXY : IndepFun X Y μ) :
    hilbertVariance (X + Y) μ = hilbertVariance X μ + hilbertVariance Y μ := by
  by_cases hX0 : ∀ᵐ ω ∂μ, X ω = 0
  · have hadd : X + Y =ᵐ[μ] Y := by filter_upwards [hX0] with ω hω; simp [hω]
    rw [hilbertVariance_congr_ae hadd, hilbertVariance_congr_ae hX0, hilbertVariance_zero,
      zero_add]
  · have _hprob : IsProbabilityMeasure μ :=
      MemLp.isProbabilityMeasure_of_indepFun X Y (p := 2) (by norm_num) ENNReal.ofNat_ne_top
        hX hX0 hXY
    exact hilbertVariance_add_of_integral_inner_eq_zero hX hY
      (integral_inner_sub_mean_eq_zero_of_indepFun hXY hX hY)

/-- Bienaymé additivity of `ProbabilityTheory.hilbertVariance` for a finite sum of pairwise
independent $L^2(\mu; H)$ random variables. -/
theorem hilbertVariance_sum_of_pairwise_indepFun {ι : Type*} {s : Finset ι} {X : ι → Ω → H}
    (hs : ∀ i ∈ s, MemLp (X i) 2 μ)
    (h : Set.Pairwise ↑s fun i j ↦ IndepFun (X i) (X j) μ) :
    hilbertVariance (∑ i ∈ s, X i) μ = ∑ i ∈ s, hilbertVariance (X i) μ := by
  by_cases h0 : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω = 0
  · have hsum_ae : (∑ i ∈ s, X i) =ᵐ[μ] fun _ ↦ (0 : H) := by
      have hae : ∀ i : s, ∀ᵐ ω ∂μ, X i.val ω = 0 := fun i ↦ h0 i.val i.property
      filter_upwards [ae_all_iff.2 hae] with ω hω
      simp only [Finset.sum_apply]
      exact Finset.sum_eq_zero fun i hi ↦ hω ⟨i, hi⟩
    rw [hilbertVariance_congr_ae hsum_ae, hilbertVariance_zero]
    symm
    exact Finset.sum_eq_zero fun i hi ↦ by
      rw [hilbertVariance_congr_ae (h0 i hi), hilbertVariance_zero]
  · obtain ⟨j, hj⟩ := not_forall.mp h0
    obtain ⟨hj1, hj2⟩ := not_imp.mp hj
    obtain rfl | hs_nt := s.eq_singleton_or_nontrivial hj1
    · simp
    obtain ⟨k, hk1, hk2⟩ := hs_nt.exists_ne j
    have _hprob : IsProbabilityMeasure μ :=
      MemLp.isProbabilityMeasure_of_indepFun (X j) (X k) (p := 2) (by norm_num)
        ENNReal.ofNat_ne_top (hs j hj1) hj2 (h hj1 hk1 hk2.symm)
    exact hilbertVariance_sum_of_integral_inner_eq_zero hs fun i hi l hl hil ↦
      integral_inner_sub_mean_eq_zero_of_indepFun (h hi hl hil) (hs i hi) (hs l hl)

end BorelIndependence

end ProbabilityTheory

end HilbertOrthogonalityAndIndependence

section HilbertDeterministicMLMC

open Finset

namespace ProbabilityTheory

variable {Ω : Type*}

section LevelDiff

variable {H : Type*} [AddCommGroup H]

/-- The level-$\ell$ Hilbert-space correction $\Delta_\ell \widehat{Q}$ of a hierarchy of
approximations $\{\widehat{Q}_\ell\}_{\ell \in \mathbb{N}}$:
$\Delta_0 \widehat{Q}(\omega) = \widehat{Q}_0(\omega)$ and
$\Delta_\ell \widehat{Q}(\omega) = \widehat{Q}_\ell(\omega) - \widehat{Q}_{\ell-1}(\omega)$
for $\ell \ge 1$. -/
def hilbertMLMCLevelDiff (qHat : ℕ → Ω → H) (ℓ : ℕ) (ω : Ω) : H :=
  if ℓ = 0 then qHat 0 ω else qHat ℓ ω - qHat (ℓ - 1) ω

/-- Definitional expansion of `ProbabilityTheory.hilbertMLMCLevelDiff`. -/
lemma hilbertMLMCLevelDiff_def (qHat : ℕ → Ω → H) (ℓ : ℕ) (ω : Ω) :
    hilbertMLMCLevelDiff qHat ℓ ω =
      if ℓ = 0 then qHat 0 ω else qHat ℓ ω - qHat (ℓ - 1) ω := rfl

/-- At base level $\ell = 0$, `ProbabilityTheory.hilbertMLMCLevelDiff` equals
$\widehat{Q}_0(\omega)$. -/
@[simp, grind =]
lemma hilbertMLMCLevelDiff_zero (qHat : ℕ → Ω → H) (ω : Ω) :
    hilbertMLMCLevelDiff qHat 0 ω = qHat 0 ω := rfl

/-- At successor level $\ell + 1$, `ProbabilityTheory.hilbertMLMCLevelDiff` equals
$\widehat{Q}_{\ell + 1}(\omega) - \widehat{Q}_\ell(\omega)$. -/
@[simp, grind =]
lemma hilbertMLMCLevelDiff_succ (qHat : ℕ → Ω → H) (ℓ : ℕ) (ω : Ω) :
    hilbertMLMCLevelDiff qHat (ℓ + 1) ω = qHat (ℓ + 1) ω - qHat ℓ ω := rfl

/-- For any positive level $\ell > 0$,
$\Delta_\ell \widehat{Q}(\omega) = \widehat{Q}_\ell(\omega) - \widehat{Q}_{\ell-1}(\omega)$. -/
lemma hilbertMLMCLevelDiff_of_pos (qHat : ℕ → Ω → H) {ℓ : ℕ} (hℓ : 0 < ℓ) (ω : Ω) :
    hilbertMLMCLevelDiff qHat ℓ ω = qHat ℓ ω - qHat (ℓ - 1) ω := by
  simp [hilbertMLMCLevelDiff_def, hℓ.ne']

/-- Pointwise Hilbert multi-level telescoping: for $L \ge 1$,
$\sum_{\ell=0}^{L-1} \Delta_\ell \widehat{Q}(\omega) = \widehat{Q}_{L-1}(\omega)$. -/
theorem sum_hilbertMLMCLevelDiff_eq (qHat : ℕ → Ω → H) {L : ℕ} (hL : 1 ≤ L) (ω : Ω) :
    ∑ ℓ ∈ range L, hilbertMLMCLevelDiff qHat ℓ ω = qHat (L - 1) ω := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L ≠ 0)
  induction k with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih (by omega)]; simp

/-- Inclusive $0\text{--}L$ pointwise Hilbert multi-level telescoping:
$\sum_{\ell=0}^L \Delta_\ell \widehat{Q}(\omega) = \widehat{Q}_L(\omega)$. -/
theorem sum_hilbertMLMCLevelDiff_succ_eq (qHat : ℕ → Ω → H) (L : ℕ) (ω : Ω) :
    ∑ ℓ ∈ range (L + 1), hilbertMLMCLevelDiff qHat ℓ ω = qHat L ω :=
  sum_hilbertMLMCLevelDiff_eq qHat (Nat.succ_pos L) ω

/-- Split form of pointwise Hilbert multi-level telescoping separating level $0$ from
$1 \le \ell < L$. -/
theorem sum_hilbertMLMCLevelDiff_eq_add_sum_Ico (qHat : ℕ → Ω → H) {L : ℕ} (hL : 1 ≤ L)
    (ω : Ω) :
    ∑ ℓ ∈ range L, hilbertMLMCLevelDiff qHat ℓ ω =
      qHat 0 ω + ∑ ℓ ∈ Ico 1 L, (qHat ℓ ω - qHat (ℓ - 1) ω) := by
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega : 0 < L)]
  simp only [hilbertMLMCLevelDiff_zero, add_right_inj]
  refine sum_congr rfl fun ℓ hℓ ↦ ?_
  rw [mem_Ico] at hℓ
  exact hilbertMLMCLevelDiff_of_pos qHat (by omega) ω

end LevelDiff

section Estimators

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- The deterministic $0\text{--}L$ inclusive Hilbert-space MLMC estimator
$\sum_{\ell=0}^L N_\ell^{-1} \sum_{n=0}^{N_\ell - 1} Y_{\ell, n}$. -/
noncomputable def hilbertMLMCEstimator (L : ℕ) (N : ℕ → ℕ) (Y : ℕ → ℕ → H) : H :=
  ∑ ℓ ∈ range (L + 1), (N ℓ : ℝ)⁻¹ • ∑ n ∈ range (N ℓ), Y ℓ n

/-- Definitional expansion of `ProbabilityTheory.hilbertMLMCEstimator`. -/
lemma hilbertMLMCEstimator_def (L : ℕ) (N : ℕ → ℕ) (Y : ℕ → ℕ → H) :
    hilbertMLMCEstimator L N Y =
      ∑ ℓ ∈ range (L + 1), (N ℓ : ℝ)⁻¹ • ∑ n ∈ range (N ℓ), Y ℓ n := rfl

/-- Definitional evaluation formula for `ProbabilityTheory.hilbertMLMCEstimator`. -/
@[simp, grind =]
lemma hilbertMLMCEstimator_apply (L : ℕ) (N : ℕ → ℕ) (Y : ℕ → ℕ → H) :
    hilbertMLMCEstimator L N Y =
      ∑ ℓ ∈ range (L + 1), (N ℓ : ℝ)⁻¹ • ∑ n ∈ range (N ℓ), Y ℓ n := rfl

/-- Evaluation of `ProbabilityTheory.hilbertMLMCEstimator` at $L = 0$. -/
lemma hilbertMLMCEstimator_zero (N : ℕ → ℕ) (Y : ℕ → ℕ → H) :
    hilbertMLMCEstimator 0 N Y = (N 0 : ℝ)⁻¹ • ∑ n ∈ range (N 0), Y 0 n := by
  simp [hilbertMLMCEstimator_apply]

/-- Recursive step relation for `ProbabilityTheory.hilbertMLMCEstimator` at $L + 1$. -/
lemma hilbertMLMCEstimator_succ (L : ℕ) (N : ℕ → ℕ) (Y : ℕ → ℕ → H) :
    hilbertMLMCEstimator (L + 1) N Y =
      hilbertMLMCEstimator L N Y +
        (N (L + 1) : ℝ)⁻¹ • ∑ n ∈ range (N (L + 1)), Y (L + 1) n := by
  simp [hilbertMLMCEstimator_apply, sum_range_succ]

/-- Split form of `ProbabilityTheory.hilbertMLMCEstimator` separating level $0$ from
$1 \le \ell \le L$. -/
lemma hilbertMLMCEstimator_eq_split (L : ℕ) (N : ℕ → ℕ) (Y : ℕ → ℕ → H) :
    hilbertMLMCEstimator L N Y =
      (N 0 : ℝ)⁻¹ • ∑ n ∈ range (N 0), Y 0 n +
        ∑ ℓ ∈ Ico 1 (L + 1), (N ℓ : ℝ)⁻¹ • ∑ n ∈ range (N ℓ), Y ℓ n := by
  rw [hilbertMLMCEstimator_apply, range_eq_Ico, sum_eq_sum_Ico_succ_bot (Nat.succ_pos L)]

/-- The random $L$-level Hilbert-space MLMC estimator
$\widehat{\mu}^{\mathrm{ML}}_{L, N}(Y)(\omega) =
\sum_{\ell=0}^{L-1} N_\ell^{-1} \bullet \sum_{n=0}^{N_\ell - 1} Y_{\ell, n}(\omega)$. -/
noncomputable def hilbertRandomMLMCEstimator (L : ℕ) (N : ℕ → ℕ) (Y : ℕ → ℕ → Ω → H)
    (ω : Ω) : H :=
  ∑ ℓ ∈ range L, (N ℓ : ℝ)⁻¹ • ∑ n ∈ range (N ℓ), Y ℓ n ω

/-- Definitional expansion of `ProbabilityTheory.hilbertRandomMLMCEstimator`. -/
lemma hilbertRandomMLMCEstimator_def (L : ℕ) (N : ℕ → ℕ) (Y : ℕ → ℕ → Ω → H) (ω : Ω) :
    hilbertRandomMLMCEstimator L N Y ω =
      ∑ ℓ ∈ range L, (N ℓ : ℝ)⁻¹ • ∑ n ∈ range (N ℓ), Y ℓ n ω := rfl

/-- Definitional evaluation formula for `ProbabilityTheory.hilbertRandomMLMCEstimator`. -/
@[simp, grind =]
lemma hilbertRandomMLMCEstimator_apply (L : ℕ) (N : ℕ → ℕ) (Y : ℕ → ℕ → Ω → H) (ω : Ω) :
    hilbertRandomMLMCEstimator L N Y ω =
      ∑ ℓ ∈ range L, (N ℓ : ℝ)⁻¹ • ∑ n ∈ range (N ℓ), Y ℓ n ω := rfl

/-- Bridge between `L + 1`-level `ProbabilityTheory.hilbertRandomMLMCEstimator` and the
$0\text{--}L$ inclusive deterministic estimator `ProbabilityTheory.hilbertMLMCEstimator`. -/
theorem hilbertRandomMLMCEstimator_succ_eq_hilbertMLMCEstimator (L : ℕ) (N : ℕ → ℕ)
    (Y : ℕ → ℕ → Ω → H) (ω : Ω) :
    hilbertRandomMLMCEstimator (L + 1) N Y ω =
      hilbertMLMCEstimator L N (fun ℓ n ↦ Y ℓ n ω) := rfl

/-- Single-sum representation of `ProbabilityTheory.hilbertRandomMLMCEstimator` over the
dependent sigma finset $\Sigma_{\ell < L} \{0, \dots, N_\ell - 1\}$. -/
theorem hilbertRandomMLMCEstimator_eq_sum_sigma (L : ℕ) (N : ℕ → ℕ)
    (Y : ℕ → ℕ → Ω → H) :
    hilbertRandomMLMCEstimator L N Y =
      ∑ p ∈ (range L).sigma (fun ℓ ↦ range (N ℓ)), ((N p.1 : ℝ)⁻¹ • Y p.1 p.2) := by
  ext ω
  simp only [hilbertRandomMLMCEstimator_apply, sum_sigma, Finset.sum_apply, Pi.smul_apply,
    smul_sum]

/-- Split form of the $0\text{--}L$ inclusive `ProbabilityTheory.hilbertRandomMLMCEstimator`
separating level $0$ from $1 \le \ell \le L$. -/
theorem hilbertRandomMLMCEstimator_succ_eq_split (L : ℕ) (N : ℕ → ℕ)
    (Y : ℕ → ℕ → Ω → H) (ω : Ω) :
    hilbertRandomMLMCEstimator (L + 1) N Y ω =
      (N 0 : ℝ)⁻¹ • ∑ n ∈ range (N 0), Y 0 n ω +
        ∑ ℓ ∈ Ico 1 (L + 1), (N ℓ : ℝ)⁻¹ • ∑ n ∈ range (N ℓ), Y ℓ n ω :=
  hilbertMLMCEstimator_eq_split L N (fun ℓ n ↦ Y ℓ n ω)

end Estimators

/-- Commutativity of `ProbabilityTheory.hilbertRandomMLMCEstimator` with any continuous linear
operator $T : H \to_L H'$. -/
theorem hilbertRandomMLMCEstimator_continuousLinearMap_comp
    {H H' : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup H'] [NormedSpace ℝ H']
    (T : H →L[ℝ] H') (L : ℕ) (N : ℕ → ℕ) (Y : ℕ → ℕ → Ω → H) (ω : Ω) :
    T (hilbertRandomMLMCEstimator L N Y ω) =
      hilbertRandomMLMCEstimator L N (fun ℓ n ω' ↦ T (Y ℓ n ω')) ω := by
  simp only [hilbertRandomMLMCEstimator_apply, map_sum, map_smul]

end ProbabilityTheory

end HilbertDeterministicMLMC

section HilbertMeasureTheoreticMLMC

open Finset MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

section LevelDiffIntegrability

variable {H : Type*} [NormedAddCommGroup H]

/-- Bochner integrability of Hilbert level corrections $\Delta_\ell \widehat{Q}$ for
$0 \le \ell < L$. -/
lemma integrable_hilbertMLMCLevelDiff {qHat : ℕ → Ω → H} {L ℓ : ℕ}
    (hint : ∀ k < L, Integrable (qHat k) μ) (hℓ : ℓ < L) :
    Integrable (hilbertMLMCLevelDiff qHat ℓ) μ := by
  rcases eq_or_ne ℓ 0 with rfl | hℓ0
  · exact hint 0 hℓ
  · have heq : hilbertMLMCLevelDiff qHat ℓ = fun ω ↦ qHat ℓ ω - qHat (ℓ - 1) ω := by
      ext ω; exact hilbertMLMCLevelDiff_of_pos qHat (Nat.pos_of_ne_zero hℓ0) ω
    rw [heq]
    exact (hint ℓ hℓ).sub (hint (ℓ - 1) (by omega))

/-- $L^p(\mu)$ closure of Hilbert level corrections $\Delta_\ell \widehat{Q}$ for
$0 \le \ell < L$. -/
lemma memLp_hilbertMLMCLevelDiff {qHat : ℕ → Ω → H} {L ℓ : ℕ} {p : ℝ≥0∞}
    (hmem : ∀ k < L, MemLp (qHat k) p μ) (hℓ : ℓ < L) :
    MemLp (hilbertMLMCLevelDiff qHat ℓ) p μ := by
  rcases eq_or_ne ℓ 0 with rfl | hℓ0
  · exact hmem 0 hℓ
  · have heq : hilbertMLMCLevelDiff qHat ℓ = fun ω ↦ qHat ℓ ω - qHat (ℓ - 1) ω := by
      ext ω; exact hilbertMLMCLevelDiff_of_pos qHat (Nat.pos_of_ne_zero hℓ0) ω
    rw [heq]
    exact (hmem ℓ hℓ).sub (hmem (ℓ - 1) (by omega))

end LevelDiffIntegrability

section IntegrabilityAndExpectation

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Bochner expectation telescoping identity in $H$: for $L \ge 1$ and $\mu$-integrable level
approximations $\widehat{Q}_0, \dots, \widehat{Q}_{L-1}$,
$\int_\Omega \widehat{Q}_{L-1}\,\mathrm{d}\mu =
\sum_{\ell=0}^{L-1} \int_\Omega \Delta_\ell \widehat{Q}\,\mathrm{d}\mu$. -/
theorem integral_sum_hilbertMLMCLevelDiff_eq {qHat : ℕ → Ω → H} {L : ℕ} (hL : 1 ≤ L)
    (hint : ∀ ℓ < L, Integrable (qHat ℓ) μ) :
    ∫ ω, qHat (L - 1) ω ∂μ = ∑ ℓ ∈ range L, ∫ ω, hilbertMLMCLevelDiff qHat ℓ ω ∂μ := by
  have hpt : (fun ω ↦ qHat (L - 1) ω) =
      fun ω ↦ ∑ ℓ ∈ range L, hilbertMLMCLevelDiff qHat ℓ ω := by
    ext ω; exact (sum_hilbertMLMCLevelDiff_eq qHat hL ω).symm
  rw [hpt, integral_finsetSum]
  intro ℓ hℓ
  exact integrable_hilbertMLMCLevelDiff hint (mem_range.mp hℓ)

/-- Inclusive $0\text{--}L$ Bochner expectation telescoping identity in $H$:
$\int_\Omega \widehat{Q}_L\,\mathrm{d}\mu =
\sum_{\ell=0}^L \int_\Omega \Delta_\ell \widehat{Q}\,\mathrm{d}\mu$. -/
theorem integral_sum_hilbertMLMCLevelDiff_succ_eq {qHat : ℕ → Ω → H} {L : ℕ}
    (hint : ∀ ℓ ≤ L, Integrable (qHat ℓ) μ) :
    ∫ ω, qHat L ω ∂μ = ∑ ℓ ∈ range (L + 1), ∫ ω, hilbertMLMCLevelDiff qHat ℓ ω ∂μ :=
  integral_sum_hilbertMLMCLevelDiff_eq (Nat.succ_pos L) fun ℓ hℓ ↦
    hint ℓ (Nat.lt_succ_iff.mp hℓ)

/-- Bochner integrability of `ProbabilityTheory.hilbertRandomMLMCEstimator` when all level
samples are integrable. -/
lemma integrable_hilbertRandomMLMCEstimator {L : ℕ} {N : ℕ → ℕ} {Y : ℕ → ℕ → Ω → H}
    (hint : ∀ ℓ < L, ∀ n < N ℓ, Integrable (Y ℓ n) μ) :
    Integrable (hilbertRandomMLMCEstimator L N Y) μ := by
  rw [hilbertRandomMLMCEstimator_eq_sum_sigma]
  refine integrable_finsetSum' _ fun p hp ↦ ?_
  rw [mem_sigma, mem_range, mem_range] at hp
  exact (hint p.1 hp.1 p.2 hp.2).smul _

/-- $L^p(\mu)$ closure of `ProbabilityTheory.hilbertRandomMLMCEstimator` for
$p \in [0, \infty]$. -/
lemma memLp_hilbertRandomMLMCEstimator {L : ℕ} {N : ℕ → ℕ} {Y : ℕ → ℕ → Ω → H} {p : ℝ≥0∞}
    (hmem : ∀ ℓ < L, ∀ n < N ℓ, MemLp (Y ℓ n) p μ) :
    MemLp (hilbertRandomMLMCEstimator L N Y) p μ := by
  rw [hilbertRandomMLMCEstimator_eq_sum_sigma]
  refine memLp_finsetSum' _ fun q hq ↦ ?_
  rw [mem_sigma, mem_range, mem_range] at hq
  exact (hmem q.1 hq.1 q.2 hq.2).const_smul _

/-- Expectation of `ProbabilityTheory.hilbertRandomMLMCEstimator`: when $L \ge 1$, $N_\ell \ge 1$,
and $\int_\Omega Y_{\ell, n}\,\mathrm{d}\mu = \int_\Omega \Delta_\ell \widehat{Q}\,\mathrm{d}\mu$,
$\int_\Omega \widehat{\mu}^{\mathrm{ML}}_{L, N}(Y)\,\mathrm{d}\mu =
\int_\Omega \widehat{Q}_{L-1}\,\mathrm{d}\mu$. -/
theorem integral_hilbertRandomMLMCEstimator_eq {L : ℕ} {N : ℕ → ℕ} {Y : ℕ → ℕ → Ω → H}
    {qHat : ℕ → Ω → H} (hL : 1 ≤ L) (hN : ∀ ℓ < L, 0 < N ℓ)
    (hintQ : ∀ ℓ < L, Integrable (qHat ℓ) μ)
    (hintY : ∀ ℓ < L, ∀ n < N ℓ, Integrable (Y ℓ n) μ)
    (hmean : ∀ ℓ < L, ∀ n < N ℓ,
      ∫ ω, Y ℓ n ω ∂μ = ∫ ω, hilbertMLMCLevelDiff qHat ℓ ω ∂μ) :
    ∫ ω, hilbertRandomMLMCEstimator L N Y ω ∂μ = ∫ ω, qHat (L - 1) ω ∂μ := by
  simp only [hilbertRandomMLMCEstimator_apply]
  rw [integral_finsetSum, integral_sum_hilbertMLMCLevelDiff_eq hL hintQ]
  · refine sum_congr rfl fun ℓ hℓ ↦ ?_
    rw [mem_range] at hℓ
    have hNℓ : (N ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hN ℓ hℓ).ne'
    rw [integral_smul, integral_finsetSum]
    · have hinner : ∑ n ∈ range (N ℓ), ∫ ω, Y ℓ n ω ∂μ =
          ∑ _n ∈ range (N ℓ), ∫ ω, hilbertMLMCLevelDiff qHat ℓ ω ∂μ :=
        sum_congr rfl fun n hn ↦ hmean ℓ hℓ n (mem_range.mp hn)
      rw [hinner, sum_const, card_range, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
        inv_mul_cancel₀ hNℓ, one_smul]
    · intro n hn; exact hintY ℓ hℓ n (mem_range.mp hn)
  · intro ℓ hℓ
    rw [mem_range] at hℓ
    exact (integrable_finsetSum _ fun n hn ↦ hintY ℓ hℓ n (mem_range.mp hn)).smul _

/-- Inclusive $0\text{--}L$ unbiasedness of `ProbabilityTheory.hilbertRandomMLMCEstimator`:
$\int_\Omega \widehat{\mu}^{\mathrm{ML}}_{L+1, N}(Y)\,\mathrm{d}\mu =
\int_\Omega \widehat{Q}_L\,\mathrm{d}\mu$. -/
theorem integral_hilbertRandomMLMCEstimator_succ_eq {L : ℕ} {N : ℕ → ℕ}
    {Y : ℕ → ℕ → Ω → H} {qHat : ℕ → Ω → H} (hN : ∀ ℓ ≤ L, 0 < N ℓ)
    (hintQ : ∀ ℓ ≤ L, Integrable (qHat ℓ) μ)
    (hintY : ∀ ℓ ≤ L, ∀ n < N ℓ, Integrable (Y ℓ n) μ)
    (hmean : ∀ ℓ ≤ L, ∀ n < N ℓ,
      ∫ ω, Y ℓ n ω ∂μ = ∫ ω, hilbertMLMCLevelDiff qHat ℓ ω ∂μ) :
    ∫ ω, hilbertRandomMLMCEstimator (L + 1) N Y ω ∂μ = ∫ ω, qHat L ω ∂μ :=
  integral_hilbertRandomMLMCEstimator_eq (Nat.succ_pos L)
    (fun ℓ hℓ ↦ hN ℓ (Nat.lt_succ_iff.mp hℓ))
    (fun ℓ hℓ ↦ hintQ ℓ (Nat.lt_succ_iff.mp hℓ))
    (fun ℓ hℓ ↦ hintY ℓ (Nat.lt_succ_iff.mp hℓ))
    (fun ℓ hℓ ↦ hmean ℓ (Nat.lt_succ_iff.mp hℓ))

end IntegrabilityAndExpectation

section HilbertMLMCVarianceAndMSE

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [MeasurableSpace H] [BorelSpace H]

/-- Level-wise variance decomposition of `ProbabilityTheory.hilbertRandomMLMCEstimator` under
pairwise independent $L^2(\mu; H)$ level samples with Hilbert variances $V_\ell$ and positive
sample counts $N_\ell \ge 1$:
$\mathcal{V}(\widehat{\mu}^{\mathrm{ML}}_{L, N}(Y); \mu) = \sum_{\ell=0}^{L-1} V_\ell / N_\ell$. -/
theorem hilbertVariance_hilbertRandomMLMCEstimator_eq {L : ℕ} {N : ℕ → ℕ}
    {Y : ℕ → ℕ → Ω → H} {V : ℕ → ℝ} (hN : ∀ ℓ < L, 0 < N ℓ)
    (hmem : ∀ ℓ < L, ∀ n < N ℓ, MemLp (Y ℓ n) 2 μ)
    (hindep : (↑((range L).sigma (fun ℓ ↦ range (N ℓ))) : Set (Σ _ : ℕ, ℕ)).Pairwise
      (fun p q ↦ IndepFun (Y p.1 p.2) (Y q.1 q.2) μ))
    (hvar : ∀ ℓ < L, ∀ n < N ℓ, hilbertVariance (Y ℓ n) μ = V ℓ) :
    hilbertVariance (hilbertRandomMLMCEstimator L N Y) μ = ∑ ℓ ∈ range L, V ℓ / (N ℓ : ℝ) := by
  rw [hilbertRandomMLMCEstimator_eq_sum_sigma, hilbertVariance_sum_of_pairwise_indepFun]
  · rw [sum_sigma]
    refine sum_congr rfl fun ℓ hℓ ↦ ?_
    rw [mem_range] at hℓ
    have hNℓ : (N ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hN ℓ hℓ).ne'
    have hinner : ∑ n ∈ range (N ℓ), hilbertVariance ((N ℓ : ℝ)⁻¹ • Y ℓ n) μ =
        ∑ _n ∈ range (N ℓ), ((N ℓ : ℝ)⁻¹) ^ 2 * V ℓ := by
      refine sum_congr rfl fun n hn ↦ ?_
      rw [mem_range] at hn
      change hilbertVariance (fun ω ↦ (N ℓ : ℝ)⁻¹ • Y ℓ n ω) μ = _
      rw [hilbertVariance_smul, hvar ℓ hℓ n hn]
    rw [hinner, sum_const, card_range, nsmul_eq_mul]
    field_simp [hNℓ]
  · intro p hp
    rw [mem_sigma, mem_range, mem_range] at hp
    exact (hmem p.1 hp.1 p.2 hp.2).const_smul _
  · intro p hp q hq hpq
    exact (hindep hp hq hpq).comp (continuous_const_smul (N p.1 : ℝ)⁻¹).measurable
      (continuous_const_smul (N q.1 : ℝ)⁻¹).measurable

/-- Inclusive $0\text{--}L$ level-wise variance decomposition of
`ProbabilityTheory.hilbertRandomMLMCEstimator`. -/
theorem hilbertVariance_hilbertRandomMLMCEstimator_succ_eq {L : ℕ} {N : ℕ → ℕ}
    {Y : ℕ → ℕ → Ω → H} {V : ℕ → ℝ} (hN : ∀ ℓ ≤ L, 0 < N ℓ)
    (hmem : ∀ ℓ ≤ L, ∀ n < N ℓ, MemLp (Y ℓ n) 2 μ)
    (hindep : (↑((range (L + 1)).sigma (fun ℓ ↦ range (N ℓ))) : Set (Σ _ : ℕ, ℕ)).Pairwise
      (fun p q ↦ IndepFun (Y p.1 p.2) (Y q.1 q.2) μ))
    (hvar : ∀ ℓ ≤ L, ∀ n < N ℓ, hilbertVariance (Y ℓ n) μ = V ℓ) :
    hilbertVariance (hilbertRandomMLMCEstimator (L + 1) N Y) μ =
      ∑ ℓ ∈ range (L + 1), V ℓ / (N ℓ : ℝ) :=
  hilbertVariance_hilbertRandomMLMCEstimator_eq
    (fun ℓ hℓ ↦ hN ℓ (Nat.lt_succ_iff.mp hℓ))
    (fun ℓ hℓ ↦ hmem ℓ (Nat.lt_succ_iff.mp hℓ))
    hindep
    (fun ℓ hℓ ↦ hvar ℓ (Nat.lt_succ_iff.mp hℓ))

/-- Split $0\text{--}L$ level-wise variance decomposition separating level $0$ from
$1 \le \ell \le L$. -/
theorem hilbertVariance_hilbertRandomMLMCEstimator_succ_eq_split {L : ℕ} {N : ℕ → ℕ}
    {Y : ℕ → ℕ → Ω → H} {V : ℕ → ℝ} (hN : ∀ ℓ ≤ L, 0 < N ℓ)
    (hmem : ∀ ℓ ≤ L, ∀ n < N ℓ, MemLp (Y ℓ n) 2 μ)
    (hindep : (↑((range (L + 1)).sigma (fun ℓ ↦ range (N ℓ))) : Set (Σ _ : ℕ, ℕ)).Pairwise
      (fun p q ↦ IndepFun (Y p.1 p.2) (Y q.1 q.2) μ))
    (hvar : ∀ ℓ ≤ L, ∀ n < N ℓ, hilbertVariance (Y ℓ n) μ = V ℓ) :
    hilbertVariance (hilbertRandomMLMCEstimator (L + 1) N Y) μ =
      V 0 / (N 0 : ℝ) + ∑ ℓ ∈ Ico 1 (L + 1), V ℓ / (N ℓ : ℝ) := by
  rw [hilbertVariance_hilbertRandomMLMCEstimator_succ_eq hN hmem hindep hvar,
    range_eq_Ico, sum_eq_sum_Ico_succ_bot (Nat.succ_pos L)]

/-- Measure-theoretic Hilbert-space MLMC Mean Squared Error decomposition on a probability space:
under pairwise independent $L^2(\mu; H)$ level samples with means
$\int_\Omega \Delta_\ell \widehat{Q}\,\mathrm{d}\mu$ and variances $V_\ell$,
$\mathrm{MSE}(\widehat{\mu}^{\mathrm{ML}}_{L, N}(Y), \int Q\,\mathrm{d}\mu; \mu) =
\sum_{\ell=0}^{L-1} V_\ell / N_\ell + \|\int (\widehat{Q}_{L-1} - Q)\,\mathrm{d}\mu\|_H^2$. -/
theorem hilbertMSE_hilbertRandomMLMCEstimator_eq [IsProbabilityMeasure μ]
    {L : ℕ} {N : ℕ → ℕ} {Y : ℕ → ℕ → Ω → H} {qHat : ℕ → Ω → H} {Q : Ω → H} {V : ℕ → ℝ}
    (hL : 1 ≤ L) (hN : ∀ ℓ < L, 0 < N ℓ)
    (hintQHat : ∀ ℓ < L, Integrable (qHat ℓ) μ) (hintQ : Integrable Q μ)
    (hmem : ∀ ℓ < L, ∀ n < N ℓ, MemLp (Y ℓ n) 2 μ)
    (hindep : (↑((range L).sigma (fun ℓ ↦ range (N ℓ))) : Set (Σ _ : ℕ, ℕ)).Pairwise
      (fun p q ↦ IndepFun (Y p.1 p.2) (Y q.1 q.2) μ))
    (hmean : ∀ ℓ < L, ∀ n < N ℓ,
      ∫ ω, Y ℓ n ω ∂μ = ∫ ω, hilbertMLMCLevelDiff qHat ℓ ω ∂μ)
    (hvar : ∀ ℓ < L, ∀ n < N ℓ, hilbertVariance (Y ℓ n) μ = V ℓ) :
    hilbertMSE (hilbertRandomMLMCEstimator L N Y) (∫ ω, Q ω ∂μ) μ =
      (∑ ℓ ∈ range L, V ℓ / (N ℓ : ℝ)) + ‖∫ ω, (qHat (L - 1) ω - Q ω) ∂μ‖ ^ 2 := by
  have hintY : ∀ ℓ < L, ∀ n < N ℓ, Integrable (Y ℓ n) μ :=
    fun ℓ hℓ n hn ↦ (hmem ℓ hℓ n hn).integrable one_le_two
  rw [hilbertMSE_eq_hilbertVariance_add_norm_sq_bias (memLp_hilbertRandomMLMCEstimator hmem)
      (∫ ω, Q ω ∂μ),
    hilbertVariance_hilbertRandomMLMCEstimator_eq hN hmem hindep hvar,
    hilbertBias_apply, integral_hilbertRandomMLMCEstimator_eq hL hN hintQHat hintY hmean,
    ← hilbertBias_apply, hilbertBias_eq_integral_sub (hintQHat (L - 1) (by omega)) hintQ]

/-- Inclusive $0\text{--}L$ Hilbert-space MLMC Mean Squared Error decomposition on a probability
space. -/
theorem hilbertMSE_hilbertRandomMLMCEstimator_succ_eq [IsProbabilityMeasure μ]
    {L : ℕ} {N : ℕ → ℕ} {Y : ℕ → ℕ → Ω → H} {qHat : ℕ → Ω → H} {Q : Ω → H} {V : ℕ → ℝ}
    (hN : ∀ ℓ ≤ L, 0 < N ℓ)
    (hintQHat : ∀ ℓ ≤ L, Integrable (qHat ℓ) μ) (hintQ : Integrable Q μ)
    (hmem : ∀ ℓ ≤ L, ∀ n < N ℓ, MemLp (Y ℓ n) 2 μ)
    (hindep : (↑((range (L + 1)).sigma (fun ℓ ↦ range (N ℓ))) : Set (Σ _ : ℕ, ℕ)).Pairwise
      (fun p q ↦ IndepFun (Y p.1 p.2) (Y q.1 q.2) μ))
    (hmean : ∀ ℓ ≤ L, ∀ n < N ℓ,
      ∫ ω, Y ℓ n ω ∂μ = ∫ ω, hilbertMLMCLevelDiff qHat ℓ ω ∂μ)
    (hvar : ∀ ℓ ≤ L, ∀ n < N ℓ, hilbertVariance (Y ℓ n) μ = V ℓ) :
    hilbertMSE (hilbertRandomMLMCEstimator (L + 1) N Y) (∫ ω, Q ω ∂μ) μ =
      (∑ ℓ ∈ range (L + 1), V ℓ / (N ℓ : ℝ)) + ‖∫ ω, (qHat L ω - Q ω) ∂μ‖ ^ 2 :=
  hilbertMSE_hilbertRandomMLMCEstimator_eq (Nat.succ_pos L)
    (fun ℓ hℓ ↦ hN ℓ (Nat.lt_succ_iff.mp hℓ))
    (fun ℓ hℓ ↦ hintQHat ℓ (Nat.lt_succ_iff.mp hℓ)) hintQ
    (fun ℓ hℓ ↦ hmem ℓ (Nat.lt_succ_iff.mp hℓ)) hindep
    (fun ℓ hℓ ↦ hmean ℓ (Nat.lt_succ_iff.mp hℓ))
    (fun ℓ hℓ ↦ hvar ℓ (Nat.lt_succ_iff.mp hℓ))

/-- Unbiased specialization of the Hilbert MLMC MSE decomposition with respect to the finest-level
expectation $\int_\Omega \widehat{Q}_{L-1}\,\mathrm{d}\mu$. -/
theorem hilbertMSE_hilbertRandomMLMCEstimator_unbiased [IsProbabilityMeasure μ]
    {L : ℕ} {N : ℕ → ℕ} {Y : ℕ → ℕ → Ω → H} {qHat : ℕ → Ω → H} {V : ℕ → ℝ}
    (hL : 1 ≤ L) (hN : ∀ ℓ < L, 0 < N ℓ)
    (hintQHat : ∀ ℓ < L, Integrable (qHat ℓ) μ)
    (hmem : ∀ ℓ < L, ∀ n < N ℓ, MemLp (Y ℓ n) 2 μ)
    (hindep : (↑((range L).sigma (fun ℓ ↦ range (N ℓ))) : Set (Σ _ : ℕ, ℕ)).Pairwise
      (fun p q ↦ IndepFun (Y p.1 p.2) (Y q.1 q.2) μ))
    (hmean : ∀ ℓ < L, ∀ n < N ℓ,
      ∫ ω, Y ℓ n ω ∂μ = ∫ ω, hilbertMLMCLevelDiff qHat ℓ ω ∂μ)
    (hvar : ∀ ℓ < L, ∀ n < N ℓ, hilbertVariance (Y ℓ n) μ = V ℓ) :
    hilbertMSE (hilbertRandomMLMCEstimator L N Y) (∫ ω, qHat (L - 1) ω ∂μ) μ =
      ∑ ℓ ∈ range L, V ℓ / (N ℓ : ℝ) := by
  rw [hilbertMSE_hilbertRandomMLMCEstimator_eq hL hN hintQHat
    (hintQHat (L - 1) (by omega)) hmem hindep hmean hvar]
  simp

/-- Inclusive $0\text{--}L$ unbiased specialization of the Hilbert MLMC MSE decomposition with
respect to the finest-level expectation $\int_\Omega \widehat{Q}_L\,\mathrm{d}\mu$. -/
theorem hilbertMSE_hilbertRandomMLMCEstimator_succ_unbiased [IsProbabilityMeasure μ]
    {L : ℕ} {N : ℕ → ℕ} {Y : ℕ → ℕ → Ω → H} {qHat : ℕ → Ω → H} {V : ℕ → ℝ}
    (hN : ∀ ℓ ≤ L, 0 < N ℓ)
    (hintQHat : ∀ ℓ ≤ L, Integrable (qHat ℓ) μ)
    (hmem : ∀ ℓ ≤ L, ∀ n < N ℓ, MemLp (Y ℓ n) 2 μ)
    (hindep : (↑((range (L + 1)).sigma (fun ℓ ↦ range (N ℓ))) : Set (Σ _ : ℕ, ℕ)).Pairwise
      (fun p q ↦ IndepFun (Y p.1 p.2) (Y q.1 q.2) μ))
    (hmean : ∀ ℓ ≤ L, ∀ n < N ℓ,
      ∫ ω, Y ℓ n ω ∂μ = ∫ ω, hilbertMLMCLevelDiff qHat ℓ ω ∂μ)
    (hvar : ∀ ℓ ≤ L, ∀ n < N ℓ, hilbertVariance (Y ℓ n) μ = V ℓ) :
    hilbertMSE (hilbertRandomMLMCEstimator (L + 1) N Y) (∫ ω, qHat L ω ∂μ) μ =
      ∑ ℓ ∈ range (L + 1), V ℓ / (N ℓ : ℝ) :=
  hilbertMSE_hilbertRandomMLMCEstimator_unbiased (Nat.succ_pos L)
    (fun ℓ hℓ ↦ hN ℓ (Nat.lt_succ_iff.mp hℓ))
    (fun ℓ hℓ ↦ hintQHat ℓ (Nat.lt_succ_iff.mp hℓ))
    (fun ℓ hℓ ↦ hmem ℓ (Nat.lt_succ_iff.mp hℓ)) hindep
    (fun ℓ hℓ ↦ hmean ℓ (Nat.lt_succ_iff.mp hℓ))
    (fun ℓ hℓ ↦ hvar ℓ (Nat.lt_succ_iff.mp hℓ))

end HilbertMLMCVarianceAndMSE

end ProbabilityTheory

end HilbertMeasureTheoreticMLMC

section RealBridge

open MeasureTheory

namespace ProbabilityTheory

/-- At $H = \mathbb{R}$, `ProbabilityTheory.hilbertMLMCLevelDiff` coincides with
`ProbabilityTheory.mlmcLevelDiff`. -/
theorem hilbertMLMCLevelDiff_real_eq_mlmcLevelDiff {Ω : Type*} (qHat : ℕ → Ω → ℝ) (ℓ : ℕ)
    (ω : Ω) :
    hilbertMLMCLevelDiff qHat ℓ ω = mlmcLevelDiff qHat ℓ ω := rfl

/-- At $H = \mathbb{R}$, `ProbabilityTheory.hilbertRandomMLMCEstimator` coincides with
`ProbabilityTheory.randomMLMCEstimator`. -/
theorem hilbertRandomMLMCEstimator_real_eq_randomMLMCEstimator {Ω : Type*} (L : ℕ) (N : ℕ → ℕ)
    (Y : ℕ → ℕ → Ω → ℝ) (ω : Ω) :
    hilbertRandomMLMCEstimator L N Y ω = randomMLMCEstimator L N Y ω := by
  simp only [hilbertRandomMLMCEstimator_apply, randomMLMCEstimator_apply, smul_eq_mul]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- At $H = \mathbb{R}$, `ProbabilityTheory.hilbertBias` coincides definitionally with
`ProbabilityTheory.estimatorBias`. -/
theorem hilbertBias_real_eq_estimatorBias (Y : Ω → ℝ) (q : ℝ) (μ : Measure Ω) :
    hilbertBias Y q μ = estimatorBias Y q μ := rfl

/-- At $H = \mathbb{R}$, `ProbabilityTheory.hilbertMSE` coincides with
`ProbabilityTheory.meanSquaredError`. -/
theorem hilbertMSE_real_eq_meanSquaredError (Y : Ω → ℝ) (q : ℝ) (μ : Measure Ω) :
    hilbertMSE Y q μ = meanSquaredError Y q μ := by
  simp only [hilbertMSE_apply, meanSquaredError_apply, Real.norm_eq_abs, sq_abs]

/-- At $H = \mathbb{R}$, for any `AEMeasurable` variable $Y : \Omega \to \mathbb{R}$,
`ProbabilityTheory.hilbertVariance` coincides with `ProbabilityTheory.variance`. -/
theorem hilbertVariance_real_eq_variance {Y : Ω → ℝ} (hY : AEMeasurable Y μ) :
    hilbertVariance Y μ = variance Y μ := by
  rw [hilbertVariance_apply, variance_eq_integral hY]
  simp only [Real.norm_eq_abs, sq_abs]

end ProbabilityTheory

end RealBridge

section HilbertWitnesses

open Finset MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

private noncomputable def hilbertRademacherMeasure : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 1 + (1 / 2 : ℝ≥0∞) • Measure.dirac (-1)

private lemma isProbabilityMeasure_hilbertRademacherMeasure :
    IsProbabilityMeasure hilbertRademacherMeasure := by
  refine ⟨?_⟩
  simp [hilbertRademacherMeasure, add_apply, smul_apply, ENNReal.inv_two_add_inv_two]

private lemma integrable_hilbertRademacherMeasure (f : ℝ → ℝ) :
    Integrable f hilbertRademacherMeasure :=
  ((integrable_dirac (by simp)).smul_measure (by norm_num)).add_measure
    ((integrable_dirac (by simp)).smul_measure (by norm_num))

private lemma integral_hilbertRademacherMeasure (f : ℝ → ℝ) :
    ∫ x, f x ∂hilbertRademacherMeasure = (1 / 2 : ℝ) * f 1 + (1 / 2 : ℝ) * f (-1) := by
  rw [hilbertRademacherMeasure, integral_add_measure
      ((integrable_dirac (by simp)).smul_measure (by norm_num))
      ((integrable_dirac (by simp)).smul_measure (by norm_num)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    smul_eq_mul, smul_eq_mul]
  norm_num

private noncomputable def hilbertRademacherProdMeasure : Measure ((Σ _ : ℕ, ℕ) → ℝ) :=
  let _hprob : IsProbabilityMeasure hilbertRademacherMeasure :=
    isProbabilityMeasure_hilbertRademacherMeasure
  Measure.infinitePi fun _ ↦ hilbertRademacherMeasure

private lemma isProbabilityMeasure_hilbertRademacherProd :
    IsProbabilityMeasure hilbertRademacherProdMeasure := by
  let _hprob := isProbabilityMeasure_hilbertRademacherMeasure
  unfold hilbertRademacherProdMeasure
  infer_instance

private lemma measurePreserving_eval_hilbertRademacherProd (p : Σ _ : ℕ, ℕ) :
    MeasurePreserving (Function.eval p) hilbertRademacherProdMeasure hilbertRademacherMeasure :=
  let _hprob := isProbabilityMeasure_hilbertRademacherMeasure
  measurePreserving_eval_infinitePi (fun _ ↦ hilbertRademacherMeasure) p

private lemma memLp_coord_hilbertRademacherProd (p : Σ _ : ℕ, ℕ) :
    MemLp (fun ω : (Σ _ : ℕ, ℕ) → ℝ ↦ ω p) 2 hilbertRademacherProdMeasure :=
  ((memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
    (integrable_hilbertRademacherMeasure _)).comp_measurePreserving
    (measurePreserving_eval_hilbertRademacherProd p)

private lemma hilbertRademacher_coord_mean (p : Σ _ : ℕ, ℕ) :
    ∫ ω, ω p ∂hilbertRademacherProdMeasure = 0 := by
  have hmap := integral_map (μ := hilbertRademacherProdMeasure) (φ := Function.eval p)
    (f := id) (measurable_pi_apply p).aemeasurable measurable_id.aestronglyMeasurable
  rw [(measurePreserving_eval_hilbertRademacherProd p).map_eq,
    integral_hilbertRademacherMeasure] at hmap
  simpa [Function.eval] using hmap.symm

private lemma hilbertRademacher_coord_sq_mean (p : Σ _ : ℕ, ℕ) :
    ∫ ω, (ω p) ^ 2 ∂hilbertRademacherProdMeasure = 1 := by
  have hmap := integral_map (μ := hilbertRademacherProdMeasure) (φ := Function.eval p)
    (f := fun t : ℝ ↦ t ^ 2) (measurable_pi_apply p).aemeasurable (by fun_prop)
  rw [(measurePreserving_eval_hilbertRademacherProd p).map_eq,
    integral_hilbertRademacherMeasure] at hmap
  simpa [Function.eval] using by linarith [hmap]

private lemma hilbertRademacher_affine_variance (p : Σ _ : ℕ, ℕ)
    (c v : EuclideanSpace ℝ (Fin 2)) :
    hilbertVariance (fun ω ↦ c + ω p • v) hilbertRademacherProdMeasure = ‖v‖ ^ 2 := by
  have _hprob := isProbabilityMeasure_hilbertRademacherProd
  have hmeas_smul : AEStronglyMeasurable (fun ω ↦ ω p • v) hilbertRademacherProdMeasure :=
    ((measurable_pi_apply p).aemeasurable.aestronglyMeasurable).smul_const v
  have hmean0 : ∫ ω', ω' p • v ∂hilbertRademacherProdMeasure = 0 := by
    rw [integral_smul_const, hilbertRademacher_coord_mean p, zero_smul]
  rw [hilbertVariance_const_add hmeas_smul c, hilbertVariance_apply, hmean0]
  simp_rw [sub_zero, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, integral_mul_const,
    hilbertRademacher_coord_sq_mean p, one_mul]

/-- Concrete variance-decomposition and isometry-invariance witness on
`EuclideanSpace ℝ (Fin 2)`: for $Y(\omega) = c + \xi(\omega) v$ with symmetric Rademacher
$\xi$, $c = (1, 0)$, and $v = (1, 1/2)$, the second-moment identity
$\mathcal{V}(Y) = \int \|Y\|^2\,\mathrm{d}\mu - \|\int Y\,\mathrm{d}\mu\|^2 = 5/4$ holds,
the bias--variance MSE decomposition at $q = (0, 0)$ yields $9/4$, and the coordinate-swap
isometry preserves $\mathcal{V}(Y)$. -/
theorem hilbert_variance_decomposition_witness :
    Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
        (Y : Ω → EuclideanSpace ℝ (Fin 2)) (q : EuclideanSpace ℝ (Fin 2))
        (T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)),
        MemLp Y 2 μ ∧
        (∀ x : EuclideanSpace ℝ (Fin 2), ‖T x‖ = ‖x‖) ∧
        hilbertVariance Y μ = 5 / 4 ∧
        (∫ ω, ‖Y ω‖ ^ 2 ∂μ) - ‖∫ ω, Y ω ∂μ‖ ^ 2 = 5 / 4 ∧
        hilbertMSE Y q μ = 9 / 4 ∧
        hilbertVariance (T ∘ Y) μ = 5 / 4 := by
  have _hprob := isProbabilityMeasure_hilbertRademacherProd
  let μ := hilbertRademacherProdMeasure
  let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1 / 2]
  let q : EuclideanSpace ℝ (Fin 2) := 0
  let Y : ((Σ _ : ℕ, ℕ) → ℝ) → EuclideanSpace ℝ (Fin 2) := fun ω ↦ c + ω ⟨0, 0⟩ • v
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin 2)) :=
    ⟨0, c, fun h ↦ zero_ne_one (congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h)⟩
  have hcoord_mem := memLp_coord_hilbertRademacherProd ⟨0, 0⟩
  have hY_mem : MemLp Y 2 μ :=
    (memLp_const c).add (((1 : ℝ →L[ℝ] ℝ).smulRight v).comp_memLp' hcoord_mem)
  have hv_sq : ‖v‖ ^ 2 = 5 / 4 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [v]; norm_num
  have hc_sq : ‖c‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [c]
  have hvar : hilbertVariance Y μ = 5 / 4 := by
    rw [hilbertRademacher_affine_variance ⟨0, 0⟩ c v, hv_sq]
  have hdecomp : (∫ ω, ‖Y ω‖ ^ 2 ∂μ) - ‖∫ ω, Y ω ∂μ‖ ^ 2 = 5 / 4 := by
    rw [← hilbertVariance_eq_integral_norm_sq_sub hY_mem, hvar]
  have hmean : ∫ ω, Y ω ∂μ = c := by
    have h1 : Integrable (fun ω : (Σ _ : ℕ, ℕ) → ℝ ↦ ω ⟨0, 0⟩ • v) μ :=
      (((1 : ℝ →L[ℝ] ℝ).smulRight v).comp_memLp' hcoord_mem).integrable one_le_two
    rw [integral_add (integrable_const c) h1, integral_const, probReal_univ, one_smul,
      integral_smul_const, hilbertRademacher_coord_mean ⟨0, 0⟩, zero_smul, add_zero]
  have hmse : hilbertMSE Y q μ = 9 / 4 := by
    rw [hilbertMSE_eq_hilbertVariance_add_norm_sq_bias hY_mem q, hilbertBias_apply, hmean,
      show c - q = c by simp [q], hvar, hc_sq]
    norm_num
  let Llin : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x ↦ WithLp.toLp 2 ![x 1, x 0]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp }
  let Liso : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toLinearMap := Llin
      norm_map' := fun x ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
        simp [Llin, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, add_comm] }
  let T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := Liso.toContinuousLinearMap
  have hT : ∀ x : EuclideanSpace ℝ (Fin 2), ‖T x‖ = ‖x‖ := fun x ↦ Liso.norm_map x
  refine ⟨hnt, (Σ _ : ℕ, ℕ) → ℝ, inferInstance, μ, inferInstance, Y, q, T, hY_mem, hT, hvar,
    hdecomp, hmse, ?_⟩
  rw [hilbertVariance_isometry_comp T hT Y μ, hvar]

/-- Concrete non-degenerate two-level MLMC witness on `EuclideanSpace ℝ (Fin 2)`: using
independent Rademacher-perturbed level samples with $N_0 = 4$ and $N_1 = 2$, level-0 variance
$5/4$, and level-1 variance $5/16$, the $2$-level estimator is unbiased for $Q = (1, 1)$ with
$\mathcal{V} = \mathrm{MSE} = 15/32$, while the $1$-level estimator incurs bias squared $1$ and
$\mathrm{MSE} = 21/16$. -/
theorem hilbert_mlmc_two_level_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (N : ℕ → ℕ) (qHat : ℕ → Ω → EuclideanSpace ℝ (Fin 2)) (Q : Ω → EuclideanSpace ℝ (Fin 2))
      (Y : ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin 2)),
      (∀ ℓ < 2, 0 < N ℓ) ∧
      (∀ ℓ < 2, Integrable (qHat ℓ) μ) ∧
      Integrable Q μ ∧
      (∀ ℓ < 2, ∀ n < N ℓ, MemLp (Y ℓ n) 2 μ) ∧
      (↑((range 2).sigma (fun ℓ ↦ range (N ℓ))) : Set (Σ _ : ℕ, ℕ)).Pairwise
        (fun p q ↦ IndepFun (Y p.1 p.2) (Y q.1 q.2) μ) ∧
      ∫ ω, hilbertRandomMLMCEstimator 2 N Y ω ∂μ = ∫ ω, Q ω ∂μ ∧
      hilbertVariance (hilbertRandomMLMCEstimator 2 N Y) μ = 15 / 32 ∧
      hilbertMSE (hilbertRandomMLMCEstimator 2 N Y) (∫ ω, Q ω ∂μ) μ = 15 / 32 ∧
      hilbertMSE (hilbertRandomMLMCEstimator 1 N Y) (∫ ω, Q ω ∂μ) μ = 21 / 16 := by
  have _hprob_rad := isProbabilityMeasure_hilbertRademacherMeasure
  have _hprob := isProbabilityMeasure_hilbertRademacherProd
  let μ := hilbertRademacherProdMeasure
  let N : ℕ → ℕ := fun ℓ ↦ if ℓ = 0 then 4 else 2
  let c₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let c₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let v₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1 / 2]
  let v₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, -(1 / 4)]
  let qHat : ℕ → ((Σ _ : ℕ, ℕ) → ℝ) → EuclideanSpace ℝ (Fin 2) :=
    fun ℓ _ ↦ if ℓ = 0 then c₀ else c₀ + c₁
  let Q : ((Σ _ : ℕ, ℕ) → ℝ) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ c₀ + c₁
  let Y : ℕ → ℕ → ((Σ _ : ℕ, ℕ) → ℝ) → EuclideanSpace ℝ (Fin 2) :=
    fun ℓ n ω ↦ (if ℓ = 0 then c₀ else c₁) + ω ⟨ℓ, n⟩ • (if ℓ = 0 then v₀ else v₁)
  let V : ℕ → ℝ := fun ℓ ↦ if ℓ = 0 then 5 / 4 else 5 / 16
  have hindep_coord : iIndepFun (fun (p : Σ _ : ℕ, ℕ) ω ↦ ω p) μ :=
    iIndepFun_infinitePi (X := fun (_ : Σ _ : ℕ, ℕ) (x : ℝ) ↦ x) (fun _ ↦ measurable_id)
  have hmem : ∀ ℓ n, MemLp (Y ℓ n) 2 μ := fun ℓ n ↦
    (memLp_const _).add
      (((1 : ℝ →L[ℝ] ℝ).smulRight (if ℓ = 0 then v₀ else v₁)).comp_memLp'
        (memLp_coord_hilbertRademacherProd ⟨ℓ, n⟩))
  have hindep_all : Pairwise (fun p q : Σ _ : ℕ, ℕ ↦ IndepFun (Y p.1 p.2) (Y q.1 q.2) μ) := by
    intro p q hpq
    have hc1 : Continuous (fun t : ℝ ↦
        (if p.1 = 0 then c₀ else c₁) + t • (if p.1 = 0 then v₀ else v₁)) := by fun_prop
    have hc2 : Continuous (fun t : ℝ ↦
        (if q.1 = 0 then c₀ else c₁) + t • (if q.1 = 0 then v₀ else v₁)) := by fun_prop
    exact (hindep_coord.indepFun hpq).comp hc1.measurable hc2.measurable
  have hmean : ∀ ℓ < 2, ∀ n, ∫ ω, Y ℓ n ω ∂μ = ∫ ω, hilbertMLMCLevelDiff qHat ℓ ω ∂μ := by
    intro ℓ hℓ n
    have hint1 : Integrable
        (fun ω : (Σ _ : ℕ, ℕ) → ℝ ↦ ω ⟨ℓ, n⟩ • (if ℓ = 0 then v₀ else v₁)) μ :=
      (((1 : ℝ →L[ℝ] ℝ).smulRight (if ℓ = 0 then v₀ else v₁)).comp_memLp'
        (memLp_coord_hilbertRademacherProd ⟨ℓ, n⟩)).integrable one_le_two
    rw [integral_add (integrable_const _) hint1, integral_smul_const,
      hilbertRademacher_coord_mean ⟨ℓ, n⟩, zero_smul, add_zero, integral_const,
      probReal_univ, one_smul]
    interval_cases ℓ <;> simp [qHat, hilbertMLMCLevelDiff_def, integral_const, probReal_univ]
  have hv₀ : ‖v₀‖ ^ 2 = 5 / 4 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [v₀]; norm_num
  have hv₁ : ‖v₁‖ ^ 2 = 5 / 16 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [v₁]; norm_num
  have hvar : ∀ ℓ n, hilbertVariance (Y ℓ n) μ = V ℓ := fun ℓ n ↦ by
    rw [hilbertRademacher_affine_variance ⟨ℓ, n⟩]
    by_cases h0 : ℓ = 0
    · simp [h0, V, hv₀]
    · simp [h0, V, hv₁]
  have hN : ∀ ℓ < 2, 0 < N ℓ := fun ℓ _ ↦ by
    by_cases h0 : ℓ = 0 <;> simp [h0, N]
  have hintQHat : ∀ ℓ, Integrable (qHat ℓ) μ := fun ℓ ↦ integrable_const _
  have hmean_2 : ∫ ω, hilbertRandomMLMCEstimator 2 N Y ω ∂μ = ∫ ω, Q ω ∂μ := by
    rw [integral_hilbertRandomMLMCEstimator_eq (by omega) hN (fun ℓ _ ↦ hintQHat ℓ)
      (fun ℓ _ n _ ↦ (hmem ℓ n).integrable one_le_two) (fun ℓ hℓ n _ ↦ hmean ℓ hℓ n)]
    simp [qHat, Q]
  have hvar_2 : hilbertVariance (hilbertRandomMLMCEstimator 2 N Y) μ = 15 / 32 := by
    rw [hilbertVariance_hilbertRandomMLMCEstimator_eq hN (fun ℓ _ n _ ↦ hmem ℓ n)
      (hindep_all.set_pairwise _) (fun ℓ _ n _ ↦ hvar ℓ n), sum_range_succ, sum_range_one]
    simp [N, V]; norm_num
  have hmse_2 : hilbertMSE (hilbertRandomMLMCEstimator 2 N Y) (∫ ω, Q ω ∂μ) μ = 15 / 32 := by
    rw [hilbertMSE_hilbertRandomMLMCEstimator_eq (by omega) hN (fun ℓ _ ↦ hintQHat ℓ)
      (integrable_const _) (fun ℓ _ n _ ↦ hmem ℓ n) (hindep_all.set_pairwise _)
      (fun ℓ hℓ n _ ↦ hmean ℓ hℓ n) (fun ℓ _ n _ ↦ hvar ℓ n), sum_range_succ, sum_range_one]
    simp [N, V, qHat]; norm_num
  have hmse_1 : hilbertMSE (hilbertRandomMLMCEstimator 1 N Y) (∫ ω, Q ω ∂μ) μ = 21 / 16 := by
    have hc1_sq : ‖c₁‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [c₁]
    rw [hilbertMSE_hilbertRandomMLMCEstimator_eq (le_refl 1) (fun ℓ hℓ ↦ hN ℓ (by omega))
      (fun ℓ _ ↦ hintQHat ℓ) (integrable_const _) (fun ℓ _ n _ ↦ hmem ℓ n)
      (hindep_all.set_pairwise _) (fun ℓ hℓ n _ ↦ hmean ℓ (by omega) n)
      (fun ℓ _ n _ ↦ hvar ℓ n), sum_range_one]
    simp only [Nat.sub_self, qHat, ↓reduceIte, sub_add_cancel_left, integral_neg,
      integral_const, probReal_univ, one_smul, norm_neg, hc1_sq, N, V]
    norm_num
  exact ⟨(Σ _ : ℕ, ℕ) → ℝ, inferInstance, μ, inferInstance, N, qHat, Q, Y,
    hN, fun ℓ _ ↦ hintQHat ℓ, integrable_const _, fun ℓ _ n _ ↦ hmem ℓ n,
    hindep_all.set_pairwise _, hmean_2, hvar_2, hmse_2, hmse_1⟩

end ProbabilityTheory

end HilbertWitnesses
