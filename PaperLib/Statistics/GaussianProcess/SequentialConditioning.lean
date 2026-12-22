/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.GaussianProcess.ContinuousPaths
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Topology.ContinuousMap.Compact

import PaperLib.Statistics.GaussianProcess.SquaredExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.MeasurableSpace.Prod
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Variance

/-!
# Sequential Conditioning of Continuous-Path Multi-Output Gaussian Processes

This module develops regular conditional distribution (`ProbabilityTheory.condDistrib`)
conditioning for continuous-path multi-output Gaussian processes on compact metric domains `X`:

1. **Continuous Path Outer Product**: `ProbabilityTheory.pathOuterProd`, a continuous bilinear map
   `C(X, EuclideanSpace ℝ ι) →L[ℝ] C(X, EuclideanSpace ℝ ι) →L[ℝ] C(X × X, ι → ι → ℝ)`
   representing `(g₁, g₂) ↦ ((x, x') ↦ (i, j ↦ g₁ x i * g₂ x' j))` under the elementwise supremum
   norm.
2. **Conditional Mean-Covariance Gaussian Processes**:
   `ProbabilityTheory.IsCondMeanCovGaussianProcess`, Bochner conditional expectation bridges
   (`IsCondMeanCovGaussianProcess.condExp_eval_coord_ae_eq`,
   `IsCondMeanCovGaussianProcess.condExp_path_ae_eq`,
   `IsCondMeanCovGaussianProcess.condExp_outerProd_ae_eq`,
   `IsCondMeanCovGaussianProcess.condExp_cov_ae_eq`), and one-step predictive Gaussianity
   (`IsMeanCovMultiGaussianProcess.map_eval_add_noise`).
3. **Initialization and Sequential Matheron Conditioning**:
   `ProbabilityTheory.exists_gpStep_markovKernel` (one-step Matheron Markov kernel disintegration),
   `ProbabilityTheory.isCondMeanCovGaussianProcess_of_indepFun`,
   `ProbabilityTheory.condDistrib_obs_step_measurable` (conditional Gaussian law of an adaptive
   noisy scalar observation),
   `ProbabilityTheory.isCondMeanCovGaussianProcess_step_measurable` (adaptive `Θ`-measurable
   query `(x₀, i₀)` with independent Gaussian observation noise), and
   `ProbabilityTheory.isCondMeanCovGaussianProcess_step` (deterministic query specialization).
4. **Non-Vacuity Witness**:
   `ProbabilityTheory.exists_multiOutput_continuousPath_gp_witness`.

## References

* Jack M. Buckingham, Sebastian Rojas Gonzalez, Juergen Branke, *Knowledge Gradient for
  Multi-Objective Bayesian Optimization with Decoupled Evaluations*, arXiv:2302.01310 (2023)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory TopologicalSpace WithLp
open scoped ComplexOrder ENNReal NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. Continuous Bilinear Path Outer Product -/

section PathOuterProd

variable {X ι : Type*} [TopologicalSpace X] [CompactSpace X] [Fintype ι]

private lemma norm_outerProd_le_mul_norm (u v : EuclideanSpace ℝ ι) :
    ‖(fun i j : ι ↦ u i * v j)‖ ≤ ‖u‖ * ‖v‖ := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg u) (norm_nonneg v))]
  intro i
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg u) (norm_nonneg v))]
  intro j
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (PiLp.norm_apply_le u i) (PiLp.norm_apply_le v j) (abs_nonneg _) (norm_nonneg u)

/-- Continuous bilinear outer-product operator sending continuous paths
`g₁ g₂ : C(X, EuclideanSpace ℝ ι)` to the continuous matrix-valued map
`(x, x') ↦ (i, j ↦ g₁ x i * g₂ x' j)` in `C(X × X, ι → ι → ℝ)` equipped with the
elementwise supremum norm. -/
noncomputable def pathOuterProd :
    C(X, EuclideanSpace ℝ ι) →L[ℝ] C(X, EuclideanSpace ℝ ι) →L[ℝ] C(X × X, ι → ι → ℝ) :=
  LinearMap.mkContinuous₂
    ({ toFun := fun g₁ ↦
        { toFun := fun g₂ ↦
            { toFun := fun p i j ↦ g₁ p.1 i * g₂ p.2 j
              continuous_toFun := continuous_pi fun i ↦ continuous_pi fun j ↦
                (((continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp g₁.continuous)).comp
                  continuous_fst).mul
                (((continuous_apply j).comp ((PiLp.continuous_ofLp 2 _).comp g₂.continuous)).comp
                  continuous_snd) }
          map_add' := fun u v ↦ ContinuousMap.ext fun p ↦ funext fun i ↦ funext fun j ↦
            mul_add (g₁ p.1 i) (u p.2 j) (v p.2 j)
          map_smul' := fun c u ↦ ContinuousMap.ext fun p ↦ funext fun i ↦ funext fun j ↦ by
            change g₁ p.1 i * (c * u p.2 j) = c * (g₁ p.1 i * u p.2 j); ring }
       map_add' := fun u v ↦ LinearMap.ext fun g₂ ↦ ContinuousMap.ext fun p ↦
         funext fun i ↦ funext fun j ↦ add_mul (u p.1 i) (v p.1 i) (g₂ p.2 j)
       map_smul' := fun c u ↦ LinearMap.ext fun g₂ ↦ ContinuousMap.ext fun p ↦
         funext fun i ↦ funext fun j ↦ mul_assoc c (u p.1 i) (g₂ p.2 j) } :
      C(X, EuclideanSpace ℝ ι) →ₗ[ℝ] C(X, EuclideanSpace ℝ ι) →ₗ[ℝ] C(X × X, ι → ι → ℝ))
    1 fun g₁ g₂ ↦ by
      rw [one_mul]
      refine (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg g₁) (norm_nonneg g₂))).2 fun p ↦ ?_
      exact (norm_outerProd_le_mul_norm (g₁ p.1) (g₂ p.2)).trans
        (mul_le_mul (ContinuousMap.norm_coe_le_norm g₁ p.1)
          (ContinuousMap.norm_coe_le_norm g₂ p.2) (norm_nonneg (g₂ p.2)) (norm_nonneg g₁))

theorem pathOuterProd_def (g₁ g₂ : C(X, EuclideanSpace ℝ ι)) (p : X × X) :
    pathOuterProd g₁ g₂ p = fun i j ↦ g₁ p.1 i * g₂ p.2 j := by
  simp [pathOuterProd]

@[simp, grind =]
theorem pathOuterProd_apply (g₁ g₂ : C(X, EuclideanSpace ℝ ι)) (p : X × X) (i j : ι) :
    pathOuterProd g₁ g₂ p i j = g₁ p.1 i * g₂ p.2 j := by
  simp [pathOuterProd]

end PathOuterProd

/-! ### 2. Conditional Mean-Covariance Gaussian Processes and Bochner Bridges -/

section CondMatheron

private lemma isGaussian_map_add_const_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsGaussian μ] (c : E) :
    IsGaussian (μ.map (fun x ↦ x + c)) := inferInstance

private lemma eval_affine_path {X ι : Type*} [TopologicalSpace X] [Finite ι]
    (f g : C(X, EuclideanSpace ℝ ι)) (a b : ℝ) (x : X) (i : ι) :
    (f - a • g + b • g) x i = f x i - a * g x i + b * g x i := by
  cases nonempty_fintype ι; rfl

private noncomputable def evalCoordCLM {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    (x : X) (i : ι) : C(X, EuclideanSpace ℝ ι) →L[ℝ] ℝ where
  toFun γ := γ x i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).comp (continuous_eval_const x)

private noncomputable def evalEntryCLM {X ι : Type*} [TopologicalSpace X]
    (p : X × X) (i j : ι) : C(X × X, ι → ι → ℝ) →L[ℝ] ℝ where
  toFun M := M p i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (continuous_apply j).comp ((continuous_apply i).comp (continuous_eval_const p))

/-- A continuous-path process `f : Ω → C(X, EuclideanSpace ℝ ι)` is a **conditional mean-covariance
multi-output Gaussian process** given `Z : Ω → Θ` with conditional mean
`m : Θ → X → EuclideanSpace ℝ ι` and conditional covariance kernel
`K : Θ → X → X → Matrix ι ι ℝ` under `P` if for `(P.map Z)`-almost every `θ : Θ`, the canonical
path evaluation process under `condDistrib f Z P θ` is `IsMeanCovMultiGaussianProcess` with mean
`m θ` and covariance kernel `K θ`. -/
@[expose] def IsCondMeanCovGaussianProcess {X ι Ω Θ : Type*}
    [MetricSpace X] [CompactSpace X] [Finite ι]
    [MeasurableSpace Ω] [MeasurableSpace Θ]
    (f : Ω → C(X, EuclideanSpace ℝ ι)) (Z : Ω → Θ)
    (m : Θ → X → EuclideanSpace ℝ ι) (K : Θ → X → X → Matrix ι ι ℝ)
    (P : Measure Ω) [IsFiniteMeasure P] : Prop :=
  have := standardBorel_continuousMap_euclidean X ι
  ∀ᵐ θ ∂(P.map Z),
    IsMeanCovMultiGaussianProcess (fun x (γ : C(X, EuclideanSpace ℝ ι)) ↦ γ x) (m θ) (K θ)
      (condDistrib f Z P θ)

theorem isCondMeanCovGaussianProcess_def {X ι Ω Θ : Type*}
    [MetricSpace X] [CompactSpace X] [Finite ι] [MeasurableSpace Ω] [MeasurableSpace Θ]
    (f : Ω → C(X, EuclideanSpace ℝ ι)) (Z : Ω → Θ)
    (m : Θ → X → EuclideanSpace ℝ ι) (K : Θ → X → X → Matrix ι ι ℝ)
    (P : Measure Ω) [IsFiniteMeasure P] :
    IsCondMeanCovGaussianProcess f Z m K P =
      (have := standardBorel_continuousMap_euclidean X ι
       ∀ᵐ θ ∂(P.map Z),
         IsMeanCovMultiGaussianProcess (fun x (γ : C(X, EuclideanSpace ℝ ι)) ↦ γ x) (m θ) (K θ)
           (condDistrib f Z P θ)) := rfl

@[simp, grind =]
theorem isCondMeanCovGaussianProcess_iff {X ι Ω Θ : Type*}
    [MetricSpace X] [CompactSpace X] [Finite ι] [MeasurableSpace Ω] [MeasurableSpace Θ]
    {f : Ω → C(X, EuclideanSpace ℝ ι)} {Z : Ω → Θ}
    {m : Θ → X → EuclideanSpace ℝ ι} {K : Θ → X → X → Matrix ι ι ℝ}
    {P : Measure Ω} [IsFiniteMeasure P] :
    IsCondMeanCovGaussianProcess f Z m K P ↔
      have := standardBorel_continuousMap_euclidean X ι
      ∀ᵐ θ ∂(P.map Z),
        IsMeanCovMultiGaussianProcess (fun x (γ : C(X, EuclideanSpace ℝ ι)) ↦ γ x) (m θ) (K θ)
          (condDistrib f Z P θ) := Iff.rfl

/-- Bochner conditional expectation of coordinate evaluations under
`ProbabilityTheory.IsCondMeanCovGaussianProcess`. -/
theorem IsCondMeanCovGaussianProcess.condExp_eval_coord_ae_eq
    {X ι Ω Θ : Type*} [MetricSpace X] [CompactSpace X] [Finite ι]
    [MeasurableSpace Ω] [mΘ : MeasurableSpace Θ] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → C(X, EuclideanSpace ℝ ι)} {Z : Ω → Θ}
    {m : Θ → X → EuclideanSpace ℝ ι} {K : Θ → X → X → Matrix ι ι ℝ}
    (hZ : Measurable Z) (hf : AEMeasurable f P)
    (h : IsCondMeanCovGaussianProcess f Z m K P) (x : X) (i : ι)
    (hint : Integrable (fun ω ↦ f ω x i) P) :
    P[fun ω ↦ f ω x i | mΘ.comap Z] =ᵐ[P] fun ω ↦ m (Z ω) x i := by
  have := standardBorel_continuousMap_euclidean X ι
  have hcont : Continuous (fun γ : C(X, EuclideanSpace ℝ ι) ↦ γ x i) :=
    ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).comp (continuous_eval_const x)
  filter_upwards [condExp_ae_eq_integral_condDistrib hZ hf hcont.stronglyMeasurable hint,
    ae_of_ae_map hZ.aemeasurable h] with ω hω₁ hω₂
  rw [hω₁]
  exact hω₂.integral_eval_coord x i

/-- Path-space Bochner conditional expectation of `f : Ω → C(X, EuclideanSpace ℝ ι)` under
`ProbabilityTheory.IsCondMeanCovGaussianProcess`. -/
theorem IsCondMeanCovGaussianProcess.condExp_path_ae_eq
    {X ι Ω Θ : Type*} [MetricSpace X] [CompactSpace X] [Fintype ι]
    [MeasurableSpace Ω] [mΘ : MeasurableSpace Θ] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → C(X, EuclideanSpace ℝ ι)} {Z : Ω → Θ}
    {m : Θ → X → EuclideanSpace ℝ ι} {K : Θ → X → X → Matrix ι ι ℝ}
    (hZ : Measurable Z) (hf : AEMeasurable f P)
    (h : IsCondMeanCovGaussianProcess f Z m K P)
    (mCont : Θ → C(X, EuclideanSpace ℝ ι)) (hmCont : ∀ θ x, mCont θ x = m θ x)
    (hint : Integrable f P) :
    P[f | mΘ.comap Z] =ᵐ[P] fun ω ↦ mCont (Z ω) := by
  have := standardBorel_continuousMap_euclidean X ι
  filter_upwards [condExp_ae_eq_integral_condDistrib (f := id) hZ hf
      continuous_id.stronglyMeasurable hint,
    ae_of_ae_map hZ.aemeasurable h] with ω hω₁ hω₂
  change P[fun a ↦ id (f a) | mΘ.comap Z] ω = mCont (Z ω)
  rw [hω₁]
  ext x i
  have hgl : HasGaussianLaw (id : C(X, EuclideanSpace ℝ ι) → C(X, EuclideanSpace ℝ ι))
      (condDistrib f Z P (Z ω)) := hω₂.hasGaussianLaw_continuousMap
  have hev := (evalCoordCLM x i).integral_comp_id_comm hgl.integrable_continuousMap
  change evalCoordCLM x i (∫ γ, γ ∂condDistrib f Z P (Z ω)) = (mCont (Z ω) x).ofLp i
  rw [← hev, hmCont]
  exact hω₂.integral_eval_coord x i

/-- Path-space Bochner conditional expectation of the continuous outer product
`ω ↦ pathOuterProd (f ω) (f ω)` under `ProbabilityTheory.IsCondMeanCovGaussianProcess`. -/
theorem IsCondMeanCovGaussianProcess.condExp_outerProd_ae_eq
    {X ι Ω Θ : Type*} [MetricSpace X] [CompactSpace X] [Fintype ι]
    [MeasurableSpace Ω] [mΘ : MeasurableSpace Θ] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → C(X, EuclideanSpace ℝ ι)} {Z : Ω → Θ}
    {m : Θ → X → EuclideanSpace ℝ ι} {K : Θ → X → X → Matrix ι ι ℝ}
    (hZ : Measurable Z) (hf : AEMeasurable f P)
    (h : IsCondMeanCovGaussianProcess f Z m K P)
    (mCont : Θ → C(X, EuclideanSpace ℝ ι)) (hmCont : ∀ θ x, mCont θ x = m θ x)
    (KCont : Θ → C(X × X, ι → ι → ℝ)) (hKCont : ∀ θ p i j, KCont θ p i j = K θ p.1 p.2 i j)
    (hint : Integrable (fun ω ↦ pathOuterProd (f ω) (f ω)) P) :
    P[fun ω ↦ pathOuterProd (f ω) (f ω) | mΘ.comap Z] =ᵐ[P]
      fun ω ↦ KCont (Z ω) + pathOuterProd (mCont (Z ω)) (mCont (Z ω)) := by
  have := standardBorel_continuousMap_euclidean X ι
  let Φ : C(X, EuclideanSpace ℝ ι) → C(X × X, ι → ι → ℝ) := fun γ ↦ pathOuterProd γ γ
  have hΦ_cont : Continuous Φ :=
    (pathOuterProd (X := X) (ι := ι)).isBoundedBilinearMap.continuous.comp
      (continuous_id.prodMk continuous_id)
  filter_upwards [condExp_ae_eq_integral_condDistrib (f := Φ) hZ hf hΦ_cont.stronglyMeasurable hint,
    ae_of_ae_map hZ.aemeasurable h] with ω hω₁ hω₂
  rw [hω₁]
  ext p i j
  have hgl : HasGaussianLaw (id : C(X, EuclideanSpace ℝ ι) → C(X, EuclideanSpace ℝ ι))
      (condDistrib f Z P (Z ω)) := hω₂.hasGaussianLaw_continuousMap
  have hΦ_int : Integrable Φ (condDistrib f Z P (Z ω)) := by
    have hnorm : Integrable (fun γ : C(X, EuclideanSpace ℝ ι) ↦ ‖γ‖ * ‖γ‖)
        (condDistrib f Z P (Z ω)) :=
      (hgl.memLp_norm_continuousMap (p := 2) (by simp)).integrable_mul
        (hgl.memLp_norm_continuousMap (p := 2) (by simp))
    refine (hnorm.const_mul ‖pathOuterProd (X := X) (ι := ι)‖).mono' hΦ_cont.aestronglyMeasurable
      (ae_of_all _ fun γ ↦ ?_)
    have hle := ContinuousLinearMap.le_opNorm₂ (pathOuterProd (X := X) (ι := ι)) γ γ
    simpa [Φ, mul_assoc] using hle.trans (le_of_eq (by ring))
  have hev := (evalEntryCLM p i j).integral_comp_comm hΦ_int
  change evalEntryCLM p i j (∫ γ, Φ γ ∂condDistrib f Z P (Z ω)) =
    KCont (Z ω) p i j + pathOuterProd (mCont (Z ω)) (mCont (Z ω)) p i j
  rw [← hev, hKCont, pathOuterProd_apply, hmCont, hmCont]
  have hm1 : MemLp (fun γ : C(X, EuclideanSpace ℝ ι) ↦ γ p.1 i) 2 (condDistrib f Z P (Z ω)) :=
    (hω₂.hasLaw_eval_coord p.1 i).hasGaussianLaw.memLp (by simp)
  have hm2 : MemLp (fun γ : C(X, EuclideanSpace ℝ ι) ↦ γ p.2 j) 2 (condDistrib f Z P (Z ω)) :=
    (hω₂.hasLaw_eval_coord p.2 j).hasGaussianLaw.memLp (by simp)
  have hcov := covariance_eq_sub hm1 hm2
  simp only [Pi.mul_apply] at hcov
  have hcov_eq := hω₂.covariance_eval_coord p.1 p.2 i j
  have hμ1 := hω₂.integral_eval_coord p.1 i
  have hμ2 := hω₂.integral_eval_coord p.2 j
  rw [hcov_eq, hμ1, hμ2] at hcov
  change ∫ γ, γ p.1 i * γ p.2 j ∂condDistrib f Z P (Z ω) =
    K (Z ω) p.1 p.2 i j + m (Z ω) p.1 i * m (Z ω) p.2 j
  linarith

/-- Conditional covariance identity in `C(X × X, ι → ι → ℝ)`: under
`ProbabilityTheory.IsCondMeanCovGaussianProcess`, the Bochner conditional second moment minus
the outer product of the Bochner conditional mean agrees `P`-a.e. with `KCont (Z ω)`. -/
theorem IsCondMeanCovGaussianProcess.condExp_cov_ae_eq
    {X ι Ω Θ : Type*} [MetricSpace X] [CompactSpace X] [Fintype ι]
    [MeasurableSpace Ω] [mΘ : MeasurableSpace Θ] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → C(X, EuclideanSpace ℝ ι)} {Z : Ω → Θ}
    {m : Θ → X → EuclideanSpace ℝ ι} {K : Θ → X → X → Matrix ι ι ℝ}
    (hZ : Measurable Z) (hf : AEMeasurable f P)
    (h : IsCondMeanCovGaussianProcess f Z m K P)
    (mCont : Θ → C(X, EuclideanSpace ℝ ι)) (hmCont : ∀ θ x, mCont θ x = m θ x)
    (KCont : Θ → C(X × X, ι → ι → ℝ)) (hKCont : ∀ θ p i j, KCont θ p i j = K θ p.1 p.2 i j)
    (hint : Integrable f P) (hint2 : Integrable (fun ω ↦ pathOuterProd (f ω) (f ω)) P) :
    (fun ω ↦ P[fun ω' ↦ pathOuterProd (f ω') (f ω') | mΘ.comap Z] ω -
        pathOuterProd (P[f | mΘ.comap Z] ω) (P[f | mΘ.comap Z] ω)) =ᵐ[P]
      fun ω ↦ KCont (Z ω) := by
  filter_upwards [h.condExp_outerProd_ae_eq hZ hf mCont hmCont KCont hKCont hint2,
    h.condExp_path_ae_eq hZ hf mCont hmCont hint] with ω h2 h1
  rw [h2, h1, add_sub_cancel_right]

/-- One-step predictive distribution of a noisy scalar observation `γ x₀ i₀ + ε` under a
continuous-path multi-output Gaussian process measure `μ` and independent Gaussian noise
`N(0, v₀)`. -/
theorem IsMeanCovMultiGaussianProcess.map_eval_add_noise {X ι : Type*}
    [MetricSpace X] [Finite ι]
    {μ : Measure C(X, EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ]
    {m : X → EuclideanSpace ℝ ι} {K : X → X → Matrix ι ι ℝ}
    (hμ : IsMeanCovMultiGaussianProcess (fun x (γ : C(X, EuclideanSpace ℝ ι)) ↦ γ x) m K μ)
    (x₀ : X) (i₀ : ι) {v₀ : ℝ} (hv₀ : 0 ≤ v₀) :
    (μ.prod (gaussianReal 0 v₀.toNNReal)).map (fun p : C(X, EuclideanSpace ℝ ι) × ℝ ↦
      p.1 x₀ i₀ + p.2) =
      gaussianReal (m x₀ i₀) (K x₀ x₀ i₀ i₀ + v₀).toNNReal := by
  cases nonempty_fintype ι
  let E := C(X, EuclideanSpace ℝ ι)
  let ν : Measure ℝ := gaussianReal 0 v₀.toNNReal
  let Q : Measure (E × ℝ) := μ.prod ν
  have h1 : HasLaw (fun p : E × ℝ ↦ p.1 x₀ i₀)
      (gaussianReal (m x₀ i₀) (K x₀ x₀ i₀ i₀).toNNReal) Q := by
    refine ⟨((evalCoordCLM x₀ i₀).continuous.measurable.comp measurable_fst).aemeasurable, ?_⟩
    change Q.map (evalCoordCLM x₀ i₀ ∘ Prod.fst) = _
    rw [← Measure.map_map (evalCoordCLM x₀ i₀).continuous.measurable measurable_fst]
    simp only [Q, Measure.map_fst_prod, measure_univ, one_smul]
    exact (hμ.hasLaw_eval_coord x₀ i₀).map_eq
  have h2 : HasLaw (Prod.snd : E × ℝ → ℝ) ν Q := by
    refine ⟨measurable_snd.aemeasurable, ?_⟩
    simp [Q, Measure.map_snd_prod, measure_univ]
  have hind_fst_snd : IndepFun (Prod.fst : E × ℝ → E) Prod.snd Q := by
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable]
    simp [Q, Measure.map_fst_prod, Measure.map_snd_prod, measure_univ]
  have hind : IndepFun (fun p : E × ℝ ↦ p.1 x₀ i₀) (Prod.snd : E × ℝ → ℝ) Q :=
    hind_fst_snd.comp (evalCoordCLM x₀ i₀).continuous.measurable measurable_id
  have hadd := gaussianReal_add_gaussianReal_of_indepFun hind h1 h2
  have hnn : (K x₀ x₀ i₀ i₀).toNNReal + v₀.toNNReal = (K x₀ x₀ i₀ i₀ + v₀).toNNReal := by
    ext
    simp [Real.coe_toNNReal _ (hμ.isMultiCovarianceKernel.diag_nonneg x₀ i₀),
      Real.coe_toNNReal _ hv₀,
      Real.coe_toNNReal _ (add_nonneg (hμ.isMultiCovarianceKernel.diag_nonneg x₀ i₀) hv₀)]
  change Q.map ((fun p : E × ℝ ↦ p.1 x₀ i₀) + Prod.snd) = _
  simpa [add_zero, hnn] using hadd

/-! ### 3. Initialization and Sequential Matheron Conditioning -/

/-- **Independence initialization of conditional Gaussian processes**: if `f` is a
`IsMeanCovMultiGaussianProcess` with prior mean `m₀` and covariance `K₀`, and `f` is independent
of `Z : Ω → Θ`, then `f` is a conditional Gaussian process given `Z` with constant conditional
mean `fun _ ↦ m₀` and constant conditional covariance `fun _ ↦ K₀`. -/
theorem isCondMeanCovGaussianProcess_of_indepFun {X ι Ω Θ : Type*}
    [MetricSpace X] [CompactSpace X] [Finite ι]
    [MeasurableSpace Ω] [MeasurableSpace Θ] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → C(X, EuclideanSpace ℝ ι)} {Z : Ω → Θ}
    {m₀ : X → EuclideanSpace ℝ ι} {K₀ : X → X → Matrix ι ι ℝ}
    (hf : AEMeasurable f P) (hZ : AEMeasurable Z P) (hindep : IndepFun f Z P)
    (hgp : IsMeanCovMultiGaussianProcess (fun x ω ↦ f ω x) m₀ K₀ P) :
    IsCondMeanCovGaussianProcess f Z (fun _ ↦ m₀) (fun _ ↦ K₀) P := by
  have := standardBorel_continuousMap_euclidean X ι
  have : IsProbabilityMeasure (P.map f) := (Measure.isProbabilityMeasure_map_iff hf).2 inferInstance
  filter_upwards [condDistrib_ae_eq_of_measure_eq_compProd hZ hf
    (((indepFun_iff_map_prod_eq_prod_map_map hZ hf).1 hindep.symm).trans
      Measure.compProd_const.symm)] with θ hθ
  rw [hθ, Kernel.const_apply]; exact hgp.map_continuousMap hf

private lemma integrable_sub_smul_path {X ι : Type*} [MetricSpace X] [CompactSpace X]
    [Fintype ι] (μ : Measure C(X, EuclideanSpace ℝ ι)) [IsProbabilityMeasure μ]
    {m : X → EuclideanSpace ℝ ι} {K : X → X → Matrix ι ι ℝ}
    (hμ : IsMeanCovMultiGaussianProcess (fun x (γ : C(X, EuclideanSpace ℝ ι)) ↦ γ x) m K μ)
    (x₀ : X) (i₀ : ι) :
    Integrable (fun γ : C(X, EuclideanSpace ℝ ι) ↦ (γ x₀ i₀ - ∫ γ', γ' x₀ i₀ ∂μ) • γ) μ := by
  let E := C(X, EuclideanSpace ℝ ι)
  have hgl : HasGaussianLaw (id : E → E) μ := hμ.hasGaussianLaw_continuousMap
  have hm1 : MemLp (fun γ : E ↦ γ x₀ i₀ - ∫ γ', γ' x₀ i₀ ∂μ) 2 μ :=
    ((hμ.hasLaw_eval_coord x₀ i₀).hasGaussianLaw.memLp (by simp)).sub (memLp_const _)
  have h2 : Integrable (fun γ : E ↦ ‖γ x₀ i₀ - ∫ γ', γ' x₀ i₀ ∂μ‖ * ‖γ‖) μ :=
    hm1.norm.integrable_mul (p := 2) (q := 2) (hgl.memLp_norm_continuousMap (by simp))
  exact (by simpa [norm_smul] using h2 :
    Integrable (fun γ : E ↦ ‖(γ x₀ i₀ - ∫ γ', γ' x₀ i₀ ∂μ) • γ‖) μ).mono'
    (by fun_prop) (ae_of_all _ fun _ ↦ le_rfl)

private lemma clm_integral_sub_smul {X ι : Type*} [MetricSpace X] [CompactSpace X]
    [Fintype ι] (μ : Measure C(X, EuclideanSpace ℝ ι)) [IsProbabilityMeasure μ]
    {m : X → EuclideanSpace ℝ ι} {K : X → X → Matrix ι ι ℝ}
    (hμ : IsMeanCovMultiGaussianProcess (fun x (γ : C(X, EuclideanSpace ℝ ι)) ↦ γ x) m K μ)
    (x₀ : X) (i₀ : ι) (L : C(X, EuclideanSpace ℝ ι) →L[ℝ] ℝ) :
    L (∫ γ : C(X, EuclideanSpace ℝ ι), (γ x₀ i₀ - ∫ γ', γ' x₀ i₀ ∂μ) • γ ∂μ) =
      cov[L, fun γ : C(X, EuclideanSpace ℝ ι) ↦ γ x₀ i₀; μ] := by
  let E := C(X, EuclideanSpace ℝ ι); let m₀ : ℝ := ∫ γ : E, γ x₀ i₀ ∂μ
  have hgl : HasGaussianLaw (id : E → E) μ := hμ.hasGaussianLaw_continuousMap
  have hL_mem : MemLp L 2 μ := (hgl.map L).memLp (by simp)
  have hx₀_mem : MemLp (fun γ : E ↦ γ x₀ i₀) 2 μ :=
    (hμ.hasLaw_eval_coord x₀ i₀).hasGaussianLaw.memLp (by simp)
  have hint1 : Integrable (fun γ : E ↦ (L γ - ∫ γ', L γ' ∂μ) * (γ x₀ i₀ - m₀)) μ :=
    (hL_mem.sub (memLp_const _)).integrable_mul (hx₀_mem.sub (memLp_const _))
  have hint2 : Integrable (fun γ : E ↦ (∫ γ', L γ' ∂μ) * (γ x₀ i₀ - m₀)) μ :=
    ((hx₀_mem.integrable (by simp)).sub (integrable_const _)).const_mul _
  rw [← L.integral_comp_comm (integrable_sub_smul_path μ hμ x₀ i₀), covariance,
    show (fun γ : E ↦ L ((γ x₀ i₀ - m₀) • γ)) =
      fun γ : E ↦ (L γ - ∫ γ', L γ' ∂μ) * (γ x₀ i₀ - m₀) +
        (∫ γ', L γ' ∂μ) * (γ x₀ i₀ - m₀) from by ext γ; simp [smul_eq_mul]; ring,
    integral_add hint1 hint2, show ∫ γ : E, (∫ γ', L γ' ∂μ) * (γ x₀ i₀ - m₀) ∂μ = 0 by
      rw [integral_const_mul, integral_sub (hx₀_mem.integrable (by simp)) (integrable_const _),
        integral_const, probReal_univ, smul_eq_mul, one_mul]; simp [m₀], add_zero]

private lemma eval_integral_sub_smul {X ι : Type*} [MetricSpace X] [CompactSpace X]
    [Fintype ι] (μ : Measure C(X, EuclideanSpace ℝ ι)) [IsProbabilityMeasure μ]
    {m : X → EuclideanSpace ℝ ι} {K : X → X → Matrix ι ι ℝ}
    (hμ : IsMeanCovMultiGaussianProcess (fun x (γ : C(X, EuclideanSpace ℝ ι)) ↦ γ x) m K μ)
    (x₀ : X) (i₀ : ι) (x : X) (i : ι) :
    (∫ γ : C(X, EuclideanSpace ℝ ι), (γ x₀ i₀ - ∫ γ', γ' x₀ i₀ ∂μ) • γ ∂μ) x i = K x x₀ i i₀ := by
  change evalCoordCLM x i _ = K x x₀ i i₀
  rw [clm_integral_sub_smul μ hμ x₀ i₀]; exact hμ.covariance_eval_coord x x₀ i i₀

private lemma covariance_fst_snd_prod' {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X : Ω → ℝ} (hX : MemLp X 2 μ) (hν : MemLp (id : ℝ → ℝ) 2 ν) :
    cov[fun p : Ω × ℝ ↦ X p.1, Prod.snd; μ.prod ν] = 0 := covariance_fst_snd_prod hX hν

private noncomputable def matheronStepKernel {X ι : Type*} [MetricSpace X] [CompactSpace X]
    [Fintype ι] (μ : Measure C(X, EuclideanSpace ℝ ι)) (K_diag : ℝ)
    (x₀ : X) (i₀ : ι) (v₀ : ℝ) : Kernel ℝ C(X, EuclideanSpace ℝ ι) :=
  let E := C(X, EuclideanSpace ℝ ι)
  let m₀ : ℝ := ∫ γ : E, γ x₀ i₀ ∂μ
  let g_vec : E := (K_diag + v₀)⁻¹ • ∫ γ : E, (γ x₀ i₀ - m₀) • γ ∂μ
  let Q := μ.prod (gaussianReal 0 v₀.toNNReal)
  (Kernel.id ×ₖ Kernel.const ℝ (Q.map fun p : E × ℝ ↦ p.1 - (p.1 x₀ i₀ + p.2 - m₀) • g_vec)).map
    fun q : ℝ × E ↦ q.2 + (q.1 - m₀) • g_vec

private lemma condDistrib_gpStep_measure {X ι : Type*} [MetricSpace X] [CompactSpace X]
    [Fintype ι] (μ : Measure C(X, EuclideanSpace ℝ ι)) [IsProbabilityMeasure μ]
    (m : X → EuclideanSpace ℝ ι) (K : X → X → Matrix ι ι ℝ)
    (hμ : IsMeanCovMultiGaussianProcess (fun x (γ : C(X, EuclideanSpace ℝ ι)) ↦ γ x) m K μ)
    (x₀ : X) (i₀ : ι) {v₀ : ℝ} (hv₀ : 0 ≤ v₀) :
    let E := C(X, EuclideanSpace ℝ ι); let Q := μ.prod (gaussianReal 0 v₀.toNNReal)
    let Y : E × ℝ → ℝ := fun p ↦ p.1 x₀ i₀ + p.2
    let κ := matheronStepKernel μ (K x₀ x₀ i₀ i₀) x₀ i₀ v₀
    Q.map (fun p ↦ (Y p, p.1)) = (Q.map Y) ⊗ₘ κ ∧
      ∀ y : ℝ, IsMeanCovMultiGaussianProcess (fun x (γ : E) ↦ γ x)
        (gpStepMean m K x₀ i₀ v₀ y) (gpStepCov K x₀ i₀ v₀) (κ y) := by
  classical
  intro E Q Y κ
  set m₀ : ℝ := ∫ γ : E, γ x₀ i₀ ∂μ
  set h_vec : E := ∫ γ : E, (γ x₀ i₀ - m₀) • γ ∂μ
  set g_vec : E := (K x₀ x₀ i₀ i₀ + v₀)⁻¹ • h_vec
  let R : E × ℝ → E := fun p ↦ p.1 - (Y p - m₀) • g_vec
  have hgl_μ : HasGaussianLaw (id : E → E) μ := hμ.hasGaussianLaw_continuousMap
  have : IsGaussian μ := by simpa [Measure.map_id] using hgl_μ.isGaussian_map
  have hm₀_eq : m₀ = m x₀ i₀ := hμ.integral_eval_coord x₀ i₀
  have hh_vec : ∀ x i, h_vec x i = K x x₀ i i₀ := eval_integral_sub_smul μ hμ x₀ i₀
  let d : ℝ := K x₀ x₀ i₀ i₀ + v₀
  have hd_nonneg : 0 ≤ d := add_nonneg (hμ.isMultiCovarianceKernel.diag_nonneg x₀ i₀) hv₀
  have hQ_gauss : IsGaussian Q := inferInstance
  have hmem_eval : ∀ x i, MemLp (fun γ : E ↦ γ x i) 2 μ := fun x i ↦
    (hμ.hasLaw_eval_coord x i).hasGaussianLaw.memLp (by simp)
  have hν_mem : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 v₀.toNNReal) :=
    (IsGaussian.hasGaussianLaw_id (μ := gaussianReal 0 v₀.toNNReal)).memLp (by simp)
  have hQ_eval : ∀ x i, MemLp (fun p : E × ℝ ↦ p.1 x i) 2 Q := fun x i ↦
    (hmem_eval x i).comp_fst (gaussianReal 0 v₀.toNNReal)
  have hQ_snd : MemLp (Prod.snd : E × ℝ → ℝ) 2 Q := hν_mem.comp_snd μ
  have hY_mem : MemLp Y 2 Q := (hQ_eval x₀ i₀).add hQ_snd
  have hfst_Q : Q.map Prod.fst = μ := by simp [Q, Measure.map_fst_prod, measure_univ]
  have hsnd_Q : Q.map (Prod.snd : E × ℝ → ℝ) = gaussianReal 0 v₀.toNNReal := by
    simp [Q, Measure.map_snd_prod, measure_univ]
  have hcov_fst : ∀ x x' i j,
      cov[fun p : E × ℝ ↦ p.1 x i, fun p : E × ℝ ↦ p.1 x' j; Q] = K x x' i j := fun x x' i j ↦ by
    change cov[evalCoordCLM x i ∘ Prod.fst, evalCoordCLM x' j ∘ Prod.fst; Q] = K x x' i j
    rw [← covariance_map (evalCoordCLM x i).continuous.aestronglyMeasurable
      (evalCoordCLM x' j).continuous.aestronglyMeasurable measurable_fst.aemeasurable, hfst_Q]
    exact hμ.covariance_eval_coord x x' i j
  have hcov_fst_Y : ∀ x i, cov[fun p : E × ℝ ↦ p.1 x i, Y; Q] = K x x₀ i i₀ := fun x i ↦ by
    change cov[fun p : E × ℝ ↦ p.1 x i, (fun p : E × ℝ ↦ p.1 x₀ i₀) + Prod.snd; Q] = K x x₀ i i₀
    rw [covariance_add_right (hQ_eval x i) (hQ_eval x₀ i₀) hQ_snd,
      covariance_fst_snd_prod' (hmem_eval x i) hν_mem, add_zero, hcov_fst x x₀ i i₀]
  have hvar_Y : Var[Y; Q] = d := by
    have hcomm : cov[Prod.snd, fun p : E × ℝ ↦ p.1 x₀ i₀; Q] = 0 := by
      rw [covariance_comm]; exact covariance_fst_snd_prod' (hmem_eval x₀ i₀) hν_mem
    rw [← covariance_self hY_mem.aemeasurable]
    change cov[(fun p : E × ℝ ↦ p.1 x₀ i₀) + Prod.snd,
      (fun p : E × ℝ ↦ p.1 x₀ i₀) + Prod.snd; Q] = K x₀ x₀ i₀ i₀ + v₀
    rw [covariance_add_left (hQ_eval x₀ i₀) hQ_snd ((hQ_eval x₀ i₀).add hQ_snd),
      covariance_add_right (hQ_eval x₀ i₀) (hQ_eval x₀ i₀) hQ_snd,
      covariance_add_right hQ_snd (hQ_eval x₀ i₀) hQ_snd,
      covariance_fst_snd_prod' (hmem_eval x₀ i₀) hν_mem, hcomm,
      hcov_fst x₀ x₀ i₀ i₀, covariance_self hQ_snd.aemeasurable,
      show Var[Prod.snd (α := E) (β := ℝ); Q] = v₀ by
        rw [← covariance_self hQ_snd.aemeasurable,
          show (Prod.snd : E × ℝ → ℝ) = id ∘ Prod.snd from rfl,
          ← covariance_map continuous_id.aestronglyMeasurable continuous_id.aestronglyMeasurable
            measurable_snd.aemeasurable, hsnd_Q, covariance_self aemeasurable_id,
          variance_id_gaussianReal, Real.coe_toNNReal _ hv₀]]
    ring
  have hRY_indep : IndepFun R Y Q := by
    rcases eq_or_lt_of_le hd_nonneg with hd0 | hd_pos
    · have hK0 : K x₀ x₀ i₀ i₀ = 0 := by linarith [hμ.isMultiCovarianceKernel.diag_nonneg x₀ i₀]
      have hv0 : v₀ = 0 := by linarith
      have h1 : (fun p : E × ℝ ↦ p.1 x₀ i₀) =ᵐ[Q] fun _ ↦ m₀ :=
        (ae_map_iff ((evalCoordCLM x₀ i₀).continuous.measurable.comp measurable_fst).aemeasurable
          (MeasurableSet.singleton m₀)).1
          ((show Q.map (fun p : E × ℝ ↦ p.1 x₀ i₀) = Measure.dirac m₀ by
            change Q.map (evalCoordCLM x₀ i₀ ∘ Prod.fst) = Measure.dirac m₀
            rw [← Measure.map_map (evalCoordCLM x₀ i₀).continuous.measurable measurable_fst, hfst_Q]
            change μ.map (fun γ : E ↦ γ x₀ i₀) = Measure.dirac m₀
            rw [(hμ.hasLaw_eval_coord x₀ i₀).map_eq, hK0, Real.toNNReal_zero,
              gaussianReal_zero_var, hm₀_eq]) ▸ ae_eq_dirac id)
      have h2 : (Prod.snd : E × ℝ → ℝ) =ᵐ[Q] fun _ ↦ 0 :=
        (ae_map_iff measurable_snd.aemeasurable (MeasurableSet.singleton 0)).1
          ((hsnd_Q.trans (by rw [hv0, Real.toNNReal_zero, gaussianReal_zero_var])) ▸ ae_eq_dirac id)
      exact (indepFun_const_right R m₀).congr Filter.EventuallyEq.rfl (by
        filter_upwards [h1, h2] with p hp1 hp2
        change m₀ = p.1 x₀ i₀ + p.2; rw [hp1, hp2, add_zero])
    · let T : E × ℝ →L[ℝ] E × ℝ :=
        { toFun := fun p ↦ (p.1 - (p.1 x₀ i₀ + p.2) • g_vec, p.1 x₀ i₀ + p.2)
          map_add' := fun p q ↦ Prod.ext (ContinuousMap.ext fun x ↦ PiLp.ext fun i ↦ by
            change (p.1 x i + q.1 x i) - ((p.1 x₀ i₀ + q.1 x₀ i₀) + (p.2 + q.2)) * g_vec x i =
              (p.1 x i - (p.1 x₀ i₀ + p.2) * g_vec x i) + (q.1 x i - (q.1 x₀ i₀ + q.2) * g_vec x i)
            ring) (by change (p.1 x₀ i₀ + q.1 x₀ i₀) + (p.2 + q.2) =
              (p.1 x₀ i₀ + p.2) + (q.1 x₀ i₀ + q.2); ring)
          map_smul' := fun c p ↦ Prod.ext (ContinuousMap.ext fun x ↦ PiLp.ext fun i ↦ by
            change c * p.1 x i - (c * p.1 x₀ i₀ + c * p.2) * g_vec x i =
              c * (p.1 x i - (p.1 x₀ i₀ + p.2) * g_vec x i); ring)
            (by change c * p.1 x₀ i₀ + c * p.2 = c * (p.1 x₀ i₀ + p.2); ring)
          cont := by fun_prop }
      have hT : HasGaussianLaw T Q := (IsGaussian.hasGaussianLaw_id (μ := Q)).map T
      have : IsGaussian (Q.map T) := hT.isGaussian_map
      have hRY_gauss : HasGaussianLaw (fun p : E × ℝ ↦ (R p, Y p)) Q := ⟨by fun_prop, by
        rw [show (fun p : E × ℝ ↦ (R p, Y p)) = (fun q : E × ℝ ↦ q + (m₀ • g_vec, 0)) ∘ T from by
            ext p : 1; exact Prod.ext (ContinuousMap.ext fun x ↦ PiLp.ext fun i ↦ by
                change p.1 x i - ((p.1 x₀ i₀ + p.2) - m₀) * g_vec x i =
                  (p.1 x i - (p.1 x₀ i₀ + p.2) * g_vec x i) + m₀ * g_vec x i; ring)
              (by change p.1 x₀ i₀ + p.2 = (p.1 x₀ i₀ + p.2) + 0; ring),
          ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) (by fun_prop)]
        exact isGaussian_map_add_const_aux (Q.map T) (m₀ • g_vec, 0)⟩
      refine hRY_gauss.indepFun_of_covariance_strongDual fun L₁ L₂ ↦ ?_
      have hL₁_mem : MemLp (L₁ ∘ Prod.fst) 2 Q :=
        ((IsGaussian.hasGaussianLaw_id (μ := Q)).map (L₁.comp (.fst ℝ E ℝ))).memLp (by simp)
      have hL₁_cov : cov[L₁ ∘ Prod.fst, Y; Q] = d * L₁ g_vec := by
        change cov[L₁ ∘ Prod.fst, (fun p : E × ℝ ↦ p.1 x₀ i₀) + Prod.snd; Q] = _
        have hL₁_snd : cov[L₁ ∘ Prod.fst, Prod.snd; Q] = 0 :=
          covariance_fst_snd_prod' ((hgl_μ.map L₁).memLp (by simp)) hν_mem
        rw [covariance_add_right hL₁_mem (hQ_eval x₀ i₀) hQ_snd, hL₁_snd, add_zero]
        change cov[L₁ ∘ Prod.fst, evalCoordCLM x₀ i₀ ∘ Prod.fst; Q] = d * L₁ g_vec
        rw [← covariance_map L₁.continuous.aestronglyMeasurable
          (evalCoordCLM x₀ i₀).continuous.aestronglyMeasurable measurable_fst.aemeasurable, hfst_Q]
        change cov[L₁, fun γ : E ↦ γ x₀ i₀; μ] = d * L₁ g_vec
        rw [← clm_integral_sub_smul μ hμ x₀ i₀ L₁]
        change L₁ h_vec = d * L₁ g_vec
        rw [show h_vec = d • g_vec by simp [g_vec, d, smul_smul, mul_inv_cancel₀ hd_pos.ne'],
          map_smul, smul_eq_mul]
      have hY_sub : MemLp (fun p : E × ℝ ↦ Y p - m₀) 2 Q := hY_mem.sub (memLp_const m₀)
      rw [show L₁ ∘ R = fun p ↦ (L₁ ∘ Prod.fst) p - L₁ g_vec * (Y p - m₀) from by
          ext p; simp [R, map_sub, map_smul, smul_eq_mul, mul_comm],
        show L₂ ∘ Y = fun p : E × ℝ ↦ L₂ 1 * Y p from by
          ext p; change L₂ (Y p) = L₂ 1 * Y p
          rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one],
        covariance_const_mul_right (L₂ 1),
        covariance_fun_sub_left hL₁_mem (hY_sub.const_mul (L₁ g_vec)) hY_mem,
        hL₁_cov, covariance_const_mul_left (L₁ g_vec),
        covariance_sub_const_left (hY_mem.integrable (by simp)),
        covariance_self hY_mem.aemeasurable, hvar_Y]; ring
  have hκ_apply : ∀ y : ℝ, κ y = (Q.map R).map (fun r : E ↦ r + (y - m₀) • g_vec) := fun y ↦ by
    dsimp [κ, matheronStepKernel]
    rw [Kernel.map_apply _ (by fun_prop), Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
      Measure.dirac_prod, Measure.map_map (by fun_prop) (by fun_prop)]; rfl
  have : IsMarkovKernel κ := Kernel.IsMarkovKernel.map _ (by fun_prop)
  refine ⟨?_, fun y ↦ ?_⟩
  · let shiftProd : ℝ × E → ℝ × E := fun q ↦ (q.1, q.2 + (q.1 - m₀) • g_vec)
    have hshiftProd : Measurable shiftProd := by dsimp [shiftProd]; fun_prop
    rw [show (fun p : E × ℝ ↦ (Y p, p.1)) = shiftProd ∘ (fun p : E × ℝ ↦ (Y p, R p)) from by
          ext p <;> simp [shiftProd, R],
      ← AEMeasurable.map_map_of_aemeasurable hshiftProd.aemeasurable (by fun_prop),
      (indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)).1 hRY_indep.symm]
    refine Measure.ext fun S (hS : MeasurableSet S) ↦ ?_
    rw [Measure.map_apply hshiftProd hS, Measure.compProd_apply hS,
      ← lintegral_indicator_one (hS.preimage hshiftProd),
      MeasureTheory.lintegral_prod _
        (measurable_one.indicator (hS.preimage hshiftProd)).aemeasurable]
    refine lintegral_congr fun y ↦ ?_
    let shift_y : E → E := fun r ↦ r + (y - m₀) • g_vec
    have hsy : Measurable shift_y := by dsimp [shift_y]; fun_prop
    have hSy : MeasurableSet (Prod.mk y ⁻¹' S) := hS.preimage measurable_prodMk_left
    rw [hκ_apply y, show (fun r : E ↦ r + (y - m₀) • g_vec) = shift_y from rfl,
      Measure.map_apply hsy hSy, ← lintegral_indicator_one (hSy.preimage hsy)]
    rfl
  · let shift : E → E := fun r ↦ r + (y - m₀) • g_vec
    rw [hκ_apply y, Measure.map_map (by fun_prop) (by fun_prop), isMeanCovMultiGaussianProcess_iff]
    let R_y : E × ℝ → E := shift ∘ R
    have hRy_gauss : HasGaussianLaw R_y Q := by
      let L_R : E × ℝ →L[ℝ] E :=
        { toFun := fun p ↦ p.1 - (p.1 x₀ i₀ + p.2) • g_vec
          map_add' := fun p q ↦ ContinuousMap.ext fun x ↦ PiLp.ext fun i ↦ by
            change (p.1 x i + q.1 x i) - ((p.1 x₀ i₀ + q.1 x₀ i₀) + (p.2 + q.2)) * g_vec x i =
              (p.1 x i - (p.1 x₀ i₀ + p.2) * g_vec x i) + (q.1 x i - (q.1 x₀ i₀ + q.2) * g_vec x i)
            ring
          map_smul' := fun c p ↦ ContinuousMap.ext fun x ↦ PiLp.ext fun i ↦ by
            change c * p.1 x i - (c * p.1 x₀ i₀ + c * p.2) * g_vec x i =
              c * (p.1 x i - (p.1 x₀ i₀ + p.2) * g_vec x i); ring
          cont := by fun_prop }
      have hLR : HasGaussianLaw L_R Q := (IsGaussian.hasGaussianLaw_id (μ := Q)).map L_R
      have : IsGaussian (Q.map L_R) := hLR.isGaussian_map
      refine ⟨by fun_prop, ?_⟩
      rw [show R_y = (fun r : E ↦ r + y • g_vec) ∘ L_R from by
          ext p x i; change p.1 x i - ((p.1 x₀ i₀ + p.2) - m₀) * g_vec x i + (y - m₀) * g_vec x i =
            (p.1 x i - (p.1 x₀ i₀ + p.2) * g_vec x i) + y * g_vec x i; ring,
        ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) (by fun_prop)]
      exact isGaussian_map_add_const_aux (Q.map L_R) (y • g_vec)
    refine ⟨⟨fun I ↦ ?_⟩, ?_, ?_⟩
    · classical
      let L_I : E →L[ℝ] (I → ℝ) := ContinuousLinearMap.pi fun p : I ↦ evalCoordCLM p.val.1 p.val.2
      refine ⟨L_I.continuous.measurable.aemeasurable, ?_⟩
      rw [show (fun γ : E ↦ I.restrict (flattenMultiProcess (fun x γ ↦ γ x) · γ)) = L_I from by
          ext γ p; rfl, Measure.map_map L_I.continuous.measurable (by fun_prop)]
      exact (hRy_gauss.map L_I).isGaussian_map
    · rintro ⟨x, i⟩
      change ∫ γ : E, evalCoordCLM x i γ ∂(Q.map R_y) = gpStepMean m K x₀ i₀ v₀ y x i
      have hint_Y : Integrable (fun p : E × ℝ ↦ (Y p - m₀) * g_vec x i) Q :=
        ((hY_mem.sub (memLp_const m₀)).integrable (by simp)).mul_const _
      have hint_sub : Integrable (fun p : E × ℝ ↦ p.1 x i - (Y p - m₀) * g_vec x i) Q :=
        ((hQ_eval x i).integrable (by simp)).sub hint_Y
      have hint_fst : ∀ x' i', ∫ p : E × ℝ, p.1 x' i' ∂Q = m x' i' := fun x' i' ↦ by
        have hm1 : ∫ p : E × ℝ, (evalCoordCLM x' i' ∘ Prod.fst) p ∂Q =
            ∫ γ : E, evalCoordCLM x' i' γ ∂(Q.map Prod.fst) :=
          (integral_map measurable_fst.aemeasurable
            (evalCoordCLM x' i').continuous.aestronglyMeasurable).symm
        change ∫ p : E × ℝ, (evalCoordCLM x' i' ∘ Prod.fst) p ∂Q = m x' i'
        rw [hm1, hfst_Q]; exact hμ.integral_eval_coord x' i'
      rw [integral_map (by fun_prop) (evalCoordCLM x i).continuous.aestronglyMeasurable,
        show (fun p : E × ℝ ↦ evalCoordCLM x i (R_y p)) =
          fun p : E × ℝ ↦ (p.1 x i - (Y p - m₀) * g_vec x i) + (y - m₀) * g_vec x i from by
          ext p; exact eval_affine_path p.1 g_vec (Y p - m₀) (y - m₀) x i,
        integral_add hint_sub (integrable_const _),
        integral_sub ((hQ_eval x i).integrable (by simp)) hint_Y, hint_fst x i,
        show ∫ p : E × ℝ, (Y p - m₀) * g_vec x i ∂Q = 0 by
          rw [integral_mul_const, integral_sub (hY_mem.integrable (by simp)) (integrable_const _),
            show ∫ p : E × ℝ, Y p ∂Q = m₀ by
              change ∫ p : E × ℝ, (p.1 x₀ i₀ + p.2) ∂Q = m₀
              rw [integral_add ((hQ_eval x₀ i₀).integrable (by simp)) (hQ_snd.integrable (by simp)),
                hint_fst x₀ i₀, ← hm₀_eq, show ∫ p : E × ℝ, p.2 ∂Q = 0 by
                  have hm := (integral_map measurable_snd.aemeasurable
                    continuous_id.aestronglyMeasurable (μ := Q)).symm
                  rw [hsnd_Q] at hm
                  exact hm.trans integral_id_gaussianReal, add_zero],
            integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self, zero_mul],
        sub_zero, integral_const, probReal_univ, smul_eq_mul, one_mul, gpStepMean_apply, hm₀_eq]
      change (m x).ofLp i + (y - (m x₀).ofLp i₀) *
          ((K x₀ x₀ i₀ i₀ + v₀)⁻¹ * (h_vec x).ofLp i) = _
      rw [hh_vec]; ring
    · rintro ⟨x, i⟩ ⟨x', j⟩
      change cov[evalCoordCLM x i, evalCoordCLM x' j; Q.map R_y] = gpStepCov K x₀ i₀ v₀ x x' i j
      rw [covariance_map (evalCoordCLM x i).continuous.aestronglyMeasurable
        (evalCoordCLM x' j).continuous.aestronglyMeasurable (by fun_prop)]
      let c₁ : ℝ := g_vec x i; let c₂ : ℝ := g_vec x' j
      change cov[evalCoordCLM x i ∘ R_y, evalCoordCLM x' j ∘ R_y; Q] = _
      have h1_eq : evalCoordCLM x i ∘ R_y =
          fun p : E × ℝ ↦ (p.1 x i - c₁ * Y p) + y * c₁ := by
        ext p; change ((p.1 - (Y p - m₀) • g_vec + (y - m₀) • g_vec) x).ofLp i = _
        rw [eval_affine_path]; dsimp [c₁]; ring
      have h2_eq : evalCoordCLM x' j ∘ R_y =
          fun p : E × ℝ ↦ (p.1 x' j - c₂ * Y p) + y * c₂ := by
        ext p; change ((p.1 - (Y p - m₀) • g_vec + (y - m₀) • g_vec) x').ofLp j = _
        rw [eval_affine_path]; dsimp [c₂]; ring
      have hsub1 : MemLp (fun p : E × ℝ ↦ p.1 x i - c₁ * Y p) 2 Q :=
        (hQ_eval x i).sub (hY_mem.const_mul c₁)
      have hsub2 : MemLp (fun p : E × ℝ ↦ p.1 x' j - c₂ * Y p) 2 Q :=
        (hQ_eval x' j).sub (hY_mem.const_mul c₂)
      rw [h1_eq, h2_eq,
        covariance_add_const_left (hsub1.integrable (by simp)),
        covariance_add_const_right (hsub2.integrable (by simp)),
        covariance_fun_sub_fun_sub (hQ_eval x i) (hY_mem.const_mul c₁) (hQ_eval x' j)
          (hY_mem.const_mul c₂),
        covariance_const_mul_left c₁, covariance_const_mul_right c₂,
        covariance_const_mul_left c₁, covariance_const_mul_right c₂,
        covariance_self hY_mem.aemeasurable, hvar_Y, hcov_fst_Y x i,
        covariance_comm Y (fun p : E × ℝ ↦ p.1 x' j), hcov_fst_Y x' j, hcov_fst x x' i j,
        gpStepCov_apply]
      rcases eq_or_lt_of_le hd_nonneg with hd0 | hd_pos
      · have hd0' : K x₀ x₀ i₀ i₀ + v₀ = 0 := hd0.symm
        have h0 : g_vec = 0 := by simp [g_vec, hd0']
        have hc₁0 : c₁ = 0 := by dsimp [c₁]; rw [h0]; rfl
        have hc₂0 : c₂ = 0 := by dsimp [c₂]; rw [h0]; rfl
        rw [hc₁0, hc₂0, ← hd0, hd0']
        simp
      · have hc₁ : c₁ = K x x₀ i i₀ / d := by
          change (K x₀ x₀ i₀ i₀ + v₀)⁻¹ * (h_vec x).ofLp i = K x x₀ i i₀ / d
          rw [hh_vec]; dsimp [d]; ring
        have hsym : K x' x₀ j i₀ = K x₀ x' i₀ j :=
          hμ.isMultiCovarianceKernel.symm x' x₀ j i₀
        have hc₂ : c₂ = K x₀ x' i₀ j / d := by
          change (K x₀ x₀ i₀ i₀ + v₀)⁻¹ * (h_vec x').ofLp j = K x₀ x' i₀ j / d
          rw [hh_vec, hsym]; dsimp [d]; ring
        rw [hc₁, hc₂, hsym]
        dsimp [d] at hd_pos ⊢
        field_simp [hd_pos.ne']
        ring

private lemma measurable_eval_idx {X ι α : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [Finite ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace α] {a : α → C(X, EuclideanSpace ℝ ι)} {x : α → X} {i : α → ι}
    (ha : Measurable a) (hx : Measurable x) (hi : Measurable i) :
    Measurable fun u : α ↦ (a u (x u)).ofLp (i u) := by
  classical
  cases nonempty_fintype ι
  have := standardBorel_continuousMap_euclidean X ι
  have heq : (fun u : α ↦ (a u (x u)).ofLp (i u)) =
      fun u ↦ ∑ j : ι, if i u = j then (a u (x u)).ofLp j else 0 := by
    ext u; simp
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
  have hmeas_j : Measurable fun u : α ↦ (a u (x u)).ofLp j :=
    ((continuous_apply j).comp (PiLp.continuous_ofLp 2 (fun _ : ι ↦ ℝ))).measurable.comp
      (continuous_eval.measurable.comp (ha.prodMk hx))
  exact Measurable.ite (hi (MeasurableSet.singleton j)) hmeas_j measurable_const

private lemma measurable_apply_idx {ι α : Type*} [Finite ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [MeasurableSpace α]
    {e : α → ι → ℝ} {i : α → ι} (he : Measurable e) (hi : Measurable i) :
    Measurable fun u : α ↦ e u (i u) := by
  classical
  cases nonempty_fintype ι
  have heq : (fun u : α ↦ e u (i u)) = fun u ↦ ∑ j : ι, if i u = j then e u j else 0 := by
    ext u; simp
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun j _ ↦
    Measurable.ite (hi (MeasurableSet.singleton j)) ((measurable_pi_apply j).comp he)
      measurable_const

/-- **Adaptive sequential Matheron conditioning theorem for `condDistrib`**: if
`f : Ω → C(X, EuclideanSpace ℝ ι)` is a conditional mean-covariance Gaussian process given
`Z : Ω → Θ` with conditional mean `m` and covariance `K`, `(x₀, i₀) : Θ → X × ι` is a measurable
data-dependent query rule, and `ε : Ω → ι → ℝ` is an observation noise vector independent of
`(Z, f)` with coordinate marginals `ε · i ~ N(0, v i)` (`0 ≤ v i`), then `f` given
`(Z, f (x₀ Z) (i₀ Z) + ε (i₀ Z))` is a conditional mean-covariance Gaussian process with updated
conditional mean `gpStepMean` and covariance `gpStepCov`. -/
theorem isCondMeanCovGaussianProcess_step_measurable {X ι Ω Θ : Type*}
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [Finite ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace Ω] [MeasurableSpace Θ] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → C(X, EuclideanSpace ℝ ι)} {Z : Ω → Θ}
    {m : Θ → X → EuclideanSpace ℝ ι} {K : Θ → X → X → Matrix ι ι ℝ}
    (hf : AEMeasurable f P) (hZ : AEMeasurable Z P)
    (hcond : IsCondMeanCovGaussianProcess f Z m K P)
    {x₀ : Θ → X} {i₀ : Θ → ι} (hx₀ : Measurable x₀) (hi₀ : Measurable i₀)
    {v : ι → ℝ} (hv : ∀ i, 0 ≤ v i)
    {ε : Ω → ι → ℝ} (hε_meas : AEMeasurable ε P)
    (hε : ∀ i, HasLaw (fun ω ↦ ε ω i) (gaussianReal 0 (v i).toNNReal) P)
    (hindep : IndepFun (fun ω ↦ (Z ω, f ω)) ε P) :
    IsCondMeanCovGaussianProcess f
      (fun ω ↦ (Z ω, f ω (x₀ (Z ω)) (i₀ (Z ω)) + ε ω (i₀ (Z ω))))
      (fun p ↦ gpStepMean (m p.1) (K p.1) (x₀ p.1) (i₀ p.1) (v (i₀ p.1)) p.2)
      (fun p ↦ gpStepCov (K p.1) (x₀ p.1) (i₀ p.1) (v (i₀ p.1))) P := by
  classical
  cases nonempty_fintype ι
  have := standardBorel_continuousMap_euclidean X ι
  let E := C(X, EuclideanSpace ℝ ι)
  let ν : Measure (ι → ℝ) := P.map ε
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hε_meas).2 inferInstance
  have hν_coord : ∀ i : ι, ν.map (fun e : ι → ℝ ↦ e i) = gaussianReal 0 (v i).toNNReal := fun i ↦ by
    rw [show ν = P.map ε from rfl,
      AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply i).aemeasurable hε_meas]
    exact (hε i).map_eq
  have hev_meas : Measurable (fun q : Θ × E ↦ (q.2 (x₀ q.1)).ofLp (i₀ q.1)) :=
    measurable_eval_idx measurable_snd (hx₀.comp measurable_fst) (hi₀.comp measurable_fst)
  let m_meas : Θ → ℝ := fun θ ↦ ∫ γ : E, (γ (x₀ θ)).ofLp (i₀ θ) ∂(condDistrib f Z P θ)
  have hm_meas : Measurable m_meas :=
    (StronglyMeasurable.integral_condDistrib hev_meas.stronglyMeasurable).measurable
  let K_meas : Θ → E := fun θ ↦
    ∫ γ : E, ((γ (x₀ θ)).ofLp (i₀ θ) - m_meas θ) • γ ∂(condDistrib f Z P θ)
  have hK_meas : Measurable K_meas :=
    (StronglyMeasurable.integral_condDistrib
      ((hev_meas.sub (hm_meas.comp measurable_fst)).smul
        measurable_snd).stronglyMeasurable).measurable
  have hv_meas : Measurable (fun θ : Θ ↦ v (i₀ θ)) := by
    have heq : (fun θ : Θ ↦ v (i₀ θ)) = fun θ ↦ ∑ j : ι, if i₀ θ = j then v j else 0 := by
      ext θ; simp
    rw [heq]
    exact Finset.measurable_sum Finset.univ fun j _ ↦
      Measurable.ite (hi₀ (MeasurableSet.singleton j)) measurable_const measurable_const
  let g_meas : Θ → E := fun θ ↦ ((K_meas θ (x₀ θ)).ofLp (i₀ θ) + v (i₀ θ))⁻¹ • K_meas θ
  have hg_meas : Measurable g_meas :=
    (((measurable_eval_idx hK_meas hx₀ hi₀).add hv_meas).inv).smul hK_meas
  let φ_res : Θ × (E × (ι → ℝ)) → E := fun q ↦
    q.2.1 - ((q.2.1 (x₀ q.1)).ofLp (i₀ q.1) + q.2.2 (i₀ q.1) - m_meas q.1) • g_meas q.1
  have hφ_res : Measurable φ_res := (measurable_fst.comp measurable_snd).sub
    ((((measurable_eval_idx (measurable_fst.comp measurable_snd) (hx₀.comp measurable_fst)
        (hi₀.comp measurable_fst)).add
      (measurable_apply_idx (measurable_snd.comp measurable_snd) (hi₀.comp measurable_fst))).sub
        (hm_meas.comp measurable_fst)).smul (hg_meas.comp measurable_fst))
  let φ_shift : (Θ × ℝ) × E → E := fun q ↦ q.2 + (q.1.2 - m_meas q.1.1) • g_meas q.1.1
  have hφ_shift : Measurable φ_shift :=
    measurable_snd.add (((measurable_snd.comp measurable_fst).sub
      (hm_meas.comp (measurable_fst.comp measurable_fst))).smul
      (hg_meas.comp (measurable_fst.comp measurable_fst)))
  let κ_res : Kernel Θ E := (Kernel.id ×ₖ (condDistrib f Z P ×ₖ Kernel.const Θ ν)).map φ_res
  let κ_step : Kernel (Θ × ℝ) E := (Kernel.id ×ₖ (κ_res.comap Prod.fst measurable_fst)).map φ_shift
  have : IsMarkovKernel κ_res := Kernel.IsMarkovKernel.map _ hφ_res
  have : IsMarkovKernel κ_step := Kernel.IsMarkovKernel.map _ hφ_shift
  have hκ_eq : ∀ θ, IsMeanCovMultiGaussianProcess (fun x (γ : E) ↦ γ x) (m θ) (K θ)
      (condDistrib f Z P θ) →
      ∀ y, κ_step (θ, y) =
        matheronStepKernel (condDistrib f Z P θ) (K θ (x₀ θ) (x₀ θ) (i₀ θ) (i₀ θ))
          (x₀ θ) (i₀ θ) (v (i₀ θ)) y := by
    intro θ hθ y
    have hK_eq : (K_meas θ (x₀ θ)).ofLp (i₀ θ) = K θ (x₀ θ) (x₀ θ) (i₀ θ) (i₀ θ) :=
      eval_integral_sub_smul _ hθ (x₀ θ) (i₀ θ) (x₀ θ) (i₀ θ)
    let K_θ : ℝ := K θ (x₀ θ) (x₀ θ) (i₀ θ) (i₀ θ)
    change _ = matheronStepKernel (condDistrib f Z P θ) K_θ (x₀ θ) (i₀ θ) (v (i₀ θ)) y
    have h1 : κ_step (θ, y) = ((condDistrib f Z P θ).prod ν).map
        (fun p : E × (ι → ℝ) ↦ φ_shift ((θ, y), φ_res (θ, p))) := by
      dsimp [κ_step, κ_res]
      rw [Kernel.map_apply _ hφ_shift, Kernel.prod_apply, Kernel.id_apply, Kernel.comap_apply,
        Kernel.map_apply _ hφ_res, Kernel.prod_apply, Kernel.id_apply, Kernel.prod_apply,
        Kernel.const_apply, Measure.dirac_prod, Measure.dirac_prod]
      dsimp only
      rw [Measure.map_map hφ_res measurable_prodMk_left,
        Measure.map_map hφ_shift measurable_prodMk_left,
        Measure.map_map (hφ_shift.comp measurable_prodMk_left)
          (hφ_res.comp measurable_prodMk_left)]
      rfl
    rw [h1, matheronStepKernel]
    let g_θ : E := (K_θ + v (i₀ θ))⁻¹ •
      ∫ γ : E, ((γ (x₀ θ)).ofLp (i₀ θ) - m_meas θ) • γ ∂(condDistrib f Z P θ)
    have h_res_m : Measurable fun p : E × ℝ ↦
        p.1 - ((p.1 (x₀ θ)).ofLp (i₀ θ) + p.2 - m_meas θ) • g_θ := by fun_prop
    have h_sh_m : Measurable fun q : ℝ × E ↦ q.2 + (q.1 - m_meas θ) • g_θ := by fun_prop
    let proj_i : E × (ι → ℝ) → E × ℝ := Prod.map id (fun e : ι → ℝ ↦ e (i₀ θ))
    have hproj_i : Measurable proj_i :=
      measurable_id.prodMap (measurable_pi_apply (i₀ θ))
    have hprod_map : ((condDistrib f Z P θ).prod ν).map proj_i =
        (condDistrib f Z P θ).prod (gaussianReal 0 (v (i₀ θ)).toNNReal) := by
      have hpm := Measure.map_prod_map (condDistrib f Z P θ) ν measurable_id
        (measurable_pi_apply (i₀ θ))
      simpa [proj_i, hν_coord (i₀ θ)] using hpm.symm
    change _ = (Kernel.map (Kernel.id ×ₖ Kernel.const ℝ (Measure.map
        (fun p : E × ℝ ↦ p.1 - ((p.1 (x₀ θ)).ofLp (i₀ θ) + p.2 - m_meas θ) • g_θ)
        ((condDistrib f Z P θ).prod (gaussianReal 0 (v (i₀ θ)).toNNReal))))
        (fun q : ℝ × E ↦ q.2 + (q.1 - m_meas θ) • g_θ)) y
    rw [Kernel.map_apply _ h_sh_m, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
      Measure.dirac_prod, Measure.map_map h_sh_m measurable_prodMk_left,
      Measure.map_map (h_sh_m.comp measurable_prodMk_left) h_res_m, ← hprod_map,
      Measure.map_map ((h_sh_m.comp measurable_prodMk_left).comp h_res_m) hproj_i]
    congr 1; ext p : 1; simp [φ_shift, φ_res, g_meas, hK_eq, K_meas, m_meas, K_θ, g_θ, proj_i]
  let y₀ : Ω → ℝ := fun ω ↦ (f ω (x₀ (Z ω))).ofLp (i₀ (Z ω)) + ε ω (i₀ (Z ω))
  have hy₀_meas : AEMeasurable y₀ P := by
    let ψ : (Θ × E) × (ι → ℝ) → ℝ := fun q ↦ (q.1.2 (x₀ q.1.1)).ofLp (i₀ q.1.1) + q.2 (i₀ q.1.1)
    have hψ : Measurable ψ :=
      (hev_meas.comp measurable_fst).add
        (measurable_apply_idx measurable_snd (hi₀.comp (measurable_fst.comp measurable_fst)))
    exact hψ.comp_aemeasurable ((hZ.prodMk hf).prodMk hε_meas)
  have hZ_y₀ : AEMeasurable (fun ω ↦ (Z ω, y₀ ω)) P := hZ.prodMk hy₀_meas
  have hjoint : P.map (fun ω ↦ ((Z ω, f ω), ε ω)) = ((P.map Z) ⊗ₘ condDistrib f Z P).prod ν := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map (hZ.prodMk hf) hε_meas).1 hindep,
      compProd_map_condDistrib hZ hf]
  let swap : (Θ × E) × (ι → ℝ) → (Θ × ℝ) × E :=
    fun q ↦ ((q.1.1, (q.1.2 (x₀ q.1.1)).ofLp (i₀ q.1.1) + q.2 (i₀ q.1.1)), q.1.2)
  have hswap : Measurable swap := ((measurable_fst.comp measurable_fst).prodMk
    ((hev_meas.comp measurable_fst).add
      (measurable_apply_idx measurable_snd (hi₀.comp (measurable_fst.comp measurable_fst))))).prodMk
    (measurable_snd.comp measurable_fst)
  have hdisint_fn : ∀ {g : (Θ × ℝ) × E → ℝ≥0∞}, Measurable g →
      ∫⁻ ω, g ((Z ω, y₀ ω), f ω) ∂P =
        ∫⁻ θ, ∫⁻ p : E × (ι → ℝ),
          g ((θ, (p.1 (x₀ θ)).ofLp (i₀ θ) + p.2 (i₀ θ)), p.1)
          ∂((condDistrib f Z P θ).prod ν) ∂(P.map Z) := fun {g} hg ↦ by
    change ∫⁻ ω, (g ∘ swap) ((Z ω, f ω), ε ω) ∂P = _
    rw [← lintegral_map' (hg.comp hswap).aemeasurable ((hZ.prodMk hf).prodMk hε_meas), hjoint,
      MeasureTheory.lintegral_prod _ (hg.comp hswap).aemeasurable,
      Measure.lintegral_compProd (Measurable.lintegral_prod_right' (hg.comp hswap))]
    refine lintegral_congr fun θ ↦ ?_
    have hgm : Measurable fun p : E × (ι → ℝ) ↦
        g ((θ, (p.1 (x₀ θ)).ofLp (i₀ θ) + p.2 (i₀ θ)), p.1) :=
      hg.comp ((measurable_const.prodMk
        (((evalCoordCLM (x₀ θ) (i₀ θ)).continuous.measurable.comp measurable_fst).add
          ((measurable_pi_apply (i₀ θ)).comp measurable_snd))).prodMk measurable_fst)
    exact (MeasureTheory.lintegral_prod _ hgm.aemeasurable).symm
  have hdisint : P.map (fun ω ↦ ((Z ω, y₀ ω), f ω)) = (P.map (fun ω ↦ (Z ω, y₀ ω))) ⊗ₘ κ_step := by
    refine Measure.ext fun S (hS : MeasurableSet S) ↦ ?_
    rw [← lintegral_indicator_one hS,
      lintegral_map' (measurable_one.indicator hS).aemeasurable (hZ_y₀.prodMk hf),
      Measure.compProd_apply hS]
    have hR1 : ∫⁻ p : Θ × ℝ, κ_step p (Prod.mk p ⁻¹' S) ∂(P.map (fun ω ↦ (Z ω, y₀ ω))) =
        ∫⁻ ω, (fun q : (Θ × ℝ) × E ↦ κ_step q.1 (Prod.mk q.1 ⁻¹' S)) ((Z ω, y₀ ω), f ω) ∂P :=
      lintegral_map' (Kernel.measurable_kernel_prodMk_left hS).aemeasurable hZ_y₀
    rw [hdisint_fn (measurable_one.indicator hS), hR1,
      hdisint_fn (g := fun q : (Θ × ℝ) × E ↦ κ_step q.1 (Prod.mk q.1 ⁻¹' S))
        ((Kernel.measurable_kernel_prodMk_left hS).comp measurable_fst)]
    refine lintegral_congr_ae ?_
    filter_upwards [hcond] with θ hθ
    let S_θ : Set (ℝ × E) := {q | ((θ, q.1), q.2) ∈ S}
    have hS_θ : MeasurableSet S_θ :=
      hS.preimage ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
    let proj_i : E × (ι → ℝ) → E × ℝ := Prod.map id (fun e : ι → ℝ ↦ e (i₀ θ))
    have hproj_i : Measurable proj_i :=
      measurable_id.prodMap (measurable_pi_apply (i₀ θ))
    have hprod_map : ((condDistrib f Z P θ).prod ν).map proj_i =
        (condDistrib f Z P θ).prod (gaussianReal 0 (v (i₀ θ)).toNNReal) := by
      have hpm := Measure.map_prod_map (condDistrib f Z P θ) ν measurable_id
        (measurable_pi_apply (i₀ θ))
      simpa [proj_i, hν_coord (i₀ θ)] using hpm.symm
    let κ_θ := matheronStepKernel (condDistrib f Z P θ)
      (K θ (x₀ θ) (x₀ θ) (i₀ θ) (i₀ θ)) (x₀ θ) (i₀ θ) (v (i₀ θ))
    have hκ_θ_markov : IsMarkovKernel κ_θ := Kernel.IsMarkovKernel.map _ (by fun_prop)
    have h1 := congr_arg (fun μ' : Measure (ℝ × E) ↦ μ' S_θ)
      (condDistrib_gpStep_measure (condDistrib f Z P θ) (m θ) (K θ) hθ
        (x₀ θ) (i₀ θ) (hv (i₀ θ))).1
    change (((condDistrib f Z P θ).prod (gaussianReal 0 (v (i₀ θ)).toNNReal)).map
        fun p : E × ℝ ↦ ((p.1 (x₀ θ)).ofLp (i₀ θ) + p.2, p.1)) S_θ =
      ((((condDistrib f Z P θ).prod (gaussianReal 0 (v (i₀ θ)).toNNReal)).map
        fun p : E × ℝ ↦ (p.1 (x₀ θ)).ofLp (i₀ θ) + p.2) ⊗ₘ κ_θ) S_θ at h1
    rw [Measure.map_apply (by fun_prop) hS_θ, Measure.compProd_apply hS_θ] at h1
    have hobs_m : Measurable fun p : E × ℝ ↦ ((p.1 (x₀ θ)).ofLp (i₀ θ) + p.2, p.1) := by fun_prop
    have hL : ∫⁻ p : E × (ι → ℝ), S.indicator 1 ((θ, (p.1 (x₀ θ)).ofLp (i₀ θ) + p.2 (i₀ θ)), p.1)
          ∂((condDistrib f Z P θ).prod ν) =
        ((condDistrib f Z P θ).prod (gaussianReal 0 (v (i₀ θ)).toNNReal))
          ((fun p : E × ℝ ↦ ((p.1 (x₀ θ)).ofLp (i₀ θ) + p.2, p.1)) ⁻¹' S_θ) := by
      rw [← hprod_map, Measure.map_apply hproj_i (hS_θ.preimage hobs_m),
        ← lintegral_indicator_one ((hS_θ.preimage hobs_m).preimage hproj_i)]
      rfl
    have hR : ∫⁻ p : E × (ι → ℝ),
          κ_step (θ, (p.1 (x₀ θ)).ofLp (i₀ θ) + p.2 (i₀ θ))
            (Prod.mk (θ, (p.1 (x₀ θ)).ofLp (i₀ θ) + p.2 (i₀ θ)) ⁻¹' S)
          ∂((condDistrib f Z P θ).prod ν) =
        ∫⁻ y : ℝ, κ_θ y (Prod.mk y ⁻¹' S_θ)
          ∂(((condDistrib f Z P θ).prod (gaussianReal 0 (v (i₀ θ)).toNNReal)).map
            fun p : E × ℝ ↦ (p.1 (x₀ θ)).ofLp (i₀ θ) + p.2) := by
      rw [← hprod_map, Measure.map_map (by fun_prop) hproj_i,
        lintegral_map (Kernel.measurable_kernel_prodMk_left hS_θ) (by fun_prop)]
      refine lintegral_congr fun p ↦ ?_
      rw [hκ_eq θ hθ ((p.1 (x₀ θ)).ofLp (i₀ θ) + p.2 (i₀ θ))]; rfl
    rw [hL, hR]; exact h1
  have hθ_ae : ∀ᵐ p ∂(P.map (fun ω ↦ (Z ω, y₀ ω))),
      IsMeanCovMultiGaussianProcess (fun x (γ : E) ↦ γ x) (m p.1) (K p.1)
        (condDistrib f Z P p.1) := by
    have hfst : (P.map (fun ω ↦ (Z ω, y₀ ω))).map Prod.fst = P.map Z := by
      rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hZ_y₀]; rfl
    have hcond' : ∀ᵐ θ ∂((P.map (fun ω ↦ (Z ω, y₀ ω))).map Prod.fst),
        IsMeanCovMultiGaussianProcess (fun x (γ : E) ↦ γ x) (m θ) (K θ)
          (condDistrib f Z P θ) := hfst.symm ▸ hcond
    exact ae_of_ae_map measurable_fst.aemeasurable hcond'
  filter_upwards [condDistrib_ae_eq_of_measure_eq_compProd hZ_y₀ hf hdisint, hθ_ae]
    with ⟨θ, y⟩ hp_cd hp_θ
  rw [hp_cd, hκ_eq θ hp_θ y]
  exact (condDistrib_gpStep_measure (condDistrib f Z P θ) (m θ) (K θ) hp_θ
    (x₀ θ) (i₀ θ) (hv (i₀ θ))).2 y

/-- **Sequential Matheron conditioning theorem for `condDistrib` (deterministic query)**: if
`f : Ω → C(X, EuclideanSpace ℝ ι)` is a conditional mean-covariance Gaussian process given
`Z : Ω → Θ` with conditional mean `m` and covariance `K`, and `y₀ ω = f ω x₀ i₀ + ε ω` is a noisy
scalar observation with `ε ~ N(0, v₀)` (`0 ≤ v₀`) independent of `(Z, f)`, then `f` is a
conditional mean-covariance Gaussian process given `(Z, y₀)` with updated conditional mean
`gpStepMean` and covariance `gpStepCov`. -/
theorem isCondMeanCovGaussianProcess_step {X ι Ω Θ : Type*}
    [MetricSpace X] [CompactSpace X] [Finite ι]
    [MeasurableSpace Ω] [MeasurableSpace Θ] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → C(X, EuclideanSpace ℝ ι)} {Z : Ω → Θ}
    {m : Θ → X → EuclideanSpace ℝ ι} {K : Θ → X → X → Matrix ι ι ℝ}
    (hf : AEMeasurable f P) (hZ : AEMeasurable Z P)
    (hcond : IsCondMeanCovGaussianProcess f Z m K P)
    (x₀ : X) (i₀ : ι) {v₀ : ℝ} (hv₀ : 0 ≤ v₀)
    {ε : Ω → ℝ} (hε : HasLaw ε (gaussianReal 0 v₀.toNNReal) P)
    (hindep : IndepFun (fun ω ↦ (Z ω, f ω)) ε P) :
    IsCondMeanCovGaussianProcess f (fun ω ↦ (Z ω, f ω x₀ i₀ + ε ω))
      (fun p ↦ gpStepMean (m p.1) (K p.1) x₀ i₀ v₀ p.2)
      (fun p ↦ gpStepCov (K p.1) x₀ i₀ v₀) P := by
  let _ : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  let _ : MeasurableSpace ι := ⊤
  have : MeasurableSingletonClass ι := ⟨fun _ ↦ trivial⟩
  let εVec : Ω → ι → ℝ := fun ω _ ↦ ε ω
  have hconst_meas : Measurable (fun r : ℝ ↦ (fun _ : ι ↦ r)) :=
    Measurable.of_eval fun _ ↦ measurable_id
  exact isCondMeanCovGaussianProcess_step_measurable hf hZ hcond
    measurable_const measurable_const (v := fun _ ↦ v₀) (fun _ ↦ hv₀)
    (ε := εVec) (hconst_meas.comp_aemeasurable hε.aemeasurable) (fun _ ↦ hε)
    (hindep.comp measurable_id hconst_meas)

/-- **One-step Matheron Markov kernel disintegration**: given a probability measure `μ` on
`C(X, EuclideanSpace ℝ ι)` that is a mean-covariance multi-output Gaussian process with mean `m`
and covariance `K`, a query `(x₀, i₀)`, and noise variance `v₀ ≥ 0`, there exists a Markov kernel
`κ : Kernel ℝ C(X, EuclideanSpace ℝ ι)` disintegrating `(γ x₀ i₀ + e, γ)` over the predictive
Gaussian law `N(m x₀ i₀, K x₀ x₀ i₀ i₀ + v₀)` whose fibers `κ y` are mean-covariance multi-output
Gaussian processes with mean `gpStepMean m K x₀ i₀ v₀ y` and covariance `gpStepCov K x₀ i₀ v₀`. -/
theorem exists_gpStep_markovKernel {X ι : Type*} [MetricSpace X] [CompactSpace X] [Finite ι]
    (μ : Measure C(X, EuclideanSpace ℝ ι)) [IsProbabilityMeasure μ]
    {m : X → EuclideanSpace ℝ ι} {K : X → X → Matrix ι ι ℝ}
    (hμ : IsMeanCovMultiGaussianProcess (fun x (γ : C(X, EuclideanSpace ℝ ι)) ↦ γ x) m K μ)
    (x₀ : X) (i₀ : ι) {v₀ : ℝ} (hv₀ : 0 ≤ v₀) :
    ∃ κ : Kernel ℝ C(X, EuclideanSpace ℝ ι), IsMarkovKernel κ ∧
      (μ.prod (gaussianReal 0 v₀.toNNReal)).map
          (fun p : C(X, EuclideanSpace ℝ ι) × ℝ ↦ (p.1 x₀ i₀ + p.2, p.1)) =
        (gaussianReal (m x₀ i₀) (K x₀ x₀ i₀ i₀ + v₀).toNNReal) ⊗ₘ κ ∧
      ∀ y : ℝ, IsMeanCovMultiGaussianProcess (fun x (γ : C(X, EuclideanSpace ℝ ι)) ↦ γ x)
        (gpStepMean m K x₀ i₀ v₀ y) (gpStepCov K x₀ i₀ v₀) (κ y) := by
  cases nonempty_fintype ι
  let κ := matheronStepKernel μ (K x₀ x₀ i₀ i₀) x₀ i₀ v₀
  have hstep := condDistrib_gpStep_measure μ m K hμ x₀ i₀ hv₀
  have hlaw := hμ.map_eval_add_noise x₀ i₀ hv₀
  refine ⟨κ, Kernel.IsMarkovKernel.map _ (by fun_prop), ?_, hstep.2⟩
  simpa only [hlaw] using hstep.1

/-- **Conditional Gaussian predictive law of an adaptive noisy scalar observation**: under the
hypotheses of `isCondMeanCovGaussianProcess_step_measurable`, the regular conditional distribution
of `y₀ ω = f ω (x₀ (Z ω)) (i₀ (Z ω)) + ε ω (i₀ (Z ω))` given `Z` is `(P.map Z)`-almost everywhere
the univariate normal distribution
`gaussianReal (m θ (x₀ θ) (i₀ θ)) (K θ (x₀ θ) (x₀ θ) (i₀ θ) (i₀ θ) + v (i₀ θ)).toNNReal`. -/
theorem condDistrib_obs_step_measurable {X ι Ω Θ : Type*}
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [Finite ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace Ω] [MeasurableSpace Θ] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → C(X, EuclideanSpace ℝ ι)} {Z : Ω → Θ}
    {m : Θ → X → EuclideanSpace ℝ ι} {K : Θ → X → X → Matrix ι ι ℝ}
    (hf : AEMeasurable f P) (hZ : AEMeasurable Z P)
    (hcond : IsCondMeanCovGaussianProcess f Z m K P)
    {x₀ : Θ → X} {i₀ : Θ → ι} (hx₀ : Measurable x₀) (hi₀ : Measurable i₀)
    {v : ι → ℝ} (hv : ∀ i, 0 ≤ v i)
    {ε : Ω → ι → ℝ} (hε_meas : AEMeasurable ε P)
    (hε : ∀ i, HasLaw (fun ω ↦ ε ω i) (gaussianReal 0 (v i).toNNReal) P)
    (hindep : IndepFun (fun ω ↦ (Z ω, f ω)) ε P) :
    ∀ᵐ θ ∂(P.map Z),
      condDistrib (fun ω ↦ (f ω (x₀ (Z ω))).ofLp (i₀ (Z ω)) + ε ω (i₀ (Z ω))) Z P θ =
        gaussianReal ((m θ (x₀ θ)).ofLp (i₀ θ))
          (K θ (x₀ θ) (x₀ θ) (i₀ θ) (i₀ θ) + v (i₀ θ)).toNNReal := by
  classical
  cases nonempty_fintype ι
  have := standardBorel_continuousMap_euclidean X ι
  let E := C(X, EuclideanSpace ℝ ι)
  let ν : Measure (ι → ℝ) := P.map ε
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hε_meas).2 inferInstance
  have hν_coord : ∀ i : ι, ν.map (fun e : ι → ℝ ↦ e i) = gaussianReal 0 (v i).toNNReal := fun i ↦ by
    rw [show ν = P.map ε from rfl,
      AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply i).aemeasurable hε_meas]
    exact (hε i).map_eq
  let φ_obs : Θ × (E × (ι → ℝ)) → ℝ :=
    fun q ↦ (q.2.1 (x₀ q.1)).ofLp (i₀ q.1) + q.2.2 (i₀ q.1)
  have hφ_obs : Measurable φ_obs :=
    (measurable_eval_idx (measurable_fst.comp measurable_snd) (hx₀.comp measurable_fst)
      (hi₀.comp measurable_fst)).add
      (measurable_apply_idx (measurable_snd.comp measurable_snd) (hi₀.comp measurable_fst))
  let κ_obs : Kernel Θ ℝ := (Kernel.id ×ₖ (condDistrib f Z P ×ₖ Kernel.const Θ ν)).map φ_obs
  have : IsMarkovKernel κ_obs := Kernel.IsMarkovKernel.map _ hφ_obs
  let y₀ : Ω → ℝ := fun ω ↦ (f ω (x₀ (Z ω))).ofLp (i₀ (Z ω)) + ε ω (i₀ (Z ω))
  have hy₀_meas : AEMeasurable y₀ P := by
    have h1 : y₀ = fun ω ↦ φ_obs (Z ω, (f ω, ε ω)) := rfl
    rw [h1]
    exact hφ_obs.comp_aemeasurable (hZ.prodMk (hf.prodMk hε_meas))
  have hjoint : P.map (fun ω ↦ ((Z ω, f ω), ε ω)) = ((P.map Z) ⊗ₘ condDistrib f Z P).prod ν := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map (hZ.prodMk hf) hε_meas).1 hindep,
      compProd_map_condDistrib hZ hf]
  have hdisint : P.map (fun ω ↦ (Z ω, y₀ ω)) = (P.map Z) ⊗ₘ κ_obs := by
    refine Measure.ext fun S (hS : MeasurableSet S) ↦ ?_
    let swap : (Θ × E) × (ι → ℝ) → Θ × ℝ :=
      fun q ↦ (q.1.1, (q.1.2 (x₀ q.1.1)).ofLp (i₀ q.1.1) + q.2 (i₀ q.1.1))
    have hswap : Measurable swap :=
      (measurable_fst.comp measurable_fst).prodMk
        ((measurable_eval_idx (measurable_snd.comp measurable_fst)
            (hx₀.comp (measurable_fst.comp measurable_fst))
            (hi₀.comp (measurable_fst.comp measurable_fst))).add
          (measurable_apply_idx measurable_snd (hi₀.comp (measurable_fst.comp measurable_fst))))
    rw [← lintegral_indicator_one hS,
      lintegral_map' (measurable_one.indicator hS).aemeasurable (hZ.prodMk hy₀_meas),
      Measure.compProd_apply hS]
    change ∫⁻ ω, (S.indicator (1 : Θ × ℝ → ℝ≥0∞) ∘ swap) ((Z ω, f ω), ε ω) ∂P = _
    rw [← lintegral_map' ((measurable_one.indicator hS).comp hswap).aemeasurable
        ((hZ.prodMk hf).prodMk hε_meas),
      hjoint,
      MeasureTheory.lintegral_prod _ ((measurable_one.indicator hS).comp hswap).aemeasurable,
      Measure.lintegral_compProd (Measurable.lintegral_prod_right'
        ((measurable_one.indicator hS).comp hswap))]
    refine lintegral_congr fun θ ↦ ?_
    have hgm : Measurable fun p : E × (ι → ℝ) ↦
        S.indicator (1 : Θ × ℝ → ℝ≥0∞) (θ, (p.1 (x₀ θ)).ofLp (i₀ θ) + p.2 (i₀ θ)) :=
      (measurable_one.indicator hS).comp (measurable_const.prodMk
        (((evalCoordCLM (x₀ θ) (i₀ θ)).continuous.measurable.comp measurable_fst).add
          ((measurable_pi_apply (i₀ θ)).comp measurable_snd)))
    change ∫⁻ b : E, ∫⁻ y : ι → ℝ,
        S.indicator (1 : Θ × ℝ → ℝ≥0∞) (θ, ((b, y).1 (x₀ θ)).ofLp (i₀ θ) + (b, y).2 (i₀ θ))
        ∂ν ∂(condDistrib f Z P θ) = _
    rw [← MeasureTheory.lintegral_prod _ hgm.aemeasurable]
    have hκ_apply : κ_obs θ = ((condDistrib f Z P θ).prod ν).map
        (fun p : E × (ι → ℝ) ↦ φ_obs (θ, p)) := by
      dsimp [κ_obs]
      rw [Kernel.map_apply _ hφ_obs, Kernel.prod_apply, Kernel.id_apply, Kernel.prod_apply,
        Kernel.const_apply, Measure.dirac_prod, Measure.map_map hφ_obs measurable_prodMk_left]
      rfl
    have hSθ : MeasurableSet (Prod.mk θ ⁻¹' S) := hS.preimage measurable_prodMk_left
    have hφ_θ : Measurable (fun p : E × (ι → ℝ) ↦ φ_obs (θ, p)) :=
      hφ_obs.comp measurable_prodMk_left
    rw [hκ_apply, Measure.map_apply hφ_θ hSθ, ← lintegral_indicator_one (hSθ.preimage hφ_θ)]
    rfl
  filter_upwards [condDistrib_ae_eq_of_measure_eq_compProd hZ hy₀_meas hdisint, hcond]
    with θ hθ_cd hθ_gp
  rw [hθ_cd]
  have hκ_apply : κ_obs θ = ((condDistrib f Z P θ).prod ν).map
      (fun p : E × (ι → ℝ) ↦ φ_obs (θ, p)) := by
    dsimp [κ_obs]
    rw [Kernel.map_apply _ hφ_obs, Kernel.prod_apply, Kernel.id_apply, Kernel.prod_apply,
      Kernel.const_apply, Measure.dirac_prod, Measure.map_map hφ_obs measurable_prodMk_left]
    rfl
  let proj_i : E × (ι → ℝ) → E × ℝ := Prod.map id (fun e : ι → ℝ ↦ e (i₀ θ))
  have hproj_i : Measurable proj_i := measurable_id.prodMap (measurable_pi_apply (i₀ θ))
  have hprod_map : ((condDistrib f Z P θ).prod ν).map proj_i =
      (condDistrib f Z P θ).prod (gaussianReal 0 (v (i₀ θ)).toNNReal) := by
    have hpm := Measure.map_prod_map (condDistrib f Z P θ) ν measurable_id
      (measurable_pi_apply (i₀ θ))
    simpa [proj_i, hν_coord (i₀ θ)] using hpm.symm
  have hobs_m : Measurable fun p : E × ℝ ↦ (p.1 (x₀ θ)).ofLp (i₀ θ) + p.2 :=
    ((evalCoordCLM (x₀ θ) (i₀ θ)).continuous.measurable.comp measurable_fst).add measurable_snd
  rw [hκ_apply, show (fun p : E × (ι → ℝ) ↦ φ_obs (θ, p)) =
      (fun p : E × ℝ ↦ (p.1 (x₀ θ)).ofLp (i₀ θ) + p.2) ∘ proj_i from rfl,
    ← Measure.map_map hobs_m hproj_i, hprod_map]
  exact hθ_gp.map_eval_add_noise (x₀ θ) (i₀ θ) (hv (i₀ θ))

end CondMatheron

/-! ### 4. Non-Vacuity Witness -/

section Witness

/-- **Non-vacuity witness for continuous-path multi-output Gaussian processes and sequential
kriging updates**: on `X := Set.Icc (0 : ℝ) 1` and `ι := Fin 2`, there exist a probability
space `(Ω, P)`, a continuous-path multi-output Gaussian process
`g : Ω → C(X, EuclideanSpace ℝ (Fin 2))` with mean `0` and non-degenerate kernel `K` satisfying
`IsMeanCovMultiGaussianProcess (fun x ω ↦ g ω x) 0 K P` and `HasGaussianLaw g P`, and a
rank-1 noisy observation update (`x₀ = ⟨0, _⟩`, `i₀ = 0`, `v₀ = 1`) with strictly reduced
posterior variance `gpStepCov K x₀ 0 1 x₀ x₀ 0 0 < K x₀ x₀ 0 0`. -/
theorem exists_multiOutput_continuousPath_gp_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (g : Ω → C(Set.Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 2)))
      (K : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 → Matrix (Fin 2) (Fin 2) ℝ),
      IsMeanCovMultiGaussianProcess (fun x ω ↦ g ω x) 0 K P ∧ HasGaussianLaw g P ∧
      IsMultiCovarianceKernel (gpStepCov K ⟨0, by norm_num⟩ 0 1) ∧
      gpStepCov K ⟨0, by norm_num⟩ 0 1 ⟨0, by norm_num⟩ ⟨0, by norm_num⟩ 0 0 <
        K ⟨0, by norm_num⟩ ⟨0, by norm_num⟩ 0 0 := by
  let X := Set.Icc (0 : ℝ) 1; let Ω := EuclideanSpace ℝ (Fin 2); let P : Measure Ω := stdGaussian Ω
  let φ : X → ℝ := fun x ↦ Real.exp (-(x.val ^ 2) / 2)
  have hφ_cont : Continuous φ := by dsimp [φ]; fun_prop
  let L : Ω →L[ℝ] C(X, EuclideanSpace ℝ (Fin 2)) :=
    { toFun := fun ω ↦
        { toFun := fun x ↦ WithLp.toLp 2 fun i : Fin 2 ↦ φ x * ω i
          continuous_toFun := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦
            hφ_cont.mul continuous_const) }
      map_add' := fun u v ↦ by ext x i; exact mul_add _ _ _
      map_smul' := fun c u ↦ by ext x i; change φ x * (c * u i) = c * (φ x * u i); ring
      cont := ContinuousMap.continuous_of_continuous_uncurry _ ((PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun i ↦ (hφ_cont.comp continuous_snd).mul
          (((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).comp continuous_fst))) }
  let K : X → X → Matrix (Fin 2) (Fin 2) ℝ := fun x x' ↦
    Matrix.of fun i j : Fin 2 ↦ if i = j then φ x * φ x' else 0
  have h1_psd : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef :=
    Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_one) fun z ↦ by
      simp only [dotProduct, Matrix.mulVec, Matrix.one_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Pi.star_apply, RCLike.star_def,
        conj_trivial]
      exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  have hcov_coord : ∀ i j : Fin 2, cov[fun ω : Ω ↦ ω i, fun ω : Ω ↦ ω j; P] =
      if i = j then 1 else 0 := fun i j ↦ by
    rw [show P = multivariateGaussian (0 : Ω) 1 from multivariateGaussian_zero_one.symm,
      covariance_eval_multivariateGaussian h1_psd i j]
    simp [Matrix.one_apply]
  have hgp : IsMeanCovMultiGaussianProcess (fun x ω ↦ L ω x) 0 K P := by
    rw [isMeanCovMultiGaussianProcess_iff]
    refine ⟨⟨fun I ↦ ?_⟩, ?_, ?_⟩
    · classical
      let L_I : Ω →L[ℝ] (I → ℝ) := ContinuousLinearMap.pi fun p : I ↦
        (evalCoordCLM p.val.1 p.val.2).comp L
      rw [show (fun ω : Ω ↦ I.restrict (flattenMultiProcess (fun x ω ↦ L ω x) · ω)) = L_I from by
        ext ω p; change L ω p.val.1 p.val.2 = L_I ω p; rfl]
      exact (IsGaussian.hasGaussianLaw_id (μ := P)).map L_I
    · rintro ⟨x, i⟩; change ∫ ω : Ω, φ x * ω i ∂P = 0
      rw [integral_const_mul,
        show ∫ ω : Ω, ω i ∂P = ∫ ω : Ω, (EuclideanSpace.proj i : Ω →L[ℝ] ℝ) ω ∂P from rfl,
        (EuclideanSpace.proj i : Ω →L[ℝ] ℝ).integral_comp_id_comm
          (IsGaussian.hasGaussianLaw_id (μ := P)).integrable]
      simp [P, integral_id_stdGaussian]
    · rintro ⟨x, i⟩ ⟨x', j⟩
      change cov[fun ω : Ω ↦ φ x * ω i, fun ω : Ω ↦ φ x' * ω j; P] = K x x' i j
      rw [covariance_const_mul_left (φ x), covariance_const_mul_right (φ x'), hcov_coord i j]
      simp [K, mul_ite]
  exact ⟨Ω, inferInstance, P, inferInstance, L, K, hgp,
    (IsGaussian.hasGaussianLaw_id (μ := P)).map L,
    hgp.isMultiCovarianceKernel.gpStepCov _ _ zero_le_one, by simp [gpStepCov_apply, K, φ]⟩

end Witness

end ProbabilityTheory
