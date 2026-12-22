/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.MeasureTheory.OptimalTransport.Brenier

import PaperLib.Analysis.PDE.MongeAmpere.GradientSmoothBootstrap
import PaperLib.Analysis.PDE.MongeAmpere.InteriorHolderRegularity
import PaperLib.MeasureTheory.OptimalTransport.EntropicContractionLimit
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.Analysis.Convex.Hessian
import TauCeti.MeasureTheory.OptimalTransport.GraphPlan.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Caffarelli's Contraction Theorem for Quadratic Optimal Transport

This module proves Caffarelli's contraction theorem unconditionally under standard Lean axioms on
arbitrary finite-dimensional real inner product spaces `E` equipped with canonical Lebesgue/Haar
measure `volume`, together with its global convexity and Lipschitz gradient corollaries, base cases,
and hypothesis-sharpness counterexamples.

## Main results

* `MeasureTheory.caffarelli_contraction`: Caffarelli's global contraction estimate
  $0 \preccurlyeq \nabla^2 \varphi_0 \preccurlyeq \sqrt{\alpha / \beta}\, I$ for quadratic
  optimal transport from $\mu = e^{-V}\,dx$ ($\nabla^2 V \preccurlyeq \alpha I$, finite second
  moment) to $\nu = e^{-W}\,dy$ ($\nabla^2 W \succcurlyeq \beta I$, $\alpha, \beta > 0$).
* `MeasureTheory.caffarelli_contraction_convex_lipschitz`,
  `MeasureTheory.caffarelli_contraction_euclidean`: corollaries deriving global convexity of
  $\varphi_0$, global $\sqrt{\alpha/\beta}$-Lipschitz continuity of $\nabla \varphi_0$, and the
  `EuclideanSpace ℝ (Fin d)` specialization.
* **Base cases & sharpness**:
  * `MeasureTheory.caffarelli_contraction_dim_zero`: zero-dimensional (`Subsingleton E`) base case.
  * `MeasureTheory.caffarelli_contraction_gaussian_baseCase`: centered isotropic Gaussian base
    case $\mathcal{N}(0, \alpha^{-1} I) \to \mathcal{N}(0, \beta^{-1} I)$ attaining exact equality
    $\|\nabla^2 \varphi_0(x)\| = \sqrt{\alpha / \beta}$ when `1 ≤ d`.
  * `MeasureTheory.not_caffarelli_lipschitz_of_strictConvex_without_uniform_lower`: sharpness
    counterexample on `EuclideanSpace ℝ (Fin 1)` with $\mu = \mathcal{N}(0, 1)$ and strictly convex
    $W(y) = \sqrt{1 + \|y\|^2} + \log Z$ ($\nabla^2 W > 0$ everywhere without uniform $\beta > 0$),
    refuting global Lipschitz continuity of $\nabla \varphi_0$.

## References

* L. A. Caffarelli, *Monotonicity properties of optimal transportation and the FKG and related
  inequalities*, Comm. Math. Phys. **214** (2000), no. 3, 547–563.
* M. Fathi, N. Gozlan, and M. Prod'homme, *A proof of the Caffarelli contraction theorem via
  entropic regularization*, Calc. Var. Partial Differential Equations **59** (2020), no. 3,
  Paper 96.
* S. Chewi and A.-A. Pooladian, *An entropic generalization of Caffarelli's contraction theorem via
  covariance inequalities*, C. R. Math. Acad. Sci. Paris **361** (2023), 1471–1482, Theorem 1.
* Pablo López-Rivera, *A uniform rate of convergence for the entropic potentials in the
  quadratic Euclidean setting*, arXiv:2502.00084 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace MeasureTheory

open Filter MeasureTheory ProbabilityTheory Set
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace Topology

/-! ### 1. Private Calculus and Gaussian Helpers (Standard Lean Axioms) -/

section Helpers

private lemma convexOn_of_hessian_nonneg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {φ : E → ℝ} (hφ2 : ContDiff ℝ 2 φ)
    (hhess : ∀ y v : E, 0 ≤ ⟪fderiv ℝ (∇ φ) y v, v⟫) : ConvexOn ℝ Set.univ φ := by
  have hφ_diff : Differentiable ℝ φ := hφ2.differentiable two_ne_zero
  have hgrad_diff : Differentiable ℝ (∇ φ) :=
    ((InnerProductSpace.toDual ℝ E).symm.contDiff.comp
      (hφ2.fderiv_right (m := 1) (by norm_num))).differentiable one_ne_zero
  refine TauCeti.convexOn_of_hasFDerivAt_gradient convex_univ isOpen_univ
    (fun x _ ↦ hφ_diff x) (fun x _ ↦ (hgrad_diff x).hasFDerivAt) fun x _ v ↦ hhess x v

private lemma norm_iteratedFDeriv_two_eq_norm_fderiv_gradient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {φ : E → ℝ} (hφ2 : ContDiff ℝ 2 φ) (x : E) :
    ‖iteratedFDeriv ℝ 2 φ x‖ = ‖fderiv ℝ (∇ φ) x‖ := by
  have heq : ∇ φ = (InnerProductSpace.toDual ℝ E).symm ∘ fderiv ℝ φ := by
    ext y; simp [gradient]
  have hdiff_f : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hφ2.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  have hcomp : fderiv ℝ (∇ φ) x =
      (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (fderiv ℝ (fderiv ℝ φ) x) := by
    rw [heq, fderiv_comp x (InnerProductSpace.toDual ℝ E).symm.differentiableAt hdiff_f,
      LinearIsometryEquiv.fderiv]
  have hnorm2 : ‖fderiv ℝ (fderiv ℝ φ) x‖ = ‖iteratedFDeriv ℝ 2 φ x‖ := by
    rw [← norm_iteratedFDeriv_one (fderiv ℝ φ), norm_iteratedFDeriv_fderiv]
  rw [hcomp, ← hnorm2]
  symm
  refine ContinuousLinearMap.opNorm_eq_of_bounds (ContinuousLinearMap.opNorm_nonneg _)
    (fun v ↦ ?_) (fun N hN hv ↦ ?_)
  · change ‖(InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fderiv ℝ φ) x v)‖ ≤ _
    rw [LinearIsometryEquiv.norm_map]
    exact (fderiv ℝ (fderiv ℝ φ) x).le_opNorm v
  · refine ContinuousLinearMap.opNorm_le_bound _ hN fun v ↦ ?_
    have hv' : ‖(InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fderiv ℝ φ) x v)‖ ≤ N * ‖v‖ := hv v
    rwa [LinearIsometryEquiv.norm_map] at hv'

private lemma lipschitz_gradient_of_hessian_norm_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {φ : E → ℝ} (hφ2 : ContDiff ℝ 2 φ)
    {L : ℝ} (hhess : ∀ x : E, ‖iteratedFDeriv ℝ 2 φ x‖ ≤ L) (u v : E) :
    ‖∇ φ u - ∇ φ v‖ ≤ L * ‖u - v‖ := by
  have hfd_diff : Differentiable ℝ (∇ φ) :=
    ((InnerProductSpace.toDual ℝ E).symm.contDiff.comp
      (hφ2.fderiv_right (m := 1) (by norm_num))).differentiable one_ne_zero
  refine convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun w _ ↦ hfd_diff w)
    (fun w _ ↦ ?_) (mem_univ v) (mem_univ u)
  rw [← norm_iteratedFDeriv_two_eq_norm_fderiv_gradient hφ2 w]
  exact hhess w

private lemma integrable_rexp_neg_mul_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : E ↦ Real.exp (-b * ‖x‖ ^ 2)) volume := by
  have hc : Integrable
      (fun x : E ↦ Complex.exp (-(b : ℂ) * ‖x‖ ^ 2 + (0 : ℂ) * (⟪(0 : E), x⟫ : ℂ))) volume :=
    GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (b := (b : ℂ)) (by simpa using hb) 0 0
  refine hc.norm.congr (ae_of_all _ fun x ↦ ?_)
  simp [Complex.norm_exp, Complex.mul_re, ← Complex.ofReal_pow]

private lemma contDiff_half_mul_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (c : ℝ) :
    ContDiff ℝ ∞ (fun x : E ↦ (c / 2) * ‖x‖ ^ 2) :=
  contDiff_const.mul (contDiff_norm_sq ℝ)

private lemma gradient_half_mul_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (c : ℝ) (x : E) :
    ∇ (fun y : E ↦ (c / 2) * ‖y‖ ^ 2) x = c • x := by
  have h1 : HasFDerivAt (fun y : E ↦ (c / 2) * ‖y‖ ^ 2)
      ((InnerProductSpace.toDual ℝ E) (c • x)) x := by
    convert ((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_mul (c / 2) using 1
    ext v; simp [InnerProductSpace.toDual_apply_apply]; ring
  rw [h1.hasGradientAt.gradient, LinearIsometryEquiv.symm_apply_apply]

private lemma fderiv_gradient_half_mul_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (c : ℝ) (x : E) :
    fderiv ℝ (∇ fun y : E ↦ (c / 2) * ‖y‖ ^ 2) x = c • ContinuousLinearMap.id ℝ E := by
  have hgrad : (∇ fun y : E ↦ (c / 2) * ‖y‖ ^ 2) = fun y : E ↦ c • y :=
    funext (gradient_half_mul_norm_sq c)
  rw [hgrad]
  exact ((hasFDerivAt_id x).const_smul c).fderiv

private lemma norm_iteratedFDeriv_two_half_mul_norm_sq_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {c : ℝ} (hc : 0 ≤ c) (x : E) :
    ‖iteratedFDeriv ℝ 2 (fun y : E ↦ (c / 2) * ‖y‖ ^ 2) x‖ ≤ c := by
  have hcd2 : ContDiff ℝ 2 (fun y : E ↦ (c / 2) * ‖y‖ ^ 2) :=
    (contDiff_half_mul_norm_sq c).of_le (WithTop.coe_le_coe.mpr le_top)
  rw [norm_iteratedFDeriv_two_eq_norm_fderiv_gradient hcd2 x, fderiv_gradient_half_mul_norm_sq c x]
  exact (norm_smul_le c (ContinuousLinearMap.id ℝ E)).trans
    (by rw [Real.norm_of_nonneg hc]; exact mul_le_of_le_one_right hc ContinuousLinearMap.norm_id_le)

private lemma gradient_comp_linearIsometryEquiv {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F]
    (e : E ≃ₗᵢ[ℝ] F) {f : F → ℝ} (hf : Differentiable ℝ f) (x : E) :
    ∇ (f ∘ e) x = e.symm (∇ f (e x)) := by
  have hfd : HasFDerivAt (f ∘ e) ((InnerProductSpace.toDual ℝ F (∇ f (e x))).comp
      e.toContinuousLinearEquiv.toContinuousLinearMap) x :=
    (hf (e x)).hasGradientAt.hasFDerivAt.comp x e.hasFDerivAt
  have hgrad : HasGradientAt (f ∘ e) (e.symm (∇ f (e x))) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    convert hfd using 1
    ext v
    simp [InnerProductSpace.toDual_apply_apply, LinearIsometryEquiv.inner_map_eq_flip]
  exact hgrad.gradient

private lemma fderiv_gradient_comp_linearIsometryEquiv {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F]
    (e : E ≃ₗᵢ[ℝ] F) {f : F → ℝ} (hf : ContDiff ℝ 2 f) (x v : E) :
    fderiv ℝ (∇ (f ∘ e)) x v = e.symm (fderiv ℝ (∇ f) (e x) (e v)) := by
  have hf1 : Differentiable ℝ f := hf.differentiable two_ne_zero
  have hgrad_eq : ∇ (f ∘ e) = fun y ↦ e.symm (∇ f (e y)) :=
    funext (gradient_comp_linearIsometryEquiv e hf1)
  have hgrad_diff : Differentiable ℝ (∇ f) :=
    ((InnerProductSpace.toDual ℝ F).symm.contDiff.comp
      (hf.fderiv_right (m := 1) (by norm_num))).differentiable one_ne_zero
  have hfd : HasFDerivAt (fun y ↦ e.symm (∇ f (e y)))
      (e.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((fderiv ℝ (∇ f) (e x)).comp e.toContinuousLinearEquiv.toContinuousLinearMap)) x :=
    e.symm.hasFDerivAt.comp x ((hgrad_diff (e x)).hasFDerivAt.comp x e.hasFDerivAt)
  rw [hgrad_eq, hfd.fderiv]
  rfl

private lemma map_withDensity_linearIsometryEquiv {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F]
    [BorelSpace F] (e : E ≃ₗᵢ[ℝ] F) (g : F → ℝ≥0∞) :
    (volume.withDensity g).map e.symm = volume.withDensity (fun x ↦ g (e x)) := by
  have he_mp : MeasurePreserving e volume volume := e.measurePreserving
  ext s hs
  rw [Measure.map_apply e.symm.continuous.measurable hs,
    withDensity_apply _ (e.symm.continuous.measurable hs), withDensity_apply _ hs]
  have hpre : e.symm ⁻¹' s = e '' s := by
    ext y; simp only [Set.mem_preimage, Set.mem_image]
    exact ⟨fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩,
      fun ⟨x, hx, hxy⟩ ↦ hxy ▸ by simpa using hx⟩
  rw [hpre, ← he_mp.setLIntegral_comp_preimage_emb e.toHomeomorph.measurableEmbedding g (e '' s),
    e.injective.preimage_image s]

private lemma hasFiniteMoment_map_linearIsometryEquiv {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    (e : E ≃ₗᵢ[ℝ] F) {μ : Measure F} [IsFiniteMeasure μ] (hμ2 : TauCeti.HasFiniteMoment 2 μ) :
    TauCeti.HasFiniteMoment 2 (μ.map e.symm) := by
  have : IsFiniteMeasure (μ.map e.symm) := by
    refine ⟨?_⟩
    rw [Measure.map_apply e.symm.continuous.measurable MeasurableSet.univ, Set.preimage_univ]
    exact measure_lt_top μ Set.univ
  rw [TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top two_ne_zero ENNReal.ofNat_ne_top
    (0 : E) (μ.map e.symm)]
  rw [TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top two_ne_zero ENNReal.ofNat_ne_top
    (0 : F) μ] at hμ2
  rw [lintegral_map (f := fun y : E ↦ edist (0 : E) y ^ ENNReal.toReal 2)
    ((continuous_const.edist continuous_id).measurable.pow_const _)
    e.symm.continuous.measurable]
  convert hμ2 using 2
  ext y
  rw [show (0 : E) = e.symm (0 : F) from (map_zero e.symm).symm, e.symm.isometry.edist_eq]

private lemma memLp_id_two_of_hasFiniteMoment' {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsFiniteMeasure μ] (hμ2 : TauCeti.HasFiniteMoment 2 μ) :
    MemLp (id : E → E) 2 μ := by
  rw [TauCeti.hasFiniteMoment_def] at hμ2
  obtain ⟨x₀, hx₀⟩ := hμ2
  have hsub : MemLp (fun y : E ↦ y - x₀) 2 μ :=
    hx₀.of_eNorm_le_mul (c := 1) (continuous_id.sub continuous_const).aestronglyMeasurable
      (ae_of_all _ fun y ↦ by
        rw [eNorm_eq_self, edist_comm, eDist_eq_eNorm_sub, ENNReal.coe_one, one_mul])
  convert hsub.add (memLp_const (c := x₀) (p := 2) (μ := μ)) using 1
  ext y
  simp

private lemma local_lipschitz_exp_comp_grad {n : ℕ}
    {u V W : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ} (hL : 0 < L)
    (hu_lip : ∀ x y, ‖∇ u x - ∇ u y‖ ≤ L * ‖x - y‖)
    (hV : ContDiff ℝ ∞ V) (hW : ContDiff ℝ ∞ W) (x : EuclideanSpace ℝ (Fin n)) :
    ∃ r > 0, Metric.closedBall x r ⊆ Set.univ ∧
      ∃ Kf : ℝ≥0, LipschitzOnWith Kf (fun z ↦ Real.exp (W (∇ u z) - V z))
        (Metric.closedBall x r) := by
  refine ⟨1, one_pos, Set.subset_univ _, ?_⟩
  let B : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall x 1
  have hB_cpt : IsCompact B := isCompact_closedBall x 1
  have hgrad_lip : LipschitzOnWith L.toNNReal (∇ u) B := by
    refine LipschitzOnWith.of_dist_le_mul fun y _ z _ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hL.le]
    exact hu_lip y z
  obtain ⟨R, hR⟩ := hB_cpt.exists_bound_of_continuousOn hgrad_lip.continuousOn
  let R₀ : ℝ := max R 0
  have hW1 : ContDiff ℝ 1 W := hW.of_le (by simp)
  have hV1 : ContDiff ℝ 1 V := hV.of_le (by simp)
  obtain ⟨MW, hMW⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R₀).exists_bound_of_continuousOn
      (hW1.continuous_fderiv one_ne_zero).continuousOn
  have hW_lip : LipschitzOnWith MW.toNNReal W (Metric.closedBall 0 R₀) :=
    (convex_closedBall 0 R₀).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun y _ ↦ hW1.differentiable one_ne_zero y) fun y hy ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm]
        exact (hMW y hy).trans (Real.le_coe_toNNReal MW)
  obtain ⟨MV, hMV⟩ := hB_cpt.exists_bound_of_continuousOn
    (hV1.continuous_fderiv one_ne_zero).continuousOn
  have hV_lip : LipschitzOnWith MV.toNNReal V B :=
    (convex_closedBall x 1).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun y _ ↦ hV1.differentiable one_ne_zero y) fun y hy ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm]
        exact (hMV y hy).trans (Real.le_coe_toNNReal MV)
  have hWgrad_lip : LipschitzOnWith (MW.toNNReal * L.toNNReal) (fun z ↦ W (∇ u z)) B :=
    hW_lip.comp hgrad_lip fun z hz ↦ mem_closedBall_zero_iff.mpr
      ((hR z hz).trans (le_max_left R 0))
  have hdiff_lip : LipschitzOnWith (MW.toNNReal * L.toNNReal + MV.toNNReal)
      (fun z ↦ W (∇ u z) - V z) B :=
    hWgrad_lip.sub hV_lip
  obtain ⟨MD, hMD⟩ := hB_cpt.exists_bound_of_continuousOn hdiff_lip.continuousOn
  let M₀ : ℝ := max MD 0
  have hexp_lip : LipschitzOnWith (Real.exp M₀).toNNReal Real.exp (Metric.closedBall 0 M₀) :=
    (convex_closedBall (0 : ℝ) M₀).lipschitzOnWith_of_nnNorm_deriv_le
      (fun t _ ↦ Real.differentiable_exp t) fun t ht ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.deriv_exp, Real.norm_eq_abs,
          abs_of_pos (Real.exp_pos t), Real.coe_toNNReal _ (Real.exp_pos M₀).le]
        exact Real.exp_le_exp.mpr ((le_abs_self t).trans
          (by simpa [mem_closedBall_zero_iff, Real.norm_eq_abs] using ht))
  exact ⟨(Real.exp M₀).toNNReal * (MW.toNNReal * L.toNNReal + MV.toNNReal),
    hexp_lip.comp hdiff_lip fun z hz ↦ mem_closedBall_zero_iff.mpr
      ((hMD z hz).trans (le_max_left MD 0))⟩

end Helpers

/-! ### 2. Caffarelli's Contraction Theorem and Corollaries -/

section CaffarelliTheorem

/-- **Zero-dimensional base case**: on any `Subsingleton` real inner product space $E$, any two
probability measures $\mu, \nu$ coincide with $\delta_0$ and the constant zero potential
$\varphi_0 \equiv 0$ satisfies all conclusions of Caffarelli's contraction theorem. -/
theorem caffarelli_contraction_dim_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Subsingleton E] [MeasurableSpace E]
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (α β : ℝ) :
    ∃ φ₀ : E → ℝ, ContDiff ℝ ∞ φ₀ ∧
      TauCeti.IsKantorovichOptimalTransportMap
        (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) μ ν (∇ φ₀) ∧
      (∀ x v : E, 0 ≤ ⟪fderiv ℝ (∇ φ₀) x v, v⟫) ∧
      (∀ x : E, ‖iteratedFDeriv ℝ 2 φ₀ x‖ ≤ Real.sqrt (α / β)) := by
  refine ⟨0, contDiff_const, ?_, fun x v ↦ ?_, fun x ↦ ?_⟩
  · have eq_dirac : ∀ (m : Measure E) [IsProbabilityMeasure m], m = Measure.dirac (0 : E) :=
        fun m _ ↦ by
      ext s _
      by_cases h0 : (0 : E) ∈ s
      · have hs_univ : s = Set.univ :=
          Set.eq_univ_iff_forall.mpr fun y ↦ Subsingleton.elim y 0 ▸ h0
        rw [hs_univ, measure_univ, measure_univ]
      · have hs_empty : s = ∅ :=
          Set.eq_empty_iff_forall_notMem.mpr fun y hy ↦ h0 (Subsingleton.elim y 0 ▸ hy)
        rw [hs_empty, measure_empty, measure_empty]
    have hμ0 : μ = Measure.dirac (0 : E) := eq_dirac μ
    have hν0 : ν = Measure.dirac (0 : E) := eq_dirac ν
    have hgrad0 : ∇ (0 : E → ℝ) = fun _ ↦ (0 : E) := by ext y; simp [gradient]
    have hlaw : HasLaw (∇ (0 : E → ℝ)) ν μ := by
      rw [hgrad0]
      refine ⟨measurable_const.aemeasurable, ?_⟩
      rw [hμ0, hν0, Measure.map_dirac' measurable_const]
    refine ⟨hlaw, ?_⟩
    have hc : (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) = fun _ ↦ 0 := by
      ext z; rw [Subsingleton.elim z.1 z.2]; simp
    rw [hc, TauCeti.transportMapCost_def, lintegral_zero,
      TauCeti.transportCost_zero ⟨_, TauCeti.isCoupling_graphPlan hlaw⟩]
  · rw [Subsingleton.elim v 0, inner_zero_right]
  · rw [show (0 : E → ℝ) = fun _ ↦ (0 : ℝ) from rfl,
      iteratedFDeriv_const_of_ne (by norm_num : (2 : ℕ) ≠ 0), Pi.zero_apply, norm_zero]
    exact Real.sqrt_nonneg _

/-- **Caffarelli's Contraction Theorem** (Luis A. Caffarelli, *Monotonicity properties of optimal
transportation and the FKG and related inequalities*, Comm. Math. Phys. **214** (2000), no. 3,
547–563; see also S. Chewi and A.-A. Pooladian, *An entropic generalization of Caffarelli's
contraction theorem via covariance inequalities*, C. R. Math. Acad. Sci. Paris **361** (2023),
1471–1482, Theorem 1, and M. Fathi, N. Gozlan, and M. Prod'homme, *A proof of the Caffarelli
contraction theorem via entropic regularization*, Calc. Var. Partial Differential Equations **59**
(2020), no. 3, Paper No. 96):

In any finite-dimensional real inner product space $E$ equipped with canonical Lebesgue/Haar
measure `volume`, let $\mu = e^{-V}\,dx$ and $\nu = e^{-W}\,dy$ be Borel probability measures with
smooth ($C^\infty$) potentials $V, W : E \to \mathbb{R}$ satisfying $\nabla^2 V(x) \preccurlyeq
\alpha I$ and $\nabla^2 W(y) \succcurlyeq \beta I$ for constants $\alpha, \beta > 0$, and assume
$\mu$ has finite second moment (`TauCeti.HasFiniteMoment 2 μ`). Then there exists a smooth convex
Brenier potential $\varphi_0 : E \to \mathbb{R}$ whose gradient $\nabla \varphi_0$ is a quadratic
Kantorovich optimal transport map from $\mu$ to $\nu$ and satisfies
$$0 \preccurlyeq \nabla^2 \varphi_0(x) \preccurlyeq \sqrt{\frac{\alpha}{\beta}}\, I$$
everywhere on $E$. -/
theorem caffarelli_contraction {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {V W : E → ℝ} {μ ν : Measure E} {α β : ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (Real.exp (-V x)))
    (hν : ν = volume.withDensity fun y ↦ ENNReal.ofReal (Real.exp (-W y)))
    (hV_cd : ContDiff ℝ ∞ V) (hW_cd : ContDiff ℝ ∞ W)
    (hα : 0 < α) (hβ : 0 < β)
    (hV_hess : ∀ x v : E, ⟪fderiv ℝ (∇ V) x v, v⟫ ≤ α * ‖v‖ ^ 2)
    (hW_hess : ∀ y v : E, β * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ W) y v, v⟫)
    (hμ2 : TauCeti.HasFiniteMoment 2 μ) :
    ∃ φ₀ : E → ℝ, ContDiff ℝ ∞ φ₀ ∧
      TauCeti.IsKantorovichOptimalTransportMap
        (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) μ ν (∇ φ₀) ∧
      (∀ x v : E, 0 ≤ ⟪fderiv ℝ (∇ φ₀) x v, v⟫) ∧
      (∀ x : E, ‖iteratedFDeriv ℝ 2 φ₀ x‖ ≤ Real.sqrt (α / β)) := by
  by_cases hdim : Module.finrank ℝ E = 0
  · have : Subsingleton E := Module.finrank_zero_iff.mp hdim
    exact caffarelli_contraction_dim_zero μ ν α β
  have hn : 1 ≤ Module.finrank ℝ E := Nat.one_le_iff_ne_zero.mpr hdim
  let n : ℕ := Module.finrank ℝ E
  let e : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] E := (stdOrthonormalBasis ℝ E).repr.symm
  let V_e : EuclideanSpace ℝ (Fin n) → ℝ := V ∘ e
  let W_e : EuclideanSpace ℝ (Fin n) → ℝ := W ∘ e
  let μ_e : Measure (EuclideanSpace ℝ (Fin n)) := μ.map e.symm
  let ν_e : Measure (EuclideanSpace ℝ (Fin n)) := ν.map e.symm
  have : IsProbabilityMeasure μ_e :=
    ⟨by rw [Measure.map_apply e.symm.continuous.measurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure ν_e :=
    ⟨by rw [Measure.map_apply e.symm.continuous.measurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hμ_e : μ_e = volume.withDensity fun x ↦ ENNReal.ofReal (Real.exp (-V_e x)) := by
    dsimp only [μ_e]
    rw [hμ, map_withDensity_linearIsometryEquiv e]
    rfl
  have hν_e : ν_e = volume.withDensity fun y ↦ ENNReal.ofReal (Real.exp (-W_e y)) := by
    dsimp only [ν_e]
    rw [hν, map_withDensity_linearIsometryEquiv e]
    rfl
  have hV_e_cd : ContDiff ℝ ∞ V_e := hV_cd.comp e.contDiff
  have hW_e_cd : ContDiff ℝ ∞ W_e := hW_cd.comp e.contDiff
  have hV_e_hess : ∀ x v : EuclideanSpace ℝ (Fin n),
      ⟪fderiv ℝ (∇ V_e) x v, v⟫ ≤ α * ‖v‖ ^ 2 := fun x v ↦ by
    rw [fderiv_gradient_comp_linearIsometryEquiv e (hV_cd.of_le (by simp)) x v,
      LinearIsometryEquiv.inner_map_eq_flip, e.symm_symm, ← e.norm_map v]
    exact hV_hess (e x) (e v)
  have hW_e_hess : ∀ y v : EuclideanSpace ℝ (Fin n),
      β * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ W_e) y v, v⟫ := fun y v ↦ by
    rw [fderiv_gradient_comp_linearIsometryEquiv e (hW_cd.of_le (by simp)) y v,
      LinearIsometryEquiv.inner_map_eq_flip, e.symm_symm, ← e.norm_map v]
    exact hW_hess (e y) (e v)
  have hμ_e2 : TauCeti.HasFiniteMoment 2 μ_e := hasFiniteMoment_map_linearIsometryEquiv e hμ2
  -- Step 1: Entropic contraction limit yields a globally C^{1,1} convex Brenier potential on ℝⁿ.
  obtain ⟨u, hu_conv, hu_c1, hu_lip, hu_opt, hu_MA⟩ :=
    PaperLib.MeasureTheory.exists_brenierPotential_c11_lipschitz
      hμ_e hν_e hV_e_cd hW_e_cd hα hβ hV_e_hess hW_e_hess hμ_e2
  -- Step 2: Caffarelli's interior C^{2,α} regularity upgrades u to C^{2,α}_loc with det D²u = f.
  have hL_pos : 0 < Real.sqrt (α / β) := Real.sqrt_pos.mpr (div_pos hα hβ)
  obtain ⟨α_h, hαh_pos, hαh_lt, hu_cd2, hu_hol, hu_pd, hu_det⟩ :=
    PaperLib.MongeAmpere.contDiffOn_two_holder_of_c11_mongeAmpere hn isOpen_univ hL_pos
      hu_conv hu_c1 hu_lip (fun _ _ ↦ Real.exp_pos _)
      (fun x _ ↦ local_lipschitz_exp_comp_grad hL_pos hu_lip hV_e_cd hW_e_cd x) hu_MA
  -- Step 3: Schauder bootstrap upgrades u to C^∞ on ℝⁿ.
  have hu_cd_on : ContDiffOn ℝ ∞ u Set.univ :=
    PaperLib.MongeAmpere.contDiffOn_infty_of_mongeAmpere_exp_grad hn hαh_pos hαh_lt isOpen_univ
      hu_cd2 hu_hol hu_pd hV_e_cd hW_e_cd hu_det
  have hu_cd : ContDiff ℝ ∞ u := contDiffOn_univ.mp hu_cd_on
  -- Step 4: Transfer u back to E via φ₀ = u ∘ e.symm.
  let φ₀ : E → ℝ := u ∘ e.symm
  have hφ₀_cd : ContDiff ℝ ∞ φ₀ := hu_cd.comp e.symm.contDiff
  have hφ₀_cd2 : ContDiff ℝ 2 φ₀ := hφ₀_cd.of_le (by simp)
  have hφ₀_grad : ∀ x : E, ∇ φ₀ x = e (∇ u (e.symm x)) := fun x ↦ by
    simpa [φ₀] using gradient_comp_linearIsometryEquiv e.symm (hu_cd.differentiable (by simp)) x
  have hφ₀_hess : ∀ x v : E, 0 ≤ ⟪fderiv ℝ (∇ φ₀) x v, v⟫ := fun x v ↦ by
    rw [show fderiv ℝ (∇ φ₀) x v = e (fderiv ℝ (∇ u) (e.symm x) (e.symm v)) by
      simpa [φ₀] using fderiv_gradient_comp_linearIsometryEquiv e.symm (hu_cd.of_le (by simp)) x v,
      LinearIsometryEquiv.inner_map_eq_flip]
    by_cases hv : e.symm v = 0
    · rw [hv, map_zero, inner_zero_left]
    · exact (hu_pd (e.symm x) (Set.mem_univ _) (e.symm v) hv).le
  have hφ₀_lip : ∀ x y : E, ‖∇ φ₀ x - ∇ φ₀ y‖ ≤ Real.sqrt (α / β) * ‖x - y‖ := fun x y ↦ by
    rw [hφ₀_grad x, hφ₀_grad y, ← map_sub, e.norm_map]
    simpa [← map_sub, e.symm.norm_map] using hu_lip (e.symm x) (e.symm y)
  have hφ₀_norm2 : ∀ x : E, ‖iteratedFDeriv ℝ 2 φ₀ x‖ ≤ Real.sqrt (α / β) := fun x ↦ by
    rw [norm_iteratedFDeriv_two_eq_norm_fderiv_gradient hφ₀_cd2 x]
    have hLip : LipschitzWith (Real.sqrt (α / β)).toNNReal (∇ φ₀) := by
      refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hL_pos.le]
      exact hφ₀_lip a b
    have hle := norm_fderiv_le_of_lipschitz (𝕜 := ℝ) (x₀ := x) hLip
    rwa [Real.coe_toNNReal _ hL_pos.le] at hle
  -- Step 5: Verify quadratic Kantorovich optimality of ∇ φ₀ on E via Brenier's criterion.
  have hgrad_meas : Measurable (∇ φ₀) :=
    ((InnerProductSpace.toDual ℝ E).symm.continuous.comp
      (hφ₀_cd2.continuous_fderiv two_ne_zero)).measurable
  have hHasLaw : HasLaw (∇ φ₀) ν μ := by
    refine ⟨hgrad_meas.aemeasurable, ?_⟩
    have hfun : ∇ φ₀ = (e : EuclideanSpace ℝ (Fin n) → E) ∘ ∇ u ∘ e.symm :=
      funext hφ₀_grad
    have hu_grad_meas : Measurable (∇ u) :=
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
        ((hu_cd.of_le (by simp) : ContDiff ℝ 1 u).continuous_fderiv one_ne_zero)).measurable
    rw [hfun, ← Measure.map_map e.continuous.measurable
        (hu_grad_meas.comp e.symm.continuous.measurable),
      ← Measure.map_map hu_grad_meas e.symm.continuous.measurable]
    change (μ_e.map (∇ u)).map e = ν
    rw [hu_opt.toHasLaw.map_eq]
    dsimp only [ν_e]
    rw [Measure.map_map e.continuous.measurable e.symm.continuous.measurable]
    have hcomp : (e : EuclideanSpace ℝ (Fin n) → E) ∘ e.symm = id := by ext y; simp
    rw [hcomp, Measure.map_id]
  have hμ_memLp : MemLp (id : E → E) 2 μ := memLp_id_two_of_hasFiniteMoment' hμ2
  have hν_memLp : MemLp (id : E → E) 2 ν := by
    rw [← hHasLaw.map_eq, memLp_map_measure_iff continuous_id.aestronglyMeasurable
      hgrad_meas.aemeasurable]
    have hdom : MemLp (fun x : E ↦ ‖∇ φ₀ 0‖ + Real.sqrt (α / β) * ‖x‖) 2 μ :=
      (memLp_const _).add (hμ_memLp.norm.const_mul _)
    refine hdom.mono' hgrad_meas.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    have h1 := hφ₀_lip x 0
    rw [sub_zero] at h1
    have h2 : ‖∇ φ₀ x‖ - ‖∇ φ₀ 0‖ ≤ ‖∇ φ₀ x - ∇ φ₀ 0‖ := norm_sub_norm_le _ _
    simp only [Function.comp_apply, id_eq]
    linarith
  have hφ₀_conv : ConvexOn ℝ Set.univ φ₀ := convexOn_of_hessian_nonneg hφ₀_cd2 hφ₀_hess
  have hφ₀_opt : TauCeti.IsKantorovichOptimalTransportMap
      (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) μ ν (∇ φ₀) := by
    let u₀ : E → EReal := fun x ↦ (φ₀ x : EReal)
    have hu₀_toReal : (fun x ↦ (u₀ x).toReal) = φ₀ := funext fun x ↦ EReal.toReal_coe _
    have hconv : Convex ℝ {p : E × ℝ | u₀ p.1 ≤ p.2} := by
      intro p hp q hq a b ha hb hab
      simp only [Set.mem_ofPred_eq, u₀, EReal.coe_le_coe_iff] at hp hq ⊢
      calc φ₀ (a • p.1 + b • q.1)
          ≤ a • φ₀ p.1 + b • φ₀ q.1 := hφ₀_conv.2 trivial trivial ha hb hab
        _ ≤ a * p.2 + b * q.2 := by simp only [smul_eq_mul]; gcongr
    have hopt := TauCeti.isKantorovichOptimalTransportMap_gradient hμ_memLp hν_memLp hconv
      (fun _ ↦ EReal.coe_ne_bot _)
      (ae_of_all _ fun x ↦ ⟨EReal.coe_ne_top _, by
        rw [hu₀_toReal]; exact hφ₀_cd.differentiable (by simp) x⟩)
      (by simpa [hu₀_toReal] using hHasLaw)
    simpa [hu₀_toReal] using hopt
  exact ⟨φ₀, hφ₀_cd, hφ₀_opt, hφ₀_hess, hφ₀_norm2⟩

/-- Corollary of `MeasureTheory.caffarelli_contraction` extracting global convexity of $\varphi_0$
and global $\sqrt{\alpha / \beta}$-Lipschitz continuity of the Brenier map $\nabla \varphi_0$. -/
theorem caffarelli_contraction_convex_lipschitz {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {V W : E → ℝ} {μ ν : Measure E} {α β : ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (Real.exp (-V x)))
    (hν : ν = volume.withDensity fun y ↦ ENNReal.ofReal (Real.exp (-W y)))
    (hV_cd : ContDiff ℝ ∞ V) (hW_cd : ContDiff ℝ ∞ W)
    (hα : 0 < α) (hβ : 0 < β)
    (hV_hess : ∀ x v : E, ⟪fderiv ℝ (∇ V) x v, v⟫ ≤ α * ‖v‖ ^ 2)
    (hW_hess : ∀ y v : E, β * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ W) y v, v⟫)
    (hμ2 : TauCeti.HasFiniteMoment 2 μ) :
    ∃ φ₀ : E → ℝ, ContDiff ℝ ∞ φ₀ ∧ ConvexOn ℝ Set.univ φ₀ ∧
      TauCeti.IsKantorovichOptimalTransportMap
        (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) μ ν (∇ φ₀) ∧
      (∀ u v : E, ‖∇ φ₀ u - ∇ φ₀ v‖ ≤ Real.sqrt (α / β) * ‖u - v‖) ∧
      (∀ x v : E, 0 ≤ ⟪fderiv ℝ (∇ φ₀) x v, v⟫) ∧
      (∀ x : E, ‖iteratedFDeriv ℝ 2 φ₀ x‖ ≤ Real.sqrt (α / β)) := by
  obtain ⟨φ₀, hcd, hopt, hpos, hbound⟩ :=
    caffarelli_contraction hμ hν hV_cd hW_cd hα hβ hV_hess hW_hess hμ2
  have hcd2 : ContDiff ℝ 2 φ₀ := hcd.of_le (WithTop.coe_le_coe.mpr le_top)
  exact ⟨φ₀, hcd, convexOn_of_hessian_nonneg hcd2 hpos, hopt,
    lipschitz_gradient_of_hessian_norm_le hcd2 hbound, hpos, hbound⟩

/-- Specialization of `MeasureTheory.caffarelli_contraction` to `EuclideanSpace ℝ (Fin d)`. -/
theorem caffarelli_contraction_euclidean {d : ℕ}
    {V W : EuclideanSpace ℝ (Fin d) → ℝ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} {α β : ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (Real.exp (-V x)))
    (hν : ν = volume.withDensity fun y ↦ ENNReal.ofReal (Real.exp (-W y)))
    (hV_cd : ContDiff ℝ ∞ V) (hW_cd : ContDiff ℝ ∞ W)
    (hα : 0 < α) (hβ : 0 < β)
    (hV_hess : ∀ x v : EuclideanSpace ℝ (Fin d), ⟪fderiv ℝ (∇ V) x v, v⟫ ≤ α * ‖v‖ ^ 2)
    (hW_hess : ∀ y v : EuclideanSpace ℝ (Fin d), β * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ W) y v, v⟫)
    (hμ2 : TauCeti.HasFiniteMoment 2 μ) :
    ∃ φ₀ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ φ₀ ∧
      TauCeti.IsKantorovichOptimalTransportMap
        (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) μ ν (∇ φ₀) ∧
      (∀ x v : EuclideanSpace ℝ (Fin d), 0 ≤ ⟪fderiv ℝ (∇ φ₀) x v, v⟫) ∧
      (∀ x : EuclideanSpace ℝ (Fin d), ‖iteratedFDeriv ℝ 2 φ₀ x‖ ≤ Real.sqrt (α / β)) :=
  caffarelli_contraction hμ hν hV_cd hW_cd hα hβ hV_hess hW_hess hμ2

end CaffarelliTheorem

/-! ### 3. Base Cases and Hypothesis-Sharpness Counterexamples -/

section BaseAndSharpness

/-- **Isotropic Gaussian base case and constant sharpness** (standard Lean axioms): for centered
isotropic Gaussians $\mu = \mathcal{N}(0, \alpha^{-1} I_d)$ and $\nu = \mathcal{N}(0,
\beta^{-1} I_d)$ on `EuclideanSpace ℝ (Fin d)` ($\alpha, \beta > 0$), the quadratic potential
$\varphi_0(x) = \frac{1}{2}\sqrt{\alpha / \beta}\,\|x\|^2$ witnesses Caffarelli's theorem
unconditionally, and when `1 ≤ d` its Hessian operator norm equals $\sqrt{\alpha / \beta}$
everywhere. -/
theorem caffarelli_contraction_gaussian_baseCase {d : ℕ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    let E := EuclideanSpace ℝ (Fin d)
    let A : Matrix (Fin d) (Fin d) ℝ := α⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)
    let B : Matrix (Fin d) (Fin d) ℝ := β⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)
    let μ : Measure E := multivariateGaussian (0 : E) A
    let ν : Measure E := multivariateGaussian (0 : E) B
    let V : E → ℝ := fun x ↦ (α / 2) * ‖x‖ ^ 2 -
      Real.log ((2 * Real.pi) ^ (-(d : ℝ) / 2) * A.det ^ (-(1 : ℝ) / 2))
    let W : E → ℝ := fun y ↦ (β / 2) * ‖y‖ ^ 2 -
      Real.log ((2 * Real.pi) ^ (-(d : ℝ) / 2) * B.det ^ (-(1 : ℝ) / 2))
    let φ₀ : E → ℝ := fun x ↦ (Real.sqrt (α / β) / 2) * ‖x‖ ^ 2
    IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      (μ = volume.withDensity fun x ↦ ENNReal.ofReal (Real.exp (-V x))) ∧
      (ν = volume.withDensity fun y ↦ ENNReal.ofReal (Real.exp (-W y))) ∧
      ContDiff ℝ ∞ V ∧ ContDiff ℝ ∞ W ∧
      (∀ x v : E, ⟪fderiv ℝ (∇ V) x v, v⟫ ≤ α * ‖v‖ ^ 2) ∧
      (∀ y v : E, β * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ W) y v, v⟫) ∧
      TauCeti.HasFiniteMoment 2 μ ∧ ContDiff ℝ ∞ φ₀ ∧
      TauCeti.IsKantorovichOptimalTransportMap
        (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) μ ν (∇ φ₀) ∧
      (∀ x v : E, 0 ≤ ⟪fderiv ℝ (∇ φ₀) x v, v⟫) ∧
      (∀ x : E, ‖iteratedFDeriv ℝ 2 φ₀ x‖ ≤ Real.sqrt (α / β)) ∧
      (1 ≤ d → ∀ x : E, ‖iteratedFDeriv ℝ 2 φ₀ x‖ = Real.sqrt (α / β)) := by
  intro E A B μ ν V W φ₀
  have hA_posDef : A.PosDef := (Matrix.PosDef.one).smul (inv_pos.mpr hα)
  have hB_posDef : B.PosDef := (Matrix.PosDef.one).smul (inv_pos.mpr hβ)
  have hA_det : 0 < A.det := hA_posDef.det_pos
  have hB_det : 0 < B.det := hB_posDef.det_pos
  have hA_inv : A⁻¹ = α • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    apply Matrix.inv_eq_right_inv
    simp [A, smul_smul, hα.ne']
  have hB_inv : B⁻¹ = β • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    apply Matrix.inv_eq_right_inv
    simp [B, smul_smul, hβ.ne']
  have hμ_dens : μ = volume.withDensity fun x ↦ ENNReal.ofReal (Real.exp (-V x)) := by
    change multivariateGaussian 0 A = _
    rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hA_posDef 0]
    congr 1 with x
    rw [TauCeti.Probability.multivariateGaussianPDF_def,
      TauCeti.Probability.multivariateGaussianPDFReal_def]
    have hcoeff : 0 < (2 * Real.pi) ^ (-(d : ℝ) / 2) * A.det ^ (-(1 : ℝ) / 2) := by positivity
    have hinner : -⟪x - 0, A⁻¹.toEuclideanLin (x - 0)⟫ / 2 = -((α / 2) * ‖x‖ ^ 2) := by
      have h1 : (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin x = x := by
        change Matrix.toLpLin 2 2 (1 : Matrix (Fin d) (Fin d) ℝ) x = x
        rw [Matrix.toLpLin_one, LinearMap.id_apply]
      rw [sub_zero, hA_inv, map_smul, LinearMap.smul_apply, h1, inner_smul_right,
        real_inner_self_eq_norm_sq]
      ring
    simp only [Fintype.card_fin, V]
    rw [hinner, neg_sub, Real.exp_sub, Real.exp_log hcoeff, Real.exp_neg]
    simp only [div_eq_mul_inv]
  have hν_dens : ν = volume.withDensity fun y ↦ ENNReal.ofReal (Real.exp (-W y)) := by
    change multivariateGaussian 0 B = _
    rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hB_posDef 0]
    congr 1 with y
    rw [TauCeti.Probability.multivariateGaussianPDF_def,
      TauCeti.Probability.multivariateGaussianPDFReal_def]
    have hcoeff : 0 < (2 * Real.pi) ^ (-(d : ℝ) / 2) * B.det ^ (-(1 : ℝ) / 2) := by positivity
    have hinner : -⟪y - 0, B⁻¹.toEuclideanLin (y - 0)⟫ / 2 = -((β / 2) * ‖y‖ ^ 2) := by
      have h1 : (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin y = y := by
        change Matrix.toLpLin 2 2 (1 : Matrix (Fin d) (Fin d) ℝ) y = y
        rw [Matrix.toLpLin_one, LinearMap.id_apply]
      rw [sub_zero, hB_inv, map_smul, LinearMap.smul_apply, h1, inner_smul_right,
        real_inner_self_eq_norm_sq]
      ring
    simp only [Fintype.card_fin, W]
    rw [hinner, neg_sub, Real.exp_sub, Real.exp_log hcoeff, Real.exp_neg]
    simp only [div_eq_mul_inv]
  have hV_cd : ContDiff ℝ ∞ V := (contDiff_half_mul_norm_sq α).sub contDiff_const
  have hW_cd : ContDiff ℝ ∞ W := (contDiff_half_mul_norm_sq β).sub contDiff_const
  have hV_hess : ∀ x v : E, ⟪fderiv ℝ (∇ V) x v, v⟫ ≤ α * ‖v‖ ^ 2 := fun x v ↦ by
    have hgradV : ∇ V = ∇ (fun z : E ↦ (α / 2) * ‖z‖ ^ 2) := by
      ext z; simp [V, gradient, fderiv_sub_const]
    rw [hgradV, fderiv_gradient_half_mul_norm_sq, smul_apply,
      ContinuousLinearMap.id_apply, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq]
  have hW_hess : ∀ y v : E, β * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ W) y v, v⟫ := fun y v ↦ by
    have hgradW : ∇ W = ∇ (fun z : E ↦ (β / 2) * ‖z‖ ^ 2) := by
      ext z; simp [W, gradient, fderiv_sub_const]
    rw [hgradW, fderiv_gradient_half_mul_norm_sq, smul_apply,
      ContinuousLinearMap.id_apply, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq]
  have hμ_memLp2 : MemLp (id : E → E) 2 μ :=
    ProbabilityTheory.IsGaussian.hasGaussianLaw_id.memLp (by simp)
  have hν_memLp2 : MemLp (id : E → E) 2 ν :=
    ProbabilityTheory.IsGaussian.hasGaussianLaw_id.memLp (by simp)
  have hμ2 : TauCeti.HasFiniteMoment 2 μ := by
    rw [TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top two_ne_zero
      ENNReal.ofNat_ne_top 0 μ, ENNReal.toReal_ofNat]
    have h2 : Integrable (fun y : E ↦ ‖y‖ ^ (2 : ℝ)) μ :=
      hμ_memLp2.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
    have hlt := h2.hasFiniteIntegral
    rw [HasFiniteIntegral] at hlt
    have heq : (fun y : E ↦ edist (0 : E) y ^ (2 : ℝ)) = fun y : E ↦ ‖‖y‖ ^ (2 : ℝ)‖ₑ := by
      ext y
      simp only [edist_zero_left, eNorm_eq_nnNorm, Real.rpow_two]
      norm_cast
      simp
    exact ne_of_lt (heq ▸ hlt)
  have hφ₀_cd : ContDiff ℝ ∞ φ₀ := contDiff_half_mul_norm_sq (Real.sqrt (α / β))
  have hgrad_φ₀ : ∇ φ₀ = fun x : E ↦ Real.sqrt (α / β) • x :=
    funext (gradient_half_mul_norm_sq (Real.sqrt (α / β)))
  have hφ₀_opt : TauCeti.IsKantorovichOptimalTransportMap
      (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) μ ν (∇ φ₀) := by
    let u : E → EReal := fun x ↦ (φ₀ x : EReal)
    have hu_toReal : (fun x ↦ (u x).toReal) = φ₀ := funext fun x ↦ EReal.toReal_coe _
    have hconv_univ : ConvexOn ℝ Set.univ φ₀ :=
      convexOn_of_hessian_nonneg (hφ₀_cd.of_le (WithTop.coe_le_coe.mpr le_top)) fun x v ↦ by
        rw [fderiv_gradient_half_mul_norm_sq, smul_apply,
          ContinuousLinearMap.id_apply, inner_smul_left, RCLike.conj_to_real,
          real_inner_self_eq_norm_sq]
        exact mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
    have hconv : Convex ℝ {p : E × ℝ | u p.1 ≤ p.2} := by
      intro p hp q hq a b ha hb hab
      simp only [Set.mem_ofPred_eq, u, EReal.coe_le_coe_iff] at hp hq ⊢
      calc φ₀ (a • p.1 + b • q.1)
          ≤ a • φ₀ p.1 + b • φ₀ q.1 := hconv_univ.2 trivial trivial ha hb hab
        _ ≤ a * p.2 + b * q.2 := by simp only [smul_eq_mul]; gcongr
    have hlaw : HasLaw (∇ fun x ↦ (u x).toReal) ν μ := by
      rw [hu_toReal, hgrad_φ₀]
      refine ⟨(continuous_id.const_smul (Real.sqrt (α / β))).measurable.aemeasurable, ?_⟩
      have hmap := TauCeti.Probability.map_add_smul_multivariateGaussian (0 : E)
        hA_posDef.posSemidef (0 : E) (Real.sqrt (α / β))
      simp only [zero_add, smul_zero] at hmap
      have hscale : Real.sqrt (α / β) ^ 2 • A = B := by
        rw [Real.sq_sqrt (div_nonneg hα.le hβ.le), show A = α⁻¹ • (1 : Matrix _ _ ℝ) from rfl,
          smul_smul, show (α / β) * α⁻¹ = β⁻¹ by field_simp, show B = β⁻¹ • 1 from rfl]
      rwa [hscale] at hmap
    rw [← hu_toReal]
    exact TauCeti.isKantorovichOptimalTransportMap_gradient
      hμ_memLp2 hν_memLp2 hconv (fun _ ↦ EReal.coe_ne_bot _)
      (ae_of_all _ fun x ↦ ⟨EReal.coe_ne_top _,
        (hφ₀_cd.differentiable (by norm_num) x)⟩)
      hlaw
  refine ⟨inferInstance, inferInstance, hμ_dens, hν_dens, hV_cd, hW_cd, hV_hess, hW_hess,
    hμ2, hφ₀_cd, hφ₀_opt, fun x v ↦ ?_,
    norm_iteratedFDeriv_two_half_mul_norm_sq_le (Real.sqrt_nonneg _), fun hd x ↦ ?_⟩
  · rw [fderiv_gradient_half_mul_norm_sq, smul_apply,
      ContinuousLinearMap.id_apply, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq]
    exact mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
  · refine le_antisymm (norm_iteratedFDeriv_two_half_mul_norm_sq_le (Real.sqrt_nonneg _) x) ?_
    have hcd2 : ContDiff ℝ 2 φ₀ := hφ₀_cd.of_le (WithTop.coe_le_coe.mpr le_top)
    rw [norm_iteratedFDeriv_two_eq_norm_fderiv_gradient hcd2 x, fderiv_gradient_half_mul_norm_sq]
    let e₀ : E := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
    have he₀ : ‖e₀‖ = 1 := by
      have hsq : ‖e₀‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [e₀]
      nlinarith [norm_nonneg e₀]
    have hle := (Real.sqrt (α / β) • ContinuousLinearMap.id ℝ E).le_opNorm e₀
    rw [smul_apply, ContinuousLinearMap.id_apply, norm_smul, he₀, mul_one,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hle
    simpa [he₀] using hle

/-- **Sharpness of uniform target strong convexity $\beta > 0$** (standard Lean axioms): on
$E = \mathbb{R}^1$ (`EuclideanSpace ℝ (Fin 1)`), taking $\mu = \mathcal{N}(0, 1)$
(`V(x) = \frac{1}{2}\|x\|^2 + \frac{1}{2}\log(2\pi)`, $\nabla^2 V \le I$, finite second moment)
and the strictly convex smooth potential $W(y) = \sqrt{1 + \|y\|^2} + \log Z$
($\nabla^2 W(y) \succ 0$ everywhere, without any uniform $\beta > 0$ lower bound), **no** $C^1$
Kantorovich optimal transport map $\nabla \varphi_0$ from $\mu$ to $\nu$ can be globally
Lipschitz. -/
theorem not_caffarelli_lipschitz_of_strictConvex_without_uniform_lower :
    let E := EuclideanSpace ℝ (Fin 1)
    let V : E → ℝ := fun x ↦ ‖x‖ ^ 2 / 2 + (1 / 2 : ℝ) * Real.log (2 * Real.pi)
    let W₀ : E → ℝ := fun y ↦ Real.sqrt (1 + ‖y‖ ^ 2)
    let Z : ℝ := ∫ y : E, Real.exp (-W₀ y) ∂volume
    let W : E → ℝ := fun y ↦ W₀ y + Real.log Z
    let μ : Measure E := stdGaussian E
    let ν : Measure E := volume.withDensity fun y ↦ ENNReal.ofReal (Real.exp (-W y))
    IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      (μ = volume.withDensity fun x ↦ ENNReal.ofReal (Real.exp (-V x))) ∧
      ContDiff ℝ ∞ V ∧ ContDiff ℝ ∞ W ∧
      (∀ x v : E, ⟪fderiv ℝ (∇ V) x v, v⟫ ≤ 1 * ‖v‖ ^ 2) ∧
      (∀ y v : E, v ≠ 0 → 0 < ⟪fderiv ℝ (∇ W) y v, v⟫) ∧
      TauCeti.HasFiniteMoment 2 μ ∧
      ¬ ∃ (φ₀ : E → ℝ) (L : ℝ), ContDiff ℝ 1 φ₀ ∧
          TauCeti.IsKantorovichOptimalTransportMap
            (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) μ ν (∇ φ₀) ∧
          (∀ u v : E, ‖∇ φ₀ u - ∇ φ₀ v‖ ≤ L * ‖u - v‖) := by
  intro E V W₀ Z W μ ν
  have h1sq_pos : ∀ y : E, 0 < 1 + ‖y‖ ^ 2 := fun y ↦ by positivity
  have hW₀_cd : ContDiff ℝ ∞ W₀ := by
    have hinner : ContDiff ℝ ∞ (fun y : E ↦ 1 + ‖y‖ ^ 2) :=
      contDiff_const.add (contDiff_norm_sq ℝ)
    exact hinner.sqrt (fun y ↦ (h1sq_pos y).ne')
  have hW₀_le : ∀ y : E, ‖y‖ ≤ W₀ y := fun y ↦ by
    rw [← Real.sqrt_sq (norm_nonneg y)]
    exact Real.sqrt_le_sqrt (by linarith)
  have h1_le_W₀ : ∀ y : E, W₀ y ≤ 1 + ‖y‖ := fun y ↦ by
    rw [show W₀ y = Real.sqrt (1 + ‖y‖ ^ 2) from rfl, Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith [norm_nonneg y]⟩
  let e₁ : E ≃ᵐ (Fin 1 → ℝ) := (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm
  let e₂ : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  let e : E ≃ᵐ ℝ := e₁.trans e₂
  have he_apply : ∀ y : E, e y = y 0 := fun _ ↦ rfl
  have he_norm : ∀ y : E, ‖y‖ = |e y| := fun y ↦ by
    have hsq : ‖y‖ ^ 2 = |e y| ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, he_apply, Real.norm_eq_abs]
    nlinarith [norm_nonneg y, abs_nonneg (e y), sq_abs (e y)]
  have he_mp : MeasurePreserving e volume volume :=
    (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).comp (PiLp.volume_preserving_ofLp (Fin 1))
  have hexp_abs_real : Integrable (fun t : ℝ ↦ Real.exp (-|t|)) volume := by
    have hpos : IntegrableOn (fun t : ℝ ↦ Real.exp (-t)) (Set.Ici 0) :=
      (integrableOn_exp_neg_Ioi 0).congr_set_ae Ioi_ae_eq_Ici.symm
    have hneg : IntegrableOn (fun t : ℝ ↦ Real.exp t) (Set.Iic 0) := by
      have hmp : MeasurePreserving (fun t : ℝ ↦ -t) volume volume := Measure.measurePreserving_neg _
      have hemb : MeasurableEmbedding (fun t : ℝ ↦ -t) :=
        (Homeomorph.neg ℝ).measurableEmbedding
      have himg : Set.Iic (0 : ℝ) = (fun t : ℝ ↦ -t) ⁻¹' Set.Ici (0 : ℝ) := by ext t; simp
      rw [himg]
      simpa [Function.comp_def] using (hmp.integrableOn_comp_preimage hemb).mpr hpos
    have hunion : IntegrableOn (fun t : ℝ ↦ Real.exp (-|t|)) (Set.Iic 0 ∪ Set.Ici 0) :=
      (hneg.congr_fun (fun t ht ↦ by rw [abs_of_nonpos ht, neg_neg]) measurableSet_Iic).union
        (hpos.congr_fun (fun t ht ↦ by rw [abs_of_nonneg ht]) measurableSet_Ici)
    simpa [Iic_union_Ici, integrableOn_univ] using hunion
  have hexp_norm : Integrable (fun y : E ↦ Real.exp (-‖y‖)) volume := by
    simpa only [Function.comp_def, ← he_norm] using
      (he_mp.integrable_comp_emb e.measurableEmbedding).mpr hexp_abs_real
  have hW₀_int : Integrable (fun y : E ↦ Real.exp (-W₀ y)) volume := by
    refine hexp_norm.mono' (Real.continuous_exp.comp hW₀_cd.continuous.neg).aestronglyMeasurable
      (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (neg_le_neg (hW₀_le y))
  have hZ_pos : 0 < Z :=
    integral_pos_of_integrable_nonneg_ne_zero (Real.continuous_exp.comp hW₀_cd.continuous.neg)
      hW₀_int (fun _ ↦ (Real.exp_pos _).le) (x := 0) (Real.exp_pos _).ne'
  have hν_prob : IsProbabilityMeasure ν := by
    constructor
    rw [show ν = volume.withDensity fun y ↦ ENNReal.ofReal (Real.exp (-W y)) from rfl,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hW_int : Integrable (fun y : E ↦ Real.exp (-W y)) volume := by
      have heq : (fun y : E ↦ Real.exp (-W y)) = fun y ↦ Z⁻¹ * Real.exp (-W₀ y) := by
        ext y; simp only [W]
        rw [neg_add, Real.exp_add, Real.exp_neg (Real.log Z), Real.exp_log hZ_pos]
        ring
      rw [heq]; exact hW₀_int.const_mul _
    have hW_tot : ∫ y : E, Real.exp (-W y) ∂volume = 1 := by
      have heq : (fun y : E ↦ Real.exp (-W y)) = fun y ↦ Z⁻¹ * Real.exp (-W₀ y) := by
        ext y; simp only [W]
        rw [neg_add, Real.exp_add, Real.exp_neg (Real.log Z), Real.exp_log hZ_pos]
        ring
      rw [heq, integral_const_mul]; exact inv_mul_cancel₀ hZ_pos.ne'
    rw [← ofReal_integral_eq_lintegral_ofReal hW_int (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
      hW_tot, ENNReal.ofReal_one]
  have hμ_dens : μ = volume.withDensity fun x ↦ ENNReal.ofReal (Real.exp (-V x)) := by
    rw [show μ = stdGaussian E from rfl, TauCeti.Probability.stdGaussian_eq_withDensity_norm E]
    congr 1 with x
    have hfin : Module.finrank ℝ E = 1 := finrank_euclideanSpace_fin
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    have hpow : Real.exp (-((1 / 2 : ℝ) * Real.log (2 * Real.pi))) =
        (2 * Real.pi) ^ (-(1 : ℝ) / 2) := by
      rw [Real.rpow_def_of_pos h2pi]; ring_nf
    simp only [V, hfin, Nat.cast_one]
    rw [neg_add, Real.exp_add, hpow]
    congr 1; ring_nf
  have hV_cd : ContDiff ℝ ∞ V := by
    have hV_eq : V = fun x : E ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 + (1 / 2 : ℝ) * Real.log (2 * Real.pi) := by
      ext x; simp only [V]; ring
    rw [hV_eq]
    exact (contDiff_half_mul_norm_sq 1).add contDiff_const
  have hW_cd : ContDiff ℝ ∞ W := hW₀_cd.add contDiff_const
  have hV_hess : ∀ x v : E, ⟪fderiv ℝ (∇ V) x v, v⟫ ≤ 1 * ‖v‖ ^ 2 := fun x v ↦ by
    have hgradV : ∇ V = ∇ (fun z : E ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) := by
      ext z; simp [V, gradient, fderiv_add_const]; ring_nf
    rw [hgradV, fderiv_gradient_half_mul_norm_sq, smul_apply,
      ContinuousLinearMap.id_apply, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq]
  have hW_hess : ∀ y v : E, v ≠ 0 → 0 < ⟪fderiv ℝ (∇ W) y v, v⟫ := fun y v hv ↦ by
    let g : E → ℝ := fun z ↦ 1 + ‖z‖ ^ 2
    have hg_pos : ∀ z : E, 0 < g z := h1sq_pos
    have hg_grad : ∀ z : E, ∇ g z = (2 : ℝ) • z := fun z ↦ by
      have h1 : HasFDerivAt g ((InnerProductSpace.toDual ℝ E) ((2 : ℝ) • z)) z := by
        convert ((hasStrictFDerivAt_norm_sq z).hasFDerivAt).const_add 1 using 1
        ext w; simp [InnerProductSpace.toDual_apply_apply]
      rw [h1.hasGradientAt.gradient, LinearIsometryEquiv.symm_apply_apply]
    have hgrad_W : ∇ W = fun z : E ↦ (g z) ^ (-(1 / 2 : ℝ)) • z := by
      funext z
      have hW_eq : W = fun w ↦ Real.sqrt (g w) + Real.log Z := rfl
      have hg_fderiv : HasFDerivAt g ((InnerProductSpace.toDual ℝ E) ((2 : ℝ) • z)) z := by
        have h := ((hasStrictFDerivAt_norm_sq z).hasFDerivAt).const_add 1
        convert h using 1; ext w; simp [InnerProductSpace.toDual_apply_apply]
      have hsqrt_fderiv : HasFDerivAt W
          ((1 / (2 * Real.sqrt (g z))) • ((InnerProductSpace.toDual ℝ E) ((2 : ℝ) • z))) z :=
        (hg_fderiv.sqrt (hg_pos z).ne').add_const (Real.log Z)
      have hgrad_at : HasGradientAt W ((g z) ^ (-(1 / 2 : ℝ)) • z) z := by
        rw [hasGradientAt_iff_hasFDerivAt]
        convert hsqrt_fderiv using 1
        ext w
        simp only [smul_apply, InnerProductSpace.toDual_apply_apply,
          inner_smul_left, RCLike.conj_to_real, smul_eq_mul]
        rw [Real.sqrt_eq_rpow, Real.rpow_neg (hg_pos z).le]
        ring
      exact hgrad_at.gradient
    have hpow_fd : HasFDerivAt (fun z : E ↦ (g z) ^ (-(1 / 2 : ℝ)))
        ((-(1 / 2 : ℝ) * (g y) ^ (-(1 / 2 : ℝ) - 1)) •
          ((InnerProductSpace.toDual ℝ E) ((2 : ℝ) • y))) y := by
      have hg_fd : HasFDerivAt g ((InnerProductSpace.toDual ℝ E) ((2 : ℝ) • y)) y := by
        convert ((hasStrictFDerivAt_norm_sq y).hasFDerivAt).const_add 1 using 1
        ext w; simp [InnerProductSpace.toDual_apply_apply]
      exact hg_fd.rpow_const (Or.inl (hg_pos y).ne')
    have hfd_gradW : HasFDerivAt (∇ W)
        ((g y) ^ (-(1 / 2 : ℝ)) • ContinuousLinearMap.id ℝ E +
          ((-(1 / 2 : ℝ) * (g y) ^ (-(1 / 2 : ℝ) - 1)) •
            ((InnerProductSpace.toDual ℝ E) ((2 : ℝ) • y))).smulRight y) y := by
      rw [hgrad_W]
      exact hpow_fd.smul (hasFDerivAt_id y)
    rw [hfd_gradW.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, InnerProductSpace.toDual_apply_apply,
      inner_add_left, inner_smul_left, RCLike.conj_to_real, smul_eq_mul,
      real_inner_self_eq_norm_sq]
    have hcs : ⟪y, v⟫ ^ 2 ≤ ‖y‖ ^ 2 * ‖v‖ ^ 2 := by
      simpa [mul_pow] using pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm y v) 2
    have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
    have hgy_pos : 0 < g y := hg_pos y
    have hpow_eq : (g y) ^ (-(1 / 2 : ℝ) - 1) * g y = (g y) ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_add_one hgy_pos.ne']; ring_nf
    have hrpow_pos : 0 < (g y) ^ (-(1 / 2 : ℝ) - 1) := Real.rpow_pos_of_pos hgy_pos _
    have hrew : (g y) ^ (-(1 / 2 : ℝ)) * ‖v‖ ^ 2 +
        -(1 / 2 : ℝ) * (g y) ^ (-(1 / 2 : ℝ) - 1) * (2 * ⟪y, v⟫) * ⟪y, v⟫ =
        (g y) ^ (-(1 / 2 : ℝ) - 1) * (g y * ‖v‖ ^ 2 - ⟪y, v⟫ ^ 2) := by
      calc (g y) ^ (-(1 / 2 : ℝ)) * ‖v‖ ^ 2 +
            -(1 / 2 : ℝ) * (g y) ^ (-(1 / 2 : ℝ) - 1) * (2 * ⟪y, v⟫) * ⟪y, v⟫
          = ((g y) ^ (-(1 / 2 : ℝ) - 1) * g y) * ‖v‖ ^ 2 -
              (g y) ^ (-(1 / 2 : ℝ) - 1) * ⟪y, v⟫ ^ 2 := by rw [hpow_eq]; ring
        _ = (g y) ^ (-(1 / 2 : ℝ) - 1) * (g y * ‖v‖ ^ 2 - ⟪y, v⟫ ^ 2) := by ring
    rw [hrew]
    refine mul_pos hrpow_pos ?_
    dsimp only [g]
    nlinarith
  have hμ_memLp2 : MemLp (id : E → E) 2 μ :=
    ProbabilityTheory.IsGaussian.hasGaussianLaw_id.memLp (by simp)
  have hμ2 : TauCeti.HasFiniteMoment 2 μ := by
    rw [TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top two_ne_zero
      ENNReal.ofNat_ne_top 0 μ, ENNReal.toReal_ofNat]
    have h2 : Integrable (fun y : E ↦ ‖y‖ ^ (2 : ℝ)) μ :=
      hμ_memLp2.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
    have hlt := h2.hasFiniteIntegral
    rw [HasFiniteIntegral] at hlt
    have heq : (fun y : E ↦ edist (0 : E) y ^ (2 : ℝ)) = fun y : E ↦ ‖‖y‖ ^ (2 : ℝ)‖ₑ := by
      ext y
      simp only [edist_zero_left, eNorm_eq_nnNorm, Real.rpow_two]
      norm_cast
      simp
    exact ne_of_lt (heq ▸ hlt)
  refine ⟨inferInstance, hν_prob, hμ_dens, hV_cd, hW_cd, hV_hess, hW_hess, hμ2, ?_⟩
  rintro ⟨φ₀, L, hφ₀_cd, hφ₀_opt, hlip⟩
  let L₀ : ℝ := max L 0
  have hL₀_nn : 0 ≤ L₀ := le_max_right L 0
  have hgrowth : ∀ x : E, ‖∇ φ₀ x‖ ≤ ‖∇ φ₀ 0‖ + L₀ * ‖x‖ := fun x ↦ by
    have h1 := hlip x 0
    rw [sub_zero] at h1
    have h2 : ‖∇ φ₀ x‖ - ‖∇ φ₀ 0‖ ≤ ‖∇ φ₀ x - ∇ φ₀ 0‖ := norm_sub_norm_le _ _
    have h3 : L * ‖x‖ ≤ L₀ * ‖x‖ := mul_le_mul_of_nonneg_right (le_max_left L 0) (norm_nonneg x)
    linarith
  have hmap_eq : Measure.map (∇ φ₀) μ = ν := hφ₀_opt.toHasLaw.map_eq
  have hgrad_cont : Continuous (∇ φ₀) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hφ₀_cd.continuous_fderiv one_ne_zero)
  have hlint_eq : ∫⁻ y : E, ENNReal.ofReal (Real.exp (2 * ‖y‖)) ∂ν =
      ∫⁻ x : E, ENNReal.ofReal (Real.exp (2 * ‖∇ φ₀ x‖)) ∂μ := by
    rw [← hmap_eq, lintegral_map (by fun_prop) hgrad_cont.measurable]
  have hrhs_lt : ∫⁻ x : E, ENNReal.ofReal (Real.exp (2 * ‖∇ φ₀ x‖)) ∂μ < ⊤ := by
    rw [hμ_dens, lintegral_withDensity_eq_lintegral_mul₀ (by fun_prop) (by fun_prop)]
    let C : ℝ := (2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (2 * ‖∇ φ₀ 0‖ + 4 * L₀ ^ 2)
    have hint_dom : Integrable (fun x : E ↦ C * Real.exp (-‖x‖ ^ 2 / 4)) volume := by
      have h1 := integrable_rexp_neg_mul_norm_sq (E := E) (b := (1 / 4 : ℝ)) (by norm_num)
      convert h1.const_mul C using 2; ring_nf
    have hpt : ∀ x : E,
        ENNReal.ofReal (Real.exp (-V x)) * ENNReal.ofReal (Real.exp (2 * ‖∇ φ₀ x‖)) ≤
          ENNReal.ofReal (C * Real.exp (-‖x‖ ^ 2 / 4)) := fun x ↦ by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      refine ENNReal.ofReal_le_ofReal ?_
      have hV_id : Real.exp (-V x) =
          (2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2) := by
        have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
        have hpow : Real.exp (-((1 / 2 : ℝ) * Real.log (2 * Real.pi))) =
            (2 * Real.pi) ^ (-(1 : ℝ) / 2) := by
          rw [Real.rpow_def_of_pos h2pi]; ring_nf
        simp only [V]; rw [neg_add, Real.exp_add, hpow]; ring_nf
      have hcs : 2 * L₀ * ‖x‖ ≤ 4 * L₀ ^ 2 + ‖x‖ ^ 2 / 4 := by
        nlinarith [sq_nonneg (‖x‖ / 2 - 2 * L₀)]
      have hexp_le : Real.exp (-V x + 2 * ‖∇ φ₀ x‖) ≤
          Real.exp (-V x) * Real.exp (2 * ‖∇ φ₀ 0‖ + 4 * L₀ ^ 2 + ‖x‖ ^ 2 / 4) := by
        rw [Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
        linarith [hgrowth x]
      have hexp_prod :
          Real.exp (-‖x‖ ^ 2 / 2) * Real.exp (2 * ‖∇ φ₀ 0‖ + 4 * L₀ ^ 2 + ‖x‖ ^ 2 / 4) =
            Real.exp (2 * ‖∇ φ₀ 0‖ + 4 * L₀ ^ 2) * Real.exp (-‖x‖ ^ 2 / 4) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      calc Real.exp (-V x + 2 * ‖∇ φ₀ x‖)
          ≤ Real.exp (-V x) * Real.exp (2 * ‖∇ φ₀ 0‖ + 4 * L₀ ^ 2 + ‖x‖ ^ 2 / 4) := hexp_le
        _ = ((2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2)) *
              Real.exp (2 * ‖∇ φ₀ 0‖ + 4 * L₀ ^ 2 + ‖x‖ ^ 2 / 4) := by rw [hV_id]
        _ = C * Real.exp (-‖x‖ ^ 2 / 4) := by dsimp only [C]; rw [mul_assoc, hexp_prod]; ring
    refine (lintegral_mono hpt).trans_lt ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hint_dom (ae_of_all _ fun _ ↦ by positivity)]
    exact ENNReal.ofReal_lt_top
  have hlhs_top : ∫⁻ y : E, ENNReal.ofReal (Real.exp (2 * ‖y‖)) ∂ν = ⊤ := by
    let S : Set E := e ⁻¹' Set.Ici (1 : ℝ)
    have hS_meas : MeasurableSet S := measurableSet_Ici.preimage e.measurable
    have hS_vol : volume S = ⊤ := by
      dsimp only [S]
      rw [he_mp.measure_preimage measurableSet_Ici.nullMeasurableSet]
      refine top_unique ?_
      rw [le_iff_lt_or_eq]
      by_contra hlt
      have hne : (volume : Measure ℝ) (Set.Ici 1) < ⊤ :=
        lt_top_iff_ne_top.mpr fun h ↦ hlt (Or.inr h.symm)
      obtain ⟨N, hN⟩ := exists_nat_gt ((volume : Measure ℝ) (Set.Ici 1)).toReal
      have hsub : Set.Ico (1 : ℝ) (1 + N) ⊆ Set.Ici 1 := fun t ht ↦ ht.1
      have hvol_le := measure_mono (μ := (volume : Measure ℝ)) hsub
      rw [Real.volume_Ico, show (1 + (N : ℝ)) - 1 = N by ring] at hvol_le
      have hreal := ENNReal.toReal_mono hne.ne hvol_le
      rw [ENNReal.toReal_ofReal (Nat.cast_nonneg N)] at hreal
      linarith
    have hpt_S : ∀ y ∈ S, ENNReal.ofReal Z⁻¹ ≤
        ENNReal.ofReal (Real.exp (-W y)) * ENNReal.ofReal (Real.exp (2 * ‖y‖)) := fun y hy ↦ by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      refine ENNReal.ofReal_le_ofReal ?_
      have hexp_eq : -W y + 2 * ‖y‖ = (-Real.log Z) + (2 * ‖y‖ - W₀ y) := by
        dsimp only [W]; ring
      have hW_id : Real.exp (-W y + 2 * ‖y‖) = Z⁻¹ * Real.exp (2 * ‖y‖ - W₀ y) := by
        rw [hexp_eq, Real.exp_add, Real.exp_neg (Real.log Z), Real.exp_log hZ_pos]
      have hy1 : 1 ≤ ‖y‖ := by
        rw [he_norm y]; exact le_trans (Set.mem_Ici.mp hy) (le_abs_self _)
      have hge1 : 1 ≤ Real.exp (2 * ‖y‖ - W₀ y) :=
        Real.one_le_exp (by linarith [h1_le_W₀ y, hy1])
      rw [hW_id]
      exact le_mul_of_one_le_right (inv_pos.mpr hZ_pos).le hge1
    have hmono : ∫⁻ _ in S, ENNReal.ofReal Z⁻¹ ∂volume ≤
        ∫⁻ y : E, ENNReal.ofReal (Real.exp (2 * ‖y‖)) ∂ν := by
      rw [show ν = volume.withDensity fun y ↦ ENNReal.ofReal (Real.exp (-W y)) from rfl,
        lintegral_withDensity_eq_lintegral_mul₀ (by fun_prop) (by fun_prop)]
      exact (setLIntegral_mono_ae' hS_meas (ae_of_all _ hpt_S)).trans
        (setLIntegral_le_lintegral S _)
    rw [setLIntegral_const, hS_vol,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (inv_pos.mpr hZ_pos)).ne'] at hmono
    exact top_unique hmono
  rw [hlhs_top] at hlint_eq
  exact absurd hlint_eq.symm hrhs_lt.ne

end BaseAndSharpness

end MeasureTheory
