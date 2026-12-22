/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import TauCeti.MeasureTheory.Function.MetricDerivative.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Brenier
public import TauCeti.MeasureTheory.OptimalTransport.ContinuityEquation.Endpoint
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Space
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.TangentSpace
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.WeakConvergence

import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Multilinear.Curry
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.BumpFunction.DerivativeApproximation
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Basic
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Bilinear
import TauCeti.MeasureTheory.Integral.Measurable
import TauCeti.MeasureTheory.OptimalTransport.ContinuityEquation.BenamouBrenier

/-!
# Second-Order Taylor Remainder, Countable `C¹`-Dense Test Functions, and Speed Bounds

This module establishes analytic prerequisites for first-order Wasserstein differentiability along
absolutely continuous curves in `TauCeti.WassersteinSpace 2 E`:

1. **Second-order Taylor remainder bound
   (`MeasureTheory.exists_abs_sub_fderiv_le_mul_norm_sq`)**: every compactly supported `C²`
   function `φ : E → ℝ` on a real normed space satisfies
   `|φ y - φ x - fderiv ℝ φ x (y - x)| ≤ C * ‖y - x‖ ^ 2` globally for some `C ≥ 0`.
2. **Countable `C¹`-dense family in `C_c^∞(E)`
   (`MeasureTheory.exists_seq_contDiff_hasCompactSupport_dense_fderiv`,
   `MeasureTheory.exists_seq_contDiff_hasCompactSupport_dense_gradient`)**: on a
   finite-dimensional real normed or inner product space, there is a countable sequence of smooth
   compactly supported functions whose Fréchet derivatives (respectively gradients) uniformly
   approximate that of every `φ ∈ C_c^∞(E)`.
3. **Time-reparametrized Benamou–Brenier speed bounds (AGS08, Theorem 8.3.1)**
   (`MeasureTheory.edist_le_lintegral_eLpNorm_of_isContinuityEquation`,
   `MeasureTheory.ae_metricDerivative_le_eLpNorm_of_isContinuityEquation`): by an absolutely
   continuous time reparametrization reducing to
   `TauCeti.IsContinuityEquation.wassersteinEDist_rpow_le`,
   `edist (μ s) (μ u) ≤ ∫⁻ r in Ioo s u, ‖v r‖_{L²(μ r)}` without requiring `L²` integrability in
   time, and consequently `|μ'|(t) ≤ ‖v t‖_{L²(μ t)}` for almost every `t ∈ (a, b)`.

## Main declarations

* `MeasureTheory.exists_abs_sub_fderiv_le_mul_norm_sq`
* `MeasureTheory.exists_seq_contDiff_hasCompactSupport_dense_fderiv`,
  `MeasureTheory.exists_seq_contDiff_hasCompactSupport_dense_gradient`
* `MeasureTheory.edist_le_lintegral_eLpNorm_of_isContinuityEquation`
* `MeasureTheory.ae_metricDerivative_le_eLpNorm_of_isContinuityEquation`

## References

* Nicholas Karris, Evangelos A. Nikitopoulos, Ioannis G. Kevrekidis, Seungjoon Lee, Alexander
  Cloninger, *Using Linearized Optimal Transport to Predict the Evolution of Stochastic Particle
  Systems*, arXiv:2408.01857 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology Metric ContinuousLinearMap
open scoped ENNReal NNReal Interval Gradient RealInnerProductSpace Convolution ContDiff

namespace MeasureTheory

/-! ### Second-order Taylor bound for compactly supported `C²` functions -/

/-- **Second-order Taylor remainder bound.** Every compactly supported `C²` real-valued function on
a real normed space satisfies `|φ y - φ x - Dφ(x)(y - x)| ≤ C ‖y - x‖²` globally for some `C ≥ 0`.
-/
theorem exists_abs_sub_fderiv_le_mul_norm_sq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ x y : E, |φ y - φ x - fderiv ℝ φ x (y - x)| ≤ C * ‖y - x‖ ^ 2 := by
  have hDf : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (m := 1) (by norm_num)
  have hD2c : Continuous (fderiv ℝ (fderiv ℝ φ)) := hDf.continuous_fderiv one_ne_zero
  obtain ⟨C, hC⟩ := hD2c.bounded_above_of_compact_support ((hφc.fderiv ℝ).fderiv ℝ)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hDlip (x z : E) : ‖fderiv ℝ φ z - fderiv ℝ φ x‖ ≤ C * ‖z - x‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun p _ ↦ hDf.differentiable one_ne_zero p) (fun p _ ↦ hC p)
      convex_univ (mem_univ x) (mem_univ z)
  refine ⟨C, hC0, fun x y ↦ ?_⟩
  let g : E → ℝ := fun z ↦ φ z - φ x - fderiv ℝ φ x (z - x)
  have hgderiv (z : E) : HasFDerivAt g (fderiv ℝ φ z - fderiv ℝ φ x) z := by
    have h1 : HasFDerivAt (fun z ↦ φ z - φ x) (fderiv ℝ φ z) z :=
      (hφ.differentiable (by norm_num) z).hasFDerivAt.sub_const (φ x)
    have h2 : HasFDerivAt (fun z ↦ fderiv ℝ φ x (z - x))
        ((fderiv ℝ φ x).comp (ContinuousLinearMap.id ℝ E)) z :=
      (fderiv ℝ φ x).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const x)
    rw [ContinuousLinearMap.comp_id] at h2
    exact h1.sub h2
  have hgbnd (z : E) (hz : z ∈ closedBall x ‖y - x‖) : ‖fderiv ℝ g z‖ ≤ C * ‖y - x‖ := by
    rw [(hgderiv z).fderiv]
    exact (hDlip x z).trans <|
      mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.1 hz) hC0
  have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun z _ ↦ (hgderiv z).differentiableAt) hgbnd
    (convex_closedBall x ‖y - x‖)
    (mem_closedBall_self (norm_nonneg _)) (mem_closedBall_iff_norm.2 le_rfl)
  have hgx : g x = 0 := by simp [g]
  rw [hgx, sub_zero, Real.norm_eq_abs] at hmv
  calc |φ y - φ x - fderiv ℝ φ x (y - x)| = |g y| := rfl
    _ ≤ C * ‖y - x‖ * ‖y - x‖ := by simpa only [sub_zero, norm_sub_rev] using hmv
    _ = C * ‖y - x‖ ^ 2 := by ring

/-! ### Countable `C¹`-dense family of smooth compactly supported test functions -/

/-- **Countable `C¹`-dense subset of `C_c^∞(E)`.** On a finite-dimensional real normed space
admitting smooth bump functions, there exists a countable sequence of smooth compactly supported
functions whose Fréchet derivatives uniformly approximate the Fréchet derivative of every smooth
compactly supported function. -/
theorem exists_seq_contDiff_hasCompactSupport_dense_fderiv
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [HasContDiffBump E] :
    ∃ ψ : ℕ → E → ℝ,
      (∀ n, ContDiff ℝ (⊤ : ℕ∞) (ψ n) ∧ HasCompactSupport (ψ n)) ∧
      ∀ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        ∀ ε > 0, ∃ n, ∀ x, ‖fderiv ℝ (ψ n) x - fderiv ℝ φ x‖ ≤ ε := by
  classical
  let _ : MeasurableSpace E := borel E
  let _ : BorelSpace E := ⟨rfl⟩
  let μH : Measure E := Measure.addHaar
  let K : ℕ → Set E := fun R ↦ closedBall (0 : E) ((R : ℝ) + 1)
  have hK_cpt (R : ℕ) : IsCompact (K R) := isCompact_closedBall 0 ((R : ℝ) + 1)
  have hK_inst (R : ℕ) : CompactSpace (K R) := isCompact_iff_compactSpace.1 (hK_cpt R)
  have hK_sep (R : ℕ) : TopologicalSpace.SeparableSpace C(K R, ℝ) := inferInstance
  choose g hg using fun R : ℕ ↦ TopologicalSpace.exists_dense_seq C(K R, ℝ)
  let ext : (R : ℕ) → C(K R, ℝ) → E → ℝ := fun R f x ↦
    if hx : x ∈ K R then f ⟨x, hx⟩ else 0
  have hext_supp (R : ℕ) (f : C(K R, ℝ)) : HasCompactSupport (ext R f) :=
    HasCompactSupport.of_support_subset_isCompact (hK_cpt R) fun x hx ↦ by
      by_contra h
      exact hx (by simp only [ext, dite_eq_right_iff]; intro hx'; exact (h hx').elim)
  have hext_int (R : ℕ) (f : C(K R, ℝ)) : Integrable (ext R f) μH := by
    have hcont : ContinuousOn (ext R f) (K R) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have heq : (K R).domRestrict (ext R f) = f := by
        ext ⟨x, hx⟩
        simp [ext, hx]
      rw [heq]
      exact f.continuous
    have hind : ext R f = (K R).indicator (ext R f) := by
      ext x
      by_cases hx : x ∈ K R
      · simp [indicator_of_mem hx]
      · simp [ext, hx]
    have hm : AEStronglyMeasurable (ext R f) μH := by
      rw [hind]
      exact (aestronglyMeasurable_indicator_iff measurableSet_closedBall).2
        (hcont.aestronglyMeasurable measurableSet_closedBall)
    obtain ⟨B, hB⟩ := (isCompact_univ : IsCompact (univ : Set (K R))).exists_bound_of_continuousOn
      f.continuous.continuousOn
    refine ((integrableOn_const (hs := (hK_cpt R).measure_lt_top.ne)
      (C := max B 0)).integrable_indicator measurableSet_closedBall).mono' hm
      (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ K R
    · rw [indicator_of_mem hx]
      simpa only [ext, dite_eq_left hx] using (hB ⟨x, hx⟩ (mem_univ _)).trans (le_max_left _ _)
    · simp [ext, hx]
  let ρ : ℕ → ContDiffBump (0 : E) := ContDiffBump.shrinking one_pos
  let Φ : ℕ × ℕ × ℕ → E → ℝ := fun ⟨R, m, j⟩ ↦
    (ρ m).normed μH ⋆[lsmul ℝ ℝ, μH] ext R (g R j)
  let ψ : ℕ → E → ℝ := fun n ↦
    Φ ((Nat.unpair n).1, (Nat.unpair (Nat.unpair n).2).1, (Nat.unpair (Nat.unpair n).2).2)
  have hΦ_smooth (R m j : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (Φ (R, m, j)) :=
    (ρ m).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
      (ρ m).contDiff_normed (hext_int R (g R j)).locallyIntegrable
  have hΦ_supp (R m j : ℕ) : HasCompactSupport (Φ (R, m, j)) :=
    (ρ m).hasCompactSupport_normed.convolution (lsmul ℝ ℝ) (hext_supp R (g R j))
  refine ⟨ψ, fun n ↦ ⟨hΦ_smooth _ _ _, hΦ_supp _ _ _⟩, fun φ hφ hφc ε hε ↦ ?_⟩
  obtain ⟨r, hr⟩ := hφc.isBounded.subset_closedBall (0 : E)
  let R : ℕ := Nat.ceil (max r 0)
  have hφK : tsupport φ ⊆ K R := hr.trans <| closedBall_subset_closedBall <| by
    have : r ≤ (R : ℝ) := (le_max_left r 0).trans (Nat.le_ceil _)
    linarith
  let φK : C(K R, ℝ) := ⟨fun x ↦ φ x.val, hφ.continuous.comp continuous_subtypeVal⟩
  have hφ_ext : ext R φK = φ := by
    ext x
    by_cases hx : x ∈ K R
    · simp [ext, hx, φK]
    · simp only [ext, hx, ↓reduceDIte]
      exact (image_eq_zero_of_notMem_tsupport fun h ↦ hx (hφK h)).symm
  -- Step 1: mollification approximates `φ` uniformly in the `C¹` seminorm.
  have hiter := hφc.tendstoUniformly_iteratedFDeriv_normed_convolution (μ := μH) hφ
    (ContDiffBump.tendsto_rOut_shrinking one_pos) (k := 1) (by simp)
  have hconv_fderiv : ∃ m : ℕ, ∀ x : E,
      ‖fderiv ℝ ((ρ m).normed μH ⋆[lsmul ℝ ℝ, μH] φ) x - fderiv ℝ φ x‖ < ε / 2 := by
    obtain ⟨m, hm⟩ := (Metric.tendstoUniformly_iff.1 hiter (ε / 2) (half_pos hε)).exists
    refine ⟨m, fun x ↦ ?_⟩
    have h1 := hm x
    rw [dist_comm, dist_eq_norm] at h1
    have heq (u : E → ℝ) : fderiv ℝ u x =
        continuousMultilinearCurryFin1 ℝ E ℝ (iteratedFDeriv ℝ 1 u x) := by
      ext v
      simp [continuousMultilinearCurryFin1_apply, iteratedFDeriv_one_apply]
    rw [heq, heq, ← map_sub, LinearIsometryEquiv.norm_map]
    exact h1
  obtain ⟨m, hm⟩ := hconv_fderiv
  -- Step 2: approximate `φK` uniformly on `K R` by `g R j` and transfer via
  -- `norm_fderiv_convolution_left_le`.
  set M : ℝ := ∫ y, ‖fderiv ℝ ((ρ m).normed μH) y‖ ∂μH
  have hM0 : 0 ≤ M := integral_nonneg fun _ ↦ norm_nonneg _
  set δ : ℝ := ε / (2 * (M + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨j, hj⟩ := Metric.denseRange_iff.1 (hg R) φK δ hδ
  have hdiff_bnd (y : E) : ‖ext R (g R j) y - φ y‖ ≤ δ := by
    rw [← hφ_ext]
    by_cases hy : y ∈ K R
    · simp only [ext, hy, ↓reduceDIte]
      rw [← dist_eq_norm, dist_comm]
      exact (ContinuousMap.dist_apply_le_dist ⟨y, hy⟩).trans hj.le
    · simp [ext, hy, hδ.le]
  have hsub_conv : (fun x ↦ Φ (R, m, j) x - ((ρ m).normed μH ⋆[lsmul ℝ ℝ, μH] φ) x) =
      (ρ m).normed μH ⋆[lsmul ℝ ℝ, μH] (fun y ↦ ext R (g R j) y - φ y) := by
    ext x
    have h1 := (((ρ m).hasCompactSupport_normed (μ := μH)).convolutionExists_left (lsmul ℝ ℝ)
      ((ρ m).continuous_normed (μ := μH)) (hext_int R (g R j)).locallyIntegrable x).integrable
    have h2 := (((ρ m).hasCompactSupport_normed (μ := μH)).convolutionExists_left (lsmul ℝ ℝ)
      ((ρ m).continuous_normed (μ := μH))
      (hφ.continuous.locallyIntegrable (μ := μH)) x).integrable
    simp only [lsmul_apply, smul_eq_mul] at h1 h2
    simp only [Φ, convolution_def, lsmul_apply, smul_eq_mul]
    rw [← integral_sub h1 h2]
    congr 1 with y
    ring
  have hφ_m_smooth : ContDiff ℝ (⊤ : ℕ∞) ((ρ m).normed μH ⋆[lsmul ℝ ℝ, μH] φ) :=
    (ρ m).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
      (ρ m).contDiff_normed hφ.continuous.locallyIntegrable
  have hdiff_loc : LocallyIntegrable (fun y ↦ ext R (g R j) y - φ y) μH :=
    (hext_int R (g R j)).locallyIntegrable.sub hφ.continuous.locallyIntegrable
  refine ⟨Nat.pair R (Nat.pair m j), fun x ↦ ?_⟩
  have hψ_eq : ψ (Nat.pair R (Nat.pair m j)) = Φ (R, m, j) := by
    simp [ψ]
  rw [hψ_eq]
  have hfsub : fderiv ℝ (Φ (R, m, j)) x - fderiv ℝ ((ρ m).normed μH ⋆[lsmul ℝ ℝ, μH] φ) x =
      fderiv ℝ ((ρ m).normed μH ⋆[lsmul ℝ ℝ, μH] (fun y ↦ ext R (g R j) y - φ y)) x := by
    rw [← hsub_conv]
    exact (fderiv_sub ((hΦ_smooth R m j).differentiable (by simp) x)
      (hφ_m_smooth.differentiable (by simp) x)).symm
  have hterm1 : ‖fderiv ℝ (Φ (R, m, j)) x -
      fderiv ℝ ((ρ m).normed μH ⋆[lsmul ℝ ℝ, μH] φ) x‖ ≤ ε / 2 := by
    rw [hfsub]
    refine ((ρ m).hasCompactSupport_normed.norm_fderiv_convolution_left_le
      ((ρ m).contDiff_normed (n := 1)) hdiff_loc hdiff_bnd x).trans ?_
    calc δ * M = (ε / 2) * (M / (M + 1)) := by
          dsimp only [δ]
          simp only [div_eq_mul_inv, mul_inv_rev]
          ring
      _ ≤ (ε / 2) * 1 :=
          mul_le_mul_of_nonneg_left ((div_le_one (by linarith)).2 (by linarith)) (half_pos hε).le
      _ = ε / 2 := mul_one _
  calc ‖fderiv ℝ (Φ (R, m, j)) x - fderiv ℝ φ x‖
      ≤ ‖fderiv ℝ (Φ (R, m, j)) x - fderiv ℝ ((ρ m).normed μH ⋆[lsmul ℝ ℝ, μH] φ) x‖ +
          ‖fderiv ℝ ((ρ m).normed μH ⋆[lsmul ℝ ℝ, μH] φ) x - fderiv ℝ φ x‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add hterm1 (hm x).le
    _ = ε := add_halves ε

/-- **Countable `C¹`-dense subset of `C_c^∞(E)` (gradient form).** On a finite-dimensional real
inner product space, there exists a countable sequence of smooth compactly supported functions
whose gradients uniformly approximate the gradient of every smooth compactly supported function. -/
theorem exists_seq_contDiff_hasCompactSupport_dense_gradient
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    ∃ ψ : ℕ → E → ℝ,
      (∀ n, ContDiff ℝ (⊤ : ℕ∞) (ψ n) ∧ HasCompactSupport (ψ n)) ∧
      ∀ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        ∀ ε > 0, ∃ n, ∀ x, ‖∇ (ψ n) x - ∇ φ x‖ ≤ ε := by
  obtain ⟨ψ, hψ, hdense⟩ := exists_seq_contDiff_hasCompactSupport_dense_fderiv E
  refine ⟨ψ, hψ, fun φ hφ hφc ε hε ↦ ?_⟩
  obtain ⟨n, hn⟩ := hdense φ hφ hφc ε hε
  exact ⟨n, fun x ↦ by
    rw [TauCeti.norm_gradient_sub_gradient_eq_norm_fderiv_sub]
    exact hn x⟩

/-! ### Time-reparametrized Benamou–Brenier distance and speed bounds -/

section SpeedBound

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- For a measurable family of probability measures and a jointly measurable velocity field, the
`L²(μₜ)` norm of the velocity is measurable in time. -/
private lemma measurable_eLpNorm_velocity
    {μ : ℝ → TauCeti.WassersteinSpace 2 E} {v : ℝ → E → E}
    (hμm : Measurable (fun t ↦ ((μ t : ProbabilityMeasure E) : Measure E)))
    (hvm : Measurable (Function.uncurry v)) :
    Measurable (fun t ↦ eLpNorm (v t) 2 ((μ t : ProbabilityMeasure E) : Measure E)) := by
  let κ : ProbabilityTheory.Kernel ℝ E := ProbabilityTheory.Kernel.mk
    (fun t ↦ ((μ t : ProbabilityMeasure E) : Measure E)) hμm
  have _ : ProbabilityTheory.IsMarkovKernel κ := ⟨fun t ↦ by
    change IsProbabilityMeasure ((μ t : ProbabilityMeasure E) : Measure E)
    infer_instance⟩
  have h1 : Measurable (fun t ↦
      ∫⁻ x, ‖v t x‖ₑ ^ (2 : ℝ) ∂((μ t : ProbabilityMeasure E) : Measure E)) := by
    have hvm2 : Measurable (Function.uncurry fun t x ↦ ‖v t x‖ₑ ^ (2 : ℝ)) :=
      hvm.eNorm.pow_const (2 : ℝ)
    simpa only [κ, ProbabilityTheory.Kernel.coe_mk] using
      hvm2.lintegral_kernel_prod_right (κ := κ)
  have heq : (fun t ↦ eLpNorm (v t) 2 ((μ t : ProbabilityMeasure E) : Measure E)) =
      fun t ↦ (∫⁻ x, ‖v t x‖ₑ ^ (2 : ℝ) ∂((μ t : ProbabilityMeasure E) : Measure E)) ^
        (1 / (2 : ℝ)) := by
    funext t
    have hvt : AEStronglyMeasurable (v t) ((μ t : ProbabilityMeasure E) : Measure E) :=
      (hvm.comp measurable_prodMk_left).aestronglyMeasurable
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hvt]
    simp only [ENNReal.toReal_ofNat]
  rw [heq]
  exact h1.pow_const _

/-- Pushforward identity for an absolutely continuous strictly increasing time change
`S(t) = ∫ₛᵗ w(r) dr` with `w ≥ ε > 0` integrable on `(s, u)`: pushing the weighted restriction
`w(r) dr` on `(s, u)` forward along `S` yields Lebesgue measure on `(0, S u)`. -/
private lemma map_withDensity_eq_restrict_Ioo
    {s u ε : ℝ} (hsu : s < u) (hε : 0 < ε) {w : ℝ → ℝ}
    (hw_ge : ∀ r, ε ≤ w r) (hw_loc : LocallyIntegrable w volume) :
    let S : ℝ → ℝ := fun t ↦ ∫ r in s..t, w r
    ((volume.restrict (Ioo s u)).withDensity (fun r ↦ ENNReal.ofReal (w r))).map S =
      volume.restrict (Ioo 0 (S u)) := by
  intro S
  have hw0 (r : ℝ) : 0 ≤ w r := hε.le.trans (hw_ge r)
  have hint (c d : ℝ) : IntervalIntegrable w volume c d :=
    intervalIntegrable_iff.2
      ((hw_loc.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)
  have hS_sub (t₁ t₂ : ℝ) : S t₂ - S t₁ = ∫ r in t₁..t₂, w r := by
    simp only [S]
    rw [intervalIntegral.integral_interval_sub_left (hint s t₂) (hint s t₁)]
  have hS_ge (t₁ t₂ : ℝ) (h : t₁ ≤ t₂) : ε * (t₂ - t₁) ≤ S t₂ - S t₁ := by
    rw [hS_sub]
    calc ε * (t₂ - t₁) = ∫ _ in t₁..t₂, ε := by
          rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ r in t₁..t₂, w r :=
          intervalIntegral.integral_mono_on h intervalIntegrable_const (hint t₁ t₂)
            fun r _ ↦ hw_ge r
  have hS_strict : StrictMono S := fun t₁ t₂ h ↦ by
    have := hS_ge t₁ t₂ h.le
    nlinarith [sub_pos.2 h]
  have hS_cont : Continuous S := intervalIntegral.continuous_primitive (fun c d ↦ hint c d) s
  have hS_s : S s = 0 := intervalIntegral.integral_same
  have hS_surj : Function.Surjective S := by
    have hbot : Tendsto S atBot atBot := by
      rw [tendsto_atBot]
      intro M
      filter_upwards [eventually_le_atBot (min s (s + M / ε))] with t ht
      have hts : t ≤ s := ht.trans (min_le_left _ _)
      have h1 := hS_ge t s hts
      have h2 : ε * (t - s) ≤ ε * (M / ε) :=
        mul_le_mul_of_nonneg_left (by linarith [ht.trans (min_le_right _ _)]) hε.le
      rw [mul_div_cancel₀ _ hε.ne'] at h2
      linarith [hS_s]
    have htop : Tendsto S atTop atTop := by
      rw [Filter.tendsto_atTop]
      intro M
      filter_upwards [eventually_ge_atTop (max s (s + M / ε))] with t ht
      have hst : s ≤ t := (le_max_left _ _).trans ht
      have h1 := hS_ge s t hst
      have h2 : ε * (M / ε) ≤ ε * (t - s) :=
        mul_le_mul_of_nonneg_left (by linarith [(le_max_right _ _).trans ht]) hε.le
      rw [mul_div_cancel₀ _ hε.ne'] at h2
      linarith [hS_s]
    exact hS_cont.surjective htop hbot
  have hL_pos : 0 < S u := by rw [← hS_s]; exact hS_strict hsu
  let ν : Measure ℝ := (volume.restrict (Ioo s u)).withDensity (fun r ↦ ENNReal.ofReal (w r))
  have hν_int (c d : ℝ) (hc : s ≤ c) (hd : d ≤ u) (hcd : c ≤ d) :
      ν (Ioc c d) = ENNReal.ofReal (S d - S c) := by
    have hsub : Ioc c d ⊆ Ioo s u ∪ {u} := fun r hr ↦ by
      rcases lt_or_eq_of_le (hr.2.trans hd) with hlt | rfl
      · exact Or.inl ⟨hc.trans_lt hr.1, hlt⟩
      · exact Or.inr rfl
    have hae : (Ioc c d ∩ Ioo s u : Set ℝ) =ᵐ[volume] Ioc c d := by
      have hdiff : Ioc c d \ (Ioc c d ∩ Ioo s u) ⊆ {u} := fun r ⟨hr1, hr2⟩ ↦ by
        rcases hsub hr1 with h1 | h2
        · exact (hr2 ⟨hr1, h1⟩).elim
        · exact h2
      exact MeasureTheory.ae_eq_set.2
        ⟨by rw [sdiff_eq_empty.2 inter_subset_left, measure_empty],
          measure_mono_null hdiff (measure_singleton u)⟩
    rw [show ν (Ioc c d) = ∫⁻ r in Ioc c d, ENNReal.ofReal (w r) ∂volume.restrict (Ioo s u) from
      withDensity_apply _ measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      Measure.restrict_congr_set hae,
      ← ofReal_integral_eq_lintegral_ofReal (hint c d).1 (ae_of_all _ fun r ↦ hw0 r),
      ← intervalIntegral.integral_of_le hcd, ← hS_sub]
  have hν_univ : ν univ = ENNReal.ofReal (S u) := by
    have h1 : (Ioo s u : Set ℝ) =ᵐ[volume] Ioc s u := Ioo_ae_eq_Ioc
    rw [show ν univ = ∫⁻ r in Ioo s u, ENNReal.ofReal (w r) from by
        simp [ν, withDensity_apply _ MeasurableSet.univ],
      Measure.restrict_congr_set h1,
      ← ofReal_integral_eq_lintegral_ofReal (hint s u).1 (ae_of_all _ fun r ↦ hw0 r),
      ← intervalIntegral.integral_of_le hsu.le]
  have _ : IsFiniteMeasure (ν.map S) := ⟨by
    rw [Measure.map_apply hS_cont.measurable MeasurableSet.univ, preimage_univ, hν_univ]
    exact ENNReal.ofReal_lt_top⟩
  refine Measure.ext_of_Ioc_finite _ _ ?_ fun c d hcd ↦ ?_
  · rw [Measure.map_apply hS_cont.measurable MeasurableSet.univ, preimage_univ, hν_univ,
      Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero]
  · rw [Measure.map_apply hS_cont.measurable measurableSet_Ioc,
      Measure.restrict_apply measurableSet_Ioc]
    set c' := max c 0
    set d' := min d (S u)
    have hvol : volume (Ioc c d ∩ Ioo 0 (S u)) = ENNReal.ofReal (d' - c') := by
      have hae : (Ioc c d ∩ Ioo 0 (S u) : Set ℝ) =ᵐ[volume] Ioc c' d' := by
        have h1 : Ioc c d ∩ Ioc 0 (S u) = Ioc c' d' := Ioc_inter_Ioc
        rw [← h1]
        exact EventuallyEqSet.inter EventuallyEqSet.rfl Ioo_ae_eq_Ioc
      rw [measure_congr hae, Real.volume_Ioc]
    rw [hvol]
    by_cases hcd' : c' < d'
    · obtain ⟨t₁, ht₁⟩ := hS_surj c'
      obtain ⟨t₂, ht₂⟩ := hS_surj d'
      have ht₁_ge : s ≤ t₁ := hS_strict.le_iff_le.1 (by rw [hS_s, ht₁]; exact le_max_right c 0)
      have ht₂_le : t₂ ≤ u := hS_strict.le_iff_le.1 (by rw [ht₂]; exact min_le_right d (S u))
      have ht₁₂ : t₁ ≤ t₂ := hS_strict.le_iff_le.1 (by rw [ht₁, ht₂]; exact hcd'.le)
      have hset : S ⁻¹' Ioc c d ∩ Ioo s u = Ioc t₁ t₂ ∩ Ioo s u := by
        ext r
        simp only [mem_inter_iff, mem_preimage, mem_Ioc, mem_Ioo]
        constructor
        · rintro ⟨⟨hcr, hrd⟩, hsr, hru⟩
          have h0r : 0 < S r := hS_s ▸ hS_strict hsr
          have hrL : S r < S u := hS_strict hru
          have h1 : c' < S r := max_lt hcr h0r
          have h2 : S r ≤ d' := le_min hrd hrL.le
          exact ⟨⟨hS_strict.lt_iff_lt.1 (ht₁.symm ▸ h1),
            hS_strict.le_iff_le.1 (ht₂.symm ▸ h2)⟩, hsr, hru⟩
        · rintro ⟨⟨ht1r, hrt2⟩, hsr, hru⟩
          have h1 : c' < S r := ht₁ ▸ hS_strict ht1r
          have h2 : S r ≤ d' := ht₂ ▸ hS_strict.monotone hrt2
          exact ⟨⟨(le_max_left c 0).trans_lt h1, h2.trans (min_le_left d (S u))⟩, hsr, hru⟩
      have hν_eq : ν (S ⁻¹' Ioc c d) = ν (Ioc t₁ t₂) := by
        rw [show ν (S ⁻¹' Ioc c d) =
              ∫⁻ r in S ⁻¹' Ioc c d, ENNReal.ofReal (w r) ∂volume.restrict (Ioo s u)
            from withDensity_apply _ (measurableSet_Ioc.preimage hS_cont.measurable),
          show ν (Ioc t₁ t₂) = ∫⁻ r in Ioc t₁ t₂, ENNReal.ofReal (w r) ∂volume.restrict (Ioo s u)
            from withDensity_apply _ measurableSet_Ioc,
          Measure.restrict_restrict (measurableSet_Ioc.preimage hS_cont.measurable),
          Measure.restrict_restrict measurableSet_Ioc, hset]
      rw [hν_eq, hν_int t₁ t₂ ht₁_ge ht₂_le ht₁₂, ht₁, ht₂]
    · push Not at hcd'
      have hempty : S ⁻¹' Ioc c d ∩ Ioo s u = ∅ := by
        ext r
        simp only [mem_inter_iff, mem_preimage, mem_Ioc, mem_Ioo, mem_empty_iff_false, iff_false]
        rintro ⟨⟨hcr, hrd⟩, hsr, hru⟩
        have h0r : 0 < S r := hS_s ▸ hS_strict hsr
        have hrL : S r < S u := hS_strict hru
        have : c' < S r := max_lt hcr h0r
        have : S r ≤ d' := le_min hrd hrL.le
        linarith
      rw [show ν (S ⁻¹' Ioc c d) =
            ∫⁻ r in S ⁻¹' Ioc c d, ENNReal.ofReal (w r) ∂volume.restrict (Ioo s u)
          from withDensity_apply _ (measurableSet_Ioc.preimage hS_cont.measurable),
        Measure.restrict_restrict (measurableSet_Ioc.preimage hS_cont.measurable),
        hempty, Measure.restrict_empty, lintegral_zero_measure,
        ENNReal.ofReal_eq_zero.2 (sub_nonpos.2 hcd')]

/-- **Time-reparametrized Benamou–Brenier `W₂` bound (AGS08, Theorem 8.3.1).** Let `μ` be a
continuous curve in `P₂(E)` solving the continuity equation with velocity `v` on `(a, b)` whose
instantaneous `L²(μᵣ)` speed `r ↦ ‖vᵣ‖_{L²(μᵣ)}` is integrable on `(a, b)` (without requiring `L²`
integrability in time). Then `edist (μ s) (μ u) ≤ ∫⁻ r in Ioo s u, ‖vᵣ‖_{L²(μᵣ)}` for all
`a ≤ s ≤ u ≤ b`. -/
theorem edist_le_lintegral_eLpNorm_of_isContinuityEquation
    {μ : ℝ → TauCeti.WassersteinSpace 2 E} {v : ℝ → E → E} {a b : ℝ}
    (hμ : ContinuousOn μ (uIcc a b))
    (hc : TauCeti.IsContinuityEquation
      (fun t ↦ ((μ t : ProbabilityMeasure E) : Measure E)) v a b)
    (hfin : ∫⁻ r in Ioo a b,
      eLpNorm (v r) 2 ((μ r : ProbabilityMeasure E) : Measure E) ≠ (∞ : ℝ≥0∞))
    {s u : ℝ} (hs : s ∈ Icc a b) (hu : u ∈ Icc a b) (hsu : s ≤ u) :
    edist (μ s) (μ u) ≤
      ∫⁻ r in Ioo s u, eLpNorm (v r) 2 ((μ r : ProbabilityMeasure E) : Measure E) := by
  obtain rfl | hsu := hsu.eq_or_lt
  · simp
  have hab : a ≤ b := hs.1.trans (hsu.le.trans hu.2)
  have hIoo_sub : Ioo s u ⊆ Ioo a b := Ioo_subset_Ioo hs.1 hu.2
  have hIcc_sub : Icc s u ⊆ uIcc a b := (uIcc_of_le hab).symm ▸ Icc_subset_Icc hs.1 hu.2
  have hc_su : TauCeti.IsContinuityEquation
      (fun t ↦ ((μ t : ProbabilityMeasure E) : Measure E)) v s u := hc.mono hs.1 hu.2
  have hmeas_eLp : Measurable
      (fun r ↦ eLpNorm (v r) 2 ((μ r : ProbabilityMeasure E) : Measure E)) :=
    measurable_eLpNorm_velocity hc.measurable hc.measurable_velocity
  have hfin_su : ∫⁻ r in Ioo s u,
      eLpNorm (v r) 2 ((μ r : ProbabilityMeasure E) : Measure E) ≠ (∞ : ℝ≥0∞) :=
    ne_top_of_le_ne_top hfin (lintegral_mono_set hIoo_sub)
  let m : ℝ → ℝ := fun r ↦ (eLpNorm (v r) 2 ((μ r : ProbabilityMeasure E) : Measure E)).toReal
  have hm_meas : Measurable m := hmeas_eLp.ennreal_toReal
  have hm_nonneg (r : ℝ) : 0 ≤ m r := ENNReal.toReal_nonneg
  have hm_ae_lt : ∀ᵐ r ∂volume.restrict (Ioo s u),
      eLpNorm (v r) 2 ((μ r : ProbabilityMeasure E) : Measure E) < (∞ : ℝ≥0∞) :=
    ae_lt_top hmeas_eLp hfin_su
  have hm_eq_lint : ∫⁻ r in Ioo s u, ENNReal.ofReal (m r) =
      ∫⁻ r in Ioo s u, eLpNorm (v r) 2 ((μ r : ProbabilityMeasure E) : Measure E) := by
    refine lintegral_congr_ae ?_
    filter_upwards [hm_ae_lt] with r hr
    exact ENNReal.ofReal_toReal hr.ne
  have hm_int : IntegrableOn m (Ioo s u) :=
    integrable_toReal_of_lintegral_ne_top hmeas_eLp.aemeasurable hfin_su
  have hm_integral_eq : ENNReal.ofReal (∫ r in Ioo s u, m r) =
      ∫⁻ r in Ioo s u, eLpNorm (v r) 2 ((μ r : ProbabilityMeasure E) : Measure E) := by
    rw [ofReal_integral_eq_lintegral_ofReal hm_int (ae_of_all _ hm_nonneg), hm_eq_lint]
  -- Reduce to showing `edist (μ s) (μ u) ≤ ENNReal.ofReal (ε * (u - s) + ∫ r in Ioo s u, m r)`
  -- for every `ε > 0`.
  rw [← hm_integral_eq]
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
  set ε : ℝ := (δ : ℝ) / (u - s)
  have hε : 0 < ε := div_pos hδ (sub_pos.2 hsu)
  have htarget : ENNReal.ofReal (ε * (u - s) + ∫ r in Ioo s u, m r) ≤
      ENNReal.ofReal (∫ r in Ioo s u, m r) + δ := by
    rw [add_comm, ENNReal.ofReal_add (integral_nonneg hm_nonneg) (by positivity)]
    have : ε * (u - s) = (δ : ℝ) := div_mul_cancel₀ _ (sub_pos.2 hsu).ne'
    rw [this, ENNReal.ofReal_coe_nnreal]
  refine le_trans ?_ htarget
  -- Build the strictly increasing absolutely continuous time change
  -- `S(t) = ∫ₛᵗ (ε + 1_{(s, u)} m)`.
  let g : ℝ → ℝ := (Ioo s u).indicator m
  have hg_int : Integrable g volume := hm_int.integrable_indicator measurableSet_Ioo
  have hg_meas : Measurable g := hm_meas.indicator measurableSet_Ioo
  have hg_nonneg (r : ℝ) : 0 ≤ g r := indicator_nonneg (fun r _ ↦ hm_nonneg r) r
  let w : ℝ → ℝ := fun r ↦ ε + g r
  have hw_meas : Measurable w := measurable_const.add hg_meas
  have hw_ge (r : ℝ) : ε ≤ w r := le_add_of_nonneg_right (hg_nonneg r)
  have hw_pos (r : ℝ) : 0 < w r := hε.trans_le (hw_ge r)
  have hw_loc : LocallyIntegrable w volume :=
    (locallyIntegrable_const ε).add hg_int.locallyIntegrable
  let S : ℝ → ℝ := fun t ↦ ∫ r in s..t, w r
  have hint (c d : ℝ) : IntervalIntegrable w volume c d :=
    intervalIntegrable_iff.2
      ((hw_loc.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)
  have hS_sub (t₁ t₂ : ℝ) : S t₂ - S t₁ = ∫ r in t₁..t₂, w r := by
    simp only [S]
    rw [intervalIntegral.integral_interval_sub_left (hint s t₂) (hint s t₁)]
  have hS_ge (t₁ t₂ : ℝ) (h : t₁ ≤ t₂) : ε * (t₂ - t₁) ≤ S t₂ - S t₁ := by
    rw [hS_sub]
    calc ε * (t₂ - t₁) = ∫ _ in t₁..t₂, ε := by
          rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ r in t₁..t₂, w r :=
          intervalIntegral.integral_mono_on h intervalIntegrable_const (hint t₁ t₂) fun r _ ↦
            hw_ge r
  have hS_strict : StrictMono S := fun t₁ t₂ h ↦ by
    have := hS_ge t₁ t₂ h.le
    nlinarith [sub_pos.2 h]
  have hS_cont : Continuous S := intervalIntegral.continuous_primitive (fun c d ↦ hint c d) s
  have hS_s : S s = 0 := intervalIntegral.integral_same
  have hS_u : S u = ε * (u - s) + ∫ r in Ioo s u, m r := by
    simp only [S, w, g]
    rw [intervalIntegral.integral_add intervalIntegrable_const hg_int.intervalIntegrable,
      intervalIntegral.integral_const, smul_eq_mul, mul_comm (u - s) ε,
      intervalIntegral.integral_of_le hsu.le, integral_Ioc_eq_integral_Ioo,
      setIntegral_indicator measurableSet_Ioo, inter_self]
  set L : ℝ := S u
  have hL_pos : 0 < L := by rw [← hS_s]; exact hS_strict hsu
  have hS_surj : Function.Surjective S := by
    have hbot : Tendsto S atBot atBot := by
      rw [tendsto_atBot]
      intro M
      filter_upwards [eventually_le_atBot (min s (s + M / ε))] with t ht
      have hts : t ≤ s := ht.trans (min_le_left _ _)
      have h1 := hS_ge t s hts
      have h2 : ε * (t - s) ≤ ε * (M / ε) :=
        mul_le_mul_of_nonneg_left (by linarith [ht.trans (min_le_right _ _)]) hε.le
      rw [mul_div_cancel₀ _ hε.ne'] at h2
      linarith [hS_s]
    have htop : Tendsto S atTop atTop := by
      rw [Filter.tendsto_atTop]
      intro M
      filter_upwards [eventually_ge_atTop (max s (s + M / ε))] with t ht
      have hst : s ≤ t := (le_max_left _ _).trans ht
      have h1 := hS_ge s t hst
      have h2 : ε * (M / ε) ≤ ε * (t - s) :=
        mul_le_mul_of_nonneg_left (by linarith [(le_max_right _ _).trans ht]) hε.le
      rw [mul_div_cancel₀ _ hε.ne'] at h2
      linarith [hS_s]
    exact hS_cont.surjective htop hbot
  -- Inverse time change `τ = S⁻¹`, which is `ε⁻¹`-Lipschitz.
  let eS : ℝ ≃ ℝ := Equiv.ofBijective S ⟨hS_strict.injective, hS_surj⟩
  let τ : ℝ → ℝ := eS.symm
  have hτS (t : ℝ) : τ (S t) = t := eS.symm_apply_apply t
  have hSτ (σ : ℝ) : S (τ σ) = σ := eS.apply_symm_apply σ
  have hτ_mono : StrictMono τ := fun σ₁ σ₂ h ↦ by
    by_contra hle
    push Not at hle
    have := hS_strict.monotone hle
    rw [hSτ, hSτ] at this
    linarith
  have hτ_0 : τ 0 = s := by rw [← hS_s, hτS]
  have hτ_L : τ L = u := hτS u
  have hτ_lip : LipschitzWith (⟨ε⁻¹, inv_nonneg.2 hε.le⟩ : ℝ≥0) τ := by
    refine LipschitzWith.of_dist_le_mul fun σ₁ σ₂ ↦ ?_
    simp only [Real.dist_eq]
    wlog hle : σ₁ ≤ σ₂ generalizing σ₁ σ₂
    · rw [abs_sub_comm (τ σ₁), abs_sub_comm σ₁]
      exact this σ₂ σ₁ (le_of_not_ge hle)
    have hτle : τ σ₁ ≤ τ σ₂ := hτ_mono.monotone hle
    have h := hS_ge (τ σ₁) (τ σ₂) hτle
    rw [hSτ, hSτ] at h
    rw [abs_of_nonpos (sub_nonpos.2 hτle), abs_of_nonpos (sub_nonpos.2 hle), neg_sub, neg_sub]
    change τ σ₂ - τ σ₁ ≤ ε⁻¹ * (σ₂ - σ₁)
    rw [inv_mul_eq_div, le_div_iff₀' hε]
    exact h
  have hτ_cont : Continuous τ := hτ_lip.continuous
  have hτ_maps : MapsTo τ (Icc 0 L) (Icc s u) := fun σ hσ ↦
    ⟨hτ_0 ▸ hτ_mono.monotone hσ.1, hτ_L ▸ hτ_mono.monotone hσ.2⟩
  -- Weighted measure pushforward identity `ν_S.map S = volume.restrict (Ioo 0 L)`.
  let νS : Measure ℝ := (volume.restrict (Ioo s u)).withDensity (fun r ↦ ENNReal.ofReal (w r))
  have hmapS : νS.map S = volume.restrict (Ioo 0 L) :=
    map_withDensity_eq_restrict_Ioo hsu hε hw_ge hw_loc
  have hlint_cov {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
      ∫⁻ σ in Ioo 0 L, f σ = ∫⁻ t in Ioo s u, ENNReal.ofReal (w t) * f (S t) := by
    rw [← hmapS, lintegral_map hf hS_cont.measurable]
    dsimp only [νS]
    change ∫⁻ t, (f ∘ S) t ∂(volume.restrict (Ioo s u)).withDensity (ENNReal.ofReal ∘ w) = _
    rw [lintegral_withDensity_eq_lintegral_mul (volume.restrict (Ioo s u))
      (ENNReal.measurable_ofReal.comp hw_meas) (hf.comp hS_cont.measurable)]
    rfl
  have hint_cov {f : ℝ → ℝ} (hf : AEStronglyMeasurable f (volume.restrict (Ioo 0 L))) :
      ∫ σ in Ioo 0 L, f σ = ∫ t in Ioo s u, w t * f (S t) := by
    rw [← hmapS] at hf ⊢
    rw [integral_map hS_cont.measurable.aemeasurable hf]
    have hnn : (fun r ↦ ENNReal.ofReal (w r)) = fun r ↦ ((Real.toNNReal (w r) : ℝ≥0) : ℝ≥0∞) := by
      ext r
      simp [ENNReal.ofReal]
    change ∫ t, f (S t) ∂(volume.restrict (Ioo s u)).withDensity (fun r ↦ ENNReal.ofReal (w r)) = _
    rw [hnn, integral_withDensity_eq_integral_smul (hw_meas.real_toNNReal)]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    simp [NNReal.smul_def, Real.coe_toNNReal _ (hw_pos t).le]
  -- Define the reparametrized curve `(μ̃, ṽ)` on `[0, L]`.
  let μ' : ℝ → TauCeti.WassersteinSpace 2 E := fun σ ↦ μ (τ σ)
  let v' : ℝ → E → E := fun σ x ↦ (w (τ σ))⁻¹ • v (τ σ) x
  have hμ'_meas : Measurable (fun σ ↦ ((μ' σ : ProbabilityMeasure E) : Measure E)) :=
    hc.measurable.comp hτ_cont.measurable
  have hv'_meas : Measurable (Function.uncurry v') := by
    have h1 : Measurable (fun p : ℝ × E ↦ (w (τ p.1))⁻¹) :=
      ((hw_meas.comp hτ_cont.measurable).inv).comp measurable_fst
    have h2 : Measurable (fun p : ℝ × E ↦ v (τ p.1) p.2) :=
      hc.measurable_velocity.comp (hτ_cont.measurable.prodMap measurable_id)
    exact h1.smul h2
  have hμ'_cont : ContinuousOn (fun σ ↦ (μ' σ : ProbabilityMeasure E).toFiniteMeasure)
      (Icc 0 L) :=
    ProbabilityMeasure.toFiniteMeasure_continuous.comp_continuousOn <|
      TauCeti.WassersteinSpace.continuous_toProbabilityMeasure.comp_continuousOn <|
        (hμ.mono hIcc_sub).comp hτ_cont.continuousOn hτ_maps
  -- Verify `IsContinuityEquation` for `(μ', v')` on `(0, L)`.
  have hc_reparam : TauCeti.IsContinuityEquation
      (fun σ ↦ ((μ' σ : ProbabilityMeasure E) : Measure E)) v' 0 L := by
    refine ⟨hμ'_meas, hv'_meas, ?_, ?_, fun φ hφ hφc hφs ↦ ?_⟩
    · simp only [measure_univ, setLIntegral_const, one_mul]
      exact measure_Ioo_lt_top
    · have hmeas_inner : Measurable
          (fun σ ↦ ∫⁻ x, ‖v' σ x‖ₑ ∂((μ' σ : ProbabilityMeasure E) : Measure E)) := by
        let κ : ProbabilityTheory.Kernel ℝ E := ProbabilityTheory.Kernel.mk
          (fun σ ↦ ((μ' σ : ProbabilityMeasure E) : Measure E)) hμ'_meas
        have _ : ProbabilityTheory.IsMarkovKernel κ := ⟨fun σ ↦ by
          change IsProbabilityMeasure ((μ' σ : ProbabilityMeasure E) : Measure E)
          infer_instance⟩
        have hv'e : Measurable (Function.uncurry fun σ x ↦ ‖v' σ x‖ₑ) := hv'_meas.eNorm
        simpa only [κ, ProbabilityTheory.Kernel.coe_mk] using
          hv'e.lintegral_kernel_prod_right (κ := κ)
      rw [hlint_cov hmeas_inner]
      have hcancel (t : ℝ) : ENNReal.ofReal (w t) *
          ∫⁻ x, ‖v' (S t) x‖ₑ ∂((μ' (S t) : ProbabilityMeasure E) : Measure E) =
          ∫⁻ x, ‖v t x‖ₑ ∂((μ t : ProbabilityMeasure E) : Measure E) := by
        simp only [μ', v', hτS]
        have hvt : Measurable (v t) := hc.measurable_velocity.comp measurable_prodMk_left
        have hm : Measurable (fun x ↦ ‖(w t)⁻¹ • v t x‖ₑ) := (hvt.const_smul (w t)⁻¹).eNorm
        rw [← lintegral_const_mul _ hm]
        refine lintegral_congr fun x ↦ ?_
        rw [eNorm_smul, Real.eNorm_eq_ofReal (inv_nonneg.2 (hw_pos t).le), ← mul_assoc,
          ← ENNReal.ofReal_mul (hw_pos t).le, mul_inv_cancel₀ (hw_pos t).ne', ENNReal.ofReal_one,
          one_mul]
      simp_rw [hcancel]
      exact hc_su.lintegral_lintegral_enorm_lt_top
    · -- Distributional identity: mollify `g` to approximate `S` smoothly and pass to the limit.
      rcases (tsupport φ).eq_empty_or_nonempty with hφ0 | hφne
      · have hzero : φ = 0 := tsupport_eq_empty_iff.1 hφ0
        simp [hzero]
      have hK1_cpt : IsCompact (Prod.fst '' tsupport φ) := hφc.image continuous_fst
      have hK2_cpt : IsCompact (Prod.snd '' tsupport φ) := hφc.image continuous_snd
      obtain ⟨c, hc_mem, hc_min⟩ := hK1_cpt.exists_isMinOn (hφne.image Prod.fst) continuousOn_id
      obtain ⟨d, hd_mem, hd_max⟩ := hK1_cpt.exists_isMaxOn (hφne.image Prod.fst) continuousOn_id
      have hc0 : 0 < c := by
        rcases hc_mem with ⟨q, hq, rfl⟩
        exact (hφs hq).1.1
      have hdL : d < L := by
        rcases hd_mem with ⟨q, hq, rfl⟩
        exact (hφs hq).1.2
      set η : ℝ := min c (L - d)
      have hη : 0 < η := lt_min hc0 (sub_pos.2 hdL)
      let β : ℕ → ContDiffBump (0 : ℝ) := ContDiffBump.shrinking one_pos
      let gn : ℕ → ℝ → ℝ := fun n ↦ (β n).normed volume ⋆[lsmul ℝ ℝ, volume] g
      have hgn_cont (n : ℕ) : Continuous (gn n) :=
        (β n).hasCompactSupport_normed.continuous_convolution_left (lsmul ℝ ℝ)
          (β n).continuous_normed hg_int.locallyIntegrable
      have hgn_nonneg (n : ℕ) (r : ℝ) : 0 ≤ gn n r := by
        simp only [gn, convolution_def, lsmul_apply, smul_eq_mul]
        exact integral_nonneg fun y ↦ mul_nonneg ((β n).nonneg_normed y) (hg_nonneg _)
      have hgn_L1 : Tendsto (fun n ↦ ∫ r, |gn n r - g r| ∂volume) atTop (𝓝 0) := by
        have h := TauCeti.tendsto_lintegral_enorm_normed_convolution_sub
          (ContDiffBump.tendsto_rOut_shrinking one_pos) hg_int
        have h2 := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h
        rw [ENNReal.toReal_zero] at h2
        refine h2.congr fun n ↦ ?_
        have hi : Integrable (fun r ↦ gn n r - g r) volume :=
          ((β n).integrable_normed.integrable_convolution (lsmul ℝ ℝ) hg_int).sub hg_int
        simpa only [Function.comp_apply, Real.norm_eq_abs] using
          (integral_norm_eq_lintegral_eNorm hi.aestronglyMeasurable).symm
      let Sn : ℕ → ℝ → ℝ := fun n t ↦ ∫ r in s..t, (ε + gn n r)
      have hSn_deriv (n : ℕ) (t : ℝ) : HasDerivAt (Sn n) (ε + gn n t) t :=
        intervalIntegral.integral_hasDerivAt_right
          (((continuous_const (y := ε)).add (hgn_cont n)).intervalIntegrable s t)
          ((continuous_const.add (hgn_cont n)).stronglyMeasurableAtFilter _ _)
          (continuous_const.add (hgn_cont n)).continuousAt
      have hSn_c1 (n : ℕ) : ContDiff ℝ 1 (Sn n) :=
        contDiff_one_iff_deriv.2 ⟨fun t ↦ (hSn_deriv n t).differentiableAt, by
          have : deriv (Sn n) = fun t ↦ ε + gn n t := funext fun t ↦ (hSn_deriv n t).deriv
          rw [this]
          exact continuous_const.add (hgn_cont n)⟩
      have hSn_unif (n : ℕ) (t : ℝ) : |Sn n t - S t| ≤ ∫ r, |gn n r - g r| ∂volume := by
        have hi : Integrable (fun r ↦ gn n r - g r) volume :=
          ((β n).integrable_normed.integrable_convolution (lsmul ℝ ℝ) hg_int).sub hg_int
        have hsub : Sn n t - S t = ∫ r in s..t, (gn n r - g r) := by
          simp only [Sn, S, w]
          have hSn_int : IntervalIntegrable (fun r ↦ ε + gn n r) volume s t :=
            (continuous_const.add (hgn_cont n)).intervalIntegrable s t
          rw [← intervalIntegral.integral_sub hSn_int (hint s t)]
          congr 1 with r
          ring
        rw [hsub, ← Real.norm_eq_abs, intervalIntegral.norm_integral_eq_norm_integral_uIoc]
        exact (norm_integral_le_integral_norm _).trans <| by
          simpa only [Real.norm_eq_abs] using
            setIntegral_le_integral hi.norm (ae_of_all _ fun _ ↦ abs_nonneg _)
      -- Construct `ψ_n (t, x) = φ (Sn n t, x)` and show its continuity-equation integral is `0`
      -- for large `n`.
      let ψn : ℕ → ℝ × E → ℝ := fun n q ↦ φ (Sn n q.1, q.2)
      have hψn_c1 (n : ℕ) : ContDiff ℝ 1 (ψn n) :=
        (hφ.of_le (by simp)).comp (((hSn_c1 n).comp contDiff_fst).prodMk contDiff_snd)
      have hψn_fderiv (n : ℕ) (t : ℝ) (x : E) :
          fderiv ℝ (ψn n) (t, x) (1, v t x) =
            (ε + gn n t) * fderiv ℝ φ (Sn n t, x) (1, 0) +
              fderiv ℝ φ (Sn n t, x) (0, v t x) := by
        have hinner := ((hSn_deriv n t).hasFDerivAt.comp (t, x)
          (ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt).prodMk
            (ContinuousLinearMap.snd ℝ ℝ E).hasFDerivAt
        have hcomp : HasFDerivAt (ψn n) _ (t, x) :=
          ((hφ.differentiable (by simp)) (Sn n t, x)).hasFDerivAt.comp (t, x) hinner
        rw [hcomp.fderiv]
        have hvec : ((ContinuousLinearMap.toSpanSingleton ℝ (ε + gn n t))
            ((ContinuousLinearMap.fst ℝ ℝ E) (1, v t x)),
            (ContinuousLinearMap.snd ℝ ℝ E) (1, v t x)) =
            (ε + gn n t) • ((1 : ℝ), (0 : E)) + ((0 : ℝ), v t x) := by
          ext <;> simp [ContinuousLinearMap.toSpanSingleton_apply]
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply]
        rw [hvec, map_add, map_smul, smul_eq_mul]
      have hψn_zero : ∀ᶠ n in atTop,
          ∫ t in Ioo s u, ∫ x, fderiv ℝ (ψn n) (t, x) (1, v t x)
            ∂((μ t : ProbabilityMeasure E) : Measure E) = 0 := by
        filter_upwards [hgn_L1.eventually (gt_mem_nhds (half_pos hη))] with n hn
        set tL := τ (c / 2)
        set tR := τ ((d + L) / 2)
        have htL : s < tL := hτ_0 ▸ hτ_mono (half_pos hc0)
        have htR : tR < u := hτ_L ▸ hτ_mono (by linarith)
        have htsupp : tsupport (ψn n) ⊆ Icc tL tR ×ˢ (Prod.snd '' tsupport φ) := by
          refine closure_minimal (fun q hq ↦ ?_)
            (isClosed_Icc.prod hK2_cpt.isClosed)
          have hmem : (Sn n q.1, q.2) ∈ tsupport φ := subset_tsupport φ hq
          have hc_le : c ≤ Sn n q.1 := hc_min ⟨(Sn n q.1, q.2), hmem, rfl⟩
          have hd_ge : Sn n q.1 ≤ d := hd_max ⟨(Sn n q.1, q.2), hmem, rfl⟩
          have hdiff := (hSn_unif n q.1).trans_lt hn
          have h1 : c / 2 ≤ S q.1 := by
            have := (abs_lt.1 hdiff).2
            have : η ≤ c := min_le_left _ _
            linarith
          have h2 : S q.1 ≤ (d + L) / 2 := by
            have := (abs_lt.1 hdiff).1
            have : η ≤ L - d := min_le_right _ _
            linarith
          exact ⟨⟨hS_strict.le_iff_le.1 (by rwa [hSτ]), hS_strict.le_iff_le.1 (by rwa [hSτ])⟩,
            ⟨(Sn n q.1, q.2), hmem, rfl⟩⟩
        have hψn_supp : HasCompactSupport (ψn n) :=
          HasCompactSupport.of_support_subset_isCompact (isCompact_Icc.prod hK2_cpt)
            ((subset_tsupport _).trans htsupp)
        have hψn_sub : tsupport (ψn n) ⊆ Ioo s u ×ˢ univ := htsupp.trans <|
          prod_mono (Icc_subset_Ioo htL htR) (subset_univ _)
        exact hc_su.integral_integral_fderiv_eq_zero_of_hasCompactSupport
          (hψn_c1 n) hψn_supp hψn_sub
      -- Pass to the limit `n → ∞` using uniform continuity of `fderiv ℝ φ` and `g_n → g` in `L¹`.
      have hDφ_cont : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by simp)
      have hDφ_unif : UniformContinuous (fderiv ℝ φ) :=
        (hφc.fderiv ℝ).uniformContinuous_of_continuous hDφ_cont
      obtain ⟨Cφ, hCφ⟩ := hDφ_cont.bounded_above_of_compact_support (hφc.fderiv ℝ)
      have hCφ0 : 0 ≤ Cφ := (norm_nonneg _).trans (hCφ 0)
      have hlim_zero : Tendsto (fun n ↦
          ∫ t in Ioo s u, ∫ x, fderiv ℝ (ψn n) (t, x) (1, v t x)
            ∂((μ t : ProbabilityMeasure E) : Measure E)) atTop
          (𝓝 (∫ t in Ioo s u,
            (w t * ∫ x, fderiv ℝ φ (S t, x) (1, 0) ∂((μ t : ProbabilityMeasure E) : Measure E) +
              ∫ x, fderiv ℝ φ (S t, x) (0, v t x)
                ∂((μ t : ProbabilityMeasure E) : Measure E)))) := by
        rw [Metric.tendsto_atTop]
        intro r hr
        have hw_int_su : IntegrableOn w (Ioo s u) :=
          (integrableOn_const (C := ε) (hs := measure_Ioo_lt_top.ne)).add
            (hm_int.congr_fun (fun t ht ↦ (indicator_of_mem ht m).symm) measurableSet_Ioo)
        have hv_int_su : IntegrableOn
            (fun t ↦ ∫ x, ‖v t x‖ ∂((μ t : ProbabilityMeasure E) : Measure E)) (Ioo s u) :=
          hc_su.integrableOn_integral_norm
        set A : ℝ := ∫ t in Ioo s u, w t
        set B : ℝ := ∫ t in Ioo s u, ∫ x, ‖v t x‖ ∂((μ t : ProbabilityMeasure E) : Measure E)
        have hA0 : 0 ≤ A := setIntegral_nonneg measurableSet_Ioo fun t _ ↦ (hw_pos t).le
        have hB0 : 0 ≤ B := setIntegral_nonneg measurableSet_Ioo fun t _ ↦
          integral_nonneg fun _ ↦ norm_nonneg _
        set θ : ℝ := r / (2 * (A + B + 1))
        have hθ : 0 < θ := by positivity
        obtain ⟨δu, hδu, hdu⟩ := Metric.uniformContinuous_iff.1 hDφ_unif θ hθ
        set δ₁ : ℝ := min δu (r / (2 * (Cφ + 1)))
        have hδ₁ : 0 < δ₁ := lt_min hδu (by positivity)
        obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hgn_L1) δ₁ hδ₁
        refine ⟨N, fun n hn ↦ ?_⟩
        have hL1_lt : ∫ y, |gn n y - g y| ∂volume < δ₁ := by
          have := hN n hn
          rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at this
        have hDf_close (t : ℝ) (x : E) :
            ‖fderiv ℝ φ (Sn n t, x) - fderiv ℝ φ (S t, x)‖ < θ := by
          have hd : dist (Sn n t, x) (S t, x) < δu := by
            rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
            exact (hSn_unif n t).trans_lt (hL1_lt.trans_le (min_le_left _ _))
          simpa only [dist_eq_norm] using hdu hd
        have hF1_int (n' : ℕ) (t : ℝ) :
            Integrable (fun x ↦ fderiv ℝ φ (Sn n' t, x) (1, 0))
              ((μ t : ProbabilityMeasure E) : Measure E) :=
          Integrable.of_bound
            ((hDφ_cont.comp (Continuous.prodMk_right _)).clm_apply
              continuous_const).aestronglyMeasurable
            Cφ (ae_of_all _ fun x ↦ by
              simpa [Prod.norm_def] using (fderiv ℝ φ (Sn n' t, x)).le_of_opNorm_le_of_le (hCφ _)
                (show ‖((1 : ℝ), (0 : E))‖ ≤ 1 by simp [Prod.norm_def]))
        have hF1S_int (t : ℝ) :
            Integrable (fun x ↦ fderiv ℝ φ (S t, x) (1, 0))
              ((μ t : ProbabilityMeasure E) : Measure E) :=
          Integrable.of_bound
            ((hDφ_cont.comp (Continuous.prodMk_right _)).clm_apply
              continuous_const).aestronglyMeasurable
            Cφ (ae_of_all _ fun x ↦ by
              simpa [Prod.norm_def] using (fderiv ℝ φ (S t, x)).le_of_opNorm_le_of_le (hCφ _)
                (show ‖((1 : ℝ), (0 : E))‖ ≤ 1 by simp [Prod.norm_def]))
        have hsplit_n : ∀ᵐ t ∂volume.restrict (Ioo s u),
            ∫ x, fderiv ℝ (ψn n) (t, x) (1, v t x) ∂((μ t : ProbabilityMeasure E) : Measure E) =
              (ε + gn n t) * ∫ x, fderiv ℝ φ (Sn n t, x) (1, 0)
                ∂((μ t : ProbabilityMeasure E) : Measure E) +
              ∫ x, fderiv ℝ φ (Sn n t, x) (0, v t x)
                ∂((μ t : ProbabilityMeasure E) : Measure E) := by
          filter_upwards [hc_su.ae_isFiniteMeasure_and_integrable] with t ⟨_, hvi⟩
          have h2 : Integrable (fun x ↦ fderiv ℝ φ (Sn n t, x) (0, v t x))
              ((μ t : ProbabilityMeasure E) : Measure E) :=
            (hvi.norm.const_mul Cφ).mono'
              (((continuous_fst.clm_apply continuous_snd).measurable.comp
                ((hDφ_cont.comp (Continuous.prodMk_right _)).measurable.prodMk
                  (measurable_const.prodMk
                    (hc.measurable_velocity.comp measurable_prodMk_left)))).aestronglyMeasurable)
              (ae_of_all _ fun x ↦ by
                simpa [Prod.norm_def] using (fderiv ℝ φ (Sn n t, x)).le_of_opNorm_le_of_le (hCφ _)
                  (show ‖((0 : ℝ), v t x)‖ ≤ ‖v t x‖ by simp [Prod.norm_def]))
          simp_rw [hψn_fderiv n t]
          rw [integral_add ((hF1_int n t).const_mul _) h2, integral_const_mul]
        have hLHS_eq : ∫ t in Ioo s u, ∫ x, fderiv ℝ (ψn n) (t, x) (1, v t x)
              ∂((μ t : ProbabilityMeasure E) : Measure E) =
            ∫ t in Ioo s u, ((ε + gn n t) * ∫ x, fderiv ℝ φ (Sn n t, x) (1, 0)
                ∂((μ t : ProbabilityMeasure E) : Measure E) +
              ∫ x, fderiv ℝ φ (Sn n t, x) (0, v t x)
                ∂((μ t : ProbabilityMeasure E) : Measure E)) :=
          integral_congr_ae hsplit_n
        have hInt_n : IntegrableOn (fun t ↦
            (ε + gn n t) * ∫ x, fderiv ℝ φ (Sn n t, x) (1, 0)
              ∂((μ t : ProbabilityMeasure E) : Measure E) +
            ∫ x, fderiv ℝ φ (Sn n t, x) (0, v t x)
              ∂((μ t : ProbabilityMeasure E) : Measure E)) (Ioo s u) := by
          have h1 : IntegrableOn (fun t ↦ ∫ x, fderiv ℝ (ψn n) (t, x) (1, v t x)
              ∂((μ t : ProbabilityMeasure E) : Measure E)) (Ioo s u) := by
            obtain ⟨M1, hM1⟩ := (isCompact_Icc : IsCompact (Icc s u)).exists_bound_of_continuousOn
              ((continuous_const (y := ε)).add (hgn_cont n)).continuousOn
            refine ((integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := M1 * Cφ)).add
              (hv_int_su.const_mul Cφ)).mono' ?_ ?_
            · have hm1 : Measurable (Function.uncurry
                  fun t x ↦ fderiv ℝ (ψn n) (t, x) (1, v t x)) :=
                (continuous_fst.clm_apply continuous_snd).measurable.comp
                  ((measurable_fderiv ℝ (ψn n)).prodMk
                    (measurable_const.prodMk hc.measurable_velocity))
              exact hm1.stronglyMeasurable.aestronglyMeasurable_integral_measure hc.measurable
                (ae_of_all _ fun _ ↦ measure_ne_top _ _)
            · filter_upwards [hc_su.ae_isFiniteMeasure_and_integrable,
                ae_restrict_mem measurableSet_Ioo] with t ⟨_, hvi⟩ ht
              have hle : Integrable (fun x ↦ M1 * Cφ + Cφ * ‖v t x‖)
                  ((μ t : ProbabilityMeasure E) : Measure E) :=
                (integrable_const _).add (hvi.norm.const_mul Cφ)
              refine (norm_integral_le_of_norm_le hle (ae_of_all _ fun x ↦ ?_)).trans_eq ?_
              · rw [hψn_fderiv]
                have hM1t : |ε + gn n t| ≤ M1 := by
                  simpa [Real.norm_eq_abs] using hM1 t (Ioo_subset_Icc_self ht)
                have h1' : ‖(ε + gn n t) * fderiv ℝ φ (Sn n t, x) (1, 0)‖ ≤ M1 * Cφ := by
                  rw [norm_mul, Real.norm_eq_abs]
                  exact mul_le_mul hM1t (by
                    simpa [Prod.norm_def] using (fderiv ℝ φ (Sn n t, x)).le_of_opNorm_le_of_le
                      (hCφ _) (show ‖((1 : ℝ), (0 : E))‖ ≤ 1 by simp [Prod.norm_def]))
                    (norm_nonneg _) ((abs_nonneg _).trans hM1t)
                have h2' : ‖fderiv ℝ φ (Sn n t, x) (0, v t x)‖ ≤ Cφ * ‖v t x‖ := by
                  simpa [Prod.norm_def] using (fderiv ℝ φ (Sn n t, x)).le_of_opNorm_le_of_le
                    (hCφ _) (show ‖((0 : ℝ), v t x)‖ ≤ ‖v t x‖ by simp [Prod.norm_def])
                exact (norm_add_le _ _).trans (add_le_add h1' h2')
              · rw [integral_add (integrable_const _) (hvi.norm.const_mul Cφ), integral_const,
                  integral_const_mul, probReal_univ, smul_eq_mul, one_mul]
                rfl
          exact h1.congr hsplit_n
        have hInt_lim : IntegrableOn (fun t ↦
            w t * ∫ x, fderiv ℝ φ (S t, x) (1, 0) ∂((μ t : ProbabilityMeasure E) : Measure E) +
            ∫ x, fderiv ℝ φ (S t, x) (0, v t x) ∂((μ t : ProbabilityMeasure E) : Measure E))
            (Ioo s u) := by
          have hm1 : StronglyMeasurable (Function.uncurry
              fun t x ↦ fderiv ℝ φ (S t, x) (1, 0)) :=
            ((hDφ_cont.comp ((hS_cont.comp continuous_fst).prodMk continuous_snd)).clm_apply
              continuous_const).stronglyMeasurable
          have hm2 : StronglyMeasurable (Function.uncurry
              fun t x ↦ fderiv ℝ φ (S t, x) (0, v t x)) :=
            ((continuous_fst.clm_apply continuous_snd).measurable.comp
              (((measurable_fderiv ℝ φ).comp
                ((hS_cont.measurable.comp measurable_fst).prodMk measurable_snd)).prodMk
                (measurable_const.prodMk hc.measurable_velocity))).stronglyMeasurable
          refine Integrable.add ?_ ?_
          · refine (hw_int_su.const_mul Cφ).mono'
              (hw_meas.aestronglyMeasurable.mul
                (hm1.aestronglyMeasurable_integral_measure hc.measurable
                  (ae_of_all _ fun _ ↦ measure_ne_top _ _)))
              (ae_of_all _ fun t ↦ ?_)
            rw [norm_mul, Real.norm_of_nonneg (hw_pos t).le, mul_comm Cφ]
            exact mul_le_mul_of_nonneg_left ((norm_integral_le_of_norm_le_const (C := Cφ)
              (ae_of_all _ fun x ↦ by
                rw [Real.norm_eq_abs]
                simpa [Prod.norm_def] using (fderiv ℝ φ (S t, x)).le_of_opNorm_le_of_le (hCφ _)
                  (show ‖((1 : ℝ), (0 : E))‖ ≤ 1 by simp [Prod.norm_def]))).trans_eq
              (by simp [probReal_univ])) (hw_pos t).le
          · refine (hv_int_su.const_mul Cφ).mono'
              (hm2.aestronglyMeasurable_integral_measure hc.measurable
                (ae_of_all _ fun _ ↦ measure_ne_top _ _)) ?_
            filter_upwards [hc_su.ae_isFiniteMeasure_and_integrable] with t ⟨_, hvi⟩
            refine (norm_integral_le_of_norm_le (hvi.norm.const_mul Cφ)
              (ae_of_all _ fun x ↦ by
                simpa [Prod.norm_def] using (fderiv ℝ φ (S t, x)).le_of_opNorm_le_of_le (hCφ _)
                  (show ‖((0 : ℝ), v t x)‖ ≤ ‖v t x‖ by simp [Prod.norm_def]))).trans_eq ?_
            rw [integral_const_mul]
        rw [dist_eq_norm, hLHS_eq, ← integral_sub hInt_n hInt_lim]
        have hdom_int : IntegrableOn (fun t ↦
            |gn n t - g t| * Cφ + w t * θ + θ * ∫ x, ‖v t x‖
              ∂((μ t : ProbabilityMeasure E) : Measure E)) (Ioo s u) :=
          (((((β n).integrable_normed.integrable_convolution (lsmul ℝ ℝ) hg_int).sub
            hg_int).norm.integrableOn.mul_const Cφ).add (hw_int_su.mul_const θ)).add
              (hv_int_su.const_mul θ)
        have hptwise : ∀ᵐ t ∂volume.restrict (Ioo s u),
            ‖((ε + gn n t) * ∫ x, fderiv ℝ φ (Sn n t, x) (1, 0)
                  ∂((μ t : ProbabilityMeasure E) : Measure E) +
                ∫ x, fderiv ℝ φ (Sn n t, x) (0, v t x)
                  ∂((μ t : ProbabilityMeasure E) : Measure E)) -
              (w t * ∫ x, fderiv ℝ φ (S t, x) (1, 0)
                  ∂((μ t : ProbabilityMeasure E) : Measure E) +
                ∫ x, fderiv ℝ φ (S t, x) (0, v t x)
                  ∂((μ t : ProbabilityMeasure E) : Measure E))‖ ≤
            |gn n t - g t| * Cφ + w t * θ + θ * ∫ x, ‖v t x‖
              ∂((μ t : ProbabilityMeasure E) : Measure E) := by
          filter_upwards [hc_su.ae_isFiniteMeasure_and_integrable] with t ⟨_, hvi⟩
          set I1n := ∫ x, fderiv ℝ φ (Sn n t, x) (1, 0) ∂((μ t : ProbabilityMeasure E) : Measure E)
          set I1 := ∫ x, fderiv ℝ φ (S t, x) (1, 0) ∂((μ t : ProbabilityMeasure E) : Measure E)
          set I2n :=
            ∫ x, fderiv ℝ φ (Sn n t, x) (0, v t x) ∂((μ t : ProbabilityMeasure E) : Measure E)
          set I2 := ∫ x, fderiv ℝ φ (S t, x) (0, v t x) ∂((μ t : ProbabilityMeasure E) : Measure E)
          have hI1n_bnd : ‖I1n‖ ≤ Cφ :=
            (norm_integral_le_of_norm_le_const (C := Cφ)
              (ae_of_all _ fun x ↦ by
                rw [Real.norm_eq_abs]
                simpa [Prod.norm_def] using (fderiv ℝ φ (Sn n t, x)).le_of_opNorm_le_of_le (hCφ _)
                  (show ‖((1 : ℝ), (0 : E))‖ ≤ 1 by simp [Prod.norm_def]))).trans_eq
              (by simp [probReal_univ])
          have hI1_diff : ‖I1n - I1‖ ≤ θ := by
            rw [← integral_sub (hF1_int n t) (hF1S_int t)]
            exact (norm_integral_le_of_norm_le_const (C := θ)
              (ae_of_all _ fun x ↦ by
                rw [Real.norm_eq_abs]
                exact ((fderiv ℝ φ (Sn n t, x) - fderiv ℝ φ (S t, x)).le_of_opNorm_le_of_le
                  (hDf_close t x).le
                  (show ‖((1 : ℝ), (0 : E))‖ ≤ 1 by simp [Prod.norm_def])).trans_eq
                  (mul_one _))).trans_eq (by simp [probReal_univ])
          have hI2n_int : Integrable (fun x ↦ fderiv ℝ φ (Sn n t, x) (0, v t x))
              ((μ t : ProbabilityMeasure E) : Measure E) :=
            (hvi.norm.const_mul Cφ).mono'
              (((continuous_fst.clm_apply continuous_snd).measurable.comp
                ((hDφ_cont.comp (Continuous.prodMk_right _)).measurable.prodMk
                  (measurable_const.prodMk
                    (hc.measurable_velocity.comp measurable_prodMk_left)))).aestronglyMeasurable)
              (ae_of_all _ fun x ↦ by
                simpa [Prod.norm_def] using (fderiv ℝ φ (Sn n t, x)).le_of_opNorm_le_of_le (hCφ _)
                  (show ‖((0 : ℝ), v t x)‖ ≤ ‖v t x‖ by simp [Prod.norm_def]))
          have hI2_int : Integrable (fun x ↦ fderiv ℝ φ (S t, x) (0, v t x))
              ((μ t : ProbabilityMeasure E) : Measure E) :=
            (hvi.norm.const_mul Cφ).mono'
              (((continuous_fst.clm_apply continuous_snd).measurable.comp
                ((hDφ_cont.comp (Continuous.prodMk_right _)).measurable.prodMk
                  (measurable_const.prodMk
                    (hc.measurable_velocity.comp measurable_prodMk_left)))).aestronglyMeasurable)
              (ae_of_all _ fun x ↦ by
                simpa [Prod.norm_def] using (fderiv ℝ φ (S t, x)).le_of_opNorm_le_of_le (hCφ _)
                  (show ‖((0 : ℝ), v t x)‖ ≤ ‖v t x‖ by simp [Prod.norm_def]))
          have hI2_diff :
              ‖I2n - I2‖ ≤ θ * ∫ x, ‖v t x‖ ∂((μ t : ProbabilityMeasure E) : Measure E) := by
            rw [← integral_sub hI2n_int hI2_int]
            refine (norm_integral_le_of_norm_le (hvi.norm.const_mul θ)
              (ae_of_all _ fun x ↦ ?_)).trans_eq ?_
            · have := (fderiv ℝ φ (Sn n t, x) - fderiv ℝ φ (S t, x)).le_of_opNorm_le_of_le
                (hDf_close t x).le (show ‖((0 : ℝ), v t x)‖ ≤ ‖v t x‖ by simp [Prod.norm_def])
              simpa using this
            · rw [integral_const_mul]
          have hrew : ((ε + gn n t) * I1n + I2n) - (w t * I1 + I2) =
              ((gn n t - g t) * I1n + w t * (I1n - I1)) + (I2n - I2) := by
            simp only [w]
            ring
          rw [hrew]
          refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
            (add_le_add ?_ ?_)) hI2_diff)
          · rw [norm_mul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left hI1n_bnd (abs_nonneg _)
          · rw [norm_mul, Real.norm_of_nonneg (hw_pos t).le]
            exact mul_le_mul_of_nonneg_left hI1_diff (hw_pos t).le
        have hstep := norm_integral_le_of_norm_le hdom_int hptwise
        have hL1_sub : ∫ t in Ioo s u, |gn n t - g t| ≤ ∫ y, |gn n y - g y| ∂volume :=
          setIntegral_le_integral
            ((((β n).integrable_normed.integrable_convolution (lsmul ℝ ℝ) hg_int).sub
              hg_int).norm) (ae_of_all _ fun _ ↦ abs_nonneg _)
        have hdom_eval : ∫ t in Ioo s u, (|gn n t - g t| * Cφ + w t * θ +
              θ * ∫ x, ‖v t x‖ ∂((μ t : ProbabilityMeasure E) : Measure E)) =
            (∫ t in Ioo s u, |gn n t - g t|) * Cφ + A * θ + θ * B := by
          have hi1 : IntegrableOn (fun t ↦ |gn n t - g t| * Cφ) (Ioo s u) :=
            ((((β n).integrable_normed.integrable_convolution (lsmul ℝ ℝ) hg_int).sub
              hg_int).norm.integrableOn.mul_const Cφ)
          have hi12 : IntegrableOn (fun t ↦ |gn n t - g t| * Cφ + w t * θ) (Ioo s u) :=
            hi1.add (hw_int_su.mul_const θ)
          rw [integral_add hi12 (hv_int_su.const_mul θ),
            integral_add hi1 (hw_int_su.mul_const θ),
            integral_mul_const, integral_mul_const, integral_const_mul]
        rw [hdom_eval] at hstep
        have h1 : (∫ t in Ioo s u, |gn n t - g t|) * Cφ < r / 2 := by
          calc (∫ t in Ioo s u, |gn n t - g t|) * Cφ
              ≤ (∫ y, |gn n y - g y| ∂volume) * Cφ := mul_le_mul_of_nonneg_right hL1_sub hCφ0
            _ < δ₁ * Cφ + (r / 2 - δ₁ * Cφ) := by
                have hlt : δ₁ * Cφ ≤ (r / (2 * (Cφ + 1))) * Cφ :=
                  mul_le_mul_of_nonneg_right (min_le_right _ _) hCφ0
                have hlt2 : (r / (2 * (Cφ + 1))) * Cφ < r / 2 := by
                  have hdiv : Cφ / (Cφ + 1) < 1 := (div_lt_one (by linarith)).2 (by linarith)
                  have hnz : (2 : ℝ) * (Cφ + 1) ≠ 0 := by positivity
                  calc (r / (2 * (Cφ + 1))) * Cφ = (r / 2) * (Cφ / (Cφ + 1)) := by field_simp
                    _ < (r / 2) * 1 := by gcongr
                    _ = r / 2 := mul_one _
                nlinarith [mul_le_mul_of_nonneg_right hL1_lt.le hCφ0]
            _ = r / 2 := by ring
        have h2 : A * θ + θ * B < r / 2 := by
          have hnz : (2 : ℝ) * (A + B + 1) ≠ 0 := by positivity
          calc A * θ + θ * B = (r / 2) * ((A + B) / (A + B + 1)) := by
                dsimp only [θ]; field_simp
            _ < (r / 2) * 1 := by
                gcongr
                exact (div_lt_one (by linarith)).2 (by linarith)
            _ = r / 2 := mul_one _
        linarith
      have hlimit_eq_zero : ∫ t in Ioo s u,
          (w t * ∫ x, fderiv ℝ φ (S t, x) (1, 0) ∂((μ t : ProbabilityMeasure E) : Measure E) +
            ∫ x, fderiv ℝ φ (S t, x) (0, v t x) ∂((μ t : ProbabilityMeasure E) : Measure E)) = 0 :=
        tendsto_nhds_unique hlim_zero (tendsto_const_nhds.congr' (hψn_zero.mono fun _ h ↦ h.symm))
      -- Rewrite via change of variables `σ = S t`.
      have hF_aesm : AEStronglyMeasurable
          (fun σ ↦ ∫ x, fderiv ℝ φ (σ, x) (1, v' σ x)
            ∂((μ' σ : ProbabilityMeasure E) : Measure E)) (volume.restrict (Ioo 0 L)) := by
        have hm : Measurable (Function.uncurry fun σ x ↦ fderiv ℝ φ (σ, x) (1, v' σ x)) :=
          (continuous_fst.clm_apply continuous_snd).measurable.comp
            ((measurable_fderiv ℝ φ).prodMk (measurable_const.prodMk hv'_meas))
        exact hm.stronglyMeasurable.aestronglyMeasurable_integral_measure hμ'_meas
          (ae_of_all _ fun _ ↦ measure_ne_top _ _)
      rw [hint_cov hF_aesm, ← hlimit_eq_zero]
      refine integral_congr_ae ?_
      filter_upwards [hc_su.ae_isFiniteMeasure_and_integrable] with t ⟨_, hvi⟩
      have h1 : Integrable (fun x ↦ fderiv ℝ φ (S t, x) (1, 0))
          ((μ t : ProbabilityMeasure E) : Measure E) :=
        Integrable.of_bound
          ((hDφ_cont.comp (Continuous.prodMk_right _)).clm_apply
            continuous_const).aestronglyMeasurable
          Cφ (ae_of_all _ fun x ↦ by
            simpa [Prod.norm_def] using (fderiv ℝ φ (S t, x)).le_of_opNorm_le_of_le (hCφ _)
              (show ‖((1 : ℝ), (0 : E))‖ ≤ 1 by simp [Prod.norm_def]))
      have h2 : Integrable (fun x ↦ fderiv ℝ φ (S t, x) (0, v t x))
          ((μ t : ProbabilityMeasure E) : Measure E) :=
        (hvi.norm.const_mul Cφ).mono'
          (((continuous_fst.clm_apply continuous_snd).measurable.comp
            ((hDφ_cont.comp (Continuous.prodMk_right _)).measurable.prodMk
              (measurable_const.prodMk
                (hc.measurable_velocity.comp measurable_prodMk_left)))).aestronglyMeasurable)
          (ae_of_all _ fun x ↦ by
            simpa [Prod.norm_def] using (fderiv ℝ φ (S t, x)).le_of_opNorm_le_of_le (hCφ _)
              (show ‖((0 : ℝ), v t x)‖ ≤ ‖v t x‖ by simp [Prod.norm_def]))
      simp only [μ', v', hτS]
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add (h1.const_mul _) h2]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      have hpair : ((1 : ℝ), (w t)⁻¹ • v t x) =
          ((1 : ℝ), (0 : E)) + (w t)⁻¹ • ((0 : ℝ), v t x) := by ext <;> simp
      dsimp only
      rw [hpair, map_add, map_smul, smul_eq_mul, mul_add, ← mul_assoc,
        mul_inv_cancel₀ (hw_pos t).ne', one_mul]
  -- Apply the Benamou–Brenier lower bound to `(μ', v')` on `[0, L]`.
  let ν : ℝ → FiniteMeasure E := fun σ ↦ (μ' σ : ProbabilityMeasure E).toFiniteMeasure
  have hν_coe (σ : ℝ) : (ν σ : Measure E) = ((μ' σ : ProbabilityMeasure E) : Measure E) :=
    ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure _
  have hc_reparam' : TauCeti.IsContinuityEquation (fun σ ↦ (ν σ : Measure E)) v' 0 L := by
    simpa only [hν_coe] using hc_reparam
  have : IsProbabilityMeasure (ν 0 : Measure E) := by rw [hν_coe]; infer_instance
  have hBB := hc_reparam'.wassersteinEDist_rpow_le hμ'_cont hL_pos.le (p := 2)
    (by norm_num) ENNReal.ofNat_ne_top
  simp only [hν_coe, ENNReal.toReal_ofNat, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one,
    sub_zero] at hBB
  have hact_le : ∫⁻ σ in Ioo 0 L,
      ∫⁻ x, ‖v' σ x‖ₑ ^ (2 : ℝ) ∂((μ' σ : ProbabilityMeasure E) : Measure E) ≤
      ENNReal.ofReal L := by
    have hmeas_sq : Measurable (fun σ ↦
        ∫⁻ x, ‖v' σ x‖ₑ ^ (2 : ℝ) ∂((μ' σ : ProbabilityMeasure E) : Measure E)) := by
      let κ : ProbabilityTheory.Kernel ℝ E := ProbabilityTheory.Kernel.mk
        (fun σ ↦ ((μ' σ : ProbabilityMeasure E) : Measure E)) hμ'_meas
      have _ : ProbabilityTheory.IsMarkovKernel κ := ⟨fun σ ↦ by
        change IsProbabilityMeasure ((μ' σ : ProbabilityMeasure E) : Measure E)
        infer_instance⟩
      have hv'2 : Measurable (Function.uncurry fun σ x ↦ ‖v' σ x‖ₑ ^ (2 : ℝ)) :=
        hv'_meas.eNorm.pow_const (2 : ℝ)
      simpa only [κ, ProbabilityTheory.Kernel.coe_mk] using
        hv'2.lintegral_kernel_prod_right (κ := κ)
    rw [hlint_cov hmeas_sq]
    have hL_lint : ENNReal.ofReal L = ∫⁻ t in Ioo s u, ENNReal.ofReal (w t) := by
      have hw_int_su : IntegrableOn w (Ioo s u) :=
        (integrableOn_const (C := ε) (hs := measure_Ioo_lt_top.ne)).add
          (hm_int.congr_fun (fun t ht ↦ (indicator_of_mem ht m).symm) measurableSet_Ioo)
      rw [← ofReal_integral_eq_lintegral_ofReal hw_int_su
        (ae_of_all _ fun t ↦ (hw_pos t).le)]
      congr 1
      rw [hS_u, show (∫ t in Ioo s u, w t) = ∫ t in Ioo s u, (ε + m t) from
          setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by simp [w, g, ht],
        integral_add (integrableOn_const (C := ε) (hs := measure_Ioo_lt_top.ne)) hm_int,
        setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo,
        ENNReal.toReal_ofReal (sub_nonneg.2 hsu.le), mul_comm]
    rw [hL_lint]
    refine lintegral_mono_ae ?_
    filter_upwards [hm_ae_lt, ae_restrict_mem measurableSet_Ioo] with t ht_lt ht_mem
    simp only [μ', v', hτS]
    have hpull : ∫⁻ x, ‖(w t)⁻¹ • v t x‖ₑ ^ (2 : ℝ)
          ∂((μ t : ProbabilityMeasure E) : Measure E) =
        ENNReal.ofReal ((w t)⁻¹ ^ 2) *
          ∫⁻ x, ‖v t x‖ₑ ^ (2 : ℝ) ∂((μ t : ProbabilityMeasure E) : Measure E) := by
      have hvt : Measurable (v t) := hc.measurable_velocity.comp measurable_prodMk_left
      symm
      rw [← lintegral_const_mul _ (hvt.eNorm.pow_const 2)]
      symm
      refine lintegral_congr fun x ↦ ?_
      rw [eNorm_smul, ENNReal.mul_rpow_of_nonneg _ _ zero_le_two,
        Real.eNorm_eq_ofReal (inv_nonneg.2 (hw_pos t).le),
        ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.2 (hw_pos t).le) zero_le_two, Real.rpow_two]
    have hnorm_sq : ∫⁻ x, ‖v t x‖ₑ ^ (2 : ℝ) ∂((μ t : ProbabilityMeasure E) : Measure E) =
        ENNReal.ofReal (m t ^ 2) := by
      have hvt : AEStronglyMeasurable (v t) ((μ t : ProbabilityMeasure E) : Measure E) :=
        (hc.measurable_velocity.comp (measurable_prodMk_left (x := t))).aestronglyMeasurable
      have heq := eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hvt
        (μ := ((μ t : ProbabilityMeasure E) : Measure E))
      simp only [ENNReal.toReal_ofNat, one_div] at heq
      have hsq_eLp : eLpNorm (v t) 2 ((μ t : ProbabilityMeasure E) : Measure E) ^ (2 : ℝ) =
          ∫⁻ x, ‖v t x‖ₑ ^ (2 : ℝ) ∂((μ t : ProbabilityMeasure E) : Measure E) := by
        rw [heq, ← ENNReal.rpow_mul, inv_mul_cancel₀ two_ne_zero, ENNReal.rpow_one]
      rw [← hsq_eLp, ← ENNReal.ofReal_toReal ht_lt.ne,
        ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg zero_le_two, Real.rpow_two]
    rw [hpull, hnorm_sq, ← mul_assoc, ← ENNReal.ofReal_mul (hw_pos t).le,
      ← ENNReal.ofReal_mul (mul_nonneg (hw_pos t).le (sq_nonneg _))]
    refine ENNReal.ofReal_le_ofReal ?_
    have hwt : w t = ε + m t := by simp [w, g, ht_mem]
    have hpos : 0 < w t := hw_pos t
    have hle_w : m t ≤ w t := by rw [hwt]; linarith
    have hsimp : w t * (w t)⁻¹ ^ 2 * m t ^ 2 = m t ^ 2 / w t := by field_simp
    rw [hsimp, div_le_iff₀ hpos]
    nlinarith [hm_nonneg t]
  have hsq : edist (μ s) (μ u) ^ (2 : ℝ) ≤ ENNReal.ofReal L ^ (2 : ℝ) := by
    have h0 : μ' 0 = μ s := by simp [μ', hτ_0]
    have hL' : μ' L = μ u := by simp [μ', hτ_L]
    rw [← h0, ← hL', TauCeti.WassersteinSpace.edist_def]
    calc TauCeti.wassersteinEDist 2 ((μ' 0 : ProbabilityMeasure E) : Measure E)
          ((μ' L : ProbabilityMeasure E) : Measure E) ^ (2 : ℝ)
        ≤ ENNReal.ofReal L *
            ∫⁻ σ in Ioo 0 L,
              ∫⁻ x, ‖v' σ x‖ₑ ^ (2 : ℝ) ∂((μ' σ : ProbabilityMeasure E) : Measure E) :=
          hBB
      _ ≤ ENNReal.ofReal L * ENNReal.ofReal L := by gcongr
      _ = ENNReal.ofReal L ^ (2 : ℝ) := by rw [ENNReal.rpow_two, sq]
  have hle : edist (μ s) (μ u) ≤ ENNReal.ofReal L := by
    have := ENNReal.rpow_le_rpow hsq (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    rwa [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
      ENNReal.rpow_one, ENNReal.rpow_one] at this
  rwa [hS_u] at hle

/-- **Lower bound on velocity norm by the metric derivative (AGS08, Theorem 8.3.1).** Along a
continuous curve `μ` in `P₂(E)` solving the continuity equation on `(a, b)` with
`∫⁻ r in Ioo a b, ‖vᵣ‖_{L²(μᵣ)} < ∞`, the metric derivative is bounded above by the `L²(μₜ)` norm
of the velocity at almost every time `t ∈ (a, b)`. -/
theorem ae_metricDerivative_le_eLpNorm_of_isContinuityEquation
    {μ : ℝ → TauCeti.WassersteinSpace 2 E} {v : ℝ → E → E} {a b : ℝ}
    (hμ : ContinuousOn μ (uIcc a b))
    (hc : TauCeti.IsContinuityEquation
      (fun t ↦ ((μ t : ProbabilityMeasure E) : Measure E)) v a b)
    (hfin : ∫⁻ r in Ioo a b,
      eLpNorm (v r) 2 ((μ r : ProbabilityMeasure E) : Measure E) ≠ (∞ : ℝ≥0∞)) :
    ∀ᵐ t ∂volume.restrict (Ioo a b),
      TauCeti.metricDerivative μ t ≤
        eLpNorm (v t) 2 ((μ t : ProbabilityMeasure E) : Measure E) := by
  rcases le_or_gt b a with hba | hab
  · simp [Ioo_eq_empty_of_le hba]
  have hmeas := measurable_eLpNorm_velocity hc.measurable hc.measurable_velocity
  have hfin_uIoc : ∫⁻ r in Ι a b,
      eLpNorm (v r) 2 ((μ r : ProbabilityMeasure E) : Measure E) ≠ (∞ : ℝ≥0∞) := by
    rwa [uIoc_of_le hab.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  have hbound : ∀ s ∈ uIcc a b, ∀ u ∈ uIcc a b,
      edist (μ s) (μ u) ≤
        ∫⁻ r in Ι s u, eLpNorm (v r) 2 ((μ r : ProbabilityMeasure E) : Measure E) := by
    intro s hs u hu
    rw [uIcc_of_le hab.le] at hs hu
    rcases le_total s u with hsu | hus
    · rw [uIoc_of_le hsu, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      exact edist_le_lintegral_eLpNorm_of_isContinuityEquation hμ hc hfin hs hu hsu
    · rw [edist_comm, uIoc_of_ge hus, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      exact edist_le_lintegral_eLpNorm_of_isContinuityEquation hμ hc hfin hu hs hus
  have hae := TauCeti.ae_metricDerivative_le hmeas.aemeasurable hfin_uIoc hbound
  refine (ae_restrict_iff' measurableSet_Ioo).2 ?_
  filter_upwards [hae] with t ht hmem
  exact ht (uIcc_of_le hab.le ▸ Ioo_subset_Icc_self hmem)

end SpeedBound

end MeasureTheory
