/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.BoundaryChart
public import PaperLib.Analysis.OperatorBV.Basic

import PaperLib.Analysis.OperatorBV.VariationMeasure
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Basic
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Bilinear
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Strict Smooth Density on Bounded Lipschitz Domains for $\mathrm{BV}^{\mathbb{A}}$

This module proves under standard Lean axioms the strict smooth approximation theorem of
Breit–Diening–Gmeineder (2020) for first-order operator spaces $\mathrm{BV}^{\mathbb{A}}(\Omega)$
on any bounded Lipschitz domain $\Omega \subseteq \mathbb{R}^d$ and any constant-coefficient
homogeneous first-order differential symbol
$\mathbb{A} : \mathbb{R}^d \to \mathcal{L}(V, W)$ (with no ellipticity assumption), together with
simultaneous uniform convergence on $\partial\Omega$ whenever $u$ agrees almost everywhere on
$\Omega$ with a function continuous on $\overline{\Omega}$.

## Main results

* `PaperLib.OperatorBV.exists_testFunction_strictTendsto_and_uniformOn_frontier`:
  every $u \in \mathrm{BV}^{\mathbb{A}}(\Omega)$ on a bounded Lipschitz domain $\Omega$ admits a
  sequence $\psi_n \in \mathscr{D}(\mathbb{R}^d; V)$ converging strictly to $u$ in
  $\mathrm{BV}^{\mathbb{A}}(\Omega)$ and converging uniformly on $\partial\Omega$ to any
  continuous $f : \overline{\Omega} \to V$ agreeing almost everywhere with $u$ on $\Omega$.
* `PaperLib.OperatorBV.exists_testFunction_strictTendsto_of_isBoundedLipschitzDomain`:
  strict smooth density of $\mathscr{D}(\mathbb{R}^d; V)$ in $\mathrm{BV}^{\mathbb{A}}(\Omega)$
  on any bounded Lipschitz domain.

## References

* D. Breit, L. Diening, and F. Gmeineder, *On the trace operator for functions of bounded
  $\mathbb{A}$-variation*, *Analysis & PDE* **13** (2020), no. 2, 559–594, Theorem 2.8.
* Pascal Steinke, *Inequalities for $\mathrm{BV}^{\mathbb{A}} $-Functions*, arXiv:2112.06019
  (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace TauCeti OperatorBV
open scoped ContDiff Convolution Distributions ENNReal InnerProductSpace Manifold NNReal Topology

namespace PaperLib.OperatorBV

/-! ### Section 1: Pointwise Operator Calculus and Mollification Bounds -/

section PointwiseCalculus

variable {E V W : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

omit [FiniteDimensional ℝ W] in
private theorem norm_innerSL_le_one' :
    ‖(innerSL ℝ : W →L[ℝ] W →L[ℝ] ℝ)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w₁ ↦
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w₂ ↦ by
      simpa only [one_mul, innerSL_apply_apply, Real.norm_eq_abs] using abs_real_inner_le_norm w₁ w₂

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
private theorem firstOrderApply_smul_fun (A : E →L[ℝ] (V →L[ℝ] W)) {f : E → ℝ} {w : E → V} {x : E}
    (hf : DifferentiableAt ℝ f x) (hw : DifferentiableAt ℝ w x) :
    firstOrderApply A (fun y ↦ f y • w y) x =
      f x • firstOrderApply A w x +
        ∑ k, (fderiv ℝ f x (stdOrthonormalBasis ℝ E k)) •
          A (stdOrthonormalBasis ℝ E k) (w x) := by
  have hfd : HasFDerivAt (fun y ↦ f y • w y)
      (f x • fderiv ℝ w x + (fderiv ℝ f x).smulRight (w x)) x :=
    hf.hasFDerivAt.smul hw.hasFDerivAt
  rw [firstOrderApply_def, firstOrderApply_def, hfd.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, map_add, map_smul,
    Finset.sum_add_distrib, Finset.smul_sum]

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
private theorem firstOrderApply_sum_fun {ι : Type*} (s : Finset ι) (A : E →L[ℝ] (V →L[ℝ] W))
    {u : ι → E → V} {x : E} (hu : ∀ i ∈ s, DifferentiableAt ℝ (u i) x) :
    firstOrderApply A (fun y ↦ ∑ i ∈ s, u i y) x = ∑ i ∈ s, firstOrderApply A (u i) x := by
  have hfd : HasFDerivAt (fun y ↦ ∑ i ∈ s, u i y) (∑ i ∈ s, fderiv ℝ (u i) x) x :=
    HasFDerivAt.fun_sum fun i hi ↦ (hu i hi).hasFDerivAt
  rw [firstOrderApply_def, hfd.fderiv]
  simp only [sum_apply, map_sum, firstOrderApply_def]
  exact Finset.sum_comm

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
private theorem firstOrderApply_comp_add_right (A : E →L[ℝ] (V →L[ℝ] W)) (h : E → V) (c x : E) :
    firstOrderApply A (fun y ↦ h (y + c)) x = firstOrderApply A h (x + c) := by
  rw [firstOrderApply_def, firstOrderApply_def]
  simp only [fderiv_comp_add_right]

omit [FiniteDimensional ℝ E] in
private theorem exists_lipschitz_bound_of_testFunction (η : 𝓓((⊤ : Opens E), ℝ)) :
    ∃ L : ℝ, 0 ≤ L ∧ (∀ x : E, ‖fderiv ℝ (η : E → ℝ) x‖ ≤ L) ∧
      ∀ x y : E, |η x - η y| ≤ L * ‖x - y‖ := by
  have hcont : Continuous (fun x ↦ ‖fderiv ℝ (η : E → ℝ) x‖) :=
    (η.contDiff.continuous_fderiv (by simp)).norm
  have hsupp : HasCompactSupport (fun x ↦ ‖fderiv ℝ (η : E → ℝ) x‖) :=
    (η.hasCompactSupport.fderiv ℝ).norm
  obtain ⟨L, hL⟩ := hcont.bddAbove_range_of_hasCompactSupport hsupp
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL ⟨0, rfl⟩)
  refine ⟨L, hL0, fun x ↦ hL ⟨x, rfl⟩, fun x y ↦ ?_⟩
  have hlip : LipschitzWith ⟨L, hL0⟩ (η : E → ℝ) :=
    lipschitzWith_of_nnNorm_fderiv_le (η.contDiff.differentiable (by simp)) fun z ↦ by
      exact_mod_cast hL ⟨z, rfl⟩
  rw [← Real.dist_eq, ← dist_eq_norm]
  exact hlip.dist_le_mul x y

private theorem integrable_bilin_of_bounded {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (B : X →L[ℝ] Y →L[ℝ] Z) {f : α → X} {g : α → Y}
    (hf : AEStronglyMeasurable f μ) (hg : Integrable g μ)
    {C : ℝ} (hC : ∀ a, ‖f a‖ ≤ C) :
    Integrable (fun a ↦ B (f a) (g a)) μ := by
  have hcont : Continuous (fun p : X × Y ↦ B p.1 p.2) :=
    (B.continuous.comp continuous_fst).clm_apply continuous_snd
  refine Integrable.mono' (hg.norm.const_mul (‖B‖ * C))
    (hcont.comp_aestronglyMeasurable (hf.prodMk hg.aestronglyMeasurable))
    (.of_forall fun a ↦ ?_)
  calc ‖B (f a) (g a)‖ ≤ ‖B‖ * ‖f a‖ * ‖g a‖ := B.le_opNorm₂ _ _
    _ ≤ ‖B‖ * C * ‖g a‖ := by gcongr; exact hC a

private theorem inner_firstOrderApply_normed_convolution_eq [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure]
    (A : E →L[ℝ] (V →L[ℝ] W)) {Ω : Opens E} {u : E → V} (hu : IntegrableOn u Ω μ)
    (ρ : ContDiffBump (0 : E)) (y : E) (w : W) (φ : 𝓓^{1}(Ω, W))
    (hφ : ∀ z, (φ : E → W) z = ρ.normed μ (y - z) • w) :
    ⟪firstOrderApply A
        (ρ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] ((Ω : Set E).indicator u)) y, w⟫_ℝ =
      -∫ z, ⟪u z, firstOrderApply (adjointSymbolCLM A) φ z⟫_ℝ ∂μ := by
  set k : E → ℝ := ρ.normed μ
  set w_u : E → V := (Ω : Set E).indicator u
  set h : E → V := k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] w_u
  have hw_u : Integrable w_u μ := hu.integrable_indicator Ω.isOpen.measurableSet
  have hk_cd : ContDiff ℝ ∞ k := ρ.contDiff_normed
  have hk_cs : HasCompactSupport k := ρ.hasCompactSupport_normed
  have hφ_eq : (φ : E → W) = fun z ↦ k (y - z) • w := funext hφ
  have hφ_fderiv (z e : E) :
      fderiv ℝ (φ : E → W) z e = -(fderiv ℝ k (y - z) e) • w := by
    have h1 : HasFDerivAt (fun x : E ↦ y - x) (-ContinuousLinearMap.id ℝ E) z := by
      simpa only [zero_sub, id_eq] using (hasFDerivAt_const y z).fun_sub (hasFDerivAt_id z)
    have h2 : HasFDerivAt (fun x : E ↦ k (y - x))
        ((fderiv ℝ k (y - z)).comp (-ContinuousLinearMap.id ℝ E)) z :=
      (hk_cd.differentiable (by simp) (y - z)).hasFDerivAt.comp z h1
    have h3 : HasFDerivAt (φ : E → W)
        (((fderiv ℝ k (y - z)).comp (-ContinuousLinearMap.id ℝ E)).smulRight w) z := by
      rw [hφ_eq]; exact h2.smul_const w
    rw [h3.fderiv]
    simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
      neg_apply, ContinuousLinearMap.id_apply, map_neg]
  have hφ_apply (z : E) :
      firstOrderApply (adjointSymbolCLM A) φ z =
        -∑ i, (fderiv ℝ k (y - z) (stdOrthonormalBasis ℝ E i)) •
          adjointSymbolCLM A (stdOrthonormalBasis ℝ E i) w := by
    rw [firstOrderApply_def, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hφ_fderiv, neg_smul, map_neg, map_smul]
  let B : (E →L[ℝ] ℝ) →L[ℝ] V →L[ℝ] (E →L[ℝ] V) :=
    ContinuousLinearMap.precompL E (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] V →L[ℝ] V)
  have hconv_fd : fderiv ℝ h y = (fderiv ℝ k ⋆[B, μ] w_u) y :=
    (hk_cs.hasFDerivAt_convolution_left (L := ContinuousLinearMap.lsmul ℝ ℝ)
      (hk_cd.of_le (by simp)) hw_u.locallyIntegrable y).fderiv
  have hconv_int : Integrable (fun z : E ↦ B (fderiv ℝ k (y - z)) (w_u z)) μ := by
    have hdf_cont : Continuous (fun z : E ↦ fderiv ℝ k (y - z)) :=
      (hk_cd.continuous_fderiv (by simp)).comp (continuous_const.sub continuous_id)
    obtain ⟨C, hC⟩ :=
      (hk_cd.continuous_fderiv (by simp)).norm.bddAbove_range_of_hasCompactSupport
        (hk_cs.fderiv ℝ).norm
    exact integrable_bilin_of_bounded B hdf_cont.aestronglyMeasurable hw_u fun z ↦ hC ⟨y - z, rfl⟩
  have hstep1 : ⟪firstOrderApply A h y, w⟫_ℝ =
      ∑ i, ∫ z, ⟪A (stdOrthonormalBasis ℝ E i)
        ((fderiv ℝ k (y - z) (stdOrthonormalBasis ℝ E i)) • w_u z), w⟫_ℝ ∂μ := by
    rw [firstOrderApply_def, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    set b_i := stdOrthonormalBasis ℝ E i
    let L_i : (E →L[ℝ] V) →L[ℝ] ℝ :=
      (innerSLFlip ℝ w).comp ((A b_i).comp (ContinuousLinearMap.apply ℝ V b_i))
    have hL_eval := (L_i.integral_comp_comm hconv_int).symm
    have hL_lhs : ⟪A b_i (fderiv ℝ h y b_i), w⟫_ℝ = L_i (fderiv ℝ h y) := rfl
    rw [hL_lhs, hconv_fd, convolution_def]
    have hswap : ∫ t, B (fderiv ℝ k t) (w_u (y - t)) ∂μ =
        ∫ z, B (fderiv ℝ k (y - z)) (w_u z) ∂μ := by
      simpa only [sub_sub_cancel] using
        (integral_sub_left_eq_self (μ := μ) (fun z ↦ B (fderiv ℝ k z) (w_u (y - z))) y).symm
    rw [hswap, hL_eval]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    simp only [L_i, B, ContinuousLinearMap.comp_apply, innerSLFlip_apply_apply,
      ContinuousLinearMap.apply_apply, ContinuousLinearMap.precompL_apply,
      ContinuousLinearMap.lsmul_apply]
  have hstep2 :
      (∑ i, ∫ z, ⟪A (stdOrthonormalBasis ℝ E i)
        ((fderiv ℝ k (y - z) (stdOrthonormalBasis ℝ E i)) • w_u z), w⟫_ℝ ∂μ) =
      ∫ z, ∑ i, ⟪A (stdOrthonormalBasis ℝ E i)
        ((fderiv ℝ k (y - z) (stdOrthonormalBasis ℝ E i)) • w_u z), w⟫_ℝ ∂μ := by
    symm
    refine integral_finsetSum Finset.univ fun i _ ↦ ?_
    set b_i := stdOrthonormalBasis ℝ E i
    let L_i : (E →L[ℝ] V) →L[ℝ] ℝ :=
      (innerSLFlip ℝ w).comp ((A b_i).comp (ContinuousLinearMap.apply ℝ V b_i))
    have hLi : Integrable (fun z ↦ L_i (B (fderiv ℝ k (y - z)) (w_u z))) μ :=
      L_i.integrable_comp hconv_int
    exact hLi.congr (.of_forall fun z ↦ by
      simp only [L_i, B, ContinuousLinearMap.comp_apply, innerSLFlip_apply_apply,
        ContinuousLinearMap.apply_apply, ContinuousLinearMap.precompL_apply,
        ContinuousLinearMap.lsmul_apply])
  rw [hstep1, hstep2, ← integral_neg]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  dsimp only
  by_cases hz : z ∈ (Ω : Set E)
  · rw [hφ_apply, inner_neg_right, neg_neg, inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [w_u]
    rw [Set.indicator_of_mem hz, map_smul, real_inner_smul_left, real_inner_smul_right,
      adjointSymbolCLM_apply, inner_adjointSymbol_right]
  · have hφ0 : (φ : E → W) =ᶠ[𝓝 z] 0 :=
      notMem_tsupport_iff_eventuallyEq.mp fun hm ↦ hz (φ.tsupport_subset hm)
    have h0 : firstOrderApply (adjointSymbolCLM A) φ z = 0 := by
      rw [firstOrderApply_def, hφ0.fderiv_eq]
      simp only [fderiv_zero, Pi.zero_apply, zero_apply, map_zero, Finset.sum_const_zero]
    dsimp only [w_u]
    rw [h0, Set.indicator_of_notMem hz]
    simp only [smul_zero, map_zero, inner_zero_left, Finset.sum_const_zero, inner_zero_right,
      neg_zero]

private theorem enorm_firstOrderApply_normed_convolution_le [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure]
    (A : E →L[ℝ] (V →L[ℝ] W)) {Ω : Opens E} {u : E → V} (hu : MemBVA A μ Ω u)
    (ρ : ContDiffBump (0 : E)) {y : E} (hy : closedBall y ρ.rOut ⊆ (Ω : Set E)) :
    ‖firstOrderApply A
        (ρ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] ((Ω : Set E).indicator u)) y‖ₑ ≤
      ∫⁻ z, ENNReal.ofReal (ρ.normed μ (y - z)) ∂(aDerivMeasure A μ Ω u).variation := by
  set k : E → ℝ := ρ.normed μ
  set h : E → V := k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] ((Ω : Set E).indicator u)
  set m_u : VectorMeasure E W := aDerivMeasure A μ Ω u
  have hm_u : HasADerivMeasure A μ Ω u m_u := hu.hasADerivMeasure
  have _ : IsFiniteMeasure m_u.variation := isFiniteMeasure_variation_of_finiteDimensional m_u
  have hk_sub_cs : HasCompactSupport (fun z : E ↦ k (y - z)) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall y ρ.rOut) fun z hz ↦ by
      have hmem : y - z ∈ tsupport k := subset_tsupport k hz
      rw [ρ.tsupport_normed_eq, mem_closedBall_zero_iff] at hmem
      simpa [mem_closedBall, dist_eq_norm, norm_sub_rev] using hmem
  have hk_int : Integrable (fun z ↦ k (y - z)) m_u.variation :=
    (ρ.continuous_normed.comp
      (continuous_const.sub continuous_id)).integrable_of_hasCompactSupport hk_sub_cs
  have hk_cd1 : ContDiff ℝ (1 : ℕ∞) k := ρ.contDiff_normed
  have hinner (w : W) (hw : ‖w‖ ≤ 1) :
      ⟪firstOrderApply A h y, w⟫_ℝ ≤ ∫ z, k (y - z) ∂m_u.variation := by
    let φ : 𝓓^{1}(Ω, W) :=
      ⟨fun z ↦ k (y - z) • w,
        (hk_cd1.comp (contDiff_const.sub contDiff_id)).smul contDiff_const,
        hk_sub_cs.smul_right,
        (tsupport_smul_subset_left _ _).trans <|
          (closure_minimal (fun z hz ↦ by
            have hkz : y - z ∈ tsupport k := subset_tsupport k hz
            rw [ρ.tsupport_normed_eq, mem_closedBall_zero_iff] at hkz
            simpa [mem_closedBall, dist_eq_norm, norm_sub_rev] using hkz)
            isClosed_closedBall).trans hy⟩
    have hpair_eq : ⟪firstOrderApply A h y, w⟫_ℝ =
        -∫ z, ⟪u z, firstOrderApply (adjointSymbolCLM A) φ z⟫_ℝ ∂μ :=
      inner_firstOrderApply_normed_convolution_eq A hu.integrableOn ρ y w φ (fun _ ↦ rfl)
    rw [hpair_eq, (hasADerivMeasure_iff.mp hm_u).2.2 φ, neg_neg]
    have hnorm_le := MeasureTheory.VectorMeasure.norm_integral_le_integral_norm
      (B := (innerSL ℝ : W →L[ℝ] W →L[ℝ] ℝ)) (μ := m_u) (f := (φ : E → W))
    have hφ_int : Integrable (fun z ↦ ‖(φ : E → W) z‖) m_u.variation :=
      φ.continuous.norm.integrable_of_hasCompactSupport φ.hasCompactSupport.norm
    calc ∫ᵛ z, (φ : E → W) z ∂[innerSL ℝ; m_u]
        ≤ ‖∫ᵛ z, (φ : E → W) z ∂[innerSL ℝ; m_u]‖ := le_abs_self _
      _ ≤ ‖(innerSL ℝ : W →L[ℝ] W →L[ℝ] ℝ)‖ * ∫ z, ‖(φ : E → W) z‖ ∂m_u.variation := hnorm_le
      _ ≤ 1 * ∫ z, ‖(φ : E → W) z‖ ∂m_u.variation :=
          mul_le_mul_of_nonneg_right norm_innerSL_le_one' (integral_nonneg fun _ ↦ norm_nonneg _)
      _ = ∫ z, ‖(φ : E → W) z‖ ∂m_u.variation := one_mul _
      _ ≤ ∫ z, k (y - z) ∂m_u.variation := by
          refine integral_mono hφ_int hk_int fun z ↦ ?_
          change ‖k (y - z) • w‖ ≤ k (y - z)
          rw [norm_smul, Real.norm_of_nonneg (ρ.nonneg_normed _)]
          exact mul_le_of_le_one_right (ρ.nonneg_normed _) hw
  have hreal_le : ‖firstOrderApply A h y‖ ≤ ∫ z, k (y - z) ∂m_u.variation := by
    by_cases h0 : firstOrderApply A h y = 0
    · rw [h0, norm_zero]
      exact integral_nonneg fun z ↦ ρ.nonneg_normed _
    · let w : W := ‖firstOrderApply A h y‖⁻¹ • firstOrderApply A h y
      have hw : ‖w‖ ≤ 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)]
      have hinner_eq : ⟪firstOrderApply A h y, w⟫_ℝ = ‖firstOrderApply A h y‖ := by
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0), one_mul]
      rw [← hinner_eq]
      exact hinner w hw
  rw [← ofReal_norm, ← ofReal_integral_eq_lintegral_ofReal hk_int
    (.of_forall fun z ↦ ρ.nonneg_normed _)]
  exact ENNReal.ofReal_le_ofReal hreal_le

end PointwiseCalculus

/-! ### Section 2: Boundary Chart Geometry and Partition of Unity -/

section BoundaryGeometry

private theorem closedBall_shift_subset_of_boundaryGraphChart {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {r₀ M : ℝ} (hd : 0 < d) (hr₀ : 0 < r₀) (hM : 0 < M)
    (hΩ_open : IsOpen Ω) (C : BoundaryGraphChart d)
    (hlip : ∀ a b : EuclideanSpace ℝ (Fin (d - 1)), |C.profile a - C.profile b| ≤ M * ‖a - b‖)
    (hmatch : C.MatchesCylinder r₀ M Ω) {t δ : ℝ} (ht0 : 0 < t) (ht : t ≤ r₀ / 4)
    (hδ0 : 0 < δ) (hδ : δ ≤ t / (2 * (M + 2))) {x : EuclideanSpace ℝ (Fin d)}
    (hx_cl : x ∈ closure Ω) (hx_ball : x ∈ ball C.center (r₀ / 2)) :
    closedBall (x + t • C.rotation.symm (euclideanSplitJoin 0 1)) δ ⊆ Ω := by
  set v : EuclideanSpace ℝ (Fin d) := C.rotation.symm (euclideanSplitJoin 0 1)
  have hv_norm : ‖v‖ = 1 := by
    have hsq : ‖v‖ ^ 2 = 1 := by
      rw [C.rotation.symm.norm_map, norm_sq_euclideanSplitJoin hd]
      simp
    nlinarith [norm_nonneg v]
  have hx_ball' : x ∈ ball C.center r₀ := by
    rw [mem_ball] at hx_ball ⊢
    linarith
  have hx_prof : C.profile (tangentialCoord (C.toCoord x)) ≤ verticalCoord (C.toCoord x) := by
    have hx_union : x ∈ Ω ∪ frontier Ω := by
      rw [closure_eq_interior_union_frontier, hΩ_open.interior_eq] at hx_cl
      exact hx_cl
    rcases hx_union with hxΩ | hxfr
    · have hmem : C.toCoord x ∈ C.toCoord '' Ω ∩ boundaryCylinder d r₀ M :=
        ⟨⟨x, hxΩ, rfl⟩, C.toCoord_mem_boundaryCylinder_of_mem_ball hr₀ hM.le hx_ball'⟩
      rw [(C.matchesCylinder_iff.mp hmatch).1] at hmem
      exact hmem.2.le
    · have hmem : x ∈ ball C.center r₀ ∩ frontier Ω := ⟨hx_ball', hxfr⟩
      rw [C.inter_ball_frontier_eq hmatch hr₀ hM.le] at hmem
      exact hmem.2.ge
  intro z hz
  rw [mem_closedBall, dist_eq_norm] at hz
  set w : EuclideanSpace ℝ (Fin d) := z - (x + t • v)
  have hw_norm : ‖w‖ ≤ δ := hz
  have hδ_lt : δ < r₀ / 4 := by
    have hden : (4 : ℝ) < 2 * (M + 2) := by linarith
    have hdiv : t / (2 * (M + 2)) < t / 4 :=
      div_lt_div_of_pos_left ht0 (by positivity) hden
    linarith
  have hz_ball : z ∈ ball C.center r₀ := by
    rw [mem_ball] at hx_ball ⊢
    calc dist z C.center
        ≤ dist z (x + t • v) + dist (x + t • v) x + dist x C.center := by
          linarith [dist_triangle z (x + t • v) C.center, dist_triangle (x + t • v) x C.center]
      _ ≤ δ + t * ‖v‖ + dist x C.center := by
          rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg ht0.le]
          linarith [hw_norm]
      _ < r₀ := by rw [hv_norm, mul_one]; linarith
  have hz_cyl : C.toCoord z ∈ boundaryCylinder d r₀ M :=
    C.toCoord_mem_boundaryCylinder_of_mem_ball hr₀ hM.le hz_ball
  have hsplit : C.toCoord z = C.toCoord x + (t • euclideanSplitJoin 0 1 + C.rotation w) := by
    rw [BoundaryGraphChart.toCoord_apply, BoundaryGraphChart.toCoord_apply]
    have hv_rot : C.rotation v = euclideanSplitJoin 0 1 := C.rotation.apply_symm_apply _
    rw [← hv_rot, ← map_smul, ← map_add, ← map_add]
    congr 1
    simp only [w]
    abel
  have htang_smul : tangentialCoord (t • (@euclideanSplitJoin d 0 1)) = 0 := by
    ext i
    rw [tangentialCoord_apply]
    simp [euclideanSplitJoin_apply, i.isLt]
  have hvert_smul : verticalCoord (t • (@euclideanSplitJoin d 0 1)) = t := by
    rw [verticalCoord_apply_of_pos hd]
    simp [euclideanSplitJoin_apply]
  have htang_eq : tangentialCoord (C.toCoord z) =
      tangentialCoord (C.toCoord x) + tangentialCoord (C.rotation w) := by
    rw [hsplit, tangentialCoord_add, tangentialCoord_add, htang_smul, zero_add]
  have hvert_eq : verticalCoord (C.toCoord z) =
      verticalCoord (C.toCoord x) + t + verticalCoord (C.rotation w) := by
    rw [hsplit, verticalCoord_add, verticalCoord_add, hvert_smul, add_assoc]
  have htang_dist : ‖tangentialCoord (C.toCoord z) - tangentialCoord (C.toCoord x)‖ ≤ δ := by
    rw [htang_eq, add_sub_cancel_left]
    exact (norm_tangentialCoord_le _).trans (by rw [C.rotation.norm_map]; exact hw_norm)
  have hvert_w : |verticalCoord (C.rotation w)| ≤ δ := by
    have hv1 : |verticalCoord (C.rotation w)| ≤ ‖C.rotation w‖ := by
      simpa [verticalCoord_apply_of_pos hd] using
        PiLp.norm_apply_le (C.rotation w) ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩
    exact hv1.trans (by rw [C.rotation.norm_map]; exact hw_norm)
  have hprof_diff := hlip (tangentialCoord (C.toCoord z)) (tangentialCoord (C.toCoord x))
  have hprof_le : C.profile (tangentialCoord (C.toCoord z)) ≤
      C.profile (tangentialCoord (C.toCoord x)) + M * δ := by
    have h1 := (abs_le.mp hprof_diff).2
    have h2 : M * ‖tangentialCoord (C.toCoord z) - tangentialCoord (C.toCoord x)‖ ≤ M * δ :=
      mul_le_mul_of_nonneg_left htang_dist hM.le
    linarith
  have hMδ_lt : (M + 1) * δ < t := by
    have hpos : 0 < 2 * (M + 2) := by positivity
    have h1 : (M + 1) * δ ≤ (M + 1) * (t / (2 * (M + 2))) :=
      mul_le_mul_of_nonneg_left hδ (by positivity)
    have h2 : (M + 1) * (t / (2 * (M + 2))) < t := by
      rw [mul_div_assoc', div_lt_iff₀ hpos]
      nlinarith
    linarith
  have hstrict : C.profile (tangentialCoord (C.toCoord z)) < verticalCoord (C.toCoord z) := by
    have hv_lo : -δ ≤ verticalCoord (C.rotation w) := (abs_le.mp hvert_w).1
    linarith
  have hmem : C.toCoord z ∈ C.toCoord '' Ω ∩ boundaryCylinder d r₀ M := by
    rw [(C.matchesCylinder_iff.mp hmatch).1]
    exact ⟨hz_cyl, hstrict⟩
  rw [mem_inter_iff, C.mem_image_toCoord, C.fromCoord_toCoord] at hmem
  exact hmem.1

private theorem exists_boundary_partition_and_shifts {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ (m : ℕ) (η : Option (Fin m) → 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ))
      (v : Option (Fin m) → EuclideanSpace ℝ (Fin d)) (t δ : ℕ → ℝ),
      (∀ i x, 0 ≤ η i x) ∧
      (∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin d))), ∑ i, η i x = 1) ∧
      (∀ i, ‖v i‖ ≤ 1) ∧
      (∀ n, 0 < t n) ∧ (∀ n, 0 < δ n) ∧
      Tendsto t atTop (𝓝 0) ∧ Tendsto δ atTop (𝓝 0) ∧
      ∀ i n x, x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin d))) ∩ tsupport (η i : _ → ℝ) →
        closedBall (x + t n • v i) (δ n) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
  classical
  set E := EuclideanSpace ℝ (Fin d)
  obtain ⟨hbdd, r₀, M, hLip⟩ := isBoundedLipschitzDomain_iff.mp hΩ
  obtain ⟨hd, hr₀, hM, hΩ_open, hcharts⟩ := hasLipschitzBoundary_iff.mp hLip
  have hcl_compact : IsCompact (closure (Ω : Set E)) := hbdd.isCompact_closure
  have hfr_compact : IsCompact (frontier (Ω : Set E)) :=
    hcl_compact.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hfr_cover : frontier (Ω : Set E) ⊆ ⋃ z : frontier (Ω : Set E), ball (z : E) (r₀ / 2) := by
    intro z hz
    exact mem_iUnion.mpr ⟨⟨z, hz⟩, mem_ball_self (by positivity)⟩
  obtain ⟨s, hs⟩ := hfr_compact.elim_finite_subcover
    (fun z : frontier (Ω : Set E) ↦ ball (z : E) (r₀ / 2))
    (fun _ ↦ isOpen_ball) hfr_cover
  set m : ℕ := Fintype.card s
  let e : Fin m ≃ s := (Fintype.equivFin s).symm
  have hC_ex : ∀ j : Fin m, ∃ C : BoundaryGraphChart d,
      C.center = ((e j : frontier (Ω : Set E)) : E) ∧ C.profile 0 = 0 ∧
      (∀ a b, |C.profile a - C.profile b| ≤ M * ‖a - b‖) ∧
      C.MatchesCylinder r₀ M (Ω : Set E) :=
    fun j ↦ hcharts ((e j : frontier (Ω : Set E)) : E) (e j : frontier (Ω : Set E)).property
  choose C hC_center _ hC_lip hC_match using hC_ex
  let U : Option (Fin m) → Set E := fun i ↦
    match i with
    | none => (Ω : Set E)
    | some j => ball (C j).center (r₀ / 2)
  have hU_open : ∀ i, IsOpen (U i) := by
    rintro (_ | j)
    · exact Ω.isOpen
    · exact isOpen_ball
  have hcl_cover : closure (Ω : Set E) ⊆ ⋃ i, U i := by
    intro x hx
    have hx_union : x ∈ (Ω : Set E) ∪ frontier (Ω : Set E) := by
      rw [closure_eq_interior_union_frontier, hΩ_open.interior_eq] at hx
      exact hx
    rcases hx_union with hxΩ | hxfr
    · exact mem_iUnion.mpr ⟨none, hxΩ⟩
    · obtain ⟨z, hz_s, hxz⟩ := mem_iUnion₂.mp (hs hxfr)
      refine mem_iUnion.mpr ⟨some (e.symm ⟨z, hz_s⟩), ?_⟩
      change x ∈ ball (C (e.symm ⟨z, hz_s⟩)).center (r₀ / 2)
      rw [hC_center, e.apply_symm_apply]
      exact hxz
  obtain ⟨χ, hχ01, hχ1, hχ_supp⟩ := TestFunction.exists_cutoff_tsupport_subset
    (n := (⊤ : ℕ∞)) (Ω := (⊤ : Opens E)) hcl_compact
    ((isOpen_iUnion hU_open).mem_nhdsSet.mpr hcl_cover) (subset_univ _)
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E)
    (isClosed_tsupport (χ : E → ℝ)) U hU_open hχ_supp
  let η : Option (Fin m) → 𝓓((⊤ : Opens E), ℝ) := fun i ↦
    ⟨fun x ↦ ρ i x * χ x,
      ((ρ i).contMDiff.contDiff.of_le (by simp)).mul χ.contDiff,
      χ.hasCompactSupport.mul_left, subset_univ _⟩
  have hη_nonneg : ∀ i x, 0 ≤ η i x := fun i x ↦ mul_nonneg (ρ.nonneg i x) (hχ01 x).1
  have hη_supp : ∀ i, tsupport (η i : E → ℝ) ⊆ U i := fun i ↦
    (tsupport_mul_subset_left (f := fun x ↦ ρ i x) (g := (χ : E → ℝ))).trans (hρ i)
  have hη_sum : ∀ x ∈ closure (Ω : Set E), ∑ i, η i x = 1 := by
    intro x hx
    have hχx : χ x = 1 :=
      (eventually_nhdsSet_iff_forall.mp hχ1 x hx).self_of_nhds
    have hx_supp : x ∈ tsupport (χ : E → ℝ) :=
      subset_tsupport _ (by rw [Function.mem_support, hχx]; exact one_ne_zero)
    have hsum : ∑ i : Option (Fin m), ρ i x = 1 := by
      simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one hx_supp
    change ∑ i, ρ i x * χ x = 1
    rw [← Finset.sum_mul, hsum, hχx, one_mul]
  let v : Option (Fin m) → E := fun i ↦
    match i with
    | none => 0
    | some j => (C j).rotation.symm (euclideanSplitJoin 0 1)
  have hv_norm : ∀ i, ‖v i‖ ≤ 1 := by
    rintro (_ | j)
    · simp [v]
    · have hsq : ‖v (some j)‖ ^ 2 = 1 := by
        change ‖(C j).rotation.symm (euclideanSplitJoin 0 1)‖ ^ 2 = 1
        rw [(C j).rotation.symm.norm_map, norm_sq_euclideanSplitJoin hd]
        simp
      have h1 : ‖v (some j)‖ = 1 := by nlinarith [norm_nonneg (v (some j))]
      exact h1.le
  obtain ⟨δ₀, hδ₀, hδ₀_sub⟩ :=
    (η none).hasCompactSupport.isCompact.exists_cthickening_subset_open Ω.isOpen (hη_supp none)
  let t : ℕ → ℝ := fun n ↦ (r₀ / 4) / ((n : ℝ) + 1)
  let δ : ℕ → ℝ := fun n ↦ min (δ₀ / 2) (t n / (2 * (M + 2)))
  have ht_pos : ∀ n, 0 < t n := fun n ↦ div_pos (by positivity) (by positivity)
  have hδ_pos : ∀ n, 0 < δ n := fun n ↦
    lt_min (by positivity) (div_pos (ht_pos n) (by positivity))
  have ht_tendsto : Tendsto t atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [t, div_eq_mul_inv, mul_zero] using h1.const_mul (r₀ / 4)
  have hδ_tendsto : Tendsto δ atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ (hδ_pos n).le) (fun n ↦ min_le_right _ _) ?_
    simpa only [zero_div] using ht_tendsto.div_const (2 * (M + 2))
  refine ⟨m, η, v, t, δ, hη_nonneg, hη_sum, hv_norm, ht_pos, hδ_pos, ht_tendsto, hδ_tendsto, ?_⟩
  rintro (_ | j) n x ⟨hx_cl, hx_ts⟩
  · intro z hz
    have hsub : closedBall x (δ n) ⊆ cthickening δ₀ (tsupport (η none : E → ℝ)) :=
      (closedBall_subset_closedBall ((min_le_left _ _).trans (by linarith))).trans
        (closedBall_subset_cthickening hx_ts δ₀)
    exact hδ₀_sub (hsub (by simpa [v] using hz))
  · have ht_le : t n ≤ r₀ / 4 :=
      div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact closedBall_shift_subset_of_boundaryGraphChart hd hr₀ hM hΩ_open (C j) (hC_lip j)
      (hC_match j) (ht_pos n) ht_le (hδ_pos n) (min_le_right _ _) hx_cl (hη_supp (some j) hx_ts)

end BoundaryGeometry

/-! ### Section 3: Weighted Tonelli, $L^1$ Convergence, and Uniform Boundary Bound -/

section StrictDensityCore

variable {E V W : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

private theorem tendsto_finset_sum_zero {ι α : Type*} {l : Filter α}
    (s : Finset ι) {f : ι → α → ℝ≥0∞} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 0)) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert i s hi ih =>
      have h1 := hf i (Finset.mem_insert_self i s)
      have h2 := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
      simpa only [Finset.sum_insert hi, add_zero] using h1.add h2

private theorem lintegral_normed_bump_translate [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] (ρ : ContDiffBump (0 : E)) (c : E) :
    ∫⁻ x, ENNReal.ofReal (ρ.normed μ (x + c)) ∂μ = 1 := by
  rw [lintegral_add_right_eq_self (fun x ↦ ENNReal.ofReal (ρ.normed μ x)) c,
    ← ofReal_integral_eq_lintegral_ofReal ρ.integrable_normed (.of_forall ρ.nonneg_normed),
    ρ.integral_normed, ENNReal.ofReal_one]

private theorem weighted_tonelli_bound [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [μ.IsAddHaarMeasure] {ι : Type*} [Fintype ι]
    (A : E →L[ℝ] (V →L[ℝ] W)) {Ω : Opens E} {u : E → V} (hu : MemBVA A μ Ω u)
    (η : ι → 𝓓((⊤ : Opens E), ℝ)) (v : ι → E) (L : ι → ℝ)
    (hη_nonneg : ∀ i x, 0 ≤ η i x)
    (hη_sum : ∀ x ∈ (Ω : Set E), ∑ i, η i x = 1)
    (hη_lip : ∀ i x y, |η i x - η i y| ≤ L i * ‖x - y‖)
    (hL0 : ∀ i, 0 ≤ L i) (hv : ∀ i, ‖v i‖ ≤ 1)
    {t : ℝ} (ht0 : 0 ≤ t) (ρ : ContDiffBump (0 : E)) :
    let m_u := aDerivMeasure A μ Ω u
    ∫⁻ x in (Ω : Set E),
        (∑ i, ENNReal.ofReal (η i x) *
          ∫⁻ z, ENNReal.ofReal (ρ.normed μ (x + t • v i - z)) ∂m_u.variation) ∂μ ≤
      aTotalVariationOn A μ Ω u +
        ENNReal.ofReal ((∑ i, L i) * (t + ρ.rOut)) * aTotalVariationOn A μ Ω u := by
  intro m_u
  have hm_u : HasADerivMeasure A μ Ω u m_u := hu.hasADerivMeasure
  have _ : IsFiniteMeasure m_u.variation := isFiniteMeasure_variation_of_finiteDimensional m_u
  have hmeas_term (i : ι) :
      Measurable fun p : E × E ↦
        ENNReal.ofReal (η i p.1) * ENNReal.ofReal (ρ.normed μ (p.1 + t • v i - p.2)) :=
    ((ENNReal.continuous_ofReal.comp (η i).continuous).comp continuous_fst).measurable.mul
      (ENNReal.continuous_ofReal.comp
        (ρ.continuous_normed.comp
          ((continuous_fst.add continuous_const).sub continuous_snd))).measurable
  have hinner_bound (i : ι) (z : E) :
      ∫⁻ x in (Ω : Set E),
          ENNReal.ofReal (η i x) * ENNReal.ofReal (ρ.normed μ (x + t • v i - z)) ∂μ ≤
        ENNReal.ofReal (η i z) + ENNReal.ofReal (L i * (t + ρ.rOut)) := by
    have hpt (x : E) :
        ENNReal.ofReal (η i x) * ENNReal.ofReal (ρ.normed μ (x + t • v i - z)) ≤
          ENNReal.ofReal (η i z + L i * (t + ρ.rOut)) *
            ENNReal.ofReal (ρ.normed μ (x + t • v i - z)) := by
      by_cases hk0 : ρ.normed μ (x + t • v i - z) = 0
      · simp [hk0]
      · gcongr
        have hmem : x + t • v i - z ∈ tsupport (ρ.normed μ) := subset_tsupport _ hk0
        rw [ρ.tsupport_normed_eq, mem_closedBall_zero_iff] at hmem
        have hxz : ‖x - z‖ ≤ t + ρ.rOut := by
          calc ‖x - z‖ = ‖(x + t • v i - z) - t • v i‖ := by congr 1; abel
            _ ≤ ‖x + t • v i - z‖ + ‖t • v i‖ := norm_sub_le _ _
            _ ≤ ρ.rOut + t * ‖v i‖ := by
                rw [norm_smul, Real.norm_of_nonneg ht0]; linarith
            _ ≤ t + ρ.rOut := by nlinarith [hv i]
        have hdiff := (abs_le.mp (hη_lip i x z)).2
        have hmul := mul_le_mul_of_nonneg_left hxz (hL0 i)
        linarith
    have hmeas_x : Measurable fun x : E ↦ ENNReal.ofReal (ρ.normed μ (x + t • v i - z)) :=
      (ENNReal.continuous_ofReal.comp
        (ρ.continuous_normed.comp
          ((continuous_id.add continuous_const).sub continuous_const))).measurable
    calc ∫⁻ x in (Ω : Set E),
            ENNReal.ofReal (η i x) * ENNReal.ofReal (ρ.normed μ (x + t • v i - z)) ∂μ
        ≤ ∫⁻ x,
            ENNReal.ofReal (η i z + L i * (t + ρ.rOut)) *
              ENNReal.ofReal (ρ.normed μ (x + t • v i - z)) ∂μ :=
          (setLIntegral_le_lintegral _ _).trans (lintegral_mono hpt)
      _ = ENNReal.ofReal (η i z + L i * (t + ρ.rOut)) *
            ∫⁻ x, ENNReal.ofReal (ρ.normed μ (x + (t • v i - z))) ∂μ := by
          rw [lintegral_const_mul _ hmeas_x]
          congr 2; ext x; rw [add_sub_assoc]
      _ = ENNReal.ofReal (η i z) + ENNReal.ofReal (L i * (t + ρ.rOut)) := by
          rw [lintegral_normed_bump_translate ρ (t • v i - z), mul_one,
            ENNReal.ofReal_add (hη_nonneg i z) (mul_nonneg (hL0 i) (by linarith [ρ.rOut_pos]))]
  have hterm (i : ι) :
      ∫⁻ x in (Ω : Set E),
          ENNReal.ofReal (η i x) *
            ∫⁻ z, ENNReal.ofReal (ρ.normed μ (x + t • v i - z)) ∂m_u.variation ∂μ ≤
        ∫⁻ z, (ENNReal.ofReal (η i z) + ENNReal.ofReal (L i * (t + ρ.rOut))) ∂m_u.variation := by
    have heq :
        ∫⁻ x in (Ω : Set E),
            ENNReal.ofReal (η i x) *
              ∫⁻ z, ENNReal.ofReal (ρ.normed μ (x + t • v i - z)) ∂m_u.variation ∂μ =
          ∫⁻ z, ∫⁻ x in (Ω : Set E),
            ENNReal.ofReal (η i x) *
              ENNReal.ofReal (ρ.normed μ (x + t • v i - z)) ∂μ ∂m_u.variation := by
      have hpull (x : E) :
          ENNReal.ofReal (η i x) *
              ∫⁻ z, ENNReal.ofReal (ρ.normed μ (x + t • v i - z)) ∂m_u.variation =
            ∫⁻ z, ENNReal.ofReal (η i x) *
              ENNReal.ofReal (ρ.normed μ (x + t • v i - z)) ∂m_u.variation := by
        have hmeas_z : Measurable fun z : E ↦ ENNReal.ofReal (ρ.normed μ (x + t • v i - z)) :=
          (ENNReal.continuous_ofReal.comp
            (ρ.continuous_normed.comp (continuous_const.sub continuous_id))).measurable
        exact (lintegral_const_mul _ hmeas_z).symm
      simp_rw [hpull]
      exact lintegral_lintegral_swap (hmeas_term i).aemeasurable
    rw [heq]
    exact lintegral_mono (hinner_bound i)
  have hmeas_outer (i : ι) :
      Measurable fun x : E ↦
        ENNReal.ofReal (η i x) *
          ∫⁻ z, ENNReal.ofReal (ρ.normed μ (x + t • v i - z)) ∂m_u.variation :=
    (ENNReal.continuous_ofReal.comp (η i).continuous).measurable.mul <|
      Measurable.lintegral_prod_right' (f := fun p : E × E ↦
        ENNReal.ofReal (ρ.normed μ (p.1 + t • v i - p.2)))
        (ENNReal.continuous_ofReal.comp
          (ρ.continuous_normed.comp
            ((continuous_fst.add continuous_const).sub continuous_snd))).measurable
  have hae_mem : ∀ᵐ z ∂m_u.variation, z ∈ (Ω : Set E) := by
    rw [ae_iff]
    exact hm_u.variation_compl_domain_eq_zero
  calc ∫⁻ x in (Ω : Set E),
          (∑ i, ENNReal.ofReal (η i x) *
            ∫⁻ z, ENNReal.ofReal (ρ.normed μ (x + t • v i - z)) ∂m_u.variation) ∂μ
      = ∑ i, ∫⁻ x in (Ω : Set E),
          ENNReal.ofReal (η i x) *
            ∫⁻ z, ENNReal.ofReal (ρ.normed μ (x + t • v i - z)) ∂m_u.variation ∂μ :=
        lintegral_finsetSum Finset.univ fun i _ ↦ hmeas_outer i
    _ ≤ ∑ i, ∫⁻ z,
          (ENNReal.ofReal (η i z) + ENNReal.ofReal (L i * (t + ρ.rOut))) ∂m_u.variation :=
        Finset.sum_le_sum fun i _ ↦ hterm i
    _ = ∫⁻ z,
          ∑ i, (ENNReal.ofReal (η i z) + ENNReal.ofReal (L i * (t + ρ.rOut))) ∂m_u.variation :=
        (lintegral_finsetSum Finset.univ fun i _ ↦
          ((ENNReal.continuous_ofReal.comp (η i).continuous).measurable).add
            measurable_const).symm
    _ = ∫⁻ z,
          (1 + ENNReal.ofReal ((∑ i, L i) * (t + ρ.rOut))) ∂m_u.variation := by
        refine lintegral_congr_ae (hae_mem.mono fun z hz ↦ ?_)
        dsimp only
        rw [Finset.sum_add_distrib, ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hη_nonneg i z),
          hη_sum z hz, ENNReal.ofReal_one,
          ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ mul_nonneg (hL0 i) (by linarith [ρ.rOut_pos])),
          ← Finset.sum_mul]
    _ = (1 + ENNReal.ofReal ((∑ i, L i) * (t + ρ.rOut))) * m_u.variation Set.univ := by
        rw [lintegral_const]
    _ = aTotalVariationOn A μ Ω u +
          ENNReal.ofReal ((∑ i, L i) * (t + ρ.rOut)) * aTotalVariationOn A μ Ω u := by
        rw [hu.aDerivMeasure_variation_univ, add_mul, one_mul]

private theorem tendsto_setLIntegral_enorm_translate_convolution_sub [MeasurableSpace E]
    [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {Ω : Opens E} {u : E → V} (hu : IntegrableOn u Ω μ)
    (v : E) {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 0))
    {ρ : ℕ → ContDiffBump (0 : E)} (hρ : Tendsto (fun n ↦ (ρ n).rOut) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫⁻ x in (Ω : Set E),
      ‖((ρ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ]
          ((Ω : Set E).indicator u)) (x + t n • v) - u x‖ₑ ∂μ) atTop (𝓝 0) := by
  set w_u : E → V := (Ω : Set E).indicator u
  have hw_u : Integrable w_u μ := hu.integrable_indicator Ω.isOpen.measurableSet
  have h1 : Tendsto (fun n ↦ ∫⁻ y,
      ‖((ρ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] w_u) y - w_u y‖ₑ ∂μ)
      atTop (𝓝 0) :=
    tendsto_lintegral_enorm_normed_convolution_sub hρ hw_u
  have htv_neg : Tendsto (fun n ↦ -(t n • v)) atTop (𝓝 0) := by
    simpa only [zero_smul, neg_zero] using (ht.smul_const v).neg
  have h2_real : Tendsto (fun n ↦ ∫ x, ‖w_u (x + t n • v) - w_u x‖ ∂μ) atTop (𝓝 0) := by
    simpa only [sub_neg_eq_add, sub_zero] using hw_u.tendsto_integral_norm_translate_sub htv_neg
  have h2 : Tendsto (fun n ↦ ∫⁻ x, ‖w_u (x + t n • v) - w_u x‖ₑ ∂μ) atTop (𝓝 0) := by
    have h2' := (ENNReal.continuous_ofReal.tendsto 0).comp h2_real
    rw [ENNReal.ofReal_zero] at h2'
    refine h2'.congr fun n ↦ ?_
    dsimp only [Function.comp_def]
    have hint_n : Integrable (fun x ↦ ‖w_u (x + t n • v) - w_u x‖) μ :=
      ((hw_u.comp_add_right (t n • v)).sub hw_u).norm
    rw [ofReal_integral_eq_lintegral_ofReal hint_n (.of_forall fun _ ↦ norm_nonneg _)]
    simp_rw [ofReal_norm]
  have hsum : Tendsto (fun n ↦
      (∫⁻ y, ‖((ρ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] w_u) y -
          w_u y‖ₑ ∂μ) +
      (∫⁻ x, ‖w_u (x + t n • v) - w_u x‖ₑ ∂μ)) atTop (𝓝 0) := by
    simpa only [add_zero] using h1.add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (.of_forall fun _ ↦ zero_le) (.of_forall fun n ↦ ?_)
  set h_n := (ρ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] w_u
  have hpt : ∀ x ∈ (Ω : Set E),
      ‖h_n (x + t n • v) - u x‖ₑ ≤
        ‖h_n (x + t n • v) - w_u (x + t n • v)‖ₑ + ‖w_u (x + t n • v) - w_u x‖ₑ := by
    intro x hx
    rw [← Set.indicator_of_mem hx u]
    calc ‖h_n (x + t n • v) - w_u x‖ₑ
        = ‖(h_n (x + t n • v) - w_u (x + t n • v)) + (w_u (x + t n • v) - w_u x)‖ₑ := by
          congr 1; abel
      _ ≤ ‖h_n (x + t n • v) - w_u (x + t n • v)‖ₑ + ‖w_u (x + t n • v) - w_u x‖ₑ :=
          eNorm_add_le _ _
  have hm1 : AEMeasurable (fun x ↦ ‖h_n (x + t n • v) - w_u (x + t n • v)‖ₑ) μ :=
    ((((ρ n).hasCompactSupport_normed.continuous_convolution_left _ (ρ n).continuous_normed
        hw_u.locallyIntegrable).comp
      (continuous_id.add continuous_const)).aestronglyMeasurable.sub
      (hw_u.comp_add_right (t n • v)).aestronglyMeasurable).eNorm
  calc ∫⁻ x in (Ω : Set E), ‖h_n (x + t n • v) - u x‖ₑ ∂μ
      ≤ ∫⁻ x in (Ω : Set E),
          (‖h_n (x + t n • v) - w_u (x + t n • v)‖ₑ + ‖w_u (x + t n • v) - w_u x‖ₑ) ∂μ :=
        setLIntegral_mono_ae' Ω.isOpen.measurableSet (.of_forall hpt)
    _ ≤ ∫⁻ x,
          (‖h_n (x + t n • v) - w_u (x + t n • v)‖ₑ + ‖w_u (x + t n • v) - w_u x‖ₑ) ∂μ :=
        setLIntegral_le_lintegral _ _
    _ = (∫⁻ x, ‖h_n (x + t n • v) - w_u (x + t n • v)‖ₑ ∂μ) +
          (∫⁻ x, ‖w_u (x + t n • v) - w_u x‖ₑ ∂μ) :=
        lintegral_add_left' hm1 _
    _ = (∫⁻ y, ‖h_n y - w_u y‖ₑ ∂μ) +
          (∫⁻ x, ‖w_u (x + t n • v) - w_u x‖ₑ ∂μ) := by
        rw [lintegral_add_right_eq_self (fun y ↦ ‖h_n y - w_u y‖ₑ) (t n • v)]

private theorem norm_convolution_sub_le_of_ae_eq [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure]
    {Ω : Opens E} {u f : E → V} (hu : IntegrableOn u Ω μ)
    (huf : u =ᵐ[μ.restrict (Ω : Set E)] f)
    (ρ : ContDiffBump (0 : E)) {x y : E} (hy : closedBall y ρ.rOut ⊆ (Ω : Set E))
    {ε : ℝ} (hf : ∀ z ∈ closedBall y ρ.rOut, ‖f z - f x‖ ≤ ε) :
    ‖(ρ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] ((Ω : Set E).indicator u)) y -
        f x‖ ≤ ε := by
  set k : E → ℝ := ρ.normed μ
  set w_u : E → V := (Ω : Set E).indicator u
  have hw_u : Integrable w_u μ := hu.integrable_indicator Ω.isOpen.measurableSet
  have hconv_int : Integrable (fun s : E ↦ k s • w_u (y - s)) μ :=
    (ρ.hasCompactSupport_normed.convolutionExists_left (L := ContinuousLinearMap.lsmul ℝ ℝ)
      ρ.continuous_normed hw_u.locallyIntegrable y).integrable
  have hfx_int : Integrable (fun s : E ↦ k s • f x) μ :=
    ρ.integrable_normed.smul_const (f x)
  have hsub_eq :
      (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] w_u) y - f x =
        ∫ s, k s • (w_u (y - s) - f x) ∂μ := by
    rw [convolution_def]
    simp only [ContinuousLinearMap.lsmul_apply]
    have hfx : f x = ∫ s, k s • f x ∂μ := by
      rw [integral_smul_const, ρ.integral_normed, one_smul]
    conv_lhs => rw [hfx]
    rw [← integral_sub hconv_int hfx_int]
    refine integral_congr_ae (.of_forall fun s ↦ ?_)
    simp [smul_sub]
  have hae_wf : ∀ᵐ z ∂μ, z ∈ (Ω : Set E) → w_u z = f z := by
    rw [Filter.EventuallyEq, ae_restrict_iff' Ω.isOpen.measurableSet] at huf
    exact huf.mono fun z hz hzΩ ↦ by
      dsimp only [w_u]
      rw [Set.indicator_of_mem hzΩ]
      exact hz hzΩ
  have hmp_sub : MeasurePreserving (fun s : E ↦ y - s) μ μ := by
    simpa only [Function.comp_def, sub_eq_add_neg] using
      (measurePreserving_add_left μ y).comp (Measure.measurePreserving_neg μ)
  have hae_shift : ∀ᵐ s ∂μ, y - s ∈ (Ω : Set E) → w_u (y - s) = f (y - s) :=
    hmp_sub.quasiMeasurePreserving.ae hae_wf
  have hbound_ae : ∀ᵐ s ∂μ, ‖k s • (w_u (y - s) - f x)‖ ≤ k s * ε := by
    filter_upwards [hae_shift] with s hs
    by_cases hks : k s = 0
    · simp [hks]
    · have hs_ball : s ∈ closedBall (0 : E) ρ.rOut := by
        rw [← ρ.tsupport_normed_eq (μ := μ)]; exact subset_tsupport _ hks
      have hys_ball : y - s ∈ closedBall y ρ.rOut := by
        rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg]
        simpa [mem_closedBall_zero_iff] using hs_ball
      rw [hs (hy hys_ball), norm_smul, Real.norm_of_nonneg (ρ.nonneg_normed s)]
      exact mul_le_mul_of_nonneg_left (hf (y - s) hys_ball) (ρ.nonneg_normed s)
  rw [hsub_eq]
  calc ‖∫ s, k s • (w_u (y - s) - f x) ∂μ‖
      ≤ ∫ s, ‖k s • (w_u (y - s) - f x)‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ s, k s * ε ∂μ :=
        integral_mono_ae ((hconv_int.sub hfx_int).congr (.of_forall fun s ↦ by
          simp [smul_sub])).norm (ρ.integrable_normed.mul_const ε) hbound_ae
    _ = ε := by rw [integral_mul_const, ρ.integral_normed, one_mul]

end StrictDensityCore

/-! ### Section 4: Strict Smooth Density on Bounded Lipschitz Domains -/

section MainTheorems

/-- **Breit–Diening–Gmeineder strict smooth density with simultaneous uniform boundary convergence
on bounded Lipschitz domains**: for any constant-coefficient homogeneous first-order symbol
`A : EuclideanSpace ℝ (Fin d) →L[ℝ] (V →L[ℝ] W)`, any bounded Lipschitz domain `Ω`, and any
`u ∈ BVA A volume Ω`, there exists a sequence `ψ : ℕ → 𝓓(⊤, V)` converging strictly to `u` in
`BVA A volume Ω` and converging uniformly on `frontier Ω` to every function `f` continuous on
`closure Ω` that agrees with `u` almost everywhere on `Ω`. -/
theorem exists_testFunction_strictTendsto_and_uniformOn_frontier {d : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] (V →L[ℝ] W))
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u : BVA A volume Ω) :
    ∃ ψ : ℕ → 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), V),
      StrictTendstoBVA A volume Ω (fun n ↦ (ψ n : EuclideanSpace ℝ (Fin d) → V))
        (u : EuclideanSpace ℝ (Fin d) → V) atTop ∧
      ∀ (f : EuclideanSpace ℝ (Fin d) → V),
        ContinuousOn f (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) →
        (u : EuclideanSpace ℝ (Fin d) →
          V) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] f →
        TendstoUniformlyOn (fun n ↦ (ψ n : EuclideanSpace ℝ (Fin d) → V)) f atTop
          (frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  set E := EuclideanSpace ℝ (Fin d)
  obtain ⟨m, η, v, t, δ, hη_nonneg, hη_sum, hv_norm, ht_pos, hδ_pos, ht_tendsto, hδ_tendsto,
    hball_sub⟩ := exists_boundary_partition_and_shifts hΩ
  have hL_ex : ∀ i : Option (Fin m), ∃ L : ℝ, 0 ≤ L ∧
      (∀ x : E, ‖fderiv ℝ (η i : E → ℝ) x‖ ≤ L) ∧ ∀ x y : E, |η i x - η i y| ≤ L * ‖x - y‖ :=
    fun i ↦ exists_lipschitz_bound_of_testFunction (η i)
  choose L hL0 hL_fd hL_lip using hL_ex
  set w_u : E → V := (Ω : Set E).indicator (u : E → V)
  have hw_u : Integrable w_u volume := u.integrableOn.integrable_indicator Ω.isOpen.measurableSet
  let ρ : ℕ → ContDiffBump (0 : E) := fun n ↦
    ⟨δ n / 2, δ n, half_pos (hδ_pos n), half_lt_self (hδ_pos n)⟩
  have hρ_rOut (n : ℕ) : (ρ n).rOut = δ n := rfl
  have hρ_tendsto : Tendsto (fun n ↦ (ρ n).rOut) atTop (𝓝 0) := hδ_tendsto
  let h : ℕ → E → V := fun n ↦
    ((ρ n).normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w_u
  have hh_cd (n : ℕ) : ContDiff ℝ ∞ (h n) :=
    (ρ n).hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (ρ n).contDiff_normed hw_u.locallyIntegrable
  let g : ℕ → Option (Fin m) → E → V := fun n i x ↦ h n (x + t n • v i)
  have hg_cd (n : ℕ) (i : Option (Fin m)) : ContDiff ℝ ∞ (g n i) :=
    (hh_cd n).comp (contDiff_id.add contDiff_const)
  let ψ : ℕ → 𝓓((⊤ : Opens E), V) := fun n ↦
    ⟨fun x ↦ ∑ i : Option (Fin m), η i x • g n i x,
      ContDiff.sum fun i _ ↦ (η i).contDiff.smul (hg_cd n i),
      HasCompactSupport.of_support_subset_isCompact
        (Finset.univ.isCompact_biUnion fun i _ ↦ (η i).hasCompactSupport.isCompact)
        (fun x hx ↦ by
          by_contra hnot
          refine hx (Finset.sum_eq_zero fun i _ ↦ ?_)
          have hi : x ∉ tsupport (η i : E → ℝ) := fun hmem ↦
            hnot (mem_biUnion (Finset.mem_univ i) hmem)
          simp [image_eq_zero_of_notMem_tsupport hi]),
      subset_univ _⟩
  have hη_sum_Ω : ∀ x ∈ (Ω : Set E), ∑ i, η i x = 1 :=
    fun x hx ↦ hη_sum x (subset_closure hx)
  have hη_le_one (i : Option (Fin m)) {x : E} (hx : x ∈ (Ω : Set E)) : η i x ≤ 1 := by
    calc η i x ≤ ∑ j, η j x :=
          Finset.single_le_sum (fun j _ ↦ hη_nonneg j x) (Finset.mem_univ i)
      _ = 1 := hη_sum_Ω x hx
  have hg_L1 (i : Option (Fin m)) :
      Tendsto (fun n ↦ ∫⁻ x in (Ω : Set E), ‖g n i x - (u : E → V) x‖ₑ ∂volume) atTop (𝓝 0) :=
    tendsto_setLIntegral_enorm_translate_convolution_sub u.integrableOn (v i) ht_tendsto hρ_tendsto
  have hψ_L1 :
      Tendsto (fun n ↦ ∫⁻ x in (Ω : Set E), ‖(ψ n : E → V) x - (u : E → V) x‖ₑ ∂volume)
        atTop (𝓝 0) := by
    have hsum : Tendsto (fun n ↦
        ∑ i : Option (Fin m), ∫⁻ x in (Ω : Set E), ‖g n i x - (u : E → V) x‖ₑ ∂volume)
        atTop (𝓝 0) :=
      tendsto_finset_sum_zero Finset.univ fun i _ ↦ hg_L1 i
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (.of_forall fun _ ↦ zero_le) (.of_forall fun n ↦ ?_)
    have hpt : ∀ x ∈ (Ω : Set E),
        ‖(ψ n : E → V) x - (u : E → V) x‖ₑ ≤ ∑ i, ‖g n i x - (u : E → V) x‖ₑ := by
      intro x hx
      have hdiff : (ψ n : E → V) x - (u : E → V) x =
          ∑ i : Option (Fin m), η i x • (g n i x - (u : E → V) x) := by
        change (∑ i, η i x • g n i x) - (u : E → V) x = _
        simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hη_sum_Ω x hx, one_smul]
      rw [hdiff]
      refine (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [eNorm_smul, Real.eNorm_of_nonneg (hη_nonneg i x)]
      exact mul_le_of_le_one_left zero_le (ENNReal.ofReal_le_one.mpr (hη_le_one i hx))
    calc ∫⁻ x in (Ω : Set E), ‖(ψ n : E → V) x - (u : E → V) x‖ₑ ∂volume
        ≤ ∫⁻ x in (Ω : Set E), ∑ i, ‖g n i x - (u : E → V) x‖ₑ ∂volume :=
          setLIntegral_mono_ae' Ω.isOpen.measurableSet (.of_forall hpt)
      _ = ∑ i, ∫⁻ x in (Ω : Set E), ‖g n i x - (u : E → V) x‖ₑ ∂volume :=
          lintegral_finsetSum' Finset.univ fun i _ ↦
            (((hg_cd n i).continuous.aestronglyMeasurable.mono_measure Measure.restrict_le_self).sub
              u.integrableOn.aestronglyMeasurable).eNorm
  set m_u : VectorMeasure E W := aDerivMeasure A volume Ω u
  have _ : IsFiniteMeasure m_u.variation := isFiniteMeasure_variation_of_finiteDimensional m_u
  set C_comm : ℝ := (∑ i, L i) * ∑ k, ‖A (stdOrthonormalBasis ℝ E k)‖
  have hC_comm0 : 0 ≤ C_comm := by
    exact mul_nonneg (Finset.sum_nonneg fun i _ ↦ hL0 i)
      (Finset.sum_nonneg fun k _ ↦ norm_nonneg _)
  have htv_bound (n : ℕ) :
      aTotalVariationOn A volume Ω (ψ n : E → V) ≤
        aTotalVariationOn A volume Ω u +
          (ENNReal.ofReal ((∑ i, L i) * (t n + δ n)) * aTotalVariationOn A volume Ω u +
            ENNReal.ofReal C_comm *
              ∑ i, ∫⁻ x in (Ω : Set E), ‖g n i x - (u : E → V) x‖ₑ ∂volume) := by
    rw [((ψ n).contDiff.of_le (by simp)).aTotalVariationOn_eq_setLIntegral_enorm]
    have hpt : ∀ x ∈ (Ω : Set E),
        ‖firstOrderApply A (ψ n : E → V) x‖ₑ ≤
          (∑ i, ENNReal.ofReal (η i x) *
            ∫⁻ z, ENNReal.ofReal ((ρ n).normed volume (x + t n • v i - z)) ∂m_u.variation) +
          ENNReal.ofReal C_comm * ∑ i, ‖g n i x - (u : E → V) x‖ₑ := by
      intro x hx
      have hfd_sum_zero (k : Fin (Module.finrank ℝ E)) :
          ∑ i : Option (Fin m), fderiv ℝ (η i : E → ℝ) x (stdOrthonormalBasis ℝ E k) = 0 := by
        have h1 : HasFDerivAt (fun y : E ↦ ∑ i : Option (Fin m), η i y)
            (∑ i : Option (Fin m), fderiv ℝ (η i : E → ℝ) x) x :=
          HasFDerivAt.fun_sum fun i _ ↦ ((η i).contDiff.differentiable (by simp) x).hasFDerivAt
        have heq : (fun y : E ↦ ∑ i : Option (Fin m), η i y) =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
          Filter.eventuallyEq_of_mem (Ω.isOpen.mem_nhds hx) hη_sum_Ω
        have h2 : HasFDerivAt (fun y : E ↦ ∑ i : Option (Fin m), η i y) (0 : E →L[ℝ] ℝ) x :=
          (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) x).congr_of_eventuallyEq heq
        have h3 : (∑ i : Option (Fin m), fderiv ℝ (η i : E → ℝ) x) (stdOrthonormalBasis ℝ E k) =
            0 := by
          simpa only [zero_apply] using
            DFunLike.congr_fun (h1.unique h2) (stdOrthonormalBasis ℝ E k)
        simpa only [FunLike.coe_sum, Finset.sum_apply] using h3
      have hdecomp :
          firstOrderApply A (ψ n : E → V) x =
            (∑ i, η i x • firstOrderApply A (g n i) x) +
              ∑ i, ∑ k, (fderiv ℝ (η i : E → ℝ) x (stdOrthonormalBasis ℝ E k)) •
                A (stdOrthonormalBasis ℝ E k) (g n i x - (u : E → V) x) := by
        have h0 :
            firstOrderApply A (ψ n : E → V) x =
              (∑ i, η i x • firstOrderApply A (g n i) x) +
                ∑ i, ∑ k, (fderiv ℝ (η i : E → ℝ) x (stdOrthonormalBasis ℝ E k)) •
                  A (stdOrthonormalBasis ℝ E k) (g n i x) := by
          change firstOrderApply A (fun y ↦ ∑ i, η i y • g n i y) x = _
          rw [firstOrderApply_sum_fun Finset.univ A (u := fun i y ↦ η i y • g n i y) fun i _ ↦
            ((η i).contDiff.differentiable (by simp) x).smul
              ((hg_cd n i).differentiable (by simp) x)]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          exact firstOrderApply_smul_fun A
            ((η i).contDiff.differentiable (by simp) x) ((hg_cd n i).differentiable (by simp) x)
        have hzero :
            ∑ i, ∑ k, (fderiv ℝ (η i : E → ℝ) x (stdOrthonormalBasis ℝ E k)) •
              A (stdOrthonormalBasis ℝ E k) ((u : E → V) x) = 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          rw [← Finset.sum_smul, hfd_sum_zero k, zero_smul]
        rw [h0]
        congr 1
        rw [← sub_zero (∑ i, ∑ k, _), ← hzero, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [map_sub, smul_sub]
      rw [hdecomp]
      refine (eNorm_add_le _ _).trans (add_le_add ?_ ?_)
      · refine (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        rw [eNorm_smul, Real.eNorm_of_nonneg (hη_nonneg i x)]
        by_cases hts : x ∈ tsupport (η i : E → ℝ)
        · gcongr
          rw [firstOrderApply_comp_add_right]
          exact enorm_firstOrderApply_normed_convolution_le A u.memBVA (ρ n)
            (hball_sub i n x ⟨subset_closure hx, hts⟩)
        · simp [image_eq_zero_of_notMem_tsupport hts]
      · rw [Finset.mul_sum]
        refine (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        have hnorm_i :
            ‖∑ k, (fderiv ℝ (η i : E → ℝ) x (stdOrthonormalBasis ℝ E k)) •
                A (stdOrthonormalBasis ℝ E k) (g n i x - (u : E → V) x)‖ ≤
              C_comm * ‖g n i x - (u : E → V) x‖ := by
          have hLi : L i ≤ ∑ j, L j :=
            Finset.single_le_sum (fun j _ ↦ hL0 j) (Finset.mem_univ i)
          calc ‖∑ k, (fderiv ℝ (η i : E → ℝ) x (stdOrthonormalBasis ℝ E k)) •
                  A (stdOrthonormalBasis ℝ E k) (g n i x - (u : E → V) x)‖
              ≤ ∑ k, ‖(fderiv ℝ (η i : E → ℝ) x (stdOrthonormalBasis ℝ E k)) •
                  A (stdOrthonormalBasis ℝ E k) (g n i x - (u : E → V) x)‖ := norm_sum_le _ _
            _ ≤ ∑ k, L i * ‖A (stdOrthonormalBasis ℝ E k)‖ * ‖g n i x - (u : E → V) x‖ := by
                refine Finset.sum_le_sum fun k _ ↦ ?_
                rw [norm_smul, mul_assoc]
                have hfd_k : ‖fderiv ℝ (η i : E → ℝ) x (stdOrthonormalBasis ℝ E k)‖ ≤ L i := by
                  have h1 := (fderiv ℝ (η i : E → ℝ) x).le_opNorm (stdOrthonormalBasis ℝ E k)
                  rw [(stdOrthonormalBasis ℝ E).orthonormal.1 k, mul_one] at h1
                  exact h1.trans (hL_fd i x)
                exact mul_le_mul hfd_k ((A _).le_opNorm _) (norm_nonneg _) (hL0 i)
            _ = (L i * ∑ k, ‖A (stdOrthonormalBasis ℝ E k)‖) * ‖g n i x - (u : E → V) x‖ := by
                rw [← Finset.sum_mul, ← Finset.mul_sum]
            _ ≤ C_comm * ‖g n i x - (u : E → V) x‖ := by
                refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
                exact mul_le_mul_of_nonneg_right hLi (Finset.sum_nonneg fun k _ ↦ norm_nonneg _)
        rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hC_comm0]
        exact ENNReal.ofReal_le_ofReal hnorm_i
    have hm_first :
        Measurable fun x : E ↦
          ∑ i : Option (Fin m), ENNReal.ofReal (η i x) *
            ∫⁻ z, ENNReal.ofReal ((ρ n).normed volume (x + t n • v i - z)) ∂m_u.variation :=
      Finset.measurable_sum Finset.univ fun i _ ↦
        (ENNReal.continuous_ofReal.comp (η i).continuous).measurable.mul <|
          Measurable.lintegral_prod_right' (f := fun p : E × E ↦
            ENNReal.ofReal ((ρ n).normed volume (p.1 + t n • v i - p.2)))
            (ENNReal.continuous_ofReal.comp
              ((ρ n).continuous_normed.comp
                ((continuous_fst.add continuous_const).sub continuous_snd))).measurable
    calc ∫⁻ x in (Ω : Set E), ‖firstOrderApply A (ψ n : E → V) x‖ₑ ∂volume
        ≤ ∫⁻ x in (Ω : Set E),
            ((∑ i, ENNReal.ofReal (η i x) *
              ∫⁻ z, ENNReal.ofReal ((ρ n).normed volume (x + t n • v i - z)) ∂m_u.variation) +
            ENNReal.ofReal C_comm * ∑ i, ‖g n i x - (u : E → V) x‖ₑ) ∂volume :=
          setLIntegral_mono_ae' Ω.isOpen.measurableSet (.of_forall hpt)
      _ = (∫⁻ x in (Ω : Set E),
            (∑ i, ENNReal.ofReal (η i x) *
              ∫⁻ z, ENNReal.ofReal ((ρ n).normed volume (x + t n • v i - z)) ∂m_u.variation)
              ∂volume) +
          (∫⁻ x in (Ω : Set E),
            ENNReal.ofReal C_comm * ∑ i, ‖g n i x - (u : E → V) x‖ₑ ∂volume) :=
          lintegral_add_left hm_first _
      _ ≤ (aTotalVariationOn A volume Ω u +
            ENNReal.ofReal ((∑ i, L i) * (t n + δ n)) * aTotalVariationOn A volume Ω u) +
          ENNReal.ofReal C_comm *
            ∑ i, ∫⁻ x in (Ω : Set E), ‖g n i x - (u : E → V) x‖ₑ ∂volume := by
          refine add_le_add ?_ ?_
          · exact weighted_tonelli_bound A u.memBVA η v L hη_nonneg hη_sum_Ω hL_lip hL0 hv_norm
              (ht_pos n).le (ρ n)
          · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              lintegral_finsetSum' (f := fun i x ↦ ‖g n i x - (u : E → V) x‖ₑ) Finset.univ
                fun i _ ↦ (((hg_cd n i).continuous.aestronglyMeasurable.mono_measure
                  Measure.restrict_le_self).sub u.integrableOn.aestronglyMeasurable).eNorm]
      _ = aTotalVariationOn A volume Ω u +
            (ENNReal.ofReal ((∑ i, L i) * (t n + δ n)) * aTotalVariationOn A volume Ω u +
              ENNReal.ofReal C_comm *
                ∑ i, ∫⁻ x in (Ω : Set E), ‖g n i x - (u : E → V) x‖ₑ ∂volume) := by
          rw [add_assoc]
  have hb_tendsto :
      Tendsto (fun n ↦
        ENNReal.ofReal ((∑ i, L i) * (t n + δ n)) * aTotalVariationOn A volume Ω u +
          ENNReal.ofReal C_comm *
            ∑ i, ∫⁻ x in (Ω : Set E), ‖g n i x - (u : E → V) x‖ₑ ∂volume) atTop (𝓝 0) := by
    have htd : Tendsto (fun n ↦ (∑ i, L i) * (t n + δ n)) atTop (𝓝 0) := by
      simpa only [add_zero, mul_zero] using (ht_tendsto.add hδ_tendsto).const_mul (∑ i, L i)
    have hpart1 : Tendsto (fun n ↦
        ENNReal.ofReal ((∑ i, L i) * (t n +
          δ n)) * aTotalVariationOn A volume Ω u) atTop (𝓝 0) := by
      have hof : Tendsto (fun n ↦ ENNReal.ofReal ((∑ i, L i) * (t n + δ n))) atTop (𝓝 0) := by
        simpa only [Function.comp_def, ENNReal.ofReal_zero] using
          (ENNReal.continuous_ofReal.tendsto 0).comp htd
      simpa only [zero_mul] using
        ENNReal.Tendsto.mul_const hof (Or.inr u.aTotalVariationOn_lt_top.ne)
    have hpart2 : Tendsto (fun n ↦
        ENNReal.ofReal C_comm *
          ∑ i, ∫⁻ x in (Ω : Set E), ‖g n i x - (u : E → V) x‖ₑ ∂volume) atTop (𝓝 0) := by
      have hsum : Tendsto (fun n ↦
          ∑ i, ∫⁻ x in (Ω : Set E), ‖g n i x - (u : E → V) x‖ₑ ∂volume) atTop (𝓝 0) :=
        tendsto_finset_sum_zero Finset.univ fun i _ ↦ hg_L1 i
      simpa only [mul_zero] using
        ENNReal.Tendsto.const_mul hsum (Or.inr ENNReal.ofReal_ne_top)
    simpa only [add_zero] using hpart1.add hpart2
  have hstrict : StrictTendstoBVA A volume Ω (fun n ↦ (ψ n : E → V)) (u : E → V) atTop := by
    rw [strictTendstoBVA_iff]
    refine ⟨hψ_L1, tendsto_aTotalVariationOn_of_le_add
      (fun n ↦ (ψ n).continuous.locallyIntegrable.locallyIntegrableOn _)
      u.integrableOn.locallyIntegrableOn
      (fun K _ hKΩ ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hψ_L1
        (.of_forall fun _ ↦ zero_le) (.of_forall fun n ↦ lintegral_mono_set hKΩ))
      hb_tendsto htv_bound⟩
  refine ⟨ψ, hstrict, fun f hf huf ↦ ?_⟩
  have hcl_compact : IsCompact (closure (Ω : Set E)) :=
    (isBoundedLipschitzDomain_iff.mp hΩ).1.isCompact_closure
  have hunif : UniformContinuousOn f (closure (Ω : Set E)) :=
    hcl_compact.uniformContinuousOn_of_continuous hf
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨γ, hγ, hγ_unif⟩ := Metric.uniformContinuousOn_iff.mp hunif (ε / 2) (half_pos hε)
  have htd_ev : ∀ᶠ n in atTop, t n + δ n < γ := by
    have htd : Tendsto (fun n ↦ t n + δ n) atTop (𝓝 0) := by
      simpa only [add_zero] using ht_tendsto.add hδ_tendsto
    exact htd.eventually (gt_mem_nhds hγ)
  filter_upwards [htd_ev] with n htn x hx
  have hx_cl : x ∈ closure (Ω : Set E) := frontier_subset_closure hx
  have hdiff : (ψ n : E → V) x - f x = ∑ i, η i x • (g n i x - f x) := by
    change (∑ i, η i x • g n i x) - f x = _
    simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hη_sum x hx_cl, one_smul]
  have hdist_le : dist (f x) ((ψ n : E → V) x) ≤ ε / 2 := by
    rw [dist_comm, dist_eq_norm, hdiff]
    calc ‖∑ i, η i x • (g n i x - f x)‖
        ≤ ∑ i, ‖η i x • (g n i x - f x)‖ := norm_sum_le _ _
      _ ≤ ∑ i, η i x * (ε / 2) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [norm_smul, Real.norm_of_nonneg (hη_nonneg i x)]
          by_cases hts : x ∈ tsupport (η i : E → ℝ)
          · refine mul_le_mul_of_nonneg_left ?_ (hη_nonneg i x)
            refine norm_convolution_sub_le_of_ae_eq u.integrableOn huf (ρ n)
              (hball_sub i n x ⟨hx_cl, hts⟩) fun z hz ↦ ?_
            have hz_cl : z ∈ closure (Ω : Set E) :=
              subset_closure (hball_sub i n x ⟨hx_cl, hts⟩ hz)
            have hzx : dist z x < γ := by
              calc dist z x ≤ dist z (x + t n • v i) + dist (x + t n • v i) x :=
                    dist_triangle _ _ _
                _ ≤ δ n + t n * ‖v i‖ := by
                    rw [mem_closedBall] at hz
                    rw [dist_eq_norm (x + t n • v i) x, add_sub_cancel_left, norm_smul,
                      Real.norm_of_nonneg (ht_pos n).le]
                    linarith
                _ ≤ t n + δ n := by nlinarith [hv_norm i, ht_pos n]
                _ < γ := htn
            exact (dist_eq_norm (f z) (f x) ▸ hγ_unif z hz_cl x hx_cl hzx).le
          · simp [image_eq_zero_of_notMem_tsupport hts]
      _ = ε / 2 := by rw [← Finset.sum_mul, hη_sum x hx_cl, one_mul]
  linarith

/-- **Breit–Diening–Gmeineder strict smooth density on bounded Lipschitz domains**: every
`u ∈ BVA A volume Ω` on a bounded Lipschitz domain `Ω` is the strict limit in `BVA A volume Ω` of a
sequence of globally defined smooth compactly supported test functions `ψ : ℕ → 𝓓(⊤, V)`. -/
theorem exists_testFunction_strictTendsto_of_isBoundedLipschitzDomain {d : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] (V →L[ℝ] W))
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u : BVA A volume Ω) :
    ∃ ψ : ℕ → 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), V),
      StrictTendstoBVA A volume Ω (fun n ↦ (ψ n : EuclideanSpace ℝ (Fin d) → V))
        (u : EuclideanSpace ℝ (Fin d) → V) atTop :=
  (exists_testFunction_strictTendsto_and_uniformOn_frontier A hΩ u).imp fun _ h ↦ h.1

end MainTheorems

end PaperLib.OperatorBV
