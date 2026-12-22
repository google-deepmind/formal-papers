/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.HarmonicLayerPotential.Defs
public import TauCeti.Analysis.Holder.Normed

import PaperLib.Analysis.PDE.SchauderLayerFoundation.ChartGeometry
import PaperLib.Analysis.PDE.SchauderLayerFoundation.ChartSurfaceIntegration
import PaperLib.Analysis.PDE.SchauderLayerFoundation.MaueIntegration
import PaperLib.Analysis.PDE.SchauderLayerFoundation.WeaklySingularKernels
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.InnerProductSpace.Dual
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Topology.MetricSpace.Holder

/-!
# Tangential Riesz Bounds, Adjoint Double-Layer Operator, and `L²` Duality

Uniform exterior-ball tangential Riesz bounds via Maue integration by parts, boundedness of
`W^*_{∂Ω}` on `C^{0,α}(∂Ω)`, and `L²(∂Ω)` duality between `W_{∂Ω}` and `W^*_{∂Ω}` on bounded
`C^{1,α}` domains `Ω ⊆ ℝⁿ` (`n ≥ 3`, `0 < α < 1`) under standard Lean axioms.

## Main results

* `exists_norm_integral_fderiv_laplaceFundamentalSolution_compl_ball_le`: uniform exterior-ball
  tangential Riesz bound via Maue integration by parts.
* `PaperLib.Analysis.PDE.SchauderLayerFoundation.adjointDoubleLayerOp_bounded`:
  boundedness of `W^*_{∂Ω}` on
  `C^{0,α}(∂Ω)`.
* `PaperLib.Analysis.PDE.SchauderLayerFoundation.doubleLayerBoundaryOp_L2_adjoint`,
  `PaperLib.Analysis.PDE.SchauderLayerFoundation.doubleLayerBoundaryOp_L2_adjoint_bcf`:
  `L²(∂Ω)` duality
  between `W_{∂Ω}` and `W^*_{∂Ω}`.
* `PaperLib.Analysis.PDE.SchauderLayerFoundation.doubleLayerAdjointBoundaryOp_ball3_coord_ne_zero`:
  non-vanishing of `W^*_{∂B}` on `ball 0 1 ⊆ ℝ³` for `μ(z) = z 0`.

## References

* C. Miranda, *Atti Accad. Naz. Lincei Mem.* (8) 7 (1965), 303–336.
* G. B. Folland, *Introduction to Partial Differential Equations*, 2nd ed., 1995, Ch. 3.
* D. Colton and R. Kress, *Integral Equation Methods in Scattering Theory*, SIAM, 2013, Ch. 2.
-/

public section

noncomputable section

namespace PaperLib.Analysis.PDE.SchauderLayerFoundation

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open HolderPotential (doubleLayerAdjointBoundaryOp doubleLayerBoundaryOp extFrontierFun
  laplaceFundamentalSolution)
open TauCeti (HolderSpace)
open TauCeti.PDE (IsBoundedCkHolderDomain c1OutwardNormal euclideanSurfaceMeasure)
open scoped BigOperators ContDiff ENNReal NNReal RealInnerProductSpace

section TangentialRieszBound

private lemma coe_le_one_of_ckDomain {n : ℕ} {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω) : (α : ℝ) ≤ 1 := by
  obtain ⟨_, _, _, _, _, hck⟩ := TauCeti.PDE.isBoundedCkHolderDomain_iff.mp hΩ
  exact (MeasureTheory.hasCkHolderBoundary_iff.mp hck).2.2.2.1

private def kernelConst (n : ℕ) : ℝ :=
  ((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹

private lemma kernelConst_pos {n : ℕ} (hn : 1 ≤ n) : 0 < kernelConst n :=
  inv_pos.mpr (mul_pos (by exact_mod_cast hn) (TauCeti.volume_real_unitBall_pos n))

private lemma rpow_div_two_nat_le {r x p : ℝ} {k : ℕ} (hr : 0 < r) (hp : p ≤ 0)
    (hx : r / 2 ≤ x) (hpk : -p = k) : x ^ p ≤ (2 : ℝ) ^ k * r ^ p :=
  (Real.rpow_le_rpow_of_nonpos (half_pos hr) hx hp).trans_eq (by
    rw [Real.div_rpow hr.le zero_le_two, div_eq_mul_inv, ← Real.rpow_neg zero_le_two, hpk,
      Real.rpow_natCast, mul_comm])

private lemma rpow_mul_rpow_eq {x a b c : ℝ} (hx : 0 < x) (h : a + b = c) :
    x ^ a * x ^ b = x ^ c := by rw [← Real.rpow_add hx, h]

private lemma rpow_one_sub_mul_pow_sub_one {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) :
    r ^ (1 - (n : ℝ)) * r ^ (n - 1) = 1 := by
  rw [← Real.rpow_natCast r (n - 1),
    show ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 by simpa using Nat.cast_sub hn,
    rpow_mul_rpow_eq hr (by ring : (1 - (n : ℝ)) + ((n : ℝ) - 1) = 0), Real.rpow_zero]

private def holderSpaceOfContDiffOne {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : ℝ≥0} (hα : (α : ℝ) ≤ 1) {K : Set E} (hK : IsCompact K)
    {f : E → F} (hf : ContDiff ℝ 1 f) : HolderSpace α K F := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  refine HolderSpace.ofBoundedContinuousFunction (BoundedContinuousFunction.mkOfCompact
    ⟨fun z : K ↦ f z.val, hf.continuous.comp continuous_subtypeVal⟩) ?_
  by_cases hne : K.Nonempty
  · obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : E)
    obtain ⟨x₁, _, hx₁⟩ := (isCompact_closedBall (0 : E) R).exists_isMaxOn
      (let ⟨x, hx⟩ := hne; ⟨x, hR hx⟩) (hf.continuous_fderiv one_ne_zero).norm.continuousOn
    obtain ⟨x₀, _, hx₀⟩ := hK.exists_isMaxOn hne hf.continuous.norm.continuousOn
    let L : ℝ≥0 := ⟨‖fderiv ℝ f x₁‖, norm_nonneg _⟩; let M₀ : ℝ≥0 := ⟨‖f x₀‖, norm_nonneg _⟩
    exact HolderWith.memHolder (C := L + 2 * M₀) fun z₁ z₂ ↦
      ((lipschitzOnWith_iff_dist_le_mul).mpr fun x hx y hy ↦ by
        rw [dist_eq_norm, dist_eq_norm]
        exact (convex_closedBall (0 : E) R).norm_image_sub_le_of_norm_fderiv_le
          (fun z _ ↦ hf.differentiable one_ne_zero z) (fun z hz ↦ hx₁ hz) (hR hy)
          (hR hx)).holderOnWith_of_norm_le (M := M₀) (fun _ hz ↦ hx₀ hz)
        (NNReal.coe_le_coe.mp hα) z₁.val z₁.property z₂.val z₂.property
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    exact HolderWith.memHolder (C := 0) fun z₁ ↦ False.elim (by simpa [hne] using z₁.property)

private lemma holderSpaceOfContDiffOne_apply {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : ℝ≥0} (hα : (α : ℝ) ≤ 1) {K : Set E} (hK : IsCompact K)
    {f : E → F} (hf : ContDiff ℝ 1 f) (z : K) :
    holderSpaceOfContDiffOne hα hK hf z = f z.val := by
  dsimp only [holderSpaceOfContDiffOne]; rw [HolderSpace.ofBoundedContinuousFunction_apply]; rfl

private def boundaryC1HolderOfContDiffTwo {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiff ℝ 2 g) :
    HolderPotential.BoundaryC1Holder α Ω :=
  let hα : (α : ℝ) ≤ 1 := coe_le_one_of_ckDomain hΩ
  let hfr : IsCompact (frontier Ω) :=
    hΩ.isBounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hgrad_cd : ContDiff ℝ 1 (gradient g) := by
    rw [show gradient g = fun x ↦ InnerProductSpace.toDualSymmL (fderiv ℝ g x) from
      funext fun x ↦ by simp [gradient, InnerProductSpace.toDualSymmL_apply]]
    exact InnerProductSpace.toDualSymmL.contDiff.comp (hg.fderiv_right (m := 1) (by norm_num))
  let gradAmb := holderSpaceOfContDiffOne hα hfr hgrad_cd
  let νH := HolderPotential.c1OutwardNormalHolder hα hΩ
  let innerBilin : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := innerSL ℝ
  let dotH := innerBilin.compHolder₂ gradAmb νH
  let gradH := gradAmb - (ContinuousLinearMap.lsmul ℝ ℝ).compHolder₂ dotH νH
  have hinnerBilin : ∀ a b : EuclideanSpace ℝ (Fin n), innerBilin a b = ⟪a, b⟫_ℝ :=
    fun a b ↦ innerSL_apply_apply ℝ a b
  HolderPotential.BoundaryC1Holder.mkOfDomain hΩ
    (holderSpaceOfContDiffOne hα hfr (hg.of_le (by norm_num))) gradH
    (fun x ↦ by
      simp only [gradH, dotH, νH, gradAmb, HolderSpace.sub_apply,
        ContinuousLinearMap.compHolder₂_apply, ContinuousLinearMap.lsmul_apply,
        HolderPotential.c1OutwardNormalHolder_apply hα hΩ x, hinnerBilin,
        holderSpaceOfContDiffOne_apply, inner_sub_left, real_inner_smul_left]
      rw [real_inner_self_eq_norm_sq, TauCeti.PDE.norm_c1OutwardNormal
        (HolderPotential.isC1Domain_of_isBoundedCkHolderDomain hΩ) x.property]; ring)
    (fun x ↦ holderSpaceOfContDiffOne_apply hα hfr (hg.of_le (by norm_num)) x)
    (fun x ↦ by
      have hfd := (hg.differentiable (by norm_num : (2 : WithTop ℕ∞) ≠ 0) x.val).hasFDerivAt
      have heq : innerSL ℝ (gradient g x.val) = fderiv ℝ g x.val := by
        ext v; rw [innerSL_apply_apply ℝ, inner_gradient_left]
      have hsub := (heq ▸ hfd.congr_fderiv hfd.fderiv.symm).hasFDerivWithinAt.sub
        ((HolderPotential.hasFDerivWithinAt_const_inner_c1OutwardNormal hΩ x.property).const_smul
          (dotH x))
      have hL_eq : innerSL ℝ (gradient g x.val) - dotH x • innerSL ℝ (c1OutwardNormal
            (lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim) Ω x.val) = innerSL ℝ (gradH x) := by
        ext v; simp [gradH, dotH, νH, gradAmb, HolderPotential.c1OutwardNormalHolder_apply hα hΩ x,
          hinnerBilin, holderSpaceOfContDiffOne_apply]
      rw [hL_eq] at hsub
      exact hsub.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by simp) (by simp))

private lemma tangGradHolder_boundaryC1HolderOfContDiffTwo {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiff ℝ 2 g) (z : frontier Ω) :
    (boundaryC1HolderOfContDiffTwo hΩ hg).tangGradHolder z = gradient g z.val -
      ⟪gradient g z.val, c1OutwardNormal (lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim) Ω z.val⟫_ℝ •
        c1OutwardNormal (lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim) Ω z.val := by
  dsimp only [boundaryC1HolderOfContDiffTwo]
  rw [HolderPotential.BoundaryC1Holder.tangGradHolder_mkOfDomain]
  simp [HolderPotential.c1OutwardNormalHolder_apply (coe_le_one_of_ckDomain hΩ) hΩ z,
    innerSL_apply_apply ℝ, holderSpaceOfContDiffOne_apply]

private lemma contDiff_radialCutoff_mul_laplace {n : ℕ}
    (x : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) ↦
      Real.smoothTransition (2 / r * ‖y - x‖ - 1) * laplaceFundamentalSolution n (x - y)) := by
  have hle0 : ∀ t : ℝ, t < r / 2 → 2 / r * t - 1 ≤ 0 := fun t ht ↦ by
    rw [sub_nonpos, div_mul_eq_mul_div, div_le_one hr]; linarith
  have hη_cd : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin n) ↦
      (fun t ↦ Real.smoothTransition (2 / r * t - 1)) ‖y - x‖) :=
    ((Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub
      contDiff_const)).comp_norm (notMem_tsupport_iff_eventuallyEq.mpr
        (Filter.eventuallyEq_of_mem (Iio_mem_nhds (half_pos hr)) fun t ht ↦
          Real.smoothTransition.zero_of_nonpos (hle0 t (mem_Iio.mp ht))))).comp
      (contDiff_id.sub contDiff_const)
  rw [contDiff_iff_contDiffAt]; intro y; by_cases hy : ‖y - x‖ < r / 2
  · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (Filter.eventuallyEq_of_mem
      (isOpen_ball.mem_nhds (by rwa [Metric.mem_ball, dist_eq_norm])) fun z hz ↦ by
        simp [Real.smoothTransition.zero_of_nonpos (hle0 ‖z - x‖ (by
          rwa [Metric.mem_ball, dist_eq_norm] at hz))])
  · push Not at hy
    exact (hη_cd.contDiffAt.of_le (by norm_num)).mul
      (((HolderPotential.analyticOnNhd_laplaceFundamentalSolution n (x - y)
        (mem_compl_singleton_iff.mpr fun h0 ↦ by
          rw [show y - x = 0 by rw [← neg_sub x y, h0, neg_zero], norm_zero] at hy
          linarith [half_pos hr])).contDiffAt (n := (2 : WithTop ℕ∞))).comp y
        (contDiff_const.sub contDiff_id).contDiffAt)

private def unitSphereConst (n : ℕ) : ℝ :=
  (((n : ℝ) - 2) * HolderPotential.unitSphereArea n)⁻¹

private lemma unitSphereConst_pos {n : ℕ} (hn : 3 ≤ n) : 0 < unitSphereConst n := by
  have hs := HolderPotential.unitSphereArea_pos (by omega : 1 ≤ n)
  exact inv_pos.mpr (mul_pos (by have : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith) hs)

private lemma abs_laplaceFundamentalSolution_eq {n : ℕ} (hn : 3 ≤ n)
    (z : EuclideanSpace ℝ (Fin n)) :
    |laplaceFundamentalSolution n z| = unitSphereConst n * ‖z‖ ^ (2 - (n : ℝ)) := by
  have hs := HolderPotential.unitSphereArea_pos (by omega : 1 ≤ n)
  have hn2 : (0 : ℝ) < (n : ℝ) - 2 := by have : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith
  rw [HolderPotential.laplaceFundamentalSolution_eq_rpow_div, div_eq_mul_inv, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _), abs_inv, show ((2 : ℝ) - n) *
      HolderPotential.unitSphereArea n = -(((n : ℝ) - 2) * HolderPotential.unitSphereArea n)
      by ring, abs_neg, abs_of_pos (mul_pos hn2 hs), mul_comm]; rfl

private lemma hasFDerivAt_radialCutoff_mul_laplace {n : ℕ} (hn : 3 ≤ n)
    (x y : EuclideanSpace ℝ (Fin n)) (r : ℝ) (hyx : y ≠ x) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦
        Real.smoothTransition (2 / r * ‖z - x‖ - 1) * laplaceFundamentalSolution n (x - z))
      (Real.smoothTransition (2 / r * ‖y - x‖ - 1) •
          (-fderiv ℝ (laplaceFundamentalSolution n) (x - y)) +
        laplaceFundamentalSolution n (x - y) •
          ((deriv Real.smoothTransition (2 / r * ‖y - x‖ - 1) * (2 / r)) •
            (‖y - x‖⁻¹ • innerSL ℝ (y - x)))) y :=
  let hnorm : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z - x‖)
      (‖y - x‖⁻¹ • innerSL ℝ (y - x)) y :=
    ((TauCeti.hasFDerivAt_norm_of_ne (sub_ne_zero.mpr hyx)).comp y
      ((hasFDerivAt_id y).sub_const x)).congr_fderiv (by ext v; simp)
  ((((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
    |>.comp_hasFDerivAt y ((hnorm.const_smul (2 / r)).sub_const 1)).congr_fderiv
    (by ext v; simp only [smul_apply, Pi.smul_apply, smul_eq_mul]; ring)).mul
    ((((HolderPotential.hasFDerivAt_laplaceFundamentalSolution (by omega : n ≠ 2)
      (sub_ne_zero.mpr hyx.symm)).differentiableAt.hasFDerivAt).comp y
      ((hasFDerivAt_const x y).sub (hasFDerivAt_id y))).congr_fderiv (by ext v; simp))

private lemma integrableOn_fderiv_laplaceFundamentalSolution_compl_ball {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n)
    (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω) (x : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun y ↦ fderiv ℝ (laplaceFundamentalSolution n) (x - y))
      (Metric.ball x r)ᶜ (euclideanSurfaceMeasure Ω) := by
  have := isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedCkHolderDomain hΩ
  refine IntegrableOn.of_bound (measure_lt_top _ _) (by
    rw [show (fun y ↦ fderiv ℝ (laplaceFundamentalSolution n) (x - y)) =
        fun y ↦ (kernelConst n * ‖x - y‖ ^ (-(n : ℝ))) • innerSL ℝ (x - y) from
      funext fun y ↦ HolderPotential.fderiv_laplaceFundamentalSolution (by omega : n ≠ 2) (x - y)]
    exact (((measurable_const.mul ((continuous_const.sub
      continuous_id).norm.measurable.pow_const _)).smul
      ((innerSL ℝ (E := EuclideanSpace ℝ (Fin n))).continuous.comp
        (continuous_const.sub continuous_id)).measurable)).aestronglyMeasurable)
    (kernelConst n * r ^ (1 - (n : ℝ))) ?_
  filter_upwards [ae_restrict_mem measurableSet_ball.compl] with y hy
  rw [mem_compl_iff, mem_ball, not_lt, dist_eq_norm, norm_sub_rev] at hy
  rw [HolderPotential.norm_fderiv_laplaceFundamentalSolution (by omega : n ≠ 2)
    (norm_pos_iff.mp (lt_of_lt_of_le hr hy))]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hr hy
    (by have : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith)) (kernelConst_pos (by omega : 1 ≤ n)).le

private lemma norm_fderiv_radialCutoff_mul_laplace_le {n : ℕ} (hn : 3 ≤ n)
    (x y : EuclideanSpace ℝ (Fin n)) {r M_st : ℝ} (hr : 0 < r)
    (hM_st : ∀ τ, ‖deriv Real.smoothTransition τ‖ ≤ M_st) (hy : r / 2 ≤ ‖y - x‖) :
    ‖fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦
        Real.smoothTransition (2 / r * ‖z - x‖ - 1) * laplaceFundamentalSolution n (x - z)) y‖ ≤
      (kernelConst n + M_st * unitSphereConst n) * (2 : ℝ) ^ (n - 1) * r ^ (1 - (n : ℝ)) := by
  have h3n : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hyx_ne : y - x ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (half_pos hr) hy)
  have hxy_ne : x - y ≠ 0 := sub_ne_zero.mpr (sub_ne_zero.mp hyx_ne).symm
  have hxy_low : r / 2 ≤ ‖x - y‖ := by rwa [norm_sub_rev]
  have hc_n := (kernelConst_pos (by omega : 1 ≤ n)).le; have hc_S := (unitSphereConst_pos hn).le
  have hL_norm : ‖‖y - x‖⁻¹ • innerSL ℝ (y - x)‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), innerSL_apply_norm,
      inv_mul_cancel₀ (norm_pos_iff.mpr hyx_ne).ne']
  have hpow1 := rpow_div_two_nat_le (k := n - 1) hr (by linarith : 1 - (n : ℝ) ≤ 0) hxy_low
    (by rw [neg_sub]; simpa using (Nat.cast_sub (by omega : 1 ≤ n)).symm)
  have hpow2 := rpow_div_two_nat_le (k := n - 2) hr (by linarith : 2 - (n : ℝ) ≤ 0) hxy_low
    (by rw [neg_sub]; simpa using (Nat.cast_sub (by omega : 2 ≤ n)).symm)
  have ht1 : ‖Real.smoothTransition (2 / r * ‖y - x‖ - 1) •
      (-fderiv ℝ (laplaceFundamentalSolution n) (x - y))‖ ≤
      kernelConst n * (2 : ℝ) ^ (n - 1) * r ^ (1 - (n : ℝ)) := by
    rw [norm_smul, Real.norm_eq_abs, norm_neg,
      HolderPotential.norm_fderiv_laplaceFundamentalSolution (by omega : n ≠ 2) hxy_ne]
    exact (mul_le_mul (Real.smoothTransition.abs_le_one _)
      (mul_le_mul_of_nonneg_left hpow1 hc_n) (by positivity) zero_le_one).trans_eq (by ring)
  have ht2 : ‖laplaceFundamentalSolution n (x - y) •
      ((deriv Real.smoothTransition (2 / r * ‖y - x‖ - 1) * (2 / r)) •
        (‖y - x‖⁻¹ • innerSL ℝ (y - x)))‖ ≤
      M_st * unitSphereConst n * (2 : ℝ) ^ (n - 1) * r ^ (1 - (n : ℝ)) := by
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_laplaceFundamentalSolution_eq hn, abs_mul, abs_of_pos (div_pos two_pos hr)]
    have hr_pow : (2 / r) * r ^ (2 - (n : ℝ)) = 2 * r ^ (1 - (n : ℝ)) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one r, mul_assoc,
        rpow_mul_rpow_eq hr (by ring : (-1 : ℝ) + (2 - (n : ℝ)) = 1 - (n : ℝ))]
    have h2_pow : (2 : ℝ) * (2 : ℝ) ^ (n - 2) = (2 : ℝ) ^ (n - 1) := by
      rw [← pow_succ', show n - 2 + 1 = n - 1 by omega]
    have hd_bd : |deriv Real.smoothTransition (2 / r * ‖y - x‖ - 1)| ≤ M_st := by
      simpa [Real.norm_eq_abs] using hM_st _
    have hM_nn : 0 ≤ M_st := (norm_nonneg _).trans (hM_st 0)
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hpow2 hc_S)
      (mul_le_mul (mul_le_mul_of_nonneg_right hd_bd (by positivity)) hL_norm (norm_nonneg _)
        (by positivity)) (by positivity) (by positivity)).trans_eq ?_
    rw [mul_one]; linear_combination M_st * unitSphereConst n * (2 : ℝ) ^ (n - 2) * hr_pow +
      M_st * unitSphereConst n * r ^ (1 - (n : ℝ)) * h2_pow
  rw [(hasFDerivAt_radialCutoff_mul_laplace hn x y r (sub_ne_zero.mp hyx_ne)).fderiv]
  exact (norm_add_le _ _).trans ((add_le_add ht1 ht2).trans_eq (by ring))

/-- Uniform tangential-Riesz exterior-ball gradient bound via Maue integration by parts. -/
theorem exists_norm_integral_fderiv_laplaceFundamentalSolution_compl_ball_le {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ))
    (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ frontier Ω, ∀ r : ℝ, 0 < r →
      ‖∫ y in (Metric.ball x r)ᶜ, fderiv ℝ (laplaceFundamentalSolution n) (x - y)
        ∂(euclideanSurfaceMeasure Ω)‖ ≤ C := by
  have h3n : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn; have hα_le := coe_le_one_of_ckDomain hΩ
  have hc_n := kernelConst_pos (by omega : 1 ≤ n); have hc_S := unitSphereConst_pos hn
  have hC1 := HolderPotential.isC1Domain_of_isBoundedCkHolderDomain hΩ
  let ν := c1OutwardNormal (by omega : 0 < n) Ω; let σ := euclideanSurfaceMeasure Ω
  have := isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedCkHolderDomain hΩ
  obtain ⟨M_st, hM_st⟩ := Real.smoothTransition.exists_forall_norm_deriv_le
  have hM_nn : 0 ≤ M_st := (norm_nonneg _).trans (hM_st 0)
  obtain ⟨C_σ, hC_σ, hσ_ball⟩ := exists_surfaceMeasure_ball_le_of_isBoundedCkHolderDomain hΩ
  obtain ⟨K_ν, hK_ν⟩ :=
    HolderPotential.holderOnWith_c1OutwardNormal_of_isBoundedCkHolderDomain hα_le hΩ
  obtain ⟨C_adj, _, hadj⟩ := abs_adjointDoubleLayerKernel_le hn hΩ
  obtain ⟨C_glob, _, hglob⟩ := integrable_norm_sub_rpow_neg_surfaceMeasure (by omega : 2 ≤ n)
    hΩ.isBoundedLipschitzDomain (by linarith : 0 ≤ (n : ℝ) - 1 - (α : ℝ)) (by linarith)
  let C_u := (kernelConst n + M_st * unitSphereConst n) * (2 : ℝ) ^ (n - 1)
  let C := 2 * C_u * C_σ + ((K_ν : ℝ) * kernelConst n + C_adj) * C_glob + 1
  have hC : 0 < C := by positivity
  refine ⟨C, hC, fun x hx r hr ↦ ContinuousLinearMap.opNorm_le_bound _ hC.le fun w₀ ↦ ?_⟩
  have hint_f := integrableOn_fderiv_laplaceFundamentalSolution_compl_ball hn hΩ x hr
  rw [ContinuousLinearMap.integral_apply hint_f w₀, Real.norm_eq_abs]
  let u := fun y ↦
    Real.smoothTransition (2 / r * ‖y - x‖ - 1) * laplaceFundamentalSolution n (x - y)
  have hu_cd : ContDiff ℝ 2 u := contDiff_radialCutoff_mul_laplace x hr
  let U := boundaryC1HolderOfContDiffTwo hΩ hu_cd
  let M := fun y ↦ ⟪ν y, ν x⟫_ℝ * fderiv ℝ u y w₀ - ⟪ν y, w₀⟫_ℝ * fderiv ℝ u y (ν x)
  have hM_ae : extFrontierFun Ω (tangentialCurlDerivCLM hΩ (ν x) w₀ U) =ᵐ[σ] M :=
    ae_surface_of_frontier fun z hz ↦ by
      rw [HolderPotential.extFrontierFun_of_mem _ hz, tangentialCurlDerivCLM_apply,
        tangGradHolder_boundaryC1HolderOfContDiffTwo hΩ hu_cd ⟨z, hz⟩]
      simp only [inner_sub_left, real_inner_smul_left, inner_gradient_left]
      dsimp only [M, ν]; ring
  have hint_M : Integrable M σ := by
    have hcont_U : ContinuousOn (extFrontierFun Ω (tangentialCurlDerivCLM hΩ (ν x) w₀ U))
        (frontier Ω) := continuousOn_iff_continuous_domRestrict.mpr
      ((tangentialCurlDerivCLM hΩ (ν x) w₀ U).continuous.congr fun z ↦
        (HolderPotential.extFrontierFun_of_mem _ z.property).symm)
    obtain ⟨B, hB⟩ := (hΩ.isBounded.isCompact_closure.of_isClosed_subset isClosed_frontier
      frontier_subset_closure).exists_bound_of_continuousOn hcont_U
    exact (Integrable.of_bound (aestronglyMeasurable_extFrontierFun_of_continuous
      (tangentialCurlDerivCLM hΩ (ν x) w₀ U).continuous) B
      (ae_surface_of_frontier hB)).congr hM_ae
  have hsplit_main := integral_add_compl (s := Metric.ball x r) measurableSet_ball hint_M
  rw [show ∫ y, M y ∂σ = 0 from
    (integral_congr_ae hM_ae).symm.trans (integral_tangentialCurlDeriv_eq_zero hΩ (ν x) w₀ U)]
    at hsplit_main
  have hball_eq_ann : ∫ y in Metric.ball x r, M y ∂σ =
      ∫ y in Metric.ball x r \ Metric.ball x (r / 2), M y ∂σ := by
    have hhalf0 : ∫ y in Metric.ball x (r / 2), M y ∂(σ.restrict (Metric.ball x r)) = 0 := by
      rw [Measure.restrict_restrict measurableSet_ball,
        inter_eq_self_of_subset_left (ball_subset_ball (by linarith : r / 2 ≤ r))]
      refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
      have hev : u =ᶠ[𝓝 y] 0 := Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hy) fun z hz ↦ by
        simp [u, Real.smoothTransition.zero_of_nonpos (show 2 / r * ‖z - x‖ - 1 ≤ 0 by
          rw [Metric.mem_ball, dist_eq_norm] at hz
          rw [sub_nonpos, div_mul_eq_mul_div, div_le_one hr]; linarith)]
      simp [M, (by rw [hev.fderiv_eq]; simp : fderiv ℝ u y = 0)]
    rw [← integral_add_compl (μ := σ.restrict (Metric.ball x r)) (s := Metric.ball x (r / 2))
      measurableSet_ball hint_M.integrableOn, hhalf0, zero_add,
      Measure.restrict_restrict measurableSet_ball.compl, inter_comm, ← Set.sdiff_eq]
  have hann_bd :
      |∫ y in Metric.ball x r \ Metric.ball x (r / 2), M y ∂σ| ≤ 2 * C_u * C_σ * ‖w₀‖ := by
    have hpow := rpow_one_sub_mul_pow_sub_one (by omega : 1 ≤ n) hr
    refine (abs_setIntegral_le_of_ae_le_const (M := 2 * C_u * r ^ (1 - (n : ℝ)) * ‖w₀‖)
      Set.sdiff_subset hint_M.integrableOn (by positivity) ?_ (hσ_ball x hr.le)).trans_eq
      (by linear_combination 2 * C_u * C_σ * ‖w₀‖ * hpow)
    rw [ae_restrict_iff' (measurableSet_ball.diff measurableSet_ball)]
    filter_upwards [ae_surface_of_frontier fun y hy ↦ hy] with y hy_fr ⟨_, hy_n⟩
    rw [mem_ball, not_lt, dist_eq_norm] at hy_n
    have hfu := norm_fderiv_radialCutoff_mul_laplace_le hn x y hr hM_st hy_n
    have hνy := TauCeti.PDE.norm_c1OutwardNormal hC1 hy_fr
    have hνx := TauCeti.PDE.norm_c1OutwardNormal hC1 hx
    have ht1 : |⟪ν y, ν x⟫_ℝ * fderiv ℝ u y w₀| ≤ C_u * r ^ (1 - (n : ℝ)) * ‖w₀‖ := by
      rw [abs_mul]
      exact (mul_le_mul (by simpa [ν, hνy, hνx] using abs_real_inner_le_norm (ν y) (ν x))
        ((Real.norm_eq_abs _).symm.trans_le ((ContinuousLinearMap.le_opNorm _ w₀).trans
          (mul_le_mul_of_nonneg_right hfu (norm_nonneg w₀)))) (abs_nonneg _)
        zero_le_one).trans_eq (by ring)
    have ht2 : |⟪ν y, w₀⟫_ℝ * fderiv ℝ u y (ν x)| ≤ C_u * r ^ (1 - (n : ℝ)) * ‖w₀‖ := by
      rw [abs_mul]
      exact (mul_le_mul (by simpa [ν, hνy] using abs_real_inner_le_norm (ν y) w₀)
        ((Real.norm_eq_abs _).symm.trans_le ((ContinuousLinearMap.le_opNorm _ (ν x)).trans
          ((mul_le_mul_of_nonneg_right hfu (norm_nonneg (ν x))).trans_eq
            (by rw [hνx, mul_one])))) (abs_nonneg _) (norm_nonneg w₀)).trans_eq (by ring)
    exact (abs_sub _ _).trans ((add_le_add ht1 ht2).trans_eq (by ring))
  let G := fun y ↦ fderiv ℝ (laplaceFundamentalSolution n) (x - y) w₀
  let R := fun y ↦ (1 - ⟪ν y, ν x⟫_ℝ) * G y +
    ⟪ν y, w₀⟫_ℝ * fderiv ℝ (laplaceFundamentalSolution n) (x - y) (ν x)
  have hint_G : IntegrableOn G (Metric.ball x r)ᶜ σ :=
    (ContinuousLinearMap.apply ℝ ℝ w₀).integrable_comp hint_f
  have hcompl_eq : ∀ y ∈ (Metric.ball x r)ᶜ, M y = -G y + R y := fun y hy ↦ by
    rw [mem_compl_iff, mem_ball, not_lt, dist_eq_norm] at hy
    have h1le : 1 ≤ 2 / r * ‖y - x‖ - 1 := by
      rw [le_sub_iff_add_le]; norm_num; rw [div_mul_eq_mul_div, le_div_iff₀ hr]; linarith
    have hfd := (hasFDerivAt_radialCutoff_mul_laplace hn x y r
      (fun h ↦ by rw [h, sub_self, norm_zero] at hy; linarith)).fderiv
    rw [Real.smoothTransition.one_of_one_le h1le, Real.smoothTransition.deriv_of_one_le h1le]
      at hfd
    simp only [zero_mul, zero_smul, smul_zero, add_zero, one_smul] at hfd
    dsimp only [M, G, R]; rw [hfd, neg_apply, neg_apply]; ring
  have hint_R : IntegrableOn R (Metric.ball x r)ᶜ σ :=
    (hint_M.integrableOn.add hint_G).congr_fun
      (fun y hy ↦ by rw [Pi.add_apply, hcompl_eq y hy]; ring) measurableSet_ball.compl
  have hG_eq : ∫ y in (Metric.ball x r)ᶜ, G y ∂σ =
      ∫ y in Metric.ball x r \ Metric.ball x (r / 2), M y ∂σ +
        ∫ y in (Metric.ball x r)ᶜ, R y ∂σ := by
    have ha := integral_add hint_G.neg hint_R; simp only [Pi.neg_apply] at ha
    rw [setIntegral_congr_fun measurableSet_ball.compl hcompl_eq, ha, integral_neg,
      hball_eq_ann] at hsplit_main
    linarith
  have hR_bd : |∫ y in (Metric.ball x r)ᶜ, R y ∂σ| ≤
      ((K_ν : ℝ) * kernelConst n + C_adj) * C_glob * ‖w₀‖ := by
    refine (abs_setIntegral_mono_rpow (M_T := C_glob)
      (by positivity : 0 ≤ ((K_ν : ℝ) * kernelConst n + C_adj) * ‖w₀‖) (subset_univ _)
      (hglob x).1.integrableOn (by rw [setIntegral_univ]; exact (hglob x).2) hint_R ?_).trans_eq
      (by ring)
    rw [ae_restrict_iff' measurableSet_ball.compl]
    filter_upwards [ae_surface_of_frontier fun y hy ↦ hy] with y hy hy_c
    rw [mem_compl_iff, mem_ball, not_lt, dist_eq_norm, norm_sub_rev] at hy_c
    have hxy_ne : x - y ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hr hy_c)
    have hνy := TauCeti.PDE.norm_c1OutwardNormal hC1 hy
    have hνx := TauCeti.PDE.norm_c1OutwardNormal hC1 hx
    have h_one_sub : |1 - ⟪ν y, ν x⟫_ℝ| ≤ (K_ν : ℝ) * ‖x - y‖ ^ (α : ℝ) := by
      have hsq : ‖ν y - ν x‖ ^ 2 = 2 * (1 - ⟪ν y, ν x⟫_ℝ) := by
        rw [norm_sub_sq_real, hνy, hνx]; ring
      have h2 : ‖ν y - ν x‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [hνy, hνx]; norm_num)
      have hhold := hK_ν.dist_le hy hx; rw [dist_eq_norm, dist_eq_norm, norm_sub_rev y x] at hhold
      rw [abs_of_nonneg (by nlinarith [sq_nonneg ‖ν y - ν x‖])]
      exact (by nlinarith [norm_nonneg (ν y - ν x), h2] : 1 - ⟪ν y, ν x⟫_ℝ ≤ ‖ν y - ν x‖).trans
        hhold
    have hG_bd : |G y| ≤ kernelConst n * ‖x - y‖ ^ (1 - (n : ℝ)) * ‖w₀‖ := by
      have h := ContinuousLinearMap.le_opNorm (fderiv ℝ (laplaceFundamentalSolution n) (x - y)) w₀
      rwa [Real.norm_eq_abs,
        HolderPotential.norm_fderiv_laplaceFundamentalSolution (by omega : n ≠ 2) hxy_ne] at h
    have hr1 : |(1 - ⟪ν y, ν x⟫_ℝ) * G y| ≤
        ((K_ν : ℝ) * kernelConst n * ‖w₀‖) * ‖x - y‖ ^ (-((n : ℝ) - 1 - (α : ℝ))) := by
      have hpow := rpow_mul_rpow_eq (norm_pos_iff.mpr hxy_ne)
        (by ring : (α : ℝ) + (1 - (n : ℝ)) = -((n : ℝ) - 1 - (α : ℝ)))
      rw [abs_mul]; exact (mul_le_mul h_one_sub hG_bd (abs_nonneg _) (by positivity)).trans_eq
        (by rw [← hpow]; ring)
    have hr2 : |⟪ν y, w₀⟫_ℝ * fderiv ℝ (laplaceFundamentalSolution n) (x - y) (ν x)| ≤
        (C_adj * ‖w₀‖) * ‖x - y‖ ^ (-((n : ℝ) - 1 - (α : ℝ))) := by
      rw [abs_mul, show -((n : ℝ) - 1 - (α : ℝ)) = 1 + (α : ℝ) - (n : ℝ) by ring]
      exact (mul_le_mul (by simpa [ν, hνy] using abs_real_inner_le_norm (ν y) w₀) (hadj x hx y hy)
        (abs_nonneg _) (norm_nonneg w₀)).trans_eq (by ring)
    exact (abs_add_le _ _).trans ((add_le_add hr1 hr2).trans_eq (by ring))
  rw [hG_eq]; exact ((abs_add_le _ _).trans (add_le_add hann_bd hR_bd)).trans
    ((mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith :
      2 * C_u * C_σ + ((K_ν : ℝ) * kernelConst n + C_adj) * C_glob ≤ C)
      (norm_nonneg w₀)).trans_eq' (by ring))

end TangentialRieszBound

section AdjointDoubleLayerOp

/-- Boundedness of `W^*_{∂Ω}` on `C^{0,α}(∂Ω)` for bounded `C^{1,α}` domains
(`n ≥ 3`, `0 < α < 1`). -/
theorem adjointDoubleLayerOp_bounded {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ))
    (hα₁ : (α : ℝ) < 1) (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω) :
    ∃ Wstar : HolderSpace α (frontier Ω) ℝ →L[ℝ] HolderSpace α (frontier Ω) ℝ,
      ∀ μ (z : frontier Ω), Wstar μ z =
        doubleLayerAdjointBoundaryOp (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn) Ω
          (extFrontierFun Ω fun w ↦ μ w) z.val := by
  have h3n : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn; have hα_le := coe_le_one_of_ckDomain hΩ
  have hc_n := kernelConst_pos (by omega : 1 ≤ n)
  let ν := c1OutwardNormal (by omega : 0 < n) Ω; let σ := euclideanSurfaceMeasure Ω
  have := isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedCkHolderDomain hΩ
  obtain ⟨C_k, hC_k, hk_bd⟩ := abs_adjointDoubleLayerKernel_le hn hΩ
  obtain ⟨C_adj_d, _, hadj_diff⟩ := exists_abs_adjointDoubleLayerKernel_sub_le_of_two_mul_le hn hΩ
  obtain ⟨C_d2, hC_d2, hfderiv_diff⟩ :=
    exists_abs_fderiv_laplaceFundamentalSolution_sub_normal_le_of_two_mul_le hn hΩ
  obtain ⟨C_R, hC_R, hriesz⟩ :=
    exists_norm_integral_fderiv_laplaceFundamentalSolution_compl_ball_le hn hα₀ hΩ
  obtain ⟨K_ν, hK_ν⟩ :=
    HolderPotential.holderOnWith_c1OutwardNormal_of_isBoundedCkHolderDomain hα_le hΩ
  obtain ⟨C_σ, _, hσ_ball⟩ := exists_surfaceMeasure_ball_le_of_isBoundedCkHolderDomain hΩ
  obtain ⟨C_loc, _, hball_int⟩ := exists_integral_norm_sub_rpow_neg_ball_le (by omega : 2 ≤ n)
    hΩ.isBoundedLipschitzDomain (by linarith : 0 ≤ (n : ℝ) - 1 - (α : ℝ)) (by linarith)
  obtain ⟨C_glob, _, hglob_int⟩ := integrable_norm_sub_rpow_neg_surfaceMeasure (by omega : 2 ≤ n)
    hΩ.isBoundedLipschitzDomain (by linarith : 0 ≤ (n : ℝ) - 1 - (α : ℝ)) (by linarith)
  obtain ⟨C_ext, _, hext_int⟩ := exists_integral_norm_sub_rpow_neg_compl_ball_le (by omega : 2 ≤ n)
    hΩ.isBoundedLipschitzDomain (by linarith : (n : ℝ) - 1 < (n : ℝ) - (α : ℝ))
  let C_sup := C_k * C_glob; let C_ball := C_k * C_loc * ((3 : ℝ) ^ (α : ℝ) + (2 : ℝ) ^ (α : ℝ))
  let C_diff := C_adj_d * C_glob + C_adj_d * C_ext * (2 : ℝ) ^ (α : ℝ)
  let C_one := C_d2 * C_ext * (2 : ℝ) ^ ((α : ℝ) - 1) +
    (C_R + kernelConst n * C_σ * (3 : ℝ) ^ (n - 1)) * (K_ν : ℝ)
  let C := max C_sup (C_ball + C_diff + C_one) + 1; have hC : 0 < C := by positivity
  let hμ_meas (μ : HolderSpace α (frontier Ω) ℝ) :=
    aestronglyMeasurable_extFrontierFun_of_continuous μ.continuous
  have hμ_bd (μ : HolderSpace α (frontier Ω) ℝ) :
      ∀ᵐ y ∂σ, |extFrontierFun Ω (fun w ↦ μ w) y| ≤ ‖μ‖ := ae_surface_of_frontier fun y hy ↦ by
    rw [HolderPotential.extFrontierFun_of_mem _ hy]
    simpa [Real.norm_eq_abs] using HolderSpace.norm_apply_le μ ⟨y, hy⟩
  have hker_pt (μ : HolderSpace α (frontier Ω) ℝ) : ∀ x ∈ frontier Ω, ∀ᵐ y ∂σ,
      |fderiv ℝ (laplaceFundamentalSolution n) (x - y) (ν x) * extFrontierFun Ω (fun w ↦ μ w) y| ≤
        (C_k * ‖μ‖) * ‖x - y‖ ^ (-((n : ℝ) - 1 - (α : ℝ))) := fun x hx ↦ by
    filter_upwards [hμ_bd μ, ae_surface_of_frontier fun y hy ↦ hk_bd x hx y hy] with y hμy hky
    rw [abs_mul, show -((n : ℝ) - 1 - (α : ℝ)) = 1 + (α : ℝ) - (n : ℝ) by ring]
    exact (mul_le_mul hky hμy (abs_nonneg _) (by positivity)).trans_eq (by ring)
  let T : HolderSpace α (frontier Ω) ℝ → frontier Ω → ℝ := fun μ z ↦
    doubleLayerAdjointBoundaryOp (by omega : 0 < n) Ω (extFrontierFun Ω fun w ↦ μ w) z.val
  have hadd : ∀ μ₁ μ₂ z, T (μ₁ + μ₂) z = T μ₁ z + T μ₂ z := fun μ₁ μ₂ z ↦ by
    simp only [T, show (extFrontierFun Ω fun w ↦ (μ₁ + μ₂) w) = extFrontierFun Ω (fun w ↦ μ₁ w) +
      extFrontierFun Ω (fun w ↦ μ₂ w) by rw [← HolderPotential.extFrontierFun_add]; rfl,
      HolderPotential.doubleLayerAdjointBoundaryOp_def]
    simpa only [Pi.add_apply, mul_add] using integral_add
      (integrable_adjointDoubleLayerKernel_mul hn hα₀ hΩ (hμ_meas μ₁) (hμ_bd μ₁) z.property)
      (integrable_adjointDoubleLayerKernel_mul hn hα₀ hΩ (hμ_meas μ₂) (hμ_bd μ₂) z.property)
  have hsmul : ∀ c μ z, T (c • μ) z = c * T μ z := fun c μ z ↦ by
    simp only [T, show (extFrontierFun Ω fun w ↦ (c • μ) w) = c • extFrontierFun Ω (fun w ↦ μ w)
      by rw [← HolderPotential.extFrontierFun_smul]; rfl,
      HolderPotential.doubleLayerAdjointBoundaryOp_def, Pi.smul_apply, smul_eq_mul,
      mul_left_comm _ c, integral_const_mul]
  have hsup : ∀ μ z, |T μ z| ≤ C * ‖μ‖ := fun μ z ↦ by
    simp only [T, HolderPotential.doubleLayerAdjointBoundaryOp_def]; rw [← setIntegral_univ]
    have hbd := abs_setIntegral_mono_rpow (M_T := C_glob) (by positivity : 0 ≤ C_k * ‖μ‖)
      Subset.rfl (hglob_int z.val).1.integrableOn (by rw [setIntegral_univ]; exact
          (hglob_int z.val).2)
      (integrable_adjointDoubleLayerKernel_mul hn hα₀ hΩ (hμ_meas μ)
          (hμ_bd μ) z.property).integrableOn
      (ae_restrict_of_ae (hker_pt μ z.val z.property))
    exact hbd.trans (by
      dsimp only [C_sup, C]; nlinarith [le_max_left C_sup (C_ball + C_diff + C_one), norm_nonneg μ])
  have hhol : ∀ μ z₁ z₂, |T μ z₁ - T μ z₂| ≤ C * ‖μ‖ * dist z₁ z₂ ^ (α : ℝ) := fun μ z₁ z₂ ↦ by
    by_cases hx12 : z₁.val = z₂.val
    · have : z₁ = z₂ := Subtype.ext hx12; subst this; simp [Real.zero_rpow hα₀.ne']
    have hd : 0 < ‖z₁.val - z₂.val‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx12)
    rw [Subtype.dist_eq, dist_eq_norm]
    let x₁ := z₁.val; let x₂ := z₂.val; let d := ‖x₁ - x₂‖
    let μext := extFrontierFun Ω fun w ↦ μ w; let μ₀ := μ z₂
    let F₁ := fun y ↦ fderiv ℝ (laplaceFundamentalSolution n) (x₁ - y) (ν x₁) * μext y
    let F₂ := fun y ↦ fderiv ℝ (laplaceFundamentalSolution n) (x₂ - y) (ν x₂) * μext y
    have hint₁ := integrable_adjointDoubleLayerKernel_mul hn hα₀ hΩ (hμ_meas μ)
        (hμ_bd μ) z₁.property
    have hint₂ := integrable_adjointDoubleLayerKernel_mul hn hα₀ hΩ (hμ_meas μ)
        (hμ_bd μ) z₂.property
    simp only [T, HolderPotential.doubleLayerAdjointBoundaryOp_def]
    change |∫ y, F₁ y ∂σ - ∫ y, F₂ y ∂σ| ≤ _
    rw [← integral_sub hint₁ hint₂, show (fun y ↦ F₁ y - F₂ y) = F₁ - F₂ from rfl,
      ← integral_add_compl (s := Metric.ball x₂ (2 * d)) measurableSet_ball (hint₁.sub hint₂)]
    have hball_bd : |∫ y in Metric.ball x₂ (2 * d), (F₁ - F₂) y ∂σ| ≤
        C_ball * ‖μ‖ * d ^ (α : ℝ) :=
      (abs_integral_ball_sub_le_of_rpow_le hball_int (by positivity : 0 ≤ C_k * ‖μ‖) hd hint₁
        hint₂ (hker_pt μ x₁ z₁.property) (hker_pt μ x₂ z₂.property)).trans_eq
            (by dsimp only [C_ball]; ring)
    let S := (Metric.ball x₂ (2 * d))ᶜ
    have hS_sub1 : S ⊆ (Metric.ball x₁ d)ᶜ := fun y hy ↦ by
      rw [mem_compl_iff, mem_ball, not_lt, dist_eq_norm, norm_sub_rev] at hy ⊢
      have := norm_sub_le_norm_sub_add_norm_sub y x₁ x₂
      rw [norm_sub_rev y x₂, norm_sub_rev y x₁] at this; dsimp only [d] at hy ⊢; linarith
    have hS_sub3 : (Metric.ball x₁ (3 * d))ᶜ ⊆ S := fun y hy ↦ by
      rw [mem_compl_iff, mem_ball, not_lt, dist_eq_norm, norm_sub_rev] at hy ⊢
      have := norm_sub_le_norm_sub_add_norm_sub x₁ x₂ y; dsimp only [d] at hy ⊢; linarith
    have hμ₀ : |μ₀| ≤ ‖μ‖ := by simpa [Real.norm_eq_abs] using HolderSpace.norm_apply_le μ z₂
    let D₁ := fun y ↦ (fderiv ℝ (laplaceFundamentalSolution n) (x₁ - y) (ν x₁) -
      fderiv ℝ (laplaceFundamentalSolution n) (x₂ - y) (ν x₂)) * (μext y - μ₀)
    let D₂ := fun y ↦ fderiv ℝ (laplaceFundamentalSolution n) (x₁ - y) (ν x₁ - ν x₂)
    let D₃ := fun y ↦ fderiv ℝ (laplaceFundamentalSolution n) (x₁ - y) (ν x₂) -
      fderiv ℝ (laplaceFundamentalSolution n) (x₂ - y) (ν x₂)
    have hint_f1 :=
      (integrableOn_fderiv_laplaceFundamentalSolution_compl_ball hn hΩ x₁ hd).mono_set hS_sub1
    have hint_D2 : IntegrableOn D₂ S σ :=
      (ContinuousLinearMap.apply ℝ ℝ (ν x₁ - ν x₂)).integrable_comp hint_f1
    have hint_f2 := integrable_adjointDoubleLayerKernel_mul hn hα₀ hΩ (μ := fun _ ↦ (1 : ℝ))
      (M := 1) aestronglyMeasurable_const (Eventually.of_forall fun _ ↦ by norm_num) z₂.property
    simp only [mul_one] at hint_f2
    have hint_D3 : IntegrableOn D₃ S σ :=
      ((ContinuousLinearMap.apply ℝ ℝ (ν x₂)).integrable_comp hint_f1).sub hint_f2.integrableOn
    have hD1_eq (y : EuclideanSpace ℝ (Fin n)) : F₁ y - F₂ y - μ₀ * D₂ y - μ₀ * D₃ y = D₁ y := by
      dsimp only [D₁, D₂, D₃, F₁, F₂]; rw [map_sub]; ring
    have hint_D1 : IntegrableOn D₁ S σ := (((hint₁.sub hint₂).integrableOn.sub
      (hint_D2.const_mul μ₀)).sub (hint_D3.const_mul μ₀)).congr_fun (fun y _ ↦ hD1_eq y)
      measurableSet_ball.compl
    have hD1_bd : |∫ y in S, D₁ y ∂σ| ≤ C_diff * ‖μ‖ * d ^ (α : ℝ) := by
      let g₁ := fun y ↦ C_adj_d * ‖μ‖ * d ^ (α : ℝ) * ‖x₂ - y‖ ^ (-((n : ℝ) - 1 - (α : ℝ)))
      let g₂ := fun y ↦ 2 * C_adj_d * ‖μ‖ * d * ‖x₂ - y‖ ^ (-((n : ℝ) - (α : ℝ)))
      have hg₁_all : Integrable g₁ σ := (hglob_int x₂).1.const_mul _
      have hg₁ : IntegrableOn g₁ S σ := hg₁_all.integrableOn
      have hg₂ : IntegrableOn g₂ S σ := (hext_int x₂ (by positivity : 0 < 2 * d)).1.const_mul _
      have hD1_pt : ∀ᵐ y ∂(σ.restrict S), ‖D₁ y‖ ≤ g₁ y + g₂ y := by
        rw [ae_restrict_iff' measurableSet_ball.compl]
        filter_upwards [ae_surface_of_frontier fun y hy ↦ hy] with y hy hyS
        rw [mem_compl_iff, mem_ball, not_lt, dist_eq_norm, norm_sub_rev y x₂] at hyS
        have hpos : 0 < ‖x₂ - y‖ := lt_of_lt_of_le (by positivity) hyS
        have hμ_hold : |μext y - μ₀| ≤ ‖μ‖ * ‖x₂ - y‖ ^ (α : ℝ) := by
          have h := (HolderSpace.holderWith_nnnorm μ).dist_le ⟨y, hy⟩ z₂
          rw [Real.dist_eq, Subtype.dist_eq, dist_eq_norm, norm_sub_rev] at h
          dsimp only [μext, μ₀, x₂]; rwa [HolderPotential.extFrontierFun_of_mem _ hy]
        have hμ_two : |μext y - μ₀| ≤ 2 * ‖μ‖ := by
          have := HolderSpace.norm_apply_le μ ⟨y, hy⟩; rw [Real.norm_eq_abs] at this
          simpa [μext, HolderPotential.extFrontierFun_of_mem _ hy] using
            (abs_sub _ _).trans (by linarith : |μ ⟨y, hy⟩| + |μ₀| ≤ 2 * ‖μ‖)
        have hs := mul_le_mul_of_nonneg_right (hadj_diff x₁ z₁.property x₂ z₂.property y hy hyS)
          (abs_nonneg (μext y - μ₀))
        dsimp only [D₁]; rw [Real.norm_eq_abs, abs_mul]; rw [mul_add, add_mul] at hs
        refine hs.trans (add_le_add ?_ ?_)
        · have hpow := rpow_mul_rpow_eq hpos
            (show (1 - (n : ℝ)) + (α : ℝ) = -((n : ℝ) - 1 - (α : ℝ)) by ring)
          exact (mul_le_mul_of_nonneg_left hμ_hold (by positivity)).trans_eq
            (by dsimp only [g₁]; linear_combination (C_adj_d * ‖μ‖ * d ^ (α : ℝ)) * hpow)
        · exact (mul_le_mul_of_nonneg_left hμ_two (by positivity)).trans_eq
            (by dsimp only [g₂]; rw [show -((n : ℝ) - (α : ℝ)) = (α : ℝ) - n by ring]; ring)
      have hg₁_bd : ∫ y in S, g₁ y ∂σ ≤ C_adj_d * C_glob * ‖μ‖ * d ^ (α : ℝ) := by
        refine (setIntegral_mono_set hg₁_all.integrableOn (Eventually.of_forall fun _ ↦ by
          positivity) (Eventually.of_forall fun _ _ ↦ mem_univ _)).trans ?_
        rw [setIntegral_univ, integral_const_mul]
        exact (mul_le_mul_of_nonneg_left (hglob_int x₂).2 (by positivity)).trans_eq (by ring)
      have hg₂_bd : ∫ y in S, g₂ y ∂σ ≤
          C_adj_d * C_ext * (2 : ℝ) ^ (α : ℝ) * ‖μ‖ * d ^ (α : ℝ) := by
        have hbd := (le_abs_self _).trans (abs_setIntegral_compl_ball_rpow_le
          (C_f := 2 * C_adj_d * ‖μ‖) hd (by positivity) (hext_int x₂ (by positivity)) hg₂
          (Eventually.of_forall fun y ↦ (abs_of_nonneg (by positivity : 0 ≤ g₂ y)).le))
        have h2p := rpow_mul_rpow_eq two_pos (by ring : (1 : ℝ) + ((α : ℝ) - 1) = (α : ℝ))
        rw [Real.rpow_one] at h2p
        exact hbd.trans_eq (by linear_combination (C_adj_d * C_ext * ‖μ‖ * d ^ (α : ℝ)) * h2p)
      exact ((Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)).trans
        ((setIntegral_mono_ae_restrict hint_D1.norm (hg₁.add hg₂) hD1_pt).trans
        ((integral_add hg₁ hg₂).trans_le ((add_le_add hg₁_bd hg₂_bd).trans_eq
          (by dsimp only [C_diff]; ring))))
    have hD3_bd : |∫ y in S, D₃ y ∂σ| ≤ C_d2 * C_ext * (2 : ℝ) ^ ((α : ℝ) - 1) * d ^ (α : ℝ) :=
      abs_setIntegral_compl_ball_rpow_le hd hC_d2.le (hext_int x₂ (by positivity : 0 < 2 * d))
        hint_D3 (by
          rw [ae_restrict_iff' measurableSet_ball.compl]
          filter_upwards [ae_surface_of_frontier fun _ h ↦ h] with y hy hyS
          rw [mem_compl_iff, mem_ball, not_lt, dist_eq_norm, norm_sub_rev y x₂] at hyS
          rw [show -((n : ℝ) - (α : ℝ)) = (α : ℝ) - (n : ℝ) by ring]
          exact (hfderiv_diff x₁ z₁.property x₂ z₂.property y hy hyS).trans_eq (by ring))
    have hD2_bd : |∫ y in S, D₂ y ∂σ| ≤
        (C_R + kernelConst n * C_σ * (3 : ℝ) ^ (n - 1)) * (K_ν : ℝ) * d ^ (α : ℝ) := by
      have hν_diff : ‖ν x₁ - ν x₂‖ ≤ (K_ν : ℝ) * d ^ (α : ℝ) := by
        have := hK_ν.dist_le z₁.property z₂.property; rwa [dist_eq_norm, dist_eq_norm] at this
      have h_split := integral_add_compl (μ := σ.restrict S) (s := Metric.ball x₁ (3 * d))
        measurableSet_ball hint_D2
      rw [Measure.restrict_restrict measurableSet_ball.compl, inter_eq_self_of_subset_left hS_sub3,
        Measure.restrict_restrict measurableSet_ball] at h_split
      have h_ext3 : |∫ y in (Metric.ball x₁ (3 * d))ᶜ, D₂ y ∂σ| ≤
          C_R * ((K_ν : ℝ) * d ^ (α : ℝ)) := by
        rw [show ∫ y in (Metric.ball x₁ (3 * d))ᶜ, D₂ y ∂σ = (∫ y in (Metric.ball x₁ (3 * d))ᶜ,
            fderiv ℝ (laplaceFundamentalSolution n) (x₁ - y) ∂σ) (ν x₁ - ν x₂) from
            (ContinuousLinearMap.integral_apply (hint_f1.mono_set hS_sub3) (ν x₁ - ν x₂)).symm,
            ← Real.norm_eq_abs]
        exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul
          (hriesz x₁ z₁.property (3 * d) (by positivity)) hν_diff (norm_nonneg _) hC_R.le)
      have h_ann : |∫ y in Metric.ball x₁ (3 * d) ∩ S, D₂ y ∂σ| ≤
          kernelConst n * C_σ * (3 : ℝ) ^ (n - 1) * (K_ν : ℝ) * d ^ (α : ℝ) := by
        have hbd := abs_setIntegral_le_of_ae_le_const
          (M := kernelConst n * d ^ (1 - (n : ℝ)) * ((K_ν : ℝ) * d ^ (α : ℝ)))
          Set.inter_subset_left (hint_D2.mono_set Set.inter_subset_right) (by positivity) (by
            rw [ae_restrict_iff' (measurableSet_ball.inter measurableSet_ball.compl)]
            filter_upwards with y ⟨_, hyS⟩
            rw [mem_compl_iff, mem_ball, not_lt, dist_eq_norm, norm_sub_rev y x₂] at hyS
            have hdy : d ≤ ‖x₁ - y‖ := by
              have := norm_sub_le_norm_sub_add_norm_sub x₂ x₁ y
              rw [norm_sub_rev x₂ x₁] at this; dsimp only [d] at hyS ⊢; linarith
            rw [← Real.norm_eq_abs]; exact (ContinuousLinearMap.le_opNorm _ _).trans (by
              rw [HolderPotential.norm_fderiv_laplaceFundamentalSolution (by omega : n ≠ 2)
                (norm_pos_iff.mp (lt_of_lt_of_le hd hdy))]
              change (((n : ℝ) * volume.real (ball 0 1))⁻¹ * ‖x₁ - y‖ ^ (1 - (n : ℝ))) * _ ≤ _
              exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hd hdy
                (by linarith : 1 - (n : ℝ) ≤ 0)) hc_n.le) hν_diff (norm_nonneg _) (by positivity)))
          (hσ_ball x₁ (by positivity : 0 ≤ 3 * d))
        rw [mul_pow] at hbd; exact hbd.trans_eq (by
          linear_combination (kernelConst n * C_σ * (3 : ℝ) ^ (n - 1) * (K_ν : ℝ) *
            d ^ (α : ℝ)) * rpow_one_sub_mul_pow_sub_one (by omega : 1 ≤ n) hd)
      rw [← h_split]; exact ((abs_add_le _ _).trans (add_le_add h_ann h_ext3)).trans_eq (by ring)
    have hS_bd : |∫ y in S, (F₁ - F₂) y ∂σ| ≤ (C_diff + C_one) * ‖μ‖ * d ^ (α : ℝ) := by
      have h_eq : ∫ y in S, (F₁ - F₂) y ∂σ =
          ∫ y in S, D₁ y ∂σ + μ₀ * (∫ y in S, D₂ y ∂σ + ∫ y in S, D₃ y ∂σ) := by
        have ha := integral_add (hint_D1.add (hint_D2.const_mul μ₀)) (hint_D3.const_mul μ₀)
        simp only [Pi.add_apply] at ha
        rw [setIntegral_congr_fun measurableSet_ball.compl (fun y _ ↦ by
          change F₁ y - F₂ y = D₁ y + μ₀ * D₂ y + μ₀ * D₃ y; linarith [hD1_eq y]), ha,
          integral_add hint_D1 (hint_D2.const_mul μ₀), integral_const_mul, integral_const_mul]
        ring
      have h2_bd : |μ₀ * (∫ y in S, D₂ y ∂σ + ∫ y in S, D₃ y ∂σ)| ≤
          C_one * ‖μ‖ * d ^ (α : ℝ) := by
        rw [abs_mul]; exact (mul_le_mul hμ₀ ((abs_add_le _ _).trans (add_le_add hD2_bd hD3_bd))
          (abs_nonneg _) (norm_nonneg μ)).trans_eq (by dsimp only [C_one]; ring)
      rw [h_eq]; exact (abs_add_le _ _).trans ((add_le_add hD1_bd h2_bd).trans_eq (by ring))
    exact (abs_add_le _ _).trans ((add_le_add hball_bd hS_bd).trans
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by dsimp only [C]; linarith [le_max_right C_sup (C_ball + C_diff + C_one)] :
          C_ball + (C_diff + C_one) ≤ C) (norm_nonneg μ))
        (Real.rpow_nonneg hd.le _)).trans_eq' (by ring)))
  exact ⟨mkFrontierHolderCLM hα₀ T C hC.le hadd hsmul hsup hhol,
    mkFrontierHolderCLM_apply hα₀ T C hC.le hadd hsmul hsup hhol⟩

end AdjointDoubleLayerOp

section L2Adjointness

private lemma measurable_extFrontierFun {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ : frontier Ω → ℝ} (hφ : Measurable φ) : Measurable (extFrontierFun Ω φ) := by
  classical
  intro s hs
  have hpre : extFrontierFun Ω φ ⁻¹' s =
      Subtype.val '' (φ ⁻¹' s) ∪ if (0 : ℝ) ∈ s then (frontier Ω)ᶜ else ∅ := by
    ext x; by_cases hx : x ∈ frontier Ω <;>
      simp [HolderPotential.extFrontierFun_of_mem, HolderPotential.extFrontierFun_of_notMem, hx]
  rw [hpre]
  exact ((MeasurableEmbedding.subtypeVal isClosed_frontier.measurableSet).measurableSet_image.mpr
    (hφ hs)).union (by split_ifs; exacts [isClosed_frontier.measurableSet.compl, .empty])

/-- `L²(∂Ω)` duality between `W_{∂Ω}` and `W^*_{∂Ω}` on bounded `C^{1,α}` domains (`n ≥ 3`). -/
theorem doubleLayerBoundaryOp_L2_adjoint {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ))
    (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    {φ ψ : frontier Ω → ℝ} (hφ_meas : Measurable φ) (hψ_meas : Measurable ψ)
    {Mφ Mψ : ℝ} (hφ_bd : ∀ z, |φ z| ≤ Mφ) (hψ_bd : ∀ z, |ψ z| ≤ Mψ) :
    ∫ x, extFrontierFun Ω φ x *
        doubleLayerBoundaryOp (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn) Ω
          (extFrontierFun Ω ψ) x ∂(euclideanSurfaceMeasure Ω) =
      ∫ y, doubleLayerAdjointBoundaryOp (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn) Ω
          (extFrontierFun Ω φ) y * extFrontierFun Ω ψ y ∂(euclideanSurfaceMeasure Ω) := by
  have hn₀ : 0 < n := by omega
  let ν := c1OutwardNormal hn₀ Ω; let σ := euclideanSurfaceMeasure Ω
  have := isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedCkHolderDomain hΩ
  have hφ_ext := measurable_extFrontierFun hφ_meas
  have hψ_ext := measurable_extFrontierFun hψ_meas
  have hφ_ae : ∀ᵐ x ∂σ, |extFrontierFun Ω φ x| ≤ Mφ := ae_surface_of_frontier fun x hx ↦ by
    rw [HolderPotential.extFrontierFun_of_mem _ hx]; exact hφ_bd ⟨x, hx⟩
  have hψ_ae : ∀ᵐ y ∂σ, |extFrontierFun Ω ψ y| ≤ Mψ := ae_surface_of_frontier fun y hy ↦ by
    rw [HolderPotential.extFrontierFun_of_mem _ hy]; exact hψ_bd ⟨y, hy⟩
  have : NeBot (ae σ) := ae_neBot.mpr fun h0 ↦ by
    have hpos := TauCeti.PDE.euclideanSurfaceMeasure_frontier_pos_of_isBoundedLipschitzDomain
      hΩ.isBoundedLipschitzDomain hΩ.nonempty
    simp [σ, h0] at hpos
  have hMφ : 0 ≤ Mφ := let ⟨_, hy⟩ := hφ_ae.exists; (abs_nonneg _).trans hy
  have hMψ : 0 ≤ Mψ := let ⟨_, hy⟩ := hψ_ae.exists; (abs_nonneg _).trans hy
  let G : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ := fun p ↦
    extFrontierFun Ω φ p.1 * fderiv ℝ (laplaceFundamentalSolution n) (p.1 - p.2) (ν p.2) *
      extFrontierFun Ω ψ p.2
  have hG_meas : AEStronglyMeasurable G (σ.prod σ) :=
    (((hφ_ext.comp measurable_fst).aestronglyMeasurable.mul (by
      rw [show (fun p : _ × _ ↦ fderiv ℝ (laplaceFundamentalSolution n) (p.1 - p.2) (ν p.2)) =
          fun p ↦ kernelConst n * ‖p.1 - p.2‖ ^ (-(n : ℝ)) * ⟪p.1 - p.2, ν p.2⟫_ℝ from
        funext fun p ↦ HolderPotential.fderiv_laplaceFundamentalSolution_apply (by omega) _ _]
      exact (measurable_const.mul ((continuous_fst.sub continuous_snd).norm.measurable.pow_const
        _)).aestronglyMeasurable.mul ((continuous_fst.sub continuous_snd).aestronglyMeasurable.inner
          ((aestronglyMeasurable_c1OutwardNormal hΩ).comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_snd)))).mul
      (hψ_ext.comp measurable_snd).aestronglyMeasurable)
  obtain ⟨C_k, hC_k, hk_bd⟩ := abs_doubleLayerKernel_le hn hΩ
  have h3n : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn; have hα_le := coe_le_one_of_ckDomain hΩ
  obtain ⟨C_glob, _, hglob⟩ := integrable_norm_sub_rpow_neg_surfaceMeasure (by omega : 2 ≤ n)
    hΩ.isBoundedLipschitzDomain (by linarith : 0 ≤ (n : ℝ) - 1 - (α : ℝ)) (by linarith)
  have hx_int {x} (hx : x ∈ frontier Ω) : Integrable (fun y ↦ G (x, y)) σ := by
    simpa only [G, mul_assoc] using (integrable_doubleLayerKernel_mul hn hα₀ hΩ
      hψ_ext.aestronglyMeasurable hψ_ae hx).const_mul (extFrontierFun Ω φ x)
  have hG_int : Integrable G (σ.prod σ) := by
    rw [integrable_prod_iff hG_meas]
    refine ⟨(ae_surface_of_frontier fun _ h ↦ h).mono fun _ h ↦ hx_int h,
      Integrable.of_bound hG_meas.norm.integral_prod_right' (Mφ * Mψ * C_k * C_glob) ?_⟩
    filter_upwards [hφ_ae, ae_surface_of_frontier fun x hx ↦ hx] with x hφx hx
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    refine (integral_mono_ae (hx_int hx).norm ((hglob x).1.const_mul (Mφ * Mψ * C_k)) (by
      filter_upwards [hψ_ae, ae_surface_of_frontier fun y hy ↦ hk_bd x hx y hy] with y hψy hky
      rw [Real.norm_eq_abs, abs_mul, abs_mul,
        show -((n : ℝ) - 1 - (α : ℝ)) = 1 + (α : ℝ) - (n : ℝ) by ring]
      exact (mul_le_mul (mul_le_mul hφx hky (abs_nonneg _) hMφ) hψy (abs_nonneg _)
        (by positivity)).trans_eq (by ring))).trans ?_
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (hglob x).2 (by positivity)).trans_eq (by ring)
  rw [show ∫ x, extFrontierFun Ω φ x * doubleLayerBoundaryOp hn₀ Ω (extFrontierFun Ω ψ) x ∂σ =
      -∫ x, ∫ y, G (x, y) ∂σ ∂σ by
    simp_rw [HolderPotential.doubleLayerBoundaryOp_def, HolderPotential.doubleLayerPotential_def,
      mul_neg, ← integral_const_mul, ← integral_neg, G, ν, σ, mul_assoc],
    show ∫ y, doubleLayerAdjointBoundaryOp hn₀ Ω (extFrontierFun Ω φ) y *
        extFrontierFun Ω ψ y ∂σ = -∫ y, ∫ x, G (x, y) ∂σ ∂σ by
      simp_rw [HolderPotential.doubleLayerAdjointBoundaryOp_def]; rw [← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_); dsimp only
      rw [← integral_mul_const, ← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_); dsimp only [G, ν, σ]
      rw [show y - x = -(x - y) by abel,
        HolderPotential.fderiv_laplaceFundamentalSolution_neg (by omega), neg_apply]; ring,
    integral_integral_swap (f := fun x y ↦ G (x, y)) hG_int]

/-- `L²(∂Ω)` duality specialized to bounded continuous boundary densities `φ, ψ ∈ C⁰(∂Ω)`. -/
theorem doubleLayerBoundaryOp_L2_adjoint_bcf {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ))
    (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    (φ ψ : BoundedContinuousFunction (frontier Ω) ℝ) :
    ∫ x, extFrontierFun Ω (fun w ↦ φ w) x *
        doubleLayerBoundaryOp (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn) Ω
          (extFrontierFun Ω fun w ↦ ψ w) x ∂(euclideanSurfaceMeasure Ω) =
      ∫ y, doubleLayerAdjointBoundaryOp (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn) Ω
          (extFrontierFun Ω fun w ↦ φ w) y * extFrontierFun Ω (fun w ↦ ψ w) y
        ∂(euclideanSurfaceMeasure Ω) :=
  doubleLayerBoundaryOp_L2_adjoint hn hα₀ hΩ φ.continuous.measurable ψ.continuous.measurable
    (fun z ↦ φ.norm_coe_le_norm z) (fun z ↦ ψ.norm_coe_le_norm z)

end L2Adjointness

section Ball3Example

private lemma measurePreserving_linearIsometryEquiv_ball3
    (e : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    MeasurePreserving e.toHomeomorph.toMeasurableEquiv
      (euclideanSurfaceMeasure (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1))
      (euclideanSurfaceMeasure (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)) := by
  have he : MeasurePreserving e.toHomeomorph.toMeasurableEquiv
      (Measure.euclideanHausdorffMeasure 2) (Measure.euclideanHausdorffMeasure 2) :=
    ⟨e.continuous.measurable, by
      ext s hs; change Measure.map e (Measure.euclideanHausdorffMeasure 2) s = _
      rw [Measure.map_apply e.continuous.measurable hs,
        e.isometry.euclideanHausdorffMeasure_preimage, Set.range_eq_univ.mpr e.surjective,
        Set.inter_univ]⟩
  rw [TauCeti.PDE.euclideanSurfaceMeasure_def, show (3 - 1 : ℕ) = 2 by rfl]
  simpa only [show (e.toHomeomorph.toMeasurableEquiv ⁻¹'
      frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)) =
      frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) by
    ext x; simp only [mem_preimage, frontier_ball (0 : EuclideanSpace ℝ (Fin 3)) one_ne_zero,
      mem_sphere_zero_iff_norm]; exact e.norm_map x |>.symm ▸ Iff.rfl] using
    he.restrict_preimage (s := frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1))
      isClosed_frontier.measurableSet

private lemma ball3_dot_rpow {e₀ s : EuclideanSpace ℝ (Fin 3)}
    (he : ‖e₀‖ = 1) (hs : ‖s‖ = 1) (hne : e₀ - s ≠ 0) :
    ⟪e₀ - s, e₀⟫_ℝ = (1 / 2 : ℝ) * ‖e₀ - s‖ ^ 2 ∧
      ‖e₀ - s‖ ^ (-(3 : ℝ)) * ‖e₀ - s‖ ^ 2 = ‖e₀ - s‖⁻¹ :=
  ⟨by have h := norm_sub_sq_real e₀ s; rw [he, hs] at h
      rw [inner_sub_left, real_inner_self_eq_norm_sq, he, real_inner_comm]; linarith,
   by rw [← Real.rpow_natCast _ 2, Nat.cast_ofNat, rpow_mul_rpow_eq (norm_pos_iff.mpr hne)
        (by norm_num : -(3 : ℝ) + 2 = -1), Real.rpow_neg_one]⟩

/-- Non-vanishing of the adjoint double-layer boundary operator `W^*_{∂B}` on `B = ball 0 1 ⊆ ℝ³`
at `e₀ = (1, 0, 0)` for the coordinate density `μ(z) = z 0`. -/
theorem doubleLayerAdjointBoundaryOp_ball3_coord_ne_zero {α : ℝ≥0} (hα₀ : 0 < (α : ℝ))
    (hα₁ : (α : ℝ) ≤ 1)
    (μ : TauCeti.HolderSpace α (frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)) ℝ)
    (hμ : ∀ z : frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1), μ z = z.val 0) :
    HolderPotential.doubleLayerAdjointBoundaryOp (by norm_num : 0 < 3)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (HolderPotential.extFrontierFun _ fun w ↦ μ w) (EuclideanSpace.single 0 (1 : ℝ)) ≠ 0 := by
  intro hzero
  let B : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 1
  have hB : IsBoundedCkHolderDomain 1 (α : ℝ) B :=
    TauCeti.PDE.isBoundedCkHolderDomain_ball (by omega) le_rfl α.coe_nonneg hα₁ one_pos 0
  have hB_pos : 0 < euclideanSurfaceMeasure B (frontier B) :=
    TauCeti.PDE.euclideanSurfaceMeasure_frontier_pos_of_isBoundedLipschitzDomain
      hB.isBoundedLipschitzDomain hB.nonempty
  have hfr_iff (w : EuclideanSpace ℝ (Fin 3)) : w ∈ frontier B ↔ ‖w‖ = 1 := by
    simp [B, frontier_ball (0 : EuclideanSpace ℝ (Fin 3)) one_ne_zero]
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have he₀_fr : e₀ ∈ frontier B := (hfr_iff e₀).mpr he₀_norm
  let σ := euclideanSurfaceMeasure B
  have hc₃ := kernelConst_pos (by norm_num : 1 ≤ 3)
  let g := fun y ↦ fderiv ℝ (laplaceFundamentalSolution 3) (e₀ - y) e₀ *
    extFrontierFun B (fun w ↦ μ w) y
  have hz_eval : ∫ y, g y ∂σ = 0 := by
    have h := hzero
    rw [HolderPotential.doubleLayerAdjointBoundaryOp_def,
      TauCeti.PDE.c1OutwardNormal_ball (by norm_num) 0 one_pos he₀_fr, inv_one, one_smul,
      sub_zero] at h
    exact h
  have hint_g : Integrable g σ := by
    simpa only [g, B, TauCeti.PDE.c1OutwardNormal_ball (by norm_num) 0 one_pos he₀_fr, inv_one,
      one_smul, sub_zero] using integrable_adjointDoubleLayerKernel_mul (by norm_num : 3 ≤ 3)
      hα₀ hB (aestronglyMeasurable_extFrontierFun_of_continuous μ.continuous)
      (ae_surface_of_frontier fun y hy ↦ by
        rw [HolderPotential.extFrontierFun_of_mem _ hy]
        simpa [Real.norm_eq_abs] using HolderSpace.norm_apply_le μ ⟨y, hy⟩) he₀_fr
  let negEquiv := LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin 3))
  have hmp_neg := measurePreserving_linearIsometryEquiv_ball3 negEquiv
  have hint_g_neg : Integrable (fun y ↦ g (-y)) σ :=
    (hmp_neg.integrable_comp_emb
      negEquiv.toHomeomorph.toMeasurableEquiv.measurableEmbedding).mpr hint_g
  have hsing (p : EuclideanSpace ℝ (Fin 3)) : ∀ᵐ y ∂σ, y ≠ p := by
    rw [ae_iff]; simpa [σ, B] using
      surfaceMeasure_singleton_eq_zero (by omega : 2 ≤ 3) hB.isBoundedLipschitzDomain p
  have h_pt : ∀ᵐ y ∂σ, g y + g (-y) = (kernelConst 3 / 2) * y 0 * (‖e₀ - y‖⁻¹ - ‖e₀ + y‖⁻¹) ∧
      0 ≤ g y + g (-y) ∧ (g y + g (-y) = 0 → y 0 = 0) := by
    filter_upwards [ae_surface_of_frontier fun y hy ↦ hy, hsing e₀, hsing (-e₀)] with y hy hy1 hy2
    have hy_norm : ‖y‖ = 1 := (hfr_iff y).mp hy
    have h_neg_fr : -y ∈ frontier B := (hfr_iff (-y)).mpr (by simpa [norm_neg] using hy_norm)
    have hbm := ball3_dot_rpow he₀_norm hy_norm (sub_ne_zero.mpr (Ne.symm hy1))
    have hbp := ball3_dot_rpow he₀_norm (by rwa [norm_neg] : ‖-y‖ = 1)
      (by rw [sub_neg_eq_add]; exact fun h0 ↦ hy2 (eq_neg_of_add_eq_zero_right h0))
    rw [sub_neg_eq_add] at hbp
    have hsum : g y + g (-y) = (kernelConst 3 / 2) * y 0 * (‖e₀ - y‖⁻¹ - ‖e₀ + y‖⁻¹) := by
      dsimp only [g, kernelConst]
      rw [HolderPotential.fderiv_laplaceFundamentalSolution_apply (by norm_num),
        HolderPotential.extFrontierFun_of_mem _ hy, hμ ⟨y, hy⟩, hbm.1,
        HolderPotential.fderiv_laplaceFundamentalSolution_apply (by norm_num),
        HolderPotential.extFrontierFun_of_mem _ h_neg_fr, hμ ⟨-y, h_neg_fr⟩,
        show (-y : EuclideanSpace ℝ (Fin 3)) 0 = -y 0 by rfl, sub_neg_eq_add, hbp.1]
      linear_combination (((3 : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin 3)) 1))⁻¹ / 2 *
        y 0) * hbm.2 - (((3 : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin 3)) 1))⁻¹ / 2 *
        y 0) * hbp.2
    have hdiff_sq : ‖e₀ + y‖ ^ 2 - ‖e₀ - y‖ ^ 2 = 4 * y 0 := by
      rw [norm_add_sq_real, norm_sub_sq_real, EuclideanSpace.inner_single_left]; simp; ring
    refine ⟨hsum, ?_, ?_⟩
    · rw [hsum]; rcases le_total (y 0) 0 with hy0 | hy0
      · exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) hy0)
          (sub_nonpos.mpr (inv_anti₀
            (norm_pos_iff.mpr fun h0 ↦ hy2 (eq_neg_of_add_eq_zero_right h0))
            (by nlinarith [norm_nonneg (e₀ - y), norm_nonneg (e₀ + y)])))
      · exact mul_nonneg (by positivity) (sub_nonneg.mpr
          (inv_anti₀ (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hy1)))
            (by nlinarith [norm_nonneg (e₀ - y), norm_nonneg (e₀ + y)])))
    · intro h0; rw [hsum, mul_eq_zero, mul_eq_zero] at h0
      rcases h0 with ((hc | hy0) | hinv) <;> [linarith; exact hy0;
        (rw [inv_injective (sub_eq_zero.mp hinv), sub_self] at hdiff_sq; linarith)]
  have hy0 : ∀ᵐ y ∂σ, y 0 = 0 := (h_pt.and ((integral_eq_zero_iff_of_nonneg_ae
    (h_pt.mono fun _ h ↦ h.2.1) (hint_g.add hint_g_neg)).mp (by
      rw [integral_add hint_g hint_g_neg, show ∫ y, g (-y) ∂σ = ∫ y, g y ∂σ by
        simpa [negEquiv, σ, B] using hmp_neg.integral_comp' g, hz_eval, add_zero]))).mono
    fun _ ⟨h, h0⟩ ↦ h.2.2 h0
  have hy_all : ∀ᵐ y ∂σ, ∀ i : Fin 3, y i = 0 := ae_all_iff.mpr fun i ↦
    ((measurePreserving_linearIsometryEquiv_ball3 (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
      (Equiv.swap (0 : Fin 3) i))).quasiMeasurePreserving.ae hy0).mono fun y hy ↦ by
      simpa [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply] using hy
  exact hB_pos.ne' (measure_mono_null (subset_univ (frontier B)) (by
    simpa only [B, not_false_eq_true, ofPred_true] using ae_iff.mp (show ∀ᵐ _y ∂σ, False from
      ((ae_surface_of_frontier fun _ h ↦ h).and hy_all).mono fun y ⟨hy, hall⟩ ↦ by
        rw [hfr_iff, (by ext i; exact hall i : y = 0), norm_zero] at hy; norm_num at hy)))

/- Non-degenerate example on the three-dimensional unit ball `ball 0 1 ⊆ ℝ³` for
`adjointDoubleLayerOp_bounded` and `doubleLayerBoundaryOp_L2_adjoint`. -/
example :
    let B : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 1
    let α : ℝ≥0 := ⟨(1 : ℝ) / 2, by norm_num⟩
    0 < (α : ℝ) ∧ (α : ℝ) < 1 ∧ IsBoundedCkHolderDomain 1 (α : ℝ) B ∧
    ∃ (Wstar : HolderSpace α (frontier B) ℝ →L[ℝ] HolderSpace α (frontier B) ℝ)
      (μ : HolderSpace α (frontier B) ℝ),
      (∀ f (z : frontier B), Wstar f z =
        doubleLayerAdjointBoundaryOp (by norm_num : 0 < 3) B
          (extFrontierFun B fun w ↦ f w) z.val) ∧
      Wstar μ ≠ 0 ∧ (∀ z : frontier B, μ z = z.val 0) ∧
      (∫ x, extFrontierFun B (fun z ↦ μ z) x *
          doubleLayerBoundaryOp (by norm_num : 0 < 3) B (extFrontierFun B fun z ↦ μ z) x
          ∂(euclideanSurfaceMeasure B) =
        ∫ y, doubleLayerAdjointBoundaryOp (by norm_num : 0 < 3) B (extFrontierFun B fun z ↦ μ z) y *
          extFrontierFun B (fun z ↦ μ z) y ∂(euclideanSurfaceMeasure B)) := by
  let B : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 1
  let α : ℝ≥0 := ⟨(1 : ℝ) / 2, by norm_num⟩
  have hα₀ : 0 < (α : ℝ) := by change (0 : ℝ) < 1 / 2; norm_num
  have hα₁ : (α : ℝ) < 1 := by change (1 / 2 : ℝ) < 1; norm_num
  have hB : IsBoundedCkHolderDomain 1 (α : ℝ) B :=
    TauCeti.PDE.isBoundedCkHolderDomain_ball (by omega) le_rfl α.coe_nonneg hα₁.le one_pos 0
  obtain ⟨Wstar, hWstar⟩ := adjointDoubleLayerOp_bounded (by norm_num : 3 ≤ 3) hα₀ hα₁ hB
  let hfr_cpt : IsCompact (frontier B) :=
    hB.isBounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hcd : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).contDiff
  let μ : HolderSpace α (frontier B) ℝ := holderSpaceOfContDiffOne hα₁.le hfr_cpt hcd
  have hμ_apply : ∀ z : frontier B, μ z = z.val 0 :=
    fun z ↦ holderSpaceOfContDiffOne_apply hα₁.le hfr_cpt hcd z
  have hL2 := doubleLayerBoundaryOp_L2_adjoint_bcf (by norm_num : 3 ≤ 3) hα₀ hB
    μ.toBoundedContinuousFunction μ.toBoundedContinuousFunction
  simp only [HolderSpace.toBoundedContinuousFunction_apply] at hL2
  refine ⟨hα₀, hα₁, hB, Wstar, μ, hWstar, ?_, hμ_apply, hL2⟩
  intro hzero
  have he₀_fr : EuclideanSpace.single 0 (1 : ℝ) ∈ frontier B := by
    simp [B, frontier_ball (0 : EuclideanSpace ℝ (Fin 3)) one_ne_zero, PiLp.norm_single]
  have hz_eval : Wstar μ ⟨EuclideanSpace.single 0 (1 : ℝ), he₀_fr⟩ = 0 := by rw [hzero]; rfl
  rw [hWstar] at hz_eval
  exact doubleLayerAdjointBoundaryOp_ball3_coord_ne_zero hα₀ hα₁.le μ hμ_apply hz_eval

end Ball3Example

end PaperLib.Analysis.PDE.SchauderLayerFoundation

end
