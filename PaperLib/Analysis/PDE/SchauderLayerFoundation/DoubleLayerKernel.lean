/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.HarmonicLayerPotential.Defs
public import PaperLib.Analysis.PDE.SchauderLayerFoundation.MaueIntegration
public import PaperLib.Analysis.Holder.BoundaryC1Holder
import PaperLib.Analysis.PDE.SchauderLayerFoundation.SingleLayerKernel
import PaperLib.Analysis.Convolution.HolderMollifier
import PaperLib.Analysis.Holder.CkDomainNormal
import PaperLib.Analysis.PDE.SchauderLayerFoundation.ChartGeometry
import PaperLib.Analysis.PDE.SchauderLayerFoundation.ChartSurfaceIntegration
import PaperLib.Analysis.PDE.SchauderLayerFoundation.GreenRepresentation
import PaperLib.Analysis.PDE.SchauderLayerFoundation.WeaklySingularKernels
import PaperLib.Analysis.PDE.SchauderLayerFoundation.WeaklySingularOps
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.InnerProductSpace.Harmonic.Analytic

/-!
# Double-Layer Potential Regularity, Maue Gradient Identity, and Jump Bounds

Differentiability off `∂Ω` via Maue's single-layer curl representation, harmonicity off `∂Ω` and
at infinity via Kelvin transform analyticity, and quantitative interior/exterior boundary-limit
Hölder bounds for `w_Ω[μ]` on bounded `C^{1,α}` domains `Ω ⊆ ℝⁿ` (`n ≥ 3`, `0 < α < 1`) under
standard Lean axioms.

## Main results

* `PaperLib.Analysis.PDE.SchauderLayerFoundation.hasFDerivAt_doubleLayerPotential`,
  `PaperLib.Analysis.PDE.SchauderLayerFoundation.fderiv_doubleLayerPotential_apply`,
  `PaperLib.Analysis.PDE.SchauderLayerFoundation.differentiableAt_doubleLayerPotential`:
  differentiability
  and gradient formulas off `∂Ω`.
* `PaperLib.Analysis.PDE.SchauderLayerFoundation.fderiv_doubleLayerPotential_eq_sum_singleLayer`:
  Maue
  gradient identity expressing `Dw_Ω[μ]` in terms of single-layer gradients of tangential curl
  derivatives.
* `PaperLib.Analysis.PDE.SchauderLayerFoundation.harmonicOnNhd_doubleLayerPotential`,
  `PaperLib.Analysis.PDE.SchauderLayerFoundation.isHarmonicAtInfinity_doubleLayerPotential`:
  harmonicity off
  `∂Ω` and at infinity.
* `PaperLib.Analysis.PDE.SchauderLayerFoundation`
  `exists_doubleLayerPotential_sub_boundaryLimit_interior_le`,


  `PaperLib.Analysis.PDE.SchauderLayerFoundation`
  `exists_doubleLayerPotential_sub_boundaryLimit_exterior_le`:
  quantitative interior and exterior boundary-limit Hölder estimates.

## References

* C. Miranda, *Atti Accad. Naz. Lincei Mem.* (8) 7 (1965), 303–336.
* G. B. Folland, *Introduction to Partial Differential Equations*, 2nd ed., 1995, Ch. 3.
* D. Colton and R. Kress, *Integral Equation Methods in Scattering Theory*, SIAM, 2013, Ch. 2.
-/

public section
noncomputable section
namespace PaperLib.Analysis.PDE.SchauderLayerFoundation

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open HolderPotential TauCeti.PDE
open TauCeti (HolderSpace)
open scoped BigOperators ContDiff ENNReal NNReal RealInnerProductSpace

private abbrev Rn (n : ℕ) := EuclideanSpace ℝ (Fin n)

section CommonHelpers

private lemma coe_le_one_of_ckDomain {n : ℕ} {α : ℝ≥0} {Ω : Set (Rn n)}
    (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω) : (α : ℝ) ≤ 1 :=
  let ⟨_, _, _, _, _, hck⟩ := TauCeti.PDE.isBoundedCkHolderDomain_iff.mp hΩ
  (MeasureTheory.hasCkHolderBoundary_iff.mp hck).2.2.2.1

private def kernelConst (n : ℕ) : ℝ := ((n : ℝ) * volume.real (ball (0 : Rn n) 1))⁻¹

private lemma kernelConst_pos {n : ℕ} (hn : 1 ≤ n) : 0 < kernelConst n :=
  inv_pos.mpr (mul_pos (by exact_mod_cast hn) (TauCeti.volume_real_unitBall_pos n))

private lemma nonneg_of_ae_abs_le {n : ℕ} {α : ℝ≥0} {Ω : Set (Rn n)}
    (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω) {μ : Rn n → ℝ} {M : ℝ}
    (hM : ∀ᵐ y ∂(euclideanSurfaceMeasure Ω), |μ y| ≤ M) : 0 ≤ M := by
  have hpos := TauCeti.PDE.euclideanSurfaceMeasure_frontier_pos_of_isBoundedLipschitzDomain
    hΩ.isBoundedLipschitzDomain hΩ.nonempty
  have : NeBot (ae (euclideanSurfaceMeasure Ω)) := ae_neBot.mpr fun h0 ↦ by simp [h0] at hpos
  obtain ⟨y, hy⟩ := hM.exists; exact (abs_nonneg (μ y)).trans hy

private lemma ae_extFrontier_bd {n : ℕ} {α : ℝ≥0} {Ω : Set (Rn n)}
    (μ : HolderSpace α (frontier Ω) ℝ) :
    AEStronglyMeasurable (extFrontierFun Ω fun w ↦ μ w) (euclideanSurfaceMeasure Ω) ∧
      ∀ᵐ y ∂(euclideanSurfaceMeasure Ω), |extFrontierFun Ω (fun w ↦ μ w) y| ≤ ‖μ‖ :=
  ⟨aestronglyMeasurable_extFrontierFun_of_continuous μ.continuous,
    ae_surface_of_frontier fun y hy ↦ by
      rw [extFrontierFun_of_mem _ hy]
      simpa [Real.norm_eq_abs] using TauCeti.HolderSpace.norm_apply_le μ ⟨y, hy⟩⟩

private lemma aestronglyMeasurable_fderiv_laplace_nu_mul {n : ℕ} {α : ℝ≥0} {Ω : Set (Rn n)}
    (hn : 3 ≤ n) (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω) (z : Rn n) {μ : Rn n → ℝ}
    (hμ_m : AEStronglyMeasurable μ (euclideanSurfaceMeasure Ω)) :
    AEStronglyMeasurable (fun y ↦ -(fderiv ℝ (laplaceFundamentalSolution n) (z - y)
        (c1OutwardNormal (by omega : 0 < n) Ω y) * μ y)) (euclideanSurfaceMeasure Ω) := by
  have hker : AEStronglyMeasurable (fun y ↦ fderiv ℝ (laplaceFundamentalSolution n) (z - y)
      (c1OutwardNormal (by omega : 0 < n) Ω y)) (euclideanSurfaceMeasure Ω) := by
    rw [show (fun y ↦ fderiv ℝ (laplaceFundamentalSolution n) (z - y)
          (c1OutwardNormal (by omega : 0 < n) Ω y)) = fun y ↦ kernelConst n *
          ‖z - y‖ ^ (-(n : ℝ)) * ⟪z - y, c1OutwardNormal (by omega : 0 < n) Ω y⟫_ℝ from
      funext fun y ↦ fderiv_laplaceFundamentalSolution_apply (by omega : n ≠ 2) _ _]
    exact (measurable_const.mul ((continuous_const.sub continuous_id).norm.measurable.pow_const
      _)).aestronglyMeasurable.mul (continuous_inner.comp_aestronglyMeasurable
        ((continuous_const.sub continuous_id).aestronglyMeasurable.prodMk
          (aestronglyMeasurable_c1OutwardNormal hΩ)))
  exact (hker.mul hμ_m).neg

private lemma dist_ge_half_of_mem_closedBall {n : ℕ} {Ω : Set (Rn n)} {x : Rn n} {r : ℝ}
    (hball : ball x r ⊆ (frontier Ω)ᶜ) {z y : Rn n} (hz : z ∈ closedBall x (r / 2))
    (hy : y ∈ frontier Ω) : r / 2 ≤ ‖z - y‖ := by
  have hy_out : y ∉ ball x r := fun hmem ↦ hball hmem hy
  rw [mem_ball, not_lt, dist_eq_norm, norm_sub_rev] at hy_out; rw [mem_closedBall,
    dist_eq_norm] at hz
  have ht := norm_add_le (x - z) (z - y); rw [sub_add_sub_cancel, norm_sub_rev x z] at ht; linarith

private def holderSpaceOfContDiffOne {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ≥0}
    (hα : (α : ℝ) ≤ 1) {K : Set E} (hK : IsCompact K) {f : E → F} (hf : ContDiff ℝ 1 f) :
    HolderSpace α K F := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  refine TauCeti.HolderSpace.ofBoundedContinuousFunction (BoundedContinuousFunction.mkOfCompact
    ⟨fun z : K ↦ f z.val, hf.continuous.comp continuous_subtypeVal⟩) ?_
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall (0 : E); let R := max R₀ 0
  have hR : K ⊆ closedBall (0 : E) R := hR₀.trans (closedBall_subset_closedBall (le_max_left _ _))
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn
    (hf.continuous_fderiv one_ne_zero).continuousOn
  have hlip : LipschitzWith ⟨max B 0, le_max_right _ _⟩ (fun z : K ↦ f z.val) :=
    LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ by
      rw [Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
      exact (convex_closedBall (0 : E) R).norm_image_sub_le_of_norm_fderiv_le
        (fun z _ ↦ hf.differentiable one_ne_zero z)
        (fun x hx ↦ (hB x hx).trans (le_max_left _ _)) (hR z₂.property) (hR z₁.property)
  exact (hlip.holderWith.of_le (D := (⟨2 * R, mul_nonneg two_pos.le (le_max_right R₀ 0)⟩ : ℝ≥0))
    (fun z₁ z₂ ↦ by
      rw [Subtype.edist_eq, edist_dist, dist_eq_norm]
      exact (ENNReal.ofReal_le_ofReal ((norm_sub_le _ _).trans (by
        change ‖z₁.val‖ + ‖z₂.val‖ ≤ 2 * R
        linarith [mem_closedBall_zero_iff.mp (hR z₁.property),
          mem_closedBall_zero_iff.mp (hR z₂.property)]))).trans_eq ENNReal.ofReal_coe_nnreal)
    (NNReal.coe_le_coe.mp hα)).memHolder

private lemma holderSpaceOfContDiffOne_apply {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : ℝ≥0} (hα : (α : ℝ) ≤ 1) {K : Set E} (hK : IsCompact K) {f : E → F}
    (hf : ContDiff ℝ 1 f) (z : K) : holderSpaceOfContDiffOne hα hK hf z = f z.val := by
  rw [holderSpaceOfContDiffOne, TauCeti.HolderSpace.ofBoundedContinuousFunction_apply]; rfl

private def boundaryC1HolderOfContDiffTwo {n : ℕ} {α : ℝ≥0} {Ω : Set (Rn n)}
    (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω) {g : Rn n → ℝ} (hg : ContDiff ℝ 2 g) :
    BoundaryC1Holder α Ω :=
  let hα := coe_le_one_of_ckDomain hΩ
  let hfr := hΩ.isBounded.isCompact_closure.of_isClosed_subset
    isClosed_frontier frontier_subset_closure
  have hgrad_cd : ContDiff ℝ 1 (gradient g) := by
    rw [show gradient g = fun x ↦ toDualSymmL (fderiv ℝ g x) from
      funext fun _ ↦ by simp [gradient, toDualSymmL_apply]]
    exact toDualSymmL.contDiff.comp (hg.fderiv_right (m := 1) (by norm_num))
  let gA := holderSpaceOfContDiffOne hα hfr hgrad_cd; let νH := c1OutwardNormalHolder hα hΩ
  let dH := (innerSL ℝ : Rn n →L[ℝ] Rn n →L[ℝ] ℝ).compHolder₂ gA νH
  let tH := gA - (ContinuousLinearMap.lsmul ℝ ℝ).compHolder₂ dH νH
  BoundaryC1Holder.mkOfDomain hΩ (holderSpaceOfContDiffOne hα hfr (hg.of_le (by norm_num))) tH
    (fun x ↦ by
      simp only [tH, dH, νH, gA, TauCeti.HolderSpace.sub_apply, holderSpaceOfContDiffOne_apply,
        ContinuousLinearMap.compHolder₂_apply, ContinuousLinearMap.lsmul_apply,
        c1OutwardNormalHolder_apply hα hΩ x, innerSL_apply_apply ℝ, inner_sub_left,
        real_inner_smul_left]
      rw [real_inner_self_eq_norm_sq, norm_c1OutwardNormal
        (isC1Domain_of_isBoundedCkHolderDomain hΩ) x.property]; ring)
    (fun x ↦ holderSpaceOfContDiffOne_apply hα hfr (hg.of_le (by norm_num)) x)
    (fun x ↦ by
      have hfd := (hg.differentiable (by norm_num : (2 : WithTop ℕ∞) ≠ 0) x.val).hasFDerivAt
      have heq : innerSL ℝ (gradient g x.val) = fderiv ℝ g x.val := by
        ext v; rw [innerSL_apply_apply ℝ, inner_gradient_left]
      have hsub := (heq ▸ hfd.congr_fderiv hfd.fderiv.symm).hasFDerivWithinAt.sub
        ((hasFDerivWithinAt_const_inner_c1OutwardNormal hΩ x.property).const_smul (dH x))
      rw [show innerSL ℝ (gradient g x.val) - dH x • innerSL ℝ (c1OutwardNormal
          (lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim) Ω x.val) = innerSL ℝ (tH x) from by
        ext v; simp [tH, dH, νH, gA, c1OutwardNormalHolder_apply hα hΩ x,
          innerSL_apply_apply ℝ, holderSpaceOfContDiffOne_apply]] at hsub
      exact hsub.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by simp) (by simp))

private lemma boundaryC1HolderOfContDiffTwo_apply {n : ℕ} {α : ℝ≥0} {Ω : Set (Rn n)}
    (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω) {g : Rn n → ℝ} (hg : ContDiff ℝ 2 g)
    (z : frontier Ω) : boundaryC1HolderOfContDiffTwo hΩ hg z = g z.val := by
  rw [← BoundaryC1Holder.valHolder_apply]; dsimp only [boundaryC1HolderOfContDiffTwo]
  rw [BoundaryC1Holder.valHolder_mkOfDomain, holderSpaceOfContDiffOne_apply]

private lemma tangGradHolder_boundaryC1HolderOfContDiffTwo {n : ℕ} {α : ℝ≥0} {Ω : Set (Rn n)}
    (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω) {g : Rn n → ℝ} (hg : ContDiff ℝ 2 g)
    (z : frontier Ω) :
    (boundaryC1HolderOfContDiffTwo hΩ hg).tangGradHolder z = gradient g z.val -
      ⟪gradient g z.val, c1OutwardNormal (lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim) Ω z.val⟫_ℝ •
        c1OutwardNormal (lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim) Ω z.val := by
  dsimp only [boundaryC1HolderOfContDiffTwo]; rw [BoundaryC1Holder.tangGradHolder_mkOfDomain]
  simp [c1OutwardNormalHolder_apply (coe_le_one_of_ckDomain hΩ) hΩ z,
    innerSL_apply_apply ℝ, holderSpaceOfContDiffOne_apply]

private lemma exists_bounds_fderiv_laplace_on_ball {n : ℕ} {α : ℝ≥0} {Ω : Set (Rn n)}
    (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω) {x₀ : Rn n} {r : ℝ} (hr : 0 < r)
    (hball : ball x₀ r ⊆ (frontier Ω)ᶜ) :
    ∃ M₁ M₂ M₃ : ℝ, 0 ≤ M₁ ∧ 0 ≤ M₂ ∧ 0 ≤ M₃ ∧ ∀ x ∈ ball x₀ (r / 2), ∀ y ∈ frontier Ω,
      ‖fderiv ℝ (laplaceFundamentalSolution n) (x - y)‖ ≤ M₁ ∧
      ‖fderiv ℝ (fderiv ℝ (laplaceFundamentalSolution n)) (x - y)‖ ≤ M₂ ∧
      ∀ v u w : Rn n,
        ‖((fderiv ℝ (fderiv ℝ (fderiv ℝ (laplaceFundamentalSolution n))) (x - y) v) u) w‖ ≤
          M₃ * ‖v‖ * ‖u‖ * ‖w‖ := by
  let : NormedAddCommGroup (Rn n →L[ℝ] ℝ) := inferInstance
  let : NormedSpace ℝ (Rn n →L[ℝ] ℝ) := inferInstance
  let : NormedAddCommGroup (Rn n →L[ℝ] Rn n →L[ℝ] ℝ) := inferInstance
  let : NormedSpace ℝ (Rn n →L[ℝ] Rn n →L[ℝ] ℝ) := inferInstance
  let : NormedAddCommGroup (Rn n →L[ℝ] Rn n →L[ℝ] Rn n →L[ℝ] ℝ) := inferInstance
  let : NormedSpace ℝ (Rn n →L[ℝ] Rn n →L[ℝ] Rn n →L[ℝ] ℝ) := inferInstance
  have hK_cpt : IsCompact (closedBall x₀ (r / 2) ×ˢ frontier Ω) :=
    (isCompact_closedBall x₀ (r / 2)).prod
      (hΩ.isBounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure)
  have hbd : ∀ {E : Type} [NormedAddCommGroup E] (F : Rn n → E), ContinuousOn F ({0}ᶜ) →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ ball x₀ (r / 2), ∀ y ∈ frontier Ω, ‖F (x - y)‖ ≤ M := fun F hF ↦ by
    obtain ⟨B, hB⟩ := hK_cpt.exists_bound_of_continuousOn (hF.comp
      (continuous_fst.sub continuous_snd).continuousOn fun p ⟨hx, hy⟩ ↦
        mem_compl_singleton_iff.mpr (norm_pos_iff.mp
          (lt_of_lt_of_le (half_pos hr) (dist_ge_half_of_mem_closedBall hball hx hy))))
    exact ⟨max B 0, le_max_right _ _,
      fun x hx y hy ↦ (hB (x, y) ⟨ball_subset_closedBall hx, hy⟩).trans (le_max_left _ _)⟩
  have han := analyticOnNhd_fderiv_laplaceFundamentalSolution n
  obtain ⟨M₁, hM₁, hB₁⟩ := hbd _ han.continuousOn
  obtain ⟨M₂, hM₂, hB₂⟩ := hbd _ fun z hz ↦ (han z hz).fderiv.continuousAt.continuousWithinAt
  obtain ⟨M₃, hM₃, hB₃⟩ := hbd _ fun z hz ↦ (han z hz).fderiv.fderiv.continuousAt.continuousWithinAt
  refine ⟨M₁, M₂, M₃, hM₁, hM₂, hM₃, fun x hx y hy ↦ ⟨hB₁ x hx y hy, hB₂ x hx y hy, fun v u w ↦ ?_⟩⟩
  let hS3 := fderiv ℝ (fderiv ℝ (fderiv ℝ (laplaceFundamentalSolution n))) (x - y)
  have h1 := ((hS3 v u).le_opNorm w).trans (mul_le_mul_of_nonneg_right
    (((hS3 v).le_opNorm u).trans (mul_le_mul_of_nonneg_right
      ((hS3.le_opNorm v).trans (mul_le_mul_of_nonneg_right (hB₃ x hx y hy) (norm_nonneg v)))
      (norm_nonneg u))) (norm_nonneg w))
  exact h1.trans_eq (by ring)

end CommonHelpers

section DoubleLayerDifferentiability

private lemma hasFDerivAt_fderiv_laplace_sub {n : ℕ} {x y : Rn n} (hne : x - y ≠ 0) :
    HasFDerivAt (fun w ↦ fderiv ℝ (laplaceFundamentalSolution n) (w - y))
      (fderiv ℝ (fderiv ℝ (laplaceFundamentalSolution n)) (x - y)) x :=
  (((analyticOnNhd_fderiv_laplaceFundamentalSolution n (x - y)
    (mem_compl_singleton_iff.mpr hne)).differentiableAt.hasFDerivAt).comp x
    ((hasFDerivAt_id x).sub_const y)).congr_fderiv (ContinuousLinearMap.comp_id _)

private lemma hasFDerivAt_fderiv_fderiv_laplace_sub {n : ℕ} {x y : Rn n} (hne : x - y ≠ 0) :
    HasFDerivAt (fun w ↦ fderiv ℝ (fderiv ℝ (laplaceFundamentalSolution n)) (w - y))
      (fderiv ℝ (fderiv ℝ (fderiv ℝ (laplaceFundamentalSolution n))) (x - y)) x :=
  (((analyticOnNhd_fderiv_laplaceFundamentalSolution n (x - y)
    (mem_compl_singleton_iff.mpr hne)).fderiv.differentiableAt.hasFDerivAt).comp x
    ((hasFDerivAt_id x).sub_const y)).congr_fderiv (ContinuousLinearMap.comp_id _)

private lemma aestronglyMeasurable_fderiv_fderiv_laplace_flip {n : ℕ} {α : ℝ≥0}
    {Ω : Set (Rn n)} (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω) {x : Rn n}
    (hx : x ∉ frontier Ω) :
    AEStronglyMeasurable (fun y ↦ (fderiv ℝ (fderiv ℝ (laplaceFundamentalSolution n))
      (x - y)).flip (c1OutwardNormal (lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim) Ω y))
      (euclideanSurfaceMeasure Ω) := by
  have hS2_c : ContinuousOn (fderiv ℝ (fderiv ℝ (laplaceFundamentalSolution n))) ({0}ᶜ) :=
    fun z hz ↦ (analyticOnNhd_fderiv_laplaceFundamentalSolution n z
      hz).fderiv.continuousAt.continuousWithinAt
  have hsub_c : ContinuousOn (fun y : Rn n ↦ x - y) (frontier Ω) :=
    (continuous_const.sub continuous_id).continuousOn
  have hflip_c : ContinuousOn (fun y ↦ (fderiv ℝ (fderiv ℝ (laplaceFundamentalSolution n))
      (x - y)).flip) (frontier Ω) :=
    (ContinuousLinearMap.flipₗᵢ ℝ (Rn n) (Rn n) ℝ).continuous.comp_continuousOn
      (hS2_c.comp hsub_c fun y hy ↦
        mem_compl_singleton_iff.mpr (sub_ne_zero.mpr fun h ↦ hx (h ▸ hy)))
  rw [TauCeti.PDE.euclideanSurfaceMeasure_def]
  exact (hflip_c.clm_apply (continuousOn_c1OutwardNormal
    (isC1Domain_of_isBoundedCkHolderDomain hΩ))).aestronglyMeasurable
    isClosed_frontier.measurableSet

private lemma norm_flip_apply_le {n : ℕ} (L : Rn n →L[ℝ] Rn n →L[ℝ] ℝ) {u : Rn n} (hu : ‖u‖ = 1)
    {M : ℝ} (hL : ‖L‖ ≤ M) : ‖L.flip u‖ ≤ M :=
  (L.flip.le_opNorm u).trans <| by
    change ‖(ContinuousLinearMap.flipₗᵢ ℝ (Rn n) (Rn n) ℝ) L‖ * ‖u‖ ≤ M
    rwa [LinearIsometryEquiv.norm_map, hu, mul_one]

private lemma integrable_smul_fderiv_fderiv_laplace_flip {n : ℕ} {α : ℝ≥0} {Ω : Set (Rn n)}
    (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω) {x : Rn n} (hx : x ∉ frontier Ω)
    {μ : Rn n → ℝ} {M : ℝ} (hμ_m : AEStronglyMeasurable μ (euclideanSurfaceMeasure Ω))
    (hM : ∀ᵐ y ∂(euclideanSurfaceMeasure Ω), |μ y| ≤ M) :
    Integrable (fun y ↦ μ y • (fderiv ℝ (fderiv ℝ (laplaceFundamentalSolution n))
      (x - y)).flip (c1OutwardNormal (lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim) Ω y))
      (euclideanSurfaceMeasure Ω) := by
  have := isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedCkHolderDomain hΩ
  have hC1 := isC1Domain_of_isBoundedCkHolderDomain hΩ; have hM_nn := nonneg_of_ae_abs_le hΩ hM
  obtain ⟨r, hr, hball⟩ := isOpen_iff.mp isClosed_frontier.isOpen_compl x hx
  obtain ⟨_, M₂, _, _, _, _, hbounds⟩ := exists_bounds_fderiv_laplace_on_ball hΩ hr hball
  refine Integrable.of_bound
    (hμ_m.smul (aestronglyMeasurable_fderiv_fderiv_laplace_flip hΩ hx)) (M * M₂) ?_
  filter_upwards [hM, ae_surface_of_frontier fun y hy ↦ hy] with y hμy hy
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul hμy (norm_flip_apply_le _ (norm_c1OutwardNormal hC1 hy)
    (hbounds x (mem_ball_self (half_pos hr)) y hy).2.1) (norm_nonneg _) hM_nn

/-- Fréchet differentiability of the double-layer potential `w_Ω[μ]` off `frontier Ω` for bounded
measurable boundary densities `μ`. -/
theorem hasFDerivAt_doubleLayerPotential {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ frontier Ω) {μ : EuclideanSpace ℝ (Fin n) → ℝ}
    {M : ℝ} (hμ_m : AEStronglyMeasurable μ (euclideanSurfaceMeasure Ω))
    (hM : ∀ᵐ y ∂(euclideanSurfaceMeasure Ω), |μ y| ≤ M) :
    HasFDerivAt (doubleLayerPotential (by omega : 0 < n) Ω μ)
      (-(∫ y, μ y • (fderiv ℝ (fderiv ℝ (laplaceFundamentalSolution n)) (x - y)).flip
          (c1OutwardNormal (by omega : 0 < n) Ω y) ∂(euclideanSurfaceMeasure Ω))) x := by
  have := isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedCkHolderDomain hΩ
  have hC1 := isC1Domain_of_isBoundedCkHolderDomain hΩ; have hM_nn := nonneg_of_ae_abs_le hΩ hM
  let σ := euclideanSurfaceMeasure Ω; let ν := c1OutwardNormal (by omega : 0 < n) Ω
  let S₁ := fderiv ℝ (laplaceFundamentalSolution n); let S₂ := fderiv ℝ S₁
  obtain ⟨r, hr, hball⟩ := isOpen_iff.mp isClosed_frontier.isOpen_compl x hx
  let δ := r / 2; have hδ : 0 < δ := half_pos hr
  obtain ⟨M₁, M₂, _, hM₁, _, _, hbounds⟩ := exists_bounds_fderiv_laplace_on_ball hΩ hr hball
  let F : Rn n → Rn n → ℝ := fun z y ↦ -(S₁ (z - y) (ν y) * μ y)
  let F' : Rn n → Rn n → (Rn n →L[ℝ] ℝ) := fun z y ↦ -(μ y • (S₂ (z - y)).flip (ν y))
  have hF_int : Integrable (F x) σ := Integrable.of_bound
    (aestronglyMeasurable_fderiv_laplace_nu_mul hn hΩ x hμ_m) (M₁ * M) (by
      filter_upwards [hM, ae_surface_of_frontier fun y hy ↦ hy] with y hμy hy
      rw [Real.norm_eq_abs, abs_neg, abs_mul, ← Real.norm_eq_abs (S₁ (x - y) (ν y))]
      exact mul_le_mul ((ContinuousLinearMap.le_opNorm _ _).trans (by
        rw [norm_c1OutwardNormal hC1 hy, mul_one]; exact (hbounds x (mem_ball_self hδ) y hy).1))
        hμy (abs_nonneg _) hM₁)
  have hF'_bd : ∀ᵐ y ∂σ, ∀ z ∈ ball x δ, ‖F' z y‖ ≤ M * M₂ := by
    filter_upwards [hM, ae_surface_of_frontier fun y hy ↦ hy] with y hμy hy z hz
    rw [show F' z y = -(μ y • (S₂ (z - y)).flip (ν y)) from rfl, norm_neg, norm_smul,
      Real.norm_eq_abs]
    exact mul_le_mul hμy (norm_flip_apply_le _ (norm_c1OutwardNormal hC1 hy)
      (hbounds z hz y hy).2.1) (norm_nonneg _) hM_nn
  have hF_deriv : ∀ᵐ y ∂σ, ∀ z ∈ ball x δ, HasFDerivAt (fun w ↦ F w y) (F' z y) z := by
    filter_upwards [ae_surface_of_frontier fun y hy ↦ hy] with y hy z hz
    have hne := norm_pos_iff.mp
      (lt_of_lt_of_le hδ (dist_ge_half_of_mem_closedBall hball (ball_subset_closedBall hz) hy))
    have h1 : HasFDerivAt (fun w ↦ S₁ (w - y) (ν y)) ((S₂ (z - y)).flip (ν y)) z :=
      ((ContinuousLinearMap.apply ℝ ℝ (ν y)).hasFDerivAt.comp z
        (hasFDerivAt_fderiv_laplace_sub hne)).congr_fderiv (by ext v; rfl)
    exact ((h1.mul_const (μ y)).neg).congr_fderiv (by ext v; simp [F', smul_eq_mul])
  have hmain := hasFDerivAt_integral_of_dominated_of_fderiv_le (ball_mem_nhds x hδ)
    (Eventually.of_forall fun z ↦ aestronglyMeasurable_fderiv_laplace_nu_mul hn hΩ z hμ_m)
    hF_int (hμ_m.smul (aestronglyMeasurable_fderiv_fderiv_laplace_flip hΩ hx)).neg
    hF'_bd (integrable_const (M * M₂)) hF_deriv
  rw [show doubleLayerPotential (by omega : 0 < n) Ω μ = fun z ↦ ∫ y, F z y ∂σ from
      funext fun z ↦ by rw [doubleLayerPotential_def, ← integral_neg],
    ← show ∫ y, F' x y ∂σ = -(∫ y, μ y • (S₂ (x - y)).flip (ν y) ∂σ) from by
      change ∫ y, -(μ y • (S₂ (x - y)).flip (ν y)) ∂σ = _; rw [integral_neg]]
  exact hmain

/-- Directional evaluation of `fderiv ℝ (doubleLayerPotential hn₀ Ω μ) x v` away from
`frontier Ω`. -/
theorem fderiv_doubleLayerPotential_apply {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ frontier Ω) (v : EuclideanSpace ℝ (Fin n))
    {μ : EuclideanSpace ℝ (Fin n) → ℝ} {M : ℝ}
    (hμ_m : AEStronglyMeasurable μ (euclideanSurfaceMeasure Ω))
    (hM : ∀ᵐ y ∂(euclideanSurfaceMeasure Ω), |μ y| ≤ M) :
    fderiv ℝ (doubleLayerPotential (by omega : 0 < n) Ω μ) x v =
      -∫ y, fderiv ℝ (fderiv ℝ (laplaceFundamentalSolution n)) (x - y) v
          (c1OutwardNormal (by omega : 0 < n) Ω y) * μ y ∂(euclideanSurfaceMeasure Ω) := by
  rw [(hasFDerivAt_doubleLayerPotential hn hΩ hx hμ_m hM).fderiv, neg_apply,
    ContinuousLinearMap.integral_apply (integrable_smul_fderiv_fderiv_laplace_flip hΩ hx hμ_m hM) v]
  congr 1; exact integral_congr_ae (Eventually.of_forall fun y ↦ by
    simp [smul_eq_mul, ContinuousLinearMap.flip_apply, mul_comm])

/-- Differentiability of the double-layer potential `w_Ω[μ]` off `frontier Ω` for Hölder
continuous boundary densities `μ`. -/
theorem differentiableAt_doubleLayerPotential {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    (μ : HolderSpace α (frontier Ω) ℝ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ frontier Ω) :
    DifferentiableAt ℝ (doubleLayerPotential (by omega : 0 < n) Ω
      (extFrontierFun Ω fun w ↦ μ w)) x :=
  let ⟨hμ_m, hμ_bd⟩ := ae_extFrontier_bd μ
  (hasFDerivAt_doubleLayerPotential hn hΩ hx hμ_m hμ_bd).differentiableAt

private lemma contDiff_radialCutoff_mul_fderiv_laplace {n : ℕ} (x w₀ : Rn n) {r : ℝ}
    (hr : 0 < r) :
    ContDiff ℝ 2 (fun y : Rn n ↦ Real.smoothTransition (4 / r * ‖y - x‖ - 1) *
      fderiv ℝ (laplaceFundamentalSolution n) (x - y) w₀) := by
  rw [contDiff_iff_contDiffAt]; intro y; by_cases hy : ‖y - x‖ < r / 4
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      (eventually_of_mem (isOpen_ball.mem_nhds (by rwa [mem_ball, dist_eq_norm])) fun z hz ↦ ?_)
    rw [mem_ball, dist_eq_norm] at hz
    simp [Real.smoothTransition.zero_of_nonpos (show 4 / r * ‖z - x‖ - 1 ≤ 0 by
      rw [sub_nonpos, div_mul_eq_mul_div, div_le_one hr]; linarith)]
  · push Not at hy
    have hyx : y ≠ x := fun h ↦ by
      rw [h, sub_self, norm_zero] at hy; linarith [show 0 < r / 4 by positivity]
    exact (((Real.smoothTransition.contDiff (n := 2)).contDiffAt).comp y
      ((contDiffAt_const.mul ((contDiffAt_norm ℝ (sub_ne_zero.mpr hyx)).comp y
        (contDiff_id.sub contDiff_const).contDiffAt)).sub contDiffAt_const)).mul
      ((ContinuousLinearMap.apply ℝ ℝ w₀).contDiff.contDiffAt.comp _
        (((analyticOnNhd_fderiv_laplaceFundamentalSolution n (x - y)
          (mem_compl_singleton_iff.mpr (sub_ne_zero.mpr hyx.symm))).contDiffAt).comp y
          (contDiff_const.sub contDiff_id).contDiffAt))

/-- **Maue Gradient Identity for the Double-Layer Potential**: for `n ≥ 3`,
`μ : BoundaryC1Holder α Ω`, `x ∉ frontier Ω`, and `v : ℝⁿ`,
`Dw_Ω[μ](x) v = ∑ i, Dv_Ω[M_{v, e_i} μ](x) e_i`. -/
theorem fderiv_doubleLayerPotential_eq_sum_singleLayer {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    (μ : BoundaryC1Holder α Ω) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ frontier Ω)
    (v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (doubleLayerPotential (by omega : 0 < n) Ω
        (extFrontierFun Ω fun w ↦ μ w)) x v =
      ∑ i : Fin n, fderiv ℝ (singleLayerPotential Ω
        (extFrontierFun Ω fun w ↦
          tangentialCurlDerivCLM hΩ v (EuclideanSpace.single i 1) μ w))
        x (EuclideanSpace.single i 1) := by
  have := isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedCkHolderDomain hΩ
  let σ := euclideanSurfaceMeasure Ω; let ν := c1OutwardNormal (by omega : 0 < n) Ω
  let S := laplaceFundamentalSolution n; let S₁ := fderiv ℝ S; let S₂ := fderiv ℝ S₁
  let e : Fin n → Rn n := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  let μ_ext := extFrontierFun Ω fun w ↦ μ w; obtain ⟨hμ_m, hμ_bd⟩ := ae_extFrontier_bd μ.valHolder
  have hdl_eq := fderiv_doubleLayerPotential_apply hn hΩ hx v hμ_m hμ_bd
  obtain ⟨r, hr, hball⟩ := isOpen_iff.mp isClosed_frontier.isOpen_compl x hx
  let g : Fin n → Rn n → ℝ := fun i y ↦
    Real.smoothTransition (4 / r * ‖y - x‖ - 1) * S₁ (x - y) (e i)
  let ψ : Fin n → BoundaryC1Holder α Ω := fun i ↦
    boundaryC1HolderOfContDiffTwo hΩ (contDiff_radialCutoff_mul_fderiv_laplace x (e i) hr)
  have hdist_r : ∀ y : frontier Ω, r ≤ ‖y.val - x‖ :=
    fun y ↦ not_lt.mp fun h ↦ hball (by rwa [mem_ball, dist_eq_norm]) y.property
  have hst_one : ∀ {z : Rn n}, r / 2 < ‖z - x‖ → Real.smoothTransition (4 / r * ‖z - x‖ - 1) = 1 :=
    fun {z} hz ↦ Real.smoothTransition.one_of_one_le (by
      rw [le_sub_iff_add_le]; norm_num; rw [div_mul_eq_mul_div, le_div_iff₀ hr]; linarith)
  have hψ_eq : ∀ i (y : frontier Ω), ψ i y = S₁ (x - y.val) (e i) := fun i y ↦ by
    rw [boundaryC1HolderOfContDiffTwo_apply]; dsimp only [S₁]
    rw [hst_one (by linarith [hdist_r y]), one_mul]
  have hgrad_ψ : ∀ i (y : frontier Ω) (u : Rn n),
      ⟪gradient (g i) y.val, u⟫_ℝ = -(S₂ (x - y.val) u (e i)) := fun i y u ↦ by
    have hxy_ne : x - y.val ≠ 0 := sub_ne_zero.mpr fun h ↦ by
      have := hdist_r y; subst h; simp at this; linarith
    have hev : g i =ᶠ[𝓝 y.val] fun z ↦ S₁ (x - z) (e i) := eventually_of_mem
      ((isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).mem_nhds
        (by change r / 2 < ‖y.val - x‖; linarith [hdist_r y])) fun z hz ↦ by
        dsimp only [g]; rw [hst_one (show r / 2 < ‖z - x‖ from hz), one_mul]
    have hS1_fd : HasFDerivAt (fun z ↦ S₁ (x - z)) (-(S₂ (x - y.val))) y.val :=
      (((analyticOnNhd_fderiv_laplaceFundamentalSolution n (x - y.val)
        (mem_compl_singleton_iff.mpr hxy_ne)).differentiableAt.hasFDerivAt).comp y.val
        ((hasFDerivAt_const x y.val).sub (hasFDerivAt_id y.val))).congr_fderiv
        (by ext w; simp [S₁, S₂, S])
    have hg_fd : HasFDerivAt (fun z ↦ S₁ (x - z) (e i)) (-((S₂ (x - y.val)).flip (e i))) y.val :=
      ((ContinuousLinearMap.apply ℝ ℝ (e i)).hasFDerivAt.comp y.val hS1_fd).congr_fderiv
        (by ext w; simp [ContinuousLinearMap.flip_apply])
    rw [inner_gradient_left, hev.fderiv_eq, hg_fd.fderiv, neg_apply, ContinuousLinearMap.flip_apply]
  have hsum_sl : ∀ i : Fin n, fderiv ℝ (singleLayerPotential Ω
      (extFrontierFun Ω fun w ↦ tangentialCurlDerivCLM hΩ v (e i) μ w)) x (e i) =
      -(∫ y, extFrontierFun Ω (tangentialCurlDerivCLM hΩ v (e i) (ψ i)) y * μ_ext y ∂σ) := by
    intro i; obtain ⟨hm_i, hbd_i⟩ := ae_extFrontier_bd (tangentialCurlDerivCLM hΩ v (e i) μ)
    rw [fderiv_singleLayerPotential_apply hn hΩ hx (e i) hm_i hbd_i]
    have heq_int : (fun y ↦ S₁ (x - y) (e i) *
        extFrontierFun Ω (fun w ↦ tangentialCurlDerivCLM hΩ v (e i) μ w) y) =ᵐ[σ]
        fun y ↦ extFrontierFun Ω (ψ i) y *
          extFrontierFun Ω (tangentialCurlDerivCLM hΩ v (e i) μ) y :=
      ae_surface_of_frontier fun y hy ↦ by
        dsimp only; rw [extFrontierFun_of_mem _ hy, extFrontierFun_of_mem _ hy, hψ_eq i ⟨y, hy⟩]
    rw [integral_congr_ae heq_int, integral_mul_tangentialCurlDeriv_eq_neg hΩ v (e i) (ψ i) μ]
  have hsum_maue : ∀ y ∈ frontier Ω,
      (∑ i : Fin n, extFrontierFun Ω (tangentialCurlDerivCLM hΩ v (e i) (ψ i)) y * μ_ext y) =
      S₂ (x - y) v (ν y) * μ_ext y := fun y hy ↦ by
    have hxy_ne : x - y ≠ 0 := sub_ne_zero.mpr (fun h ↦ hx (h ▸ hy))
    have hS_symm := ((analyticOnNhd_laplaceFundamentalSolution n (x - y)
      (mem_compl_singleton_iff.mpr hxy_ne)).contDiffAt (n := (2 : ℕ∞ω))).isSymmSndFDerivAt
      (by simp)
    have hS1_diff := (analyticOnNhd_fderiv_laplaceFundamentalSolution n (x - y)
      (mem_compl_singleton_iff.mpr hxy_ne)).differentiableAt
    let b := EuclideanSpace.basisFun (Fin n) ℝ
    have hb_eq : ∀ i : Fin n, b i = e i := fun i ↦ EuclideanSpace.basisFun_apply (Fin n) ℝ i
    have hlap0 : ∑ i : Fin n, S₂ (x - y) (e i) (e i) = 0 := by
      have hlap := TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hS1_diff
      rw [(harmonicAt_laplaceFundamentalSolution n hxy_ne).2.eq_of_nhds, Pi.zero_apply] at hlap
      refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hlap.symm
      have hfd := ((ContinuousLinearMap.apply ℝ ℝ (b i)).hasFDerivAt.comp (x - y)
        hS1_diff.hasFDerivAt).fderiv
      have hfd' := congrArg (fun L : Rn n →L[ℝ] ℝ ↦ L (b i)) hfd.symm
      rw [← hb_eq i]; exact hfd'
    have hterm : ∀ i : Fin n, extFrontierFun Ω (tangentialCurlDerivCLM hΩ v (e i) (ψ i)) y =
        -⟪ν y, v⟫_ℝ * S₂ (x - y) (e i) (e i) + ⟪ν y, e i⟫_ℝ * S₂ (x - y) (e i) v := fun i ↦ by
      rw [extFrontierFun_of_mem _ hy, tangentialCurlDerivCLM_apply]; dsimp only [ψ]
      rw [tangGradHolder_boundaryC1HolderOfContDiffTwo]; simp only [inner_sub_left,
        real_inner_smul_left]
      rw [hgrad_ψ i ⟨y, hy⟩ (e i), hgrad_ψ i ⟨y, hy⟩ v, hS_symm.eq v (e i)]; dsimp only [ν]; ring
    have hsum_vec : (∑ i : Fin n, ⟪ν y, b i⟫_ℝ * S₂ (x - y) (b i) v) = S₂ (x - y) (ν y) v := by
      calc ∑ i : Fin n, ⟪ν y, b i⟫_ℝ * S₂ (x - y) (b i) v
          = (S₂ (x - y) (∑ i : Fin n, ⟪ν y, b i⟫_ℝ • b i)) v := by
              simp [map_sum, map_smul, smul_eq_mul]
        _ = S₂ (x - y) (ν y) v := by
            rw [show (∑ i : Fin n, ⟪ν y, b i⟫_ℝ • b i) = ∑ i : Fin n, ⟪b i, ν y⟫_ℝ • b i from
              Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm (b i) (ν y)], b.sum_repr']
    rw [← Finset.sum_mul]; simp_rw [hterm]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hlap0, mul_zero, zero_add,
      Finset.sum_congr rfl (fun i _ ↦ by rw [← hb_eq i]), hsum_vec, hS_symm.eq (ν y) v]
  have hint_term : ∀ i : Fin n, Integrable
      (fun y ↦ extFrontierFun Ω (tangentialCurlDerivCLM hΩ v (e i) (ψ i)) y * μ_ext y) σ :=
    fun i ↦ let ⟨hm, hbd⟩ := ae_extFrontier_bd (tangentialCurlDerivCLM hΩ v (e i) (ψ i))
    Integrable.of_bound (hm.mul hμ_m) (‖tangentialCurlDerivCLM hΩ v (e i) (ψ i)‖ * ‖μ.valHolder‖)
      (hbd.mp <| hμ_bd.mono fun y hμy hψy ↦ by
        rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul hψy hμy (abs_nonneg _) (norm_nonneg _))
  simp_rw [show ∀ i : Fin n, EuclideanSpace.single i (1 : ℝ) = e i from fun _ ↦ rfl, hsum_sl]
  rw [Finset.sum_neg_distrib, ← integral_finsetSum _ fun i _ ↦ hint_term i]
  change (fderiv ℝ (doubleLayerPotential (by omega : 0 < n) Ω μ_ext) x) v = _
  rw [show μ_ext = extFrontierFun Ω fun w ↦ μ.valHolder w from rfl, hdl_eq]; congr 1
  exact integral_congr_ae (ae_surface_of_frontier fun y hy ↦ (hsum_maue y hy).symm)

end DoubleLayerDifferentiability

section DoubleLayerHarmonicity

private lemma continuousOn_clm_comp {X E F G : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {s : Set X} {A : X → F →L[ℝ] G} {B : X → E →L[ℝ] F}
    (hA : ContinuousOn A s) (hB : ContinuousOn B s) : ContinuousOn (fun x ↦ (A x).comp (B x)) s :=
  (ContinuousLinearMap.compL ℝ E F G).continuous₂.comp_continuousOn (hA.prodMk hB)

private lemma harmonicOnNhd_integral_mul_of_dominated_c2 {n : ℕ} {α : ℝ≥0} {Ω : Set (Rn n)}
    (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω) {U : Set (Rn n)} (hU : IsOpen U)
    {G : Rn n → Rn n → ℝ} {G' : Rn n → Rn n → (Rn n →L[ℝ] ℝ)}
    {G'' : Rn n → Rn n → (Rn n →L[ℝ] Rn n →L[ℝ] ℝ)}
    (hG_c : ∀ x ∈ U, ContinuousOn (G x) (frontier Ω))
    (hG'_c : ∀ x ∈ U, ContinuousOn (G' x) (frontier Ω))
    (hG''_c : ∀ x ∈ U, ContinuousOn (G'' x) (frontier Ω))
    (hG_fd : ∀ y ∈ frontier Ω, ∀ x ∈ U, HasFDerivAt (fun w ↦ G w y) (G' x y) x)
    (hG'_fd : ∀ y ∈ frontier Ω, ∀ x ∈ U, HasFDerivAt (fun w ↦ G' w y) (G'' x y) x)
    (hG''_cx : ∀ y ∈ frontier Ω, ContinuousOn (fun w ↦ G'' w y) U)
    {B₀ B₁ B₂ : ℝ} (hB₀ : 0 ≤ B₀)
    (hbd : ∀ y ∈ frontier Ω, ∀ x ∈ U, |G x y| ≤ B₀ ∧ ‖G' x y‖ ≤ B₁ ∧ ‖G'' x y‖ ≤ B₂)
    (hlap : ∀ y ∈ frontier Ω, ∀ x ∈ U, Δ (fun w ↦ G w y) x = 0)
    {μ : Rn n → ℝ} {M : ℝ} (hμ_m : AEStronglyMeasurable μ (euclideanSurfaceMeasure Ω))
    (hμ_bd : ∀ᵐ y ∂(euclideanSurfaceMeasure Ω), |μ y| ≤ M) :
    HarmonicOnNhd (fun x ↦ ∫ y, G x y * μ y ∂(euclideanSurfaceMeasure Ω)) U := by
  let : NormedAddCommGroup (Rn n →L[ℝ] ℝ) := inferInstance
  let : NormedSpace ℝ (Rn n →L[ℝ] ℝ) := inferInstance
  let : NormedAddCommGroup (Rn n →L[ℝ] Rn n →L[ℝ] ℝ) := inferInstance
  let : NormedSpace ℝ (Rn n →L[ℝ] Rn n →L[ℝ] ℝ) := inferInstance
  let : NormSMulClass ℝ (Rn n →L[ℝ] Rn n →L[ℝ] ℝ) := inferInstance
  let : ContinuousENorm (Rn n →L[ℝ] Rn n →L[ℝ] ℝ) := inferInstance
  let σ := euclideanSurfaceMeasure Ω; have hM_nn := nonneg_of_ae_abs_le hΩ hμ_bd
  have := isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedCkHolderDomain hΩ
  have haesm : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Rn n → E},
      ContinuousOn f (frontier Ω) → AEStronglyMeasurable f σ := fun hfc ↦ by
    dsimp only [σ]
    rw [← Measure.restrict_eq_self_of_ae_mem (ae_surface_of_frontier (Ω := Ω) fun _ h ↦ h)]
    exact hfc.aestronglyMeasurable isClosed_frontier.measurableSet
  have hF_bd : ∀ᵐ y ∂σ, ∀ x ∈ U,
      |G x y * μ y| ≤ B₀ * M ∧ ‖μ y • G' x y‖ ≤ M * B₁ ∧ ‖μ y • G'' x y‖ ≤ M * B₂ := by
    filter_upwards [hμ_bd, ae_surface_of_frontier fun y hy ↦ hy] with y hμy hy x hx
    have hb := hbd y hy x hx; have hnμ : ‖μ y‖ ≤ M := by simpa [Real.norm_eq_abs] using hμy
    exact ⟨(abs_mul _ _).trans_le (mul_le_mul hb.1 hμy (abs_nonneg _) hB₀),
      (norm_smul _ _).trans_le (mul_le_mul hnμ hb.2.1 (norm_nonneg _) hM_nn),
      (norm_smul _ _).trans_le (mul_le_mul hnμ hb.2.2 (norm_nonneg _) hM_nn)⟩
  let u := fun x ↦ ∫ y, G x y * μ y ∂σ
  let u' := fun x ↦ ∫ y, μ y • G' x y ∂σ; let u'' := fun x ↦ ∫ y, μ y • G'' x y ∂σ
  have hu_fd : ∀ x ∈ U, HasFDerivAt u (u' x) x := fun x hx ↦
    hasFDerivAt_integral_of_dominated_of_fderiv_le (hU.mem_nhds hx)
      (eventually_of_mem (hU.mem_nhds hx) fun z hz ↦ (haesm (hG_c z hz)).mul hμ_m)
      (Integrable.of_bound ((haesm (hG_c x hx)).mul hμ_m) (B₀ * M)
        (hF_bd.mono fun y h ↦ (h x hx).1))
      (hμ_m.smul (haesm (hG'_c x hx))) (hF_bd.mono fun y h z hz ↦ (h z hz).2.1)
      (integrable_const (M * B₁)) (ae_surface_of_frontier fun y hy w hw ↦
        ((hG_fd y hy w hw).mul_const (μ y)).congr_fderiv (by ext v; simp [smul_eq_mul]))
  have hu'_fd : ∀ x ∈ U, HasFDerivAt u' (u'' x) x := fun x hx ↦
    hasFDerivAt_integral_of_dominated_of_fderiv_le (hU.mem_nhds hx)
      (eventually_of_mem (hU.mem_nhds hx) fun z hz ↦ hμ_m.smul (haesm (hG'_c z hz)))
      (Integrable.of_bound (hμ_m.smul (haesm (hG'_c x hx))) (M * B₁)
        (hF_bd.mono fun y h ↦ (h x hx).2.1))
      (hμ_m.smul (haesm (hG''_c x hx))) (hF_bd.mono fun y h z hz ↦ (h z hz).2.2)
      (integrable_const (M * B₂)) (ae_surface_of_frontier fun y hy w hw ↦
        (hG'_fd y hy w hw).const_smul (μ y))
  have hu''_c : ContinuousOn u'' U := continuousOn_of_dominated
    (fun z hz ↦ hμ_m.smul (haesm (hG''_c z hz))) (fun z hz ↦ hF_bd.mono fun y h ↦ (h z hz).2.2)
    (integrable_const (M * B₂))
    ((ae_surface_of_frontier fun y hy ↦ hy).mono fun y hy ↦ (hG''_cx y hy).const_smul (μ y))
  refine fun x hx ↦ ⟨contDiffAt_succ_iff_hasFDerivAt.mpr ⟨u', ⟨U, hU.mem_nhds hx, hu_fd⟩,
    contDiffAt_succ_iff_hasFDerivAt.mpr ⟨u'', ⟨U, hU.mem_nhds hx, hu'_fd⟩,
      contDiffAt_zero.mpr ⟨U, hU.mem_nhds hx, hu''_c⟩⟩⟩, ?_⟩
  filter_upwards [hU.mem_nhds hx] with z hz
  have hev : fderiv ℝ u =ᶠ[𝓝 z] u' :=
    Eventually.mono (hU.mem_nhds hz) fun w hw ↦ (hu_fd w hw).fderiv
  have hint_z : Integrable (fun y ↦ μ y • G'' z y) σ := Integrable.of_bound
    (hμ_m.smul (haesm (hG''_c z hz))) (M * B₂) (hF_bd.mono fun y h ↦ (h z hz).2.2)
  rw [TauCeti.laplacian_eq_traceL, hev.fderiv_eq, (hu'_fd z hz).fderiv, Pi.zero_apply,
    show u'' z = ∫ y, μ y • G'' z y ∂σ from rfl, ContinuousLinearMap.traceL_apply]
  have hint_i1 : ∀ i, Integrable (fun y ↦ (μ y • G'' z y) (stdOrthonormalBasis ℝ (Rn n) i)) σ :=
    fun i ↦ (ContinuousLinearMap.apply ℝ (Rn n →L[ℝ] ℝ)
      (stdOrthonormalBasis ℝ (Rn n) i)).integrable_comp hint_z
  have heval : ∀ i,
      ((∫ y, μ y • G'' z y ∂σ) (stdOrthonormalBasis ℝ (Rn n) i))
        (stdOrthonormalBasis ℝ (Rn n) i) =
      ∫ y, ((μ y • G'' z y) (stdOrthonormalBasis ℝ (Rn n) i))
        (stdOrthonormalBasis ℝ (Rn n) i) ∂σ := fun i ↦ by
    rw [ContinuousLinearMap.integral_apply hint_z (stdOrthonormalBasis ℝ (Rn n) i),
      ContinuousLinearMap.integral_apply (hint_i1 i) (stdOrthonormalBasis ℝ (Rn n) i)]
  have hint_i : ∀ i, Integrable (fun y ↦ ((μ y • G'' z y) (stdOrthonormalBasis ℝ (Rn n) i))
      (stdOrthonormalBasis ℝ (Rn n) i)) σ := fun i ↦
    (ContinuousLinearMap.apply ℝ ℝ (stdOrthonormalBasis ℝ (Rn n) i)).integrable_comp (hint_i1 i)
  simp_rw [heval]
  rw [← integral_finsetSum Finset.univ fun i _ ↦ hint_i i]
  refine integral_eq_zero_of_ae ((ae_surface_of_frontier fun _ h ↦ h).mono fun y hy ↦ ?_)
  have hevG : fderiv ℝ (fun w ↦ G w y) =ᶠ[𝓝 z] fun w ↦ G' w y :=
    Eventually.mono (hU.mem_nhds hz) fun w hw ↦ (hG_fd y hy w hw).fderiv
  dsimp only; simp_rw [← ContinuousLinearMap.traceL_apply]
  rw [map_smul, show TauCeti.traceL (G'' z y) = 0 from by
    rw [← (hG'_fd y hy z hz).fderiv, ← hevG.fderiv_eq, ← TauCeti.laplacian_eq_traceL,
      hlap y hy z hz], smul_zero, Pi.zero_apply]

private lemma harmonicAt_fderiv_laplace_sub {n : ℕ} {x z : Rn n} (hxz : x ≠ z) (w : Rn n) :
    HarmonicAt (fun y ↦ fderiv ℝ (laplaceFundamentalSolution n) (y - z) w) x := by
  let S := laplaceFundamentalSolution n; have hne : x - z ≠ 0 := sub_ne_zero.mpr hxz
  have hcd0 : ContDiffAt ℝ 3 S (x - z) := (analyticOnNhd_laplaceFundamentalSolution n (x - z)
    (mem_compl_singleton_iff.mpr hne)).contDiffAt
  have hshift : HarmonicAt (fun y ↦ fderiv ℝ S y w) (x - z) := by
    refine ⟨((hcd0.fderiv_right (m := 2) (by norm_num)).continuousLinearMap_comp
      (ContinuousLinearMap.apply ℝ ℝ w)).of_le (by norm_num), ?_⟩
    filter_upwards [hcd0.eventually (by norm_num),
      (harmonicAt_laplaceFundamentalSolution n hne).eventually] with y hy_cd hy_harm
    have hclm := (hy_cd.fderiv_right (m := 2) (by norm_num)).laplacian_CLM_comp_left
      (l := ContinuousLinearMap.apply ℝ ℝ w)
    change Δ (fun u ↦ fderiv ℝ S u w) y = Δ (fderiv ℝ S) y w at hclm
    rw [hclm, hy_cd.laplacian_fderiv, hy_harm.2.fderiv_eq, fderiv_zero]; simp
  simpa [sub_eq_add_neg] using (TauCeti.harmonicAt_comp_add_right_iff
    (f := fun y ↦ fderiv ℝ S y w) (x := x) (a := -z)).mpr (by simpa [sub_eq_add_neg] using hshift)

private lemma harmonicOnNhd_doubleLayer_ball {n : ℕ} {α : ℝ≥0} {Ω : Set (Rn n)}
    (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω) {x₀ : Rn n} {r : ℝ} (hr : 0 < r)
    (hball : ball x₀ r ⊆ (frontier Ω)ᶜ) {μ : Rn n → ℝ} {M : ℝ}
    (hμ_m : AEStronglyMeasurable μ (euclideanSurfaceMeasure Ω))
    (hμ_bd : ∀ᵐ y ∂(euclideanSurfaceMeasure Ω), |μ y| ≤ M) :
    HarmonicOnNhd (fun x ↦ ∫ y, fderiv ℝ (laplaceFundamentalSolution n) (x - y)
      (c1OutwardNormal (lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim) Ω y) * μ y
      ∂(euclideanSurfaceMeasure Ω)) (ball x₀ (r / 2)) := by
  let : NormedAddCommGroup (Rn n →L[ℝ] ℝ) := inferInstance
  let : NormedSpace ℝ (Rn n →L[ℝ] ℝ) := inferInstance
  let : NormedAddCommGroup (Rn n →L[ℝ] Rn n →L[ℝ] ℝ) := inferInstance
  let : NormedSpace ℝ (Rn n →L[ℝ] Rn n →L[ℝ] ℝ) := inferInstance
  let : NormedAddCommGroup (Rn n →L[ℝ] Rn n →L[ℝ] Rn n →L[ℝ] ℝ) := inferInstance
  let : NormedSpace ℝ (Rn n →L[ℝ] Rn n →L[ℝ] Rn n →L[ℝ] ℝ) := inferInstance
  let : NormedAddCommGroup ((Rn n →L[ℝ] Rn n →L[ℝ] ℝ) →L[ℝ] (Rn n →L[ℝ] ℝ)) := inferInstance
  let : NormedSpace ℝ ((Rn n →L[ℝ] Rn n →L[ℝ] ℝ) →L[ℝ] (Rn n →L[ℝ] ℝ)) := inferInstance
  have hC1 := isC1Domain_of_isBoundedCkHolderDomain hΩ
  let ν := c1OutwardNormal (lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim) Ω
  let S₁ := fderiv ℝ (laplaceFundamentalSolution n); let S₂ := fderiv ℝ S₁; let S₃ := fderiv ℝ S₂
  obtain ⟨M₁, M₂, M₃, hM₁, _, hM₃, hbounds⟩ := exists_bounds_fderiv_laplace_on_ball hΩ hr hball
  let compL₁ := ContinuousLinearMap.compL ℝ (Rn n) (Rn n →L[ℝ] ℝ) ℝ
  let Φ : Rn n → (Rn n →L[ℝ] Rn n →L[ℝ] ℝ) →L[ℝ] (Rn n →L[ℝ] ℝ) :=
    fun y ↦ compL₁ (ContinuousLinearMap.apply ℝ ℝ (ν y))
  have hΦ_norm : ∀ y ∈ frontier Ω, ‖Φ y‖ ≤ 1 := fun y hy ↦ ContinuousLinearMap.opNorm_le_bound _
    zero_le_one fun L ↦ ContinuousLinearMap.opNorm_le_bound _
      (norm_nonneg L |>.trans_eq (one_mul _).symm) fun v ↦ ((L v).le_opNorm (ν y)).trans (by
        rw [norm_c1OutwardNormal hC1 hy, mul_one]; exact (L.le_opNorm v).trans_eq (by ring))
  have han := analyticOnNhd_fderiv_laplaceFundamentalSolution n
  have hS1_c : ContinuousOn S₁ ({0}ᶜ) := han.continuousOn
  have hS2_c : ContinuousOn S₂ ({0}ᶜ) :=
    fun z hz ↦ (han z hz).fderiv.continuousAt.continuousWithinAt
  have hS3_c : ContinuousOn S₃ ({0}ᶜ) :=
    fun z hz ↦ (han z hz).fderiv.fderiv.continuousAt.continuousWithinAt
  have hne : ∀ x ∈ ball x₀ (r / 2), ∀ y ∈ frontier Ω, x - y ≠ 0 := fun x hx y hy ↦
    norm_pos_iff.mp (lt_of_lt_of_le (half_pos hr)
      (dist_ge_half_of_mem_closedBall hball (ball_subset_closedBall hx) hy))
  have hν_c : ContinuousOn ν (frontier Ω) := continuousOn_c1OutwardNormal hC1
  have hΦ_c := compL₁.continuous.comp_continuousOn
    ((ContinuousLinearMap.apply ℝ ℝ).continuous.comp_continuousOn hν_c)
  exact harmonicOnNhd_integral_mul_of_dominated_c2 hΩ isOpen_ball
    (G := fun x y ↦ S₁ (x - y) (ν y))
    (G' := fun x y ↦ (ContinuousLinearMap.apply ℝ ℝ (ν y)).comp (S₂ (x - y)))
    (G'' := fun x y ↦ (Φ y).comp (S₃ (x - y)))
    (fun x hx ↦ (hS1_c.comp (continuous_const.sub continuous_id).continuousOn fun y hy ↦
      mem_compl_singleton_iff.mpr (hne x hx y hy)).clm_apply hν_c)
    (fun x hx ↦ continuousOn_clm_comp ((ContinuousLinearMap.apply ℝ
      ℝ).continuous.comp_continuousOn hν_c) (hS2_c.comp (continuous_const.sub
      continuous_id).continuousOn fun y hy ↦ mem_compl_singleton_iff.mpr (hne x hx y hy)))
    (fun x hx ↦ continuousOn_clm_comp hΦ_c (hS3_c.comp (continuous_const.sub
      continuous_id).continuousOn fun y hy ↦ mem_compl_singleton_iff.mpr (hne x hx y hy)))
    (fun y _ x hx ↦ (ContinuousLinearMap.apply ℝ ℝ (ν y)).hasFDerivAt.comp x
      (hasFDerivAt_fderiv_laplace_sub (hne x hx y ‹_›)))
    (fun y _ x hx ↦ ((Φ y).hasFDerivAt.comp x (hasFDerivAt_fderiv_fderiv_laplace_sub
      (hne x hx y ‹_›))).congr_of_eventuallyEq (Eventually.of_forall fun w ↦ rfl))
    (fun y hy ↦ ((ContinuousLinearMap.compL ℝ (Rn n) (Rn n →L[ℝ] Rn n →L[ℝ] ℝ) (Rn n →L[ℝ] ℝ)
      (Φ y)).continuous.comp_continuousOn (hS3_c.comp (continuous_id.sub
        continuous_const).continuousOn fun x hx ↦ mem_compl_singleton_iff.mpr (hne x hx y hy))))
    hM₁ (fun y hy x hx ↦ let hb := hbounds x hx y hy; ⟨(Real.norm_eq_abs _).symm.trans_le
        ((ContinuousLinearMap.le_opNorm _ _).trans (by
          rw [norm_c1OutwardNormal hC1 hy, mul_one]; exact hb.1)),
      ((Φ y).le_opNorm (S₂ (x - y))).trans
        (mul_le_of_le_one_left (norm_nonneg _) (hΦ_norm y hy) |>.trans hb.2.1),
      ContinuousLinearMap.opNorm_le_bound _ hM₃ fun v ↦
        ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ by
          have hν_y : ‖ν y‖ = 1 := norm_c1OutwardNormal hC1 hy
          change ‖((S₃ (x - y) v) u) (ν y)‖ ≤ M₃ * ‖v‖ * ‖u‖
          simpa only [hν_y, mul_one] using hb.2.2 v u (ν y)⟩)
    (fun y hy x hx ↦ by simpa using
      (harmonicAt_fderiv_laplace_sub (sub_ne_zero.mp (hne x hx y hy)) (ν y)).2.eq_of_nhds)
    hμ_m hμ_bd

/-- Harmonicity of the double-layer potential `w_Ω[μ]` off `∂Ω` (`n ≥ 3`). -/
theorem harmonicOnNhd_doubleLayerPotential {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    (μ : HolderSpace α (frontier Ω) ℝ) :
    HarmonicOnNhd (doubleLayerPotential (by omega : 0 < n) Ω (extFrontierFun Ω fun w ↦ μ w))
      (frontier Ω)ᶜ := by
  obtain ⟨hμ_m, hμ_bd⟩ := ae_extFrontier_bd μ
  intro x₀ hx₀; obtain ⟨r, hr, hball⟩ := isOpen_iff.mp isClosed_frontier.isOpen_compl x₀ hx₀
  have hh := (harmonicOnNhd_doubleLayer_ball hΩ hr hball hμ_m hμ_bd x₀
    (mem_ball_self (half_pos hr))).neg
  rwa [show (-fun x ↦ ∫ y, fderiv ℝ (laplaceFundamentalSolution n) (x - y)
      (c1OutwardNormal (lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim) Ω y) *
      extFrontierFun Ω (fun w ↦ μ w) y ∂(euclideanSurfaceMeasure Ω)) =
      doubleLayerPotential (by omega : 0 < n) Ω (extFrontierFun Ω fun w ↦ μ w) from
    funext fun x ↦ (doubleLayerPotential_def _ _ _ _).symm] at hh

end DoubleLayerHarmonicity

section DoubleLayerHarmonicAtInfinity

private def kelvinQ {n : ℕ} (y z : Rn n) : ℝ := 1 - 2 * ⟪y, z⟫_ℝ + ‖y‖ ^ 2 * ‖z‖ ^ 2

private def kelvinV (n : ℕ) (p : Rn n × Rn n) : Rn n :=
  -(kernelConst n * kelvinQ p.1 p.2 ^ (-(n : ℝ) / 2)) • (p.1 - ‖p.1‖ ^ 2 • p.2)

private lemma rpow_mul_neg_fderiv_laplace_inv_sq_smul_sub {n : ℕ} (hn : 3 ≤ n)
    {a b νb : Rn n} (ha : a ≠ 0) :
    ‖a‖ ^ (2 - (n : ℝ)) * (-fderiv ℝ (laplaceFundamentalSolution n) ((‖a‖ ^ 2)⁻¹ • a - b) νb) =
      -(kernelConst n) * kelvinQ a b ^ (-(n : ℝ) / 2) * ⟪a - ‖a‖ ^ 2 • b, νb⟫_ℝ := by
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have ha2_ne : ‖a‖ ^ 2 ≠ 0 := pow_ne_zero 2 ha_pos.ne'; let ιa := (‖a‖ ^ 2)⁻¹ • a
  have hdiff_eq : ιa - b = (‖a‖ ^ 2)⁻¹ • (a - ‖a‖ ^ 2 • b) := by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ ha2_ne, one_smul]
  have hnorm_sq : ‖a‖ ^ 2 * ‖ιa - b‖ ^ 2 = kelvinQ a b := by
    rw [kelvinQ, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (by positivity),
      real_inner_smul_left]; field_simp [ha_pos.ne']
  rw [fderiv_laplaceFundamentalSolution_apply (by omega : n ≠ 2)]
  change ‖a‖ ^ (2 - (n : ℝ)) * -(kernelConst n * ‖ιa - b‖ ^ (-(n : ℝ)) * ⟪ιa - b, νb⟫_ℝ) = _
  by_cases h0 : ιa - b = 0
  · have ha_eq : a - ‖a‖ ^ 2 • b = 0 := by
      have h' : ‖a‖ ^ 2 • (ιa - b) = 0 := by rw [h0, smul_zero]
      rwa [hdiff_eq, smul_smul, mul_inv_cancel₀ ha2_ne, one_smul] at h'
    simp [h0, ha_eq]
  · have hnorm_pos : 0 < ‖ιa - b‖ := norm_pos_iff.mpr h0
    have hpow_a : ‖a‖ ^ (2 - (n : ℝ)) * (‖a‖ ^ 2)⁻¹ = (‖a‖ ^ 2) ^ (-(n : ℝ) / 2) := by
      rw [show (‖a‖ ^ 2 : ℝ) = ‖a‖ ^ (2 : ℝ) by norm_cast, ← Real.rpow_neg_one,
        ← Real.rpow_mul ha_pos.le, ← Real.rpow_mul ha_pos.le, ← Real.rpow_add ha_pos]; congr 1; ring
    have hpow_d : ‖ιa - b‖ ^ (-(n : ℝ)) = (‖ιa - b‖ ^ 2) ^ (-(n : ℝ) / 2) := by
      rw [← Real.rpow_natCast ‖ιa - b‖ 2, ← Real.rpow_mul hnorm_pos.le]; congr 1; ring
    rw [show ⟪ιa - b, νb⟫_ℝ = (‖a‖ ^ 2)⁻¹ * ⟪a - ‖a‖ ^ 2 • b, νb⟫_ℝ by
        rw [hdiff_eq, real_inner_smul_left],
      show ‖a‖ ^ (2 - (n : ℝ)) * -(kernelConst n * ‖ιa - b‖ ^ (-(n : ℝ)) *
        ((‖a‖ ^ 2)⁻¹ * ⟪a - ‖a‖ ^ 2 • b, νb⟫_ℝ)) = -(kernelConst n) *
        ((‖a‖ ^ (2 - (n : ℝ)) * (‖a‖ ^ 2)⁻¹) * ‖ιa - b‖ ^ (-(n : ℝ))) *
        ⟪a - ‖a‖ ^ 2 • b, νb⟫_ℝ by ring,
      hpow_a, hpow_d, ← Real.mul_rpow (sq_nonneg _) (sq_nonneg _), hnorm_sq]

private lemma contDiffOn_kelvinV {n : ℕ} {R₀ : ℝ} (hR₀ : 0 < R₀) :
    ContDiffOn ℝ 2 (kelvinV n) (ball 0 (4 * (R₀ + 1) + 2)⁻¹ ×ˢ ball 0 (R₀ + 1)) := by
  let r := (4 * (R₀ + 1) + 2)⁻¹
  have hQ_ge : ∀ {y z : Rn n}, y ∈ ball 0 r → z ∈ ball 0 (R₀ + 1) → 1 / 4 ≤ kelvinQ y z :=
    fun {y z} hy hz ↦ by
      have h1 := mul_le_mul (mem_ball_zero_iff.mp hy).le (mem_ball_zero_iff.mp hz).le
        (norm_nonneg _) (by positivity : 0 ≤ r)
      have h2 : r * (R₀ + 1) < 1 / 4 := by
        dsimp only [r]; rw [inv_mul_lt_iff₀ (by positivity)]; linarith
      dsimp only [kelvinQ]
      nlinarith [sq_nonneg (‖y‖ * ‖z‖), (abs_le.mp (abs_real_inner_le_norm y z)).2]
  have hQ_cd : ContDiff ℝ 2 (fun p : Rn n × Rn n ↦ kelvinQ p.1 p.2) := by
    unfold kelvinQ
    exact ((contDiff_const (n := 2)).sub
      (contDiff_const.mul (contDiff_fst.inner ℝ contDiff_snd))).add
      (((contDiff_norm_sq ℝ).comp contDiff_fst).mul ((contDiff_norm_sq ℝ).comp contDiff_snd))
  have hlin_cd : ContDiff ℝ 2 (fun p : Rn n × Rn n ↦ p.1 - ‖p.1‖ ^ 2 • p.2) :=
    contDiff_fst.sub (((contDiff_norm_sq ℝ).comp contDiff_fst).smul contDiff_snd)
  exact fun p hp ↦ ((((contDiffAt_const (c := kernelConst n)).mul
    (hQ_cd.contDiffAt.rpow_const_of_ne (by linarith [hQ_ge hp.1 hp.2]))).neg).smul
      hlin_cd.contDiffAt).contDiffWithinAt

private lemma laplacian_kelvinKd_eq_zero {n : ℕ} {Ω : Set (Rn n)} (hn : 3 ≤ n) {R₀ : ℝ}
    (hR₀ : 0 < R₀) (hfr_cb : frontier Ω ⊆ closedBall 0 R₀) (ν : Rn n → Rn n)
    {z : Rn n} (hz : z ∈ frontier Ω) {y : Rn n} (hy : y ∈ ball 0 ((4 * (R₀ + 1) + 2)⁻¹ / 2)) :
    Δ (fun w ↦ ⟪kelvinV n (w, z), ν z⟫_ℝ) y = 0 := by
  let r : ℝ := (4 * (R₀ + 1) + 2)⁻¹; have hr : 0 < r := by positivity
  have hKd_eq : ∀ u, ⟪kelvinV n (u, z), ν z⟫_ℝ =
      -(kernelConst n) * kelvinQ u z ^ (-(n : ℝ) / 2) * ⟪u - ‖u‖ ^ 2 • z, ν z⟫_ℝ :=
    fun u ↦ by dsimp only [kelvinV]; rw [real_inner_smul_left]; ring
  have hlap_nz : ∀ w ∈ ball 0 (r / 2) \ ({0} : Set (Rn n)),
      Δ (fun u ↦ ⟪kelvinV n (u, z), ν z⟫_ℝ) w = 0 := fun w hw ↦ by
    have hinv_ne : EuclideanGeometry.inversion (0 : Rn n) 1 w ≠ z := fun heq ↦ by
      have hnorm_inv : ‖EuclideanGeometry.inversion (0 : Rn n) 1 w‖ = ‖w‖⁻¹ := by
        rw [EuclideanGeometry.inversion_def]; simp [norm_smul, dist_zero_right]
        field_simp [norm_ne_zero_iff.mpr hw.2]
      have hinv_gt : r⁻¹ < ‖EuclideanGeometry.inversion (0 : Rn n) 1 w‖ := by
        rw [hnorm_inv]; exact (inv_lt_inv₀ hr (norm_pos_iff.mpr hw.2)).mpr
          ((mem_ball_zero_iff.mp hw.1).trans (half_lt_self hr))
      have hr_eq : r⁻¹ = 4 * (R₀ + 1) + 2 := by dsimp only [r]; rw [inv_inv]
      linarith [mem_closedBall_zero_iff.mp (hfr_cb hz), heq ▸ hinv_gt]
    have hev : (fun u ↦ ⟪kelvinV n (u, z), ν z⟫_ℝ) =ᶠ[𝓝 w]
        kelvinTransform (fun x ↦ -fderiv ℝ (laplaceFundamentalSolution n) (x - z) (ν z)) :=
      eventually_of_mem ((isOpen_ball.sdiff isClosed_singleton).mem_nhds hw) fun u hu ↦ by
        dsimp only
        rw [kelvinTransform_eq_smul_inv_norm_sq _ hu.2, smul_eq_mul,
          show (Module.finrank ℝ (Rn n) : ℝ) = n by simp,
          rpow_mul_neg_fderiv_laplace_inv_sq_smul_sub hn hu.2, hKd_eq]
    exact ((harmonicAt_congr_nhds hev).mpr (((harmonicAt_fderiv_laplace_sub hinv_ne
      (ν z)).neg).kelvinTransform hw.2)).2.eq_of_nhds
  by_cases hy0 : y = 0
  · subst hy0
    have hKd_cd : ContDiffOn ℝ 2 (fun u ↦ ⟪kelvinV n (u, z), ν z⟫_ℝ) (ball 0 (r / 2)) :=
      ((innerSL ℝ (ν z)).contDiff.contDiffOn.comp ((contDiffOn_kelvinV hR₀).comp
        (contDiff_id.prodMk contDiff_const).contDiffOn fun u hu ↦
          ⟨ball_subset_ball (half_lt_self hr).le hu,
            hfr_cb.trans (closedBall_subset_ball (by linarith)) hz⟩) (mapsTo_univ _ _)).congr
        fun u _ ↦ by simp [real_inner_comm]
    have hcont := (hKd_cd.continuousOn_laplacian isOpen_ball).continuousAt
      (isOpen_ball.mem_nhds (mem_ball_self (half_pos hr)))
    let e₀ : Rn n := EuclideanSpace.single ⟨0, by omega⟩ 1
    have he0_n : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
    let seq : ℕ → Rn n := fun k ↦ (r / 4 / ((k : ℝ) + 1)) • e₀
    have hseq_mem : ∀ k : ℕ, seq k ∈ ball (0 : Rn n) (r / 2) \ {0} := fun k ↦ by
      have hd_pos : 0 < r / 4 / ((k : ℝ) + 1) := by positivity
      have hd_lt : r / 4 / ((k : ℝ) + 1) < r / 2 :=
        (div_le_self (by positivity) (by linarith)).trans_lt (by linarith)
      refine ⟨by simpa [seq, norm_smul, he0_n, Real.norm_of_nonneg hd_pos.le] using hd_lt,
        smul_ne_zero hd_pos.ne' (norm_pos_iff.mp (by rw [he0_n]; norm_num))⟩
    exact tendsto_nhds_unique (hcont.tendsto.comp <| by
      simpa [seq] using ((tendsto_const_nhds (x := r / 4)).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).smul
        (tendsto_const_nhds (x := e₀)))
      (tendsto_const_nhds.congr fun k ↦ (hlap_nz (seq k) (hseq_mem k)).symm)
  · exact hlap_nz y ⟨hy, hy0⟩

private lemma harmonicOnNhd_kelvinKernel_integral {n : ℕ} {α : ℝ≥0} {Ω : Set (Rn n)}
    (hn : 3 ≤ n) (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω) {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hfr_cb : frontier Ω ⊆ closedBall 0 R₀) {μ : Rn n → ℝ} {M : ℝ}
    (hμ_m : AEStronglyMeasurable μ (euclideanSurfaceMeasure Ω))
    (hμ_bd : ∀ᵐ y ∂(euclideanSurfaceMeasure Ω), |μ y| ≤ M) :
    HarmonicOnNhd (fun y ↦ ∫ z, ⟪kelvinV n (y, z), c1OutwardNormal (by omega : 0 < n) Ω z⟫_ℝ *
      μ z ∂(euclideanSurfaceMeasure Ω)) (ball 0 ((4 * (R₀ + 1) + 2)⁻¹ / 2)) := by
  let : NormedAddCommGroup (Rn n →L[ℝ] Rn n) := inferInstance
  let : NormedSpace ℝ (Rn n →L[ℝ] Rn n) := inferInstance
  let : NormedAddCommGroup (Rn n × Rn n →L[ℝ] Rn n) := inferInstance
  let : NormedSpace ℝ (Rn n × Rn n →L[ℝ] Rn n) := inferInstance
  let : NormedAddCommGroup (Rn n →L[ℝ] Rn n →L[ℝ] Rn n) := inferInstance
  let : NormedSpace ℝ (Rn n →L[ℝ] Rn n →L[ℝ] Rn n) := inferInstance
  let : NormedAddCommGroup (Rn n × Rn n →L[ℝ] Rn n →L[ℝ] Rn n) := inferInstance
  let : NormedSpace ℝ (Rn n × Rn n →L[ℝ] Rn n →L[ℝ] Rn n) := inferInstance
  let : NormedAddCommGroup (Rn n × Rn n →L[ℝ] Rn n × Rn n →L[ℝ] Rn n) := inferInstance
  let : NormedSpace ℝ (Rn n × Rn n →L[ℝ] Rn n × Rn n →L[ℝ] Rn n) := inferInstance
  let ν := c1OutwardNormal (by omega : 0 < n) Ω
  have hC1 := isC1Domain_of_isBoundedCkHolderDomain hΩ
  let r : ℝ := (4 * (R₀ + 1) + 2)⁻¹; have hr : 0 < r := by positivity
  let W : Set (Rn n × Rn n) := ball 0 r ×ˢ ball 0 (R₀ + 1)
  have hW_open : IsOpen W := isOpen_ball.prod isOpen_ball
  have hV_cd : ContDiffOn ℝ 2 (kelvinV n) W := contDiffOn_kelvinV hR₀
  have hV1_c := hV_cd.continuousOn_fderiv_of_isOpen hW_open (by norm_num)
  have hV2_c := (hV_cd.fderiv_of_isOpen hW_open (by norm_num)).continuousOn_fderiv_of_isOpen
    hW_open le_rfl
  let K_cpt : Set (Rn n × Rn n) := closedBall 0 (r / 2) ×ˢ frontier Ω
  have hK_sub : K_cpt ⊆ W := Set.prod_mono (closedBall_subset_ball (half_lt_self hr))
    (hfr_cb.trans (closedBall_subset_ball (by linarith)))
  have hK_isCpt : IsCompact K_cpt := (isCompact_closedBall 0 (r / 2)).prod
    (hΩ.isBounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure)
  obtain ⟨B₀, hB₀⟩ := hK_isCpt.exists_bound_of_continuousOn (hV_cd.continuousOn.mono hK_sub)
  obtain ⟨B₁, hB₁⟩ := hK_isCpt.exists_bound_of_continuousOn (hV1_c.mono hK_sub)
  obtain ⟨B₂, hB₂⟩ := hK_isCpt.exists_bound_of_continuousOn (hV2_c.mono hK_sub)
  let inl := ContinuousLinearMap.inl ℝ (Rn n) (Rn n)
  let compInl := (ContinuousLinearMap.compL ℝ (Rn n) (Rn n × Rn n) (Rn n)).flip inl
  let postInl := ((ContinuousLinearMap.compL ℝ (Rn n) (Rn n × Rn n) (Rn n →L[ℝ] Rn n)).flip
    inl).comp (ContinuousLinearMap.compL ℝ (Rn n × Rn n) ((Rn n × Rn n) →L[ℝ] Rn n)
      (Rn n →L[ℝ] Rn n) compInl)
  have hinl_norm : ‖inl‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by
    simp [inl, Prod.norm_def]
  have hcompInl_norm : ‖compInl‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L ↦
    (L.opNorm_comp_le inl).trans ((mul_le_of_le_one_right (norm_nonneg L) hinl_norm).trans_eq
      (one_mul _).symm)
  have hpostInl_norm : ‖postInl‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L ↦
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul ((compInl.opNorm_comp_le L).trans
      (mul_le_of_le_one_left (norm_nonneg L) hcompInl_norm))
      hinl_norm (norm_nonneg _) (norm_nonneg L) |>.trans_eq (by ring))
  let D₁V : Rn n × Rn n → (Rn n →L[ℝ] Rn n) := fun p ↦ compInl (fderiv ℝ (kelvinV n) p)
  let D₂V : Rn n × Rn n → (Rn n →L[ℝ] Rn n →L[ℝ] Rn n) :=
    fun p ↦ postInl (fderiv ℝ (fderiv ℝ (kelvinV n)) p)
  have hpair_diff : ∀ y z : Rn n, HasFDerivAt (fun w : Rn n ↦ (w, z)) inl y := fun y z ↦
    (hasFDerivAt_id y).prodMk (hasFDerivAt_const z y)
  have hpair_mem : ∀ y ∈ ball (0 : Rn n) (r / 2), ∀ z ∈ frontier Ω, (y, z) ∈ W :=
    fun y hy z hz ↦ hK_sub ⟨ball_subset_closedBall hy, hz⟩
  have hν_c : ContinuousOn ν (frontier Ω) := continuousOn_c1OutwardNormal hC1
  have hV1_fd : ∀ z ∈ frontier Ω, ∀ y ∈ ball (0 : Rn n) (r / 2),
      HasFDerivAt (fun w ↦ D₁V (w, z)) (D₂V (y, z)) y := fun z hz y hy ↦ by
    have hf := ((hV_cd.fderiv_of_isOpen hW_open
      (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableOn one_ne_zero _
      (hpair_mem y hy z hz)).differentiableAt (hW_open.mem_nhds (hpair_mem y hy z hz))
    exact ((compInl.hasFDerivAt.comp (y, z) hf.hasFDerivAt).comp y
      (hpair_diff y z)).congr_fderiv (by ext u w; rfl)
  have hKd_fd : ∀ z ∈ frontier Ω, ∀ y ∈ ball (0 : Rn n) (r / 2),
      HasFDerivAt (fun w ↦ ⟪kelvinV n (w, z), ν z⟫_ℝ) ((innerSL ℝ (ν z)).comp (D₁V (y, z))) y :=
    fun z hz y hy ↦ ((((innerSL ℝ (ν z)).hasFDerivAt.comp y (((hV_cd.differentiableOn
      (by norm_num) _ (hpair_mem y hy z hz)).differentiableAt
      (hW_open.mem_nhds (hpair_mem y hy z hz))).hasFDerivAt.comp y
      (hpair_diff y z)))).congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ by simp [real_inner_comm])).congr_fderiv
      (by ext u; simp [D₁V, compInl])
  let compL₁ := ContinuousLinearMap.compL ℝ (Rn n) (Rn n) ℝ
  exact harmonicOnNhd_integral_mul_of_dominated_c2 hΩ isOpen_ball
    (G := fun y z ↦ ⟪kelvinV n (y, z), ν z⟫_ℝ)
    (G' := fun y z ↦ (innerSL ℝ (ν z)).comp (D₁V (y, z)))
    (G'' := fun y z ↦ (compL₁ (innerSL ℝ (ν z))).comp (D₂V (y, z)))
    (B₀ := max B₀ 0) (B₁ := max B₁ 0) (B₂ := max B₂ 0)
    (fun y hy ↦ (continuous_inner.comp_continuousOn ((hV_cd.continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn fun z hz ↦ hpair_mem y hy z hz).prodMk
      hν_c)).congr fun _ _ ↦ rfl)
    (fun y hy ↦ continuousOn_clm_comp ((innerSL ℝ (E := Rn n)).continuous.comp_continuousOn hν_c)
      ((compInl.continuous.comp_continuousOn hV1_c).comp (continuous_const.prodMk
        continuous_id).continuousOn fun z hz ↦ hpair_mem y hy z hz))
    (fun y hy ↦ continuousOn_clm_comp (compL₁.continuous.comp_continuousOn
      ((innerSL ℝ (E := Rn n)).continuous.comp_continuousOn hν_c))
      ((postInl.continuous.comp_continuousOn hV2_c).comp (continuous_const.prodMk
        continuous_id).continuousOn fun z hz ↦ hpair_mem y hy z hz))
    hKd_fd (fun z hz y hy ↦ (compL₁ (innerSL ℝ (ν z))).hasFDerivAt.comp y (hV1_fd z hz y hy))
    (fun z hz ↦ (ContinuousLinearMap.compL ℝ (Rn n) (Rn n →L[ℝ] Rn n) (Rn n →L[ℝ] ℝ)
      (compL₁ (innerSL ℝ (ν z)))).continuous.comp_continuousOn
      ((postInl.continuous.comp_continuousOn hV2_c).comp
        (continuous_id.prodMk continuous_const).continuousOn fun y hy ↦ hpair_mem y hy z hz))
    (le_max_right _ _)
    (fun z hz y hy ↦ by
      have hp : (y, z) ∈ K_cpt := ⟨ball_subset_closedBall hy, hz⟩
      have hν_n : ‖ν z‖ = 1 := norm_c1OutwardNormal hC1 hz
      have hL1 : ‖compL₁ (innerSL ℝ (ν z))‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _
        zero_le_one fun L ↦ (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (by rw [innerSL_apply_norm, hν_n, one_mul])
      have hL2 : ‖D₂V (y, z)‖ ≤ max B₂ 0 := (postInl.le_opNorm _).trans
        (mul_le_of_le_one_left (norm_nonneg _) hpostInl_norm |>.trans
          ((hB₂ (y, z) hp).trans (le_max_left _ _)))
      exact ⟨(abs_real_inner_le_norm _ _).trans (by
          rw [hν_n, mul_one]; exact (hB₀ (y, z) hp).trans (le_max_left _ _)),
        (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
          rw [innerSL_apply_norm, hν_n, one_mul]
          exact (compInl.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _)
            hcompInl_norm |>.trans ((hB₁ (y, z) hp).trans (le_max_left _ _)))),
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          ((mul_le_mul hL1 hL2 (norm_nonneg _) zero_le_one).trans_eq (one_mul _))⟩)
    (fun z hz y hy ↦ laplacian_kelvinKd_eq_zero hn hR₀ hfr_cb ν hz hy) hμ_m hμ_bd

/-- Harmonicity at infinity of the double-layer potential `w_Ω[μ]` for `μ ∈ C^{0,α}(∂Ω)`
(`n ≥ 3`). -/
theorem isHarmonicAtInfinity_doubleLayerPotential {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    (μ : HolderSpace α (frontier Ω) ℝ) :
    IsHarmonicAtInfinity (doubleLayerPotential (by omega : 0 < n) Ω
      (extFrontierFun Ω fun w ↦ μ w)) := by
  let ν := c1OutwardNormal (by omega : 0 < n) Ω; let μe := extFrontierFun Ω fun w ↦ μ w
  obtain ⟨hμ_m, hμ_bd⟩ := ae_extFrontier_bd μ
  obtain ⟨R₀, hR₀, hball_cl⟩ := exists_ball_containing_closure hΩ.isBounded
  have hfr_cb : frontier Ω ⊆ closedBall 0 R₀ :=
    frontier_subset_closure.trans (hball_cl.trans ball_subset_closedBall)
  let r : ℝ := (4 * (R₀ + 1) + 2)⁻¹; have hr : 0 < r := by positivity
  let v : Rn n → ℝ := fun y ↦ ∫ z, ⟪kelvinV n (y, z), ν z⟫_ℝ * μe z ∂(euclideanSurfaceMeasure Ω)
  refine isHarmonicAtInfinity_iff.mpr ⟨v, (harmonicOnNhd_kelvinKernel_integral hn hΩ hR₀ hfr_cb
    hμ_m hμ_bd) 0 (mem_ball_self (half_pos hr)), ?_⟩
  rw [eventually_nhdsWithin_iff]
  filter_upwards [ball_mem_nhds 0 (half_pos hr)] with y _ hy0
  rw [kelvinTransform_eq_smul_inv_norm_sq _ hy0, smul_eq_mul,
    show (Module.finrank ℝ (Rn n) : ℝ) = n by simp, doubleLayerPotential_def, ← integral_neg,
    ← integral_const_mul]
  exact integral_congr_ae (ae_surface_of_frontier fun z _hz ↦ by
    dsimp only [v]
    rw [show ⟪kelvinV n (y, z), ν z⟫_ℝ =
        -(kernelConst n) * kelvinQ y z ^ (-(n : ℝ) / 2) * ⟪y - ‖y‖ ^ 2 • z, ν z⟫_ℝ by
      dsimp only [kelvinV]; rw [real_inner_smul_left]; ring,
      ← rpow_mul_neg_fderiv_laplace_inv_sq_smul_sub hn hy0]; ring)

end DoubleLayerHarmonicAtInfinity

section DoubleLayerJumpBounds

private lemma exists_doubleLayerPotential_sub_boundaryLimit_const_sub_le {n : ℕ} {α : ℝ≥0}
    {Ω : Set (Rn n)} (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ (μ : HolderSpace α (frontier Ω) ℝ) {x z₀ : Rn n},
      x ∉ frontier Ω → (hz₀ : z₀ ∈ frontier Ω) → (∀ y ∈ frontier Ω, ‖x - z₀‖ ≤ ‖x - y‖) →
      |(doubleLayerPotential (by omega : 0 < n) Ω (extFrontierFun Ω fun w ↦ μ w) x -
          μ ⟨z₀, hz₀⟩ *
            doubleLayerPotential (by omega : 0 < n) Ω (extFrontierFun Ω fun _ ↦ 1) x) -
        (doubleLayerBoundaryOp (by omega : 0 < n) Ω (extFrontierFun Ω fun w ↦ μ w) z₀ -
          μ ⟨z₀, hz₀⟩ *
            doubleLayerBoundaryOp (by omega : 0 < n) Ω (extFrontierFun Ω fun _ ↦ 1) z₀)| ≤
        C * ‖μ‖ * ‖x - z₀‖ ^ (α : ℝ) := by
  have hn2 : 2 ≤ n := by omega
  have h3n : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hC1 := isC1Domain_of_isBoundedCkHolderDomain hΩ
  have := isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedCkHolderDomain hΩ
  let σ := euclideanSurfaceMeasure Ω; let ν := c1OutwardNormal (by omega : 0 < n) Ω
  let S₁ := fderiv ℝ (laplaceFundamentalSolution n)
  have hc_pos : 0 < kernelConst n := kernelConst_pos (by omega)
  obtain ⟨C_k, _, hk_bd⟩ := abs_doubleLayerKernel_le hn hΩ
  obtain ⟨C_d, _, hdiff⟩ := exists_norm_fderiv_laplaceFundamentalSolution_sub_le_of_two_mul_le hn
  obtain ⟨C_σ, _, hσ_ball⟩ := exists_surfaceMeasure_ball_le_of_isBoundedCkHolderDomain hΩ
  obtain ⟨C_loc, _, hball_int⟩ := exists_integral_norm_sub_rpow_neg_ball_le hn2
    hΩ.isBoundedLipschitzDomain (by linarith : 0 ≤ (n : ℝ) - 1 - (α : ℝ)) (by linarith)
  obtain ⟨C_ext, _, hext_int⟩ := exists_integral_norm_sub_rpow_neg_compl_ball_le hn2
    hΩ.isBoundedLipschitzDomain (by linarith : (n : ℝ) - 1 < (n : ℝ) - (α : ℝ))
  let c1 := 2 * C_k * C_loc * (2 : ℝ) ^ (α : ℝ)
  let c2 := kernelConst n * C_σ * (2 : ℝ) ^ (n - 1) * (2 : ℝ) ^ (α : ℝ)
  let c3 := C_d * C_ext * (2 : ℝ) ^ ((α : ℝ) - 1); let C := c1 + c2 + c3 + 1
  refine ⟨C, by dsimp only [C, c1, c2, c3]; positivity, fun μ x z₀ hx hz₀ hz₀_min ↦ ?_⟩
  let d := ‖x - z₀‖; have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hx (h ▸ hz₀))
  let μ_ext := extFrontierFun Ω fun w ↦ μ w; let μ₀ := μ ⟨z₀, hz₀⟩
  let one_ext := extFrontierFun Ω fun _ ↦ (1 : ℝ); obtain ⟨hμ_m, hμ_bd⟩ := ae_extFrontier_bd μ
  have h1_m := aestronglyMeasurable_extFrontierFun_of_continuous (Ω := Ω)
    (continuous_const (y := (1 : ℝ)))
  have h1_bd : ∀ᵐ y ∂σ, |one_ext y| ≤ 1 := ae_surface_of_frontier fun y hy ↦ by
    dsimp only [one_ext]; rw [extFrontierFun_of_mem _ hy]; norm_num
  have hinf := integrable_fderiv_laplaceFundamentalSolution_of_notMem_frontier hn hΩ hx
  have hbase : Integrable (fun y ↦ S₁ (x - y) (ν y)) σ := Integrable.mono' hinf.norm
    ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      (hinf.aestronglyMeasurable.prodMk (aestronglyMeasurable_c1OutwardNormal hΩ)))
    (ae_surface_of_frontier fun y hy ↦ (ContinuousLinearMap.le_opNorm _ _).trans_eq
      (by rw [norm_c1OutwardNormal hC1 hy, mul_one]))
  have hint_x : ∀ {f : Rn n → ℝ} {M : ℝ}, AEStronglyMeasurable f σ →
      (∀ᵐ y ∂σ, |f y| ≤ M) → Integrable (fun y ↦ S₁ (x - y) (ν y) * f y) σ :=
    fun {f M} hfm hfb ↦ Integrable.mono' (hbase.norm.const_mul M)
      (hbase.aestronglyMeasurable.mul hfm) (hfb.mono fun y hy ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm M _]
        exact mul_le_mul_of_nonneg_left hy (abs_nonneg _))
  have hint_x1 := hint_x hμ_m hμ_bd; have hint_x2 := hint_x h1_m h1_bd
  have hint_z1 := integrable_doubleLayerKernel_mul hn hα₀ hΩ hμ_m hμ_bd hz₀
  have hint_z2 := integrable_doubleLayerKernel_mul hn hα₀ hΩ h1_m h1_bd hz₀
  let F : Rn n → Rn n → ℝ := fun z y ↦ S₁ (z - y) (ν y) * (μ_ext y - μ₀)
  have hae : ∀ z : Rn n, (fun y ↦ S₁ (z - y) (ν y) * μ_ext y -
      μ₀ * (S₁ (z - y) (ν y) * one_ext y)) =ᵐ[σ] F z := fun z ↦ ae_surface_of_frontier fun y hy ↦ by
    dsimp only [F, one_ext]; rw [extFrontierFun_of_mem _ hy, mul_one]; ring
  have hint_Fx : Integrable (F x) σ := (hint_x1.sub (hint_x2.const_mul μ₀)).congr (hae x)
  have hint_Fz : Integrable (F z₀) σ := (hint_z1.sub (hint_z2.const_mul μ₀)).congr (hae z₀)
  have hpart : ∀ z : Rn n, Integrable (fun y ↦ S₁ (z - y) (ν y) * μ_ext y) σ →
      Integrable (fun y ↦ S₁ (z - y) (ν y) * one_ext y) σ →
      -(∫ y, S₁ (z - y) (ν y) * μ_ext y ∂σ) - μ₀ * -(∫ y, S₁ (z - y) (ν y) * one_ext y ∂σ) =
        -(∫ y, F z y ∂σ) := fun z h1 h2 ↦ by
    rw [← integral_congr_ae (hae z), integral_sub h1 (h2.const_mul μ₀), integral_const_mul]; ring
  rw [show (doubleLayerPotential (by omega : 0 < n) Ω μ_ext x -
        μ₀ * doubleLayerPotential (by omega : 0 < n) Ω one_ext x) -
        (doubleLayerBoundaryOp (by omega : 0 < n) Ω μ_ext z₀ -
        μ₀ * doubleLayerBoundaryOp (by omega : 0 < n) Ω one_ext z₀) =
        ∫ y, (F z₀ - F x) y ∂σ from by
      simp only [doubleLayerBoundaryOp_def, doubleLayerPotential_def]
      rw [hpart x hint_x1 hint_x2, hpart z₀ hint_z1 hint_z2, neg_sub_neg,
        ← integral_sub hint_Fz hint_Fx]; rfl,
    ← integral_add_compl (s := ball z₀ (2 * d)) measurableSet_ball (hint_Fz.sub hint_Fx)]
  have hFz_ball : |∫ y in ball z₀ (2 * d), F z₀ y ∂σ| ≤ c1 * ‖μ‖ * d ^ (α : ℝ) := by
    have hbd := abs_setIntegral_mono_rpow (C_g := 2 * C_k * ‖μ‖) (by positivity) Subset.rfl
      (hball_int z₀ (by positivity : 0 < 2 * d)).1 (hball_int z₀ (by positivity : 0 < 2 * d)).2
      hint_Fz.integrableOn (ae_restrict_of_ae <| by
        filter_upwards [hμ_bd, ae_surface_of_frontier fun y hy ↦ hy] with y hμy hy
        have hμ₀ : |μ₀| ≤ ‖μ‖ := by
          simpa [Real.norm_eq_abs] using HolderSpace.norm_apply_le μ ⟨z₀, hz₀⟩
        have hdm : |μ_ext y - μ₀| ≤ 2 * ‖μ‖ := by
          have := abs_sub_le (μ_ext y) 0 μ₀; simp only [sub_zero, zero_sub, abs_neg] at this
          linarith
        rw [show F z₀ y = S₁ (z₀ - y) (ν y) * (μ_ext y - μ₀) from rfl, abs_mul,
          show -((n : ℝ) - 1 - (α : ℝ)) = 1 + (α : ℝ) - (n : ℝ) by ring]
        exact (mul_le_mul (hk_bd z₀ hz₀ y hy) hdm (abs_nonneg _)
          (by positivity)).trans_eq (by ring))
    rw [show (n : ℝ) - 1 - ((n : ℝ) - 1 - (α : ℝ)) = (α : ℝ) by ring,
      Real.mul_rpow two_pos.le hd.le] at hbd; exact hbd.trans_eq (by dsimp only [c1]; ring)
  have hFx_ball : |∫ y in ball z₀ (2 * d), F x y ∂σ| ≤ c2 * ‖μ‖ * d ^ (α : ℝ) := by
    have hpt : ∀ᵐ y ∂(σ.restrict (ball z₀ (2 * d))),
        |F x y| ≤ kernelConst n * d ^ (1 - (n : ℝ)) * (‖μ‖ * (2 * d) ^ (α : ℝ)) := by
      rw [ae_restrict_iff' measurableSet_ball]
      filter_upwards [ae_surface_of_frontier fun y hy ↦ hy] with y hy hyb
      have hdy := hz₀_min y hy
      have hS1_le : |S₁ (x - y) (ν y)| ≤ kernelConst n * d ^ (1 - (n : ℝ)) := by
        rw [← Real.norm_eq_abs]; refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
        rw [norm_c1OutwardNormal hC1 hy, mul_one, norm_fderiv_laplaceFundamentalSolution
          (by omega : n ≠ 2) (norm_pos_iff.mp (lt_of_lt_of_le hd hdy))]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hd hdy (by linarith)) hc_pos.le
      have hμ_hold : |μ_ext y - μ₀| ≤ ‖μ‖ * (2 * d) ^ (α : ℝ) := by
        have h := (HolderSpace.holderWith_nnnorm μ).dist_le ⟨y, hy⟩ ⟨z₀, hz₀⟩
        rw [Real.dist_eq, Subtype.dist_eq, dist_eq_norm] at h; rw [mem_ball, dist_eq_norm] at hyb
        dsimp only [μ_ext, μ₀]; rw [extFrontierFun_of_mem _ hy]
        exact h.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (norm_nonneg _) hyb.le α.coe_nonneg) (norm_nonneg μ))
      exact (abs_mul _ _).trans_le (mul_le_mul hS1_le hμ_hold (abs_nonneg _) (by positivity))
    have hbd := abs_setIntegral_le_of_ae_le_const Subset.rfl hint_Fx.integrableOn (by positivity)
      hpt (hσ_ball z₀ (by positivity : 0 ≤ 2 * d))
    have hpow1 : d ^ (1 - (n : ℝ)) * d ^ (n - 1) = 1 := by
      rw [← Real.rpow_natCast d (n - 1), Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one,
        ← Real.rpow_add hd, show (1 - (n : ℝ)) + ((n : ℝ) - 1) = 0 by ring, Real.rpow_zero]
    rw [Real.mul_rpow two_pos.le hd.le, mul_pow, show kernelConst n * d ^ (1 - (n : ℝ)) *
        (‖μ‖ * ((2 : ℝ) ^ (α : ℝ) * d ^ (α : ℝ))) * (C_σ * ((2 : ℝ) ^ (n - 1) * d ^ (n - 1))) =
      c2 * ‖μ‖ * d ^ (α : ℝ) * (d ^ (1 - (n : ℝ)) * d ^ (n - 1)) by dsimp only [c2]; ring,
      hpow1, mul_one] at hbd; exact hbd
  have hball_bd : |∫ y in ball z₀ (2 * d), (F z₀ - F x) y ∂σ| ≤ (c1 + c2) * ‖μ‖ * d ^ (α : ℝ) := by
    rw [show (∫ y in ball z₀ (2 * d), (F z₀ - F x) y ∂σ) =
        ∫ y in ball z₀ (2 * d), (F z₀ y - F x y) ∂σ from rfl,
      integral_sub hint_Fz.integrableOn hint_Fx.integrableOn]
    exact (abs_sub _ _).trans ((add_le_add hFz_ball hFx_ball).trans_eq (by ring))
  have hcompl_bd : |∫ y in (ball z₀ (2 * d))ᶜ, (F z₀ - F x) y ∂σ| ≤ c3 * ‖μ‖ * d ^ (α : ℝ) := by
    refine (abs_setIntegral_compl_ball_rpow_le (C_f := C_d * ‖μ‖) hd (by positivity)
      (hext_int z₀ (by positivity : 0 < 2 * d)) (hint_Fz.sub hint_Fx).integrableOn <| by
        rw [ae_restrict_iff' measurableSet_ball.compl]
        filter_upwards [ae_surface_of_frontier fun y hy ↦ hy] with y hy hyc
        rw [mem_compl_iff, mem_ball, not_lt, dist_eq_norm, norm_sub_rev] at hyc
        have hker : |S₁ (z₀ - y) (ν y) - S₁ (x - y) (ν y)| ≤ C_d * d * ‖z₀ - y‖ ^ (-(n : ℝ)) := by
          rw [← sub_apply, ← Real.norm_eq_abs]; refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
          rw [norm_c1OutwardNormal hC1 hy, mul_one, norm_sub_rev]; exact hdiff x z₀ y hyc
        have hμ_hold : |μ_ext y - μ₀| ≤ ‖μ‖ * ‖z₀ - y‖ ^ (α : ℝ) := by
          have h := (HolderSpace.holderWith_nnnorm μ).dist_le ⟨y, hy⟩ ⟨z₀, hz₀⟩
          rw [Real.dist_eq, Subtype.dist_eq, dist_eq_norm, norm_sub_rev] at h
          dsimp only [μ_ext, μ₀]; rwa [extFrontierFun_of_mem _ hy]
        have hpow : ‖z₀ - y‖ ^ (-(n : ℝ)) * ‖z₀ - y‖ ^ (α : ℝ) =
            ‖z₀ - y‖ ^ (-((n : ℝ) - (α : ℝ))) := by
          rw [← Real.rpow_add (lt_of_lt_of_le (by positivity) hyc)]; congr 1; ring
        rw [show (F z₀ - F x) y = (S₁ (z₀ - y) (ν y) - S₁ (x - y) (ν y)) * (μ_ext y - μ₀) by
          change F z₀ y - F x y = _; dsimp only [F]; ring, abs_mul]
        exact (mul_le_mul hker hμ_hold (abs_nonneg _) (by positivity)).trans_eq
          (by linear_combination (C_d * d * ‖μ‖) * hpow)).trans_eq (by dsimp only [c3]; ring)
  refine (abs_add_le _ _).trans ((add_le_add hball_bd hcompl_bd).trans ?_)
  calc _ = (c1 + c2 + c3) * ‖μ‖ * d ^ (α : ℝ) := by ring
    _ ≤ C * ‖μ‖ * d ^ (α : ℝ) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) (norm_nonneg _)) (by positivity)

private lemma exists_doubleLayerPotential_sub_boundaryLimit_jump_le {n : ℕ} {α : ℝ≥0}
    {Ω : Set (Rn n)} (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω) (P : Rn n → Prop) (c : ℝ)
    (hP_not : ∀ {x}, P x → x ∉ frontier Ω)
    (hP_one : ∀ {x}, P x →
      doubleLayerPotential (by omega : 0 < n) Ω (extFrontierFun Ω fun _ ↦ 1) x = c) :
    ∃ C : ℝ, 0 < C ∧ ∀ (μ : HolderSpace α (frontier Ω) ℝ) {x z₀ : Rn n}, P x →
      (hz₀ : z₀ ∈ frontier Ω) → (∀ y ∈ frontier Ω, ‖x - z₀‖ ≤ ‖x - y‖) →
      |doubleLayerPotential (by omega : 0 < n) Ω (extFrontierFun Ω fun w ↦ μ w) x -
          ((c - (2 : ℝ)⁻¹) * μ ⟨z₀, hz₀⟩ +
            doubleLayerBoundaryOp (by omega : 0 < n) Ω (extFrontierFun Ω fun w ↦ μ w) z₀)| ≤
        C * ‖μ‖ * ‖x - z₀‖ ^ (α : ℝ) := by
  obtain ⟨C, hC, hbd⟩ := exists_doubleLayerPotential_sub_boundaryLimit_const_sub_le hn hα₀ hα₁ hΩ
  refine ⟨C, hC, fun μ {x z₀} hx hz₀ hz₀_min ↦ ?_⟩
  have h1 := hbd μ (hP_not hx) hz₀ hz₀_min
  simp only [doubleLayerBoundaryOp_def] at h1 ⊢
  rw [hP_one hx, doubleLayerPotential_const_one_eq_half hn hα₀ hα₁ hΩ hz₀] at h1
  convert h1 using 2; ring

/-- Interior boundary-limit Hölder estimate for the double-layer potential `w_Ω[μ]` on bounded
`C^{1,α}` domains (`n ≥ 3`, `0 < α < 1`). -/
theorem exists_doubleLayerPotential_sub_boundaryLimit_interior_le {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ))
    (hα₁ : (α : ℝ) < 1) (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ (μ : HolderSpace α (frontier Ω) ℝ)
      {x z₀ : EuclideanSpace ℝ (Fin n)}, x ∈ Ω → (hz₀ : z₀ ∈ frontier Ω) →
      (∀ y ∈ frontier Ω, ‖x - z₀‖ ≤ ‖x - y‖) →
      |doubleLayerPotential (by omega : 0 < n) Ω (extFrontierFun Ω fun w ↦ μ w) x -
          ((2 : ℝ)⁻¹ * μ ⟨z₀, hz₀⟩ +
            doubleLayerBoundaryOp (by omega : 0 < n) Ω (extFrontierFun Ω fun w ↦ μ w) z₀)| ≤
        C * ‖μ‖ * ‖x - z₀‖ ^ (α : ℝ) := by
  simpa only [show (1 : ℝ) - (2 : ℝ)⁻¹ = (2 : ℝ)⁻¹ by norm_num] using
    exists_doubleLayerPotential_sub_boundaryLimit_jump_le hn hα₀ hα₁ hΩ (· ∈ Ω) 1
      (fun hx hfr ↦ (hΩ.isOpen.frontier_eq ▸ hfr).2 hx)
      (fun hx ↦ doubleLayerPotential_const_one_eq_one hn hα₀ hα₁ hΩ hx)

/-- Exterior boundary-limit Hölder estimate for the double-layer potential `w_Ω[μ]` on bounded
`C^{1,α}` domains (`n ≥ 3`, `0 < α < 1`). -/
theorem exists_doubleLayerPotential_sub_boundaryLimit_exterior_le {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ))
    (hα₁ : (α : ℝ) < 1) (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ (μ : HolderSpace α (frontier Ω) ℝ)
      {x z₀ : EuclideanSpace ℝ (Fin n)}, x ∈ (closure Ω)ᶜ → (hz₀ : z₀ ∈ frontier Ω) →
      (∀ y ∈ frontier Ω, ‖x - z₀‖ ≤ ‖x - y‖) →
      |doubleLayerPotential (by omega : 0 < n) Ω (extFrontierFun Ω fun w ↦ μ w) x -
          (-(2 : ℝ)⁻¹ * μ ⟨z₀, hz₀⟩ +
            doubleLayerBoundaryOp (by omega : 0 < n) Ω (extFrontierFun Ω fun w ↦ μ w) z₀)| ≤
        C * ‖μ‖ * ‖x - z₀‖ ^ (α : ℝ) := by
  simpa only [zero_sub] using
    exists_doubleLayerPotential_sub_boundaryLimit_jump_le hn hα₀ hα₁ hΩ (· ∈ (closure Ω)ᶜ) 0
      (fun hx hfr ↦ hx (frontier_subset_closure hfr))
      (fun hx ↦ doubleLayerPotential_const_one_eq_zero hn hα₀ hα₁ hΩ hx)

end DoubleLayerJumpBounds

section Ball3Example

/- Non-degenerate example on `B = ball 0 1 ⊆ ℝ³` (`α = 1/2`, `μ(z) = z 0`): verifies
differentiability and Maue's single-layer curl derivative identity at `0` in direction `e₀`,
nontrivial evaluation `Dw_B[μ](0) e₀ = 2 / 3`, harmonicity off `∂B` and at infinity, and
interior and exterior boundary-limit Hölder estimates at `e₀`. -/
example :
    let B : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 1
    let α : ℝ≥0 := ⟨(1 : ℝ) / 2, by norm_num⟩
    let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (1 : ℝ)
    0 < (α : ℝ) ∧ (α : ℝ) < 1 ∧ IsBoundedCkHolderDomain 1 (α : ℝ) B ∧
    (0 : EuclideanSpace ℝ (Fin 3)) ∉ frontier B ∧
    ∃ (μ : BoundaryC1Holder α B) (he₀ : e₀ ∈ frontier B),
      let μ_ext := extFrontierFun B fun w ↦ μ w
      (∀ z : frontier B, μ z = z.val 0) ∧ μ_ext ≠ 0 ∧
      DifferentiableAt ℝ (doubleLayerPotential (by omega : 0 < 3) B μ_ext) 0 ∧
      fderiv ℝ (doubleLayerPotential (by omega : 0 < 3) B μ_ext) 0 e₀ =
        ∑ i : Fin 3, fderiv ℝ (singleLayerPotential B (extFrontierFun B fun w ↦
          tangentialCurlDerivCLM (TauCeti.PDE.isBoundedCkHolderDomain_ball (by omega : 2 ≤ 3)
            le_rfl α.coe_nonneg (by change (1 / 2 : ℝ) ≤ 1; norm_num) one_pos 0)
            e₀ (EuclideanSpace.single i 1) μ w)) 0 (EuclideanSpace.single i 1) ∧
      fderiv ℝ (doubleLayerPotential (by omega : 0 < 3) B μ_ext) 0 e₀ = (2 / 3 : ℝ) ∧
      HarmonicOnNhd (doubleLayerPotential (by omega : 0 < 3) B μ_ext) (frontier B)ᶜ ∧
      IsHarmonicAtInfinity (doubleLayerPotential (by omega : 0 < 3) B μ_ext) ∧
      ∃ C_int C_ext : ℝ, 0 < C_int ∧ 0 < C_ext ∧
        let x_int := (1 / 2 : ℝ) • e₀; let x_ext := (2 : ℝ) • e₀
        x_int ∈ B ∧ x_ext ∈ (closure B)ᶜ ∧
        (∀ y ∈ frontier B, ‖x_int - e₀‖ ≤ ‖x_int - y‖) ∧
        (∀ y ∈ frontier B, ‖x_ext - e₀‖ ≤ ‖x_ext - y‖) ∧
        |doubleLayerPotential (by omega : 0 < 3) B μ_ext x_int - ((2 : ℝ)⁻¹ * μ ⟨e₀, he₀⟩ +
            doubleLayerBoundaryOp (by omega : 0 < 3) B μ_ext e₀)| ≤
          C_int * ‖μ.valHolder‖ * ‖x_int - e₀‖ ^ (α : ℝ) ∧
        |doubleLayerPotential (by omega : 0 < 3) B μ_ext x_ext - (-(2 : ℝ)⁻¹ * μ ⟨e₀, he₀⟩ +
            doubleLayerBoundaryOp (by omega : 0 < 3) B μ_ext e₀)| ≤
          C_ext * ‖μ.valHolder‖ * ‖x_ext - e₀‖ ^ (α : ℝ) := by
  let B : Set (Rn 3) := ball 0 1; let α : ℝ≥0 := ⟨(1 : ℝ) / 2, by norm_num⟩
  let e₀ : Rn 3 := EuclideanSpace.single 0 (1 : ℝ)
  have hα₀ : 0 < (α : ℝ) := (by norm_num : (0 : ℝ) < 1 / 2)
  have hα₁ : (α : ℝ) < 1 := (by norm_num : (1 / 2 : ℝ) < 1)
  have hfr_iff : ∀ w : Rn 3, w ∈ frontier B ↔ ‖w‖ = 1 := fun w ↦ by simp [B, frontier_ball]
  have h0_not_fr : (0 : Rn 3) ∉ frontier B := by simp [hfr_iff]
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have he₀_fr : e₀ ∈ frontier B := (hfr_iff e₀).mpr he₀_norm
  have hB : IsBoundedCkHolderDomain 1 (α : ℝ) B :=
    TauCeti.PDE.isBoundedCkHolderDomain_ball (by omega) le_rfl α.coe_nonneg hα₁.le one_pos 0
  let L₀ : Rn 3 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0
  let μ := boundaryC1HolderOfContDiffTwo hB (L₀.contDiff.of_le le_top)
  have hμ_apply : ∀ z : frontier B, μ z = z.val 0 := boundaryC1HolderOfContDiffTwo_apply hB _
  let μ_ext := extFrontierFun B fun w ↦ μ w
  have hμ_ne : μ_ext ≠ 0 := fun h0 ↦ by
    have := congrArg (fun f : Rn 3 → ℝ ↦ f e₀) h0
    simp [μ_ext, extFrontierFun_of_mem _ he₀_fr, hμ_apply, e₀] at this
  have heval : fderiv ℝ (doubleLayerPotential (by omega : 0 < 3) B μ_ext) 0 e₀ = (2 / 3 : ℝ) := by
    obtain ⟨uIn, huIn⟩ :=
      HarmonicClosureC1Holder.exists_nontrivial_harmonicClosureC1Holder_ball hα₁.le L₀
    have hgrad_uIn : ∀ (z : Rn 3) (hz : z ∈ B),
        uIn.toClosureC1Holder.gradHolder ⟨z, subset_closure hz⟩ = L₀ := fun z hz ↦
      (uIn.toClosureC1Holder.hasFDerivAt_extZero
        (by rwa [isOpen_ball.interior_eq] : z ∈ interior B)).unique
        (L₀.hasFDerivAt.congr_of_eventuallyEq (eventually_of_mem (isOpen_ball.mem_nhds hz)
          fun w hw ↦ by rw [uIn.toClosureC1Holder.extZero_of_mem (subset_closure hw),
            HarmonicClosureC1Holder.toClosureC1Holder_apply, huIn ⟨w, subset_closure hw⟩]))
    have hgrad_cl : ∀ z : closure B, uIn.toClosureC1Holder.gradHolder z = L₀ := fun z ↦ by
      let t : ℕ → ℝ := fun k ↦ 1 - ((k : ℝ) + 2)⁻¹
      have hz1 : ‖z.val‖ ≤ 1 := mem_closedBall_zero_iff.mp
        ((closure_ball (0 : Rn 3) one_ne_zero : closure B = _) ▸ z.property)
      have ht_mem : ∀ k : ℕ, t k • z.val ∈ B := fun k ↦ by
        have ht0 : 0 ≤ 1 - ((k : ℝ) + 2)⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith))
        have ht1 : 1 - ((k : ℝ) + 2)⁻¹ < 1 := sub_lt_self 1 (by positivity)
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht0]
        exact (mul_le_mul_of_nonneg_left hz1 ht0).trans_lt (by linarith)
      exact tendsto_nhds_unique ((uIn.toClosureC1Holder.gradHolder.continuous.tendsto z).comp
        (tendsto_subtype_rng.mpr (by simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
          (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add
            tendsto_const_nhds))).smul (tendsto_const_nhds (x := z.val)))))
        (tendsto_const_nhds.congr fun k ↦ (hgrad_uIn _ (ht_mem k)).symm)
    have hex_eq : ∀ {f g : frontier B → ℝ}, (∀ y, f y = g y) →
        extFrontierFun B f = extFrontierFun B g := fun hfg ↦ by
      ext y; by_cases hy : y ∈ frontier B <;>
        simp [extFrontierFun_of_mem, extFrontierFun_of_notMem, hy, hfg]
    have htr_eq : extFrontierFun B (fun z ↦ HarmonicClosureC1Holder.boundaryTraceCLM hB uIn z) =
        μ_ext := hex_eq fun z ↦ by
      rw [HarmonicClosureC1Holder.boundaryTraceCLM_apply,
        huIn ⟨z.val, frontier_subset_closure z.property⟩, hμ_apply z]; rfl
    have hnd_eq : extFrontierFun B (fun z ↦ HarmonicClosureC1Holder.normalDerivCLM hB uIn z) =
        μ_ext := hex_eq fun z ↦ by
      rw [HarmonicClosureC1Holder.normalDerivCLM_apply, HarmonicClosureC1Holder.gradHolder_eq,
        hgrad_cl ⟨z.val, frontier_subset_closure z.property⟩,
        TauCeti.PDE.c1OutwardNormal_ball (by omega : 0 < 3) 0 one_pos z.property, inv_one, one_smul,
        sub_zero, hμ_apply z]; rfl
    have hev : doubleLayerPotential (by omega : 0 < 3) B μ_ext =ᶠ[𝓝 0]
        fun x ↦ L₀ x + singleLayerPotential B μ_ext x :=
      eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos)) fun x hx ↦ by
        have hgr := (green_representation_ckHolder (by omega : 3 ≤ 3) hα₀ hα₁ hB uIn x).1 hx
        rw [htr_eq, hnd_eq] at hgr; exact show doubleLayerPotential (by omega : 0 < 3) B μ_ext x =
          L₀ x + singleLayerPotential B μ_ext x by linarith [hgr.trans (huIn ⟨x,
            subset_closure hx⟩)]
    obtain ⟨hμ_m, hμ_bd⟩ := ae_extFrontier_bd μ.valHolder
    have hsl_diff : DifferentiableAt ℝ (singleLayerPotential B μ_ext) 0 :=
      (hasFDerivAt_singleLayerPotential (by norm_num) hB h0_not_fr hμ_m hμ_bd).differentiableAt
    have hsl_eval : fderiv ℝ (singleLayerPotential B μ_ext) 0 e₀ = -(1 / 3 : ℝ) :=
      fderiv_singleLayerPotential_ball3_coord_zero hα₁.le μ.valHolder (fun z ↦ hμ_apply z)
    rw [hev.fderiv_eq, (L₀.hasFDerivAt.fun_add hsl_diff.hasFDerivAt).fderiv, add_apply,
      hsl_eval, show L₀ e₀ = 1 by simp [L₀, e₀]]
    norm_num
  obtain ⟨C_int, hC_int, hint_bd⟩ :=
    exists_doubleLayerPotential_sub_boundaryLimit_interior_le (by norm_num) hα₀ hα₁ hB
  obtain ⟨C_ext, hC_ext, hext_bd⟩ :=
    exists_doubleLayerPotential_sub_boundaryLimit_exterior_le (by norm_num) hα₀ hα₁ hB
  let x_int : Rn 3 := (1 / 2 : ℝ) • e₀; let x_ext : Rn 3 := (2 : ℝ) • e₀
  have hx_int : x_int ∈ B := by
    rw [mem_ball_zero_iff, norm_smul, he₀_norm, mul_one,
      Real.norm_of_nonneg (by norm_num)]; norm_num
  have hx_ext : x_ext ∈ (closure B)ᶜ := by
    rw [closure_ball (0 : Rn 3) one_ne_zero, mem_compl_iff, mem_closedBall_zero_iff, norm_smul,
      he₀_norm, mul_one, Real.norm_of_nonneg (by norm_num)]; norm_num
  have hmin_int : ∀ y ∈ frontier B, ‖x_int - e₀‖ ≤ ‖x_int - y‖ := fun y hy ↦ by
    have h1 : ‖x_int - e₀‖ = 1 / 2 := by
      rw [show x_int - e₀ = (-(1 / 2 : ℝ)) • e₀ by dsimp only [x_int]; module,
        norm_smul, he₀_norm]; norm_num
    linarith [norm_sub_norm_le y x_int, (hfr_iff y).mp hy,
      show ‖x_int‖ = 1 / 2 by simp [x_int, norm_smul, he₀_norm], norm_sub_rev x_int y]
  have hmin_ext : ∀ y ∈ frontier B, ‖x_ext - e₀‖ ≤ ‖x_ext - y‖ := fun y hy ↦ by
    have h1 : ‖x_ext - e₀‖ = 1 := by
      rw [show x_ext - e₀ = (1 : ℝ) • e₀ by dsimp only [x_ext]; module, one_smul, he₀_norm]
    linarith [norm_sub_norm_le x_ext y, (hfr_iff y).mp hy,
      show ‖x_ext‖ = 2 by simp [x_ext, norm_smul, he₀_norm]]
  refine ⟨hα₀, hα₁, hB, h0_not_fr, μ, he₀_fr, hμ_apply, hμ_ne,
    differentiableAt_doubleLayerPotential (by norm_num) hB μ.valHolder h0_not_fr,
    fderiv_doubleLayerPotential_eq_sum_singleLayer (by norm_num) hB μ h0_not_fr e₀, heval,
    harmonicOnNhd_doubleLayerPotential (by norm_num) hB μ.valHolder,
    isHarmonicAtInfinity_doubleLayerPotential (by norm_num) hB μ.valHolder,
    C_int, C_ext, hC_int, hC_ext, hx_int, hx_ext, hmin_int, hmin_ext,
    hint_bd μ.valHolder hx_int he₀_fr hmin_int, hext_bd μ.valHolder hx_ext he₀_fr hmin_ext⟩

end Ball3Example
end PaperLib.Analysis.PDE.SchauderLayerFoundation
end
