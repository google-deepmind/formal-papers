/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Holder.BoundaryC1Holder
public import PaperLib.Analysis.PDE.HarmonicLayerPotential.Defs

import PaperLib.Analysis.Calculus.FullSpaceDivergence
import PaperLib.Analysis.Holder.BoundaryTrace
import PaperLib.Analysis.Holder.CkDomainNormal
import PaperLib.Analysis.Holder.DomainOperations
import PaperLib.Analysis.Holder.HarmonicC1Holder
import PaperLib.Analysis.PDE.SchauderLayerFoundation.AdjointCompactness
import PaperLib.Analysis.PDE.SchauderLayerFoundation.AdjointInvertibility
import PaperLib.Analysis.PDE.SchauderLayerFoundation.CkHolderGreen
import PaperLib.Analysis.PDE.SchauderLayerFoundation.ChartGeometry
import PaperLib.Analysis.PDE.SchauderLayerFoundation.DirichletPerturbations
import PaperLib.Analysis.PDE.SchauderLayerFoundation.EpigraphDivergence
import PaperLib.Analysis.PDE.SchauderLayerFoundation.ExteriorGreenIdentity
import PaperLib.Analysis.PDE.SchauderLayerFoundation.ExteriorGreenRepresentation
import PaperLib.Analysis.PDE.SchauderLayerFoundation.GreenRepresentation
import PaperLib.Analysis.PDE.SchauderLayerFoundation.SingleLayerKernel
import PaperLib.Analysis.PDE.SchauderLayerFoundation.SingleLayerSchauder
import PaperLib.Analysis.PDE.SchauderLayerFoundation.WeaklySingularKernels
import PaperLib.Analysis.PDE.SchauderLayerFoundation.WeaklySingularOps
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
import TauCeti.Analysis.Fredholm.Basic
import TauCeti.Analysis.Holder.Jet.Bounds
import TauCeti.Analysis.Normed.Module.Ball.Exterior

/-!
# Single-Layer Boundary Trace Isomorphism and Adjoint Kernel–Range Alternative

This module proves the continuous linear isomorphism
`V_Ω : C^{0,α}(∂Ω) ≃L[ℝ] C^{1,α}(∂Ω)` for the harmonic single-layer boundary operator on any
bounded `C^{1,α}` domain `Ω ⊆ ℝⁿ` (`n ≥ 3`, `0 < α < 1`), without assuming connectedness of `Ω` or
`(closure Ω)ᶜ`, by combining interior and exterior `C^{1,α}` Dirichlet solvability from
`PaperLib.Analysis.PDE.SchauderLayerFoundation.DirichletPerturbations` with the interior and
exterior Green representation formulas. Using the equilibrium density `μ_eq = V_Ω⁻¹ 1`, it also
characterizes the kernel and range of `(1/2) I - W*_{∂Ω}` on connected bounded `C^{1,α}` domains,
together with a three-dimensional unit-ball witness under standard Lean axioms.

## Main results

* `PaperLib.Analysis.PDE.SchauderLayerFoundation.singleLayerBoundaryOp_isomorphism`: isomorphism
  `Vop : HolderSpace α (frontier Ω) ℝ ≃L[ℝ] BoundaryC1Holder α Ω` realizing `singleLayerBoundaryOp`
  for every bounded `C^{1,α}` domain `Ω ⊆ ℝⁿ` (`n ≥ 3`, `0 < α < 1`).
* `PaperLib.Analysis.PDE.SchauderLayerFoundation.adjointDoubleLayer_halfSub_kernel_range`:
  existence of the
  adjoint double-layer operator `Wstar` and equilibrium density `μ_eq` (`V_Ω μ_eq = 1`,
  `∫_{∂Ω} μ_eq dσ < 0`) spanning `ker ((1/2) I - W*)`, with `range ((1/2) I - W*)` consisting of
  all mean-zero densities on connected bounded `C^{1,α}` domains.

## References

* G. B. Folland, *Introduction to Partial Differential Equations*, 2nd ed., Princeton Univ. Press,
  1995, Chapter 3.
* M. Dalla Riva, M. Lanza de Cristoforis, and P. Musolino, *Singularly Perturbed Boundary Value
  Problems: A Functional Analytic Approach*, Springer, Cham, 2021, Chapters 4–6.
* G. C. Verchota, *Layer potentials and regularity for the Dirichlet problem for Laplace's equation
  in Lipschitz domains*, J. Funct. Anal. 59 (1984), 572–611.
-/

public section

noncomputable section

namespace PaperLib.Analysis.PDE.SchauderLayerFoundation

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped NNReal Pointwise RealInnerProductSpace

private lemma integrable_singleLayerKernel_mul_cont {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n)
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) {g : frontier Ω → ℝ}
    (hg : Continuous g) (x : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun y ↦ HolderPotential.laplaceFundamentalSolution n (x - y) *
        HolderPotential.extFrontierFun Ω g y) (TauCeti.PDE.euclideanSurfaceMeasure Ω) := by
  have : CompactSpace (frontier Ω) := isCompact_iff_compactSpace.mp
    (HolderPotential.isC1Domain_of_isBoundedCkHolderDomain hΩ).isCompact_frontier
  let bcf := BoundedContinuousFunction.mkOfCompact ⟨g, hg⟩
  refine integrable_singleLayerKernel_mul hn hΩ
    (aestronglyMeasurable_extFrontierFun_of_continuous hg) (M := ‖bcf‖) ?_ x
  rw [TauCeti.PDE.euclideanSurfaceMeasure_def, ae_restrict_iff' isClosed_frontier.measurableSet]
  exact Filter.Eventually.of_forall fun y hy ↦ by
    rw [HolderPotential.extFrontierFun_of_mem _ hy]; exact bcf.norm_coe_le_norm ⟨y, hy⟩

section SingleLayerIsomorphismProof

/-- The single-layer boundary operator `V_Ω : C^{0,α}(∂Ω) ≃L[ℝ] C^{1,α}(∂Ω)` is a continuous
linear isomorphism on every bounded `C^{1,α}` domain `Ω ⊆ ℝⁿ` (`n ≥ 3`, `0 < α < 1`), without
assuming connectedness of `Ω` or `(closure Ω)ᶜ`. -/
theorem singleLayerBoundaryOp_isomorphism {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) :
    ∃ Vop : TauCeti.HolderSpace α (frontier Ω) ℝ ≃L[ℝ] HolderPotential.BoundaryC1Holder α Ω,
      ∀ μ (z : frontier Ω),
        Vop μ z = HolderPotential.singleLayerBoundaryOp Ω
          (HolderPotential.extFrontierFun Ω fun w ↦ μ w) z.val := by
  have hn₀ : 0 < n := by omega
  have hΩc1 := HolderPotential.isC1Domain_of_isBoundedCkHolderDomain hΩ
  obtain ⟨vPlus, hvPlus, _⟩ := singleLayerPotential_interior_schauder hn hα₀ hα₁ hΩ
  let V₀ : TauCeti.HolderSpace α (frontier Ω) ℝ →L[ℝ] HolderPotential.BoundaryC1Holder α Ω :=
    (HolderPotential.HarmonicClosureC1Holder.boundaryTraceCLM hΩ).comp vPlus
  have hV₀_apply : ∀ μ (z : frontier Ω), V₀ μ z = HolderPotential.singleLayerBoundaryOp Ω
      (HolderPotential.extFrontierFun Ω fun w ↦ μ w) z.val := fun μ z ↦ by
    dsimp [V₀]
    rw [HolderPotential.HarmonicClosureC1Holder.boundaryTraceCLM_apply,
      hvPlus μ ⟨z.val, frontier_subset_closure z.property⟩,
      HolderPotential.singleLayerBoundaryOp_def]
  have hker : LinearMap.ker V₀.toLinearMap = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro μ hμ
    change V₀ μ = 0 at hμ
    exact singleLayerBoundaryOp_injective hn hα₀ hα₁ hΩ fun z ↦ by
      rw [← hV₀_apply μ z, hμ, HolderPotential.BoundaryC1Holder.zero_apply]
  have hrange : LinearMap.range V₀.toLinearMap = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro φ
    obtain ⟨R, hR, hcl⟩ := exists_ball_containing_closure hΩ.isBounded
    have hBR := TauCeti.PDE.isBoundedCkHolderDomain_ball (d := n) (k := 1) (by omega) le_rfl
      hα₀.le hα₁.le hR 0
    have hBRc1 := TauCeti.PDE.isC1Domain_ball hn₀ (0 : EuclideanSpace ℝ (Fin n)) hR
    have hΩsh := HolderPotential.isBoundedCkHolderDomain_sdiff_closure hBR hΩ hcl
    obtain ⟨uPlus, huPlus⟩ := exists_interior_dirichlet_harmonic hn hα₀ hα₁ hΩ φ
    obtain ⟨uExt, uShell, hu_harm, hu_inf, hu_eq, hu_bdry⟩ :=
      exists_exterior_dirichlet_harmonic hn hα₀ hα₁ hΩ hR hcl φ
    let inc : frontier Ω → frontier (ball 0 R \ closure Ω) :=
      Set.inclusion (fun z hz ↦
        (HolderPotential.frontier_sdiff_closure_of_isC1Domain hBRc1 hΩc1 hcl).symm ▸
          Set.mem_union_right _ hz)
    let ν : TauCeti.HolderSpace α (frontier Ω) ℝ :=
      -((TauCeti.HolderSpace.compLipschitzL inc
          (LipschitzWith.of_dist_le_mul (K := 1) fun a b ↦ by simp [inc, Subtype.dist_eq]))
          (HolderPotential.HarmonicClosureC1Holder.normalDerivCLM hΩsh uShell) +
        HolderPotential.HarmonicClosureC1Holder.normalDerivCLM hΩ uPlus)
    refine ⟨ν, HolderPotential.BoundaryC1Holder.ext fun z ↦ ?_⟩
    change V₀ ν z = φ z
    rw [hV₀_apply ν z, HolderPotential.singleLayerBoundaryOp_def]
    have hGR_int := (green_representation_ckHolder hn hα₀ hα₁ hΩ uPlus z.val).2.1 z.property
    have hGR_ext := (green_representation_exterior_domain hn hα₀ hα₁ hΩ hR hcl uExt uShell
      hu_harm hu_inf hu_eq z.val).2.1 z.property
    have hdl_congr : HolderPotential.doubleLayerPotential hn₀ Ω
        (HolderPotential.extFrontierFun Ω fun w ↦
          HolderPotential.HarmonicClosureC1Holder.boundaryTraceCLM hΩ uPlus w) z.val =
        HolderPotential.doubleLayerPotential hn₀ Ω (HolderPotential.extFrontierFun Ω fun w ↦
          uShell ⟨w.val, frontier_subset_closure_sdiff_closure hΩ hcl w.property⟩) z.val := by
      rw [HolderPotential.doubleLayerPotential_def, HolderPotential.doubleLayerPotential_def]
      congr 1
      refine integral_congr_ae ?_
      rw [EventuallyEq, TauCeti.PDE.euclideanSurfaceMeasure_def,
        ae_restrict_iff' isClosed_frontier.measurableSet]
      refine Filter.Eventually.of_forall fun y hy ↦ ?_
      rw [HolderPotential.extFrontierFun_of_mem _ hy, HolderPotential.extFrontierFun_of_mem _ hy,
        huPlus, hu_bdry ⟨y, hy⟩]
    have hsl_congr : HolderPotential.singleLayerPotential Ω
        (HolderPotential.extFrontierFun Ω fun w ↦ ν w) z.val =
        HolderPotential.singleLayerPotential Ω (HolderPotential.extFrontierFun Ω fun w ↦
          uShell.gradHolder ⟨w.val, frontier_subset_closure_sdiff_closure hΩ hcl w.property⟩
            (TauCeti.PDE.c1OutwardNormal hn₀ Ω w.val)) z.val -
        HolderPotential.singleLayerPotential Ω (HolderPotential.extFrontierFun Ω fun w ↦
          HolderPotential.HarmonicClosureC1Holder.normalDerivCLM hΩ uPlus w) z.val := by
      have hint1 : Integrable (fun y ↦ HolderPotential.laplaceFundamentalSolution n (z.val - y) *
          HolderPotential.extFrontierFun Ω (fun w ↦
            uShell.gradHolder ⟨w.val, frontier_subset_closure_sdiff_closure hΩ hcl w.property⟩
              (TauCeti.PDE.c1OutwardNormal hn₀ Ω w.val)) y)
          (TauCeti.PDE.euclideanSurfaceMeasure Ω) :=
        integrable_singleLayerKernel_mul_cont hn hΩ
          ((uShell.gradHolder.continuous.comp (Continuous.subtype_mk continuous_subtypeVal
            fun w ↦ frontier_subset_closure_sdiff_closure hΩ hcl w.property)).clm_apply
            (continuousOn_iff_continuous_domRestrict.mp
              (TauCeti.PDE.continuousOn_c1OutwardNormal hΩc1))) z.val
      have hint2 : Integrable (fun y ↦ HolderPotential.laplaceFundamentalSolution n (z.val - y) *
          HolderPotential.extFrontierFun Ω (fun w ↦
            HolderPotential.HarmonicClosureC1Holder.normalDerivCLM hΩ uPlus w) y)
          (TauCeti.PDE.euclideanSurfaceMeasure Ω) :=
        integrable_singleLayerKernel_mul_cont hn hΩ
          (HolderPotential.HarmonicClosureC1Holder.normalDerivCLM hΩ uPlus).continuous z.val
      rw [HolderPotential.singleLayerPotential_def, HolderPotential.singleLayerPotential_def,
        HolderPotential.singleLayerPotential_def, ← integral_sub hint1 hint2]
      refine integral_congr_ae ?_
      rw [EventuallyEq, TauCeti.PDE.euclideanSurfaceMeasure_def,
        ae_restrict_iff' isClosed_frontier.measurableSet]
      refine Filter.Eventually.of_forall fun y hy ↦ ?_
      rw [HolderPotential.extFrontierFun_of_mem _ hy, HolderPotential.extFrontierFun_of_mem _ hy,
        HolderPotential.extFrontierFun_of_mem _ hy]
      dsimp [ν, inc]
      simp only [TauCeti.HolderSpace.neg_apply, TauCeti.HolderSpace.add_apply,
        TauCeti.HolderSpace.compLipschitzL_apply,
        HolderPotential.HarmonicClosureC1Holder.normalDerivCLM_apply,
        HolderPotential.c1OutwardNormal_sdiff_closure_inner hBRc1 hΩc1 hcl hy,
        ContinuousLinearMap.map_neg]
      ring
    have hu_p_val : uPlus ⟨z.val, frontier_subset_closure z.property⟩ = φ z := by
      rw [← HolderPotential.HarmonicClosureC1Holder.boundaryTraceCLM_apply hΩ uPlus z, huPlus]
    have hu_s_val : uShell ⟨z.val, frontier_subset_closure_sdiff_closure hΩ hcl z.property⟩ = φ z :=
      hu_bdry z
    rw [hu_p_val] at hGR_int; rw [hu_s_val] at hGR_ext
    rw [hsl_congr]; linarith
  exact ⟨ContinuousLinearEquiv.ofBijective V₀ hker hrange, hV₀_apply⟩

end SingleLayerIsomorphismProof

section AdjointKernelAndRange

/-- On any connected bounded `C^{1,α}` domain `Ω ⊆ ℝⁿ` (`n ≥ 3`, `0 < α < 1`), the operator
`(1/2) I - W*_{∂Ω}` on `C^{0,α}(∂Ω)` has one-dimensional kernel spanned by the equilibrium density
`μ_eq = V_Ω⁻¹ 1` (with `∫_{∂Ω} μ_eq dσ < 0`) and closed range equal to the hyperplane of densities
with vanishing boundary integral. -/
theorem adjointDoubleLayer_halfSub_kernel_range {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) (hΩ_conn : IsPreconnected Ω) :
    ∃ (Wstar : TauCeti.HolderSpace α (frontier Ω) ℝ →L[ℝ]
        TauCeti.HolderSpace α (frontier Ω) ℝ)
      (μ_eq : TauCeti.HolderSpace α (frontier Ω) ℝ),
      (∀ μ (z : frontier Ω), Wstar μ z =
        HolderPotential.doubleLayerAdjointBoundaryOp
          (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn) Ω
          (HolderPotential.extFrontierFun Ω fun w ↦ μ w) z.val) ∧
      (∀ z : frontier Ω,
        HolderPotential.singleLayerBoundaryOp Ω
          (HolderPotential.extFrontierFun Ω fun w ↦ μ_eq w) z.val = 1) ∧
      (∫ x, HolderPotential.extFrontierFun Ω (fun w ↦ μ_eq w) x
        ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω) < 0) ∧
      (LinearMap.ker (((2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ
          (TauCeti.HolderSpace α (frontier Ω) ℝ) - Wstar).toLinearMap) =
        Submodule.span ℝ {μ_eq}) ∧
      (∀ g : TauCeti.HolderSpace α (frontier Ω) ℝ,
        g ∈ LinearMap.range (((2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ
            (TauCeti.HolderSpace α (frontier Ω) ℝ) - Wstar).toLinearMap) ↔
          ∫ x, HolderPotential.extFrontierFun Ω (fun w ↦ g w) x
            ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω) = 0) := by
  have hn₀ : 0 < n := by omega
  have hΩc1 := HolderPotential.isC1Domain_of_isBoundedCkHolderDomain hΩ
  obtain ⟨Wstar, hWstar⟩ := adjointDoubleLayerOp_bounded hn hα₀ hα₁ hΩ
  obtain ⟨Vop, hVop⟩ := singleLayerBoundaryOp_isomorphism hn hα₀ hα₁ hΩ
  obtain ⟨vPlus, hvPlus, hvP⟩ := singleLayerPotential_interior_schauder hn hα₀ hα₁ hΩ
  obtain ⟨R₀, hR₀, hcl₀⟩ := exists_ball_containing_closure hΩ.isBounded
  let R : ℝ := R₀ + 1
  have hR : 0 < R := by linarith
  have hcl : closure Ω ⊆ ball 0 R := hcl₀.trans (ball_subset_ball (by linarith))
  have hBR := TauCeti.PDE.isBoundedCkHolderDomain_ball (d := n) (k := 1) (by omega) le_rfl
    hα₀.le hα₁.le hR 0
  have hBRc1 := TauCeti.PDE.isC1Domain_ball hn₀ (0 : EuclideanSpace ℝ (Fin n)) hR
  have hΩsh := HolderPotential.isBoundedCkHolderDomain_sdiff_closure hBR hΩ hcl
  obtain ⟨vMinusShell, hvMinus⟩ :=
    singleLayerPotential_exteriorShell_schauder hn hα₀ hα₁ hΩ hR hcl
  let μ_eq : TauCeti.HolderSpace α (frontier Ω) ℝ :=
    Vop.symm (HolderPotential.BoundaryC1Holder.constCLM 1)
  have hμ_eq_V : ∀ z : frontier Ω,
      HolderPotential.singleLayerBoundaryOp Ω
        (HolderPotential.extFrontierFun Ω fun w ↦ μ_eq w) z.val = 1 := fun z ↦ by
    rw [← hVop μ_eq z]
    have h1 := congrArg (fun f : HolderPotential.BoundaryC1Holder α Ω ↦ f z)
      (Vop.apply_symm_apply (HolderPotential.BoundaryC1Holder.constCLM 1))
    exact h1.trans (HolderPotential.BoundaryC1Holder.constCLM_apply 1 z)
  let T : TauCeti.HolderSpace α (frontier Ω) ℝ →L[ℝ]
      TauCeti.HolderSpace α (frontier Ω) ℝ :=
    (2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ (TauCeti.HolderSpace α (frontier Ω) ℝ) - Wstar
  have hT_nd : ∀ μ (z : frontier Ω),
      HolderPotential.HarmonicClosureC1Holder.normalDerivCLM hΩ (vPlus μ) z = -T μ z := fun μ z ↦ by
    rw [singleLayerPotential_normalDeriv_interior_jump hn hα₀ hα₁ hΩ vPlus hvPlus μ z]
    dsimp [T]
    simp only [sub_apply, smul_apply,
      ContinuousLinearMap.id_apply, TauCeti.HolderSpace.sub_apply, TauCeti.HolderSpace.smul_apply,
      smul_eq_mul, hWstar]
    ring
  have hfin : TauCeti.PDE.euclideanSurfaceMeasure Ω (frontier Ω) < ⊤ :=
    TauCeti.PDE.euclideanSurfaceMeasure_frontier_lt_top_of_isBoundedLipschitzDomain
      hΩ.isBoundedLipschitzDomain
  let L : TauCeti.HolderSpace α (frontier Ω) ℝ →L[ℝ] ℝ :=
    HolderPotential.holderBoundaryIntegralCLM hfin
  have hL_apply : ∀ g : TauCeti.HolderSpace α (frontier Ω) ℝ, L g =
      ∫ x, HolderPotential.extFrontierFun Ω (fun w ↦ g w) x
        ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω) := fun g ↦
    HolderPotential.holderBoundaryIntegralCLM_eq_integral_of_eqOn hfin g fun z ↦
      HolderPotential.extFrontierFun_of_mem _ z.property
  have hL_T_zero : ∀ μ : TauCeti.HolderSpace α (frontier Ω) ℝ, L (T μ) = 0 := fun μ ↦ by
    rw [hL_apply]
    have h0 := integral_normalDeriv_eq_zero_of_harmonic hΩ (vPlus μ)
    have hneg : ∫ x, HolderPotential.extFrontierFun Ω (fun w ↦ T μ w) x
        ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω) =
        -∫ x, HolderPotential.extFrontierFun Ω (fun w ↦
          HolderPotential.HarmonicClosureC1Holder.normalDerivCLM hΩ (vPlus μ) w) x
        ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω) := by
      rw [← integral_neg]
      refine integral_congr_ae ?_
      rw [EventuallyEq, TauCeti.PDE.euclideanSurfaceMeasure_def,
        ae_restrict_iff' isClosed_frontier.measurableSet]
      exact Filter.Eventually.of_forall fun y hy ↦ by
        rw [HolderPotential.extFrontierFun_of_mem _ hy, HolderPotential.extFrontierFun_of_mem _ hy,
          hT_nd μ ⟨y, hy⟩, neg_neg]
    rw [hneg, h0, neg_zero]
  have hvPlus_eq : vPlus μ_eq = HolderPotential.HarmonicClosureC1Holder.constCLM 1 := by
    apply HolderPotential.boundaryTraceCLM_injective hΩ
    apply HolderPotential.BoundaryC1Holder.ext; intro z
    rw [HolderPotential.HarmonicClosureC1Holder.boundaryTraceCLM_apply,
      hvPlus μ_eq ⟨z.val, frontier_subset_closure z.property⟩,
      HolderPotential.HarmonicClosureC1Holder.boundaryTraceCLM_apply,
      HolderPotential.HarmonicClosureC1Holder.constCLM_apply,
      ← HolderPotential.singleLayerBoundaryOp_def]
    exact hμ_eq_V z
  have hT_μeq : T μ_eq = 0 := by
    apply TauCeti.HolderSpace.ext; intro z
    have h1 := hT_nd μ_eq z
    rw [hvPlus_eq, normalDerivCLM_constCLM_eq_zero hΩ 1, TauCeti.HolderSpace.zero_apply] at h1
    rw [TauCeti.HolderSpace.zero_apply]; linarith
  have hL_μeq_neg : ∫ x, HolderPotential.extFrontierFun Ω (fun w ↦ μ_eq w) x
      ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω) < 0 := by
    let u := HolderPotential.singleLayerPotential Ω
      (HolderPotential.extFrontierFun Ω fun w ↦ μ_eq w)
    have hu_cont : Continuous u := (hvP μ_eq).1
    have hu_harm : InnerProductSpace.HarmonicOnNhd u (closure Ω)ᶜ :=
      (hvP μ_eq).2.1.mono (compl_subset_compl.mpr frontier_subset_closure)
    have hu_inf : HolderPotential.IsHarmonicAtInfinity u := (hvP μ_eq).2.2
    obtain ⟨hint, hint_eq⟩ := greenFirstIdentity_exterior_shell hn hα₀ hα₁ hΩ hR hcl hΩsh u
      (vMinusShell μ_eq) hu_harm hu_inf (hvMinus μ_eq)
    have hnd_sh : ∀ w : frontier Ω,
        HolderPotential.HarmonicClosureC1Holder.normalDerivCLM hΩsh (vMinusShell μ_eq)
          ⟨w.val, (HolderPotential.frontier_sdiff_closure_of_isC1Domain hBRc1 hΩc1 hcl).symm ▸
            Set.mem_union_right _ w.property⟩ = -μ_eq w := fun w ↦ by
      rw [singleLayerPotential_normalDeriv_shell_jump hn hα₀ hα₁ hΩ hR hcl hΩsh vMinusShell
        hvMinus μ_eq w]
      have hTw := congrArg (fun f : TauCeti.HolderSpace α (frontier Ω) ℝ ↦ f w) hT_μeq
      dsimp [T] at hTw
      simp only [sub_apply, smul_apply,
        ContinuousLinearMap.id_apply, TauCeti.HolderSpace.sub_apply,
        TauCeti.HolderSpace.smul_apply, TauCeti.HolderSpace.zero_apply, smul_eq_mul,
        hWstar] at hTw
      linarith
    have h_surf_eq : ∫ x, HolderPotential.extFrontierFun Ω (fun w ↦
          vMinusShell μ_eq ⟨w.val, frontier_subset_closure_sdiff_closure hΩ hcl w.property⟩) x *
          HolderPotential.extFrontierFun Ω (fun w ↦
            HolderPotential.HarmonicClosureC1Holder.normalDerivCLM hΩsh (vMinusShell μ_eq)
              ⟨w.val, (HolderPotential.frontier_sdiff_closure_of_isC1Domain hBRc1 hΩc1 hcl).symm ▸
                Set.mem_union_right _ w.property⟩) x
        ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω) =
        -∫ x, HolderPotential.extFrontierFun Ω (fun w ↦ μ_eq w) x
          ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω) := by
      rw [← integral_neg]
      refine integral_congr_ae ?_
      rw [EventuallyEq, TauCeti.PDE.euclideanSurfaceMeasure_def,
        ae_restrict_iff' isClosed_frontier.measurableSet]
      refine Filter.Eventually.of_forall fun y hy ↦ ?_
      rw [HolderPotential.extFrontierFun_of_mem _ hy, HolderPotential.extFrontierFun_of_mem _ hy,
        HolderPotential.extFrontierFun_of_mem _ hy,
        hvMinus μ_eq ⟨y, frontier_subset_closure_sdiff_closure hΩ hcl hy⟩,
        ← HolderPotential.singleLayerBoundaryOp_def, hμ_eq_V ⟨y, hy⟩, one_mul, hnd_sh ⟨y, hy⟩]
    have hI_pos : 0 < ∫ x in (closure Ω)ᶜ, ‖fderiv ℝ u x‖ ^ 2 := by
      have hI_nonneg : 0 ≤ ∫ x in (closure Ω)ᶜ, ‖fderiv ℝ u x‖ ^ 2 :=
        setIntegral_nonneg isClosed_closure.isOpen_compl.measurableSet fun _ _ ↦ sq_nonneg _
      refine lt_of_le_of_ne hI_nonneg fun hzero ↦ ?_
      have hcont_fd : ContinuousOn (fun x ↦ ‖fderiv ℝ u x‖ ^ 2) (closure Ω)ᶜ := fun x hx ↦
        (((hu_harm x hx).1.fderiv_right (m := 1)
          (by norm_num)).continuousAt.norm.pow 2).continuousWithinAt
      have hae_zero := (setIntegral_eq_zero_iff_of_nonneg_ae
        (Eventually.of_forall fun _ ↦ sq_nonneg _) hint).mp hzero.symm
      have hfd_zero : ∀ x ∈ (closure Ω)ᶜ, fderiv ℝ u x = 0 := fun x hx ↦ norm_eq_zero.mp
        (sq_eq_zero_iff.mp (Measure.eqOn_open_of_ae_eq hae_zero isClosed_closure.isOpen_compl
          hcont_fd continuousOn_const hx))
      let y₀ : EuclideanSpace ℝ (Fin n) := (R₀ + 1) • EuclideanSpace.single ⟨0, hn₀⟩ 1
      have hy₀_cb : y₀ ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) R₀)ᶜ := fun hcb ↦ by
        have := mem_closedBall_zero_iff.mp hcb
        simp [y₀, norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ R₀ + 1)] at this
        linarith
      have hy₀_compl : y₀ ∈ (closure Ω)ᶜ := fun hcl_m ↦ hy₀_cb (ball_subset_closedBall (hcl₀ hcl_m))
      obtain ⟨hfr_ne, hfr_sub⟩ := unbounded_compl_closure_component_frontier hΩ hy₀_compl
      let U := connectedComponentIn (closure Ω)ᶜ y₀
      obtain ⟨c, hc⟩ := (isClosed_closure.isOpen_compl.connectedComponentIn :
          IsOpen U).exists_is_const_of_fderiv_eq_zero isPreconnected_connectedComponentIn
        (fun z hz ↦ ((hu_harm z (connectedComponentIn_subset _ _ hz)).1.differentiableAt
          (by norm_num)).differentiableWithinAt)
        (fun z hz ↦ hfd_zero z (connectedComponentIn_subset _ _ hz))
      have hpc_ext := TauCeti.isPathConnected_compl_closedBall (by
        rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
        exact_mod_cast (by omega : 1 < n))
        (0 : EuclideanSpace ℝ (Fin n)) R₀
      have hsub_ext : (closedBall (0 : EuclideanSpace ℝ (Fin n)) R₀)ᶜ ⊆ U :=
        hpc_ext.isConnected.isPreconnected.subset_connectedComponentIn hy₀_cb
          fun _ hw hcl_m ↦ hw (ball_subset_closedBall (hcl₀ hcl_m))
      have hc0 : c = 0 := eq_zero_of_tendsto_zero_on_compl_closedBall hn₀ (hu_inf.tendsto_zero hn)
        hsub_ext hc
      obtain ⟨z₀, hz₀⟩ := hfr_ne
      have hz₀_0 : u z₀ = 0 := Set.EqOn.closure (fun x hx ↦ (hc x hx).trans hc0) hu_cont
        continuous_const hz₀.1
      have hz₀_1 : u z₀ = 1 := by
        have h1 := hμ_eq_V ⟨z₀, hfr_sub hz₀⟩
        rwa [HolderPotential.singleLayerBoundaryOp_def] at h1
      linarith
    linarith
  have hker_eq : LinearMap.ker T.toLinearMap = Submodule.span ℝ {μ_eq} := by
    apply le_antisymm
    · intro μ hμ
      rw [LinearMap.mem_ker] at hμ
      change T μ = 0 at hμ
      have hnd_zero : HolderPotential.HarmonicClosureC1Holder.normalDerivCLM hΩ (vPlus μ) = 0 := by
        apply TauCeti.HolderSpace.ext; intro z
        rw [hT_nd μ z, hμ, TauCeti.HolderSpace.zero_apply, neg_zero]
      obtain ⟨c, hc⟩ := harmonicClosureC1Holder_eq_const_of_normalDeriv_eq_zero hΩ hΩ_conn (vPlus μ)
        hnd_zero
      have hV_eq : Vop μ = Vop (c • μ_eq) := by
        rw [map_smul]
        apply HolderPotential.BoundaryC1Holder.ext; intro z
        rw [hVop μ z, HolderPotential.singleLayerBoundaryOp_def,
          ← hvPlus μ ⟨z.val, frontier_subset_closure z.property⟩,
          hc ⟨z.val, frontier_subset_closure z.property⟩,
          HolderPotential.BoundaryC1Holder.smul_apply, hVop μ_eq z, hμ_eq_V z, smul_eq_mul, mul_one]
      rw [Submodule.mem_span_singleton]
      exact ⟨c, (Vop.injective hV_eq).symm⟩
    · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
      exact hT_μeq
  have hrange_iff : ∀ g : TauCeti.HolderSpace α (frontier Ω) ℝ,
      g ∈ LinearMap.range T.toLinearMap ↔
        ∫ x, HolderPotential.extFrontierFun Ω (fun w ↦ g w) x
          ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω) = 0 := by
    intro g
    rw [LinearMap.mem_range, ← hL_apply g]
    refine ⟨fun ⟨μ, hμ⟩ ↦ by rw [← hμ]; exact hL_T_zero μ, fun hg0 ↦ ?_⟩
    let g₀ : TauCeti.HolderSpace α (frontier Ω) ℝ :=
      TauCeti.HolderSpace.constL (α := α) (X := frontier Ω) 1
    have hL_g₀ : 0 < L g₀ := by
      rw [hL_apply, show ∫ x, HolderPotential.extFrontierFun Ω (fun w ↦ g₀ w) x
          ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω) =
          (TauCeti.PDE.euclideanSurfaceMeasure Ω univ).toReal by
        have hg_one : ∫ x, HolderPotential.extFrontierFun Ω (fun w ↦ g₀ w) x
            ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω) =
            ∫ _, (1 : ℝ) ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω) := by
          refine integral_congr_ae ?_
          rw [EventuallyEq, TauCeti.PDE.euclideanSurfaceMeasure_def,
            ae_restrict_iff' isClosed_frontier.measurableSet]
          exact Filter.Eventually.of_forall fun y hy ↦ by
            rw [HolderPotential.extFrontierFun_of_mem _ hy]
            simp [g₀, TauCeti.HolderSpace.constL_apply]
        rw [hg_one, integral_const, smul_eq_mul, mul_one, MeasureTheory.Measure.real_def]]
      have hpos := TauCeti.PDE.euclideanSurfaceMeasure_frontier_pos_of_isBoundedLipschitzDomain
        hΩ.isBoundedLipschitzDomain hΩ.nonempty
      rw [TauCeti.PDE.euclideanSurfaceMeasure_univ]
      rw [TauCeti.PDE.euclideanSurfaceMeasure_apply Ω isClosed_frontier.measurableSet, inter_self]
        at hpos hfin
      exact ENNReal.toReal_pos hpos.ne' hfin.ne
    let Wpert : TauCeti.HolderSpace α (frontier Ω) ℝ →L[ℝ]
        TauCeti.HolderSpace α (frontier Ω) ℝ :=
      -(Wstar - L.smulRight g₀)
    have hWpert_comp : IsCompactOperator Wpert := by
      have hW_c := isCompactOperator_adjointDoubleLayerCLM hn hα₀ hα₁ hΩ Wstar hWstar
      have hL_c : IsCompactOperator (L.smulRight g₀) :=
        (isCompactOperator_of_locallyCompactSpace_dom L).continuous_comp
          (continuous_id.smul continuous_const)
      exact (hW_c.sub hL_c).neg
    let S : TauCeti.HolderSpace α (frontier Ω) ℝ →L[ℝ]
        TauCeti.HolderSpace α (frontier Ω) ℝ :=
      T + L.smulRight g₀
    have hS_eq : (2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ
        (TauCeti.HolderSpace α (frontier Ω) ℝ) + (1 : ℝ) • Wpert = S := by
      dsimp [S, T, Wpert]; rw [one_smul]; ext μ z; simp; ring
    have hFred := isFredholm_halfId_add_smul_adjointDoubleLayerCLM
      (E := TauCeti.HolderSpace α (frontier Ω) ℝ) (c := (2 : ℝ)⁻¹) (τ := 1)
      (by norm_num) hWpert_comp
    rw [hS_eq] at hFred
    have hS_inj : Function.Injective S := by
      rw [injective_iff_map_eq_zero]
      intro μ hμ
      have hL0 : L (S μ) = 0 := by rw [hμ, map_zero]
      dsimp [S] at hL0
      rw [add_apply, map_add, ContinuousLinearMap.smulRight_apply, map_smul, smul_eq_mul,
        hL_T_zero μ, zero_add] at hL0
      have hLμ : L μ = 0 := (mul_eq_zero.mp hL0).resolve_right hL_g₀.ne'
      have hTμ : T μ = 0 := by
        have := hμ; dsimp [S] at this
        rwa [add_apply, ContinuousLinearMap.smulRight_apply, hLμ,
          zero_smul, add_zero] at this
      have hμ_span : μ ∈ LinearMap.ker T.toLinearMap := by
        simpa [LinearMap.mem_ker] using hTμ
      rw [hker_eq, Submodule.mem_span_singleton] at hμ_span
      obtain ⟨c, rfl⟩ := hμ_span
      rw [map_smul, smul_eq_mul, hL_apply] at hLμ
      have hc0 : c = 0 := (mul_eq_zero.mp hLμ).resolve_right hL_μeq_neg.ne
      rw [hc0, zero_smul]
    obtain ⟨S_inv, hS_inv⟩ := hFred.1.isInvertible_of_injective_of_index_eq_zero hS_inj hFred.2
    let μ := S_inv.symm g
    have hSg : S μ = g := by
      rw [show S μ = S_inv μ by rw [← ContinuousLinearEquiv.coe_coe, hS_inv]]
      exact S_inv.apply_symm_apply g
    have hLμ : L μ = 0 := by
      have h1 := congrArg L hSg
      dsimp [S] at h1
      rw [add_apply, map_add, ContinuousLinearMap.smulRight_apply, map_smul, smul_eq_mul,
        hL_T_zero μ, zero_add, hg0] at h1
      exact (mul_eq_zero.mp h1).resolve_right hL_g₀.ne'
    refine ⟨μ, ?_⟩
    have := hSg; dsimp [S] at this
    rwa [add_apply, ContinuousLinearMap.smulRight_apply, hLμ, zero_smul,
      add_zero] at this
  exact ⟨Wstar, μ_eq, hWstar, hμ_eq_V, hL_μeq_neg, hker_eq, hrange_iff⟩

end AdjointKernelAndRange

/-! ### Non-Vacuity Witness on the Unit Ball in `ℝ³` -/

example :
    let B := Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1
    let α : ℝ≥0 := ⟨2⁻¹, by norm_num⟩
    ∃ (Vop : TauCeti.HolderSpace α (frontier B) ℝ ≃L[ℝ] HolderPotential.BoundaryC1Holder α B)
      (Wstar : TauCeti.HolderSpace α (frontier B) ℝ →L[ℝ] TauCeti.HolderSpace α (frontier B) ℝ)
      (μ_eq : TauCeti.HolderSpace α (frontier B) ℝ),
      μ_eq ≠ 0 ∧
      (∀ z : frontier B, Vop μ_eq z = 1) ∧
      ((2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ (TauCeti.HolderSpace α (frontier B) ℝ) -
        Wstar) μ_eq = 0 ∧
      (∫ x, HolderPotential.extFrontierFun B (fun w ↦ μ_eq w) x
        ∂(TauCeti.PDE.euclideanSurfaceMeasure B) < 0) ∧
      (∃ g : TauCeti.HolderSpace α (frontier B) ℝ, g ≠ 0 ∧
        g ∈ LinearMap.range (((2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ
          (TauCeti.HolderSpace α (frontier B) ℝ) - Wstar).toLinearMap)) := by
  intro B α
  have hα₀ : 0 < (α : ℝ) := by change (0 : ℝ) < 2⁻¹; norm_num
  have hα₁ : (α : ℝ) < 1 := by change (2⁻¹ : ℝ) < 1; norm_num
  have hB : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) B :=
    TauCeti.PDE.isBoundedCkHolderDomain_ball (by norm_num) le_rfl hα₀.le hα₁.le one_pos 0
  obtain ⟨Vop, hVop⟩ := singleLayerBoundaryOp_isomorphism (le_refl 3) hα₀ hα₁ hB
  obtain ⟨Wstar, μ_eq, _, hμV, hμ_int, hker, hrange⟩ :=
    adjointDoubleLayer_halfSub_kernel_range (le_refl 3) hα₀ hα₁ hB
      (convex_ball (0 : EuclideanSpace ℝ (Fin 3)) 1).isPreconnected
  have hμ_ne : μ_eq ≠ 0 := fun h ↦ by
    have h1 := hμV ⟨EuclideanSpace.single 0 1, by
      rw [frontier_ball _ one_ne_zero, mem_sphere_zero_iff_norm]; simp [PiLp.norm_single]⟩
    rw [h] at h1
    simp only [TauCeti.HolderSpace.zero_apply, HolderPotential.singleLayerBoundaryOp_def,
      HolderPotential.singleLayerPotential_def] at h1
    have h0 : ∫ y, HolderPotential.laplaceFundamentalSolution 3
        (EuclideanSpace.single 0 1 - y) *
          HolderPotential.extFrontierFun B (fun _ ↦ (0 : ℝ)) y
        ∂(TauCeti.PDE.euclideanSurfaceMeasure B) = 0 := by
      refine integral_eq_zero_of_ae ?_
      rw [EventuallyEq, TauCeti.PDE.euclideanSurfaceMeasure_def,
        ae_restrict_iff' isClosed_frontier.measurableSet]
      exact Filter.Eventually.of_forall fun y hy ↦ by
        rw [HolderPotential.extFrontierFun_of_mem _ hy, mul_zero, Pi.zero_apply]
    rw [h0] at h1
    norm_num at h1
  have hker_mem : ((2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ
      (TauCeti.HolderSpace α (frontier B) ℝ) - Wstar) μ_eq = 0 := by
    have hkm : μ_eq ∈ LinearMap.ker (((2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ
        (TauCeti.HolderSpace α (frontier B) ℝ) - Wstar).toLinearMap) := by
      rw [hker]; exact Submodule.subset_span rfl
    simpa [LinearMap.mem_ker] using hkm
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  have he₀_fr : e₀ ∈ frontier B := by
    rw [frontier_ball _ one_ne_zero, mem_sphere_zero_iff_norm]; simp [e₀, PiLp.norm_single]
  let φ₀ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ x 0
  have hφ₀_cd : ContDiffOn ℝ 1 φ₀ univ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).contDiff.contDiffOn
  have hK_fr := (HolderPotential.isC1Domain_of_isBoundedCkHolderDomain hB).isCompact_frontier
  obtain ⟨_, hCφ⟩ := hφ₀_cd.exists_holderOnWith_of_isOpen isOpen_univ
    (NNReal.coe_le_coe.mp hα₁.le) hK_fr (subset_univ _)
  let h₀ := TauCeti.HolderSpace.ofHolderOnWith (NNReal.coe_pos.mp hα₀) hK_fr.isBounded hCφ
  have hh₀ : ∀ z : frontier B, h₀ z = φ₀ z.val :=
    TauCeti.HolderSpace.ofHolderOnWith_apply (NNReal.coe_pos.mp hα₀) hK_fr.isBounded hCφ
  have hh₀_ne : h₀ ≠ 0 := fun h ↦ by
    have := congrArg (fun f : TauCeti.HolderSpace α (frontier B) ℝ ↦ f ⟨e₀, he₀_fr⟩) h
    rw [hh₀ ⟨e₀, he₀_fr⟩, TauCeti.HolderSpace.zero_apply] at this
    simp [φ₀, e₀] at this
  let F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun _ ↦ e₀
  have hF_div0 : ∀ x, MeasureTheory.fderivDivergence F x = 0 := fun x ↦
    MeasureTheory.fderivDivergence_const e₀ x
  have hGG := (gaussGreen_ckHolder hB (continuousOn_const : ContinuousOn F (closure B))
    (contDiffOn_const : ContDiffOn ℝ 1 F B) (B := 0)
    fun x _ ↦ by rw [hF_div0, abs_zero]).2.2
  have hh₀_int0 : ∫ x, HolderPotential.extFrontierFun B (fun w ↦ h₀ w) x
      ∂(TauCeti.PDE.euclideanSurfaceMeasure B) = 0 := by
    rw [setIntegral_congr_fun isOpen_ball.measurableSet (fun x _ ↦ hF_div0 x),
      integral_zero] at hGG
    rw [hGG]
    refine integral_congr_ae ?_
    rw [EventuallyEq, TauCeti.PDE.euclideanSurfaceMeasure_def,
      ae_restrict_iff' isClosed_frontier.measurableSet]
    refine Filter.Eventually.of_forall fun y hy ↦ ?_
    rw [HolderPotential.extFrontierFun_of_mem _ hy, hh₀ ⟨y, hy⟩,
      TauCeti.PDE.c1OutwardNormal_ball (by norm_num : 0 < 3) 0 one_pos hy,
      sub_zero, inv_one, one_smul]
    simp [e₀, φ₀, EuclideanSpace.inner_single_left]
  exact ⟨Vop, Wstar, μ_eq, hμ_ne, fun z ↦ (hVop μ_eq z).trans (hμV z), hker_mem, hμ_int,
    ⟨h₀, hh₀_ne, (hrange h₀).mpr hh₀_int0⟩⟩

end PaperLib.Analysis.PDE.SchauderLayerFoundation

end
