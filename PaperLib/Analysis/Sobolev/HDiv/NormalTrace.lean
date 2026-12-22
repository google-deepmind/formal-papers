/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.BoundaryTrace
public import PaperLib.Analysis.Sobolev.HDiv.Basic
public import PaperLib.NumericalAnalysis.FiniteElement.SaddlePoint.Basic
public import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix

import PaperLib.Analysis.Elasticity.BiotPoroelasticity
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Measurable
import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Analysis.PDE.DirichletProblem.Poincare
import TauCeti.Analysis.Sobolev.W1p.ContDiff
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Distributional Normal Traces, `H₀(div; Ω)`, Permeability Operators, and Mixed Darcy Flow

Distributional normal trace duality, zero-normal-trace spaces `H₀(div; Ω)` and `H_{0,Γ}(div; Ω)`,
uniformly SPD permeability operators `K⁻¹` and `K^{-1/2}`, mixed Darcy well-posedness, and
`B(0, 1)` separation and solution witnesses over `PaperLib.PDE.HDiv`.

## Main declarations

* `PaperLib.PDE.HDiv.normalTraceFunctional`, `PaperLib.PDE.norm_normalTraceFunctional_le`,
  `PaperLib.PDE.normalTraceFunctional_of_mem_w1p0Submodule`,
  `PaperLib.PDE.normalTraceFunctional_ofContDiffOn_eq_reducedBoundary`.
* `PaperLib.PDE.hDivZeroSubmodule`, `PaperLib.PDE.HDivZero`,
  `PaperLib.PDE.isClosed_hDivZeroSubmodule`, `PaperLib.PDE.hDivPartialZeroSubmodule`,
  `PaperLib.PDE.isClosed_hDivPartialZeroSubmodule`,
  `PaperLib.PDE.sobolevH10VecInclL_mem_hDivZeroSubmodule`.
* `PaperLib.PDE.IsUniformlySPDOn`, `PaperLib.PDE.invPermOp`, `PaperLib.PDE.invSqrtPermOp`,
  `PaperLib.PDE.inner_invPermOp_eq_inner_invSqrtPermOp`.
* `PaperLib.PDE.darcyFluxBilin`, `PaperLib.PDE.darcyDivBilin`,
  `PaperLib.PDE.existsUnique_mixedDarcy_of_div_subset`,
  `PaperLib.PDE.existsUnique_mixedDarcy_of_finiteDimensional`.
* `PaperLib.PDE.nontrivial_hDivZero`, `PaperLib.PDE.const_e0_not_mem_hDivZeroSubmodule_unitBall`,
  `PaperLib.PDE.isUniformlySPDOn_one`, `PaperLib.PDE.satisfiesInfSupWith_hDiv_l2_of_isBounded`,
  `PaperLib.PDE.existsUnique_mixedDarcy_unitBall_two`,
  `PaperLib.PDE.existsUnique_mixedDarcy_finiteDim_unitBall_two`.

## References

* Tameem Almani, Kundan Kumar, *Fixed stress splitting approach for contact problems in a porous
  medium*, arXiv:2407.13459 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace PaperLib.PDE

open PaperLib.Analysis.PDE

open Bornology MeasureTheory Metric Set TopologicalSpace TauCeti TauCeti.PDE
open PaperLib.Geometry.MeasureTheory
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace

/-! ### Section 1: Distributional Normal Trace Functional -/

section NormalTrace

variable {d : ℕ}

/-- Distributional normal trace functional `H(div; Ω) →L[ℝ] (W^{1,2}(Ω))^*` defined by
`⟨γ_n z, w⟩ = ⟪HDiv.value z, W1p.gradient w⟫_{L²} + ⟪HDiv.div z, W1p.value w⟫_{L²}`. -/
def HDiv.normalTraceFunctional (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    HDiv Ω →L[ℝ] StrongDual ℝ (W1p volume Ω 2) :=
  let iVec : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin d)) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) →L[ℝ] ℝ := innerSL ℝ
  let iSca : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) →L[ℝ]
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) →L[ℝ] ℝ := innerSL ℝ
  iVec.bilinearComp HDiv.valueL W1p.gradient + iSca.bilinearComp HDiv.divL W1p.value

/-- Definitional unfolding of `PaperLib.PDE.HDiv.normalTraceFunctional`. -/
theorem HDiv.normalTraceFunctional_def (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    HDiv.normalTraceFunctional Ω =
      (innerSL ℝ : Lp (EuclideanSpace ℝ (Fin d)) 2
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) →L[ℝ]
          Lp (EuclideanSpace ℝ (Fin d)) 2
            (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) →L[ℝ] ℝ).bilinearComp
        HDiv.valueL W1p.gradient +
        (innerSL ℝ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) →L[ℝ]
          Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) →L[ℝ] ℝ).bilinearComp
          HDiv.divL W1p.value := by rfl

@[simp, grind =]
theorem HDiv.normalTraceFunctional_apply (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (z : HDiv Ω) (w : W1p volume Ω 2) :
    HDiv.normalTraceFunctional Ω z w =
      ⟪HDiv.value z, W1p.gradient w⟫_ℝ + ⟪HDiv.div z, W1p.value w⟫_ℝ := by
  rw [HDiv.normalTraceFunctional_def]
  simp only [add_apply, ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply,
    HDiv.valueL_apply, HDiv.divL_apply]

/-- Operator-norm bound `‖HDiv.normalTraceFunctional Ω‖ ≤ 1`. -/
theorem norm_normalTraceFunctional_le (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    ‖HDiv.normalTraceFunctional Ω‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  rw [one_mul, HDiv.normalTraceFunctional_apply, Real.norm_eq_abs]
  have htri : |⟪HDiv.value z, W1p.gradient w⟫_ℝ + ⟪HDiv.div z, W1p.value w⟫_ℝ| ≤
      ‖HDiv.value z‖ * ‖W1p.gradient w‖ + ‖HDiv.div z‖ * ‖W1p.value w‖ :=
    (abs_add_le _ _).trans (add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _))
  refine htri.trans (le_of_sq_le_sq ?_ (mul_nonneg (norm_nonneg z) (norm_nonneg w)))
  have hcs : (‖HDiv.value z‖ * ‖W1p.gradient w‖ + ‖HDiv.div z‖ * ‖W1p.value w‖) ^ 2 ≤
      (‖HDiv.value z‖ ^ 2 + ‖HDiv.div z‖ ^ 2) * (‖W1p.value w‖ ^ 2 + ‖W1p.gradient w‖ ^ 2) := by
    nlinarith [sq_nonneg (‖HDiv.value z‖ * ‖W1p.value w‖ - ‖HDiv.div z‖ * ‖W1p.gradient w‖)]
  rwa [← norm_sq_hdiv_eq z, ← W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq w, ← mul_pow] at hcs

/-- The dual norm of the distributional normal trace is bounded by `‖z‖`. -/
theorem norm_normalTraceFunctional_apply_le {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (z : HDiv Ω) : ‖HDiv.normalTraceFunctional Ω z‖ ≤ ‖z‖ :=
  ((HDiv.normalTraceFunctional Ω).le_opNorm z).trans
    ((mul_le_mul_of_nonneg_right (norm_normalTraceFunctional_le Ω) (norm_nonneg z)).trans_eq
      (one_mul _))

/-- The distributional normal trace functional vanishes identically on `W^{1,2}_0(Ω)`. -/
theorem normalTraceFunctional_of_mem_w1p0Submodule {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (z : HDiv Ω) {w : W1p volume Ω 2} (hw : w ∈ w1p0Submodule volume Ω 2) :
    HDiv.normalTraceFunctional Ω z w = 0 := by
  refine w1p0Submodule_subset_of_isClosed (HDiv.normalTraceFunctional Ω z).isClosed_ker
    (fun φ ↦ ?_) hw
  rw [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    HDiv.normalTraceFunctional_apply, W1p.value_ofTestFunctionₗ, W1p.gradient_ofTestFunctionₗ]
  nth_rw 1 [real_inner_comm]; nth_rw 2 [real_inner_comm]
  exact HDiv.inner_gradientTestFunction_add_inner_testFunction_eq_zero z φ

/-- On bounded sets of locally finite perimeter `Ω` with `closure Ω ⊆ U`, the distributional normal
trace pairing of `C¹` fields `z` and `w` on `U` agrees with the reduced-boundary integral
`∫_{∂*Ω} w ⟨z, ν_Ω⟩ dℋ^{d-1}`. -/
theorem normalTraceFunctional_ofContDiffOn_eq_reducedBoundary
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : HasLocallyFinitePerimeterOn volume ⊤ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hU : IsOpen U) (hsub : closure (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆ U)
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv : ContDiffOn ℝ 1 v U) (hw : ContDiffOn ℝ 1 w U)
    {z : HDiv Ω} {u : W1p volume Ω 2}
    (hz : HDiv.value z =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] v)
    (hu : W1p.value u =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] w) :
    HDiv.normalTraceFunctional Ω z u =
      ∫ y in reducedBoundary volume ⊤ (Ω : Set (EuclideanSpace ℝ (Fin d))),
        w y * ⟪v y, outerNormal volume ⊤ (Ω : Set (EuclideanSpace ℝ (Fin d))) y⟫_ℝ ∂μHE[d - 1] := by
  have hK : IsCompact (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) := hΩ_bdd.isCompact_closure
  have hvL2 : MemLp v 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    (hv.continuousOn.mono hsub).memLp_restrict_of_subset_isCompact hK Ω.isOpen.measurableSet
      subset_closure 2
  have htr_cont : ContinuousOn (fun x ↦ traceCLM ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ v x)) U :=
    (traceCLM ℝ (EuclideanSpace ℝ (Fin d))).continuous.comp_continuousOn
      (hv.continuousOn_fderiv_of_isOpen hU le_rfl)
  have hdiv_cont : ContinuousOn (spatialDiv v) U := htr_cont.congr fun x hx ↦ by
    dsimp only; rw [traceCLM_apply]
    exact spatialDiv_eq_trace_fderiv
      ((hv.differentiableOn one_ne_zero x hx).differentiableAt (hU.mem_nhds hx))
  have hdivL2 : MemLp (spatialDiv v) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    (hdiv_cont.mono hsub).memLp_restrict_of_subset_isCompact hK Ω.isOpen.measurableSet
      subset_closure 2
  let z₀ : HDiv Ω := HDiv.ofContDiffOn hU (subset_closure.trans hsub) hv hvL2 hdivL2
  have hz_eq : z = z₀ := HDiv.ext_value <| Lp.ext <|
    hz.trans (HDiv.value_ofContDiffOn_ae hU (subset_closure.trans hsub) hv hvL2 hdivL2).symm
  have hz_div : HDiv.div z =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] spatialDiv v :=
    hz_eq ▸ HDiv.div_ofContDiffOn_ae hU (subset_closure.trans hsub) hv hvL2 hdivL2
  obtain ⟨u₀, hu₀_val, hu₀_grad⟩ :=
    W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact (mu := volume) (Omega := Ω) (p := 2)
      hU hw hK subset_closure hsub
  have hu_grad : W1p.gradient u =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] ∇ w :=
    (W1p.ext_value (Lp.ext (hu.trans hu₀_val.symm))) ▸ hu₀_grad
  have hinner1 : ⟪HDiv.value z, W1p.gradient u⟫_ℝ =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), ⟪spatialGrad w x, v x⟫_ℝ := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hz, hu_grad] with x hx1 hx2
    rw [hx1, hx2, spatialGrad_eq_gradient, real_inner_comm]
  have hinner2 : ⟪HDiv.div z, W1p.value u⟫_ℝ =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), w x * spatialDiv v x := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hz_div, hu] with x hx1 hx2; simp [hx1, hx2, RCLike.inner_apply]
  rw [HDiv.normalTraceFunctional_apply, hinner1, hinner2]
  exact Elasticity.integral_inner_spatialGrad_add_mul_spatialDiv hΩ hΩ_bdd hU hsub hw hv

end NormalTrace

/-! ### Section 2: Zero-Normal-Trace Subspaces `H₀(div; Ω)` and `H_{0,Γ}(div; Ω)` -/

section HDivZero

variable {d : ℕ}

/-- The closed subspace `H₀(div; Ω)` of fields in `H(div; Ω)` with vanishing distributional
normal trace on `∂Ω`, defined as `ker (HDiv.normalTraceFunctional Ω)`. -/
def hDivZeroSubmodule (Ω : Opens (EuclideanSpace ℝ (Fin d))) : Submodule ℝ (HDiv Ω) :=
  LinearMap.ker (HDiv.normalTraceFunctional Ω).toLinearMap

/-- Definitional unfolding of `PaperLib.PDE.hDivZeroSubmodule`. -/
theorem hDivZeroSubmodule_def (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    hDivZeroSubmodule Ω = LinearMap.ker (HDiv.normalTraceFunctional Ω).toLinearMap := by rfl

/-- The Hilbert space `H₀(div; Ω)` of divergence-integrable vector fields with zero normal trace. -/
abbrev HDivZero (Ω : Opens (EuclideanSpace ℝ (Fin d))) := hDivZeroSubmodule Ω

@[simp, grind =]
theorem mem_hDivZeroSubmodule_iff {Ω : Opens (EuclideanSpace ℝ (Fin d))} (z : HDiv Ω) :
    z ∈ hDivZeroSubmodule Ω ↔ HDiv.normalTraceFunctional Ω z = 0 := by rfl

/-- Pointwise variational characterization of membership in `H₀(div; Ω)`. -/
theorem mem_hDivZeroSubmodule_iff_forall {Ω : Opens (EuclideanSpace ℝ (Fin d))} (z : HDiv Ω) :
    z ∈ hDivZeroSubmodule Ω ↔ ∀ w : W1p volume Ω 2,
      ⟪HDiv.value z, W1p.gradient w⟫_ℝ + ⟪HDiv.div z, W1p.value w⟫_ℝ = 0 := by
  rw [mem_hDivZeroSubmodule_iff, ContinuousLinearMap.ext_iff]
  exact forall_congr' fun w ↦ by simp only [HDiv.normalTraceFunctional_apply, zero_apply]

/-- `hDivZeroSubmodule Ω` is norm-closed in `H(div; Ω)`. -/
theorem isClosed_hDivZeroSubmodule (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    IsClosed (hDivZeroSubmodule Ω : Set (HDiv Ω)) := (HDiv.normalTraceFunctional Ω).isClosed_ker

/-- `H₀(div; Ω)` is a complete real Hilbert space. -/
instance completeSpace_hDivZeroSubmodule (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    CompleteSpace (HDivZero Ω) := (isClosed_hDivZeroSubmodule Ω).completeSpace_coe

/-- Partial zero-normal-trace subspace `H_{0,Γ}(div; Ω)` of fields in `H(div; Ω)` whose normal
trace functional vanishes against every `w ∈ W^{1,2}(Ω)` vanishing on `∂Ω \ Γ`. -/
def hDivPartialZeroSubmodule (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Γ : Set (EuclideanSpace ℝ (Fin d))) : Submodule ℝ (HDiv Ω) :=
  ⨅ w : LinearMap.ker (partialBoundaryTraceL hd hΩ
      (frontier (Ω : Set (EuclideanSpace ℝ (Fin d))) \ Γ)).toLinearMap,
    LinearMap.ker ((HDiv.normalTraceFunctional Ω).flip (w : W1p volume Ω 2)).toLinearMap

/-- Definitional unfolding of `PaperLib.PDE.hDivPartialZeroSubmodule`. -/
theorem hDivPartialZeroSubmodule_def (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Γ : Set (EuclideanSpace ℝ (Fin d))) :
    hDivPartialZeroSubmodule hd hΩ Γ =
      ⨅ w : LinearMap.ker (partialBoundaryTraceL hd hΩ
          (frontier (Ω : Set (EuclideanSpace ℝ (Fin d))) \ Γ)).toLinearMap,
        LinearMap.ker ((HDiv.normalTraceFunctional Ω).flip (w : W1p volume Ω 2)).toLinearMap := by
  rfl

@[grind =]
theorem mem_hDivPartialZeroSubmodule_iff (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Γ : Set (EuclideanSpace ℝ (Fin d))) (z : HDiv Ω) :
    z ∈ hDivPartialZeroSubmodule hd hΩ Γ ↔
      ∀ w : W1p volume Ω 2,
        partialBoundaryTraceL hd hΩ (frontier (Ω : Set (EuclideanSpace ℝ (Fin d))) \ Γ) w = 0 →
          HDiv.normalTraceFunctional Ω z w = 0 := by
  rw [hDivPartialZeroSubmodule_def]
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.flip_apply]
  exact ⟨fun h w hw ↦ h ⟨w, hw⟩, fun h w ↦ h w.val w.property⟩

/-- `hDivPartialZeroSubmodule hd hΩ Γ` is norm-closed in `H(div; Ω)`. -/
theorem isClosed_hDivPartialZeroSubmodule (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Γ : Set (EuclideanSpace ℝ (Fin d))) :
    IsClosed (hDivPartialZeroSubmodule hd hΩ Γ : Set (HDiv Ω)) := by
  have hset : (hDivPartialZeroSubmodule hd hΩ Γ : Set (HDiv Ω)) =
      ⋂ w : LinearMap.ker (partialBoundaryTraceL hd hΩ
          (frontier (Ω : Set (EuclideanSpace ℝ (Fin d))) \ Γ)).toLinearMap,
        (LinearMap.ker ((HDiv.normalTraceFunctional Ω).flip (w : W1p volume Ω 2)).toLinearMap :
          Set (HDiv Ω)) := by ext z; simp [hDivPartialZeroSubmodule_def]
  exact hset ▸ isClosed_iInter fun w ↦ ((HDiv.normalTraceFunctional Ω).flip w.val).isClosed_ker

/-- `H_{0,Γ}(div; Ω)` is a complete real Hilbert space. -/
instance completeSpace_hDivPartialZeroSubmodule (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Γ : Set (EuclideanSpace ℝ (Fin d))) :
    CompleteSpace (hDivPartialZeroSubmodule hd hΩ Γ) :=
  (isClosed_hDivPartialZeroSubmodule hd hΩ Γ).completeSpace_coe

/-- Every field in `H₀(div; Ω)` belongs to `H_{0,Γ}(div; Ω)` for any boundary subset `Γ`. -/
theorem hDivZeroSubmodule_le_hDivPartialZeroSubmodule (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Γ : Set (EuclideanSpace ℝ (Fin d))) :
    hDivZeroSubmodule Ω ≤ hDivPartialZeroSubmodule hd hΩ Γ := by
  intro z hz; rw [mem_hDivPartialZeroSubmodule_iff]; intro w _
  rw [(mem_hDivZeroSubmodule_iff z).mp hz, zero_apply]

/-- Full-boundary specialization `Γ = ∂Ω`: `H_{0,∂Ω}(div; Ω) = H₀(div; Ω)`. -/
theorem hDivPartialZeroSubmodule_frontier_eq (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    hDivPartialZeroSubmodule hd hΩ (frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))) =
      hDivZeroSubmodule Ω := by
  refine le_antisymm ?_ (hDivZeroSubmodule_le_hDivPartialZeroSubmodule hd hΩ _)
  intro z hz; rw [mem_hDivZeroSubmodule_iff]; ext w; rw [zero_apply]
  refine (mem_hDivPartialZeroSubmodule_iff hd hΩ _ z).mp hz w ?_
  rw [Set.sdiff_self]; refine Lp.eq_zero_iff_ae_eq_zero.mpr (ae_iff.mpr ?_)
  exact le_antisymm
    ((measure_mono (subset_univ _)).trans_eq (by rw [Measure.restrict_apply_univ, measure_empty]))
    zero_le

/-- Empty-Dirichlet specialization `Γ = ∅`: `H_{0,∅}(div; Ω) = ⊤`. -/
theorem hDivPartialZeroSubmodule_empty_eq (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    hDivPartialZeroSubmodule hd hΩ ∅ = ⊤ := by
  ext z; simp only [mem_hDivPartialZeroSubmodule_iff, Submodule.mem_top, iff_true]
  intro w hw; rw [Set.sdiff_empty] at hw
  have hw0 : w ∈ w1p0Submodule volume Ω 2 := by
    rw [mem_w1p0Submodule_iff_frontierTraceEuclidL_eq_zero hd hΩ]
    have hmeas : (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict
          (frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))) =
        euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
      rw [euclideanSurfaceMeasure_def, Measure.restrict_restrict isClosed_frontier.measurableSet,
        inter_self]
    refine Lp.eq_zero_iff_ae_eq_zero.mpr ?_
    have hae := (partialBoundaryTraceL_ae_eq hd hΩ (frontier (Ω : Set _)) w).symm.trans
      (Lp.eq_zero_iff_ae_eq_zero.mp hw)
    rwa [hmeas] at hae
  exact normalTraceFunctional_of_mem_w1p0Submodule z hw0

/-- Integration by parts for `z ∈ H₀(div; Ω)` against any `w ∈ W^{1,2}(Ω)`. -/
theorem inner_hDiv_gradient_add_div_value_eq_zero_of_mem_hDivZero
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {z : HDiv Ω} (hz : z ∈ hDivZeroSubmodule Ω)
    (w : W1p volume Ω 2) :
    ⟪HDiv.value z, W1p.gradient w⟫_ℝ + ⟪HDiv.div z, W1p.value w⟫_ℝ = 0 :=
  (mem_hDivZeroSubmodule_iff_forall z).mp hz w

/-- Integration by parts for any `z ∈ H(div; Ω)` against any `w ∈ W^{1,2}_0(Ω)`. -/
theorem inner_hDiv_gradient_add_div_value_eq_zero_of_mem_w1p0
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (z : HDiv Ω) {w : W1p volume Ω 2}
    (hw : w ∈ w1p0Submodule volume Ω 2) :
    ⟪HDiv.value z, W1p.gradient w⟫_ℝ + ⟪HDiv.div z, W1p.value w⟫_ℝ = 0 := by
  simpa only [HDiv.normalTraceFunctional_apply] using
    normalTraceFunctional_of_mem_w1p0Submodule z hw

private lemma inner_w1p_value_partial_add_eq_zero_of_mem_w1p0
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (i : Fin d) {u₀ : W1p volume Ω 2}
    (hu₀ : u₀ ∈ w1p0Submodule volume Ω 2) (w : W1p volume Ω 2) :
    ⟪W1p.value u₀, w1pPartialDerivL i w⟫_ℝ + ⟪w1pPartialDerivL i u₀, W1p.value w⟫_ℝ = 0 := by
  have hcont : Continuous (fun v : W1p volume Ω 2 ↦
      ⟪W1p.value v, w1pPartialDerivL i w⟫_ℝ + ⟪w1pPartialDerivL i v, W1p.value w⟫_ℝ) :=
    ((W1p.value (mu := volume) (Omega := Ω) (p := 2)).continuous.inner
      continuous_const).add ((w1pPartialDerivL i).continuous.inner continuous_const)
  refine w1p0Submodule_subset_of_isClosed (isClosed_eq hcont continuous_const) (fun φ ↦ ?_) hu₀
  change ⟪W1p.value (W1p.ofTestFunctionₗ volume Ω 2 φ), w1pPartialDerivL i w⟫_ℝ +
      ⟪w1pPartialDerivL i (W1p.ofTestFunctionₗ volume Ω 2 φ), W1p.value w⟫_ℝ = 0
  rw [W1p.value_ofTestFunctionₗ]
  have h1 : ⟪testFunctionLp (mu := volume) (Omega := Ω) 2 φ, w1pPartialDerivL i w⟫_ℝ =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (φ : _ → ℝ) x *
        ⟪W1p.gradient w x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [testFunctionLp_apply_ae (mu := volume) (Omega := Ω) 2 φ,
      w1pPartialDerivL_apply_ae i w] with x hx1 hx2; simp [hx1, hx2, RCLike.inner_apply, mul_comm]
  have hgrad_ae : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      w1pPartialDerivL i (W1p.ofTestFunctionₗ volume Ω 2 φ) x =
        lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single i 1) := by
    filter_upwards [w1pPartialDerivL_apply_ae i (W1p.ofTestFunctionₗ volume Ω 2 φ),
      gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Ω) 2 φ] with x hx1 hx2
    rw [hx1, W1p.gradient_ofTestFunctionₗ, hx2,
      (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv,
      ← inner_gradient_left, EuclideanSpace.inner_single_right, one_mul, conj_trivial]
  have h2 : ⟪w1pPartialDerivL i (W1p.ofTestFunctionₗ volume Ω 2 φ), W1p.value w⟫_ℝ =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single i 1) *
          W1p.value w x := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hgrad_ae] with x hx; simp [hx, RCLike.inner_apply, mul_comm]
  have hline := ((W1p.hasWeakFDerivOn w).hasWeakLineDerivOn
    (EuclideanSpace.single i (1 : ℝ))).integral_lineDeriv_smul_eq_neg_integral_smul φ
  simp only [innerSL_apply_apply] at hline
  have hs1 := setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul
    (μ := volume) (w := (W1p.value w : _ → ℝ)) φ (EuclideanSpace.single i (1 : ℝ))
  have hs2 := setIntegral_smul_eq_integral_smul (μ := volume)
    (w := fun x ↦ ⟪W1p.gradient w x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ) φ
  simp only [smul_eq_mul] at hs1 hs2 hline
  rw [h1, h2, hs1, hs2, hline, add_neg_cancel]

private lemma inner_euclideanSpace_eq_sum (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪x, y⟫_ℝ = ∑ i : Fin d, x i * y i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]; simp only [star_trivial, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [mul_comm]

private lemma sobolevH1VecToHDivL_mem_hDivZeroSubmodule_of_mem_w1p0
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {u : SobolevH1Vec Ω}
    (hu : ∀ i : Fin d, u i ∈ w1p0Submodule volume Ω 2) :
    sobolevH1VecToHDivL u ∈ hDivZeroSubmodule Ω := by
  rw [mem_hDivZeroSubmodule_iff_forall]; intro w
  have hint : ∀ i : Fin d, Integrable
      (fun x ↦ W1p.value (u i) x * w1pPartialDerivL i w x)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := fun i ↦
    (Lp.memLp _).integrable_mul (Lp.memLp _)
  have hsum : ∑ i : Fin d, ⟪W1p.value (u i), w1pPartialDerivL i w⟫_ℝ =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ∑ i : Fin d, W1p.value (u i) x * w1pPartialDerivL i w x := by
    rw [integral_finsetSum Finset.univ fun i _ ↦ hint i]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [L2.inner_def]; refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [RCLike.inner_apply, starRingEnd_apply, star_trivial, mul_comm]
  have h1 : ⟪HDiv.value (sobolevH1VecToHDivL u), W1p.gradient w⟫_ℝ =
      ∑ i : Fin d, ⟪W1p.value (u i), w1pPartialDerivL i w⟫_ℝ := by
    refine Eq.trans ?_ hsum.symm
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [HDiv.value_sobolevH1VecToHDivL_ae u,
      ae_all_iff.2 fun i : Fin d ↦ w1pPartialDerivL_apply_ae i w] with x hx1 hx2
    rw [inner_euclideanSpace_eq_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hw_coord : W1p.gradient w x i =
        ⟪W1p.gradient w x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ := by
      rw [EuclideanSpace.inner_single_right, one_mul, conj_trivial]
    rw [hx1 i, hw_coord, ← hx2 i]
  have h2 : ⟪HDiv.div (sobolevH1VecToHDivL u), W1p.value w⟫_ℝ =
      ∑ i : Fin d, ⟪w1pPartialDerivL i (u i), W1p.value w⟫_ℝ := by
    rw [HDiv.div_sobolevH1VecToHDivL, sobolevDivL_apply, sum_inner]
  rw [h1, h2, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun i _ ↦ inner_w1p_value_partial_add_eq_zero_of_mem_w1p0 i (hu i) w

/-- Every zero-Dirichlet vector field `u ∈ H¹₀(Ω; ℝ^d)` has vanishing normal trace:
`sobolevH1VecToHDivL (sobolevH10VecInclL u) ∈ H₀(div; Ω)`. -/
theorem sobolevH10VecInclL_mem_hDivZeroSubmodule {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (u : SobolevH10Vec Ω) :
    sobolevH1VecToHDivL (sobolevH10VecInclL u) ∈ hDivZeroSubmodule Ω :=
  sobolevH1VecToHDivL_mem_hDivZeroSubmodule_of_mem_w1p0 fun i ↦ by
    rw [sobolevH10VecInclL_apply]; exact (u i).property

end HDivZero

/-! ### Section 3: Uniformly SPD Permeability Operators `K⁻¹` and `K^{-1/2}` -/

section PermeabilityOps

open scoped Matrix

variable {d : ℕ}

private lemma toEuclideanLin_one_apply (v : EuclideanSpace ℝ (Fin d)) :
    (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin v = v := by ext i; simp

private lemma toEuclideanLin_mul_apply (A B : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    A.toEuclideanLin (B.toEuclideanLin v) = (A * B).toEuclideanLin v := by
  ext i; change (A *ᵥ (B *ᵥ v.ofLp)) i = ((A * B) *ᵥ v.ofLp) i; rw [Matrix.mulVec_mulVec]

/-- Uniformly symmetric positive definite permeability tensor field `K : ℝ^d → M_{d×d}(ℝ)`
on `Ω` with spectral bounds `0 < kMin ≤ kMax` and `AEStronglyMeasurable K (volume.restrict Ω)`. -/
def IsUniformlySPDOn (Ω : Set (EuclideanSpace ℝ (Fin d))) (kMin kMax : ℝ)
    (K : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  0 < kMin ∧ kMin ≤ kMax ∧ AEStronglyMeasurable K (volume.restrict Ω) ∧
    ∀ x ∈ Ω, (K x).IsSymm ∧
      ∀ v : EuclideanSpace ℝ (Fin d),
        kMin * ‖v‖ ^ 2 ≤ ⟪v, (K x).toEuclideanLin v⟫_ℝ ∧
          ⟪v, (K x).toEuclideanLin v⟫_ℝ ≤ kMax * ‖v‖ ^ 2

/-- Definitional unfolding of `PaperLib.PDE.IsUniformlySPDOn`. -/
theorem isUniformlySPDOn_def (Ω : Set (EuclideanSpace ℝ (Fin d))) (kMin kMax : ℝ)
    (K : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) :
    IsUniformlySPDOn Ω kMin kMax K =
      (0 < kMin ∧ kMin ≤ kMax ∧ AEStronglyMeasurable K (volume.restrict Ω) ∧
        ∀ x ∈ Ω, (K x).IsSymm ∧
          ∀ v : EuclideanSpace ℝ (Fin d),
            kMin * ‖v‖ ^ 2 ≤ ⟪v, (K x).toEuclideanLin v⟫_ℝ ∧
              ⟪v, (K x).toEuclideanLin v⟫_ℝ ≤ kMax * ‖v‖ ^ 2) := by rfl

@[grind =]
theorem isUniformlySPDOn_iff {Ω : Set (EuclideanSpace ℝ (Fin d))} {kMin kMax : ℝ}
    {K : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} :
    IsUniformlySPDOn Ω kMin kMax K ↔
      0 < kMin ∧ kMin ≤ kMax ∧ AEStronglyMeasurable K (volume.restrict Ω) ∧
        ∀ x ∈ Ω, (K x).IsSymm ∧
          ∀ v : EuclideanSpace ℝ (Fin d),
            kMin * ‖v‖ ^ 2 ≤ ⟪v, (K x).toEuclideanLin v⟫_ℝ ∧
              ⟪v, (K x).toEuclideanLin v⟫_ℝ ≤ kMax * ‖v‖ ^ 2 := by rfl

namespace IsUniformlySPDOn

variable {Ω : Set (EuclideanSpace ℝ (Fin d))} {kMin kMax : ℝ}
  {K : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

/-- Lower ellipticity constant positivity `0 < kMin`. -/
theorem kMin_pos (hK : IsUniformlySPDOn Ω kMin kMax K) : 0 < kMin := hK.1

/-- Upper ellipticity constant positivity `0 < kMax`. -/
theorem kMax_pos (hK : IsUniformlySPDOn Ω kMin kMax K) : 0 < kMax := lt_of_lt_of_le hK.1 hK.2.1

/-- Pointwise symmetry `(K x).IsSymm` for `x ∈ Ω`. -/
theorem isSymm_at_mem (hK : IsUniformlySPDOn Ω kMin kMax K) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ Ω) : (K x).IsSymm := (hK.2.2.2 x hx).1

/-- Pointwise positive definiteness `(K x).PosDef` for `x ∈ Ω`. -/
theorem posDef_at_mem (hK : IsUniformlySPDOn Ω kMin kMax K) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ Ω) : (K x).PosDef := by
  have hherm : (K x).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hK.isSymm_at_mem hx
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hherm fun v hv ↦ ?_
  let u : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 v
  have hu : u ≠ 0 := fun h0 ↦
    hv (by ext i; exact congrArg (fun w : EuclideanSpace ℝ (Fin d) ↦ w i) h0)
  have hpos : 0 < kMin * ‖u‖ ^ 2 := mul_pos hK.1 (sq_pos_of_pos (norm_pos_iff.mpr hu))
  have hid : ⟪u, (K x).toEuclideanLin u⟫_ℝ = star v ⬝ᵥ (K x *ᵥ v) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; rfl
  exact hpos.trans_le (((hK.2.2.2 x hx).2 u).1.trans_eq hid)

/-- Pointwise positive definiteness of `(K x)⁻¹` for `x ∈ Ω`. -/
theorem inv_posDef_at_mem (hK : IsUniformlySPDOn Ω kMin kMax K) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ Ω) : (K x)⁻¹.PosDef := (hK.posDef_at_mem hx).inv

/-- Spectral bounds `kMin ≤ λ_i(K x) ≤ kMax` for every eigenvalue index `i : Fin d` at `x ∈ Ω`. -/
theorem eigenvalues_bounds_at_mem (hK : IsUniformlySPDOn Ω kMin kMax K)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) (i : Fin d) :
    kMin ≤ (hK.posDef_at_mem hx).1.eigenvalues i ∧
      (hK.posDef_at_mem hx).1.eigenvalues i ≤ kMax := by
  let hA := hK.posDef_at_mem hx; let u := hA.1.eigenvectorBasis i
  have hu_norm : ‖u‖ = 1 := hA.1.eigenvectorBasis.orthonormal.1 i
  have hlin : (K x).toEuclideanLin u = (hA.1.eigenvalues i) • u :=
    WithLp.ofLp_injective 2 (hA.1.mulVec_eigenvectorBasis i)
  have hinner : ⟪u, (K x).toEuclideanLin u⟫_ℝ = hA.1.eigenvalues i := by
    rw [hlin, real_inner_smul_right, real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one]
  simpa [hu_norm, hinner] using (hK.2.2.2 x hx).2 u

/-- Spectral bounds `kMax⁻¹ ≤ λ_i((K x)⁻¹) ≤ kMin⁻¹` for every eigenvalue index `i : Fin d`
at `x ∈ Ω`. -/
theorem inv_eigenvalues_bounds_at_mem (hK : IsUniformlySPDOn Ω kMin kMax K)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) (i : Fin d) :
    kMax⁻¹ ≤ (hK.inv_posDef_at_mem hx).1.eigenvalues i ∧
      (hK.inv_posDef_at_mem hx).1.eigenvalues i ≤ kMin⁻¹ := by
  let hA := hK.posDef_at_mem hx; let hAi := hK.inv_posDef_at_mem hx
  let μ := hAi.1.eigenvalues i; have hμ : 0 < μ := hAi.eigenvalues_pos i
  let u := hAi.1.eigenvectorBasis i
  have hu_norm : ‖u‖ = 1 := hAi.1.eigenvectorBasis.orthonormal.1 i
  have heig : (K x)⁻¹ *ᵥ u.ofLp = μ • u.ofLp := hAi.1.mulVec_eigenvectorBasis i
  have hKu : (K x).toEuclideanLin u = μ⁻¹ • u := by
    apply WithLp.ofLp_injective 2
    have hmul : (K x) *ᵥ ((K x)⁻¹ *ᵥ u.ofLp) = u.ofLp := by
      rw [Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv (K x) (isUnit_iff_ne_zero.mpr hA.det_pos.ne'), Matrix.one_mulVec]
    rw [heig, Matrix.mulVec_smul] at hmul
    have hsm : μ⁻¹ • (μ • ((K x) *ᵥ u.ofLp)) = μ⁻¹ • u.ofLp := congrArg (μ⁻¹ • ·) hmul
    rwa [smul_smul, inv_mul_cancel₀ hμ.ne', one_smul] at hsm
  have hinner : ⟪u, (K x).toEuclideanLin u⟫_ℝ = μ⁻¹ := by
    rw [hKu, real_inner_smul_right, real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one]
  have hbounds := (hK.2.2.2 x hx).2 u; rw [hinner, hu_norm, one_pow, mul_one, mul_one] at hbounds
  exact ⟨by simpa only [inv_inv] using (inv_le_inv₀ hK.kMax_pos (inv_pos.mpr hμ)).mpr hbounds.2,
    by simpa only [inv_inv] using (inv_le_inv₀ (inv_pos.mpr hμ) hK.1).mpr hbounds.1⟩

section SqrtBounds

open scoped MatrixOrder Matrix.Norms.L2Operator

/-- Pointwise quadratic bounds `kMax⁻¹ ‖w‖² ≤ ‖(K x)^{-1/2} w‖² ≤ kMin⁻¹ ‖w‖²` for `x ∈ Ω`. -/
theorem norm_invSqrt_toEuclideanLin_sq_bounds_at_mem (hK : IsUniformlySPDOn Ω kMin kMax K)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) (w : EuclideanSpace ℝ (Fin d)) :
    kMax⁻¹ * ‖w‖ ^ 2 ≤ ‖(hK.posDef_at_mem hx).invSqrt.toEuclideanLin w‖ ^ 2 ∧
      ‖(hK.posDef_at_mem hx).invSqrt.toEuclideanLin w‖ ^ 2 ≤ kMin⁻¹ * ‖w‖ ^ 2 := by
  let hA := hK.posDef_at_mem hx; let y := hA.invSqrt.toEuclideanLin w
  have hw_eq : (CFC.sqrt (K x)).toEuclideanLin y = w := by
    dsimp only [y]; rw [toEuclideanLin_mul_apply, hA.sqrt_mul_invSqrt, toEuclideanLin_one_apply]
  have hsqrt_symm : (CFC.sqrt (K x)).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (K x))).isHermitian
  have hnorm_w : ‖w‖ ^ 2 = ⟪y, (K x).toEuclideanLin y⟫_ℝ := by
    calc ‖w‖ ^ 2 = ⟪w, w⟫_ℝ := (real_inner_self_eq_norm_sq w).symm
      _ = ⟪(CFC.sqrt (K x)).toEuclideanLin y, (CFC.sqrt (K x)).toEuclideanLin y⟫_ℝ := by rw [hw_eq]
      _ = ⟪y, (CFC.sqrt (K x)).toEuclideanLin ((CFC.sqrt (K x)).toEuclideanLin y)⟫_ℝ := by
        rw [Matrix.isSymmetric_toEuclideanLin_iff.mpr hsqrt_symm]
      _ = ⟪y, (K x).toEuclideanLin y⟫_ℝ := by
        rw [toEuclideanLin_mul_apply, CFC.sqrt_mul_sqrt_self (K x) hA.posSemidef.nonneg]
  have hy_bounds := (hK.2.2.2 x hx).2 y; rw [← hnorm_w] at hy_bounds
  exact ⟨(inv_mul_le_iff₀ hK.kMax_pos).mpr hy_bounds.2, (le_inv_mul_iff₀ hK.1).mpr hy_bounds.1⟩

end SqrtBounds

/-- Pointwise inner-product factorization `⟪(K x)⁻¹ v, w⟫ = ⟪(K x)^{-1/2} v, (K x)^{-1/2} w⟫`. -/
theorem inner_inv_toEuclideanLin_eq_inner_invSqrt (hK : IsUniformlySPDOn Ω kMin kMax K)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) (v w : EuclideanSpace ℝ (Fin d)) :
    ⟪(K x)⁻¹.toEuclideanLin v, w⟫_ℝ =
      ⟪(hK.posDef_at_mem hx).invSqrt.toEuclideanLin v,
        (hK.posDef_at_mem hx).invSqrt.toEuclideanLin w⟫_ℝ := by
  let hA := hK.posDef_at_mem hx
  have hherm : hA.invSqrt.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hA.isSymm_invSqrt
  rw [← Matrix.isSymmetric_toEuclideanLin_iff.mpr hherm, toEuclideanLin_mul_apply,
    hA.invSqrt_mul_invSqrt]

/-- Pointwise operator-norm bound `‖(K x)⁻¹ w‖ ≤ kMin⁻¹ ‖w‖` for `x ∈ Ω`. -/
theorem norm_inv_toEuclideanLin_le_at_mem (hK : IsUniformlySPDOn Ω kMin kMax K)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) (w : EuclideanSpace ℝ (Fin d)) :
    ‖(K x)⁻¹.toEuclideanLin w‖ ≤ kMin⁻¹ * ‖w‖ := by
  let u := (K x)⁻¹.toEuclideanLin w
  have hKu : (K x).toEuclideanLin u = w := by
    dsimp only [u]; rw [toEuclideanLin_mul_apply,
      Matrix.mul_nonsing_inv (K x) (isUnit_iff_ne_zero.mpr (hK.posDef_at_mem hx).det_pos.ne'),
      toEuclideanLin_one_apply]
  have hlow := ((hK.2.2.2 x hx).2 u).1; rw [hKu] at hlow
  have hcs : kMin * ‖u‖ ^ 2 ≤ ‖u‖ * ‖w‖ :=
    hlow.trans ((le_abs_self _).trans (abs_real_inner_le_norm u w))
  by_cases hu0 : ‖u‖ = 0
  · rw [hu0]; exact mul_nonneg (inv_nonneg.mpr hK.1.le) (norm_nonneg w)
  · have hpos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu0)
    exact (le_inv_mul_iff₀ hK.1).mpr (by nlinarith)

end IsUniformlySPDOn

private lemma measurable_matrix_inv {d : ℕ} :
    Measurable (Inv.inv : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ) := by
  have heq : (Inv.inv : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ) =
      fun A ↦ (A.det)⁻¹ • A.adjugate := by ext A i j; rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [heq]
  exact (measurable_inv.comp continuous_id.matrix_det.measurable).smul
    continuous_id.matrix_adjugate.measurable

private lemma measurable_cfc_sqrt_matrix {d : ℕ} :
    Measurable (fun A : Matrix (Fin d) (Fin d) ℝ ↦
      by open scoped MatrixOrder Matrix.Norms.L2Operator in exact CFC.sqrt A) := by
  open scoped MatrixOrder Matrix.Norms.L2Operator in exact CFC.measurable_sqrt

private lemma aestronglyMeasurable_matrix_apply {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hM : AEMeasurable M (volume.restrict Ω))
    (z : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict Ω)) :
    AEStronglyMeasurable (fun x ↦ (M x).toEuclideanLin (z x)) (volume.restrict Ω) := by
  have hpair : AEMeasurable (fun x ↦ (M x, (z x).ofLp)) (volume.restrict Ω) :=
    hM.prodMk ((PiLp.continuous_ofLp 2 _).measurable.comp_aemeasurable
      (Lp.memLp z).aestronglyMeasurable.aemeasurable)
  have hmul : Measurable (fun p : Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ) ↦
      WithLp.toLp 2 (p.1 *ᵥ p.2)) :=
    ((PiLp.continuous_toLp 2 _).comp
      (Continuous.matrix_mulVec continuous_fst continuous_snd)).measurable
  exact (hmul.comp_aemeasurable hpair).aestronglyMeasurable

private lemma memLp_matrix_apply {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hM : AEMeasurable M (volume.restrict Ω)) {C : ℝ}
    (hbound : ∀ᵐ x ∂volume.restrict Ω, ∀ v : EuclideanSpace ℝ (Fin d),
      ‖(M x).toEuclideanLin v‖ ≤ C * ‖v‖)
    (z : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict Ω)) :
    MemLp (fun x ↦ (M x).toEuclideanLin (z x)) 2 (volume.restrict Ω) :=
  MemLp.mono' ((Lp.memLp z).norm.const_mul C) (aestronglyMeasurable_matrix_apply hM z)
    (hbound.mono fun _ hx ↦ hx (z _))

private def matrixPointwiseLpL {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (hM : AEMeasurable M (volume.restrict Ω)) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ᵐ x ∂volume.restrict Ω, ∀ v : EuclideanSpace ℝ (Fin d),
      ‖(M x).toEuclideanLin v‖ ≤ C * ‖v‖) :
    Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict Ω) →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict Ω) :=
  LinearMap.mkContinuous
    { toFun := fun z ↦ (memLp_matrix_apply hM hbound z).toLp _
      map_add' := fun z₁ z₂ ↦ Lp.ext <| by
        filter_upwards [(memLp_matrix_apply hM hbound (z₁ + z₂)).coeFn_toLp,
          (memLp_matrix_apply hM hbound z₁).coeFn_toLp,
          (memLp_matrix_apply hM hbound z₂).coeFn_toLp,
          Lp.coeFn_add (memLp_matrix_apply hM hbound z₁).toLp
            (memLp_matrix_apply hM hbound z₂).toLp,
          Lp.coeFn_add z₁ z₂] with x hx0 hx1 hx2 hxadd1 hxadd2
        rw [hx0, hxadd1, Pi.add_apply, hx1, hx2, hxadd2, Pi.add_apply, map_add]
      map_smul' := fun c z ↦ Lp.ext <| by
        simp only [RingHom.id_apply]
        filter_upwards [(memLp_matrix_apply hM hbound (c • z)).coeFn_toLp,
          (memLp_matrix_apply hM hbound z).coeFn_toLp,
          Lp.coeFn_smul c (memLp_matrix_apply hM hbound z).toLp,
          Lp.coeFn_smul c z] with x hx0 hx1 hxs1 hxs2
        rw [hx0, hxs1, Pi.smul_apply, hx1, hxs2, Pi.smul_apply, map_smul] }
    C fun z ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; rw [Lp.norm_toLp]
      have hle := eLpNorm_mono_ae_real (p := 2) (aestronglyMeasurable_matrix_apply hM z)
        (hbound.mono fun x hx ↦ hx (z x))
      refine (ENNReal.toReal_mono ((Lp.memLp z).norm.const_mul C).eLpNorm_ne_top hle).trans_eq ?_
      change (eLpNorm (C • fun x ↦ ‖z x‖) 2 (volume.restrict Ω)).toReal = _
      rw [eLpNorm_const_smul, ENNReal.toReal_mul, Real.eNorm_of_nonneg hC, ENNReal.toReal_ofReal hC,
        eLpNorm_norm _ (Lp.memLp z).aestronglyMeasurable, ← Lp.norm_def]

private lemma coeFn_matrixPointwiseLpL {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (hM : AEMeasurable M (volume.restrict Ω)) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ᵐ x ∂volume.restrict Ω, ∀ v : EuclideanSpace ℝ (Fin d),
      ‖(M x).toEuclideanLin v‖ ≤ C * ‖v‖)
    (z : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict Ω)) :
    ∀ᵐ x ∂volume.restrict Ω,
      matrixPointwiseLpL M hM hC hbound z x = (M x).toEuclideanLin (z x) :=
  (memLp_matrix_apply hM hbound z).coeFn_toLp

section InvOp

open scoped Matrix.Norms.L2Operator

/-- Continuous linear inverse-permeability operator `z ↦ (x ↦ (K x)⁻¹ z(x))` on `L²(Ω; ℝ^d)`. -/
def invPermOp {Ω : Set (EuclideanSpace ℝ (Fin d))} {kMin kMax : ℝ}
    {K : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hK : IsUniformlySPDOn Ω kMin kMax K) (hΩ : MeasurableSet Ω) :
    Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict Ω) →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict Ω) :=
  matrixPointwiseLpL (fun x ↦ (K x)⁻¹)
    (measurable_matrix_inv.comp_aemeasurable hK.2.2.1.aemeasurable)
    (inv_nonneg.mpr hK.1.le)
    ((ae_restrict_mem hΩ).mono fun _ hx v ↦ hK.norm_inv_toEuclideanLin_le_at_mem hx v)

/-- Almost everywhere on `Ω`, `invPermOp` acts pointwise as `(K x)⁻¹.toEuclideanLin`. -/
theorem invPermOp_apply_ae {Ω : Set (EuclideanSpace ℝ (Fin d))} {kMin kMax : ℝ}
    {K : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hK : IsUniformlySPDOn Ω kMin kMax K) (hΩ : MeasurableSet Ω)
    (z : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict Ω)) :
    ∀ᵐ x ∂volume.restrict Ω, invPermOp hK hΩ z x = (K x)⁻¹.toEuclideanLin (z x) :=
  coeFn_matrixPointwiseLpL _ _ _ _ z

/-- Operator-norm bound `‖invPermOp hK hΩ‖ ≤ kMin⁻¹`. -/
theorem norm_invPermOp_le {Ω : Set (EuclideanSpace ℝ (Fin d))} {kMin kMax : ℝ}
    {K : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hK : IsUniformlySPDOn Ω kMin kMax K) (hΩ : MeasurableSet Ω) :
    ‖invPermOp hK hΩ‖ ≤ kMin⁻¹ := by
  rw [invPermOp, matrixPointwiseLpL]
  exact LinearMap.mkContinuous_norm_le _ (inv_nonneg.mpr hK.1.le) _

end InvOp

section InvSqrtOp

open scoped MatrixOrder Matrix.Norms.L2Operator

private lemma norm_invSqrt_bound_ae {Ω : Set (EuclideanSpace ℝ (Fin d))} {kMin kMax : ℝ}
    {K : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hK : IsUniformlySPDOn Ω kMin kMax K) (hΩ : MeasurableSet Ω) :
    ∀ᵐ x ∂volume.restrict Ω, ∀ v : EuclideanSpace ℝ (Fin d),
      ‖(CFC.sqrt (K x))⁻¹.toEuclideanLin v‖ ≤ Real.sqrt kMin⁻¹ * ‖v‖ :=
  (ae_restrict_mem hΩ).mono fun _ hx v ↦ by
    rw [← (hK.posDef_at_mem hx).invSqrt_def]
    have hle := Real.sqrt_le_sqrt (hK.norm_invSqrt_toEuclideanLin_sq_bounds_at_mem hx v).2
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (inv_nonneg.mpr hK.1.le),
      Real.sqrt_sq (norm_nonneg _)] at hle

/-- Continuous linear inverse-square-root permeability operator `z ↦ (x ↦ (K x)^{-1/2} z(x))`
on `L²(Ω; ℝ^d)`, built via `Matrix.PosDef.invSqrt` and `CFC.measurable_sqrt`. -/
def invSqrtPermOp {Ω : Set (EuclideanSpace ℝ (Fin d))} {kMin kMax : ℝ}
    {K : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hK : IsUniformlySPDOn Ω kMin kMax K) (hΩ : MeasurableSet Ω) :
    Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict Ω) →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict Ω) :=
  matrixPointwiseLpL (fun x ↦ (CFC.sqrt (K x))⁻¹)
    ((measurable_matrix_inv.comp measurable_cfc_sqrt_matrix).comp_aemeasurable
      hK.2.2.1.aemeasurable) (Real.sqrt_nonneg _) (norm_invSqrt_bound_ae hK hΩ)

/-- Almost everywhere on `Ω`, `invSqrtPermOp` acts pointwise by `Matrix.PosDef.invSqrt`. -/
theorem invSqrtPermOp_apply_ae {Ω : Set (EuclideanSpace ℝ (Fin d))} {kMin kMax : ℝ}
    {K : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hK : IsUniformlySPDOn Ω kMin kMax K) (hΩ : MeasurableSet Ω)
    (z : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict Ω)) :
    ∀ᵐ x ∂volume.restrict Ω, ∀ hx : x ∈ Ω,
      invSqrtPermOp hK hΩ z x = (hK.posDef_at_mem hx).invSqrt.toEuclideanLin (z x) :=
  (coeFn_matrixPointwiseLpL (fun x ↦ (CFC.sqrt (K x))⁻¹)
    ((measurable_matrix_inv.comp measurable_cfc_sqrt_matrix).comp_aemeasurable
      hK.2.2.1.aemeasurable) (Real.sqrt_nonneg _) (norm_invSqrt_bound_ae hK hΩ) z).mono
    fun _ hx hxΩ ↦ by rw [invSqrtPermOp, hx, (hK.posDef_at_mem hxΩ).invSqrt_def]

end InvSqrtOp

/-- Exact self-adjoint square-root factorization
`⟪K⁻¹ z, q⟫_{L²} = ⟪K^{-1/2} z, K^{-1/2} q⟫_{L²}`. -/
theorem inner_invPermOp_eq_inner_invSqrtPermOp {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {kMin kMax : ℝ} {K : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hK : IsUniformlySPDOn Ω kMin kMax K) (hΩ : MeasurableSet Ω)
    (z q : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict Ω)) :
    ⟪invPermOp hK hΩ z, q⟫_ℝ = ⟪invSqrtPermOp hK hΩ z, invSqrtPermOp hK hΩ q⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem hΩ, invPermOp_apply_ae hK hΩ z, invSqrtPermOp_apply_ae hK hΩ z,
    invSqrtPermOp_apply_ae hK hΩ q] with x hxΩ h1 h2 h3
  rw [h1, h2 hxΩ, h3 hxΩ]; exact hK.inner_inv_toEuclideanLin_eq_inner_invSqrt hxΩ (z x) (q x)

/-- Symmetry of the `K⁻¹` `L²` inner product pairing: `⟪K⁻¹ z, q⟫ = ⟪z, K⁻¹ q⟫`. -/
theorem inner_invPermOp_symm {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {kMin kMax : ℝ} {K : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hK : IsUniformlySPDOn Ω kMin kMax K) (hΩ : MeasurableSet Ω)
    (z q : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict Ω)) :
    ⟪invPermOp hK hΩ z, q⟫_ℝ = ⟪z, invPermOp hK hΩ q⟫_ℝ := by
  rw [inner_invPermOp_eq_inner_invSqrtPermOp, real_inner_comm,
    ← inner_invPermOp_eq_inner_invSqrtPermOp, real_inner_comm]

/-- Coercivity lower bound `kMax⁻¹ ‖z‖² ≤ ‖K^{-1/2} z‖²`. -/
theorem kMax_inv_mul_norm_sq_le_norm_invSqrtPermOp_sq {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {kMin kMax : ℝ} {K : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hK : IsUniformlySPDOn Ω kMin kMax K) (hΩ : MeasurableSet Ω)
    (z : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict Ω)) :
    kMax⁻¹ * ‖z‖ ^ 2 ≤ ‖invSqrtPermOp hK hΩ z‖ ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq z, ← Lp.integral_norm_sq_eq_norm_sq (invSqrtPermOp hK hΩ z),
    ← integral_const_mul]
  refine integral_mono_ae ((Lp.memLp z).norm.integrable_sq.const_mul _)
    ((Lp.memLp (invSqrtPermOp hK hΩ z)).norm.integrable_sq) ?_
  filter_upwards [ae_restrict_mem hΩ, invSqrtPermOp_apply_ae hK hΩ z] with x hxΩ hx
  rw [hx hxΩ]; exact (hK.norm_invSqrt_toEuclideanLin_sq_bounds_at_mem hxΩ (z x)).1

/-- Coercivity lower bound `kMax⁻¹ ‖z‖² ≤ ⟪K⁻¹ z, z⟫_{L²}`. -/
theorem kMax_inv_mul_norm_sq_le_inner_invPermOp {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {kMin kMax : ℝ} {K : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hK : IsUniformlySPDOn Ω kMin kMax K) (hΩ : MeasurableSet Ω)
    (z : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict Ω)) :
    kMax⁻¹ * ‖z‖ ^ 2 ≤ ⟪invPermOp hK hΩ z, z⟫_ℝ := by
  rw [inner_invPermOp_eq_inner_invSqrtPermOp, real_inner_self_eq_norm_sq]
  exact kMax_inv_mul_norm_sq_le_norm_invSqrtPermOp_sq hK hΩ z

end PermeabilityOps

/-! ### Section 4: Mixed Darcy Bilinear Forms and Well-Posedness Theorems -/

section MixedDarcy

variable {d : ℕ}

/-- Continuous symmetric Darcy flux bilinear form `(z, w) ↦ ⟪K⁻¹ z, w⟫_{L²}` on `H(div; Ω)`. -/
def darcyFluxBilin {Ω : Opens (EuclideanSpace ℝ (Fin d))} {kMin kMax : ℝ}
    {K : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hK : IsUniformlySPDOn (Ω : Set (EuclideanSpace ℝ (Fin d))) kMin kMax K) :
    HDiv Ω →L[ℝ] HDiv Ω →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun z ↦
        { toFun := fun w ↦ ⟪invPermOp hK Ω.isOpen.measurableSet (HDiv.value z), HDiv.value w⟫_ℝ
          map_add' := fun w₁ w₂ ↦ by rw [HDiv.value_add, inner_add_right]
          map_smul' := fun c w ↦ by
            rw [HDiv.value_smul, real_inner_smul_right, RingHom.id_apply, smul_eq_mul] }
      map_add' := fun z₁ z₂ ↦ by
        ext w; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, HDiv.value_add,
          map_add, inner_add_left]
      map_smul' := fun c z ↦ by
        ext w; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, HDiv.value_smul,
          map_smul, real_inner_smul_left, RingHom.id_apply, smul_eq_mul] }
    kMin⁻¹ fun z w ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have h1 := abs_real_inner_le_norm (invPermOp hK Ω.isOpen.measurableSet (HDiv.value z))
        (HDiv.value w)
      have h2 := (invPermOp hK Ω.isOpen.measurableSet).le_opNorm (HDiv.value z)
      have h3 := h2.trans (mul_le_mul_of_nonneg_right (norm_invPermOp_le hK Ω.isOpen.measurableSet)
        (norm_nonneg _))
      have h4 := mul_le_mul_of_nonneg_right h3 (norm_nonneg (HDiv.value w))
      have h5 := mul_le_mul_of_nonneg_left
        (mul_le_mul (HDiv.norm_value_le z) (HDiv.norm_value_le w) (norm_nonneg _) (norm_nonneg z))
        (inv_nonneg.mpr hK.1.le)
      rw [← mul_assoc, ← mul_assoc] at h5
      exact h1.trans (h4.trans h5)

/-- Definitional unfolding of `PaperLib.PDE.darcyFluxBilin`. -/
theorem darcyFluxBilin_def {Ω : Opens (EuclideanSpace ℝ (Fin d))} {kMin kMax : ℝ}
    {K : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hK : IsUniformlySPDOn (Ω : Set (EuclideanSpace ℝ (Fin d))) kMin kMax K) (z w : HDiv Ω) :
    darcyFluxBilin hK z w =
      ⟪invPermOp hK Ω.isOpen.measurableSet (HDiv.value z), HDiv.value w⟫_ℝ := by rfl

@[simp, grind =]
theorem darcyFluxBilin_apply {Ω : Opens (EuclideanSpace ℝ (Fin d))} {kMin kMax : ℝ}
    {K : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hK : IsUniformlySPDOn (Ω : Set (EuclideanSpace ℝ (Fin d))) kMin kMax K) (z w : HDiv Ω) :
    darcyFluxBilin hK z w =
      ⟪invPermOp hK Ω.isOpen.measurableSet (HDiv.value z), HDiv.value w⟫_ℝ := by rfl

/-- Symmetry of `PaperLib.PDE.darcyFluxBilin`. -/
theorem darcyFluxBilin_symm {Ω : Opens (EuclideanSpace ℝ (Fin d))} {kMin kMax : ℝ}
    {K : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hK : IsUniformlySPDOn (Ω : Set (EuclideanSpace ℝ (Fin d))) kMin kMax K) (z w : HDiv Ω) :
    darcyFluxBilin hK z w = darcyFluxBilin hK w z := by
  rw [darcyFluxBilin_apply, darcyFluxBilin_apply, inner_invPermOp_symm, real_inner_comm]

/-- Continuous Darcy divergence coupling bilinear form `(z, q) ↦ ⟪HDiv.div z, q⟫_{L²}`
on `H(div; Ω) × L²(Ω)`. -/
def darcyDivBilin (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    HDiv Ω →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun z ↦
        { toFun := fun q ↦ ⟪HDiv.div z, q⟫_ℝ
          map_add' := fun q₁ q₂ ↦ inner_add_right _ _ _
          map_smul' := fun c q ↦ by rw [real_inner_smul_right, RingHom.id_apply, smul_eq_mul] }
      map_add' := fun z₁ z₂ ↦ by
        ext q; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, HDiv.div_add,
          inner_add_left]
      map_smul' := fun c z ↦ by
        ext q; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, HDiv.div_smul,
          real_inner_smul_left, RingHom.id_apply, smul_eq_mul] }
    1 fun z q ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; rw [one_mul]
      exact (abs_real_inner_le_norm (HDiv.div z) q).trans
        (mul_le_mul_of_nonneg_right (HDiv.norm_div_le z) (norm_nonneg q))

/-- Definitional unfolding of `PaperLib.PDE.darcyDivBilin`. -/
theorem darcyDivBilin_def (Ω : Opens (EuclideanSpace ℝ (Fin d))) (z : HDiv Ω)
    (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    darcyDivBilin Ω z q = ⟪HDiv.div z, q⟫_ℝ := by rfl

@[simp, grind =]
theorem darcyDivBilin_apply (Ω : Opens (EuclideanSpace ℝ (Fin d))) (z : HDiv Ω)
    (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    darcyDivBilin Ω z q = ⟪HDiv.div z, q⟫_ℝ := by rfl

private lemma existsUnique_saddlePoint_of_coercive {V Q : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]
    [CompleteSpace Q] {a : V →L[ℝ] V →L[ℝ] ℝ} {b : V →L[ℝ] Q →L[ℝ] ℝ} {β : ℝ}
    (ha : IsCoercive a) (hb : b.flip.SatisfiesInfSupWith β)
    (f : StrongDual ℝ V) (g : StrongDual ℝ Q) :
    ∃! up : V × Q, (∀ v : V, a up.1 v - b v up.2 = f v) ∧ (∀ q : Q, b up.1 q = g q) := by
  rcases ha with ⟨α₀, hα₀, ha_le⟩; have ha' : IsCoercive a := ⟨α₀, hα₀, ha_le⟩
  let S : Q →L[ℝ] Q →L[ℝ] ℝ := b.comp (ha'.solutionOfFunctional.comp b.flip)
  let cS : ℝ := α₀ * β ^ 2 / (‖a‖ + 1) ^ 2
  have hcS : 0 < cS := div_pos (mul_pos hα₀ (sq_pos_of_pos hb.pos)) (by positivity)
  have hS_coer : IsCoercive S := by
    refine ⟨cS, hcS, fun p ↦ ?_⟩
    let u_p := ha'.solutionOfFunctional (b.flip p)
    have h1 : α₀ * ‖u_p‖ ^ 2 ≤ S p p := by
      have hsol := ha'.apply_solutionOfFunctional_eq (b.flip p) u_p
      rw [ContinuousLinearMap.flip_apply] at hsol
      calc α₀ * ‖u_p‖ ^ 2 = α₀ * ‖u_p‖ * ‖u_p‖ := by ring
        _ ≤ a u_p u_p := ha_le u_p
        _ = b u_p p := hsol
    have h2 : β * ‖p‖ ≤ (‖a‖ + 1) * ‖u_p‖ := by
      refine (hb.mul_norm_le p).trans (ContinuousLinearMap.opNorm_le_bound _ (by positivity)
        fun v ↦ ?_)
      have hsol := ha'.apply_solutionOfFunctional_eq (b.flip p) v
      rw [ContinuousLinearMap.flip_apply] at hsol
      rw [ContinuousLinearMap.flip_apply, ← hsol, Real.norm_eq_abs]
      exact (a.le_opNorm₂ u_p v).trans (by nlinarith [norm_nonneg u_p, norm_nonneg v])
    have h3 : (β * ‖p‖) ^ 2 ≤ ((‖a‖ + 1) * ‖u_p‖) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hb.pos.le (norm_nonneg p)) h2 2
    have h4 : α₀ * β ^ 2 * ‖p‖ ^ 2 ≤ (‖a‖ + 1) ^ 2 * (α₀ * ‖u_p‖ ^ 2) := by nlinarith [hα₀]
    have h5 : cS * ‖p‖ ^ 2 ≤ α₀ * ‖u_p‖ ^ 2 := by
      rw [show cS * ‖p‖ ^ 2 = (α₀ * β ^ 2 * ‖p‖ ^ 2) / (‖a‖ + 1) ^ 2 by dsimp [cS]; ring]
      exact (div_le_iff₀ (by positivity : (0 : ℝ) < (‖a‖ + 1) ^ 2)).mpr (by linarith)
    simpa only [mul_assoc, sq] using h5.trans h1
  let rhsQ : StrongDual ℝ Q := g - b (ha'.solutionOfFunctional f)
  obtain ⟨p, hp, hp_uniq⟩ := hS_coer.existsUnique_forall_eq rhsQ
  let u : V := ha'.solutionOfFunctional (f + b.flip p)
  refine ⟨(u, p), ⟨fun v ↦ ?_, fun q ↦ ?_⟩, fun ⟨u', p'⟩ ⟨hu', hp'⟩ ↦ ?_⟩
  · have hsol := ha'.apply_solutionOfFunctional_eq (f + b.flip p) v
    rw [add_apply, ContinuousLinearMap.flip_apply] at hsol; linarith
  · have hS_def : S p q = b (ha'.solutionOfFunctional (b.flip p)) q := rfl
    have hrhs_def : rhsQ q = g q - b (ha'.solutionOfFunctional f) q := rfl
    rw [show u = ha'.solutionOfFunctional f + ha'.solutionOfFunctional (b.flip p) from
      map_add _ _ _, map_add, add_apply, ← hS_def, hp q, hrhs_def]; ring
  · have hu'_eq : u' = ha'.solutionOfFunctional (f + b.flip p') :=
      ha'.eq_solutionOfFunctional fun v ↦ by
        rw [add_apply, ContinuousLinearMap.flip_apply]; linarith [hu' v]
    have hp'_eq : ∀ q : Q, S p' q = rhsQ q := fun q ↦ by
      have hq := hp' q; rw [hu'_eq, map_add, map_add, add_apply] at hq
      have hS_def : S p' q = b (ha'.solutionOfFunctional (b.flip p')) q := rfl
      have hrhs_def : rhsQ q = g q - b (ha'.solutionOfFunctional f) q := rfl
      rw [hS_def, hrhs_def]; linarith
    have hp_id : p' = p := hp_uniq p' hp'_eq; subst hp_id; exact Prod.ext hu'_eq rfl

private lemma exists_norm_sq_le_norm_apply_sq_of_injective {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (hL : Function.Injective L) :
    ∃ c : ℝ, 0 < c ∧ ∀ z : E, c * ‖z‖ ^ 2 ≤ ‖L z‖ ^ 2 := by
  by_cases hnt : Nontrivial E
  · obtain ⟨z₀, hz₀⟩ := exists_ne (0 : E); have hz₀_norm : 0 < ‖z₀‖ := norm_pos_iff.mpr hz₀
    have hS_ne : (sphere (0 : E) 1).Nonempty := ⟨‖z₀‖⁻¹ • z₀, by
      change dist (‖z₀‖⁻¹ • z₀) 0 = 1
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hz₀_norm.le),
        inv_mul_cancel₀ hz₀_norm.ne']⟩
    obtain ⟨z_min, hz_min_mem, hz_min⟩ :=
      (isCompact_sphere (0 : E) 1).exists_isMinOn hS_ne L.continuous.norm.continuousOn
    have hz_min_ne : z_min ≠ 0 := fun h0 ↦ by
      have h1 : ‖z_min‖ = 1 := mem_sphere_zero_iff_norm.mp hz_min_mem
      rw [h0, norm_zero] at h1; exact zero_ne_one h1
    have hc_pos : 0 < ‖L z_min‖ := norm_pos_iff.mpr fun h0 ↦
      hz_min_ne (hL (h0.trans (map_zero L).symm))
    refine ⟨‖L z_min‖ ^ 2, sq_pos_of_pos hc_pos, fun z ↦ ?_⟩
    by_cases hz0 : z = 0
    · subst hz0; simp
    · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      have hunit : ‖z‖⁻¹ • z ∈ sphere (0 : E) 1 := by
        change dist (‖z‖⁻¹ • z) 0 = 1
        rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hz_pos.le),
          inv_mul_cancel₀ hz_pos.ne']
      have hmin : ‖L z_min‖ * ‖z‖ ≤ ‖L z‖ := by
        have hm := hz_min hunit; change ‖L z_min‖ ≤ ‖L (‖z‖⁻¹ • z)‖ at hm
        rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hz_pos.le),
          le_inv_mul_iff₀ hz_pos] at hm
        simpa [mul_comm] using hm
      simpa only [mul_pow] using pow_le_pow_left₀ (mul_nonneg hc_pos.le hz_pos.le) hmin 2
  · rw [not_nontrivial_iff_subsingleton] at hnt
    refine ⟨1, zero_lt_one, fun z ↦ ?_⟩; rw [Subsingleton.elim z 0]; simp

private def darcyAugFluxBilinHDiv {Ω : Opens (EuclideanSpace ℝ (Fin d))} {kMin kMax : ℝ}
    {K : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hK : IsUniformlySPDOn (Ω : Set (EuclideanSpace ℝ (Fin d))) kMin kMax K) :
    HDiv Ω →L[ℝ] HDiv Ω →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun x ↦
        { toFun := fun y ↦
            ⟪invPermOp hK Ω.isOpen.measurableSet (HDiv.value x), HDiv.value y⟫_ℝ +
              ⟪HDiv.div x, HDiv.div y⟫_ℝ
          map_add' := fun y₁ y₂ ↦ by
            rw [HDiv.value_add, HDiv.div_add, inner_add_right, inner_add_right]; ring
          map_smul' := fun c y ↦ by
            rw [HDiv.value_smul, HDiv.div_smul, real_inner_smul_right, real_inner_smul_right,
              RingHom.id_apply, smul_eq_mul]; ring }
      map_add' := fun x₁ x₂ ↦ by
        ext y; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        rw [HDiv.value_add, HDiv.div_add, map_add, inner_add_left, inner_add_left]; ring
      map_smul' := fun c x ↦ by
        ext y; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply]
        rw [HDiv.value_smul, HDiv.div_smul, map_smul, real_inner_smul_left, real_inner_smul_left,
          RingHom.id_apply, smul_eq_mul]; ring }
    (kMin⁻¹ + 1) fun x y ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have h1 : |⟪invPermOp hK Ω.isOpen.measurableSet (HDiv.value x), HDiv.value y⟫_ℝ| ≤
          kMin⁻¹ * ‖x‖ * ‖y‖ := by
        have ha := (abs_real_inner_le_norm (invPermOp hK Ω.isOpen.measurableSet (HDiv.value x))
          (HDiv.value y)).trans (mul_le_mul_of_nonneg_right
            (((invPermOp hK Ω.isOpen.measurableSet).le_opNorm (HDiv.value x)).trans
              (mul_le_mul_of_nonneg_right (norm_invPermOp_le hK Ω.isOpen.measurableSet)
                (norm_nonneg _))) (norm_nonneg _))
        have hb := mul_le_mul_of_nonneg_left (mul_le_mul (HDiv.norm_value_le x)
          (HDiv.norm_value_le y) (norm_nonneg _) (norm_nonneg x)) (inv_nonneg.mpr hK.1.le)
        rw [← mul_assoc, ← mul_assoc] at hb
        exact ha.trans hb
      have h2 : |⟪HDiv.div x, HDiv.div y⟫_ℝ| ≤ ‖x‖ * ‖y‖ :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul (HDiv.norm_div_le x) (HDiv.norm_div_le y) (norm_nonneg _) (norm_nonneg _))
      exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

private lemma darcyAugFluxSubspace_apply {Ω : Opens (EuclideanSpace ℝ (Fin d))} {kMin kMax : ℝ}
    {K : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hK : IsUniformlySPDOn (Ω : Set (EuclideanSpace ℝ (Fin d))) kMin kMax K)
    (Z_h : Submodule ℝ (HDiv Ω)) (x y : Z_h) :
    ((darcyAugFluxBilinHDiv hK).bilinearComp Z_h.subtypeL Z_h.subtypeL) x y =
      ⟪invPermOp hK Ω.isOpen.measurableSet (HDiv.value x.val), HDiv.value y.val⟫_ℝ +
        ⟪HDiv.div x.val, HDiv.div y.val⟫_ℝ := by
  rw [ContinuousLinearMap.bilinearComp_apply]; rfl

private lemma isCoercive_darcyAugFluxBilin {Ω : Opens (EuclideanSpace ℝ (Fin d))} {kMin kMax : ℝ}
    {K : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hK : IsUniformlySPDOn (Ω : Set (EuclideanSpace ℝ (Fin d))) kMin kMax K)
    (Z_h : Submodule ℝ (HDiv Ω)) :
    IsCoercive ((darcyAugFluxBilinHDiv hK).bilinearComp Z_h.subtypeL Z_h.subtypeL) := by
  refine ⟨min kMax⁻¹ 1, lt_min (inv_pos.mpr hK.kMax_pos) zero_lt_one, fun z ↦ ?_⟩
  have hval := kMax_inv_mul_norm_sq_le_inner_invPermOp hK Ω.isOpen.measurableSet (HDiv.value z.val)
  have hnorm : ‖z‖ ^ 2 = ‖HDiv.value z.val‖ ^ 2 + ‖HDiv.div z.val‖ ^ 2 := by
    rw [← Submodule.norm_coe z]; exact norm_sq_hdiv_eq z.val
  have h1 : min kMax⁻¹ 1 * ‖HDiv.value z.val‖ ^ 2 ≤
      ⟪invPermOp hK Ω.isOpen.measurableSet (HDiv.value z.val), HDiv.value z.val⟫_ℝ :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans hval
  have h2 : min kMax⁻¹ 1 * ‖HDiv.div z.val‖ ^ 2 ≤ ‖HDiv.div z.val‖ ^ 2 :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans_eq (one_mul _)
  rw [mul_assoc, ← sq, darcyAugFluxSubspace_apply hK Z_h,
    real_inner_self_eq_norm_sq (HDiv.div z.val), hnorm, mul_add]
  exact add_le_add h1 h2

private lemma darcyFluxSubspace_apply {Ω : Opens (EuclideanSpace ℝ (Fin d))} {kMin kMax : ℝ}
    {K : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hK : IsUniformlySPDOn (Ω : Set (EuclideanSpace ℝ (Fin d))) kMin kMax K)
    (Z_h : Submodule ℝ (HDiv Ω)) (x y : Z_h) :
    ((darcyFluxBilin hK).bilinearComp Z_h.subtypeL Z_h.subtypeL) x y =
      ⟪invPermOp hK Ω.isOpen.measurableSet (HDiv.value x.val), HDiv.value y.val⟫_ℝ := by
  rw [ContinuousLinearMap.bilinearComp_apply]; rfl

private lemma darcyDivSubspace_apply {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (Z_h : Submodule ℝ (HDiv Ω))
    (Q_h : Submodule ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    (x : Z_h) (q : Q_h) :
    ((darcyDivBilin Ω).bilinearComp Z_h.subtypeL Q_h.subtypeL) x q = ⟪HDiv.div x.val, q.val⟫_ℝ := by
  rw [ContinuousLinearMap.bilinearComp_apply]; rfl

/-- **Mixed Darcy well-posedness (`div(Z_h) ⊆ Q_h`, general closed subspaces)**:
for arbitrary closed subspaces `Z_h ⊆ H(div; Ω)` and `Q_h ⊆ L²(Ω)` (without `[FiniteDimensional]`)
satisfying `∀ z ∈ Z_h, HDiv.divL z ∈ Q_h` and the LBB inf–sup condition on `(Z_h, Q_h)`, the
mixed Darcy system has a unique solution `(z, p) ∈ Z_h × Q_h` for every `(f, g) ∈ Z_h^* × Q_h^*`. -/
theorem existsUnique_mixedDarcy_of_div_subset {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {kMin kMax β : ℝ} {K : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hK : IsUniformlySPDOn (Ω : Set (EuclideanSpace ℝ (Fin d))) kMin kMax K)
    {Z_h : Submodule ℝ (HDiv Ω)} (hZ : IsClosed (Z_h : Set (HDiv Ω)))
    {Q_h : Submodule ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))}
    (hQ : IsClosed (Q_h : Set (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))))
    (hdiv : ∀ z ∈ Z_h, HDiv.divL z ∈ Q_h)
    (hβ : ((darcyDivBilin Ω).bilinearComp Z_h.subtypeL Q_h.subtypeL).flip.SatisfiesInfSupWith β)
    (f : StrongDual ℝ Z_h) (g : StrongDual ℝ Q_h) :
    ∃! zp : Z_h × Q_h,
      (∀ w : Z_h,
        ⟪invPermOp hK Ω.isOpen.measurableSet (HDiv.value zp.1.val), HDiv.value w.val⟫_ℝ -
          ⟪HDiv.div w.val, zp.2.val⟫_ℝ = f w) ∧
      (∀ q : Q_h, ⟪HDiv.div zp.1.val, q.val⟫_ℝ = g q) := by
  have : CompleteSpace Z_h := hZ.completeSpace_coe
  have : CompleteSpace Q_h := hQ.completeSpace_coe
  let g₀ : Q_h := (InnerProductSpace.toDual ℝ Q_h).symm g
  have hg₀ (q : Q_h) : ⟪g₀.val, q.val⟫_ℝ = g q := by
    change ⟪g₀, q⟫_ℝ = g q; exact InnerProductSpace.toDual_symm_apply
  let fAug : StrongDual ℝ Z_h := f + (innerSL ℝ g₀.val).comp (HDiv.divL.comp Z_h.subtypeL)
  have hfAug_app (w : Z_h) : fAug w = f w + ⟪g₀.val, HDiv.div w.val⟫_ℝ := by
    simp only [fAug, add_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      HDiv.divL_apply, Submodule.coe_subtypeL, Submodule.coe_subtype]
  have hdiv_eq : ∀ z : Z_h, (∀ q : Q_h, ⟪HDiv.div z.val, q.val⟫_ℝ = g q) →
      HDiv.div z.val = g₀.val := by
    intro z hz
    let r : Q_h := ⟨HDiv.div z.val, by simpa only [HDiv.divL_apply] using hdiv z.val z.property⟩ -
        g₀
    have hr : ⟪r.val, r.val⟫_ℝ = 0 := by
      change ⟪HDiv.div z.val - g₀.val, r.val⟫_ℝ = 0; rw [inner_sub_left, hz r, hg₀ r, sub_self]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hr)
  obtain ⟨zp, ⟨hzp1, hzp2⟩, huniq⟩ :=
    existsUnique_saddlePoint_of_coercive (isCoercive_darcyAugFluxBilin hK Z_h) hβ fAug g
  refine ⟨zp, ⟨fun w ↦ ?_, fun q ↦ ?_⟩, fun zp' ⟨hzp'1, hzp'2⟩ ↦ ?_⟩
  · have h1 := hzp1 w
    have hd : HDiv.div zp.1.val = g₀.val :=
      hdiv_eq zp.1 fun q ↦ by rw [← darcyDivSubspace_apply Z_h Q_h]; exact hzp2 q
    rw [darcyAugFluxSubspace_apply hK Z_h, darcyDivSubspace_apply Z_h Q_h, hfAug_app, hd] at h1
    linarith
  · rw [← darcyDivSubspace_apply Z_h Q_h]; exact hzp2 q
  · rcases zp' with ⟨z', p'⟩
    dsimp only at hzp'1 hzp'2
    refine huniq (z', p') ⟨fun w ↦ ?_, fun q ↦ ?_⟩
    · have hd' : HDiv.div z'.val = g₀.val := hdiv_eq z' hzp'2
      have h_aug := darcyAugFluxSubspace_apply hK Z_h z' w
      have h_div := darcyDivSubspace_apply Z_h Q_h w p'
      have h_f := hfAug_app w
      rw [hd'] at h_aug
      linarith [hzp'1 w, h_aug, h_div, h_f]
    · rw [darcyDivSubspace_apply Z_h Q_h z' q]; exact hzp'2 q

private lemma isCoercive_darcyFluxSubspace_of_finiteDimensional
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {kMin kMax : ℝ}
    {K : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hK : IsUniformlySPDOn (Ω : Set (EuclideanSpace ℝ (Fin d))) kMin kMax K)
    (Z_h : Submodule ℝ (HDiv Ω)) [FiniteDimensional ℝ Z_h] :
    IsCoercive ((darcyFluxBilin hK).bilinearComp Z_h.subtypeL Z_h.subtypeL) := by
  let L : Z_h →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    HDiv.valueL.comp Z_h.subtypeL
  have hL_app (z : Z_h) : L z = HDiv.value z.val := by
    simp only [L, ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL, Submodule.coe_subtype,
      HDiv.valueL_apply]
  have hL_inj : Function.Injective L := fun x y hxy ↦ by
    rw [hL_app x, hL_app y] at hxy; exact Subtype.ext (HDiv.ext_value hxy)
  obtain ⟨c, hc, hval_coer⟩ := exists_norm_sq_le_norm_apply_sq_of_injective L hL_inj
  refine ⟨kMax⁻¹ * c, mul_pos (inv_pos.mpr hK.kMax_pos) hc, fun z ↦ ?_⟩
  have h1 := kMax_inv_mul_norm_sq_le_inner_invPermOp hK Ω.isOpen.measurableSet (HDiv.value z.val)
  have hvalz : c * ‖z‖ ^ 2 ≤ ‖HDiv.value z.val‖ ^ 2 := by rw [← hL_app z]; exact hval_coer z
  have h2 : kMax⁻¹ * (c * ‖z‖ ^ 2) ≤ kMax⁻¹ * ‖HDiv.value z.val‖ ^ 2 :=
    mul_le_mul_of_nonneg_left hvalz (inv_nonneg.mpr hK.kMax_pos.le)
  rw [darcyFluxSubspace_apply hK Z_h]
  calc (kMax⁻¹ * c) * ‖z‖ * ‖z‖ = kMax⁻¹ * (c * ‖z‖ ^ 2) := by ring
    _ ≤ kMax⁻¹ * ‖HDiv.value z.val‖ ^ 2 := h2
    _ ≤ ⟪invPermOp hK Ω.isOpen.measurableSet (HDiv.value z.val), HDiv.value z.val⟫_ℝ := h1

/-- **Mixed Darcy well-posedness (arbitrary `Q_h`, finite-dimensional `Z_h`)**:
when `[FiniteDimensional ℝ Z_h]`, injectivity of `HDiv.valueL` and unit-sphere compactness yield
global coercivity `c ‖z‖² ≤ ‖HDiv.value z‖²` on `Z_h`, and Schur complement + Lax–Milgram gives
unique solvability with no `div(Z_h) ⊆ Q_h` assumption. -/
theorem existsUnique_mixedDarcy_of_finiteDimensional {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {kMin kMax β : ℝ} {K : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hK : IsUniformlySPDOn (Ω : Set (EuclideanSpace ℝ (Fin d))) kMin kMax K)
    {Z_h : Submodule ℝ (HDiv Ω)} [FiniteDimensional ℝ Z_h]
    {Q_h : Submodule ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))}
    (hQ : IsClosed (Q_h : Set (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))))
    (hβ : ((darcyDivBilin Ω).bilinearComp Z_h.subtypeL Q_h.subtypeL).flip.SatisfiesInfSupWith β)
    (f : StrongDual ℝ Z_h) (g : StrongDual ℝ Q_h) :
    ∃! zp : Z_h × Q_h,
      (∀ w : Z_h,
        ⟪invPermOp hK Ω.isOpen.measurableSet (HDiv.value zp.1.val), HDiv.value w.val⟫_ℝ -
          ⟪HDiv.div w.val, zp.2.val⟫_ℝ = f w) ∧
      (∀ q : Q_h, ⟪HDiv.div zp.1.val, q.val⟫_ℝ = g q) := by
  have : CompleteSpace Z_h := FiniteDimensional.completeSpace ℝ Z_h
  have : CompleteSpace Q_h := hQ.completeSpace_coe
  obtain ⟨zp, ⟨h1, h2⟩, huniq⟩ := existsUnique_saddlePoint_of_coercive
    (isCoercive_darcyFluxSubspace_of_finiteDimensional hK Z_h) hβ f g
  refine ⟨zp, ⟨fun w ↦ ?_, fun q ↦ ?_⟩, fun zp' ⟨h1', h2'⟩ ↦ huniq zp' ⟨fun w ↦ ?_, fun q ↦ ?_⟩⟩
  · rw [← darcyFluxSubspace_apply hK Z_h, ← darcyDivSubspace_apply Z_h Q_h]; exact h1 w
  · rw [← darcyDivSubspace_apply Z_h Q_h]; exact h2 q
  · rw [darcyFluxSubspace_apply hK Z_h, darcyDivSubspace_apply Z_h Q_h]; exact h1' w
  · rw [darcyDivSubspace_apply Z_h Q_h]; exact h2' q

end MixedDarcy

/-! ### Section 5: Non-Vacuity, Boundary Separation, and `B(0, 1)` Witnesses -/

section Witnesses

/-- On any nonempty open domain `Ω ⊆ ℝ^d` (`0 < d`), `H₀(div; Ω)` is nontrivial. -/
theorem nontrivial_hDivZero {d : ℕ} (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty) : Nontrivial (HDivZero Ω) := by
  obtain ⟨w, hw⟩ := W1p0.exists_value_ne_zero (mu := volume) (Omega := Ω) (p := 2) hne
  let i₀ : Fin d := ⟨0, hd⟩
  let u : SobolevH10Vec Ω := WithLp.toLp 2 fun i ↦ if i = i₀ then w else 0
  let z : HDivZero Ω := ⟨sobolevH1VecToHDivL (sobolevH10VecInclL u),
    sobolevH10VecInclL_mem_hDivZeroSubmodule u⟩
  refine ⟨⟨z, 0, fun h0 ↦ hw ?_⟩⟩
  have hval : HDiv.value z.val = 0 := by
    have hz0 : z.val = 0 := congrArg Subtype.val h0; rw [hz0, HDiv.value_zero]
  apply Lp.ext
  have h0ae : (HDiv.value z.val : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] 0 :=
    hval ▸ Lp.coeFn_zero (EuclideanSpace ℝ (Fin d)) 2 _
  filter_upwards [HDiv.value_sobolevH1VecToHDivL_ae (sobolevH10VecInclL u), h0ae,
    Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))] with x hx1 hx2 hx3
  have hui : (sobolevH10VecInclL u) i₀ = (w : W1p volume Ω 2) := by
    rw [sobolevH10VecInclL_apply]; simp [u]
  have hxi : HDiv.value z.val x i₀ = 0 := by rw [hx2]; rfl
  rw [hx1 i₀, hui] at hxi; exact hxi.trans hx3.symm

/-- Strict boundary separation on `B(0, 1) ⊆ ℝ^d` (`0 < d`): `e₀ ∉ H₀(div; B(0, 1))`. -/
theorem const_e0_not_mem_hDivZeroSubmodule_unitBall {d : ℕ} (hd : 0 < d) :
    let Ω : Opens (EuclideanSpace ℝ (Fin d)) := ⟨ball 0 1, isOpen_ball⟩
    let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
    HDiv.const (Ω := Ω) (by simpa [Ω] using
      (measure_ball_lt_top : volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) < ⊤)) e₀ ∉
      hDivZeroSubmodule Ω := by
  intro Ω e₀ hmem
  have hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤ := by
    simpa [Ω] using (measure_ball_lt_top : volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) < ⊤)
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    ⟨by simpa using hfin⟩
  let ℓ₀ : StrongDual ℝ (EuclideanSpace ℝ (Fin d)) := EuclideanSpace.proj ⟨0, hd⟩
  obtain ⟨w₀, _, hw₀_grad⟩ :=
    W1p.exists_value_gradient_ae_eq_continuousLinearMap (mu := volume) (Omega := Ω) (p := 2)
      isBounded_ball ℓ₀
  have h0 := (mem_hDivZeroSubmodule_iff_forall _).mp hmem w₀
  rw [HDiv.div_const, inner_zero_left, add_zero, L2.inner_def] at h0
  have hdual : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm ℓ₀ = e₀ := by
    refine (InnerProductSpace.toDual ℝ _).injective ?_
    ext v; simp [ℓ₀, e₀, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]
  have hae : (fun x ↦ ⟪HDiv.value (HDiv.const (Ω := Ω) hfin e₀) x, W1p.gradient w₀ x⟫_ℝ) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] fun _ ↦ (1 : ℝ) := by
    filter_upwards [hw₀_grad, HDiv.value_const_ae (Ω := Ω) hfin e₀] with x hx1 hx2
    rw [hx1, hx2, hdual]; simp [e₀]
  rw [integral_congr_ae hae, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def] at h0
  exact (ENNReal.toReal_pos (measure_ball_pos volume 0 zero_lt_one).ne' hfin.ne).ne' h0

section InfSupWitness

/-- The constant identity permeability field `x ↦ 1` is uniformly SPD with bounds `(1, 1)`. -/
theorem isUniformlySPDOn_one {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    IsUniformlySPDOn Ω 1 1 (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) :=
  ⟨zero_lt_one, le_rfl, aestronglyMeasurable_const, fun _ _ ↦ ⟨Matrix.isSymm_one, fun v ↦ by
    have hv : ⟪v, (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin v⟫_ℝ = ‖v‖ ^ 2 := by
      rw [toEuclideanLin_one_apply, real_inner_self_eq_norm_sq]
    rw [hv, one_mul]; exact ⟨le_rfl, le_rfl⟩⟩⟩

private lemma satisfiesInfSupWith_of_rightInverse {V Q : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup Q] [NormedSpace ℝ Q] {b : V →L[ℝ] Q →L[ℝ] ℝ} {β : ℝ}
    (hβ : 0 < β) (h : ∀ q : Q, ∃ v : V, b v q = ‖q‖ ^ 2 ∧ ‖v‖ ≤ β⁻¹ * ‖q‖) :
    b.flip.SatisfiesInfSupWith β := by
  rw [ContinuousLinearMap.satisfiesInfSupWith_iff]; refine ⟨hβ, fun q ↦ ?_⟩
  by_cases hq : q = 0
  · subst hq; simp
  obtain ⟨v, hv_eq, hv_le⟩ := h q
  have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq
  have h1 : ‖q‖ ^ 2 ≤ ‖b.flip q‖ * ‖v‖ := by
    rw [← hv_eq, ← b.flip_apply]; exact (le_abs_self _).trans ((b.flip q).le_opNorm v)
  have h3 : ‖q‖ ^ 2 ≤ ‖b.flip q‖ * (β⁻¹ * ‖q‖) :=
    h1.trans (mul_le_mul_of_nonneg_left hv_le (norm_nonneg _))
  have h2 : β * ‖q‖ ^ 2 ≤ ‖b.flip q‖ * ‖q‖ := by
    simpa [mul_left_comm, mul_assoc, hβ.ne'] using mul_le_mul_of_nonneg_left h3 hβ.le
  nlinarith

private lemma hdiv_ibp_of_neg_grad {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (G : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (ψ : 𝓓(Ω, ℝ))
    (h0 : ⟪G, gradientTestFunctionLp (mu := volume) (Omega := Ω) 2 ψ⟫_ℝ =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), q x * (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ⟪∇ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x, (-G) x⟫_ℝ =
      -∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x * q x := by
  have hlhs : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ⟪∇ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x, (-G) x⟫_ℝ =
      -⟪G, gradientTestFunctionLp 2 ψ⟫_ℝ := by
    rw [L2.inner_def, ← integral_neg]; refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_neg G,
      gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Ω) 2 ψ] with x hx1 hx2
    rw [hx1, hx2, Pi.neg_apply, inner_neg_right, real_inner_comm]
  have hrhs : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x * q x =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        q x * (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x :=
    setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ mul_comm _ _
  rw [hlhs, hrhs, ← h0]

private lemma norm_gradient_le_of_laplacian_subset_ball {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {R : ℝ} (hR : 0 ≤ R)
    (hsub : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ ball 0 R)
    (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    {φ : W1p0 volume Ω 2} (hφ : IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 q φ) :
    ‖W1p.gradient (φ : W1p volume Ω 2)‖ ≤ 2 * R * ‖q‖ := by
  have hpoinc := W1p.norm_value_le_mul_norm_gradient_of_subset_ball hsub φ.property
  have heq := (isWeakSolutionDirichlet_iff (a := fun _ ↦ 1) (b := 0) (c := 0) q φ).1 hφ φ
  rw [energyFormH1_one_zero_zero_eq_inner, real_inner_self_eq_norm_sq] at heq
  have hinner : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      q x * W1p.value (φ : W1p volume Ω 2) x = ⟪q, W1p.value (φ : W1p volume Ω 2)⟫_ℝ :=
    (dirichletForcing_apply_eq_setIntegral q φ).symm.trans (dirichletForcing_apply q φ)
  have hcs : ‖W1p.gradient (φ : W1p volume Ω 2)‖ ^ 2 ≤
      (2 * R * ‖q‖) * ‖W1p.gradient (φ : W1p volume Ω 2)‖ := by
    have h1 : ‖W1p.gradient (φ : W1p volume Ω 2)‖ ^ 2 ≤
        ‖q‖ * (2 * R * ‖W1p.gradient (φ : W1p volume Ω 2)‖) :=
      (heq.trans hinner).trans_le <| ((le_abs_self _).trans (abs_real_inner_le_norm _ _)).trans <|
        mul_le_mul_of_nonneg_left hpoinc (norm_nonneg q)
    rwa [← mul_assoc, mul_comm ‖q‖ (2 * R)] at h1
  by_cases h0 : ‖W1p.gradient (φ : W1p volume Ω 2)‖ = 0
  · rw [h0]; exact mul_nonneg (mul_nonneg zero_le_two hR) (norm_nonneg q)
  · have hpos : 0 < ‖W1p.gradient (φ : W1p volume Ω 2)‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    exact le_of_mul_le_mul_right (by simpa only [sq] using hcs) hpos

private lemma exists_hdiv_rightInverse_of_isBounded {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hbdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    ∃ C : ℝ, 0 < C ∧
      ∀ q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))),
        ∃ z : HDiv Ω, HDiv.div z = q ∧ ‖z‖ ≤ C * ‖q‖ := by
  obtain ⟨R₀, hR₀⟩ := hbdd.subset_ball (0 : EuclideanSpace ℝ (Fin (n + 1)))
  let R : ℝ := max R₀ 1
  have hR : 0 ≤ R := zero_le_one.trans (le_max_right R₀ 1)
  have hsub : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ ball 0 R :=
    hR₀.trans (ball_subset_ball (le_max_left R₀ 1))
  refine ⟨Real.sqrt ((2 * R) ^ 2 + 1), Real.sqrt_pos.mpr (by positivity), fun q ↦ ?_⟩
  obtain ⟨φ, hφ, -⟩ := existsUnique_isWeakSolutionDirichlet_laplacian_of_subset_ball hsub q
  have hφ_grad := norm_gradient_le_of_laplacian_subset_ball hR hsub q hφ
  have hz_proof : ∀ ψ : 𝓓(Ω, ℝ),
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        ⟪∇ (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x,
          (-(W1p.gradient (φ : W1p volume Ω 2))) x⟫_ℝ =
      -∫ x in (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x * q x := fun ψ ↦ by
    have h0 := hφ.energyFormH1_ofTestFunctionₗ ψ
    rw [energyFormH1_one_zero_zero_eq_inner, W1p.gradient_ofTestFunctionₗ] at h0
    exact hdiv_ibp_of_neg_grad (W1p.gradient (φ : W1p volume Ω 2)) q ψ h0
  let z : HDiv Ω := HDiv.mk (-(W1p.gradient (φ : W1p volume Ω 2))) q hz_proof
  refine ⟨z, HDiv.div_mk (-(W1p.gradient (φ : W1p volume Ω 2))) q hz_proof,
    le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg q))⟩
  have hsq : ‖z‖ ^ 2 = ‖W1p.gradient (φ : W1p volume Ω 2)‖ ^ 2 + ‖q‖ ^ 2 := by
    rw [norm_sq_hdiv_eq, HDiv.value_mk, HDiv.div_mk, norm_neg]
  have hgrad_sq : ‖W1p.gradient (φ : W1p volume Ω 2)‖ ^ 2 ≤ (2 * R * ‖q‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hφ_grad 2
  rw [hsq, mul_pow, Real.sq_sqrt (by positivity)]; nlinarith

private lemma satisfiesInfSupWith_top_of_rightInverse {V Q : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]
    (B : V →L[ℝ] Q →L[ℝ] ℝ) {C : ℝ} (hC : 0 < C)
    (hinv : ∀ q : Q, ∃ z : V, B z q = ‖q‖ ^ 2 ∧ ‖z‖ ≤ C * ‖q‖) :
    (B.bilinearComp (⊤ : Submodule ℝ V).subtypeL
      (⊤ : Submodule ℝ Q).subtypeL).flip.SatisfiesInfSupWith C⁻¹ := by
  refine satisfiesInfSupWith_of_rightInverse (inv_pos.mpr hC) fun q ↦ ?_
  obtain ⟨z, hz_eq, hz_norm⟩ := hinv q.val
  refine ⟨⟨z, Submodule.mem_top⟩, ?_, ?_⟩
  · rw [ContinuousLinearMap.bilinearComp_apply, Submodule.coe_subtypeL, Submodule.coe_subtype,
      Submodule.coe_subtypeL, Submodule.coe_subtype, hz_eq, ← Submodule.norm_coe q]
  · rw [inv_inv, ← Submodule.norm_coe q]; exact hz_norm

/-- On any nonempty bounded open domain `Ω ⊆ ℝ^{n + 1}`, the continuous divergence coupling
`darcyDivBilin Ω` satisfies the LBB inf–sup condition on `(H(div; Ω), L²(Ω))`. -/
theorem satisfiesInfSupWith_hDiv_l2_of_isBounded {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hbdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    ∃ β : ℝ, ContinuousLinearMap.SatisfiesInfSupWith
      (((darcyDivBilin Ω).bilinearComp (⊤ : Submodule ℝ (HDiv Ω)).subtypeL
        (⊤ : Submodule ℝ (Lp ℝ 2
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))))).subtypeL).flip) β := by
  obtain ⟨C, hC, hinv⟩ := exists_hdiv_rightInverse_of_isBounded hbdd
  refine ⟨C⁻¹, satisfiesInfSupWith_top_of_rightInverse (darcyDivBilin Ω) hC fun q ↦ ?_⟩
  obtain ⟨z, hz_div, hz_norm⟩ := hinv q
  exact ⟨z, by rw [darcyDivBilin_apply, hz_div, real_inner_self_eq_norm_sq], hz_norm⟩

end InfSupWitness

/-- Concrete infinite-dimensional mixed Darcy well-posedness witness on `B(0, 1) ⊆ ℝ²` with
unit permeability `K = 1` over `(H(div; B(0, 1)), L²(B(0, 1)))`. -/
theorem existsUnique_mixedDarcy_unitBall_two
    (f : StrongDual ℝ (⊤ : Submodule ℝ (HDiv ⟨ball (0 : EuclideanSpace ℝ (Fin 2)) 1, isOpen_ball⟩)))
    (g : StrongDual ℝ (⊤ : Submodule ℝ (Lp ℝ 2
      (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 2)) 1))))) :
    ∃! zp : (⊤ : Submodule ℝ (HDiv ⟨ball (0 : EuclideanSpace ℝ (Fin 2)) 1, isOpen_ball⟩)) ×
        (⊤ : Submodule ℝ (Lp ℝ 2 (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)))),
      (∀ w : (⊤ : Submodule ℝ (HDiv ⟨ball (0 : EuclideanSpace ℝ (Fin 2)) 1, isOpen_ball⟩)),
        ⟪invPermOp (isUniformlySPDOn_one (ball (0 : EuclideanSpace ℝ (Fin 2)) 1))
          isOpen_ball.measurableSet (HDiv.value zp.1.val), HDiv.value w.val⟫_ℝ -
          ⟪HDiv.div w.val, zp.2.val⟫_ℝ = f w) ∧
      (∀ q : (⊤ : Submodule ℝ (Lp ℝ 2 (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)))),
        ⟪HDiv.div zp.1.val, q.val⟫_ℝ = g q) := by
  let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨ball 0 1, isOpen_ball⟩
  obtain ⟨β, hβ⟩ := satisfiesInfSupWith_hDiv_l2_of_isBounded (n := 1) (Ω := Ω) isBounded_ball
  exact existsUnique_mixedDarcy_of_div_subset (Ω := Ω)
    (isUniformlySPDOn_one (ball (0 : EuclideanSpace ℝ (Fin 2)) 1))
    isClosed_univ isClosed_univ (fun _ _ ↦ Submodule.mem_top) hβ f g

private lemma exists_unitBall_two_rad_pair :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨ball 0 1, isOpen_ball⟩
    ∃ (z_rad : HDiv Ω) (oneLp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))),
      z_rad ≠ 0 ∧ oneLp ≠ 0 ∧ HDiv.div z_rad = (2 : ℝ) • oneLp := by
  intro Ω
  have hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin 2))) < ⊤ := by
    simpa [Ω] using (measure_ball_lt_top : volume (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) < ⊤)
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
    ⟨by simpa using hfin⟩
  have hrad_mem : MemLp (fun x : EuclideanSpace ℝ (Fin 2) ↦ x) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) := by
    refine MemLp.mono' (memLp_const (1 : ℝ)) continuous_id.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
    change x ∈ ball 0 1 at hx; exact (mem_ball_zero_iff.mp hx).le
  have hdiv_rad : spatialDiv (fun x : EuclideanSpace ℝ (Fin 2) ↦ x) = fun _ ↦ (2 : ℝ) := by
    ext x; change spatialDiv id x = 2; rw [spatialDiv_eq_trace_fderiv differentiableAt_id]; simp
  have hdiv_mem : MemLp (spatialDiv (fun x : EuclideanSpace ℝ (Fin 2) ↦ x)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) := by
    rw [hdiv_rad]; exact memLp_const 2
  let z_rad : HDiv Ω := HDiv.ofContDiffOn isOpen_univ (subset_univ _) contDiff_id.contDiffOn
    hrad_mem hdiv_mem
  let oneLp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
    Lp.const 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) 1
  have hone_ne : oneLp ≠ 0 := by
    intro h0; have hsq : ‖oneLp‖ ^ 2 = 0 := by rw [h0, norm_zero, zero_pow two_ne_zero]
    rw [← Lp.integral_norm_sq_eq_norm_sq] at hsq
    have hae : (fun x ↦ ‖oneLp x‖ ^ 2) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))] fun _ ↦ (1 : ℝ) := by
      filter_upwards [Lp.coeFn_const 2
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) (1 : ℝ)] with x hx; rw [hx]; simp
    rw [integral_congr_ae hae, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def] at hsq
    exact (ENNReal.toReal_pos (measure_ball_pos volume 0 zero_lt_one).ne' hfin.ne).ne' hsq
  have hz_div : HDiv.div z_rad = (2 : ℝ) • oneLp := by
    apply Lp.ext
    filter_upwards [HDiv.div_ofContDiffOn_ae isOpen_univ (subset_univ _) contDiff_id.contDiffOn
        hrad_mem hdiv_mem, Lp.coeFn_smul (2 : ℝ) oneLp,
      Lp.coeFn_const 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) (1 : ℝ)]
      with x hx1 hx2 hx3
    have hrad_x : spatialDiv id x = 2 := congrFun hdiv_rad x
    rw [hx1, hrad_x, hx2, Pi.smul_apply, hx3, Function.const_apply, smul_eq_mul, mul_one]
  have hz_ne : z_rad ≠ 0 := fun h0 ↦ by
    have hd0 : HDiv.div z_rad = 0 := by rw [h0, HDiv.div_zero]
    rw [hz_div, smul_eq_zero] at hd0; exact hone_ne (Or.resolve_left hd0 two_ne_zero)
  exact ⟨z_rad, oneLp, hz_ne, hone_ne, hz_div⟩

private lemma satisfiesInfSupWith_span_singleton_abstract {V Q : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]
    (B : V →L[ℝ] Q →L[ℝ] ℝ) (v₀ : V) (q₀ : Q)
    (hv₀ : v₀ ≠ 0) (hq₀ : q₀ ≠ 0) (hB : ∀ q : Q, B v₀ q = ⟪(2 : ℝ) • q₀, q⟫_ℝ) :
    (B.bilinearComp (ℝ ∙ v₀).subtypeL (ℝ ∙ q₀).subtypeL).flip.SatisfiesInfSupWith
      (2 * ‖q₀‖ / ‖v₀‖) := by
  let Z_h : Submodule ℝ V := ℝ ∙ v₀
  let z0 : Z_h := ⟨v₀, Submodule.subset_span (mem_singleton _)⟩
  have hz0_norm : ‖z0‖ = ‖v₀‖ := by rw [← Submodule.norm_coe z0]
  have hv_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀
  have hq_pos : 0 < ‖q₀‖ := norm_pos_iff.mpr hq₀
  have hβ_pos : 0 < 2 * ‖q₀‖ / ‖v₀‖ := div_pos (mul_pos zero_lt_two hq_pos) hv_pos
  refine satisfiesInfSupWith_of_rightInverse hβ_pos fun q ↦ ?_
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp q.property
  have hq_norm : ‖q‖ = |c| * ‖q₀‖ := by
    rw [← Submodule.norm_coe q, ← hc, norm_smul, Real.norm_eq_abs]
  rcases eq_or_ne c 0 with rfl | hc0
  · have hq0 : q = 0 := Subtype.ext (by rw [← hc, zero_smul]; rfl)
    refine ⟨0, ?_, ?_⟩ <;> simp [hq0]
  · refine ⟨(c / 2) • z0, ?_, ?_⟩
    · rw [map_smul, smul_apply, ContinuousLinearMap.bilinearComp_apply, Submodule.coe_subtypeL,
        Submodule.coe_subtype, Submodule.coe_subtypeL, Submodule.coe_subtype, hB q.val, ← hc,
        real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, smul_eq_mul,
        hq_norm, mul_pow, sq_abs]; ring
    · rw [norm_smul, Real.norm_eq_abs, abs_div, show |(2 : ℝ)| = 2 from abs_of_pos zero_lt_two,
        hz0_norm, hq_norm, inv_div]
      exact le_of_eq (by field_simp [hq_pos.ne'])

/-- Concrete finite-dimensional mixed Darcy well-posedness witness on `B(0, 1) ⊆ ℝ²` with `K = 1`,
for the radial-flux / constant-pressure pair `Z_h = ℝ ∙ x` and `Q_h = ℝ ∙ 1` (both nontrivial),
via `existsUnique_mixedDarcy_of_finiteDimensional`. -/
theorem existsUnique_mixedDarcy_finiteDim_unitBall_two :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨ball 0 1, isOpen_ball⟩
    let K : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    ∃ (Z_h : Submodule ℝ (HDiv Ω))
      (Q_h : Submodule ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))))),
      FiniteDimensional ℝ Z_h ∧ Nontrivial Z_h ∧ Nontrivial Q_h ∧
        IsClosed (Q_h : Set (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))))) ∧
        ∃ β : ℝ,
          ((darcyDivBilin Ω).bilinearComp Z_h.subtypeL Q_h.subtypeL).flip.SatisfiesInfSupWith β ∧
          ∀ (hK : IsUniformlySPDOn (Ω : Set (EuclideanSpace ℝ (Fin 2))) 1 1 K)
            (f : StrongDual ℝ Z_h) (g : StrongDual ℝ Q_h),
            ∃! zp : Z_h × Q_h,
              (∀ w : Z_h,
                ⟪invPermOp hK Ω.isOpen.measurableSet (HDiv.value zp.1.val), HDiv.value w.val⟫_ℝ -
                  ⟪HDiv.div w.val, zp.2.val⟫_ℝ = f w) ∧
              (∀ q : Q_h, ⟪HDiv.div zp.1.val, q.val⟫_ℝ = g q) := by
  intro Ω K
  obtain ⟨z_rad, oneLp, hz_ne, hone_ne, hz_div⟩ := exists_unitBall_two_rad_pair
  let Z_h : Submodule ℝ (HDiv Ω) := ℝ ∙ z_rad
  let Q_h : Submodule ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))) :=
    ℝ ∙ oneLp
  have hQ_closed :
      IsClosed (Q_h : Set (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))))) :=
    Q_h.isClosed_of_finiteDimensional
  have hZ_nt : Nontrivial Z_h := ⟨⟨⟨z_rad, Submodule.subset_span (mem_singleton _)⟩, 0, fun h ↦
    hz_ne (congrArg Subtype.val h)⟩⟩
  have hQ_nt : Nontrivial Q_h := ⟨⟨⟨oneLp, Submodule.subset_span (mem_singleton _)⟩, 0, fun h ↦
    hone_ne (congrArg Subtype.val h)⟩⟩
  have hβ := satisfiesInfSupWith_span_singleton_abstract (darcyDivBilin Ω) z_rad oneLp hz_ne
    hone_ne fun q ↦ by rw [darcyDivBilin_apply, hz_div]
  exact ⟨Z_h, Q_h, FiniteDimensional.span_singleton ℝ z_rad, hZ_nt, hQ_nt, hQ_closed, _, hβ,
    fun hK f g ↦ existsUnique_mixedDarcy_of_finiteDimensional hK hQ_closed hβ f g⟩

end Witnesses
end PaperLib.PDE
end
