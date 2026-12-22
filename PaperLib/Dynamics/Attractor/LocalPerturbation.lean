/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Attractor.DifferentialReconstruction
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Topology.Algebra.Support
public import TauCeti.Geometry.Diffeomorphism.Topology
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Topology.Algebra.Module.Equiv.Basic
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Geometry.Manifold.ContMDiff.Prod
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorField.Chart.Basic

/-!
# Local Chart Scalar, Vector Field, and Diffeomorphism Perturbations

This module constructs localized smooth perturbations supported inside a prescribed open
neighborhood `U` of a point `x₀` on a finite-dimensional boundaryless smooth manifold `M`,
entirely under standard Lean axioms.

## Main definitions

* `Dynamics.diffeomorphOfCompactPerturbation`: turns a smooth self-perturbation `u ↦ u + h u` on
  a finite-dimensional real normed space `E` with `‖fderiv ℝ h u‖ ≤ 1 / 2` into a global `C^∞`
  diffeomorphism of `E`.
* `Dynamics.chartPerturbationDiffeo`: transplants a compactly supported `C^∞` perturbation
  `u ↦ u + h u` in the extended chart at `x₀` into a global `C^∞` diffeomorphism of `M` that fixes
  every point outside the compact support image.

## Main results

* `Dynamics.exists_contMDiffMap_tsupport_subset_eq_val_mvfderiv`: prescribes the value `c` and
  differential `α` at `x₀` by a smooth scalar function supported in `U`.
* `Dynamics.exists_contMDiffMap_eqOn_of_openPartialHomeomorph`: extends a smooth function on an
  open partial homeomorph chart to a globally smooth scalar function supported in `U ∩ φ.source`
  and agreeing with `g ∘ φ` on an open neighborhood of `x₀`.
* `Dynamics.exists_vectorField_chartShift`: builds a continuous linear family of smooth vector
  fields supported in `U` that agree with constant coordinate shifts in `extChartAt I x₀` on an
  open neighborhood of `x₀`.
* `Dynamics.exists_vectorField_chartLinear`: builds a smooth vector field supported in `U`,
  vanishing at `x₀`, whose chart coordinate representation on a neighborhood of `x₀` is a
  prescribed linear map `u ↦ B (u - extChartAt I x₀ x₀)`.
* `Dynamics.exists_chartTranslationDiffeo`: produces a weak-Whitney-continuous smooth family of
  diffeomorphisms supported in `U`, equal to the identity at `0`, that act by coordinate
  translation on an open neighborhood of `x₀`.
* `Dynamics.exists_chartLinearDiffeo`: produces a weak-Whitney-continuous smooth family of
  diffeomorphisms supported in `U`, equal to the identity at `0` and fixing `x₀`, whose chart
  coordinate representation on an open neighborhood of `x₀` is `u ↦ u + t • B (u - u₀)`.

## References

* M. W. Hirsch, *Differential Topology*, Graduate Texts in Mathematics 33, Springer, 1976.
* J. W. Milnor, *Topology from the Differentiable Viewpoint*, University Press of Virginia, 1965.
-/

public section

open Bundle Filter Manifold Metric Set Topology
open scoped ContDiff Manifold Topology

namespace Dynamics

section ScalarBumpExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

/-- Given a point `x₀` in an open set `U ⊆ M`, a scalar value `c : ℝ`, and a covector
`α : TangentSpace I x₀ →L[ℝ] ℝ`, there exists a smooth scalar function `ψ : C^∞⟮I, M; ℝ⟯`
whose topological support lies in `U`, with `ψ x₀ = c` and `mvfderiv I ψ x₀ = α`. -/
theorem exists_contMDiffMap_tsupport_subset_eq_val_mvfderiv
    (x₀ : M) {U : Set M} (hU : IsOpen U) (hx₀ : x₀ ∈ U)
    (c : ℝ) (α : TangentSpace I x₀ →L[ℝ] ℝ) :
    ∃ ψ : C^∞⟮I, M; ℝ⟯,
      tsupport (ψ : M → ℝ) ⊆ U ∧ ψ x₀ = c ∧ mvfderiv I (ψ : M → ℝ) x₀ = α := by
  obtain ⟨ρ, hρU, -⟩ :=
    (SmoothBumpFunction.nhds_basis_support (I := I) (hU.mem_nhds hx₀)).mem_iff.mp
      (hU.mem_nhds hx₀)
  let αE : E →L[ℝ] ℝ := α
  let aff : E → ℝ := fun u ↦ c + αE (u - extChartAt I x₀ x₀)
  let g : M → ℝ := fun y ↦ aff (extChartAt I x₀ y)
  have haff : ContDiff ℝ ∞ aff :=
    contDiff_const.add (αE.contDiff.comp (contDiff_id.sub contDiff_const))
  have hg : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ g (chartAt H x₀).source :=
    haff.contMDiff.comp_contMDiffOn contMDiffOn_extChartAt
  have hψ_smooth : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y ↦ ρ y * g y) := by
    simpa only [smul_eq_mul] using ρ.contMDiff_smul hg
  let ψ : C^∞⟮I, M; ℝ⟯ := ⟨fun y ↦ ρ y * g y, hψ_smooth⟩
  refine ⟨ψ, ?_, ?_, ?_⟩
  · exact (tsupport_mul_subset_left (f := (ρ : M → ℝ)) (g := g)).trans hρU
  · simp [ψ, g, aff]
  · have hev : (ψ : M → ℝ) =ᶠ[𝓝 x₀] g := by
      filter_upwards [ρ.eventuallyEq_one] with y hy
      simp [ψ, hy]
    rw [hev.mvfderiv_eq]
    have hdiff_aff : DifferentiableAt ℝ aff (extChartAt I x₀ x₀) :=
      (haff.differentiable (by simp)) _
    have hmdiff_aff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) aff (extChartAt I x₀ x₀) :=
      hdiff_aff.mdifferentiableAt
    have hmdiff_chart : MDifferentiableAt I 𝓘(ℝ, E) (extChartAt I x₀) x₀ :=
      mdifferentiableAt_extChartAt (mem_chart_source H x₀)
    have hfd : HasFDerivAt aff αE (extChartAt I x₀ x₀) := by
      have h1 : HasFDerivAt (fun u : E ↦ u - extChartAt I x₀ x₀)
          (ContinuousLinearMap.id ℝ E) (extChartAt I x₀ x₀) :=
        (hasFDerivAt_id _).sub_const _
      simpa [aff] using (αE.hasFDerivAt.comp _ h1).const_add c
    ext v
    change mvfderiv I (aff ∘ extChartAt I x₀) x₀ v = α v
    rw [mvfderiv_comp_apply x₀ hmdiff_aff hmdiff_chart v, mvfderiv_eq_fderiv,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      NormedSpace.fromTangentSpace_apply]
    have hself : (mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) x₀ v : E) = v :=
      DFunLike.congr_fun (mfderiv_extChartAt_self (I := I) (x := x₀)) v
    rw [hself, hfd.fderiv]
    rfl

/-- Given an open partial homeomorph `φ : OpenPartialHomeomorph M F` that is `C^∞` on `φ.source`,
a point `x₀ ∈ U ∩ φ.source` with `U` open, and a smooth function `g : F → ℝ`, there exist a
globally smooth scalar function `ψ : C^∞⟮I, M; ℝ⟯` and an open neighborhood `V ⊆ U ∩ φ.source`
of `x₀` such that `tsupport ψ ⊆ U ∩ φ.source` and `ψ y = g (φ y)` for all `y ∈ V`. -/
theorem exists_contMDiffMap_eqOn_of_openPartialHomeomorph
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (φ : OpenPartialHomeomorph M F) (hφ : ContMDiffOn I 𝓘(ℝ, F) ∞ φ φ.source)
    {x₀ : M} (hx₀φ : x₀ ∈ φ.source)
    {U : Set M} (hU : IsOpen U) (hx₀U : x₀ ∈ U)
    {g : F → ℝ} (hg : ContDiff ℝ ∞ g) :
    ∃ (ψ : C^∞⟮I, M; ℝ⟯) (V : Set M),
      IsOpen V ∧ x₀ ∈ V ∧ V ⊆ U ∩ φ.source ∧
      tsupport (ψ : M → ℝ) ⊆ U ∩ φ.source ∧ ∀ y ∈ V, ψ y = g (φ y) := by
  have hUφ : IsOpen (U ∩ φ.source) := hU.inter φ.open_source
  have hx₀Uφ : x₀ ∈ U ∩ φ.source := ⟨hx₀U, hx₀φ⟩
  obtain ⟨ρ, hρUφ, -⟩ :=
    (SmoothBumpFunction.nhds_basis_support (I := I) (hUφ.mem_nhds hx₀Uφ)).mem_iff.mp
      (hUφ.mem_nhds hx₀Uφ)
  have hψ_smooth : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y ↦ ρ y * g (φ y)) := by
    intro y
    by_cases hy : y ∈ U ∩ φ.source
    · have hφy : ContMDiffAt I 𝓘(ℝ, F) ∞ φ y :=
        hφ.contMDiffAt (φ.open_source.mem_nhds hy.2)
      have hgy : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun z ↦ g (φ z)) y :=
        (hg.contMDiff (φ y)).comp y hφy
      exact (ρ.contMDiff y).mul hgy
    · have hy_supp : y ∉ tsupport (ρ : M → ℝ) := fun h ↦ hy (hρUφ h)
      have h0 : (fun z ↦ ρ z * g (φ z)) =ᶠ[𝓝 y] (fun _ ↦ (0 : ℝ)) := by
        filter_upwards [(isClosed_tsupport (ρ : M → ℝ)).isOpen_compl.mem_nhds hy_supp] with z hz
        have hρz : ρ z = 0 := image_eq_zero_of_notMem_tsupport hz
        simp [hρz]
      exact contMDiffAt_const.congr_of_eventuallyEq h0
  let ψ : C^∞⟮I, M; ℝ⟯ := ⟨fun y ↦ ρ y * g (φ y), hψ_smooth⟩
  obtain ⟨W, hW_sub, hW_open, hx₀W⟩ := eventually_nhds_iff.mp ρ.eventuallyEq_one
  refine ⟨ψ, W ∩ (U ∩ φ.source), hW_open.inter hUφ, ⟨hx₀W, hx₀Uφ⟩, inter_subset_right, ?_, ?_⟩
  · exact (tsupport_mul_subset_left (f := (ρ : M → ℝ)) (g := fun y ↦ g (φ y))).trans hρUφ
  · intro y hy
    have hρy : ρ y = 1 := hW_sub y hy.1
    simp [ψ, hρy]

end ScalarBumpExtension

section ChartVectorFieldPerturbation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

/-- Given `x₀` in an open set `U ⊆ M`, there exist an open neighborhood
`V ⊆ U ∩ (extChartAt I x₀).source` of `x₀` and a linear map
`shiftVF : E →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯`, continuous into
`smoothVectorFieldTopology I M`, such that each `shiftVF v` vanishes outside `U` and pushes forward
under `extChartAt I x₀` to the constant vector `v` on `V`. -/
theorem exists_vectorField_chartShift
    (x₀ : M) {U : Set M} (hU : IsOpen U) (hx₀ : x₀ ∈ U) :
    let _ := smoothVectorFieldTopology I M
    ∃ (V : Set M) (shiftVF : E →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯),
      IsOpen V ∧ x₀ ∈ V ∧ V ⊆ U ∩ (extChartAt I x₀).source ∧
      Continuous shiftVF ∧
      (∀ v y, y ∉ U → shiftVF v y = 0) ∧
      (∀ v y, y ∈ V → mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) y (shiftVF v y) = v) := by
  let _ := smoothVectorFieldTopology I M
  let _ : IsTopologicalAddGroup Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    isTopologicalAddGroup_smoothVectorFieldTopology I M
  let _ : ContinuousSMul ℝ Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    continuousSMul_smoothVectorFieldTopology I M
  obtain ⟨ρ, hρt, hρU⟩ :=
    TauCeti.exists_contDiffBump_extChartAt_subset (I := I) BoundarylessManifold.isInteriorPoint
      (hU.mem_nhds hx₀)
  let mkSec : E → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ := fun v ↦
    ⟨TauCeti.bumpChartField (I := I) x₀ ρ v,
      TauCeti.contMDiff_bumpChartField (I := I) v (n := ∞) (m := ⊤) (by simp) hρt⟩
  let shiftVF : E →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    { toFun := mkSec
      map_add' := fun v w ↦ by
        ext y
        change TauCeti.bumpChartField (I := I) x₀ ρ (v + w) y =
          TauCeti.bumpChartField (I := I) x₀ ρ v y + TauCeti.bumpChartField (I := I) x₀ ρ w y
        simp only [TauCeti.bumpChartField_def]
        let fvw : (p : E) → TangentSpace 𝓘(ℝ, E) p := fun p ↦ (ρ p : ℝ) • (v + w)
        let fv : (p : E) → TangentSpace 𝓘(ℝ, E) p := fun p ↦ (ρ p : ℝ) • v
        let fw : (p : E) → TangentSpace 𝓘(ℝ, E) p := fun p ↦ (ρ p : ℝ) • w
        change TauCeti.chartField (I := I) x₀ fvw y =
          TauCeti.chartField (I := I) x₀ fv y + TauCeti.chartField (I := I) x₀ fw y
        by_cases hy : y ∈ (extChartAt I x₀).source
        · rw [TauCeti.chartField_of_mem hy, TauCeti.chartField_of_mem hy,
            TauCeti.chartField_of_mem hy, VectorField.mpullback_apply,
            VectorField.mpullback_apply, VectorField.mpullback_apply]
          simp only [fvw, fv, fw, smul_add]
          exact map_add _ _ _
        · rw [TauCeti.chartField_of_notMem hy, TauCeti.chartField_of_notMem hy,
            TauCeti.chartField_of_notMem hy, add_zero]
      map_smul' := fun c v ↦ by
        ext y
        change TauCeti.bumpChartField (I := I) x₀ ρ (c • v) y =
          c • TauCeti.bumpChartField (I := I) x₀ ρ v y
        simp only [TauCeti.bumpChartField_def]
        let fcv : (p : E) → TangentSpace 𝓘(ℝ, E) p := fun p ↦ (ρ p : ℝ) • (c • v)
        let fv : (p : E) → TangentSpace 𝓘(ℝ, E) p := fun p ↦ (ρ p : ℝ) • v
        change TauCeti.chartField (I := I) x₀ fcv y =
          c • TauCeti.chartField (I := I) x₀ fv y
        by_cases hy : y ∈ (extChartAt I x₀).source
        · rw [TauCeti.chartField_of_mem hy, TauCeti.chartField_of_mem hy,
            VectorField.mpullback_apply, VectorField.mpullback_apply]
          simp only [fcv, fv, smul_comm (ρ _)]
          exact map_smul _ _ _
        · rw [TauCeti.chartField_of_notMem hy, TauCeti.chartField_of_notMem hy, smul_zero] }
  let V : Set M :=
    (extChartAt I x₀).source ∩ (extChartAt I x₀) ⁻¹' ball (extChartAt I x₀ x₀) ρ.rIn
  refine ⟨V, shiftVF, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact isOpen_extChartAt_preimage' (I := I) x₀ isOpen_ball
  · exact ⟨mem_extChartAt_source x₀, mem_ball_self ρ.rIn_pos⟩
  · intro y hy
    refine ⟨hρU ⟨extChartAt I x₀ y, ?_, (extChartAt I x₀).left_inv hy.1⟩, hy.1⟩
    exact closedBall_subset_closedBall ρ.rIn_lt_rOut.le (ball_subset_closedBall hy.2)
  · let b := Module.finBasis ℝ E
    have hfun : (shiftVF : E → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) =
        fun v ↦ ∑ i, b.equivFun v i • shiftVF (b i) := by
      funext v
      conv_lhs => rw [← b.sum_equivFun v]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul]
    rw [hfun]
    have hsum : ∀ s : Finset (Fin (Module.finrank ℝ E)),
        Continuous (fun v : E ↦ ∑ i ∈ s, b.equivFun v i • shiftVF (b i)) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simpa using continuous_const
      | cons a s ha ih =>
        have hcoord : Continuous (fun v : E ↦ b.equivFun v a) :=
          (continuous_apply a).comp b.equivFun.toContinuousLinearEquiv.continuous
        have hterm : Continuous (fun v : E ↦ b.equivFun v a • shiftVF (b a)) :=
          hcoord.smul continuous_const
        exact (hterm.add ih).congr fun v ↦ by simp only [Pi.add_apply, Finset.sum_cons]
    exact hsum Finset.univ
  · intro v y hyU
    have hyK : y ∉ (extChartAt I x₀).symm '' closedBall (extChartAt I x₀ x₀) ρ.rOut :=
      fun h ↦ hyU (hρU h)
    exact TauCeti.bumpChartField_eq_zero (I := I) v hyK
  · intro v y hyV
    have hp_ball : extChartAt I x₀ y ∈ ball (extChartAt I x₀ x₀) ρ.rIn := hyV.2
    have hp_target : extChartAt I x₀ y ∈ (extChartAt I x₀).target :=
      hρt (closedBall_subset_closedBall ρ.rIn_lt_rOut.le (ball_subset_closedBall hp_ball))
    have hval : shiftVF v y =
        mfderivWithin 𝓘(ℝ, E) I (extChartAt I x₀).symm (range I) (extChartAt I x₀ y) v := by
      have h1 := TauCeti.bumpChartField_extChartAt_symm_of_mem_ball (I := I) v hρt hp_ball
      rwa [(extChartAt I x₀).left_inv hyV.1] at h1
    rw [hval]
    have hcomp := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (I := I) hp_target
    rw [(extChartAt I x₀).left_inv hyV.1] at hcomp
    exact DFunLike.congr_fun hcomp v

/-- Given `x₀` in an open set `U ⊆ M` and a continuous linear operator `B : E →L[ℝ] E`, there exist
an open neighborhood `V ⊆ U ∩ (extChartAt I x₀).source` of `x₀` and a smooth vector field `Y`
vanishing outside `U` and at `x₀` whose pushforward under `extChartAt I x₀` on `V` is
`y ↦ B (extChartAt I x₀ y - extChartAt I x₀ x₀)`. -/
theorem exists_vectorField_chartLinear
    (x₀ : M) {U : Set M} (hU : IsOpen U) (hx₀ : x₀ ∈ U) (B : E →L[ℝ] E) :
    ∃ (V : Set M) (Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯),
      IsOpen V ∧ x₀ ∈ V ∧ V ⊆ U ∩ (extChartAt I x₀).source ∧
      (∀ y, y ∉ U → Y y = 0) ∧
      Y x₀ = 0 ∧
      (∀ y ∈ V,
        mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) y (Y y) =
          B (extChartAt I x₀ y - extChartAt I x₀ x₀)) := by
  obtain ⟨ρ, hρt, hρU⟩ :=
    TauCeti.exists_contDiffBump_extChartAt_subset (I := I) BoundarylessManifold.isInteriorPoint
      (hU.mem_nhds hx₀)
  let w : (p : E) → TangentSpace 𝓘(ℝ, E) p := fun p ↦
    ((ρ p : ℝ) • B (p - extChartAt I x₀ x₀) : E)
  have hw_smooth : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (fun p ↦ (⟨p, w p⟩ : TangentBundle 𝓘(ℝ, E) E)) :=
    contMDiff_vectorSpace_iff_contDiff.2
      (ρ.contDiff.smul (B.contDiff.comp (contDiff_id.sub contDiff_const)))
  have hw_zero : ∀ p ∉ closedBall (extChartAt I x₀ x₀) ρ.rOut, w p = 0 := by
    intro p hp
    have hρp : ρ p = 0 := Function.notMem_support.1 fun h ↦
      hp (ball_subset_closedBall (ρ.support_eq ▸ h))
    simp only [w, hρp, zero_smul]
    rfl
  let Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ⟨TauCeti.chartField (I := I) x₀ w,
      TauCeti.contMDiff_chartField (I := I) (n := ∞) (m := ∞) (by simp)
        hw_smooth (isCompact_closedBall _ _) hρt hw_zero⟩
  let V : Set M :=
    (extChartAt I x₀).source ∩ (extChartAt I x₀) ⁻¹' ball (extChartAt I x₀ x₀) ρ.rIn
  refine ⟨V, Y, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact isOpen_extChartAt_preimage' (I := I) x₀ isOpen_ball
  · exact ⟨mem_extChartAt_source x₀, mem_ball_self ρ.rIn_pos⟩
  · intro y hy
    refine ⟨hρU ⟨extChartAt I x₀ y, ?_, (extChartAt I x₀).left_inv hy.1⟩, hy.1⟩
    exact closedBall_subset_closedBall ρ.rIn_lt_rOut.le (ball_subset_closedBall hy.2)
  · intro y hyU
    have hyK : y ∉ (extChartAt I x₀).symm '' closedBall (extChartAt I x₀ x₀) ρ.rOut :=
      fun h ↦ hyU (hρU h)
    exact TauCeti.chartField_eq_zero (I := I) hw_zero hyK
  · have hmem : extChartAt I x₀ x₀ ∈ (extChartAt I x₀).target :=
      hρt (mem_closedBall_self ρ.rOut_pos.le)
    have hw0 : w (extChartAt I x₀ x₀) = (0 : TangentSpace 𝓘(ℝ, E) (extChartAt I x₀ x₀)) := by
      simp only [w, sub_self, map_zero, smul_zero]
      rfl
    have h1 := TauCeti.chartField_extChartAt_symm (I := I) (w := w) hmem hw0
    rw [map_zero, (extChartAt I x₀).left_inv (mem_extChartAt_source x₀)] at h1
    exact h1
  · intro y hyV
    have hp_ball : extChartAt I x₀ y ∈ ball (extChartAt I x₀ x₀) ρ.rIn := hyV.2
    have hp_target : extChartAt I x₀ y ∈ (extChartAt I x₀).target :=
      hρt (closedBall_subset_closedBall ρ.rIn_lt_rOut.le (ball_subset_closedBall hp_ball))
    have hρ1 : ρ (extChartAt I x₀ y) = 1 := ρ.one_of_mem_closedBall (ball_subset_closedBall hp_ball)
    have hwp : w (extChartAt I x₀ y) = B (extChartAt I x₀ y - extChartAt I x₀ x₀) := by
      simp only [w, hρ1, one_smul]
      rfl
    have hval := TauCeti.chartField_extChartAt_symm (I := I) (w := w) hp_target hwp
    rw [(extChartAt I x₀).left_inv hyV.1] at hval
    change mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) y (TauCeti.chartField (I := I) x₀ w y) = _
    rw [hval]
    have hcomp := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (I := I) hp_target
    rw [(extChartAt I x₀).left_inv hyV.1] at hcomp
    exact DFunLike.congr_fun hcomp _

end ChartVectorFieldPerturbation

section ChartDiffeomorphismPerturbation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A smooth perturbation `u ↦ u + h u` of the identity on a finite-dimensional real normed space
`E` with `‖fderiv ℝ h u‖ ≤ 1 / 2` everywhere is a global `C^∞` diffeomorphism of `E`. -/
noncomputable def diffeomorphOfCompactPerturbation
    (h : E → E) (hh : ContDiff ℝ ∞ h) (hlip : ∀ u, ‖fderiv ℝ h u‖ ≤ 1 / 2) :
    E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E := by
  let f : E → E := fun u ↦ u + h u
  have hdiff : Differentiable ℝ h := hh.differentiable (by simp)
  have hLip : LipschitzWith (1 / 2 : NNReal) h := by
    refine lipschitzWith_of_nnNorm_fderiv_le hdiff fun u ↦ ?_
    exact_mod_cast hlip u
  have hbij : Function.Bijective f := by
    constructor
    · intro u v huv
      have hsub : u - v = h v - h u := by
        have h1 : u + h u = v + h v := huv
        calc
          u - v = (u + h u) - (v + h v) + (h v - h u) := by abel
          _ = h v - h u := by rw [h1, sub_self, zero_add]
      have hle : ‖u - v‖ ≤ (1 / 2 : ℝ) * ‖u - v‖ := by
        calc
          ‖u - v‖ = ‖h v - h u‖ := by rw [hsub]
          _ ≤ (1 / 2 : ℝ) * ‖v - u‖ := by simpa [dist_eq_norm] using hLip.dist_le_mul v u
          _ = (1 / 2 : ℝ) * ‖u - v‖ := by rw [norm_sub_rev]
      have hzero : ‖u - v‖ = 0 := by linarith [norm_nonneg (u - v)]
      exact sub_eq_zero.mp (norm_eq_zero.mp hzero)
    · intro w
      let T : E → E := fun u ↦ w - h u
      have hT : ContractingWith (1 / 2 : NNReal) T := by
        refine ⟨by norm_num, ?_⟩
        intro u v
        have h1 : edist (T u) (T v) = edist (h u) (h v) := by
          simp only [T, eDist_eq_eNorm_sub, sub_sub_sub_cancel_left]
          rw [← eNorm_neg, neg_sub]
        rw [h1]
        exact hLip u v
      obtain ⟨u, hu, -, -⟩ := hT.exists_fixedPoint 0 (edist_ne_top _ _)
      refine ⟨u, ?_⟩
      change u + h u = w
      have hu' : w - h u = u := hu
      calc
        u + h u = (w - h u) + h u := by rw [hu']
        _ = w := sub_add_cancel w (h u)
  have hf_smooth : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f :=
    (contDiff_id.add hh).contMDiff
  have hloc : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f := by
    refine TauCeti.isLocalDiffeomorph_of_mfderiv_eq hf_smooth (by simp) fun u ↦ ?_
    have hnorm : ‖-fderiv ℝ h u‖ < 1 := by
      rw [norm_neg]
      linarith [hlip u]
    let e₀ : E ≃L[ℝ] E :=
      ContinuousLinearEquiv.unitsEquiv ℝ E (Units.oneSub (-fderiv ℝ h u) hnorm)
    let e : TangentSpace 𝓘(ℝ, E) u ≃L[ℝ] TangentSpace 𝓘(ℝ, E) (f u) :=
      (NormedSpace.fromTangentSpace u).trans
        (e₀.trans (NormedSpace.fromTangentSpace (f u)).symm)
    refine ⟨e, ?_⟩
    rw [mfderiv_eq_fderiv]
    have hfd : fderiv ℝ f u = ContinuousLinearMap.id ℝ E + fderiv ℝ h u := by
      have h1 : HasFDerivAt f (ContinuousLinearMap.id ℝ E + fderiv ℝ h u) u :=
        (hasFDerivAt_id u).add (hdiff u).hasFDerivAt
      exact h1.fderiv
    rw [hfd]
    ext v
    change (NormedSpace.fromTangentSpace (f u)).symm
        (e₀ (NormedSpace.fromTangentSpace u v)) = _
    have he₀ : e₀ (NormedSpace.fromTangentSpace u v) =
        NormedSpace.fromTangentSpace u v +
          fderiv ℝ h u (NormedSpace.fromTangentSpace u v) := by
      change (1 - -fderiv ℝ h u) (NormedSpace.fromTangentSpace u v) = _
      simp [sub_neg_eq_add]
    rw [he₀]
    simp
  exact hloc.diffeomorphOfBijective hbij

/-- Pointwise evaluation of `diffeomorphOfCompactPerturbation`. -/
@[simp, grind =]
theorem diffeomorphOfCompactPerturbation_apply
    (h : E → E) (hh : ContDiff ℝ ∞ h) (hlip : ∀ u, ‖fderiv ℝ h u‖ ≤ 1 / 2) (u : E) :
    diffeomorphOfCompactPerturbation h hh hlip u = u + h u :=
  congrFun (IsLocalDiffeomorph.coe_diffeomorphOfBijective _ _) u

private theorem mapsTo_of_bijective_eq_id_compl
    {α : Type*} {φ : α → α} (hbij : Function.Bijective φ) {K : Set α}
    (hK : ∀ u ∉ K, φ u = u) : MapsTo φ K K := by
  intro u hu
  by_contra hnot
  have h1 : φ (φ u) = φ u := hK (φ u) hnot
  have h2 : φ u = u := hbij.injective h1
  exact hnot (h2.symm ▸ hu)

private theorem mapsTo_symm_of_eq_id_compl
    {α : Type*} (φ : α ≃ α) {K : Set α} (hK : ∀ u ∉ K, φ u = u) :
    ∀ u ∉ K, φ.symm u = u := by
  intro u hu
  exact φ.symm_apply_eq.mpr (hK u hu).symm

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

omit [FiniteDimensional ℝ E] in
private theorem contMDiff_chartGlue
    (x₀ : M) {K : Set E} (hK : IsCompact K) (hKt : K ⊆ (extChartAt I x₀).target)
    {φ : E → E} (hφ : ContDiff ℝ ∞ φ) (hφK : ∀ u ∉ K, φ u = u)
    (hφ_maps : MapsTo φ K K) :
    ContMDiff I I ∞ (fun y ↦
      let _ := Classical.dec (y ∈ (extChartAt I x₀).source)
      if y ∈ (extChartAt I x₀).source then
        (extChartAt I x₀).symm (φ (extChartAt I x₀ y))
      else y) := by
  have hφ_target : MapsTo φ (extChartAt I x₀).target (extChartAt I x₀).target := by
    intro u hu
    by_cases huK : u ∈ K
    · exact hKt (hφ_maps huK)
    · rwa [hφK u huK]
  intro y
  by_cases hy : y ∈ (extChartAt I x₀).source
  · have hmem_t : φ (extChartAt I x₀ y) ∈ (extChartAt I x₀).target :=
      hφ_target ((extChartAt I x₀).map_source hy)
    have h1 : ContMDiffAt I 𝓘(ℝ, E) ∞ (extChartAt I x₀) y :=
      contMDiffAt_extChartAt' (by rwa [← extChartAt_source (I := I)])
    have h2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ (extChartAt I x₀ y) := hφ.contMDiff _
    have h3 : ContMDiffAt 𝓘(ℝ, E) I ∞ (extChartAt I x₀).symm (φ (extChartAt I x₀ y)) :=
      (contMDiffOn_extChartAt_symm x₀).contMDiffAt
        ((isOpen_extChartAt_target x₀).mem_nhds hmem_t)
    have hcomp : ContMDiffAt I I ∞
        (fun z ↦ (extChartAt I x₀).symm (φ (extChartAt I x₀ z))) y :=
      h3.comp y (h2.comp y h1)
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards [extChartAt_source_mem_nhds' hy] with z hz
    simp only [hz, ↓reduceIte]
  · have hL : IsClosed ((extChartAt I x₀).symm '' K) :=
      (hK.image_of_continuousOn ((continuousOn_extChartAt_symm x₀).mono hKt)).isClosed
    have hyL : y ∉ (extChartAt I x₀).symm '' K := by
      rintro ⟨u, huK, rfl⟩
      exact hy ((extChartAt I x₀).map_target (hKt huK))
    refine contMDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [hL.isOpen_compl.mem_nhds hyL] with z hz
    by_cases hzs : z ∈ (extChartAt I x₀).source
    · have huK : extChartAt I x₀ z ∉ K :=
        fun h ↦ hz ⟨extChartAt I x₀ z, h, (extChartAt I x₀).left_inv hzs⟩
      simp only [hzs, ↓reduceIte, hφK _ huK, (extChartAt I x₀).left_inv hzs, id_eq]
    · simp only [hzs, ↓reduceIte, id_eq]

/-- Transplant a compactly supported small `C^∞` perturbation `u ↦ u + h u` on `E` (supported in a
compact subset `K ⊆ (extChartAt I x₀).target` with `‖fderiv ℝ h u‖ ≤ 1 / 2`) into a global `C^∞`
diffeomorphism of `M`. -/
noncomputable def chartPerturbationDiffeo
    (x₀ : M) (h : E → E) {K : Set E} (hK : IsCompact K)
    (hKt : K ⊆ (extChartAt I x₀).target) (hh : ContDiff ℝ ∞ h)
    (hhK : ∀ u ∉ K, h u = 0) (hlip : ∀ u, ‖fderiv ℝ h u‖ ≤ 1 / 2) :
    M ≃ₘ^∞⟮I, I⟯ M := by
  let φ : E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E := diffeomorphOfCompactPerturbation h hh hlip
  have hφK : ∀ u ∉ K, φ u = u := fun u hu ↦ by
    rw [diffeomorphOfCompactPerturbation_apply, hhK u hu, add_zero]
  have hφ_maps : MapsTo φ K K := mapsTo_of_bijective_eq_id_compl φ.bijective hφK
  have hφinvK : ∀ u ∉ K, φ.symm u = u := mapsTo_symm_of_eq_id_compl φ.toEquiv hφK
  have hφinv_maps : MapsTo φ.symm K K := mapsTo_of_bijective_eq_id_compl φ.symm.bijective hφinvK
  have hφ_target : MapsTo φ (extChartAt I x₀).target (extChartAt I x₀).target := by
    intro u hu
    by_cases huK : u ∈ K
    · exact hKt (hφ_maps huK)
    · rwa [hφK u huK]
  have hφinv_target : MapsTo φ.symm (extChartAt I x₀).target (extChartAt I x₀).target := by
    intro u hu
    by_cases huK : u ∈ K
    · exact hKt (hφinv_maps huK)
    · rwa [hφinvK u huK]
  let toFun : M → M := fun y ↦
    let _ := Classical.dec (y ∈ (extChartAt I x₀).source)
    if y ∈ (extChartAt I x₀).source then
      (extChartAt I x₀).symm (φ (extChartAt I x₀ y))
    else y
  let invFun : M → M := fun y ↦
    let _ := Classical.dec (y ∈ (extChartAt I x₀).source)
    if y ∈ (extChartAt I x₀).source then
      (extChartAt I x₀).symm (φ.symm (extChartAt I x₀ y))
    else y
  exact
    { toFun := toFun
      invFun := invFun
      left_inv := fun y ↦ by
        by_cases hy : y ∈ (extChartAt I x₀).source
        · have ht : φ (extChartAt I x₀ y) ∈ (extChartAt I x₀).target :=
            hφ_target ((extChartAt I x₀).map_source hy)
          have hmem : (extChartAt I x₀).symm (φ (extChartAt I x₀ y)) ∈ (extChartAt I x₀).source :=
            (extChartAt I x₀).map_target ht
          simp only [toFun, invFun, hy, ↓reduceIte, hmem, (extChartAt I x₀).right_inv ht,
            Diffeomorph.symm_apply_apply, (extChartAt I x₀).left_inv hy]
        · simp only [toFun, invFun, hy, ↓reduceIte]
      right_inv := fun y ↦ by
        by_cases hy : y ∈ (extChartAt I x₀).source
        · have ht : φ.symm (extChartAt I x₀ y) ∈ (extChartAt I x₀).target :=
            hφinv_target ((extChartAt I x₀).map_source hy)
          have hmem :
              (extChartAt I x₀).symm (φ.symm (extChartAt I x₀ y)) ∈ (extChartAt I x₀).source :=
            (extChartAt I x₀).map_target ht
          simp only [toFun, invFun, hy, ↓reduceIte, hmem, (extChartAt I x₀).right_inv ht,
            Diffeomorph.apply_symm_apply, (extChartAt I x₀).left_inv hy]
        · simp only [toFun, invFun, hy, ↓reduceIte]
      contMDiff_toFun :=
        contMDiff_chartGlue x₀ hK hKt φ.contMDiff.contDiff hφK hφ_maps
      contMDiff_invFun :=
        contMDiff_chartGlue x₀ hK hKt φ.symm.contMDiff.contDiff hφinvK hφinv_maps }

/-- On the chart domain `(extChartAt I x₀).source`, `chartPerturbationDiffeo` acts by adding `h`
in chart coordinates. -/
theorem chartPerturbationDiffeo_apply_of_mem_source
    (x₀ : M) (h : E → E) {K : Set E} (hK : IsCompact K)
    (hKt : K ⊆ (extChartAt I x₀).target) (hh : ContDiff ℝ ∞ h)
    (hhK : ∀ u ∉ K, h u = 0) (hlip : ∀ u, ‖fderiv ℝ h u‖ ≤ 1 / 2)
    {y : M} (hy : y ∈ (extChartAt I x₀).source) :
    chartPerturbationDiffeo x₀ h hK hKt hh hhK hlip y =
      (extChartAt I x₀).symm (extChartAt I x₀ y + h (extChartAt I x₀ y)) := by
  change (let _ := Classical.dec (y ∈ (extChartAt I x₀).source);
    if y ∈ (extChartAt I x₀).source then
      (extChartAt I x₀).symm (diffeomorphOfCompactPerturbation h hh hlip (extChartAt I x₀ y))
    else y) = _
  simp only [hy, ↓reduceIte, diffeomorphOfCompactPerturbation_apply]

/-- Outside the compact image `(extChartAt I x₀).symm '' K`, `chartPerturbationDiffeo` is the
identity map. -/
theorem chartPerturbationDiffeo_apply_of_notMem
    (x₀ : M) (h : E → E) {K : Set E} (hK : IsCompact K)
    (hKt : K ⊆ (extChartAt I x₀).target) (hh : ContDiff ℝ ∞ h)
    (hhK : ∀ u ∉ K, h u = 0) (hlip : ∀ u, ‖fderiv ℝ h u‖ ≤ 1 / 2)
    {y : M} (hy : y ∉ (extChartAt I x₀).symm '' K) :
    chartPerturbationDiffeo x₀ h hK hKt hh hhK hlip y = y := by
  by_cases hys : y ∈ (extChartAt I x₀).source
  · rw [chartPerturbationDiffeo_apply_of_mem_source x₀ h hK hKt hh hhK hlip hys]
    have huK : extChartAt I x₀ y ∉ K :=
      fun hmem ↦ hy ⟨extChartAt I x₀ y, hmem, (extChartAt I x₀).left_inv hys⟩
    rw [hhK _ huK, add_zero, (extChartAt I x₀).left_inv hys]
  · change (let _ := Classical.dec (y ∈ (extChartAt I x₀).source);
      if y ∈ (extChartAt I x₀).source then
        (extChartAt I x₀).symm (diffeomorphOfCompactPerturbation h hh hlip (extChartAt I x₀ y))
      else y) = y
    simp only [hys, ↓reduceIte]

/-- `chartPerturbationDiffeo` maps `(extChartAt I x₀).source` into itself. -/
theorem chartPerturbationDiffeo_mem_source
    (x₀ : M) (h : E → E) {K : Set E} (hK : IsCompact K)
    (hKt : K ⊆ (extChartAt I x₀).target) (hh : ContDiff ℝ ∞ h)
    (hhK : ∀ u ∉ K, h u = 0) (hlip : ∀ u, ‖fderiv ℝ h u‖ ≤ 1 / 2)
    {y : M} (hy : y ∈ (extChartAt I x₀).source) :
    chartPerturbationDiffeo x₀ h hK hKt hh hhK hlip y ∈ (extChartAt I x₀).source := by
  rw [chartPerturbationDiffeo_apply_of_mem_source x₀ h hK hKt hh hhK hlip hy]
  let φ := diffeomorphOfCompactPerturbation h hh hlip
  have hφK : ∀ u ∉ K, φ u = u := fun u hu ↦ by
    rw [diffeomorphOfCompactPerturbation_apply, hhK u hu, add_zero]
  have hφ_maps : MapsTo φ K K := mapsTo_of_bijective_eq_id_compl φ.bijective hφK
  have hmem_t : extChartAt I x₀ y + h (extChartAt I x₀ y) ∈ (extChartAt I x₀).target := by
    by_cases huK : extChartAt I x₀ y ∈ K
    · exact hKt (by simpa [φ] using hφ_maps huK)
    · rw [hhK _ huK, add_zero]
      exact (extChartAt I x₀).map_source hy
  exact (extChartAt I x₀).map_target hmem_t

/-- In `extChartAt I x₀` coordinates, `chartPerturbationDiffeo` acts by `u ↦ u + h u`. -/
theorem extChartAt_chartPerturbationDiffeo
    (x₀ : M) (h : E → E) {K : Set E} (hK : IsCompact K)
    (hKt : K ⊆ (extChartAt I x₀).target) (hh : ContDiff ℝ ∞ h)
    (hhK : ∀ u ∉ K, h u = 0) (hlip : ∀ u, ‖fderiv ℝ h u‖ ≤ 1 / 2)
    {y : M} (hy : y ∈ (extChartAt I x₀).source) :
    extChartAt I x₀ (chartPerturbationDiffeo x₀ h hK hKt hh hhK hlip y) =
      extChartAt I x₀ y + h (extChartAt I x₀ y) := by
  rw [chartPerturbationDiffeo_apply_of_mem_source x₀ h hK hKt hh hhK hlip hy]
  let φ := diffeomorphOfCompactPerturbation h hh hlip
  have hφK : ∀ u ∉ K, φ u = u := fun u hu ↦ by
    rw [diffeomorphOfCompactPerturbation_apply, hhK u hu, add_zero]
  have hφ_maps : MapsTo φ K K := mapsTo_of_bijective_eq_id_compl φ.bijective hφK
  have hmem_t : extChartAt I x₀ y + h (extChartAt I x₀ y) ∈ (extChartAt I x₀).target := by
    by_cases huK : extChartAt I x₀ y ∈ K
    · exact hKt (by simpa [φ] using hφ_maps huK)
    · rw [hhK _ huK, add_zero]
      exact (extChartAt I x₀).map_source hy
  exact (extChartAt I x₀).right_inv hmem_t

/-- For `h = 0`, `chartPerturbationDiffeo` is the identity diffeomorphism `Diffeomorph.refl`. -/
theorem chartPerturbationDiffeo_zero
    (x₀ : M) {K : Set E} (hK : IsCompact K)
    (hKt : K ⊆ (extChartAt I x₀).target) (hh : ContDiff ℝ ∞ (fun _ : E ↦ (0 : E)))
    (hhK : ∀ u ∉ K, (0 : E) = 0) (hlip : ∀ u, ‖fderiv ℝ (fun _ : E ↦ (0 : E)) u‖ ≤ 1 / 2) :
    chartPerturbationDiffeo x₀ (fun _ ↦ 0) hK hKt hh hhK hlip = Diffeomorph.refl I M ∞ := by
  ext y
  by_cases hy : y ∈ (extChartAt I x₀).source
  · rw [chartPerturbationDiffeo_apply_of_mem_source x₀ _ hK hKt hh hhK hlip hy, add_zero,
      (extChartAt I x₀).left_inv hy]
    rfl
  · have hyK : y ∉ (extChartAt I x₀).symm '' K := by
      rintro ⟨u, huK, rfl⟩
      exact hy ((extChartAt I x₀).map_target (hKt huK))
    rw [chartPerturbationDiffeo_apply_of_notMem x₀ _ hK hKt hh hhK hlip hyK]
    rfl

private theorem contMDiff_chartPerturbationFamily
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {P : TopologicalSpace.Opens F} (x₀ : M) {K : Set E} (hK : IsCompact K)
    (hKt : K ⊆ (extChartAt I x₀).target)
    (Hfun : F → E → E)
    (hH_joint : ContDiff ℝ ∞ (fun z : F × E ↦ Hfun z.1 z.2))
    (hH_supp : ∀ p : P, ∀ u ∉ K, Hfun p.val u = 0)
    (hH_lip : ∀ p : P, ∀ u, ‖fderiv ℝ (Hfun p.val) u‖ ≤ 1 / 2) :
    ContMDiff (𝓘(ℝ, F).prod I) I ∞ (fun z : P × M ↦
      chartPerturbationDiffeo x₀ (Hfun z.1.val) hK hKt
        (hH_joint.comp (contDiff_const.prodMk contDiff_id))
        (hH_supp z.1) (hH_lip z.1) z.2) := by
  intro ⟨p, y⟩
  by_cases hy : y ∈ (extChartAt I x₀).source
  · let h_p := Hfun p.val
    have h_p_smooth : ContDiff ℝ ∞ h_p := hH_joint.comp (contDiff_const.prodMk contDiff_id)
    let φ := diffeomorphOfCompactPerturbation h_p h_p_smooth (hH_lip p)
    have hφK : ∀ u ∉ K, φ u = u := fun u hu ↦ by
      rw [diffeomorphOfCompactPerturbation_apply]
      dsimp only [h_p]
      rw [hH_supp p u hu, add_zero]
    have hφ_maps : MapsTo φ K K := mapsTo_of_bijective_eq_id_compl φ.bijective hφK
    have hmem_t : extChartAt I x₀ y +
        Hfun p.val (extChartAt I x₀ y) ∈ (extChartAt I x₀).target := by
      by_cases huK : extChartAt I x₀ y ∈ K
      · exact hKt (by simpa [φ, h_p] using hφ_maps huK)
      · rw [hH_supp p _ huK, add_zero]
        exact (extChartAt I x₀).map_source hy
    have h1 : ContMDiffAt (𝓘(ℝ, F).prod I) 𝓘(ℝ, E) ∞
        (fun z : P × M ↦ extChartAt I x₀ z.2) (p, y) :=
      (contMDiffAt_extChartAt' (by rwa [← extChartAt_source (I := I)])).comp (p, y)
        contMDiffAt_snd
    have hval : ContMDiffAt (𝓘(ℝ, F).prod I) 𝓘(ℝ, F) ∞ (fun z : P × M ↦ z.1.val) (p, y) :=
      (contMDiff_subtypeVal p).comp (p, y) contMDiffAt_fst
    have hH_md : ContMDiff (𝓘(ℝ, F).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
        (fun z : F × E ↦ Hfun z.1 z.2) :=
      contMDiff_prod_modelWithCornersSelf_iff.mpr hH_joint.contMDiff
    have h2 : ContMDiffAt (𝓘(ℝ, F).prod I) 𝓘(ℝ, E) ∞
        (fun z : P × M ↦ Hfun z.1.val (extChartAt I x₀ z.2)) (p, y) :=
      (hH_md (p.val, extChartAt I x₀ y)).comp (p, y) (hval.prodMk h1)
    have hsum : ContMDiffAt (𝓘(ℝ, F).prod I) 𝓘(ℝ, E) ∞
        (fun z : P × M ↦ extChartAt I x₀ z.2 + Hfun z.1.val (extChartAt I x₀ z.2)) (p, y) :=
      h1.add h2
    have h3 : ContMDiffAt 𝓘(ℝ, E) I ∞ (extChartAt I x₀).symm
        (extChartAt I x₀ y + Hfun p.val (extChartAt I x₀ y)) :=
      (contMDiffOn_extChartAt_symm x₀).contMDiffAt
        ((isOpen_extChartAt_target x₀).mem_nhds hmem_t)
    have hcomp := h3.comp (p, y) hsum
    refine hcomp.congr_of_eventuallyEq ?_
    have hnhds : univ ×ˢ (extChartAt I x₀).source ∈ 𝓝 (p, y) :=
      prod_mem_nhds univ_mem (extChartAt_source_mem_nhds' hy)
    filter_upwards [hnhds] with z hz
    exact chartPerturbationDiffeo_apply_of_mem_source x₀ (Hfun z.1.val) hK hKt _
      (hH_supp z.1) (hH_lip z.1) hz.2
  · have hL : IsClosed ((extChartAt I x₀).symm '' K) :=
      (hK.image_of_continuousOn ((continuousOn_extChartAt_symm x₀).mono hKt)).isClosed
    have hyL : y ∉ (extChartAt I x₀).symm '' K := by
      rintro ⟨u, huK, rfl⟩
      exact hy ((extChartAt I x₀).map_target (hKt huK))
    refine contMDiffAt_snd.congr_of_eventuallyEq ?_
    have hnhds : univ ×ˢ ((extChartAt I x₀).symm '' K)ᶜ ∈ 𝓝 (p, y) :=
      prod_mem_nhds univ_mem (hL.isOpen_compl.mem_nhds hyL)
    filter_upwards [hnhds] with z hz
    exact chartPerturbationDiffeo_apply_of_notMem x₀ (Hfun z.1.val) hK hKt _
      (hH_supp z.1) (hH_lip z.1) hz.2

omit [FiniteDimensional ℝ E] in
private theorem exists_norm_fderiv_le_of_compact_support
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : E → G} (hg : ContDiff ℝ ∞ g) {K : Set E} (hK : IsCompact K)
    (hgK : ∀ u ∉ K, g u = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : E, ‖fderiv ℝ g u‖ ≤ C := by
  have hcont : Continuous (fun u : E ↦ ‖fderiv ℝ g u‖) :=
    continuous_norm.comp (hg.continuous_fderiv (by simp))
  obtain ⟨C₀, hC₀⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max C₀ 0, le_max_right _ _, fun u ↦ ?_⟩
  by_cases hu : u ∈ K
  · have h1 := hC₀ u hu
    rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
    exact h1.trans (le_max_left _ _)
  · have h0 : g =ᶠ[𝓝 u] (fun _ ↦ (0 : G)) := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hu] with v hv
      exact hgK v hv
    rw [h0.fderiv_eq, fderiv_const_apply, norm_zero]
    exact le_max_right _ _

/-- **Compactly supported chart translation diffeomorphism family.** Given `x₀` in an open set
`U ⊆ M` on a compact boundaryless smooth manifold `M`, there exist an open neighborhood
`V ⊆ U ∩ (extChartAt I x₀).source` of `x₀`, a radius `δ > 0`, and a family of smooth
diffeomorphisms `ψ : Metric.ball (0 : E) δ → (M ≃ₘ^∞⟮I, I⟯ M)` such that:
* `ψ ⟨0, …⟩ = Diffeomorph.refl I M ∞`,
* `ψ` is continuous into `Diffeomorph.weakWhitneyTopology`,
* `ψ v y = y` for every `v` and every `y ∉ U`, and
* for every `v` and every `y ∈ V`, `ψ v y ∈ (extChartAt I x₀).source` and
  `extChartAt I x₀ (ψ v y) = extChartAt I x₀ y + v.1`. -/
theorem exists_chartTranslationDiffeo [CompactSpace M]
    (x₀ : M) {U : Set M} (hU : IsOpen U) (hx₀ : x₀ ∈ U) :
    let _ := Diffeomorph.weakWhitneyTopology (I := I) (J := I) (n := ∞) (M := M) (N := M)
    ∃ (V : Set M) (δ : ℝ) (hδ : 0 < δ)
      (ψ : ball (0 : E) δ → (M ≃ₘ^∞⟮I, I⟯ M)),
      IsOpen V ∧ x₀ ∈ V ∧ V ⊆ U ∩ (extChartAt I x₀).source ∧
      ψ ⟨0, mem_ball_self hδ⟩ = Diffeomorph.refl I M ∞ ∧
      Continuous ψ ∧
      (∀ v y, y ∉ U → ψ v y = y) ∧
      (∀ v y, y ∈ V →
        ψ v y ∈ (extChartAt I x₀).source ∧
          extChartAt I x₀ (ψ v y) = extChartAt I x₀ y + v.val) := by
  let _ := Diffeomorph.weakWhitneyTopology (I := I) (J := I) (n := ∞) (M := M) (N := M)
  obtain ⟨ρ, hρt, hρU⟩ :=
    TauCeti.exists_contDiffBump_extChartAt_subset (I := I) BoundarylessManifold.isInteriorPoint
      (hU.mem_nhds hx₀)
  let K : Set E := closedBall (extChartAt I x₀ x₀) ρ.rOut
  have hK : IsCompact K := isCompact_closedBall _ _
  have hρK : ∀ u ∉ K, ρ u = 0 := fun u hu ↦
    Function.notMem_support.1 fun h ↦ hu (ball_subset_closedBall (ρ.support_eq ▸ h))
  obtain ⟨C, hC0, hC⟩ := exists_norm_fderiv_le_of_compact_support ρ.contDiff hK hρK
  let δ : ℝ := 1 / (2 * (C + 1))
  have hδ : 0 < δ := by positivity
  let P : TopologicalSpace.Opens E := ⟨ball (0 : E) δ, isOpen_ball⟩
  let Hfun : E → E → E := fun v u ↦ (ρ u : ℝ) • v
  have hH_joint : ContDiff ℝ ∞ (fun z : E × E ↦ Hfun z.1 z.2) :=
    (ρ.contDiff.comp contDiff_snd).smul contDiff_fst
  have hH_supp : ∀ v : P, ∀ u ∉ K, Hfun v.val u = 0 := fun v u hu ↦ by
    simp only [Hfun, hρK u hu, zero_smul]
  have hH_lip : ∀ v : P, ∀ u, ‖fderiv ℝ (Hfun v.val) u‖ ≤ 1 / 2 := fun v u ↦ by
    have hfd : fderiv ℝ (Hfun v.val) u = (fderiv ℝ ρ u).smulRight v.val := by
      have h1 : HasFDerivAt (fun w : E ↦ ρ w • v.val) ((fderiv ℝ ρ u).smulRight v.val) u :=
        (((ρ.contDiff (n := ⊤)).differentiable (by simp)) u).hasFDerivAt.smul_const v.val
      exact h1.fderiv
    rw [hfd, ContinuousLinearMap.norm_smulRight_apply]
    have hv_lt : ‖v.val‖ < δ := mem_ball_zero_iff.mp v.property
    have hC1 : 0 < C + 1 := by linarith
    calc
      ‖fderiv ℝ ρ u‖ * ‖v.val‖ ≤ C * δ :=
        mul_le_mul (hC u) hv_lt.le (norm_nonneg _) hC0
      _ = C / (2 * (C + 1)) := by simp [δ, div_eq_mul_inv]
      _ ≤ (C + 1) / (2 * (C + 1)) := by
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ = 1 / 2 := by field_simp [hC1.ne']
  let ψ : P → (M ≃ₘ^∞⟮I, I⟯ M) := fun v ↦
    chartPerturbationDiffeo x₀ (Hfun v.val) hK hρt
      (hH_joint.comp (contDiff_const.prodMk contDiff_id))
      (hH_supp v) (hH_lip v)
  let V : Set M :=
    (extChartAt I x₀).source ∩ (extChartAt I x₀) ⁻¹' ball (extChartAt I x₀ x₀) ρ.rIn
  refine ⟨V, δ, hδ, ψ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact isOpen_extChartAt_preimage' (I := I) x₀ isOpen_ball
  · exact ⟨mem_extChartAt_source x₀, mem_ball_self ρ.rIn_pos⟩
  · intro y hy
    refine ⟨hρU ⟨extChartAt I x₀ y, ?_, (extChartAt I x₀).left_inv hy.1⟩, hy.1⟩
    exact closedBall_subset_closedBall ρ.rIn_lt_rOut.le (ball_subset_closedBall hy.2)
  · ext y
    by_cases hy : y ∈ (extChartAt I x₀).source
    · rw [chartPerturbationDiffeo_apply_of_mem_source x₀ _ hK hρt _ _ _ hy]
      simp only [Hfun, smul_zero, add_zero, (extChartAt I x₀).left_inv hy]
      rfl
    · have hyK : y ∉ (extChartAt I x₀).symm '' K := by
        rintro ⟨u, huK, rfl⟩
        exact hy ((extChartAt I x₀).map_target (hρt huK))
      rw [chartPerturbationDiffeo_apply_of_notMem x₀ _ hK hρt _ _ _ hyK]
      rfl
  · have hcont : Continuous (fun v : P ↦ ψ v) :=
      (contMDiff_chartPerturbationFamily (P := P) x₀ hK hρt Hfun hH_joint hH_supp
        hH_lip).continuous_diffeomorphWeakWhitney
    exact hcont
  · intro v y hyU
    have hyK : y ∉ (extChartAt I x₀).symm '' K := fun h ↦ hyU (hρU h)
    exact chartPerturbationDiffeo_apply_of_notMem x₀ _ hK hρt _ _ _ hyK
  · intro v y hyV
    refine ⟨chartPerturbationDiffeo_mem_source x₀ _ hK hρt _ _ _ hyV.1, ?_⟩
    rw [extChartAt_chartPerturbationDiffeo x₀ _ hK hρt _ _ _ hyV.1]
    have hρ1 : ρ (extChartAt I x₀ y) = 1 :=
      ρ.one_of_mem_closedBall (ball_subset_closedBall hyV.2)
    simp only [Hfun, hρ1, one_smul]

/-- **Compactly supported chart linear perturbation diffeomorphism family.** Given `x₀` in an open
set `U ⊆ M` on a compact boundaryless smooth manifold `M` and a continuous linear operator
`B : E →L[ℝ] E`, there exist an open neighborhood `V ⊆ U ∩ (extChartAt I x₀).source` of `x₀`,
a radius `δ > 0`, and a family of smooth diffeomorphisms
`τ : Metric.ball (0 : ℝ) δ → (M ≃ₘ^∞⟮I, I⟯ M)` such that:
* `τ ⟨0, …⟩ = Diffeomorph.refl I M ∞`,
* `τ` is continuous into `Diffeomorph.weakWhitneyTopology`,
* `τ t y = y` for every `t` and every `y ∉ U`,
* `τ t x₀ = x₀` for every `t`, and
* for every `t` and every `y ∈ V`, `τ t y ∈ (extChartAt I x₀).source` and
  `extChartAt I x₀ (τ t y) = extChartAt I x₀ y + t.1 • B (extChartAt I x₀ y - extChartAt I x₀ x₀)`.
-/
theorem exists_chartLinearDiffeo [CompactSpace M]
    (x₀ : M) {U : Set M} (hU : IsOpen U) (hx₀ : x₀ ∈ U) (B : E →L[ℝ] E) :
    let _ := Diffeomorph.weakWhitneyTopology (I := I) (J := I) (n := ∞) (M := M) (N := M)
    ∃ (V : Set M) (δ : ℝ) (hδ : 0 < δ)
      (τ : ball (0 : ℝ) δ → (M ≃ₘ^∞⟮I, I⟯ M)),
      IsOpen V ∧ x₀ ∈ V ∧ V ⊆ U ∩ (extChartAt I x₀).source ∧
      τ ⟨0, mem_ball_self hδ⟩ = Diffeomorph.refl I M ∞ ∧
      Continuous τ ∧
      (∀ t y, y ∉ U → τ t y = y) ∧
      (∀ t, τ t x₀ = x₀) ∧
      (∀ t y, y ∈ V →
        τ t y ∈ (extChartAt I x₀).source ∧
          extChartAt I x₀ (τ t y) =
            extChartAt I x₀ y + t.val • B (extChartAt I x₀ y - extChartAt I x₀ x₀)) := by
  let _ := Diffeomorph.weakWhitneyTopology (I := I) (J := I) (n := ∞) (M := M) (N := M)
  obtain ⟨ρ, hρt, hρU⟩ :=
    TauCeti.exists_contDiffBump_extChartAt_subset (I := I) BoundarylessManifold.isInteriorPoint
      (hU.mem_nhds hx₀)
  let K : Set E := closedBall (extChartAt I x₀ x₀) ρ.rOut
  have hK : IsCompact K := isCompact_closedBall _ _
  have hρK : ∀ u ∉ K, ρ u = 0 := fun u hu ↦
    Function.notMem_support.1 fun h ↦ hu (ball_subset_closedBall (ρ.support_eq ▸ h))
  let g : E → E := fun u ↦ (ρ u : ℝ) • B (u - extChartAt I x₀ x₀)
  have hg_smooth : ContDiff ℝ ∞ g :=
    ρ.contDiff.smul (B.contDiff.comp (contDiff_id.sub contDiff_const))
  have hgK : ∀ u ∉ K, g u = 0 := fun u hu ↦ by simp only [g, hρK u hu, zero_smul]
  obtain ⟨C, hC0, hC⟩ := exists_norm_fderiv_le_of_compact_support hg_smooth hK hgK
  let δ : ℝ := 1 / (2 * (C + 1))
  have hδ : 0 < δ := by positivity
  let P : TopologicalSpace.Opens ℝ := ⟨ball (0 : ℝ) δ, isOpen_ball⟩
  let Hfun : ℝ → E → E := fun t u ↦ t • g u
  have hH_joint : ContDiff ℝ ∞ (fun z : ℝ × E ↦ Hfun z.1 z.2) :=
    contDiff_fst.smul (hg_smooth.comp contDiff_snd)
  have hH_supp : ∀ t : P, ∀ u ∉ K, Hfun t.val u = 0 := fun t u hu ↦ by
    simp only [Hfun, hgK u hu, smul_zero]
  have hH_lip : ∀ t : P, ∀ u, ‖fderiv ℝ (Hfun t.val) u‖ ≤ 1 / 2 := fun t u ↦ by
    have hfd : fderiv ℝ (Hfun t.val) u = t.val • fderiv ℝ g u := by
      have h1 : HasFDerivAt (fun w : E ↦ t.val • g w) (t.val • fderiv ℝ g u) u :=
        ((hg_smooth.differentiable (by simp)) u).hasFDerivAt.const_smul t.val
      exact h1.fderiv
    rw [hfd, norm_smul, Real.norm_eq_abs]
    have ht_lt : |t.val| < δ := by
      simpa [Real.norm_eq_abs] using mem_ball_zero_iff.mp t.property
    have hC1 : 0 < C + 1 := by linarith
    calc
      |t.val| * ‖fderiv ℝ g u‖ ≤ δ * C :=
        mul_le_mul ht_lt.le (hC u) (norm_nonneg _) hδ.le
      _ = C / (2 * (C + 1)) := by simp [δ, div_eq_mul_inv, mul_comm]
      _ ≤ (C + 1) / (2 * (C + 1)) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ = 1 / 2 := by field_simp [hC1.ne']
  let τ : P → (M ≃ₘ^∞⟮I, I⟯ M) := fun t ↦
    chartPerturbationDiffeo x₀ (Hfun t.val) hK hρt
      (hH_joint.comp (contDiff_const.prodMk contDiff_id))
      (hH_supp t) (hH_lip t)
  let V : Set M :=
    (extChartAt I x₀).source ∩ (extChartAt I x₀) ⁻¹' ball (extChartAt I x₀ x₀) ρ.rIn
  refine ⟨V, δ, hδ, τ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact isOpen_extChartAt_preimage' (I := I) x₀ isOpen_ball
  · exact ⟨mem_extChartAt_source x₀, mem_ball_self ρ.rIn_pos⟩
  · intro y hy
    refine ⟨hρU ⟨extChartAt I x₀ y, ?_, (extChartAt I x₀).left_inv hy.1⟩, hy.1⟩
    exact closedBall_subset_closedBall ρ.rIn_lt_rOut.le (ball_subset_closedBall hy.2)
  · ext y
    by_cases hy : y ∈ (extChartAt I x₀).source
    · rw [chartPerturbationDiffeo_apply_of_mem_source x₀ _ hK hρt _ _ _ hy]
      simp only [Hfun, zero_smul, add_zero, (extChartAt I x₀).left_inv hy]
      rfl
    · have hyK : y ∉ (extChartAt I x₀).symm '' K := by
        rintro ⟨u, huK, rfl⟩
        exact hy ((extChartAt I x₀).map_target (hρt huK))
      rw [chartPerturbationDiffeo_apply_of_notMem x₀ _ hK hρt _ _ _ hyK]
      rfl
  · have hcont : Continuous (fun t : P ↦ τ t) :=
      (contMDiff_chartPerturbationFamily (P := P) x₀ hK hρt Hfun hH_joint hH_supp
        hH_lip).continuous_diffeomorphWeakWhitney
    exact hcont
  · intro t y hyU
    have hyK : y ∉ (extChartAt I x₀).symm '' K := fun h ↦ hyU (hρU h)
    exact chartPerturbationDiffeo_apply_of_notMem x₀ _ hK hρt _ _ _ hyK
  · intro t
    rw [chartPerturbationDiffeo_apply_of_mem_source x₀ _ hK hρt _ _ _ (mem_extChartAt_source x₀)]
    simp only [Hfun, g, sub_self, map_zero, smul_zero, add_zero,
      (extChartAt I x₀).left_inv (mem_extChartAt_source x₀)]
  · intro t y hyV
    refine ⟨chartPerturbationDiffeo_mem_source x₀ _ hK hρt _ _ _ hyV.1, ?_⟩
    rw [extChartAt_chartPerturbationDiffeo x₀ _ hK hρt _ _ _ hyV.1]
    have hρ1 : ρ (extChartAt I x₀ y) = 1 :=
      ρ.one_of_mem_closedBall (ball_subset_closedBall hyV.2)
    simp only [Hfun, g, hρ1, one_smul]

end ChartDiffeomorphismPerturbation

end Dynamics
