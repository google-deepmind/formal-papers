/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Lorentzian.Basic
public import PaperLib.Geometry.PseudoRiemannian.BachConformal
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Jet
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Existence

import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.LinearAlgebra.BilinearForm.Dual.Basis
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Coordinate Metrics on Model Spaces and Open Coordinate Domains

This module provides constructors for smooth nondegenerate pseudo-Riemannian metrics on model
normed spaces (`ContMDiffNondegenerateMetric.ofModelSpace`) and open subsets of normed vector
spaces (`ContMDiffNondegenerateMetric.ofOpens`), together with coordinate evaluation formulas for
the Levi-Civita Christoffel symbols, Ricci tensor, scalar curvature, covariant Hessian, scalar
d'Alembertian, and Lorentzian signature from a pointwise orthogonal frame.

## Main declarations

* `TauCeti.Manifold.ContMDiffNondegenerateMetric.ofModelSpace`,
  `TauCeti.Manifold.ContMDiffNondegenerateMetric.ofOpens`:
  constructors for smooth nondegenerate metrics on model spaces and open coordinate domains.
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.ofOpens_christoffelSymbol_self`,
  `TauCeti.Manifold.ContMDiffNondegenerateMetric.ofOpens_ricciTensor_apply_basis`,
  `TauCeti.Manifold.ContMDiffNondegenerateMetric.ofOpens_scalarCurvature_eq`,
  `TauCeti.Manifold.ContMDiffNondegenerateMetric.ofOpens_hessianBilin_apply_basis`,
  `TauCeti.Manifold.ContMDiffNondegenerateMetric.ofOpens_dalembertianScalar_eq`:
  coordinate jet and directional-derivative evaluation formulas for the Levi-Civita connection
  on an open coordinate domain `U : Opens E`.
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.isLorentzianMetric_of_lorentzianBasis`:
  Lorentzian signature `(n, 1)` on a preconnected manifold from a single pointwise orthogonal frame
  with one timelike and `n` spacelike vectors.
* `PseudoRiemannian.exists_coordinate_metric_opens_witness`:
  non-vacuity witness on an open half-plane of `Fin 2 → ℝ`.

## References

* Sjors Heefer, Lorens F. Niehof, Andrea Fuster, *New class of non-Einstein pp-wave solutions to
  quadratic gravity*, arXiv:2406.19147 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle LinearMap.BilinForm Manifold Metric Module
  TauCeti TopologicalSpace
open LinearMap (BilinForm)
open scoped ContDiff Manifold Topology

private theorem mvfderiv_opens_comp_val {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Opens E) {φ : E → ℝ} {x : U} (_hφ : DifferentiableAt ℝ φ x.val)
    (v : TangentSpace 𝓘(ℝ, E) x) :
    mvfderiv 𝓘(ℝ, E) (fun y : U ↦ φ y.val) x v = fderiv ℝ φ x.val v := by
  change mvfderiv 𝓘(ℝ, E) (φ ∘ Subtype.val) x v = fderiv ℝ φ x.val v
  rw [TauCeti.Manifold.mvfderiv_comp_subtype_val]
  exact mvfderiv_eq_fderiv_apply φ x.val v

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

section ModelAndOpens

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Construct a smooth nondegenerate metric on a model vector space `E` from a smooth field
`B : E → E →L[ℝ] E →L[ℝ] ℝ` of pointwise symmetric nondegenerate continuous bilinear forms. -/
def ofModelSpace (B : E → E →L[ℝ] E →L[ℝ] ℝ) (hB : ContDiff ℝ ∞ B)
    (hsymm : ∀ x, (B x).toBilinForm.IsSymm)
    (hnd : ∀ x, (B x).toBilinForm.Nondegenerate) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E)) (M := E) where
  toContMDiffSection :=
    ⟨fun x : E ↦ (B x : TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ),
      fun x₀ ↦ (contMDiffAt_section_iff x₀).2 <|
        (contMDiff_iff_contDiff.2 hB).contMDiffAt.congr_of_eventuallyEq <|
          Filter.Eventually.of_forall fun x ↦ by
            change ((trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
              (fun y : E ↦ TangentSpace 𝓘(ℝ, E) y →L[ℝ] TangentSpace 𝓘(ℝ, E) y →L[ℝ] ℝ) x₀)
              ⟨x, (B x : TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ)⟩).2 = B x
            rw [hom_trivializationAt_apply]
            ext u v
            simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
              TangentBundle.symmL_model_space]
            let L : TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ := (B x) u
            change ((trivializationAt (E →L[ℝ] ℝ)
                (fun y : E ↦ TangentSpace 𝓘(ℝ, E) y →L[ℝ] ℝ) x₀).continuousLinearMapAt ℝ x L) v = _
            have hx₂ : x ∈ (trivializationAt (E →L[ℝ] ℝ)
                (fun y : E ↦ TangentSpace 𝓘(ℝ, E) y →L[ℝ] ℝ) x₀).baseSet := by
              simp [hom_trivializationAt_baseSet]
            rw [Trivialization.continuousLinearMapAt_apply,
              Trivialization.coe_linearMapAt_of_mem _ hx₂]
            dsimp only [L]
            rw [hom_trivializationAt_apply]
            simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
              TangentBundle.symmL_model_space, Trivial.fiberBundle_trivializationAt',
              Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_apply]
            rfl⟩
  symm := hsymm
  nondegenerate := hnd

@[simp]
theorem ofModelSpace_apply (B : E → E →L[ℝ] E →L[ℝ] ℝ) (hB : ContDiff ℝ ∞ B)
    (hsymm : ∀ x, (B x).toBilinForm.IsSymm)
    (hnd : ∀ x, (B x).toBilinForm.Nondegenerate)
    (x : E) (u v : TangentSpace 𝓘(ℝ, E) x) :
    ofModelSpace B hB hsymm hnd x u v = B x u v := by rfl

private theorem eventuallyEq_trivializationAt_opens_symm (U : Opens E) (x₀ : U) :
    ∀ᶠ y in 𝓝 x₀, ∀ z : E,
      (trivializationAt E (TangentSpace 𝓘(ℝ, E) : U → Type _) x₀).symm y z = z := by
  filter_upwards [
    (trivializationAt E (TangentSpace 𝓘(ℝ, E) : U → Type _) x₀).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt E (TangentSpace 𝓘(ℝ, E) : U → Type _) x₀),
    eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq (I := 𝓘(ℝ, E)) x₀] with y hy hsymm z
  have h1 := hsymm z
  have hrhs : (Trivialization.symmL ℝ (trivializationAt E
      (TangentSpace 𝓘(ℝ, E)) x₀.val) y.val) z = z :=
    congrArg (fun L : E →L[ℝ] E ↦ L z) (TangentBundle.symmL_model_space x₀.val y.val)
  rw [hrhs, Trivialization.symmL_apply _ hy, tangentSpaceOpenEquiv_apply] at h1
  exact h1

/-- Construct a smooth nondegenerate metric on an open subset `U : Opens E` of a normed vector
space `E` from a `C^∞` field `B : E → E →L[ℝ] E →L[ℝ] ℝ` that is symmetric and nondegenerate on
`U`. -/
def ofOpens (U : Opens E) (B : E → E →L[ℝ] E →L[ℝ] ℝ)
    (hB : ContDiffOn ℝ ∞ B (U : Set E))
    (hsymm : ∀ x ∈ U, (B x).toBilinForm.IsSymm)
    (hnd : ∀ x ∈ U, (B x).toBilinForm.Nondegenerate) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E)) (M := U) where
  toContMDiffSection :=
    ⟨fun x : U ↦ (B x.val : TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ),
      fun x₀ ↦ (contMDiffAt_section_iff x₀).2 <| by
        have hB' : ContMDiffWithinAt 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞ B (U : Set E) x₀.val :=
          contMDiffWithinAt_iff_contDiffWithinAt.2 (hB x₀.val x₀.property)
        have hcomp : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞ (fun y : U ↦ B y.val) x₀ :=
          hB'.comp_of_eq (contMDiff_subtypeVal (I := 𝓘(ℝ, E)) (U := U)).contMDiffAt
            (fun y _ ↦ y.property) rfl
        refine hcomp.congr_of_eventuallyEq ?_
        filter_upwards [
          (trivializationAt E (TangentSpace 𝓘(ℝ, E) : U → Type _) x₀).open_baseSet.mem_nhds
            (mem_baseSet_trivializationAt E (TangentSpace 𝓘(ℝ, E) : U → Type _) x₀),
          eventuallyEq_trivializationAt_opens_symm U x₀] with y hy hsymm'
        change ((trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
          (fun z : U ↦ TangentSpace 𝓘(ℝ, E) z →L[ℝ] TangentSpace 𝓘(ℝ, E) z →L[ℝ] ℝ) x₀)
          ⟨y, (B y.val : TangentSpace 𝓘(ℝ, E) y →L[ℝ] TangentSpace 𝓘(ℝ, E) y →L[ℝ] ℝ)⟩).2 = B y.val
        rw [hom_trivializationAt_apply]
        ext u v
        have h := tangentBilinFormInCoordinates_apply x₀ hy
          (B y.val : TangentSpace 𝓘(ℝ, E) y →L[ℝ] TangentSpace 𝓘(ℝ, E) y →L[ℝ] ℝ) u v
        rw [← tangentBilinFormInCoordinates_def, h, hsymm' u, hsymm' v]
        rfl⟩
  symm x := hsymm x.val x.property
  nondegenerate x := hnd x.val x.property

@[simp]
theorem ofOpens_apply (U : Opens E) (B : E → E →L[ℝ] E →L[ℝ] ℝ)
    (hB : ContDiffOn ℝ ∞ B (U : Set E))
    (hsymm : ∀ x ∈ U, (B x).toBilinForm.IsSymm)
    (hnd : ∀ x ∈ U, (B x).toBilinForm.Nondegenerate)
    (x : U) (u v : TangentSpace 𝓘(ℝ, E) x) :
    ofOpens U B hB hsymm hnd x u v = B x.val u v := by rfl

end ModelAndOpens

/-! ### Coordinate Jet Evaluation on Open Coordinate Domains -/

section CoordinateJetBase

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem extChartAt_opens_self_eq (U : Opens E) (x : U) :
    extChartAt 𝓘(ℝ, E) x x = x.val := by
  simp [extChartAt, Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_def]

omit [FiniteDimensional ℝ E] in
private theorem chartMetric_ofOpens_eventuallyEq (U : Opens E) (B : E → E →L[ℝ] E →L[ℝ] ℝ)
    (hB : ContDiffOn ℝ ∞ B (U : Set E))
    (hsymm : ∀ x ∈ U, (B x).toBilinForm.IsSymm)
    (hnd : ∀ x ∈ U, (B x).toBilinForm.Nondegenerate) (x : U) :
    (ofOpens U B hB hsymm hnd).chartMetric x =ᶠ[𝓝 (extChartAt 𝓘(ℝ, E) x x)] B := by
  have hmemU : (extChartAt 𝓘(ℝ, E) x).target ∈ 𝓝 (extChartAt 𝓘(ℝ, E) x x) := by
    rw [U.extChartAt_opens_target x, extChartAt_opens_self_eq]
    exact U.isOpen.mem_nhds x.property
  have hcont : ContinuousAt (extChartAt 𝓘(ℝ, E) x).symm (extChartAt 𝓘(ℝ, E) x x) :=
    continuousAt_extChartAt_symm x
  have hsymm_nhds : ∀ᶠ z in 𝓝 (extChartAt 𝓘(ℝ, E) x x),
      ∀ w : E, (trivializationAt E (TangentSpace 𝓘(ℝ, E) : U → Type _) x).symm
        ((extChartAt 𝓘(ℝ, E) x).symm z) w = w := by
    have hev := eventuallyEq_trivializationAt_opens_symm U x
    rw [← (extChartAt 𝓘(ℝ, E) x).left_inv (mem_extChartAt_source x)] at hev
    exact hcont.eventually hev
  filter_upwards [hmemU, hsymm_nhds] with z hz htriv
  ext u v
  rw [(ofOpens U B hB hsymm hnd).chartMetric_apply hz u v, ofOpens_apply, htriv u, htriv v]
  have hcoe := U.coe_extChartAt_symm_apply x hz
  have hmod : ((extChartAt 𝓘(ℝ, E) (x : E)).symm z) = z := by simp [extChartAt]
  rw [hcoe, hmod]

omit [FiniteDimensional ℝ E] in
private theorem chartMetric_ofOpens_self (U : Opens E) (B : E → E →L[ℝ] E →L[ℝ] ℝ)
    (hB : ContDiffOn ℝ ∞ B (U : Set E))
    (hsymm : ∀ x ∈ U, (B x).toBilinForm.IsSymm)
    (hnd : ∀ x ∈ U, (B x).toBilinForm.Nondegenerate) (x : U) :
    (ofOpens U B hB hsymm hnd).chartMetric x (extChartAt 𝓘(ℝ, E) x x) = B x.val := by
  have h := (chartMetric_ofOpens_eventuallyEq U B hB hsymm hnd x).self_of_nhds
  rwa [extChartAt_opens_self_eq] at h

omit [FiniteDimensional ℝ E] in
private theorem fderiv_chartMetric_ofOpens_eq (U : Opens E) (B : E → E →L[ℝ] E →L[ℝ] ℝ)
    (hB : ContDiffOn ℝ ∞ B (U : Set E))
    (hsymm : ∀ x ∈ U, (B x).toBilinForm.IsSymm)
    (hnd : ∀ x ∈ U, (B x).toBilinForm.Nondegenerate) (x : U) (u v w : E) :
    fderiv ℝ (fun z ↦ (ofOpens U B hB hsymm hnd).chartMetric x z u v)
        (extChartAt 𝓘(ℝ, E) x x) w =
      fderiv ℝ (fun z ↦ B z u v) x.val w := by
  have hev : (fun z ↦ (ofOpens U B hB hsymm hnd).chartMetric x z u v) =ᶠ[
      𝓝 (extChartAt 𝓘(ℝ, E) x x)] fun z ↦ B z u v :=
    (chartMetric_ofOpens_eventuallyEq U B hB hsymm hnd x).mono fun z hz ↦ by simp only [hz]
  rw [hev.fderiv_eq, extChartAt_opens_self_eq]

omit [FiniteDimensional ℝ E] in
private theorem fderiv2_chartMetric_ofOpens_eq (U : Opens E) (B : E → E →L[ℝ] E →L[ℝ] ℝ)
    (hB : ContDiffOn ℝ ∞ B (U : Set E))
    (hsymm : ∀ x ∈ U, (B x).toBilinForm.IsSymm)
    (hnd : ∀ x ∈ U, (B x).toBilinForm.Nondegenerate) (x : U) (u v w₁ w₂ : E) :
    fderiv ℝ (fun z ↦ fderiv ℝ (fun z' ↦ (ofOpens U B hB hsymm hnd).chartMetric x z' u v) z w₁)
        (extChartAt 𝓘(ℝ, E) x x) w₂ =
      fderiv ℝ (fun z ↦ fderiv ℝ (fun z' ↦ B z' u v) z w₁) x.val w₂ := by
  have hev1 : (fun z ↦ (ofOpens U B hB hsymm hnd).chartMetric x z u v) =ᶠ[
      𝓝 (extChartAt 𝓘(ℝ, E) x x)] fun z ↦ B z u v :=
    (chartMetric_ofOpens_eventuallyEq U B hB hsymm hnd x).mono fun z hz ↦ by simp only [hz]
  have hev2 : (fun z ↦ fderiv ℝ (fun z' ↦ (ofOpens U B hB hsymm hnd).chartMetric x z' u v) z w₁) =ᶠ[
      𝓝 (extChartAt 𝓘(ℝ, E) x x)] fun z ↦ fderiv ℝ (fun z' ↦ B z' u v) z w₁ :=
    hev1.eventuallyEq_nhds.mono fun z hz ↦ by dsimp only; rw [hz.fderiv_eq]
  rw [hev2.fderiv_eq, extChartAt_opens_self_eq]

omit [FiniteDimensional ℝ E] in
private theorem ofOpens_localFrame_self {ι : Type*} (U : Opens E) (b : Module.Basis ι ℝ E)
    (x : U) (i : ι) :
    (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).localFrame b i x =
      (b i : TangentSpace 𝓘(ℝ, E) x) := by
  have hbase : x ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).baseSet :=
    mem_baseSet_trivializationAt E (TangentSpace 𝓘(ℝ, E)) x
  rw [(trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).localFrame_apply_of_mem_baseSet b hbase]
  exact (eventuallyEq_trivializationAt_opens_symm U x).self_of_nhds (b i)

omit [FiniteDimensional ℝ E] in
private theorem ofOpens_localFrameCoeff_self {ι : Type*} (U : Opens E) (b : Module.Basis ι ℝ E)
    (x : U) (l : ι) (v : TangentSpace 𝓘(ℝ, E) x) :
    (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).localFrameCoeff 𝓘(ℝ, E) b l x v =
      b.repr v l := by
  have hbase : x ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).baseSet :=
    mem_baseSet_trivializationAt E (TangentSpace 𝓘(ℝ, E)) x
  let s : Π y : U, TangentSpace 𝓘(ℝ, E) y := fun _ ↦ (v : E)
  change (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).localFrameCoeff 𝓘(ℝ, E) b l x (s x) =
    b.repr v l
  rw [(trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).localFrameCoeff_apply_of_mem_baseSet
    (I := 𝓘(ℝ, E)) b hbase]
  have hsymm : (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).symm x (v : E) = v :=
    (eventuallyEq_trivializationAt_opens_symm U x).self_of_nhds (v : E)
  have h2 := (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).apply_mk_symm hbase (v : E)
  rw [hsymm] at h2
  have hfwd : (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x ⟨x, s x⟩).2 = (v : E) :=
    congrArg Prod.snd h2
  let eb := (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).basisAt b hbase
  have hrepr_eq : eb.repr (s x) =
      b.repr (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x ⟨x, s x⟩).2 := by
    apply eb.repr.symm.injective
    rw [eb.repr.symm_apply_apply, eb.repr_symm_apply, Finsupp.linearCombination_apply]
    have h1 : ∀ j, eb j =
        (Trivialization.symmL ℝ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x) x) (b j) :=
      fun j ↦ (Trivialization.symmL_apply _ hbase (b j)).symm
    have hsum_symm : ((b.repr (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x ⟨x, s x⟩).2).sum
          fun i a ↦ a • eb i) =
        (Trivialization.symmL ℝ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x) x)
          ((b.repr (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x ⟨x, s x⟩).2).sum
            fun i a ↦ a • b i) := by
      simp_rw [h1, ← map_smul]
      exact (map_finsuppSum
        (Trivialization.symmL ℝ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x) x)
        (b.repr (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x ⟨x, s x⟩).2)
        (fun i a ↦ a • b i)).symm
    rw [hsum_symm, ← Finsupp.linearCombination_apply, ← b.repr_symm_apply,
      b.repr.symm_apply_apply, Trivialization.symmL_apply _ hbase]
    exact ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).symm_apply_apply_mk hbase (s x)).symm
  rw [hrepr_eq, hfwd]

private theorem metricTrace_eq_sum_inv_toMatrix₂
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g : LinearMap.BilinForm ℝ V} (hg : g.IsSymm) (hnd : g.Nondegenerate)
    (B : LinearMap.BilinForm ℝ V) (b : Module.Basis ι ℝ V) :
    g.metricTrace hnd B =
      ∑ i, ∑ j, (LinearMap.toMatrix₂ b b g)⁻¹ i j * B (b i) (b j) := by
  let M : Matrix ι ι ℝ := LinearMap.toMatrix₂ b b g
  have hdet : M.det ≠ 0 := (LinearMap.nondegenerate_iff_det_ne_zero b).1 hnd
  let d : ι → V := fun j ↦ ∑ i, M⁻¹ i j • b i
  have hd : ∀ i j, g (b i) (d j) = if i = j then 1 else 0 := by
    intro i j
    simp only [d, map_sum, map_smul, smul_eq_mul]
    have hMij (k : ι) : g (b i) (b k) = M i k := (LinearMap.toMatrix₂_apply b b g i k).symm
    have hsum : ∑ k, M⁻¹ k j * g (b i) (b k) = (M * M⁻¹) i j := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hMij k, mul_comm]
    rw [hsum, Matrix.mul_nonsing_inv M hdet.isUnit]
    rfl
  have hM_trans : Matrix.transpose M = M := by
    ext p q
    simp only [M, Matrix.transpose_apply, LinearMap.toMatrix₂_apply]
    exact hg.eq (b q) (b p)
  have hMinv_sym (i j : ι) : M⁻¹ j i = M⁻¹ i j := by
    have hinv_t : Matrix.transpose M⁻¹ = M⁻¹ := by
      calc
        Matrix.transpose M⁻¹ = (Matrix.transpose M)⁻¹ := Matrix.transpose_nonsing_inv M
        _ = M⁻¹ := by rw [hM_trans]
    exact congrFun (congrFun hinv_t i) j
  rw [metricTrace_eq_sum_of_dual hg hnd B b d hd]
  simp only [d, map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hMinv_sym i j, mul_comm]

end CoordinateJetBase

section CoordinateJet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Coordinate Christoffel symbols of the Levi-Civita connection of `ofOpens U B` at `x : U`,
computed in the trivialization at `x` along a basis `b` of `E`. -/
theorem ofOpens_christoffelSymbol_self (U : Opens E) (B : E → E →L[ℝ] E →L[ℝ] ℝ)
    (hB : ContDiffOn ℝ ∞ B (U : Set E))
    (hsymm : ∀ x ∈ U, (B x).toBilinForm.IsSymm)
    (hnd : ∀ x ∈ U, (B x).toBilinForm.Nondegenerate)
    (b : Module.Basis ι ℝ E) (x : U) (i j k : ι) :
    christoffelSymbol 𝓘(ℝ, E) b (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x)
        (ofOpens U B hB hsymm hnd).leviCivitaConnection i j k x =
      christoffelOfJet (LinearMap.toMatrix₂ b b (B x.val).toBilinForm)
        (fun r p q ↦ fderiv ℝ (fun z ↦ B z (b p) (b q)) x.val (b r)) i j k := by
  have hint : extChartAt 𝓘(ℝ, E) x x ∈ interior (Set.range 𝓘(ℝ, E)) := by
    simp [interior_univ]
  have hlc := (ofOpens U B hB hsymm hnd).isLeviCivitaConnection_leviCivitaConnection
  rw [hlc.christoffelSymbol_eq_christoffelOfJet b (mem_extChartAt_source x) hint i j k,
    chartMetric_ofOpens_self]
  congr 1
  ext r p q
  exact fderiv_chartMetric_ofOpens_eq U B hB hsymm hnd x (b p) (b q) (b r)

private theorem ofOpens_curvatureTensor_basis_repr (U : Opens E) (B : E → E →L[ℝ] E →L[ℝ] ℝ)
    (hB : ContDiffOn ℝ ∞ B (U : Set E))
    (hsymm : ∀ x ∈ U, (B x).toBilinForm.IsSymm)
    (hnd : ∀ x ∈ U, (B x).toBilinForm.Nondegenerate)
    [ContMDiffCovariantDerivative (ofOpens U B hB hsymm hnd).leviCivitaConnection ∞]
    (b : Module.Basis ι ℝ E) (x : U) (i j k l : ι) :
    b.repr ((ofOpens U B hB hsymm hnd).leviCivitaConnection.curvatureTensor x
        (b i) (b j) (b k)) l =
      riemannOfJet (LinearMap.toMatrix₂ b b (B x.val).toBilinForm)
        (fun r p q ↦ fderiv ℝ (fun z ↦ B z (b p) (b q)) x.val (b r))
        (fun s r p q ↦ fderiv ℝ (fun z ↦ fderiv ℝ (fun z' ↦ B z' (b p) (b q)) z (b r)) x.val (b s))
        i j k l := by
  have hlc := (ofOpens U B hB hsymm hnd).isLeviCivitaConnection_leviCivitaConnection
  have : ContMDiffCovariantDerivative (ofOpens U B hB hsymm hnd).leviCivitaConnection 1 :=
    hlc.contMDiffCovariantDerivative (by simp)
  have : ContMDiffCovariantDerivativeOn E 1
      (ofOpens U B hB hsymm hnd).leviCivitaConnection.toFun
      (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).baseSet :=
    CovariantDerivative.contMDiffCovariantDerivativeOn_of_isOpen
      (ofOpens U B hB hsymm hnd).leviCivitaConnection
      (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).open_baseSet
  let e := trivializationAt E (TangentSpace 𝓘(ℝ, E)) x
  have hbase : x ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace 𝓘(ℝ, E)) x
  have hframe (a : ι) : CMDiff[e.baseSet] ∞ (T% (e.localFrame b a)) :=
    e.contMDiffOn_localFrame_baseSet ∞ b a
  have hint : extChartAt 𝓘(ℝ, E) x x ∈ interior (Set.range 𝓘(ℝ, E)) := by
    simp [interior_univ]
  have hcurv := CovariantDerivative.curvatureTensor_apply_of_contMDiffOn
    (ofOpens U B hB hsymm hnd).leviCivitaConnection
    x e.open_baseSet hbase (hframe i) (hframe j) (hframe k)
  rw [ofOpens_localFrame_self, ofOpens_localFrame_self, ofOpens_localFrame_self] at hcurv
  rw [← ofOpens_localFrameCoeff_self U b x l, hcurv,
    hlc.localFrameCoeff_curvatureOperator_eq_riemannOfJet b (mem_extChartAt_source x) hint i j k l,
    chartMetric_ofOpens_self]
  congr 1
  · ext r p q
    exact fderiv_chartMetric_ofOpens_eq U B hB hsymm hnd x (b p) (b q) (b r)
  · ext s r p q
    exact fderiv2_chartMetric_ofOpens_eq U B hB hsymm hnd x (b p) (b q) (b r) (b s)

/-- Ricci tensor components of the Levi-Civita connection of `ofOpens U B` in a basis `b` of `E`,
given by contracting `riemannOfJet` on the first and fourth indices. -/
theorem ofOpens_ricciTensor_apply_basis (U : Opens E) (B : E → E →L[ℝ] E →L[ℝ] ℝ)
    (hB : ContDiffOn ℝ ∞ B (U : Set E))
    (hsymm : ∀ x ∈ U, (B x).toBilinForm.IsSymm)
    (hnd : ∀ x ∈ U, (B x).toBilinForm.Nondegenerate)
    [ContMDiffCovariantDerivative (ofOpens U B hB hsymm hnd).leviCivitaConnection ∞]
    (b : Module.Basis ι ℝ E) (x : U) (i j : ι) :
    (ofOpens U B hB hsymm hnd).leviCivitaConnection.ricciTensor x (b i) (b j) =
      ∑ k, riemannOfJet (LinearMap.toMatrix₂ b b (B x.val).toBilinForm)
        (fun r p q ↦ fderiv ℝ (fun z ↦ B z (b p) (b q)) x.val (b r))
        (fun s r p q ↦ fderiv ℝ (fun z ↦ fderiv ℝ (fun z' ↦ B z' (b p) (b q)) z (b r)) x.val (b s))
        k i j k := by
  let bx : Module.Basis ι ℝ (TangentSpace 𝓘(ℝ, E) x) := b
  change (ofOpens U B hB hsymm hnd).leviCivitaConnection.ricciTensor x (bx i) (bx j) = _
  rw [(ofOpens U B hB hsymm hnd).leviCivitaConnection.ricciTensor_eq_sum x bx]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact ofOpens_curvatureTensor_basis_repr U B hB hsymm hnd b x k i j k

/-- Scalar curvature of `ofOpens U B` at `x : U` in a basis `b` of `E`, equal to
`scalarCurvatureOfJet` of the coordinate jet of `B` at `x.1`. -/
theorem ofOpens_scalarCurvature_eq (U : Opens E) (B : E → E →L[ℝ] E →L[ℝ] ℝ)
    (hB : ContDiffOn ℝ ∞ B (U : Set E))
    (hsymm : ∀ x ∈ U, (B x).toBilinForm.IsSymm)
    (hnd : ∀ x ∈ U, (B x).toBilinForm.Nondegenerate)
    [ContMDiffCovariantDerivative (ofOpens U B hB hsymm hnd).leviCivitaConnection ∞]
    (b : Module.Basis ι ℝ E) (x : U) :
    (ofOpens U B hB hsymm hnd).scalarCurvature
        (ofOpens U B hB hsymm hnd).leviCivitaConnection x =
      scalarCurvatureOfJet (LinearMap.toMatrix₂ b b (B x.val).toBilinForm)
        (fun r p q ↦ fderiv ℝ (fun z ↦ B z (b p) (b q)) x.val (b r))
        (fun s r p q ↦
          fderiv ℝ (fun z ↦ fderiv ℝ (fun z' ↦ B z' (b p) (b q)) z (b r)) x.val (b s)) := by
  let bx : Module.Basis ι ℝ (TangentSpace 𝓘(ℝ, E) x) := b
  rw [(ofOpens U B hB hsymm hnd).scalarCurvature_def
      (ofOpens U B hB hsymm hnd).leviCivitaConnection x,
    metricTrace_eq_sum_inv_toMatrix₂ ((ofOpens U B hB hsymm hnd).symm x)
      ((ofOpens U B hB hsymm hnd).nondegenerate x)
      ((ofOpens U B hB hsymm hnd).leviCivitaConnection.ricciTensor x) bx,
    scalarCurvatureOfJet_def]
  have hmat : LinearMap.toMatrix₂ bx bx ((ofOpens U B hB hsymm hnd) x).toBilinForm =
      LinearMap.toMatrix₂ b b (B x.val).toBilinForm := rfl
  rw [hmat]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  exact congrArg _ (ofOpens_ricciTensor_apply_basis U B hB hsymm hnd b x j k)

/-- Covariant Hessian components `(∇² f)(b_i, b_j)` of a `C²` scalar function `f` on `U : Opens E`
with respect to the Levi-Civita connection of `ofOpens U B`. -/
theorem ofOpens_hessianBilin_apply_basis (U : Opens E) (B : E → E →L[ℝ] E →L[ℝ] ℝ)
    (hB : ContDiffOn ℝ ∞ B (U : Set E))
    (hsymm : ∀ x ∈ U, (B x).toBilinForm.IsSymm)
    (hnd : ∀ x ∈ U, (B x).toBilinForm.Nondegenerate)
    (b : Module.Basis ι ℝ E) (x : U) {f : E → ℝ} (hf : ContDiffOn ℝ 2 f (U : Set E))
    (i j : ι) :
    (ofOpens U B hB hsymm hnd).leviCivitaConnection.hessianBilin (fun y : U ↦ f y.val) x (b i)
        (b j) =
      fderiv ℝ (fun z ↦ fderiv ℝ f z (b j)) x.val (b i) -
        ∑ k, christoffelOfJet (LinearMap.toMatrix₂ b b (B x.val).toBilinForm)
          (fun r p q ↦ fderiv ℝ (fun z ↦ B z (b p) (b q)) x.val (b r)) i j k *
          fderiv ℝ f x.val (b k) := by
  let cov := (ofOpens U B hB hsymm hnd).leviCivitaConnection
  let bx : Module.Basis ι ℝ (TangentSpace 𝓘(ℝ, E) x) := b
  let V : Π y : U, TangentSpace 𝓘(ℝ, E) y := fun _ ↦ b j
  have hV : CMDiff ∞ (T% V) := by
    intro y₀
    rw [contMDiffAt_section_iff]
    have hev : (fun y : U ↦
          (trivializationAt E (TangentSpace 𝓘(ℝ, E) : U → Type _) y₀ ⟨y, V y⟩).2) =ᶠ[
        𝓝 y₀] fun _ : U ↦ b j := by
      filter_upwards [
        (trivializationAt E (TangentSpace 𝓘(ℝ, E) : U → Type _) y₀).open_baseSet.mem_nhds
          (mem_baseSet_trivializationAt E (TangentSpace 𝓘(ℝ, E) : U → Type _) y₀),
        eventuallyEq_trivializationAt_opens_symm U y₀] with y hy hsymm'
      have h2 := (trivializationAt E (TangentSpace 𝓘(ℝ, E) : U → Type _) y₀).apply_mk_symm hy (b j)
      rw [hsymm' (b j)] at h2
      exact congrArg Prod.snd h2
    exact contMDiff_const.contMDiffAt.congr_of_eventuallyEq hev
  have hfm : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 (fun y : U ↦ f y.val) := fun y₀ ↦ by
    have hf' : ContMDiffWithinAt 𝓘(ℝ, E) 𝓘(ℝ) 2 f (U : Set E) y₀.val :=
      contMDiffWithinAt_iff_contDiffWithinAt.2 (hf y₀.val y₀.property)
    exact hf'.comp_of_eq (contMDiff_subtypeVal (I := 𝓘(ℝ, E)) (U := U)).contMDiffAt
      (fun y _ ↦ y.property) rfl
  have hf_diff : ∀ y : U, DifferentiableAt ℝ f y.val := fun y ↦
    ((hf y.val y.property).differentiableWithinAt (by norm_num)).differentiableAt
        (U.isOpen.mem_nhds y.property)
  have hdf_diff : DifferentiableAt ℝ (fun z ↦ fderiv ℝ f z (b j)) x.val := by
    have h2 : ContDiffAt ℝ 2 f x.val :=
        (hf x.val x.property).contDiffAt (U.isOpen.mem_nhds x.property)
    exact (((h2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const (b j)))
  have h1 : (fun y : U ↦ mvfderiv 𝓘(ℝ, E) (fun z : U ↦ f z.val) y (V y)) =
      fun y : U ↦ fderiv ℝ f y.val (b j) :=
    funext fun y ↦ mvfderiv_opens_comp_val U (hf_diff y) (b j)
  let e := trivializationAt E (TangentSpace 𝓘(ℝ, E)) x
  have hcov_sum : cov V x (b i) =
      ∑ k, christoffelSymbol 𝓘(ℝ, E) b e cov i j k x • bx k := by
    have hbase : x ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace 𝓘(ℝ, E)) x
    have hrepr : cov V x (b i) = ∑ k, b.repr (cov V x (b i)) k • bx k := (bx.sum_repr _).symm
    have hcoeff (k : ι) : b.repr (cov V x (b i)) k =
        christoffelSymbol 𝓘(ℝ, E) b e cov i j k x := by
      have hbi : (b i : TangentSpace 𝓘(ℝ, E) x) = e.localFrame b i x :=
        (ofOpens_localFrame_self U b x i).symm
      rw [← ofOpens_localFrameCoeff_self U b x k]
      have hevV : V =ᶠ[𝓝 x] e.localFrame b j := by
        filter_upwards [e.open_baseSet.mem_nhds hbase,
          eventuallyEq_trivializationAt_opens_symm U x] with y hy hsymm'
        dsimp only [V, e]
        rw [Trivialization.localFrame_apply_of_mem_baseSet _ b hy]
        change (b j : TangentSpace 𝓘(ℝ, E) y) =
          (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).symm y (b j)
        exact (hsymm' (b j)).symm
      have hframe_mdiff : MDiffAt (T% (e.localFrame b j)) x :=
        ((e.contMDiffOn_localFrame_baseSet ∞ b j).mdifferentiableOn (by simp)).mdifferentiableAt
          (e.open_baseSet.mem_nhds hbase)
      rw [cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
        ((hV x).mdifferentiableAt (by simp)) hframe_mdiff Filter.univ_mem hevV,
        hbi, christoffelSymbol_apply]
    simpa only [hcoeff] using hrepr
  have hhes := cov.hessianBilin_apply_eq hfm x (b i) hV
  rw [hhes, h1, mvfderiv_opens_comp_val U hdf_diff (b i)]
  change fderiv ℝ (fun z ↦ fderiv ℝ f z (b j)) x.val (b i) -
    mvfderiv 𝓘(ℝ, E) (fun y : U ↦ f y.val) x (cov V x (b i)) = _
  rw [hcov_sum, map_sum]
  refine congrArg (fderiv ℝ (fun z ↦ fderiv ℝ f z (b j)) x.val (b i) - ·) ?_
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, smul_eq_mul, mvfderiv_opens_comp_val U (hf_diff x) (bx k),
    ofOpens_christoffelSymbol_self]
  rfl

/-- Scalar d'Alembertian `□ f = g^{ij} (∇² f)(b_i, b_j)` of a `C²` function `f` on `U : Opens E`
with respect to the Levi-Civita connection of `ofOpens U B`. -/
theorem ofOpens_dalembertianScalar_eq (U : Opens E) (B : E → E →L[ℝ] E →L[ℝ] ℝ)
    (hB : ContDiffOn ℝ ∞ B (U : Set E))
    (hsymm : ∀ x ∈ U, (B x).toBilinForm.IsSymm)
    (hnd : ∀ x ∈ U, (B x).toBilinForm.Nondegenerate)
    (b : Module.Basis ι ℝ E) (x : U) {f : E → ℝ} (hf : ContDiffOn ℝ 2 f (U : Set E)) :
    (ofOpens U B hB hsymm hnd).dalembertianScalar
        (ofOpens U B hB hsymm hnd).leviCivitaConnection (fun y : U ↦ f y.val) x =
      ∑ i, ∑ j, (LinearMap.toMatrix₂ b b (B x.val).toBilinForm)⁻¹ i j *
        (fderiv ℝ (fun z ↦ fderiv ℝ f z (b j)) x.val (b i) -
          ∑ k, christoffelOfJet (LinearMap.toMatrix₂ b b (B x.val).toBilinForm)
            (fun r p q ↦ fderiv ℝ (fun z ↦ B z (b p) (b q)) x.val (b r)) i j k *
            fderiv ℝ f x.val (b k)) := by
  let g := ofOpens U B hB hsymm hnd
  let cov := g.leviCivitaConnection
  have hlc := g.isLeviCivitaConnection_leviCivitaConnection
  have hfm : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 (fun y : U ↦ f y.val) := fun y₀ ↦ by
    have hf' : ContMDiffWithinAt 𝓘(ℝ, E) 𝓘(ℝ) 2 f (U : Set E) y₀.val :=
      contMDiffWithinAt_iff_contDiffWithinAt.2 (hf y₀.val y₀.property)
    exact hf'.comp_of_eq (contMDiff_subtypeVal (I := 𝓘(ℝ, E)) (U := U)).contMDiffAt
      (fun y _ ↦ y.property) rfl
  let M : Matrix ι ι ℝ := LinearMap.toMatrix₂ b b (B x.val).toBilinForm
  have hdet : M.det ≠ 0 := (LinearMap.nondegenerate_iff_det_ne_zero b).1 (hnd x.val x.property)
  let bx : Module.Basis ι ℝ (TangentSpace 𝓘(ℝ, E) x) := b
  let d : ι → TangentSpace 𝓘(ℝ, E) x := fun j ↦ ∑ i, M⁻¹ i j • bx i
  have hd : ∀ i j, g x (bx i) (d j) = if i = j then 1 else 0 := by
    intro i j
    change B x.val (b i) (∑ k, M⁻¹ k j • b k) = if i = j then 1 else 0
    simp only [map_sum, map_smul, smul_eq_mul]
    have hMij (k : ι) : B x.val (b i) (b k) = M i k :=
      (LinearMap.toMatrix₂_apply b b (B x.val).toBilinForm i k).symm
    have hsum : ∑ k, M⁻¹ k j * B x.val (b i) (b k) = (M * M⁻¹) i j := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hMij k, mul_comm]
    rw [hsum, Matrix.mul_nonsing_inv M hdet.isUnit]
    rfl
  have hM_trans : Matrix.transpose M = M := by
    ext p q
    simp only [M, Matrix.transpose_apply, LinearMap.toMatrix₂_apply]
    exact (hsymm x.val x.property).eq (b q) (b p)
  have hMinv_sym (i j : ι) : M⁻¹ j i = M⁻¹ i j := by
    have hinv_t : Matrix.transpose M⁻¹ = M⁻¹ := by
      calc
        Matrix.transpose M⁻¹ = (Matrix.transpose M)⁻¹ := Matrix.transpose_nonsing_inv M
        _ = M⁻¹ := by rw [hM_trans]
    exact congrFun (congrFun hinv_t i) j
  rw [g.dalembertianScalar_eq_sum_of_dual cov hfm x bx d hd]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [cov.hessianBilin_comm hlc.torsion hfm x (bx i) (d i)]
  let V : Π y : U, TangentSpace 𝓘(ℝ, E) y := fun _ ↦ b i
  have hV : CMDiff ∞ (T% V) := by
    intro y₀
    rw [contMDiffAt_section_iff]
    have hev : (fun y : U ↦
          (trivializationAt E (TangentSpace 𝓘(ℝ, E) : U → Type _) y₀ ⟨y, V y⟩).2) =ᶠ[
        𝓝 y₀] fun _ : U ↦ b i := by
      filter_upwards [
        (trivializationAt E (TangentSpace 𝓘(ℝ, E) : U → Type _) y₀).open_baseSet.mem_nhds
          (mem_baseSet_trivializationAt E (TangentSpace 𝓘(ℝ, E) : U → Type _) y₀),
        eventuallyEq_trivializationAt_opens_symm U y₀] with y hy hsymm'
      have h2 := (trivializationAt E (TangentSpace 𝓘(ℝ, E) : U → Type _) y₀).apply_mk_symm hy (b i)
      rw [hsymm' (b i)] at h2
      exact congrArg Prod.snd h2
    exact contMDiff_const.contMDiffAt.congr_of_eventuallyEq hev
  have hlin (v : TangentSpace 𝓘(ℝ, E) x) :
      cov.hessianBilin (fun y : U ↦ f y.val) x v (bx i) =
        mvfderiv 𝓘(ℝ, E) (fun y : U ↦ mvfderiv 𝓘(ℝ, E) (fun z : U ↦ f z.val) y (V y)) x v -
          mvfderiv 𝓘(ℝ, E) (fun y : U ↦ f y.val) x (cov V x v) :=
    cov.hessianBilin_apply_eq hfm x v hV
  have hsum_d : cov.hessianBilin (fun y : U ↦ f y.val) x (d i) (bx i) =
      ∑ j, M⁻¹ j i * cov.hessianBilin (fun y : U ↦ f y.val) x (bx j) (bx i) := by
    simp only [d, hlin, map_sum, map_smul, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
  rw [hsum_d]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [cov.hessianBilin_comm hlc.torsion hfm x (bx j) (bx i), hMinv_sym i j]
  exact congrArg (M⁻¹ i j * ·) (ofOpens_hessianBilin_apply_basis U B hB hsymm hnd b x hf i j)

end CoordinateJet

/-! ### Lorentzian Signature from a Pointwise Orthogonal Frame -/

section Signature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- If `M` is preconnected and `g` admits a `g`-orthogonal basis `(e_0, e_1, …, e_n)` at a single
point `x₀ : M` with `g(e_0, e_0) < 0` and `g(e_{i+1}, e_{i+1}) > 0` for all `i : Fin n`, then `g`
is a Lorentzian metric of signature `(n, 1)` everywhere on `M`. -/
theorem isLorentzianMetric_of_lorentzianBasis [PreconnectedSpace M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {n : ℕ} (x₀ : M)
    (e : Module.Basis (Fin (n + 1)) ℝ (TangentSpace I x₀))
    (horth : ∀ i j, i ≠ j → g x₀ (e i) (e j) = 0)
    (htime : g x₀ (e 0) (e 0) < 0)
    (hspace : ∀ i : Fin n, 0 < g x₀ (e i.succ) (e i.succ)) :
    IsLorentzianMetric n g := by
  refine isLorentzianMetric_of_signature_eq (x₀ := x₀) ?_
  let Q₀ : QuadraticForm ℝ ((Fin n → ℝ) × ℝ) :=
    (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin n ↦ (1 : ℝ))).prod
      (-(QuadraticMap.sq (R := ℝ)))
  let c₀ : ℝ := Real.sqrt (-g x₀ (e 0) (e 0))
  let c : Fin n → ℝ := fun i ↦ Real.sqrt (g x₀ (e i.succ) (e i.succ))
  have hc₀_pos : 0 < c₀ := Real.sqrt_pos.2 (neg_pos.2 htime)
  have hc_pos : ∀ i : Fin n, 0 < c i := fun i ↦ Real.sqrt_pos.2 (hspace i)
  let eqv : (g x₀).toBilinForm.toQuadraticMap.IsometryEquiv Q₀ :=
    { toLinearEquiv :=
        e.repr.trans
          { toFun := fun f ↦ (fun i : Fin n ↦ c i * f i.succ, c₀ * f 0)
            invFun := fun p ↦ Finsupp.equivFunOnFinite.symm
              (Fin.cons (p.2 / c₀) (fun i : Fin n ↦ p.1 i / c i))
            left_inv := fun f ↦ by
              ext j
              change (Finsupp.equivFunOnFinite (Finsupp.equivFunOnFinite.symm
                (Fin.cons (c₀ * f 0 / c₀) (fun i : Fin n ↦ c i * f i.succ / c i)))) j = f j
              rw [Equiv.apply_symm_apply]
              refine Fin.cases ?_ ?_ j
              · simp only [Fin.cons_zero]
                field_simp [hc₀_pos.ne']
              · intro i
                simp only [Fin.cons_succ]
                field_simp [(hc_pos i).ne']
            right_inv := fun p ↦ by
              rcases p with ⟨x, t⟩
              ext i
              · change c i * (Finsupp.equivFunOnFinite (Finsupp.equivFunOnFinite.symm
                  (Fin.cons (t / c₀) (fun i : Fin n ↦ x i / c i)))) i.succ = x i
                rw [Equiv.apply_symm_apply]
                simp only [Fin.cons_succ]
                field_simp [(hc_pos i).ne']
              · change c₀ * (Finsupp.equivFunOnFinite (Finsupp.equivFunOnFinite.symm
                  (Fin.cons (t / c₀) (fun i : Fin n ↦ x i / c i)))) 0 = t
                rw [Equiv.apply_symm_apply]
                simp only [Fin.cons_zero]
                field_simp [hc₀_pos.ne']
            map_add' := fun f₁ f₂ ↦ by
              ext <;> simp [mul_add]
            map_smul' := fun r f ↦ by
              ext <;> simp [mul_left_comm] }
      map_app' := fun v ↦ by
        have hv : v = ∑ j : Fin (n + 1), e.repr v j • e j := (e.sum_repr v).symm
        have hbil : (g x₀).toBilinForm.toQuadraticMap v =
            ∑ j : Fin (n + 1), (e.repr v j) ^ 2 * g x₀ (e j) (e j) := by
          conv_lhs => rw [hv]
          simp only [LinearMap.BilinMap.toQuadraticMap_apply, ContinuousLinearMap.toBilinForm_apply,
            map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_eq_single i]
          · ring
          · intro j _ hji
            rw [horth j i hji, mul_zero]
          · intro hi
            exact False.elim (hi (Finset.mem_univ i))
        rw [hbil, Fin.sum_univ_succ]
        simp only [Q₀, QuadraticMap.prod_apply, QuadraticMap.weightedSumSquares_apply,
          _root_.neg_apply, QuadraticMap.sq_apply, smul_eq_mul, one_mul]
        have hsq₀ : (c₀ * e.repr v 0) ^ 2 = -(e.repr v 0 ^ 2 * g x₀ (e 0) (e 0)) := by
          have h1 : c₀ ^ 2 = -g x₀ (e 0) (e 0) := Real.sq_sqrt (neg_nonneg.2 htime.le)
          calc (c₀ * e.repr v 0) ^ 2 = c₀ ^ 2 * e.repr v 0 ^ 2 := by ring
            _ = -(e.repr v 0 ^ 2 * g x₀ (e 0) (e 0)) := by rw [h1]; ring
        have hsqi (i : Fin n) : (c i * e.repr v i.succ) ^ 2 =
            e.repr v i.succ ^ 2 * g x₀ (e i.succ) (e i.succ) := by
          have h1 : (c i) ^ 2 = g x₀ (e i.succ) (e i.succ) := Real.sq_sqrt (hspace i).le
          calc (c i * e.repr v i.succ) ^ 2 = (c i) ^ 2 * e.repr v i.succ ^ 2 := by ring
            _ = e.repr v i.succ ^ 2 * g x₀ (e i.succ) (e i.succ) := by rw [h1]; ring
        change ∑ i : Fin n, (c i * e.repr v i.succ) * (c i * e.repr v i.succ) +
            -(c₀ * e.repr v 0 * (c₀ * e.repr v 0)) =
          e.repr v 0 ^ 2 * g x₀ (e 0) (e 0) +
            ∑ i : Fin n, e.repr v i.succ ^ 2 * g x₀ (e i.succ) (e i.succ)
        simp only [← sq, hsq₀, hsqi]
        ring }
  let Qpos : QuadraticForm ℝ (Fin n → ℝ) :=
    QuadraticMap.weightedSumSquares ℝ (fun _ : Fin n ↦ (1 : ℝ))
  let Qsq : QuadraticForm ℝ ℝ := QuadraticMap.sq (R := ℝ)
  have hpd_pos : Qpos.PosDef := fun f hf ↦ by
    have hex : ∃ i, f i ≠ 0 := Function.ne_iff.1 hf
    rcases hex with ⟨i, hi⟩
    rw [QuadraticMap.weightedSumSquares_apply]
    refine Finset.sum_pos' (fun j _ ↦ by simp [mul_self_nonneg])
      ⟨i, Finset.mem_univ i, by simp [mul_self_pos.2 hi]⟩
  have hpd_sq : Qsq.PosDef := fun r hr ↦ by
    change (0 : ℝ) < r * r; exact mul_self_pos.2 hr
  have hneg_pos : sigNeg Qpos = 0 :=
    ((QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot Qpos).1 hpd_pos).1
  have hpos_pos : sigPos Qpos = n := by
    have hnd : Qpos.Nondegenerate := QuadraticMap.nondegenerate_iff_radical_eq_bot.2
      ((QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot Qpos).1 hpd_pos).2
    have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate Qpos hnd
    rw [hneg_pos, Module.finrank_pi, Fintype.card_fin] at hsum
    omega
  have hneg_sq : sigNeg Qsq = 0 :=
    ((QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot Qsq).1 hpd_sq).1
  have hpos_sq : sigPos Qsq = 1 := by
    have hnd : Qsq.Nondegenerate := QuadraticMap.nondegenerate_iff_radical_eq_bot.2
      ((QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot Qsq).1 hpd_sq).2
    have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate Qsq hnd
    rw [hneg_sq, Module.finrank_self] at hsum
    omega
  refine Prod.ext ?_ ?_
  · rw [signature_fst, QuadraticMap.Equivalent.sigPos_eq ⟨eqv⟩, QuadraticForm.sigPos_prod,
      sigPos_neg, hpos_pos, hneg_sq, add_zero]
  · rw [signature_snd, QuadraticMap.Equivalent.sigNeg_eq ⟨eqv⟩, QuadraticForm.sigNeg_prod,
      sigNeg_neg, hneg_pos, hpos_sq, zero_add]

end Signature

end TauCeti.Manifold.ContMDiffNondegenerateMetric

/-! ### Non-Vacuity Witness on an Open Coordinate Domain -/

namespace PseudoRiemannian

open TauCeti.Manifold

/-- Non-vacuity witness for `ContMDiffNondegenerateMetric.ofOpens` and
`ContMDiffNondegenerateMetric.isLorentzianMetric_of_lorentzianBasis`: on the upper half-plane
`U = {x : Fin 2 → ℝ | 0 < x 0}`, the metric `-x₀² dt² + dx²` defines a smooth Lorentzian
metric of signature `(1, 1)` with nontrivial Christoffel symbol `Γ⁰₀₀ = 1 / x₀`. -/
theorem exists_coordinate_metric_opens_witness :
    ∃ (U : Opens (Fin 2 → ℝ))
      (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin 2 → ℝ)) (M := U)),
      IsLorentzianMetric 1 g ∧
      ∀ x : U,
        christoffelSymbol 𝓘(ℝ, Fin 2 → ℝ) (Pi.basisFun ℝ (Fin 2))
          (trivializationAt (Fin 2 → ℝ) (TangentSpace 𝓘(ℝ, Fin 2 → ℝ)) x)
          g.leviCivitaConnection 0 0 0 x = (x.val 0)⁻¹ := by
  let U : Opens (Fin 2 → ℝ) := ⟨{x | 0 < x 0}, isOpen_lt continuous_const (continuous_apply 0)⟩
  let B : (Fin 2 → ℝ) → (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) →L[ℝ] ℝ := fun x ↦
    LinearMap.toContinuousLinearMap
      { toFun := fun u ↦ LinearMap.toContinuousLinearMap
          { toFun := fun v ↦ -(x 0) ^ 2 * u 0 * v 0 + u 1 * v 1
            map_add' := fun v₁ v₂ ↦ by simp only [Pi.add_apply]; ring
            map_smul' := fun c v ↦ by
              simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
        map_add' := fun u₁ u₂ ↦ by
          ext v
          change -(x 0) ^ 2 * (u₁ + u₂) 0 * v 0 + (u₁ + u₂) 1 * v 1 =
            (-(x 0) ^ 2 * u₁ 0 * v 0 + u₁ 1 * v 1) + (-(x 0) ^ 2 * u₂ 0 * v 0 + u₂ 1 * v 1)
          simp only [Pi.add_apply]; ring
        map_smul' := fun c u ↦ by
          ext v
          change -(x 0) ^ 2 * (c • u) 0 * v 0 + (c • u) 1 * v 1 =
            c * (-(x 0) ^ 2 * u 0 * v 0 + u 1 * v 1)
          simp only [Pi.smul_apply, smul_eq_mul]; ring }
  have hB_eval (x u v : Fin 2 → ℝ) : B x u v = -(x 0) ^ 2 * u 0 * v 0 + u 1 * v 1 := rfl
  have hB : ContDiffOn ℝ ∞ B (U : Set (Fin 2 → ℝ)) := by
    refine ContDiff.contDiffOn ?_
    rw [contDiff_clm_apply_iff]
    intro u
    rw [contDiff_clm_apply_iff]
    intro v
    have h0 : ContDiff ℝ ∞ (fun x : Fin 2 → ℝ ↦ x 0) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff
    change ContDiff ℝ ∞ (fun x : Fin 2 → ℝ ↦ -(x 0) ^ 2 * u 0 * v 0 + u 1 * v 1)
    fun_prop
  have hsymm : ∀ x ∈ U, (B x).toBilinForm.IsSymm := fun x _ ↦ ⟨fun u v ↦ by
    simp only [ContinuousLinearMap.toBilinForm_apply, hB_eval]; ring⟩
  have hnd : ∀ x ∈ U, (B x).toBilinForm.Nondegenerate := by
    intro x hx
    have hx0 : x 0 ≠ 0 := ne_of_gt hx
    have hsq : -(x 0) ^ 2 ≠ 0 := neg_ne_zero.2 (pow_ne_zero 2 hx0)
    refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩ <;> refine funext fun i ↦ ?_
    · fin_cases i
      · have h0 := hu (Pi.single 0 1)
        simp only [ContinuousLinearMap.toBilinForm_apply, hB_eval, Pi.single_eq_same,
          Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)] at h0
        have : -(x 0) ^ 2 * u 0 = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_left hsq
      · have h1 := hu (Pi.single 1 1)
        simp only [ContinuousLinearMap.toBilinForm_apply, hB_eval, Pi.single_eq_same,
          Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1)] at h1
        simpa using h1
    · fin_cases i
      · have h0 := hu (Pi.single 0 1)
        simp only [ContinuousLinearMap.toBilinForm_apply, hB_eval, Pi.single_eq_same,
          Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)] at h0
        have : -(x 0) ^ 2 * u 0 = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_left hsq
      · have h1 := hu (Pi.single 1 1)
        simp only [ContinuousLinearMap.toBilinForm_apply, hB_eval, Pi.single_eq_same,
          Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1)] at h1
        simpa using h1
  let g := ContMDiffNondegenerateMetric.ofOpens U B hB hsymm hnd
  have hconv : Convex ℝ (U : Set (Fin 2 → ℝ)) := by
    intro x hx y hy a b ha hb hab
    change 0 < (a • x + b • y) 0
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · rw [zero_add] at hab; subst hab
      have hy0 : (0 : ℝ) < y 0 := hy
      linarith
    · have hb0 : 0 ≤ b * y 0 := mul_nonneg hb (le_of_lt hy)
      have ha0 : 0 < a * x 0 := mul_pos ha' hx
      linarith
  have : PreconnectedSpace U := Subtype.preconnectedSpace hconv.isPreconnected
  let x₀ : U := ⟨![1, 0], by simp [U]⟩
  let e : Module.Basis (Fin 2) ℝ (TangentSpace 𝓘(ℝ, Fin 2 → ℝ) x₀) := Pi.basisFun ℝ (Fin 2)
  have hlor : IsLorentzianMetric 1 g := by
    refine g.isLorentzianMetric_of_lorentzianBasis x₀ e ?_ ?_ ?_
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact False.elim (hij rfl)
      · change -((![(1 : ℝ), 0] : Fin 2 → ℝ) 0) ^ 2 *
          (Pi.basisFun ℝ (Fin 2) 0 0) * (Pi.basisFun ℝ (Fin 2) 1 0) +
          (Pi.basisFun ℝ (Fin 2) 0 1) * (Pi.basisFun ℝ (Fin 2) 1 1) = 0
        simp
      · change -((![(1 : ℝ), 0] : Fin 2 → ℝ) 0) ^ 2 *
          (Pi.basisFun ℝ (Fin 2) 1 0) * (Pi.basisFun ℝ (Fin 2) 0 0) +
          (Pi.basisFun ℝ (Fin 2) 1 1) * (Pi.basisFun ℝ (Fin 2) 0 1) = 0
        simp
      · exact False.elim (hij rfl)
    · change -((![(1 : ℝ), 0] : Fin 2 → ℝ) 0) ^ 2 *
        (Pi.basisFun ℝ (Fin 2) 0 0) * (Pi.basisFun ℝ (Fin 2) 0 0) +
        (Pi.basisFun ℝ (Fin 2) 0 1) * (Pi.basisFun ℝ (Fin 2) 0 1) < 0
      simp
    · intro i
      fin_cases i
      change 0 < -((![(1 : ℝ), 0] : Fin 2 → ℝ) 0) ^ 2 *
        (Pi.basisFun ℝ (Fin 2) 1 0) * (Pi.basisFun ℝ (Fin 2) 1 0) +
        (Pi.basisFun ℝ (Fin 2) 1 1) * (Pi.basisFun ℝ (Fin 2) 1 1)
      simp
  refine ⟨U, g, hlor, fun x ↦ ?_⟩
  let b := Pi.basisFun ℝ (Fin 2)
  rw [ContMDiffNondegenerateMetric.ofOpens_christoffelSymbol_self U B hB hsymm hnd b x 0 0 0,
    christoffelOfJet_def, Fin.sum_univ_two]
  have hmat : LinearMap.toMatrix₂ b b (B x.val).toBilinForm =
      !![-(x.val 0) ^ 2, 0; 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [b, hB_eval]
  have hinv : (LinearMap.toMatrix₂ b b (B x.val).toBilinForm)⁻¹ 0 0 = (-(x.val 0) ^ 2)⁻¹ := by
    rw [hmat, Matrix.inv_def, Matrix.adjugate_fin_two]
    simp [Matrix.det_fin_two]
  have hd0 : fderiv ℝ (fun z : Fin 2 → ℝ ↦ B z (b 0) (b 0)) x.val (b 0) = -2 * x.val 0 := by
    have hfun : (fun z : Fin 2 → ℝ ↦ B z (b 0) (b 0)) =
        -(⇑(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)) *
          ⇑(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2))) := by
      ext z; simp [b, hB_eval, sq]
    rw [hfun]
    have h0 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)).hasFDerivAt
      (x := x.val)
    have hd := (h0.mul h0).neg
    rw [hd.fderiv]
    simp only [b, _root_.neg_apply, _root_.add_apply, smul_apply, ContinuousLinearMap.proj_apply,
      Pi.basisFun_apply, Pi.single_eq_same, smul_eq_mul]
    ring
  have hd1 : fderiv ℝ (fun z : Fin 2 → ℝ ↦ B z (b 0) (b 0)) x.val (b 1) = 0 := by
    have hfun : (fun z : Fin 2 → ℝ ↦ B z (b 0) (b 0)) =
        -(⇑(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)) *
          ⇑(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2))) := by
      ext z; simp [b, hB_eval, sq]
    rw [hfun]
    have h0 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)).hasFDerivAt
      (x := x.val)
    have hd := (h0.mul h0).neg
    rw [hd.fderiv]
    simp [b]
  have hd01 : fderiv ℝ (fun z : Fin 2 → ℝ ↦ B z (b 0) (b 1)) x.val (b 0) = 0 := by
    have hfun : (fun z : Fin 2 → ℝ ↦ B z (b 0) (b 1)) = Function.const _ (0 : ℝ) := by
      ext z; simp [b, hB_eval]
    rw [hfun, fderiv_const]
    simp
  rw [hinv, hd0, hd1, hd01]
  have hx0 : x.val 0 ≠ 0 := ne_of_gt x.property
  field_simp
  ring

end PseudoRiemannian
