/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.PseudoRiemannian.ConformalMetric
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Restriction

import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import TauCeti.Geometry.Manifold.ContMDiff.Log
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Restriction
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Open Restriction of Connections and Local Conformal Flatness for Nondegenerate Metrics

This module develops open-submanifold restriction of ambient covariant derivatives, naturality of
the Riemann curvature tensor under local isometries of smooth symmetric nondegenerate metrics
`g : ContMDiffNondegenerateMetric (I := I) (M := M)` of arbitrary signature, the theory of local
conformal flatness (including conformal invariance under nowhere-vanishing smooth factors of
arbitrary sign), and concrete Minkowski 3-space witnesses under standard Lean axioms.

## Main declarations

- `PseudoRiemannian.extendOpenVectorField`, `extendOpenVectorField_coe`,
  `extendOpenVectorField_apply_of_mem`, `extendOpenVectorField_apply_of_notMem`: zero-extension
  of vector fields from an open submanifold to the ambient manifold.
- `PseudoRiemannian.restrictCovariantDerivative`, `restrictCovariantDerivative_def`,
  `restrictCovariantDerivative_apply`, `restrictCovariantDerivative_apply_of_eventuallyEq`,
  `isTorsionFree_restrictCovariantDerivative`, `restrictCovariantDerivative_torsion_eq_zero`,
  `contMDiffCovariantDerivative_restrictCovariantDerivative`,
  `restrictCovariantDerivative_curvatureTensor`, `restrictCovariantDerivative_ricciTensor`:
  open-submanifold restriction of covariant derivatives and compatibility with torsion, smoothness,
  curvature, and Ricci curvature.
- `PseudoRiemannian.curvatureTensor_eq_of_isLeviCivitaConnection`,
  `curvatureTensor_eq_of_isLocalIsometry`,
  `restrictOpenTangentSpace_leviCivitaConnection_curvatureTensor`: uniqueness and local-isometry
  naturality of Levi-Civita curvature tensors for nondegenerate metrics.
- `PseudoRiemannian.IsLocallyConformallyFlat`, `isLocallyConformallyFlat_def`,
  `isLocallyConformallyFlat_iff`, `isLocallyConformallyFlat_of_global_conformal_flat`,
  `isLocallyConformallyFlat_of_curvatureTensor_eq_zero`, `IsLocallyConformallyFlat.rescale`,
  `isLocallyConformallyFlat_rescale_iff`: local conformal flatness and its conformal invariance.
- `PseudoRiemannian.curvatureTensor_minkowskiMetric3_leviCivitaConnection`,
  `isLocallyConformallyFlat_minkowskiMetric3`,
  `isLocallyConformallyFlat_minkowskiMetric3_rescale`: Minkowski 3-space flatness and local
  conformal flatness witnesses.

## References

* Sjors Heefer, *Berwald m-Kropina spaces of arbitrary signature: Metrizability and
  Ricci-flatness*, arXiv:2407.00094 (2024) (source licensed under CC BY 4.0).
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Manifold Set TopologicalSpace VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace PseudoRiemannian

open TauCeti.Manifold

/-! ### 1. Open Restriction of Covariant Derivatives and Local Isometry Curvature -/

section OpenRestriction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Zero-extension of a tangent vector field `Y` on an open submanifold `U ⊆ M` to a vector
field on `M` via `TauCeti.Manifold.tangentSpaceOpenEquiv`. -/
def extendOpenVectorField (U : Opens M) (Y : Π y : U, TangentSpace I y) (z : M) :
    TangentSpace I z :=
  @dite _ (z ∈ U) (Classical.propDecidable _)
    (fun hz ↦ tangentSpaceOpenEquiv (I := I) ⟨z, hz⟩ (Y ⟨z, hz⟩)) (fun _ ↦ 0)

private def extendOpenScalar (U : Opens M) (f : U → ℝ) (z : M) : ℝ :=
  @dite _ (z ∈ U) (Classical.propDecidable _) (fun hz ↦ f ⟨z, hz⟩) (fun _ ↦ 0)

/-- On points of `U`, `extendOpenVectorField U Y` agrees with `Y` via `tangentSpaceOpenEquiv`. -/
@[simp]
theorem extendOpenVectorField_coe (U : Opens M) (Y : Π y : U, TangentSpace I y) (y : U) :
    extendOpenVectorField U Y (y : M) = tangentSpaceOpenEquiv (I := I) y (Y y) := by
  rcases y with ⟨y, hy⟩
  exact dite_eq_left hy

/-- On points `z ∈ U`, `extendOpenVectorField U Y z` equals `tangentSpaceOpenEquiv ⟨z, hz⟩`
applied to `Y ⟨z, hz⟩`. -/
theorem extendOpenVectorField_apply_of_mem (U : Opens M) (Y : Π y : U, TangentSpace I y)
    {z : M} (hz : z ∈ U) :
    extendOpenVectorField U Y z = tangentSpaceOpenEquiv (I := I) ⟨z, hz⟩ (Y ⟨z, hz⟩) :=
  dite_eq_left hz

/-- Outside `U`, `extendOpenVectorField U Y` vanishes. -/
@[simp]
theorem extendOpenVectorField_apply_of_notMem (U : Opens M) (Y : Π y : U, TangentSpace I y)
    {z : M} (hz : z ∉ U) :
    extendOpenVectorField U Y z = 0 :=
  dite_eq_right hz

private lemma extendOpenVectorField_add (U : Opens M) (Y Y' : Π y : U, TangentSpace I y) :
    extendOpenVectorField U (Y + Y') =
      extendOpenVectorField U Y + extendOpenVectorField U Y' := by
  funext z
  by_cases hz : z ∈ U
  · simp only [Pi.add_apply, extendOpenVectorField_apply_of_mem U _ hz, map_add]
  · simp [extendOpenVectorField_apply_of_notMem, hz]

private lemma extendOpenVectorField_smul (U : Opens M) (f : U → ℝ)
    (Y : Π y : U, TangentSpace I y) :
    extendOpenVectorField U (f • Y) = extendOpenScalar U f • extendOpenVectorField U Y := by
  classical
  funext z
  by_cases hz : z ∈ U
  · simp only [Pi.smul_apply', extendOpenVectorField_apply_of_mem U _ hz, map_smul]
    simp [extendOpenScalar, hz]
  · simp [extendOpenVectorField_apply_of_notMem, extendOpenScalar, hz]

variable [IsManifold I 1 M]

private lemma mdifferentiableAt_extendOpenVectorField {U : Opens M}
    {Y : Π y : U, TangentSpace I y} {x : U} (hY : MDiffAt (T% Y) x) :
    MDiffAt (T% (extendOpenVectorField U Y)) (x : M) := by
  classical
  let eU := trivializationAt E (TangentSpace I : U → Type _) x
  let eM := trivializationAt E (TangentSpace I : M → Type _) (x : M)
  let f₀ : U → E := fun y ↦ (eU ⟨y, Y y⟩).2
  have hf₀ : MDiffAt f₀ x := by simpa only [mdifferentiableAt_section_iff] using hY
  let f : M → E := fun z ↦ if hz : z ∈ U then f₀ ⟨z, hz⟩ else 0
  have hf : MDiffAt f (x : M) := by
    refine mdifferentiableAt_comp_subtype_val_iff.1 ?_
    have hcomp : f ∘ (Subtype.val : U → M) = f₀ := by funext y; simp [f, y.property]
    rwa [hcomp]
  let Z : Π z : M, TangentSpace I z := fun z ↦ eM.symm z (f z)
  have hZ : MDiffAt (T% Z) (x : M) := by
    rw [mdifferentiableAt_section_iff]
    refine hf.congr_of_eventuallyEq ?_
    filter_upwards [eM.open_baseSet.mem_nhds (mem_baseSet_trivializationAt E
      (TangentSpace I : M → Type _) (x : M))] with z hz
    exact congrArg Prod.snd (eM.apply_mk_symm hz (f z))
  have hevU : ∀ᶠ y in 𝓝 x, tangentSpaceOpenEquiv (I := I) y (Y y) = Z (y : M) := by
    filter_upwards [eU.open_baseSet.mem_nhds (mem_baseSet_trivializationAt E
      (TangentSpace I : U → Type _) x),
      continuousAt_subtypeVal.eventually (eM.open_baseSet.mem_nhds
        (mem_baseSet_trivializationAt E (TangentSpace I : M → Type _) (x : M))),
      eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq (I := I) x]
      with y hyU hyM hsymm
    have hYeq : eU.symmL ℝ y (f₀ y) = Y y := by
      simpa only [f₀, eU.symmL_apply hyU] using eU.symm_apply_apply_mk hyU (Y y)
    have hfy : f (y : M) = f₀ y := by simp [f, y.property]
    dsimp only [Z]
    rw [← hYeq, hsymm (f₀ y), hfy, eM.symmL_apply hyM]
  obtain ⟨V, hV, hVopen, hxV⟩ := mem_nhds_iff.mp hevU
  have hevM : extendOpenVectorField U Y =ᶠ[𝓝 (x : M)] Z := by
    have hVopenM : IsOpen ((Subtype.val : U → M) '' V) :=
      U.isOpen.isOpenEmbedding_subtypeVal.isOpenMap V hVopen
    filter_upwards [hVopenM.mem_nhds ⟨x, hxV, rfl⟩] with z hz
    obtain ⟨y, hyV, rfl⟩ := hz
    rw [extendOpenVectorField_coe, hV hyV]
  exact hZ.congr_of_eventuallyEq (hevM.mono fun z hz ↦ congrArg (TotalSpace.mk' E z) hz)

/-- Restriction of an ambient covariant derivative `cov` on `TM` to an open submanifold `U`,
obtained by extending sections on `U` by zero outside `U` and transporting along
`TauCeti.Manifold.tangentSpaceOpenEquiv`. -/
def restrictCovariantDerivative
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) (U : Opens M) :
    CovariantDerivative I E (TangentSpace I : U → Type _) where
  toFun Y x :=
    (tangentSpaceOpenEquiv (I := I) x).symm.toContinuousLinearMap.comp
      ((cov (extendOpenVectorField U Y) (x : M)).comp
        (tangentSpaceOpenEquiv (I := I) x).toContinuousLinearMap)
  isCovariantDerivativeOnUniv := {
    add := fun {Y Y'} x hY hY' _ ↦ by
      ext v
      have hYe := mdifferentiableAt_extendOpenVectorField hY
      have hYe' := mdifferentiableAt_extendOpenVectorField hY'
      rw [extendOpenVectorField_add]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        cov.isCovariantDerivativeOnUniv.add hYe hYe', add_apply, map_add]
    leibniz := fun {Y f} x hY hf _ ↦ by
      ext v
      have hYe := mdifferentiableAt_extendOpenVectorField hY
      have hcomp : extendOpenScalar U f ∘ (Subtype.val : U → M) = f := by
        classical
        funext y
        simp [extendOpenScalar, y.property]
      have hfExt : MDiffAt (extendOpenScalar U f) (x : M) := by
        refine mdifferentiableAt_comp_subtype_val_iff.1 ?_
        rwa [hcomp]
      have hderiv : mvfderiv I (extendOpenScalar U f) (x : M)
          (tangentSpaceOpenEquiv (I := I) x v) = mvfderiv I f x v := by
        have hm :=
          TauCeti.Manifold.mfderiv_comp_subtype_val_apply (I := 𝓘(ℝ))
            (f := extendOpenScalar U f) (x := x) v
        rw [hcomp] at hm
        change mfderiv I 𝓘(ℝ) (extendOpenScalar U f) (x : M)
            (tangentSpaceOpenEquiv (I := I) x v) =
          mfderiv I 𝓘(ℝ) f x v
        rw [tangentSpaceOpenEquiv_apply]
        exact hm.symm
      rw [extendOpenVectorField_smul]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        cov.isCovariantDerivativeOnUniv.leibniz hYe hfExt, add_apply,
        smul_apply, ContinuousLinearMap.smulRight_apply,
        map_add, map_smul, extendOpenVectorField_coe]
      have hfx : extendOpenScalar U f (x : M) = f x := by
        classical
        simp [extendOpenScalar, x.property]
      rw [hfx, hderiv]
      simp only [ContinuousLinearEquiv.symm_apply_apply] }

/-- Unfolding identity for `restrictCovariantDerivative` via extension by zero outside `U`. -/
theorem restrictCovariantDerivative_def
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) (U : Opens M)
    (Y : Π y : U, TangentSpace I y) (x : U) (v : TangentSpace I x) :
    restrictCovariantDerivative cov U Y x v =
      (tangentSpaceOpenEquiv (I := I) x).symm
        (cov (extendOpenVectorField U Y) (x : M) (tangentSpaceOpenEquiv (I := I) x v)) := by rfl

/-- Evaluation of `restrictCovariantDerivative cov U` on the pullback `mpullback Subtype.val Y`
of a differentiable ambient vector field `Y` agrees with `cov Y` under `tangentSpaceOpenEquiv`. -/
theorem restrictCovariantDerivative_apply
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) (U : Opens M)
    {Y : Π z : M, TangentSpace I z} {x : U} (hY : MDiffAt (T% Y) (x : M))
    (v : TangentSpace I x) :
    restrictCovariantDerivative cov U (VectorField.mpullback I I Subtype.val Y) x v =
      (tangentSpaceOpenEquiv (I := I) x).symm
        (cov Y (x : M) (tangentSpaceOpenEquiv (I := I) x v)) := by
  have hev : extendOpenVectorField U (VectorField.mpullback I I Subtype.val Y) =ᶠ[𝓝 (x : M)] Y := by
    filter_upwards [U.isOpen.mem_nhds x.property] with z hz
    rw [extendOpenVectorField_coe U _ ⟨z, hz⟩, mpullback_apply, mfderiv_subtype_val,
      ContinuousLinearMap.inverse_equiv]
    exact (tangentSpaceOpenEquiv (I := I) ⟨z, hz⟩).apply_symm_apply (Y z)
  have hYext : MDiffAt (T% (extendOpenVectorField U (VectorField.mpullback I I Subtype.val Y)))
      (x : M) :=
    hY.congr_of_eventuallyEq (hev.mono fun z hz ↦ congrArg (TotalSpace.mk' E z) hz)
  have hcongr := cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hYext hY
    Filter.univ_mem hev
  rw [restrictCovariantDerivative_def, hcongr]

/-- If `Y : Π y : U, TangentSpace I y` and `Z : Π z : M, TangentSpace I z` are differentiable
and agree under `tangentSpaceOpenEquiv` near `x : U`, then `restrictCovariantDerivative cov U Y`
agrees with `cov Z` at `x`. -/
theorem restrictCovariantDerivative_apply_of_eventuallyEq
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) (U : Opens M)
    {Y : Π y : U, TangentSpace I y} {Z : Π z : M, TangentSpace I z} {x : U}
    (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) (x : M))
    (hYZ : ∀ᶠ y in 𝓝 x, tangentSpaceOpenEquiv (I := I) y (Y y) = Z (y : M))
    (v : TangentSpace I x) :
    restrictCovariantDerivative cov U Y x v =
      (tangentSpaceOpenEquiv (I := I) x).symm
        (cov Z (x : M) (tangentSpaceOpenEquiv (I := I) x v)) := by
  obtain ⟨V, hV, hVopen, hxV⟩ := mem_nhds_iff.mp hYZ
  have hVopenM : IsOpen ((Subtype.val : U → M) '' V) :=
    U.isOpen.isOpenEmbedding_subtypeVal.isOpenMap V hVopen
  have hev : extendOpenVectorField U Y =ᶠ[𝓝 (x : M)] Z := by
    filter_upwards [hVopenM.mem_nhds ⟨x, hxV, rfl⟩] with z hz
    obtain ⟨y, hyV, rfl⟩ := hz
    rw [extendOpenVectorField_coe, hV hyV]
  have hcongr := cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    (mdifferentiableAt_extendOpenVectorField hY) hZ Filter.univ_mem hev
  rw [restrictCovariantDerivative_def, hcongr]

private lemma tangentSpaceOpenEquiv_mlieBracket_eq
    [CompleteSpace E] [IsManifold I (minSmoothness ℝ 2) M]
    (U : Opens M) {X Y : Π y : U, TangentSpace I y} {x : U}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    tangentSpaceOpenEquiv (I := I) x (mlieBracket I X Y x) =
      mlieBracket I (extendOpenVectorField U X) (extendOpenVectorField U Y) (x : M) := by
  let φ : U → E := (extChartAt I (x : M)) ∘ (Subtype.val : U → M)
  have hφ : ContMDiffAt I 𝓘(ℝ, E) ∞ φ x :=
    (contMDiffAt_extChartAt (I := I) (x := (x : M))).comp x
      (contMDiff_subtypeVal (I := I) (U := U)).contMDiffAt
  have hXext := mdifferentiableAt_extendOpenVectorField hX
  have hYext := mdifferentiableAt_extendOpenVectorField hY
  have heqY : ∀ y : U, mvfderiv I φ y (Y y) =
      mvfderiv I (extChartAt I (x : M)) (y : M) (extendOpenVectorField U Y (y : M)) := by
    intro y
    change mfderiv I 𝓘(ℝ, E) ((extChartAt I (x : M)) ∘ (Subtype.val : U → M)) y (Y y) =
      mfderiv I 𝓘(ℝ, E) (extChartAt I (x : M)) (y : M) (extendOpenVectorField U Y (y : M))
    rw [extendOpenVectorField_coe, tangentSpaceOpenEquiv_apply]
    exact TauCeti.Manifold.mfderiv_comp_subtype_val_apply (f := extChartAt I (x : M)) (Y y)
  have heqX : ∀ y : U, mvfderiv I φ y (X y) =
      mvfderiv I (extChartAt I (x : M)) (y : M) (extendOpenVectorField U X (y : M)) := by
    intro y
    change mfderiv I 𝓘(ℝ, E) ((extChartAt I (x : M)) ∘ (Subtype.val : U → M)) y (X y) =
      mfderiv I 𝓘(ℝ, E) (extChartAt I (x : M)) (y : M) (extendOpenVectorField U X (y : M))
    rw [extendOpenVectorField_coe, tangentSpaceOpenEquiv_apply]
    exact TauCeti.Manifold.mfderiv_comp_subtype_val_apply (f := extChartAt I (x : M)) (X y)
  have hdY : mvfderiv I (fun y ↦ mvfderiv I φ y (Y y)) x (X x) =
      mvfderiv I (fun z ↦ mvfderiv I (extChartAt I (x : M)) z
        (extendOpenVectorField U Y z)) (x : M) (extendOpenVectorField U X (x : M)) := by
    have hcomp : (fun y : U ↦ mvfderiv I φ y (Y y)) =
        (fun z ↦ mvfderiv I (extChartAt I (x : M)) z (extendOpenVectorField U Y z)) ∘
          (Subtype.val : U → M) := funext heqY
    rw [hcomp, extendOpenVectorField_coe, tangentSpaceOpenEquiv_apply]
    exact TauCeti.Manifold.mfderiv_comp_subtype_val_apply
      (f := fun z ↦ mvfderiv I (extChartAt I (x : M)) z (extendOpenVectorField U Y z)) (X x)
  have hdX : mvfderiv I (fun y ↦ mvfderiv I φ y (X y)) x (Y x) =
      mvfderiv I (fun z ↦ mvfderiv I (extChartAt I (x : M)) z
        (extendOpenVectorField U X z)) (x : M) (extendOpenVectorField U Y (x : M)) := by
    have hcomp : (fun y : U ↦ mvfderiv I φ y (X y)) =
        (fun z ↦ mvfderiv I (extChartAt I (x : M)) z (extendOpenVectorField U X z)) ∘
          (Subtype.val : U → M) := funext heqX
    rw [hcomp, extendOpenVectorField_coe, tangentSpaceOpenEquiv_apply]
    exact TauCeti.Manifold.mfderiv_comp_subtype_val_apply
      (f := fun z ↦ mvfderiv I (extChartAt I (x : M)) z (extendOpenVectorField U X z)) (Y x)
  have hbrU := mvfderiv_mlieBracket hφ (n := ∞) (by simp) hX hY
  have hφbr : mvfderiv I φ x (mlieBracket I X Y x) =
      mvfderiv I (extChartAt I (x : M)) (x : M)
        (tangentSpaceOpenEquiv (I := I) x (mlieBracket I X Y x)) := by
    change mfderiv I 𝓘(ℝ, E) ((extChartAt I (x : M)) ∘ (Subtype.val : U → M)) x
        (mlieBracket I X Y x) =
      mfderiv I 𝓘(ℝ, E) (extChartAt I (x : M)) (x : M)
        (tangentSpaceOpenEquiv (I := I) x (mlieBracket I X Y x))
    rw [tangentSpaceOpenEquiv_apply]
    exact TauCeti.Manifold.mfderiv_comp_subtype_val_apply
      (f := extChartAt I (x : M)) (mlieBracket I X Y x)
  rw [hφbr, hdY, hdX] at hbrU
  exact TauCeti.eq_mlieBracket_of_mvfderiv_extChartAt hXext hYext hbrU

/-- Restriction to an open submanifold preserves torsion-freeness (`IsTorsionFree`). -/
theorem isTorsionFree_restrictCovariantDerivative
    [CompleteSpace E] [IsManifold I (minSmoothness ℝ 2) M]
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (ht : cov.IsTorsionFree) (U : Opens M) :
    (restrictCovariantDerivative cov U).IsTorsionFree := by
  rw [CovariantDerivative.isTorsionFree_iff] at ht ⊢
  intro X Y x hX hY
  apply (tangentSpaceOpenEquiv (I := I) x).injective
  rw [map_sub, tangentSpaceOpenEquiv_mlieBracket_eq U hX hY]
  have hXt := ht (mdifferentiableAt_extendOpenVectorField hX)
    (mdifferentiableAt_extendOpenVectorField hY)
  simpa only [restrictCovariantDerivative, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
    extendOpenVectorField_coe] using hXt

/-- Restriction to an open submanifold preserves vanishing torsion (`cov.torsion = 0`). -/
theorem restrictCovariantDerivative_torsion_eq_zero
    [CompleteSpace E] [FiniteDimensional ℝ E] [IsManifold I 2 M]
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (ht : cov.torsion = 0) (U : Opens M) :
    (restrictCovariantDerivative cov U).torsion = 0 := by
  let _ : IsManifold I (minSmoothness ℝ 2) M :=
    IsManifold.of_le (n := 2) (by simp [minSmoothness_of_isRCLikeNormedField])
  rw [← isTorsionFree_iff_torsion_eq_zero]
  exact isTorsionFree_restrictCovariantDerivative
    ((isTorsionFree_iff_torsion_eq_zero cov).2 ht) U

section SmoothRestriction

variable [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M]

private lemma exists_global_contMDiff_extension_of_contMDiff
    (U : Opens M) {Y : Π y : U, TangentSpace I y} (hY : CMDiff ∞ (T% Y)) (x : U) :
    ∃ Z : Π z : M, TangentSpace I z, CMDiff ∞ (T% Z) ∧
      extendOpenVectorField U Y =ᶠ[𝓝 (x : M)] Z := by
  classical
  let eU := trivializationAt E (TangentSpace I : U → Type _) x
  let eM := trivializationAt E (TangentSpace I : M → Type _) (x : M)
  have hxU : x ∈ eU.baseSet := mem_baseSet_trivializationAt E (TangentSpace I : U → Type _) x
  have hxM : (x : M) ∈ eM.baseSet :=
    mem_baseSet_trivializationAt E (TangentSpace I : M → Type _) (x : M)
  have hev_cond : ∀ᶠ y in 𝓝 x, y ∈ eU.baseSet ∧ (y : M) ∈ eM.baseSet ∧
      ∀ z : E, tangentSpaceOpenEquiv (I := I) y (eU.symmL ℝ y z) = eM.symmL ℝ (y : M) z := by
    filter_upwards [eU.open_baseSet.mem_nhds hxU,
      continuousAt_subtypeVal.eventually (eM.open_baseSet.mem_nhds hxM),
      eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq (I := I) x]
      with y hyU hyM hsymm
    exact ⟨hyU, hyM, hsymm⟩
  obtain ⟨V, hV, hVopen, hxV⟩ := mem_nhds_iff.mp hev_cond
  obtain ⟨ρ, -, hρ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.mp
    (hVopen.mem_nhds hxV)
  let f₀ : U → E := fun y ↦ (eU ⟨y, Y y⟩).2
  have hf₀ : ContMDiffOn I 𝓘(ℝ, E) ∞ f₀ eU.baseSet :=
    (eU.contMDiffOn_section_iff (IB := I) (n := ∞) (s := Y)
      eU.open_baseSet Subset.rfl).1 (hY.contMDiffOn.mono (Set.subset_univ _))
  let gU : U → E := fun y ↦ ρ y • f₀ y
  have hgU : CMDiff ∞ gU := by
    intro y
    by_cases hy : y ∈ _root_.tsupport ρ
    · have hyV : y ∈ V := hρ hy
      exact ρ.contMDiffAt.smul ((hf₀ y (hV hyV).1).contMDiffAt
        (eU.open_baseSet.mem_nhds (hV hyV).1))
    · have hev0 : gU =ᶠ[𝓝 y] 0 := by
        filter_upwards [(_root_.isClosed_tsupport ρ).isOpen_compl.mem_nhds hy] with w hw
        simp [gU, image_eq_zero_of_notMem_tsupport hw]
      exact contMDiffAt_const.congr_of_eventuallyEq hev0
  let G : M → E := fun z ↦ if hz : z ∈ U then gU ⟨z, hz⟩ else 0
  have hK_compact : IsCompact ((Subtype.val : U → M) '' _root_.tsupport ρ) :=
    ρ.hasCompactSupport.isCompact.image continuous_subtypeVal
  have hG_smooth : ContMDiff I 𝓘(ℝ, E) ∞ G := by
    intro z
    by_cases hz : z ∈ U
    · refine (contMDiffAt_subtype_iff (x := (⟨z, hz⟩ : U))).1 ?_
      have hcomp : (fun y : U ↦ G y) = gU := by funext y; simp [G, y.property]
      rw [hcomp]
      exact hgU ⟨z, hz⟩
    · have hzK : z ∉ (Subtype.val : U → M) '' _root_.tsupport ρ := by
        rintro ⟨y, -, rfl⟩
        exact hz y.property
      have hev0 : G =ᶠ[𝓝 z] 0 := by
        filter_upwards [hK_compact.isClosed.isOpen_compl.mem_nhds hzK] with w hw
        by_cases hwU : w ∈ U
        · have hwρ : (⟨w, hwU⟩ : U) ∉ _root_.tsupport ρ :=
            fun hmem ↦ hw ⟨⟨w, hwU⟩, hmem, rfl⟩
          simp [G, hwU, gU, image_eq_zero_of_notMem_tsupport hwρ]
        · simp [G, hwU]
      exact contMDiffAt_const.congr_of_eventuallyEq hev0
  let Z : Π z : M, TangentSpace I z := fun z ↦
    if z ∈ eM.baseSet then eM.symmL ℝ z (G z) else 0
  have hZ_smooth : CMDiff ∞ (T% Z) := by
    intro z
    by_cases hzM : z ∈ eM.baseSet
    · have hsec : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
          (fun w ↦ TotalSpace.mk' E w (Z w)) eM.baseSet := by
        rw [eM.contMDiffOn_section_iff (IB := I) (n := ∞) eM.open_baseSet Subset.rfl]
        refine hG_smooth.contMDiffOn.congr fun w hw ↦ ?_
        simp only [Z, hw, ↓reduceIte, eM.symmL_apply, eM.apply_mk_symm hw]
      exact hsec.contMDiffAt (eM.open_baseSet.mem_nhds hzM)
    · have hK_sub_eM : (Subtype.val : U → M) '' _root_.tsupport ρ ⊆ eM.baseSet := by
        rintro _ ⟨y, hy, rfl⟩
        exact (hV (hρ hy)).2.1
      have hzK : z ∉ (Subtype.val : U → M) '' _root_.tsupport ρ :=
        fun hmem ↦ hzM (hK_sub_eM hmem)
      have hev0 : (fun w ↦ TotalSpace.mk' E w (Z w)) =ᶠ[𝓝 z]
          fun w ↦ TotalSpace.mk' E w (0 : TangentSpace I w) := by
        filter_upwards [hK_compact.isClosed.isOpen_compl.mem_nhds hzK] with w hw
        have hwG : G w = 0 := by
          by_cases hwU : w ∈ U
          · have hwρ : (⟨w, hwU⟩ : U) ∉ _root_.tsupport ρ :=
              fun hmem ↦ hw ⟨⟨w, hwU⟩, hmem, rfl⟩
            simp [G, hwU, gU, image_eq_zero_of_notMem_tsupport hwρ]
          · simp [G, hwU]
        by_cases hwM : w ∈ eM.baseSet
        · simp only [Z, hwM, ↓reduceIte, hwG, map_zero]
        · simp only [Z, hwM, ↓reduceIte]
      exact (contMDiff_zeroSection ℝ (TangentSpace I : M → Type _) z).congr_of_eventuallyEq hev0
  refine ⟨Z, hZ_smooth, ?_⟩
  have hevU : ∀ᶠ y in 𝓝 x, tangentSpaceOpenEquiv (I := I) y (Y y) = Z (y : M) := by
    filter_upwards [ρ.eventuallyEq_one, hVopen.mem_nhds hxV] with y hρy hyV
    obtain ⟨hyU, hyM, hsymm⟩ := hV hyV
    have hYeq : eU.symmL ℝ y (f₀ y) = Y y := by
      simpa only [f₀, eU.symmL_apply hyU] using eU.symm_apply_apply_mk hyU (Y y)
    have hGy : G (y : M) = f₀ y := by simp [G, y.property, gU, hρy]
    simp only [Z, hyM, ↓reduceIte, hGy]
    rw [← hYeq, hsymm (f₀ y)]
  obtain ⟨W, hW, hWopen, hxW⟩ := mem_nhds_iff.mp hevU
  have hWopenM : IsOpen ((Subtype.val : U → M) '' W) :=
    U.isOpen.isOpenEmbedding_subtypeVal.isOpenMap W hWopen
  filter_upwards [hWopenM.mem_nhds ⟨x, hxW, rfl⟩] with z hz
  obtain ⟨y, hyW, rfl⟩ := hz
  rw [extendOpenVectorField_coe, hW hyW]

/-- Restricting a smooth covariant derivative to an open submanifold preserves smoothness
(`ContMDiffCovariantDerivative`). -/
theorem contMDiffCovariantDerivative_restrictCovariantDerivative
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞] (U : Opens M) :
    ContMDiffCovariantDerivative (restrictCovariantDerivative cov U) ∞ where
  contMDiff := {
    contMDiff := fun {Y} hY ↦ by
      rw [contMDiffOn_univ] at hY ⊢
      intro x
      obtain ⟨Z, hZ, hev⟩ := exists_global_contMDiff_extension_of_contMDiff U hY x
      have hcovZ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
          (fun z ↦ TotalSpace.mk' (E →L[ℝ] E)
            (E := fun w ↦ TangentSpace I w →L[ℝ] TangentSpace I w) z (cov Z z)) :=
        contMDiffOn_univ.mp (ContMDiffCovariantDerivative.contMDiff.contMDiff hZ.contMDiffOn)
      have hres : ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
          (fun q : ℝ × U ↦ TotalSpace.mk' (E →L[ℝ] E)
            (E := fun w : U ↦ TangentSpace I w →L[ℝ] TangentSpace I w) q.2
            (restrictOpenTangentSpaceEnd (fun p : ℝ × M ↦ cov Z p.2) U q)) :=
        contMDiff_restrictOpenTangentSpaceEnd (fun p : ℝ × M ↦ cov Z p.2) U
          (hcovZ.comp contMDiff_snd)
      have hresU : ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
          (fun y : U ↦ TotalSpace.mk' (E →L[ℝ] E)
            (E := fun w : U ↦ TangentSpace I w →L[ℝ] TangentSpace I w) y
            (restrictOpenTangentSpaceEnd (fun p : ℝ × M ↦ cov Z p.2) U (0, y))) x :=
        (hres.comp (contMDiff_const.prodMk contMDiff_id)).contMDiffAt
      refine hresU.congr_of_eventuallyEq ?_
      have hevM : ∀ᶠ z in 𝓝 (x : M), cov (extendOpenVectorField U Y) z = cov Z z := by
        obtain ⟨W, hW, hWopen, hxW⟩ := mem_nhds_iff.mp hev
        filter_upwards [hWopen.mem_nhds hxW] with z hz
        have hev_z : extendOpenVectorField U Y =ᶠ[𝓝 z] Z :=
          Filter.eventuallyEq_of_mem (hWopen.mem_nhds hz) hW
        have hZd : MDiffAt (T% Z) z := hZ.mdifferentiable (by simp) z
        exact cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
          (hZd.congr_of_eventuallyEq (hev_z.mono fun w hw ↦ congrArg (TotalSpace.mk' E w) hw))
          hZd Filter.univ_mem hev_z
      filter_upwards [continuousAt_subtypeVal.eventually hevM] with y hy
      refine congrArg (TotalSpace.mk' (E →L[ℝ] E)
        (E := fun w : U ↦ TangentSpace I w →L[ℝ] TangentSpace I w) y) ?_
      ext v
      rw [restrictOpenTangentSpaceEnd_apply, restrictCovariantDerivative_def]
      change (tangentSpaceOpenEquiv (I := I) y).symm
          (cov (extendOpenVectorField U Y) (y : M) (tangentSpaceOpenEquiv (I := I) y v)) =
        (tangentSpaceOpenEquiv (I := I) y).symm
          (cov Z (y : M) (tangentSpaceOpenEquiv (I := I) y v))
      rw [hy] }

/-- The curvature tensor of `restrictCovariantDerivative cov U` agrees with that of `cov`
under `tangentSpaceOpenEquiv`. -/
theorem restrictCovariantDerivative_curvatureTensor
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞] (U : Opens M)
    [ContMDiffCovariantDerivative (restrictCovariantDerivative cov U) ∞]
    (x : U) (u v w : TangentSpace I x) :
    tangentSpaceOpenEquiv (I := I) x
      ((restrictCovariantDerivative cov U).curvatureTensor x u v w) =
        cov.curvatureTensor (x : M) (tangentSpaceOpenEquiv (I := I) x u)
          (tangentSpaceOpenEquiv (I := I) x v) (tangentSpaceOpenEquiv (I := I) x w) := by
  let _ : IsManifold I (minSmoothness ℝ 2) M :=
    IsManifold.of_le (m := minSmoothness ℝ 2) (n := ∞) (by simp)
  let _ : IsManifold I (minSmoothness ℝ 2) U :=
    IsManifold.of_le (m := minSmoothness ℝ 2) (n := ∞) (by simp)
  obtain ⟨X, hX, hXu⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞
    (tangentSpaceOpenEquiv (I := I) x u)
  obtain ⟨Y, hY, hYv⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞
    (tangentSpaceOpenEquiv (I := I) x v)
  obtain ⟨Z, hZ, hZw⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞
    (tangentSpaceOpenEquiv (I := I) x w)
  have hinv (y : U) : (mfderiv I I (Subtype.val : U → M) y).IsInvertible :=
    ⟨tangentSpaceOpenEquiv (I := I) y, (mfderiv_subtype_val y).symm⟩
  let XU := VectorField.mpullback I I (Subtype.val : U → M) X
  let YU := VectorField.mpullback I I (Subtype.val : U → M) Y
  let ZU := VectorField.mpullback I I (Subtype.val : U → M) Z
  have hXU : CMDiff ∞ (T% XU) := hX.mpullback_vectorField contMDiff_subtypeVal hinv le_rfl
  have hYU : CMDiff ∞ (T% YU) := hY.mpullback_vectorField contMDiff_subtypeVal hinv le_rfl
  have hZU : CMDiff ∞ (T% ZU) := hZ.mpullback_vectorField contMDiff_subtypeVal hinv le_rfl
  have hpulleval (W : Π z : M, TangentSpace I z) (y : U) :
      tangentSpaceOpenEquiv (I := I) y (VectorField.mpullback I I (Subtype.val : U → M) W y) =
        W (y : M) := by
    rw [mpullback_apply, mfderiv_subtype_val, ContinuousLinearMap.inverse_equiv]
    exact (tangentSpaceOpenEquiv (I := I) y).apply_symm_apply (W (y : M))
  have hXUx : XU x = u := (tangentSpaceOpenEquiv (I := I) x).injective ((hpulleval X x).trans hXu)
  have hYUx : YU x = v := (tangentSpaceOpenEquiv (I := I) x).injective ((hpulleval Y x).trans hYv)
  have hZUx : ZU x = w := (tangentSpaceOpenEquiv (I := I) x).injective ((hpulleval Z x).trans hZw)
  have hinner (W : Π z : M, TangentSpace I z) :
      (fun y : U ↦ restrictCovariantDerivative cov U ZU y
        (VectorField.mpullback I I (Subtype.val : U → M) W y)) =
        VectorField.mpullback I I (Subtype.val : U → M) (fun z ↦ cov Z z (W z)) := by
    funext y
    apply (tangentSpaceOpenEquiv (I := I) y).injective
    rw [restrictCovariantDerivative_apply cov U (hZ.mdifferentiable (by simp) (y : M)),
      ContinuousLinearEquiv.apply_symm_apply, hpulleval, hpulleval]
  have hZY := cov.contMDiff_apply hY hZ
  have hZX := cov.contMDiff_apply hX hZ
  have hbr : mlieBracket I XU YU x =
      VectorField.mpullback I I (Subtype.val : U → M) (mlieBracket I X Y) x :=
    (mpullback_mlieBracket (hX.mdifferentiable (by simp) (x : M))
      (hY.mdifferentiable (by simp) (x : M)) contMDiff_subtypeVal.contMDiffAt
      (n := ∞) (by simp)).symm
  rw [← hXu, ← hYv, ← hZw, ← hXUx, ← hYUx, ← hZUx,
    (restrictCovariantDerivative cov U).curvatureTensor_apply x hXU hYU hZU,
    cov.curvatureTensor_apply (x : M) hX hY hZ, curvatureOperator_apply, curvatureOperator_apply,
    hinner Y, hinner X, hbr]
  have h1 := restrictCovariantDerivative_apply cov U
    (hZY.mdifferentiable (by simp) (x : M)) (XU x)
  have h2 := restrictCovariantDerivative_apply cov U
    (hZX.mdifferentiable (by simp) (x : M)) (YU x)
  have h3 := restrictCovariantDerivative_apply cov U
    (hZ.mdifferentiable (by simp) (x : M))
    (VectorField.mpullback I I (Subtype.val : U → M) (mlieBracket I X Y) x)
  rw [map_sub, map_sub, h1, h2, h3]
  simp only [ContinuousLinearEquiv.apply_symm_apply, XU, YU, hpulleval]

/-- The Ricci tensor of `restrictCovariantDerivative cov U` agrees with that of `cov` under
`tangentSpaceOpenEquiv`. -/
theorem restrictCovariantDerivative_ricciTensor
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞] (U : Opens M)
    [ContMDiffCovariantDerivative (restrictCovariantDerivative cov U) ∞]
    (x : U) (u v : TangentSpace I x) :
    (restrictCovariantDerivative cov U).ricciTensor x u v =
      cov.ricciTensor (x : M) (tangentSpaceOpenEquiv (I := I) x u)
        (tangentSpaceOpenEquiv (I := I) x v) := by
  let e : TangentSpace I x ≃ₗ[ℝ] TangentSpace I (x : M) :=
    (tangentSpaceOpenEquiv (I := I) x).toLinearEquiv
  have hconj : e.conj ((((restrictCovariantDerivative cov U).curvatureTensor x).flip u).flip v) =
      (((cov.curvatureTensor (x : M)).flip (tangentSpaceOpenEquiv (I := I) x u)).flip
        (tangentSpaceOpenEquiv (I := I) x v)) := by
    ext w
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearMap.flip_apply]
    have hcurv := restrictCovariantDerivative_curvatureTensor cov U x (e.symm w) u v
    have hew : tangentSpaceOpenEquiv (I := I) x (e.symm w) = w := e.apply_symm_apply w
    exact hcurv.trans (by rw [hew])
  rw [CovariantDerivative.ricciTensor_apply, CovariantDerivative.ricciTensor_apply, ← hconj,
    LinearMap.trace_conj']

/-- Any two smooth Levi-Civita connections of the same smooth nondegenerate metric have equal
curvature tensors. -/
theorem curvatureTensor_eq_of_isLeviCivitaConnection
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov cov' : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative cov ∞] [ContMDiffCovariantDerivative cov' ∞]
    (hcov : g.IsLeviCivitaConnection cov) (hcov' : g.IsLeviCivitaConnection cov') (x : M) :
    cov.curvatureTensor x = cov'.curvatureTensor x := by
  refine cov.curvatureTensor_congr (fun σ hσ y ↦ ?_) x
  ext v
  exact hcov.uniqueness hcov' (hσ.mdifferentiable (by simp) y) v

/-- **Naturality of curvature under local isometries of nondegenerate metrics**: if
`f : (M, g) → (N, g')` is a local isometry and `cov`, `cov'` are smooth Levi-Civita connections
of `g` and `g'`, then `df_x (R^cov(u, v)w) = R^{cov'}(df_x u, df_x v)(df_x w)`. -/
theorem curvatureTensor_eq_of_isLocalIsometry
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [T2Space N] [IsManifold J ∞ N]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {g' : ContMDiffNondegenerateMetric (I := J) (M := N)} {f : M → N}
    (hf : g.IsLocalIsometry g' f)
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    {cov' : CovariantDerivative J F (TangentSpace J : N → Type _)}
    [ContMDiffCovariantDerivative cov ∞] [ContMDiffCovariantDerivative cov' ∞]
    (hcov : g.IsLeviCivitaConnection cov) (hcov' : g'.IsLeviCivitaConnection cov')
    (x : M) (u v w : TangentSpace I x) :
    mfderiv I J f x (cov.curvatureTensor x u v w) =
      cov'.curvatureTensor (f x) (mfderiv I J f x u) (mfderiv I J f x v)
        (mfderiv I J f x w) := by
  let _ : IsManifold I (minSmoothness ℝ 2) M :=
    IsManifold.of_le (m := minSmoothness ℝ 2) (n := ∞) (by simp)
  let _ : IsManifold J (minSmoothness ℝ 2) N :=
    IsManifold.of_le (m := minSmoothness ℝ 2) (n := ∞) (by simp)
  obtain ⟨X, hX, hXu⟩ := FiberBundle.exists_contMDiff_section_eq J F ∞ (mfderiv I J f x u)
  obtain ⟨Y, hY, hYv⟩ := FiberBundle.exists_contMDiff_section_eq J F ∞ (mfderiv I J f x v)
  obtain ⟨Z, hZ, hZw⟩ := FiberBundle.exists_contMDiff_section_eq J F ∞ (mfderiv I J f x w)
  let X' := VectorField.mpullback I J f X
  let Y' := VectorField.mpullback I J f Y
  let Z' := VectorField.mpullback I J f Z
  have hX' : CMDiff ∞ (T% X') :=
    hX.mpullback_vectorField hf.contMDiff hf.isInvertible_mfderiv le_rfl
  have hY' : CMDiff ∞ (T% Y') :=
    hY.mpullback_vectorField hf.contMDiff hf.isInvertible_mfderiv le_rfl
  have hZ' : CMDiff ∞ (T% Z') :=
    hZ.mpullback_vectorField hf.contMDiff hf.isInvertible_mfderiv le_rfl
  have hX'x : X' x = u := by
    simp [X', mpullback_apply, hXu, (hf.isInvertible_mfderiv x).inverse_apply_self]
  have hY'x : Y' x = v := by
    simp [Y', mpullback_apply, hYv, (hf.isInvertible_mfderiv x).inverse_apply_self]
  have hZ'x : Z' x = w := by
    simp [Z', mpullback_apply, hZw, (hf.isInvertible_mfderiv x).inverse_apply_self]
  have hpull (W : Π y : N, TangentSpace J y) :
      (fun z : M ↦ cov Z' z (VectorField.mpullback I J f W z)) =
        VectorField.mpullback I J f (fun y ↦ cov' Z y (W y)) :=
    funext fun z ↦ hf.mpullback_apply_mpullback_of_isLeviCivitaConnection hcov hcov'
      (hZ.mdifferentiable (by simp) (f z))
  have hZY := cov'.contMDiff_apply hY hZ
  have hZX := cov'.contMDiff_apply hX hZ
  have hbr : mlieBracket I X' Y' x = VectorField.mpullback I J f (mlieBracket J X Y) x :=
    (mpullback_mlieBracket (hX.mdifferentiable (by simp) (f x))
      (hY.mdifferentiable (by simp) (f x)) hf.contMDiff.contMDiffAt (n := ∞) (by simp)).symm
  rw [← hXu, ← hYv, ← hZw, ← hX'x, ← hY'x, ← hZ'x,
    cov.curvatureTensor_apply x hX' hY' hZ', cov'.curvatureTensor_apply (f x) hX hY hZ,
    curvatureOperator_apply, curvatureOperator_apply, hpull Y, hpull X, hbr, map_sub, map_sub,
    hf.mfderiv_apply_mpullback_of_isLeviCivitaConnection hcov hcov'
      (hZY.mdifferentiable (by simp) (f x)),
    hf.mfderiv_apply_mpullback_of_isLeviCivitaConnection hcov hcov'
      (hZX.mdifferentiable (by simp) (f x)),
    hf.mfderiv_apply_mpullback_of_isLeviCivitaConnection hcov hcov'
      (hZ.mdifferentiable (by simp) (f x)),
    hf.mfderiv_apply_mpullback, hf.mfderiv_apply_mpullback, hf.mfderiv_apply_mpullback]

/-- The curvature tensor of the canonical Levi-Civita connection of `g.restrictOpenTangentSpace U`
agrees with that of `g.leviCivitaConnection` under `tangentSpaceOpenEquiv`. -/
theorem restrictOpenTangentSpace_leviCivitaConnection_curvatureTensor
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (U : Opens M)
    [ContMDiffCovariantDerivative (g.restrictOpenTangentSpace U).leviCivitaConnection ∞]
    [ContMDiffCovariantDerivative g.leviCivitaConnection ∞]
    (x : U) (u v w : TangentSpace I x) :
    tangentSpaceOpenEquiv (I := I) x
      ((g.restrictOpenTangentSpace U).leviCivitaConnection.curvatureTensor x u v w) =
        g.leviCivitaConnection.curvatureTensor (x : M) (tangentSpaceOpenEquiv (I := I) x u)
          (tangentSpaceOpenEquiv (I := I) x v) (tangentSpaceOpenEquiv (I := I) x w) := by
  have h := curvatureTensor_eq_of_isLocalIsometry (g.isLocalIsometry_subtype_val U)
    (g.restrictOpenTangentSpace U).isLeviCivitaConnection_leviCivitaConnection
    g.isLeviCivitaConnection_leviCivitaConnection x u v w
  simpa only [mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe] using h

end SmoothRestriction
end OpenRestriction

/-! ### 2. Local Conformal Flatness and Minkowski 3-Space Witnesses -/

section LocalConformalFlatness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- A smooth nondegenerate metric `g` on `M` is **locally conformally flat** if every `x : M`
lies in an open neighborhood `U` admitting a smooth scalar `φ : U → ℝ` such that the Levi-Civita
connection of `exp (2 φ) (g|_U)` has vanishing curvature tensor. -/
def IsLocallyConformallyFlat (g : ContMDiffNondegenerateMetric (I := I) (M := M)) : Prop :=
  ∀ x : M, ∃ (U : Opens M) (_ : x ∈ U) (φ : U → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ),
    let gU := (g.restrictOpenTangentSpace U).rescale (fun y ↦ Real.exp (2 * φ y))
      (Real.contDiff_exp.comp_contMDiff (contMDiff_const.mul hφ))
      (fun _ ↦ (Real.exp_pos _).ne')
    let _ : ContMDiffCovariantDerivative gU.leviCivitaConnection ∞ :=
      gU.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
    gU.leviCivitaConnection.curvatureTensor = 0

/-- Unfolding identity for `IsLocallyConformallyFlat`. -/
theorem isLocallyConformallyFlat_def (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    IsLocallyConformallyFlat g ↔
      ∀ x : M, ∃ (U : Opens M) (_ : x ∈ U) (φ : U → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ),
        let gU := (g.restrictOpenTangentSpace U).rescale (fun y ↦ Real.exp (2 * φ y))
          (Real.contDiff_exp.comp_contMDiff (contMDiff_const.mul hφ))
          (fun _ ↦ (Real.exp_pos _).ne')
        let _ : ContMDiffCovariantDerivative gU.leviCivitaConnection ∞ :=
          gU.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
        gU.leviCivitaConnection.curvatureTensor = 0 := by rfl

/-- Characterization of `IsLocallyConformallyFlat`. -/
@[simp, grind =]
theorem isLocallyConformallyFlat_iff (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    IsLocallyConformallyFlat g ↔
      ∀ x : M, ∃ (U : Opens M) (_ : x ∈ U) (φ : U → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ),
        let gU := (g.restrictOpenTangentSpace U).rescale (fun y ↦ Real.exp (2 * φ y))
          (Real.contDiff_exp.comp_contMDiff (contMDiff_const.mul hφ))
          (fun _ ↦ (Real.exp_pos _).ne')
        let _ : ContMDiffCovariantDerivative gU.leviCivitaConnection ∞ :=
          gU.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
        gU.leviCivitaConnection.curvatureTensor = 0 := by rfl

/-- Globally conformally flat metrics are locally conformally flat. -/
theorem isLocallyConformallyFlat_of_global_conformal_flat
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (hflat :
      let g' := g.rescale (fun y ↦ Real.exp (2 * φ y))
        (Real.contDiff_exp.comp_contMDiff (contMDiff_const.mul hφ))
        (fun _ ↦ (Real.exp_pos _).ne')
      let _ : ContMDiffCovariantDerivative g'.leviCivitaConnection ∞ :=
        g'.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
      g'.leviCivitaConnection.curvatureTensor = 0) :
    IsLocallyConformallyFlat g := by
  intro x
  let g' := g.rescale (fun y ↦ Real.exp (2 * φ y))
    (Real.contDiff_exp.comp_contMDiff (contMDiff_const.mul hφ))
    (fun _ ↦ (Real.exp_pos _).ne')
  let _ : ContMDiffCovariantDerivative g'.leviCivitaConnection ∞ :=
    g'.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
  dsimp only at hflat
  let φU : (⊤ : Opens M) → ℝ := φ ∘ (Subtype.val : (⊤ : Opens M) → M)
  have hφU : ContMDiff I 𝓘(ℝ) ∞ φU := hφ.comp contMDiff_subtypeVal
  refine ⟨⊤, trivial, φU, hφU, ?_⟩
  let gU := (g.restrictOpenTangentSpace (⊤ : Opens M)).rescale
    (fun y : (⊤ : Opens M) ↦ Real.exp (2 * φU y))
    (Real.contDiff_exp.comp_contMDiff (contMDiff_const.mul hφU))
    (fun _ ↦ (Real.exp_pos _).ne')
  let _ : ContMDiffCovariantDerivative gU.leviCivitaConnection ∞ :=
    gU.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
  have hiso : gU.IsLocalIsometry g' (Subtype.val : (⊤ : Opens M) → M) := {
    contMDiff := contMDiff_subtypeVal
    isInvertible_mfderiv := fun y ↦
      ⟨tangentSpaceOpenEquiv (I := I) y, (mfderiv_subtype_val y).symm⟩
    apply_mfderiv := fun y v w ↦ by
      dsimp only [gU, g', φU, Function.comp_apply]
      rw [ContMDiffNondegenerateMetric.rescale_apply,
        ContMDiffNondegenerateMetric.rescale_apply,
        ContMDiffNondegenerateMetric.restrictOpenTangentSpace_apply,
        mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe] }
  funext y
  ext u v w
  apply (tangentSpaceOpenEquiv (I := I) y).injective
  have hcurv := curvatureTensor_eq_of_isLocalIsometry hiso
    gU.isLeviCivitaConnection_leviCivitaConnection g'.isLeviCivitaConnection_leviCivitaConnection
    y u v w
  simp only [mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe] at hcurv
  change tangentSpaceOpenEquiv (I := I) y (gU.leviCivitaConnection.curvatureTensor y u v w) = _
  rw [hcurv, hflat]
  simp only [Pi.zero_apply, LinearMap.zero_apply, map_zero]

/-- Flat metrics (`g.leviCivitaConnection.curvatureTensor = 0`) are locally conformally flat. -/
theorem isLocallyConformallyFlat_of_curvatureTensor_eq_zero
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (hflat :
      let _ : ContMDiffCovariantDerivative g.leviCivitaConnection ∞ :=
        g.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
      g.leviCivitaConnection.curvatureTensor = 0) :
    IsLocallyConformallyFlat g := by
  let _ : ContMDiffCovariantDerivative g.leviCivitaConnection ∞ :=
    g.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
  dsimp only at hflat
  refine isLocallyConformallyFlat_of_global_conformal_flat g (φ := fun _ ↦ 0) contMDiff_const ?_
  let g' := g.rescale (fun _ ↦ Real.exp (2 * 0))
    (Real.contDiff_exp.comp_contMDiff (contMDiff_const.mul contMDiff_const))
    (fun _ ↦ (Real.exp_pos _).ne')
  let _ : ContMDiffCovariantDerivative g'.leviCivitaConnection ∞ :=
    g'.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
  have hg' : g' = g := by ext y v w; simp [g']
  have hlc : g'.IsLeviCivitaConnection g.leviCivitaConnection :=
    hg' ▸ g.isLeviCivitaConnection_leviCivitaConnection
  funext y
  change g'.leviCivitaConnection.curvatureTensor y = 0
  rw [curvatureTensor_eq_of_isLeviCivitaConnection
    g'.isLeviCivitaConnection_leviCivitaConnection hlc y, hflat]
  rfl

/-- **Conformal invariance of local conformal flatness** (forward direction, including
sign-changing / negative nowhere-vanishing smooth conformal factors `f`). -/
theorem IsLocallyConformallyFlat.rescale
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (hg : IsLocallyConformallyFlat g) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf₀ : ∀ x, f x ≠ 0) :
    IsLocallyConformallyFlat (g.rescale f hf hf₀) := by
  intro x
  obtain ⟨U, hxU, φ, hφ, hUflat⟩ := hg x
  let gU := (g.restrictOpenTangentSpace U).rescale (fun y ↦ Real.exp (2 * φ y))
    (Real.contDiff_exp.comp_contMDiff (contMDiff_const.mul hφ))
    (fun _ ↦ (Real.exp_pos _).ne')
  let _ : ContMDiffCovariantDerivative gU.leviCivitaConnection ∞ :=
    gU.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
  have hWopen : IsOpen {z : M | 0 < f x * f z} :=
    isOpen_Ioi.preimage (continuous_const.mul hf.continuous)
  let V : Opens M := U ⊓ ⟨{z : M | 0 < f x * f z}, hWopen⟩
  have hxV : x ∈ V := ⟨hxU, mul_self_pos.mpr (hf₀ x)⟩
  have hdiv_pos (y : V) : 0 < f (y : M) / f x := by
    have hprod : 0 < f x * f (y : M) := y.property.2
    have hsq : 0 < f x * f x := mul_self_pos.mpr (hf₀ x)
    have heq : f (y : M) / f x = (f x * f (y : M)) / (f x * f x) := by field_simp [hf₀ x]
    rw [heq]
    exact div_pos hprod hsq
  let ψ : V → ℝ := fun y ↦ φ (Opens.inclusion (inf_le_left : V ≤ U) y) -
    (2 : ℝ)⁻¹ * Real.log (f (y : M) / f x)
  have hdiv_sm : ContMDiff I 𝓘(ℝ) ∞ (fun y : V ↦ f (y : M) / f x) :=
    ((hf.comp contMDiff_subtypeVal).mul contMDiff_const).congr fun y ↦ (div_eq_mul_inv _ _).symm
  have hψ : ContMDiff I 𝓘(ℝ) ∞ ψ :=
    (hφ.comp (contMDiff_inclusion (inf_le_left : V ≤ U))).sub
      (contMDiff_const.mul (hdiv_sm.log fun y ↦ (hdiv_pos y).ne'))
  refine ⟨V, hxV, ψ, hψ, ?_⟩
  let gV := ((g.rescale f hf hf₀).restrictOpenTangentSpace V).rescale
    (fun y ↦ Real.exp (2 * ψ y))
    (Real.contDiff_exp.comp_contMDiff (contMDiff_const.mul hψ))
    (fun _ ↦ (Real.exp_pos _).ne')
  let _ : ContMDiffCovariantDerivative gV.leviCivitaConnection ∞ :=
    gV.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
  let gU' := gU.rescale (fun _ ↦ f x) contMDiff_const (fun _ ↦ hf₀ x)
  let _ : ContMDiffCovariantDerivative gU'.leviCivitaConnection ∞ :=
    gU'.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
  let ι : V → U := Opens.inclusion (inf_le_left : V ≤ U)
  have hiso : gV.IsLocalIsometry gU' ι := {
    contMDiff := contMDiff_inclusion inf_le_left
    isInvertible_mfderiv := fun y ↦ by
      let e : TangentSpace I y ≃L[ℝ] TangentSpace I (ι y) :=
        (tangentSpaceOpenEquiv (I := I) y).trans (tangentSpaceOpenEquiv (I := I) (ι y)).symm
      refine ⟨e, ?_⟩
      ext v
      apply (tangentSpaceOpenEquiv (I := I) (ι y)).injective
      change tangentSpaceOpenEquiv (I := I) (ι y) (e v) =
        tangentSpaceOpenEquiv (I := I) (ι y)
          (mfderiv I I (Opens.inclusion (inf_le_left : V ≤ U)) y v)
      have hev : tangentSpaceOpenEquiv (I := I) (ι y) (e v) =
          tangentSpaceOpenEquiv (I := I) y v := by
        dsimp only [e, ContinuousLinearEquiv.trans_apply]
        exact (tangentSpaceOpenEquiv (I := I) (ι y)).apply_symm_apply _
      have hincl : tangentSpaceOpenEquiv (I := I) (ι y)
            (mfderiv I I (Opens.inclusion (inf_le_left : V ≤ U)) y v) =
          tangentSpaceOpenEquiv (I := I) y v :=
        tangentSpaceOpenEquiv_mfderiv_inclusion_apply (I := I) (inf_le_left : V ≤ U) y v
      exact hev.trans hincl.symm
    apply_mfderiv := fun y v w ↦ by
      have hexp : Real.exp (2 * ψ y) * f (y : M) = f x * Real.exp (2 * φ (ι y)) := by
        have hmul : 2 * ψ y = 2 * φ (ι y) - Real.log (f (y : M) / f x) := by
          dsimp only [ψ, ι]; ring
        rw [hmul, Real.exp_sub, Real.exp_log (hdiv_pos y)]
        field_simp [hf₀ x, hf₀ (y : M)]
      have hm (u : TangentSpace I y) : mfderiv I I ι y u =
          (tangentSpaceOpenEquiv (I := I) (ι y)).symm (tangentSpaceOpenEquiv (I := I) y u) := by
        apply (tangentSpaceOpenEquiv (I := I) (ι y)).injective
        rw [(tangentSpaceOpenEquiv (I := I) (ι y)).apply_symm_apply]
        exact tangentSpaceOpenEquiv_mfderiv_inclusion_apply (I := I) (inf_le_left : V ≤ U) y u
      dsimp only [gU', gU, gV]
      simp only [ContMDiffNondegenerateMetric.rescale_apply,
        ContMDiffNondegenerateMetric.restrictOpenTangentSpace_apply,
        hm v, hm w, ContinuousLinearEquiv.apply_symm_apply]
      change f x * (Real.exp (2 * φ (ι y)) *
          g ((ι y : U) : M) (tangentSpaceOpenEquiv (I := I) y v)
            (tangentSpaceOpenEquiv (I := I) y w)) =
        Real.exp (2 * ψ y) * (f (y : M) *
          g (y : M) (tangentSpaceOpenEquiv (I := I) y v) (tangentSpaceOpenEquiv (I := I) y w))
      rw [← mul_assoc, ← mul_assoc, hexp] }
  have hlcU' : gU'.IsLeviCivitaConnection gU.leviCivitaConnection := by
    have h0 : gU.rescaleConnectionTensor (fun _ : U ↦ f x) = 0 := by
      funext y; ext a b
      simp [ContMDiffNondegenerateMetric.rescaleConnectionTensor_apply, mvfderiv_const]
    have hr := gU.isLeviCivitaConnection_leviCivitaConnection.rescale
      (f := fun _ : U ↦ f x) contMDiff_const (fun _ ↦ hf₀ x)
    rw [h0] at hr
    refine ⟨?_, ?_⟩
    · rw [ContMDiffNondegenerateMetric.isMetricCompatible_def]
      intro z Y Z hY hZ v
      simpa only [addOneForm_apply, Pi.zero_apply, zero_apply, add_zero] using
        hr.isMetricCompatible.mvfderiv_eq hY hZ v
    · simpa [addOneForm] using hr.torsion
  have hcurvU' : gU'.leviCivitaConnection.curvatureTensor = 0 := by
    funext z
    rw [curvatureTensor_eq_of_isLeviCivitaConnection
      gU'.isLeviCivitaConnection_leviCivitaConnection hlcU' z]
    exact congrFun hUflat z
  funext y
  ext a b c
  have hnat := curvatureTensor_eq_of_isLocalIsometry hiso
    gV.isLeviCivitaConnection_leviCivitaConnection
    gU'.isLeviCivitaConnection_leviCivitaConnection y a b c
  rw [hcurvU'] at hnat
  simp only [Pi.zero_apply, LinearMap.zero_apply] at hnat
  exact (hiso.isInvertible_mfderiv y).injective (hnat.trans (map_zero _).symm)

/-- A conformal rescaling `f g` is locally conformally flat if and only if `g` is locally
conformally flat. -/
theorem isLocallyConformallyFlat_rescale_iff
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf₀ : ∀ x, f x ≠ 0) :
    IsLocallyConformallyFlat (g.rescale f hf hf₀) ↔ IsLocallyConformallyFlat g := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.rescale hf hf₀⟩
  simpa only [ContMDiffNondegenerateMetric.rescale_symm] using
    h.rescale (hf.inv₀ hf₀) (fun x ↦ inv_ne_zero (hf₀ x))

end LocalConformalFlatness

section MinkowskiWitnesses

/-- The canonical Levi-Civita connection of `minkowskiMetric3` has vanishing curvature tensor. -/
theorem curvatureTensor_minkowskiMetric3_leviCivitaConnection :
    let _ : ContMDiffCovariantDerivative minkowskiMetric3.leviCivitaConnection ∞ :=
      minkowskiMetric3.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative
        le_rfl
    minkowskiMetric3.leviCivitaConnection.curvatureTensor = 0 := by
  let _ : ContMDiffCovariantDerivative minkowskiMetric3.leviCivitaConnection ∞ :=
    minkowskiMetric3.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
  funext x
  rw [curvatureTensor_eq_of_isLeviCivitaConnection
    minkowskiMetric3.isLeviCivitaConnection_leviCivitaConnection
    isLeviCivitaConnection_minkowskiMetric3_flat x]
  exact curvatureTensor_leviCivitaConnection_model_space x

/-- Minkowski 3-space is locally conformally flat. -/
theorem isLocallyConformallyFlat_minkowskiMetric3 :
    IsLocallyConformallyFlat minkowskiMetric3 :=
  isLocallyConformallyFlat_of_curvatureTensor_eq_zero minkowskiMetric3
    curvatureTensor_minkowskiMetric3_leviCivitaConnection

/-- Every conformal rescaling of `minkowskiMetric3` by a nowhere-vanishing smooth scalar `f`
(including sign-indefinite negative factors) is locally conformally flat. -/
theorem isLocallyConformallyFlat_minkowskiMetric3_rescale
    {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ) ∞ f) (hf₀ : ∀ x, f x ≠ 0) :
    IsLocallyConformallyFlat (minkowskiMetric3.rescale f hf hf₀) :=
  (isLocallyConformallyFlat_rescale_iff minkowskiMetric3 hf hf₀).2
    isLocallyConformallyFlat_minkowskiMetric3

end MinkowskiWitnesses

end PseudoRiemannian
