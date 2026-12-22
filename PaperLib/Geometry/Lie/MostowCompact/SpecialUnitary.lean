/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Lie.Unitary
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Geometry.Lie.ContinuousFunctor
public import TauCeti.Geometry.Lie.Subgroup.Differential
public import TauCeti.Geometry.Lie.Subgroup.SpecialUnitary
public import TauCeti.Geometry.Manifold.Algebra.LieGroup

import PaperLib.Algebra.Lie.UnitarySimple
import PaperLib.Geometry.Manifold.LinearChartTransport
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Geometry.Lie.Subgroup.Center
import TauCeti.RepresentationTheory.SU2.TorusConjugacy
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic

/-!
# Lie Bridge for Special Unitary Matrix Groups and `SU(2)` Witness

This module builds the Lie-group and Lie-algebra bridge between Mathlib's
`Matrix.specialUnitaryGroup` (equipped with its canonical default entrywise `Pi.topologicalSpace`)
and TauCeti's closed subgroup `TauCeti.GLSpecialUnitary`, identifying the intrinsic Lie algebra of
`Matrix.specialUnitaryGroup N ℂ` with `LieAlgebra.Unitary.su N`, along with the positive `SU(2)`
witness for Mostow's closedness theorem.

All manifold charts are modeled on the canonical Euclidean space
`EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N)))`.

## Main declarations

* `Matrix.SpecialUnitaryGroup.instChartedSpaceGLSpecialUnitary`,
  `Matrix.SpecialUnitaryGroup.instLieGroupGLSpecialUnitary`: scoped Lie-group instances on
  `TauCeti.GLSpecialUnitary N ℂ` under Mathlib's default entrywise topology, modeled on
  `EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N)))`.
* `Matrix.SpecialUnitaryGroup.specialUnitaryGroupMulEquivGL`,
  `Matrix.SpecialUnitaryGroup.instChartedSpaceSpecialUnitaryGroup`,
  `Matrix.SpecialUnitaryGroup.instLieGroupSpecialUnitaryGroup`: topological-group isomorphism
  `Matrix.specialUnitaryGroup N ℂ ≃ₜ* TauCeti.GLSpecialUnitary N ℂ` and scoped pulled-back
  Lie group under default `Pi.topologicalSpace`.
* `Matrix.SpecialUnitaryGroup.suGroupLieEquivGL`,
  `Matrix.SpecialUnitaryGroup.suEquivLeftInvariantDerivation`: Lie-algebra isomorphisms identifying
  `LieAlgebra.Unitary.su N` with the intrinsic Lie algebra of `Matrix.specialUnitaryGroup N ℂ`,
  together with exponential and adjoint compatibility
  (`Matrix.SpecialUnitaryGroup.coe_lieExp_suEquivLeftInvariantDerivation`,
  `Matrix.SpecialUnitaryGroup.Ad_suEquivLeftInvariantDerivation`).
* `Matrix.SpecialUnitaryGroup.units_conj_mem_su`,
  `Matrix.SpecialUnitaryGroup.specialUnitaryGroup_conj_mem_su`: conjugation invariance of
  `LieAlgebra.Unitary.su N`.
* `Matrix.SpecialUnitaryGroup.connectedSpace_glSpecialUnitary_fin_two`,
  `Matrix.SpecialUnitaryGroup.glSpecialUnitary_fin_two_witness`: connectedness, closedness,
  finite center, and infinitude of `TauCeti.GLSpecialUnitary (Fin 2) ℂ`.

## References

* Lorenzo Mattioli, Adam Sawicki, *On the universality and membership problems for quantum
  gates*, arXiv:2110.04210 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set Topology Manifold
open scoped ContDiff Manifold Matrix

namespace Matrix.SpecialUnitaryGroup

open TauCeti TauCeti.Lie

section SpecialUnitaryBridge

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold
attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Internal `linftyOp` Bridge onto Canonical `EuclideanSpace` -/

private noncomputable def expPi {N : Type*} [Fintype N] [DecidableEq N]
    (X : Matrix N N ℂ) : Matrix N N ℂ :=
  NormedSpace.exp X

@[ext]
private structure GLLinfty (N : Type*) [Fintype N] [DecidableEq N] where
  val : (TauCeti.GLSpecialUnitary N ℂ : Subgroup (Matrix N N ℂ)ˣ)

private instance instGroupGLLinfty (N : Type*) [Fintype N] [DecidableEq N] :
    Group (GLLinfty N) where
  mul a b := ⟨a.val * b.val⟩
  one := ⟨1⟩
  inv a := ⟨a.val⁻¹⟩
  mul_assoc a b c := GLLinfty.ext (mul_assoc _ _ _)
  one_mul a := GLLinfty.ext (one_mul _)
  mul_one a := GLLinfty.ext (mul_one _)
  inv_mul_cancel a := GLLinfty.ext (inv_mul_cancel _)

section InternalLinfty

open PaperLib.Geometry.Manifold
open scoped Matrix.Norms.Operator

private noncomputable def expLinfty {N : Type*} [Fintype N] [DecidableEq N]
    (X : Matrix N N ℂ) : Matrix N N ℂ :=
  let _ : TopologicalSpace (Matrix N N ℂ) := Matrix.linftyOpTopologicalSpace N N ℂ
  NormedSpace.exp X

private lemma expLinfty_eq_expPi {N : Type*} [Fintype N] [DecidableEq N]
    (X : Matrix N N ℂ) : expLinfty X = expPi X := by
  dsimp [expLinfty, expPi]
  have h : Matrix.linftyOpTopologicalSpace N N ℂ = Pi.topologicalSpace :=
    Matrix.linftyOpTopologicalSpace_eq N N ℂ
  congr!

private lemma lieGroup_chartedSpaceComp
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (G : Type*) [TopologicalSpace G] [c₁ : ChartedSpace E₁ G] [Group G]
    [LieGroup 𝓘(ℝ, E₁) ∞ G] (L : E₁ ≃L[ℝ] E₂) :
    let _ := chartedSpaceComp L G
    LieGroup 𝓘(ℝ, E₂) ∞ G := by
  let _ := chartedSpaceComp L G
  let _ := isManifold_chartedSpaceComp L G (n := ∞)
  let Φ : Diffeomorph 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) G G ∞ :=
    { toFun := id
      invFun := id
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      contMDiff_toFun := contMDiff_id_chartedSpaceComp L _
      contMDiff_invFun := contMDiff_id_chartedSpaceComp_symm L _ }
  exact Φ.isLocalDiffeomorph.lieGroup (MonoidHom.id _) Function.surjective_id

private def contMDiffMonoidMorphism_lieEquiv_chartedSpaceComp
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    (G : Type*) [TopologicalSpace G] [c₁ : ChartedSpace E₁ G] [Group G]
    [LieGroup 𝓘(ℝ, E₁) ∞ G] (L : E₁ ≃L[ℝ] E₂) :
    let _ := chartedSpaceComp L G
    let _ := lieGroup_chartedSpaceComp G L
    LeftInvariantDerivation 𝓘(ℝ, E₁) G ≃ₗ⁅ℝ⁆ LeftInvariantDerivation 𝓘(ℝ, E₂) G := by
  let _ := chartedSpaceComp L G
  let _ := lieGroup_chartedSpaceComp G L
  let φ_smooth : ContMDiffMonoidMorphism 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) ∞ G G :=
    { toMonoidHom := MonoidHom.id _
      contMDiff_toFun := contMDiff_id_chartedSpaceComp L _ }
  let Φ_diff : Diffeomorph 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) G G ∞ :=
    { toFun := id
      invFun := id
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      contMDiff_toFun := contMDiff_id_chartedSpaceComp L _
      contMDiff_invFun := contMDiff_id_chartedSpaceComp_symm L _ }
  have h_eq : (Φ_diff : G → G) = φ_smooth := rfl
  exact TauCeti.Lie.lieEquivOfIsLocalDiffeomorphAt φ_smooth (h_eq ▸ Φ_diff.isLocalDiffeomorph 1)

private lemma coe_lieExp_chartedSpaceComp
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    (G : Type*) [TopologicalSpace G] [c₁ : ChartedSpace E₁ G] [Group G]
    [T2Space G] [LieGroup 𝓘(ℝ, E₁) ∞ G] (L : E₁ ≃L[ℝ] E₂)
    (Z : LeftInvariantDerivation 𝓘(ℝ, E₁) G) :
    let _ := chartedSpaceComp L G
    let _ := lieGroup_chartedSpaceComp G L
    lieExp (I := 𝓘(ℝ, E₂)) (contMDiffMonoidMorphism_lieEquiv_chartedSpaceComp G L Z) =
      lieExp (I := 𝓘(ℝ, E₁)) Z := by
  let _ := chartedSpaceComp L G
  let _ := lieGroup_chartedSpaceComp G L
  let φ_smooth : ContMDiffMonoidMorphism 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) ∞ G G :=
    { toMonoidHom := MonoidHom.id _
      contMDiff_toFun := contMDiff_id_chartedSpaceComp L _ }
  have hZ : contMDiffMonoidMorphism_lieEquiv_chartedSpaceComp G L Z = lieMap φ_smooth Z :=
    lieEquivOfIsLocalDiffeomorphAt_apply _ _ Z
  rw [hZ]
  exact (map_lieExp φ_smooth Z).symm

section

attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar

variable (N : Type*) [Fintype N] [DecidableEq N]

private instance instTopologicalSpaceGLLinfty : TopologicalSpace (GLLinfty N) :=
  TopologicalSpace.induced GLLinfty.val inferInstance

private instance instT2SpaceGLLinfty : T2Space (GLLinfty N) :=
  IsEmbedding.t2Space ⟨⟨rfl⟩, fun _ _ h ↦ GLLinfty.ext h⟩

private lemma glLinfty_top_eq_induced_pi :
    instTopologicalSpaceGLLinfty N =
      TopologicalSpace.induced GLLinfty.val
        (@instTopologicalSpaceSubtype (Matrix N N ℂ)ˣ
          (fun x ↦ x ∈ TauCeti.GLSpecialUnitary N ℂ)
          (@Units.instTopologicalSpaceUnits (Matrix N N ℂ) Pi.topologicalSpace _)) := by
  have h : Matrix.linftyOpTopologicalSpace N N ℂ = Pi.topologicalSpace :=
    Matrix.linftyOpTopologicalSpace_eq N N ℂ
  change TopologicalSpace.induced GLLinfty.val
    (@instTopologicalSpaceSubtype (Matrix N N ℂ)ˣ
      (fun x ↦ x ∈ TauCeti.GLSpecialUnitary N ℂ)
      (@Units.instTopologicalSpaceUnits (Matrix N N ℂ)
        (Matrix.linftyOpTopologicalSpace N N ℂ) _)) = _
  rw [h]

private def glLinftyToGL :
    GLLinfty N ≃ₜ* (TauCeti.GLSpecialUnitary N ℂ : Subgroup (Matrix N N ℂ)ˣ) where
  toFun := GLLinfty.val
  invFun := GLLinfty.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

private def glEmbeddedData :
    EmbeddedLieSubgroupData 𝓘(ℝ, Matrix N N ℂ)
      (TauCeti.GLSpecialUnitary N ℂ : Subgroup (Matrix N N ℂ)ˣ)
      ((lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix N N ℂ))
        (TauCeti.GLSpecialUnitary N ℂ : Subgroup (Matrix N N ℂ)ˣ)).toSubmodule) :=
  EmbeddedLieSubgroupData.ofIsClosed (I := 𝓘(ℝ, Matrix N N ℂ))
    (TauCeti.isClosed_GLSpecialUnitary N ℂ)

private def suEquivLieSubalgebraLinfty :
    LieAlgebra.Unitary.su N ≃ₗ⁅ℝ⁆
      lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix N N ℂ))
        (TauCeti.GLSpecialUnitary N ℂ : Subgroup (Matrix N N ℂ)ˣ) where
  toFun X :=
    ⟨(unitsLieAlgebraLieEquiv (R := Matrix N N ℂ)).symm (X : Matrix N N ℂ),
      (unitsLieAlgebraLieEquiv_symm_mem_GLSpecialUnitary_lieSubalgebra_iff
        (X : Matrix N N ℂ)).mpr (LieAlgebra.Unitary.mem_su.mp X.property)⟩
  invFun Y := ⟨unitsLieAlgebraLieEquiv (R := Matrix N N ℂ)
    (Y : LeftInvariantDerivation _ _), by
    have hY := Y.property
    rw [← (unitsLieAlgebraLieEquiv (R := Matrix N N ℂ)).symm_apply_apply Y.val,
      unitsLieAlgebraLieEquiv_symm_mem_GLSpecialUnitary_lieSubalgebra_iff] at hY
    exact LieAlgebra.Unitary.mem_su.mpr hY⟩
  map_add' _ _ := Subtype.ext (by simp)
  map_smul' _ _ := Subtype.ext (by simp)
  map_lie' {X Y} := Subtype.ext (by
    change (unitsLieAlgebraLieEquiv (R := Matrix N N ℂ)).symm ⁅(X : Matrix N N ℂ), Y.val⁆ =
      ⁅(unitsLieAlgebraLieEquiv (R := Matrix N N ℂ)).symm X.val,
        (unitsLieAlgebraLieEquiv (R := Matrix N N ℂ)).symm Y.val⁆
    exact (unitsLieAlgebraLieEquiv (R := Matrix N N ℂ)).symm.map_lie _ _)
  left_inv X := Subtype.ext (LieEquiv.apply_symm_apply _ _)
  right_inv Y := Subtype.ext (LieEquiv.symm_apply_apply _ _)

private def suToEuclideanCLE :
    (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix N N ℂ))
      (TauCeti.GLSpecialUnitary N ℂ : Subgroup (Matrix N N ℂ)ˣ)).toSubmodule ≃L[ℝ]
      EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N))) :=
  let _ : FiniteDimensional ℝ
      (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix N N ℂ))
        (TauCeti.GLSpecialUnitary N ℂ : Subgroup (Matrix N N ℂ)ˣ)).toSubmodule :=
    finiteDimensional_lieSubalgebraOfSubgroup _
  let L₁ : (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix N N ℂ))
        (TauCeti.GLSpecialUnitary N ℂ : Subgroup (Matrix N N ℂ)ˣ)).toSubmodule ≃ₗ[ℝ]
        LieAlgebra.Unitary.su N :=
    (suEquivLieSubalgebraLinfty N).symm.toLinearEquiv
  let L₂ : LieAlgebra.Unitary.su N ≃ₗ[ℝ]
      EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N))) :=
    (Module.finBasis ℝ (LieAlgebra.Unitary.su N)).equivFun.trans
      (WithLp.linearEquiv 2 ℝ _).symm
  (L₁.trans L₂).toContinuousLinearEquiv

@[instance_reducible]
private instance instChartedSpaceGLLinfty :
    ChartedSpace (EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N))))
      (GLLinfty N) :=
  let d := glEmbeddedData N
  let _ := d.chartedSpace
  let _ := chartedSpaceComp (suToEuclideanCLE N)
    (TauCeti.GLSpecialUnitary N ℂ : Subgroup (Matrix N N ℂ)ˣ)
  (glLinftyToGL N).toHomeomorph.pullbackChartedSpace

private instance instLieGroupGLLinfty :
    LieGroup 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N)))) ∞
      (GLLinfty N) :=
  let d := glEmbeddedData N
  let _ := d.chartedSpace
  let _ := d.lieGroup
  let _ := chartedSpaceComp (suToEuclideanCLE N)
    (TauCeti.GLSpecialUnitary N ℂ : Subgroup (Matrix N N ℂ)ˣ)
  let _ := lieGroup_chartedSpaceComp
    (TauCeti.GLSpecialUnitary N ℂ : Subgroup (Matrix N N ℂ)ˣ) (suToEuclideanCLE N)
  (glLinftyToGL N).lieGroup_pullbackChartedSpace
    (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N))))) (n := ∞)

private def suEquivGLLinftyDerivation :
    LieAlgebra.Unitary.su N ≃ₗ⁅ℝ⁆
      LeftInvariantDerivation
        𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N))))
        (GLLinfty N) :=
  let E := EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N)))
  let d := glEmbeddedData N
  let _ := d.chartedSpace
  let _ := d.lieGroup
  let _ := chartedSpaceComp (suToEuclideanCLE N)
    (TauCeti.GLSpecialUnitary N ℂ : Subgroup (Matrix N N ℂ)ˣ)
  let _ := lieGroup_chartedSpaceComp
    (TauCeti.GLSpecialUnitary N ℂ : Subgroup (Matrix N N ℂ)ˣ) (suToEuclideanCLE N)
  let _ : FiniteDimensional ℝ
      (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix N N ℂ))
        (TauCeti.GLSpecialUnitary N ℂ : Subgroup (Matrix N N ℂ)ˣ)).toSubmodule :=
    finiteDimensional_lieSubalgebraOfSubgroup _
  let eComp := contMDiffMonoidMorphism_lieEquiv_chartedSpaceComp
    (TauCeti.GLSpecialUnitary N ℂ : Subgroup (Matrix N N ℂ)ˣ) (suToEuclideanCLE N)
  let φ_cont := ContinuousMonoidHom.ofClass (glLinftyToGL N)
  let φ_smooth := φ_cont.toContMDiffMonoidMorphism 𝓘(ℝ, E) 𝓘(ℝ, E)
  let Φ_diff := (glLinftyToGL N).toHomeomorph.pullbackDiffeomorph 𝓘(ℝ, E) ∞
  have h_eq : (Φ_diff : _ → _) = φ_smooth := funext fun x ↦ by
    rw [Homeomorph.coe_pullbackDiffeomorph, ContinuousMonoidHom.coe_toContMDiffMonoidMorphism]
    rfl
  let eLinfty : LeftInvariantDerivation 𝓘(ℝ, E) (GLLinfty N) ≃ₗ⁅ℝ⁆
      LeftInvariantDerivation 𝓘(ℝ, E)
        (TauCeti.GLSpecialUnitary N ℂ : Subgroup (Matrix N N ℂ)ˣ) :=
    TauCeti.Lie.lieEquivOfIsLocalDiffeomorphAt φ_smooth (h_eq ▸ Φ_diff.isLocalDiffeomorph 1)
  (suEquivLieSubalgebraLinfty N).trans
    (d.lieEquivLieSubalgebraOfSubgroup.symm.trans (eComp.trans eLinfty.symm))

private lemma coe_lieExp_suEquivLieSubalgebraLinfty (X : LieAlgebra.Unitary.su N) :
    ((lieExp ((suEquivLieSubalgebraLinfty N X :
      lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix N N ℂ))
        (TauCeti.GLSpecialUnitary N ℂ : Subgroup (Matrix N N ℂ)ˣ)) :
      LeftInvariantDerivation 𝓘(ℝ, Matrix N N ℂ) (Matrix N N ℂ)ˣ) :
      (Matrix N N ℂ)ˣ) : Matrix N N ℂ) =
      expLinfty (X : Matrix N N ℂ) := by
  let _ : NormedAlgebra ℚ (Matrix N N ℂ) := @TauCeti.normedAlgebraRatOfReal (Matrix N N ℂ) _ _
  have hx : ((suEquivLieSubalgebraLinfty N X :
      lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix N N ℂ))
        (TauCeti.GLSpecialUnitary N ℂ : Subgroup (Matrix N N ℂ)ˣ)) :
      LeftInvariantDerivation 𝓘(ℝ, Matrix N N ℂ) (Matrix N N ℂ)ˣ) =
      (unitsLieAlgebraLieEquiv (R := Matrix N N ℂ)).symm (X : Matrix N N ℂ) := rfl
  rw [hx, unitsLieAlgebraLieEquiv_symm_apply, lieExp_eq_expUnit, TauCeti.expUnit_coe,
    LinearEquiv.apply_symm_apply]
  rfl

private lemma coe_lieExp_suEquivGLLinftyDerivation (X : LieAlgebra.Unitary.su N) :
    ((((lieExp
        (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N)))))
        (suEquivGLLinftyDerivation N X) : GLLinfty N).val :
        (TauCeti.GLSpecialUnitary N ℂ : Subgroup (Matrix N N ℂ)ˣ)) :
        (Matrix N N ℂ)ˣ) : Matrix N N ℂ) =
      expLinfty (X : Matrix N N ℂ) := by
  let E := EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N)))
  let M₁ := (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix N N ℂ))
    (TauCeti.GLSpecialUnitary N ℂ : Subgroup (Matrix N N ℂ)ˣ)).toSubmodule
  let d := glEmbeddedData N
  let _ := d.chartedSpace
  let _ := d.lieGroup
  let _ := chartedSpaceComp (suToEuclideanCLE N)
    (TauCeti.GLSpecialUnitary N ℂ : Subgroup (Matrix N N ℂ)ˣ)
  let _ := lieGroup_chartedSpaceComp
    (TauCeti.GLSpecialUnitary N ℂ : Subgroup (Matrix N N ℂ)ˣ) (suToEuclideanCLE N)
  let _ : FiniteDimensional ℝ M₁ := finiteDimensional_lieSubalgebraOfSubgroup _
  let eComp := contMDiffMonoidMorphism_lieEquiv_chartedSpaceComp
    (TauCeti.GLSpecialUnitary N ℂ : Subgroup (Matrix N N ℂ)ˣ) (suToEuclideanCLE N)
  let φ_cont := ContinuousMonoidHom.ofClass (glLinftyToGL N)
  let φ_smooth := φ_cont.toContMDiffMonoidMorphism 𝓘(ℝ, E) 𝓘(ℝ, E)
  let Φ_diff := (glLinftyToGL N).toHomeomorph.pullbackDiffeomorph 𝓘(ℝ, E) ∞
  have h_eq : (Φ_diff : _ → _) = φ_smooth := funext fun x ↦ by
    rw [Homeomorph.coe_pullbackDiffeomorph, ContinuousMonoidHom.coe_toContMDiffMonoidMorphism]
    rfl
  let eLinfty : LeftInvariantDerivation 𝓘(ℝ, E) (GLLinfty N) ≃ₗ⁅ℝ⁆
      LeftInvariantDerivation 𝓘(ℝ, E)
        (TauCeti.GLSpecialUnitary N ℂ : Subgroup (Matrix N N ℂ)ˣ) :=
    TauCeti.Lie.lieEquivOfIsLocalDiffeomorphAt φ_smooth (h_eq ▸ Φ_diff.isLocalDiffeomorph 1)
  let Z0 := d.lieEquivLieSubalgebraOfSubgroup.symm (suEquivLieSubalgebraLinfty N X)
  let Zc := eComp Z0
  let Z : LeftInvariantDerivation 𝓘(ℝ, E) (GLLinfty N) := suEquivGLLinftyDerivation N X
  have hZ_gl : lieMap φ_smooth Z = Zc := by
    change lieMap φ_smooth (eLinfty.symm Zc) = Zc
    rw [← lieEquivOfIsLocalDiffeomorphAt_apply]
    exact eLinfty.apply_symm_apply Zc
  have h_map1 := congrArg
    (fun u : (TauCeti.GLSpecialUnitary N ℂ : Subgroup (Matrix N N ℂ)ˣ) ↦
      ((u : (Matrix N N ℂ)ˣ) : Matrix N N ℂ)) (map_lieExp φ_smooth Z)
  have h_coe1 : (((lieExp (I := 𝓘(ℝ, E)) Z : GLLinfty N).val :
      (TauCeti.GLSpecialUnitary N ℂ : Subgroup (Matrix N N ℂ)ˣ)) :
      (Matrix N N ℂ)ˣ) =
      ((φ_smooth (lieExp (I := 𝓘(ℝ, E)) Z) :
        (TauCeti.GLSpecialUnitary N ℂ : Subgroup (Matrix N N ℂ)ˣ)) :
        (Matrix N N ℂ)ˣ) := by
    rw [ContinuousMonoidHom.coe_toContMDiffMonoidMorphism]
    rfl
  have h_comp := congrArg
    (fun u : (TauCeti.GLSpecialUnitary N ℂ : Subgroup (Matrix N N ℂ)ˣ) ↦
      ((u : (Matrix N N ℂ)ˣ) : Matrix N N ℂ))
    (coe_lieExp_chartedSpaceComp (TauCeti.GLSpecialUnitary N ℂ : Subgroup (Matrix N N ℂ)ˣ)
      (suToEuclideanCLE N) Z0)
  have h3 := congrArg (fun u : (Matrix N N ℂ)ˣ ↦ (u : Matrix N N ℂ)) (map_lieExp d.subtypeVal Z0)
  have hZ0_amb : d.lieMapSubtypeVal Z0 =
      (suEquivLieSubalgebraLinfty N X :
        LeftInvariantDerivation 𝓘(ℝ, Matrix N N ℂ) (Matrix N N ℂ)ˣ) := by
    rw [← d.lieEquivLieSubalgebraOfSubgroup_apply]
    exact congrArg Subtype.val (d.lieEquivLieSubalgebraOfSubgroup.apply_symm_apply _)
  have hexp_gl := coe_lieExp_suEquivLieSubalgebraLinfty N X
  calc ((((lieExp (I := 𝓘(ℝ, E)) Z : GLLinfty N).val :
        (TauCeti.GLSpecialUnitary N ℂ : Subgroup (Matrix N N ℂ)ˣ)) :
        (Matrix N N ℂ)ˣ) : Matrix N N ℂ)
      = (((φ_smooth (lieExp (I := 𝓘(ℝ, E)) Z) :
          (TauCeti.GLSpecialUnitary N ℂ : Subgroup (Matrix N N ℂ)ˣ)) :
          (Matrix N N ℂ)ˣ) : Matrix N N ℂ) := by rw [h_coe1]
    _ = (((lieExp Zc : (TauCeti.GLSpecialUnitary N ℂ : Subgroup (Matrix N N ℂ)ˣ)) :
          (Matrix N N ℂ)ˣ) : Matrix N N ℂ) := by rw [h_map1, hZ_gl]
    _ = (((lieExp Z0 : (TauCeti.GLSpecialUnitary N ℂ : Subgroup (Matrix N N ℂ)ˣ)) :
          (Matrix N N ℂ)ˣ) : Matrix N N ℂ) := h_comp
    _ = ((d.subtypeVal (lieExp Z0) : (Matrix N N ℂ)ˣ) : Matrix N N ℂ) := by
          rw [d.subtypeVal_apply]
    _ = ((lieExp (d.lieMapSubtypeVal Z0) : (Matrix N N ℂ)ˣ) : Matrix N N ℂ) := by
          rw [d.lieMapSubtypeVal_apply]; exact h3
    _ = expLinfty (X : Matrix N N ℂ) := by rw [hZ0_amb, hexp_gl]

end

end InternalLinfty

section PiTopologyBridge

variable (N : Type*) [Fintype N] [DecidableEq N]

private def glPiToLinftyMulEquiv :
    (TauCeti.GLSpecialUnitary N ℂ : Subgroup (Matrix N N ℂ)ˣ) ≃ₜ* GLLinfty N where
  toFun := GLLinfty.mk
  invFun := GLLinfty.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := by
    change @Continuous _ _ inferInstance (instTopologicalSpaceGLLinfty N) GLLinfty.mk
    rw [glLinfty_top_eq_induced_pi N]
    exact continuous_induced_rng.mpr continuous_id
  continuous_invFun := by
    change @Continuous _ _ (instTopologicalSpaceGLLinfty N) inferInstance GLLinfty.val
    rw [glLinfty_top_eq_induced_pi N]
    exact continuous_induced_dom

section GLPiInstances

/-- Scoped `ChartedSpace` instance on `TauCeti.GLSpecialUnitary N ℂ` under Mathlib's default
entrywise topology. Activate with `open scoped Matrix.SpecialUnitaryGroup`. -/
@[no_expose, instance_reducible]
scoped instance instChartedSpaceGLSpecialUnitary :
    ChartedSpace (EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N))))
      (TauCeti.GLSpecialUnitary N ℂ : Subgroup (Matrix N N ℂ)ˣ) :=
  (glPiToLinftyMulEquiv N).toHomeomorph.pullbackChartedSpace

/-- Scoped `LieGroup` instance on `TauCeti.GLSpecialUnitary N ℂ` under Mathlib's default
entrywise topology. Activate with `open scoped Matrix.SpecialUnitaryGroup`. -/
scoped instance instLieGroupGLSpecialUnitary :
    LieGroup 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N)))) ∞
      (TauCeti.GLSpecialUnitary N ℂ : Subgroup (Matrix N N ℂ)ˣ) :=
  (glPiToLinftyMulEquiv N).lieGroup_pullbackChartedSpace
    (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N))))) (n := ∞)

end GLPiInstances

/-- Continuous multiplicative equivalence between Mathlib's `Matrix.specialUnitaryGroup N ℂ` and
`TauCeti.GLSpecialUnitary N ℂ` under Mathlib's default entrywise `Pi.topologicalSpace`. -/
@[expose] def specialUnitaryGroupMulEquivGL :
    Matrix.specialUnitaryGroup N ℂ ≃ₜ*
      (TauCeti.GLSpecialUnitary N ℂ : Subgroup (Matrix N N ℂ)ˣ) where
  toFun U := ⟨Unitary.toUnits (Submonoid.inclusion Matrix.specialUnitaryGroup_le_unitaryGroup U),
    TauCeti.GLSpecialUnitary.mem_iff_mem_specialUnitaryGroup.mpr U.property⟩
  invFun g := ⟨((g : (Matrix N N ℂ)ˣ) : Matrix N N ℂ),
    TauCeti.GLSpecialUnitary.mem_iff_mem_specialUnitaryGroup.mp g.property⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (Units.ext rfl)
  map_mul' _ _ := Subtype.ext (Units.ext rfl)
  continuous_toFun := Continuous.subtype_mk
    (Unitary.continuous_toUnits.comp
      (continuous_inclusion Matrix.specialUnitaryGroup_le_unitaryGroup)) _
  continuous_invFun := Continuous.subtype_mk (Units.continuous_val.comp continuous_subtypeVal) _

/-- Definitional underlying matrix coercion of `specialUnitaryGroupMulEquivGL`. -/
theorem specialUnitaryGroupMulEquivGL_def (U : Matrix.specialUnitaryGroup N ℂ) :
    (((specialUnitaryGroupMulEquivGL N U :
        (TauCeti.GLSpecialUnitary N ℂ : Subgroup (Matrix N N ℂ)ˣ)) :
        (Matrix N N ℂ)ˣ) : Matrix N N ℂ) =
      (U : Matrix N N ℂ) := rfl

@[simp, grind =]
theorem specialUnitaryGroupMulEquivGL_apply_coe (U : Matrix.specialUnitaryGroup N ℂ) :
    (((specialUnitaryGroupMulEquivGL N U :
        (TauCeti.GLSpecialUnitary N ℂ : Subgroup (Matrix N N ℂ)ˣ)) :
        (Matrix N N ℂ)ˣ) : Matrix N N ℂ) =
      (U : Matrix N N ℂ) := rfl

@[simp, grind =]
theorem specialUnitaryGroupMulEquivGL_symm_apply_coe
    (g : (TauCeti.GLSpecialUnitary N ℂ : Subgroup (Matrix N N ℂ)ˣ)) :
    (((specialUnitaryGroupMulEquivGL N).symm g : Matrix.specialUnitaryGroup N ℂ) :
        Matrix N N ℂ) =
      ((g : (Matrix N N ℂ)ˣ) : Matrix N N ℂ) := rfl

/-- Scoped pullback `ChartedSpace` instance on `Matrix.specialUnitaryGroup N ℂ` under Mathlib's
default entrywise `Pi.topologicalSpace`. Activate with `open scoped Matrix.SpecialUnitaryGroup`. -/
@[instance_reducible]
scoped instance instChartedSpaceSpecialUnitaryGroup :
    ChartedSpace (EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N))))
      (Matrix.specialUnitaryGroup N ℂ) :=
  (specialUnitaryGroupMulEquivGL N).toHomeomorph.pullbackChartedSpace

/-- Scoped pullback `LieGroup` instance on `Matrix.specialUnitaryGroup N ℂ` under Mathlib's
default entrywise `Pi.topologicalSpace`. Activate with `open scoped Matrix.SpecialUnitaryGroup`. -/
scoped instance instLieGroupSpecialUnitaryGroup :
    LieGroup 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N)))) ∞
      (Matrix.specialUnitaryGroup N ℂ) :=
  (specialUnitaryGroupMulEquivGL N).lieGroup_pullbackChartedSpace
    (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N))))) (n := ∞)

/-- Conjugation by a special unitary unit preserves `LieAlgebra.Unitary.su N`. -/
theorem units_conj_mem_su (U : (TauCeti.GLSpecialUnitary N ℂ : Subgroup (Matrix N N ℂ)ˣ))
    {X : Matrix N N ℂ} (hX : X ∈ LieAlgebra.Unitary.su N) :
    ((U : (Matrix N N ℂ)ˣ) : Matrix N N ℂ) * X *
        (((U : (Matrix N N ℂ)ˣ)⁻¹ : (Matrix N N ℂ)ˣ) : Matrix N N ℂ) ∈
      LieAlgebra.Unitary.su N := by
  have hX' := LieAlgebra.Unitary.mem_su.mp hX
  have hU_unit := Matrix.specialUnitaryGroup_le_unitaryGroup
    (TauCeti.GLSpecialUnitary.mem_iff_mem_specialUnitaryGroup.mp U.property)
  have hmul : (((U : (Matrix N N ℂ)ˣ)⁻¹ : (Matrix N N ℂ)ˣ) : Matrix N N ℂ) *
      ((U : (Matrix N N ℂ)ˣ) : Matrix N N ℂ) = 1 := Units.inv_mul _
  have hU_inv : (((U : (Matrix N N ℂ)ˣ)⁻¹ : (Matrix N N ℂ)ˣ) : Matrix N N ℂ) =
      ((U : (Matrix N N ℂ)ˣ) : Matrix N N ℂ)ᴴ := by
    have hstar : ((U : (Matrix N N ℂ)ˣ) : Matrix N N ℂ) *
        ((U : (Matrix N N ℂ)ˣ) : Matrix N N ℂ)ᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU_unit
    calc (((U : (Matrix N N ℂ)ˣ)⁻¹ : (Matrix N N ℂ)ˣ) : Matrix N N ℂ)
        = (((U : (Matrix N N ℂ)ˣ)⁻¹ : (Matrix N N ℂ)ˣ) : Matrix N N ℂ) *
            (((U : (Matrix N N ℂ)ˣ) : Matrix N N ℂ) *
              ((U : (Matrix N N ℂ)ˣ) : Matrix N N ℂ)ᴴ) := by
          rw [hstar, Matrix.mul_one]
      _ = ((U : (Matrix N N ℂ)ˣ) : Matrix N N ℂ)ᴴ := by
          rw [← Matrix.mul_assoc, hmul, Matrix.one_mul]
  rw [LieAlgebra.Unitary.mem_su]
  refine ⟨?_, ?_⟩
  · rw [hU_inv, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hX'.1]
    simp [Matrix.mul_assoc]
  · rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hmul, Matrix.one_mul]
    exact hX'.2

/-- Conjugation by `U : Matrix.specialUnitaryGroup N ℂ` preserves `LieAlgebra.Unitary.su N`. -/
theorem specialUnitaryGroup_conj_mem_su (U : Matrix.specialUnitaryGroup N ℂ) {X : Matrix N N ℂ}
    (hX : X ∈ LieAlgebra.Unitary.su N) :
    (U : Matrix N N ℂ) * X * ((U⁻¹ : Matrix.specialUnitaryGroup N ℂ) : Matrix N N ℂ) ∈
      LieAlgebra.Unitary.su N := by
  have hmem := units_conj_mem_su N (specialUnitaryGroupMulEquivGL N U) hX
  have hinv : (((specialUnitaryGroupMulEquivGL N U :
      (TauCeti.GLSpecialUnitary N ℂ : Subgroup (Matrix N N ℂ)ˣ)) : (Matrix N N ℂ)ˣ)⁻¹ :
      (Matrix N N ℂ)ˣ) =
      ((specialUnitaryGroupMulEquivGL N U⁻¹ :
        (TauCeti.GLSpecialUnitary N ℂ : Subgroup (Matrix N N ℂ)ˣ)) : (Matrix N N ℂ)ˣ) := by
    rw [map_inv, Subgroup.coe_inv]
  rw [hinv] at hmem
  simpa only [specialUnitaryGroupMulEquivGL_apply_coe] using hmem

/-- Lie algebra isomorphism between `Matrix.specialUnitaryGroup N ℂ` and
`TauCeti.GLSpecialUnitary N ℂ` (both under Mathlib's default entrywise topology) induced by
`specialUnitaryGroupMulEquivGL N`. -/
def suGroupLieEquivGL :
    LeftInvariantDerivation
        𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N))))
        (Matrix.specialUnitaryGroup N ℂ) ≃ₗ⁅ℝ⁆
      LeftInvariantDerivation
        𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N))))
        (TauCeti.GLSpecialUnitary N ℂ : Subgroup (Matrix N N ℂ)ˣ) :=
  let E := EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N)))
  let φ_cont := ContinuousMonoidHom.ofClass (specialUnitaryGroupMulEquivGL N)
  let φ_smooth := φ_cont.toContMDiffMonoidMorphism 𝓘(ℝ, E) 𝓘(ℝ, E)
  let Φ_diff := (specialUnitaryGroupMulEquivGL N).toHomeomorph.pullbackDiffeomorph 𝓘(ℝ, E) ∞
  have h_eq : (Φ_diff : _ → _) = φ_smooth := funext fun x ↦ by
    rw [Homeomorph.coe_pullbackDiffeomorph, ContinuousMonoidHom.coe_toContMDiffMonoidMorphism]
    rfl
  TauCeti.Lie.lieEquivOfIsLocalDiffeomorphAt φ_smooth (h_eq ▸ Φ_diff.isLocalDiffeomorph 1)

@[simp]
theorem suGroupLieEquivGL_apply
    (X : LeftInvariantDerivation
      𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N))))
      (Matrix.specialUnitaryGroup N ℂ)) :
    suGroupLieEquivGL N X = ContinuousMonoidHom.lieMap
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N)))))
      (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N)))))
      (ContinuousMonoidHom.ofClass (specialUnitaryGroupMulEquivGL N)) X := by
  rw [ContinuousMonoidHom.lieMap_def]
  exact lieEquivOfIsLocalDiffeomorphAt_apply _ _ X

private noncomputable def glLinftyLieEquivPi :
    LeftInvariantDerivation
        𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N))))
        (GLLinfty N) ≃ₗ⁅ℝ⁆
      LeftInvariantDerivation
        𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N))))
        (TauCeti.GLSpecialUnitary N ℂ : Subgroup (Matrix N N ℂ)ˣ) :=
  let E := EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N)))
  let e_inv := (glPiToLinftyMulEquiv N).symm
  let φ_cont := ContinuousMonoidHom.ofClass e_inv
  let φ_smooth := φ_cont.toContMDiffMonoidMorphism 𝓘(ℝ, E) 𝓘(ℝ, E)
  let Φ_diff := ((glPiToLinftyMulEquiv N).toHomeomorph.pullbackDiffeomorph 𝓘(ℝ, E) ∞).symm
  have h_eq : (Φ_diff : _ → _) = φ_smooth := funext fun x ↦ by
    rw [Homeomorph.coe_pullbackDiffeomorph_symm,
      ContinuousMonoidHom.coe_toContMDiffMonoidMorphism]
    rfl
  TauCeti.Lie.lieEquivOfIsLocalDiffeomorphAt φ_smooth
    (h_eq ▸ Φ_diff.isLocalDiffeomorph 1)

private noncomputable def suEquivGLPiDerivation :
    LieAlgebra.Unitary.su N ≃ₗ⁅ℝ⁆
      LeftInvariantDerivation
        𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N))))
        (TauCeti.GLSpecialUnitary N ℂ : Subgroup (Matrix N N ℂ)ˣ) :=
  (suEquivGLLinftyDerivation N).trans (glLinftyLieEquivPi N)

/-- Lie algebra isomorphism identifying `LieAlgebra.Unitary.su N` with the intrinsic Lie algebra
`LeftInvariantDerivation` of `Matrix.specialUnitaryGroup N ℂ` under Mathlib's default entrywise
topology. -/
def suEquivLeftInvariantDerivation :
    LieAlgebra.Unitary.su N ≃ₗ⁅ℝ⁆
      LeftInvariantDerivation
        𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N))))
        (Matrix.specialUnitaryGroup N ℂ) :=
  (suEquivGLPiDerivation N).trans (suGroupLieEquivGL N).symm

private lemma coe_lieExp_suEquivGLPiDerivation (X : LieAlgebra.Unitary.su N) :
    (((lieExp
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N)))))
      (suEquivGLPiDerivation N X) :
      (TauCeti.GLSpecialUnitary N ℂ : Subgroup (Matrix N N ℂ)ˣ)) :
      (Matrix N N ℂ)ˣ) : Matrix N N ℂ) =
      expPi (X : Matrix N N ℂ) := by
  let E := EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N)))
  let e_inv := (glPiToLinftyMulEquiv N).symm
  let φ_cont := ContinuousMonoidHom.ofClass e_inv
  let φ_smooth := φ_cont.toContMDiffMonoidMorphism 𝓘(ℝ, E) 𝓘(ℝ, E)
  let Z_lin := suEquivGLLinftyDerivation N X
  let Z_pi := suEquivGLPiDerivation N X
  have h_rechart : _root_.lieMap φ_smooth Z_lin = Z_pi := by
    change _root_.lieMap φ_smooth Z_lin = glLinftyLieEquivPi N Z_lin
    exact (lieEquivOfIsLocalDiffeomorphAt_apply _ _ Z_lin).symm
  have h_exp := congrArg
    (fun u : (TauCeti.GLSpecialUnitary N ℂ : Subgroup (Matrix N N ℂ)ˣ) ↦
      ((u : (Matrix N N ℂ)ˣ) : Matrix N N ℂ)) (map_lieExp φ_smooth Z_lin)
  have h_lhs : (((φ_smooth (lieExp (I := 𝓘(ℝ, E)) Z_lin) :
      (TauCeti.GLSpecialUnitary N ℂ : Subgroup (Matrix N N ℂ)ˣ)) :
      (Matrix N N ℂ)ˣ) : Matrix N N ℂ) =
      (((lieExp (I := 𝓘(ℝ, E)) Z_lin : GLLinfty N).val :
        (Matrix N N ℂ)ˣ) : Matrix N N ℂ) := by
    have hcoe : (φ_smooth (lieExp (I := 𝓘(ℝ, E)) Z_lin) :
        (TauCeti.GLSpecialUnitary N ℂ : Subgroup (Matrix N N ℂ)ˣ)) =
        (lieExp (I := 𝓘(ℝ, E)) Z_lin : GLLinfty N).val := by
      rw [ContinuousMonoidHom.coe_toContMDiffMonoidMorphism]
      rfl
    rw [hcoe]
  rw [h_lhs, h_rechart] at h_exp
  exact h_exp.symm.trans ((coe_lieExp_suEquivGLLinftyDerivation N X).trans (expLinfty_eq_expPi _))

@[simp]
theorem coe_lieExp_suEquivLeftInvariantDerivation (X : LieAlgebra.Unitary.su N) :
    ((lieExp
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N)))))
      (suEquivLeftInvariantDerivation N X) :
      Matrix.specialUnitaryGroup N ℂ) : Matrix N N ℂ) =
      NormedSpace.exp (X : Matrix N N ℂ) := by
  let E := EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N)))
  let φ_cont := ContinuousMonoidHom.ofClass (specialUnitaryGroupMulEquivGL N)
  let φ_smooth := φ_cont.toContMDiffMonoidMorphism 𝓘(ℝ, E) 𝓘(ℝ, E)
  let Z := suEquivLeftInvariantDerivation N X
  have hZ : _root_.lieMap φ_smooth Z = suEquivGLPiDerivation N X := by
    change _root_.lieMap φ_smooth ((suGroupLieEquivGL N).symm (suEquivGLPiDerivation N X)) = _
    rw [← ContinuousMonoidHom.lieMap_def, ← suGroupLieEquivGL_apply]
    exact (suGroupLieEquivGL N).apply_symm_apply _
  have hexp := congrArg
    (fun u : (TauCeti.GLSpecialUnitary N ℂ : Subgroup (Matrix N N ℂ)ˣ) ↦
      ((u : (Matrix N N ℂ)ˣ) : Matrix N N ℂ)) (map_lieExp φ_smooth Z)
  have hcoe : ((lieExp (I := 𝓘(ℝ, E)) Z : Matrix.specialUnitaryGroup N ℂ) : Matrix N N ℂ) =
      (((φ_smooth (lieExp (I := 𝓘(ℝ, E)) Z) :
        (TauCeti.GLSpecialUnitary N ℂ : Subgroup (Matrix N N ℂ)ˣ)) :
        (Matrix N N ℂ)ˣ) : Matrix N N ℂ) := by
    rw [ContinuousMonoidHom.coe_toContMDiffMonoidMorphism]
    rfl
  rw [hcoe, hexp, hZ]
  exact coe_lieExp_suEquivGLPiDerivation N X

@[simp]
theorem Ad_suEquivLeftInvariantDerivation (U : Matrix.specialUnitaryGroup N ℂ)
    (X : LieAlgebra.Unitary.su N) :
    Ad (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N))))) U
        (suEquivLeftInvariantDerivation N X) =
      suEquivLeftInvariantDerivation N ⟨(U : Matrix N N ℂ) * (X : Matrix N N ℂ) *
        ((U⁻¹ : Matrix.specialUnitaryGroup N ℂ) : Matrix N N ℂ),
        specialUnitaryGroup_conj_mem_su N U X.property⟩ := by
  let E := EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su N)))
  let _ : T2Space (Matrix.specialUnitaryGroup N ℂ) := inferInstance
  apply oneParameterSubgroup_injective (I := 𝓘(ℝ, E)) (G := Matrix.specialUnitaryGroup N ℂ)
  apply ContinuousMonoidHom.ext; intro t
  obtain ⟨t, rfl⟩ := Multiplicative.ofAdd.surjective t
  rw [oneParameterSubgroup_apply, oneParameterSubgroup_apply]
  have hs1 : t • Ad (I := 𝓘(ℝ, E)) U (suEquivLeftInvariantDerivation N X) =
      Ad (I := 𝓘(ℝ, E)) U (t • suEquivLeftInvariantDerivation N X) := (map_smul _ t _).symm
  let Xconj : LieAlgebra.Unitary.su N :=
    ⟨(U : Matrix N N ℂ) * (X : Matrix N N ℂ) *
      ((U⁻¹ : Matrix.specialUnitaryGroup N ℂ) : Matrix N N ℂ),
      specialUnitaryGroup_conj_mem_su N U X.property⟩
  rw [hs1, ← conj_lieExp (I := 𝓘(ℝ, E))]
  ext i j
  change (((U * lieExp (I := 𝓘(ℝ, E))
      (t • suEquivLeftInvariantDerivation N X) * U⁻¹ : Matrix.specialUnitaryGroup N ℂ) :
      Matrix N N ℂ) i j) =
    (((lieExp (I := 𝓘(ℝ, E))
      (t • suEquivLeftInvariantDerivation N Xconj) : Matrix.specialUnitaryGroup N ℂ) :
      Matrix N N ℂ) i j)
  rw [← map_smul, ← map_smul, Submonoid.coe_mul, Submonoid.coe_mul,
    coe_lieExp_suEquivLeftInvariantDerivation, coe_lieExp_suEquivLeftInvariantDerivation]
  have hexp_conj : (U : Matrix N N ℂ) *
      NormedSpace.exp ((t • X : LieAlgebra.Unitary.su N) : Matrix N N ℂ) *
      ((U⁻¹ : Matrix.specialUnitaryGroup N ℂ) : Matrix N N ℂ) =
      NormedSpace.exp ((U : Matrix N N ℂ) *
        ((t • X : LieAlgebra.Unitary.su N) : Matrix N N ℂ) *
        ((U⁻¹ : Matrix.specialUnitaryGroup N ℂ) : Matrix N N ℂ)) := by
    let u := Unitary.toUnits (Submonoid.inclusion Matrix.specialUnitaryGroup_le_unitaryGroup U)
    have hu : (u : Matrix N N ℂ) = (U : Matrix N N ℂ) := rfl
    have hu_inv : ((u⁻¹ : (Matrix N N ℂ)ˣ) : Matrix N N ℂ) =
        ((U⁻¹ : Matrix.specialUnitaryGroup N ℂ) : Matrix N N ℂ) := by
      have hU_mul : (U : Matrix N N ℂ) *
          ((U⁻¹ : Matrix.specialUnitaryGroup N ℂ) : Matrix N N ℂ) = 1 :=
        congrArg Subtype.val (mul_inv_cancel U)
      calc ((u⁻¹ : (Matrix N N ℂ)ˣ) : Matrix N N ℂ)
          = ((u⁻¹ : (Matrix N N ℂ)ˣ) : Matrix N N ℂ) *
              ((u : Matrix N N ℂ) * ((U⁻¹ : Matrix.specialUnitaryGroup N ℂ) : Matrix N N ℂ)) := by
            rw [hu, hU_mul, Matrix.mul_one]
        _ = ((U⁻¹ : Matrix.specialUnitaryGroup N ℂ) : Matrix N N ℂ) := by
            rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
    simpa only [hu, hu_inv] using (Matrix.exp_units_conj u _).symm
  rw [hexp_conj]
  refine congrFun (congrFun (congrArg (NormedSpace.exp : Matrix N N ℂ → Matrix N N ℂ) ?_) i) j
  dsimp [Xconj]
  simp only [Matrix.mul_smul, Matrix.smul_mul]

end PiTopologyBridge

end SpecialUnitaryBridge

section FinTwoWitness

private local instance instPathConnectedSpaceSpecialUnitaryFinTwo :
    PathConnectedSpace (Matrix.specialUnitaryGroup (Fin 2) ℂ) := by
  refine pathConnectedSpace_iff_univ.mpr ⟨1, Set.mem_univ _, fun g _ ↦ ?_⟩
  obtain ⟨θ, hconj⟩ := TauCeti.SU2.exists_isConj_torusExp g
  obtain ⟨u, hu⟩ := isConj_iff.mp hconj.symm
  exact ⟨{ toFun := fun t ↦ u * TauCeti.SU2.torusExp ((t : ℝ) * θ) * u⁻¹
           continuous_toFun := (continuous_const.mul (TauCeti.SU2.continuous_torusExp.comp
             (continuous_subtypeVal.mul continuous_const))).mul continuous_const
           source' := by simp, target' := by simpa using hu }, fun _ ↦ Set.mem_univ _⟩

/-- `TauCeti.GLSpecialUnitary (Fin 2) ℂ` is connected. -/
theorem connectedSpace_glSpecialUnitary_fin_two :
    ConnectedSpace (TauCeti.GLSpecialUnitary (Fin 2) ℂ : Subgroup (Matrix (Fin 2) (Fin 2) ℂ)ˣ) :=
  (specialUnitaryGroupMulEquivGL (Fin 2)).toHomeomorph.surjective.connectedSpace
    (specialUnitaryGroupMulEquivGL (Fin 2)).continuous

/-- **Positive witness on `Fin 2`**: `GLSpecialUnitary (Fin 2) ℂ` is closed, has finite center,
and is infinite with simple Lie algebra `su (Fin 2)`. -/
theorem glSpecialUnitary_fin_two_witness :
    IsClosed ((TauCeti.GLSpecialUnitary (Fin 2) ℂ : Subgroup (GL (Fin 2) ℂ)) : Set (GL (Fin 2) ℂ)) ∧
    Finite (Subgroup.center (TauCeti.GLSpecialUnitary (Fin 2) ℂ)) ∧
    Infinite (TauCeti.GLSpecialUnitary (Fin 2) ℂ) := by
  refine ⟨TauCeti.isClosed_GLSpecialUnitary (Fin 2) ℂ, ?_, ?_⟩
  · have _ : LieAlgebra.IsSimple ℝ (LieAlgebra.Unitary.su (Fin 2)) :=
      LieAlgebra.Unitary.isSimple_su_fin_two
    have _ : CompactSpace
        (TauCeti.GLSpecialUnitary (Fin 2) ℂ : Subgroup (Matrix (Fin 2) (Fin 2) ℂ)ˣ) :=
      (specialUnitaryGroupMulEquivGL (Fin 2)).toHomeomorph.compactSpace
    let e_lie :
        LeftInvariantDerivation
            𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su (Fin 2)))))
            (TauCeti.GLSpecialUnitary (Fin 2) ℂ : Subgroup (Matrix (Fin 2) (Fin 2) ℂ)ˣ) ≃ₗ⁅ℝ⁆
          LieAlgebra.Unitary.su (Fin 2) :=
      (suGroupLieEquivGL (Fin 2)).symm.trans (suEquivLeftInvariantDerivation (Fin 2)).symm
    have hcenter : LieAlgebra.center ℝ
        (LeftInvariantDerivation
          𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su (Fin 2)))))
          (TauCeti.GLSpecialUnitary (Fin 2) ℂ : Subgroup (Matrix (Fin 2) (Fin 2) ℂ)ˣ)) = ⊥ := by
      rw [eq_bot_iff]; intro X hX; rw [LieSubmodule.mem_bot]
      have hX' : e_lie X ∈ LieAlgebra.center ℝ (LieAlgebra.Unitary.su (Fin 2)) := by
        rw [LieModule.mem_maxTrivSubmodule] at hX ⊢
        intro Y; obtain ⟨Y₀, rfl⟩ := e_lie.surjective Y
        change ⁅e_lie Y₀, e_lie X⁆ = 0; rw [← e_lie.map_lie, hX Y₀, map_zero]
      rw [LieAlgebra.center_eq_bot, LieSubmodule.mem_bot] at hX'
      exact e_lie.injective (hX'.trans (map_zero _).symm)
    exact finite_center_of_center_eq_bot
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (LieAlgebra.Unitary.su (Fin 2))))))
      (G := (TauCeti.GLSpecialUnitary (Fin 2) ℂ : Subgroup (Matrix (Fin 2) (Fin 2) ℂ)ˣ)) hcenter
  · have _ : Infinite (Set.Ioo (0 : ℝ) 1) := (Set.Ioo_infinite zero_lt_one).to_subtype
    refine Infinite.of_injective (fun t : Set.Ioo (0 : ℝ) 1 ↦
      specialUnitaryGroupMulEquivGL (Fin 2) (TauCeti.SU2.torusExp t.val)) fun a b hab ↦ ?_
    have htor := (specialUnitaryGroupMulEquivGL (Fin 2)).injective hab
    have hsub : TauCeti.SU2.torusExp (a.val - b.val) = 1 := by
      rw [sub_eq_add_neg, TauCeti.SU2.torusExp_add, TauCeti.SU2.torusExp_neg, htor, mul_inv_cancel]
    obtain ⟨n, hn⟩ := TauCeti.SU2.torusExp_eq_one_iff.mp hsub
    have hn0 : n = 0 := by
      by_contra hn_ne
      have hpi : (1 : ℝ) < 2 * Real.pi := by linarith [Real.two_le_pi]
      rcases lt_or_gt_of_ne hn_ne with hlt | hgt
      · have hn_le : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
        nlinarith [a.property.1, a.property.2, b.property.1, b.property.2]
      · have hn_ge : (1 : ℝ) ≤ n := by exact_mod_cast hgt
        nlinarith [a.property.1, a.property.2, b.property.1, b.property.2]
    exact Subtype.ext (sub_eq_zero.mp (by rw [hn, hn0, Int.cast_zero, zero_mul]))

end FinTwoWitness

end Matrix.SpecialUnitaryGroup

end
