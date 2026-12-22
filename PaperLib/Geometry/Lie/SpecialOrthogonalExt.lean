/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Lie.OrthogonalDecomposition.ClassicalKilling
public import Mathlib.Algebra.Lie.Killing
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import TauCeti.Geometry.Lie.Adjoint.Derivation
public import TauCeti.Geometry.Manifold.Instances.Unitary.Special
public import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

import TauCeti.Algebra.Lie.Killing.Basic
import TauCeti.Algebra.Lie.Orthogonal.Basic
import TauCeti.Algebra.Lie.Orthogonal.Killing
import TauCeti.Geometry.Lie.Adjoint.Units.Basic
import TauCeti.Geometry.Lie.Exponential.Matrix.SpecialOrthogonal
import TauCeti.Geometry.Lie.Exponential.OneParameter
import TauCeti.Geometry.Lie.Exponential.Units.Compatibility
import TauCeti.Geometry.Lie.Functor
import TauCeti.Geometry.Lie.Subgroup.Center
import TauCeti.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.Real.Two
import TauCeti.Topology.Algebra.QuadraticForm.RealSpecialOrthogonal

/-!
# Extensions for the Special Orthogonal Lie Group `SO(n)`

Built directly over the native smooth real Lie-group structure `Matrix.specialUnitaryGroup.model`
(`TauCeti.Geometry.Manifold.Instances.Unitary.Special`), this module identifies the Lie algebra of
`Matrix.specialOrthogonalGroup n ℝ` with `LieAlgebra.Orthogonal.so n ℝ` and provides the
derivation, exponential, left-translation differential, adjoint, dimension, Killing-form,
semisimplicity, and center APIs for `SO(n)`:

1. **Lie-algebra identifications, exponential map, differentials, and adjoint action**:
   `Matrix.specialOrthogonalGroupLieAlgebraLieEquivSo` and `Matrix.specialOrthogonalLieEquivSo`
   identify `GroupLieAlgebra` and `LeftInvariantDerivation` of `SO(n)` with
   `LieAlgebra.Orthogonal.so n ℝ`; `Matrix.coe_mulInvariantExp_specialOrthogonal_smul` and
   `Matrix.coe_lieExp_specialOrthogonal_smul` intertwine `mulInvariantExp` and `lieExp` with the
   matrix exponential `NormedSpace.exp`; `Matrix.coe_mvfderiv_subtypeVal_specialOrthogonal`,
   `Matrix.coe_mvfderiv_mul_left_one_specialOrthogonal`, and
   `Matrix.mvfderiv_comp_subtypeVal_specialOrthogonal` evaluate ambient matrix differentials along
   left-invariant vector fields as left matrix multiplication `(g : Matrix n n ℝ) * A`; and
   `Matrix.coe_specialOrthogonalGroupLieAlgebraLieEquivSo_tangentAd`,
   `Matrix.coe_specialOrthogonalGroupLieAlgebraLieEquivSo_adjointContinuousLinearMap`, and
   `Matrix.coe_specialOrthogonalLieEquivSo_Ad` intertwine `tangentAd`, `adjointContinuousLinearMap`,
   and `Ad g` with orthogonal conjugation `g * A * gᵀ`.
2. **Dimension, Killing form, semisimplicity, center, and low-rank witnesses**: the real Lie-algebra
   dimension of `SO(n)` equals `(Fintype.card n).choose 2`, and its Killing form equals
   `((Fintype.card n : ℝ) - 2) * trace (A * B)`, which is strictly negative-definite for
   `3 ≤ Fintype.card n` (`Matrix.killingForm_specialOrthogonal_self_neg`), yielding nondegeneracy
   (`IsKilling`), trivial solvable radical, semisimplicity, trivial Lie-algebra center, and finite
   group center. Concrete base-case and sharpness witnesses contrast `n = Fin 2` (`finrank = 1`,
   commutative `SO(2)` with identically zero Killing form and `-1` central) against `n = Fin 3`
   (`finrank = 3` and Killing value `-2 < 0` on the elementary generator `skewSingle 0 1`).

As in `TauCeti.Geometry.Manifold.Instances.Unitary.Special`, matrices carry the `ℓ²` operator norm
(`open scoped Matrix.Norms.L2Operator` and `attribute [local instance]
Matrix.l2OpNormedAlgebraReal`).

## Main declarations

* `Matrix.specialOrthogonalGroupLieAlgebraLieEquivSo`,
  `Matrix.coe_specialOrthogonalGroupLieAlgebraLieEquivSo_apply`,
  `Matrix.specialOrthogonalLieEquivSo`, `Matrix.coe_specialOrthogonalLieEquivSo_apply`.
* `Matrix.coe_mulInvariantExp_specialOrthogonal_smul`,
  `Matrix.coe_mulInvariantExp_specialOrthogonal`,
  `Matrix.coe_mulInvariantExp_specialOrthogonalGroupLieAlgebraLieEquivSo_symm`,
  `Matrix.coe_lieExp_specialOrthogonal_smul`, `Matrix.coe_lieExp_specialOrthogonal`,
  `Matrix.coe_lieExp_specialOrthogonalLieEquivSo_symm`.
* `Matrix.coe_mvfderiv_mul_left_one_specialOrthogonal`,
  `Matrix.coe_mvfderiv_subtypeVal_specialOrthogonal`,
  `Matrix.mvfderiv_comp_subtypeVal_specialOrthogonal`,
  `Matrix.mvfderiv_comp_subtypeVal_symm_specialOrthogonal`,
  `Matrix.coe_specialOrthogonalGroupLieAlgebraLieEquivSo_tangentAd`,
  `Matrix.coe_specialOrthogonalGroupLieAlgebraLieEquivSo_adjointContinuousLinearMap`,
  `Matrix.coe_specialOrthogonalLieEquivSo_Ad`.
* `Matrix.finrank_leftInvariantDerivation_specialOrthogonalGroup`,
  `Matrix.finrank_groupLieAlgebra_specialOrthogonalGroup`,
  `Matrix.killingForm_leftInvariantDerivation_specialOrthogonalGroup`,
  `Matrix.killingForm_groupLieAlgebra_specialOrthogonalGroup`,
  `Matrix.killingForm_specialOrthogonal_self_neg`,
  `Matrix.killingForm_groupLieAlgebra_specialOrthogonal_self_neg`,
  `Matrix.isKilling_leftInvariantDerivation_specialOrthogonalGroup`,
  `Matrix.hasTrivialRadical_leftInvariantDerivation_specialOrthogonalGroup`,
  `Matrix.isSemisimple_leftInvariantDerivation_specialOrthogonalGroup`,
  `Matrix.center_leftInvariantDerivation_specialOrthogonalGroup_eq_bot`,
  `Matrix.finite_center_specialOrthogonalGroup`,
  `Matrix.finrank_groupLieAlgebra_specialOrthogonalGroup_fin_two`,
  `Matrix.isMulCommutative_specialOrthogonalGroup_fin_two`,
  `Matrix.killingForm_specialOrthogonal_fin_two_eq_zero`,
  `Matrix.neg_one_mem_center_specialOrthogonal_fin_two`,
  `Matrix.finrank_groupLieAlgebra_specialOrthogonalGroup_fin_three`,
  `Matrix.killingForm_specialOrthogonal_fin_three_skewSingle`.

## References

* Taeyoung Lee, Molei Tao, Melvin Leok, *Variational Symplectic Accelerated Optimization on Lie
  Groups*, arXiv:2103.14166 (2021) (source licensed under CC BY 4.0).
-/

public noncomputable section

open Manifold NormedSpace TauCeti TauCeti.Lie
open scoped ContDiff Manifold Matrix Matrix.Norms.L2Operator

namespace Matrix

private lemma trace_transpose_mul_self_pos {n : Type*} [Fintype n] {A : Matrix n n ℝ}
    (hA : A ≠ 0) :
    0 < (Aᵀ * A).trace := by
  have hsum : (Aᵀ * A).trace = ∑ j : n, ∑ i : n, (A j i) ^ 2 := by
    rw [Finset.sum_comm]
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, sq]
  rw [hsum]
  obtain ⟨i₀, j₀, hij⟩ : ∃ i j, A i j ≠ 0 := by
    by_contra h
    push Not at h
    exact hA (Matrix.ext h)
  refine Finset.sum_pos' (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg (A i j)) ?_
  refine ⟨i₀, Finset.mem_univ i₀, Finset.sum_pos' (fun j _ ↦ sq_nonneg (A i₀ j)) ?_⟩
  exact ⟨j₀, Finset.mem_univ j₀, sq_pos_of_ne_zero hij⟩

section SpecialOrthogonalLieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] Matrix.l2OpNormedAlgebraReal
  LieGroup.minSmoothness_of_isRCLikeNormedField
  ContMDiffMul.boundarylessManifold

variable (n : Type*) [Fintype n] [DecidableEq n]

private theorem mvfderiv_specialOrthogonalGroup_val_mem_so
    (ξ : GroupLieAlgebra (Matrix.specialUnitaryGroup.model n ℝ)
      (Matrix.specialOrthogonalGroup n ℝ)) :
    mvfderiv (Matrix.specialUnitaryGroup.model n ℝ)
        (Subtype.val : Matrix.specialOrthogonalGroup n ℝ → Matrix n n ℝ) 1 ξ ∈
      _root_.LieAlgebra.Orthogonal.so n ℝ := by
  let ι := Submonoid.inclusion
    (Matrix.specialUnitaryGroup_le_unitaryGroup (n := n) (α := ℝ))
  have hcomp : (Subtype.val : Matrix.specialOrthogonalGroup n ℝ → Matrix n n ℝ) =
      (Subtype.val : unitary (Matrix n n ℝ) → Matrix n n ℝ) ∘ ι := rfl
  have hι : MDifferentiableAt (Matrix.specialUnitaryGroup.model n ℝ)
      (Unitary.model (Matrix n n ℝ)) ι 1 :=
    Matrix.specialUnitaryGroup.isSmoothEmbedding_inclusion_unitaryGroup.contMDiff
      |>.mdifferentiableAt (by simp)
  have hval : MDifferentiableAt (Unitary.model (Matrix n n ℝ)) 𝓘(ℝ, Matrix n n ℝ)
      (Subtype.val : unitary (Matrix n n ℝ) → Matrix n n ℝ) 1 :=
    Unitary.contMDiff_val.mdifferentiableAt (by simp)
  rw [hcomp, mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply,
    mfderiv_comp_of_eq hval hι (map_one ι)]
  exact (Matrix.mem_so_iff_mem_skewAdjoint _).2
    (Unitary.tangentSpaceCastModel_mfderiv_val_mem_skewAdjoint _)

private def specialOrthogonalLieAlgebraMap :
    GroupLieAlgebra (Matrix.specialUnitaryGroup.model n ℝ)
        (Matrix.specialOrthogonalGroup n ℝ) →ₗ[ℝ]
      _root_.LieAlgebra.Orthogonal.so n ℝ :=
  LinearMap.codRestrict (_root_.LieAlgebra.Orthogonal.so n ℝ).toSubmodule
    (mvfderiv (Matrix.specialUnitaryGroup.model n ℝ)
      (Subtype.val : Matrix.specialOrthogonalGroup n ℝ → Matrix n n ℝ) 1).toLinearMap
    (mvfderiv_specialOrthogonalGroup_val_mem_so n)

private theorem coe_specialOrthogonalLieAlgebraMap_apply
    (ξ : GroupLieAlgebra (Matrix.specialUnitaryGroup.model n ℝ)
      (Matrix.specialOrthogonalGroup n ℝ)) :
    (specialOrthogonalLieAlgebraMap n ξ : Matrix n n ℝ) =
      mvfderiv (Matrix.specialUnitaryGroup.model n ℝ)
        (Subtype.val : Matrix.specialOrthogonalGroup n ℝ → Matrix n n ℝ) 1 ξ := by
  rw [specialOrthogonalLieAlgebraMap, LinearMap.codRestrict_apply]
  rfl

private theorem injective_specialOrthogonalLieAlgebraMap :
    Function.Injective (specialOrthogonalLieAlgebraMap n) := by
  intro ξ η h
  have h' := congrArg (fun A : _root_.LieAlgebra.Orthogonal.so n ℝ ↦ (A : Matrix n n ℝ)) h
  exact (Matrix.specialUnitaryGroup.isImmersion_val.isImmersionAt 1).mfderiv_injective (by simp) h'

private theorem surjective_specialOrthogonalLieAlgebraMap :
    Function.Surjective (specialOrthogonalLieAlgebraMap n) := by
  rintro ⟨A, hA⟩
  let γ : ℝ → Matrix.specialOrthogonalGroup n ℝ := fun t ↦
    ⟨NormedSpace.exp (t • A), Matrix.exp_mem_specialOrthogonalGroup_of_mem_so _
      ((_root_.LieAlgebra.Orthogonal.so n ℝ).smul_mem t hA)⟩
  have hγ0 : γ 0 = 1 := Subtype.ext (by simp [γ])
  have hγs : ContMDiff 𝓘(ℝ) (Matrix.specialUnitaryGroup.model n ℝ) ∞ γ :=
    Matrix.specialUnitaryGroup.contMDiff_iff.2 ((contDiff_exp_smul A).of_le le_top).contMDiff
  have hγ : MDifferentiableAt 𝓘(ℝ) (Matrix.specialUnitaryGroup.model n ℝ) γ 0 :=
    hγs.mdifferentiableAt (by simp)
  have hval : MDifferentiableAt (Matrix.specialUnitaryGroup.model n ℝ) 𝓘(ℝ, Matrix n n ℝ)
      (Subtype.val : Matrix.specialOrthogonalGroup n ℝ → Matrix n n ℝ) 1 :=
    Matrix.specialUnitaryGroup.contMDiff_val.mdifferentiableAt (by simp)
  have hd : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, Matrix n n ℝ) (Subtype.val ∘ γ) 0
      ((ContinuousLinearMap.id ℝ ℝ).smulRight A) := by
    have h := hasDerivAt_exp_smul_const A (0 : ℝ)
    rw [zero_smul, NormedSpace.exp_zero, one_mul] at h
    exact h.hasFDerivAt.hasMFDerivAt
  have h1 := DFunLike.congr_fun ((mfderiv_comp_of_eq hval hγ hγ0).symm.trans hd.mfderiv) (1 : ℝ)
  have h2 : ∀ e : Matrix.specialOrthogonalGroup n ℝ, e = 1 →
      ∀ v, mfderiv (Matrix.specialUnitaryGroup.model n ℝ) 𝓘(ℝ, Matrix n n ℝ) Subtype.val e v =
        (specialOrthogonalLieAlgebraMap n v : Matrix n n ℝ) := by
    rintro e rfl v
    rw [coe_specialOrthogonalLieAlgebraMap_apply, mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
      NormedSpace.fromTangentSpace_apply]
  refine ⟨mfderiv 𝓘(ℝ) (Matrix.specialUnitaryGroup.model n ℝ) γ 0 (1 : ℝ), Subtype.ext ?_⟩
  rw [← h2 _ hγ0]
  exact h1.trans (one_smul ℝ A)

private theorem bijective_specialOrthogonalLieAlgebraMap :
    Function.Bijective (specialOrthogonalLieAlgebraMap n) :=
  ⟨injective_specialOrthogonalLieAlgebraMap n, surjective_specialOrthogonalLieAlgebraMap n⟩

private theorem groupLieAlgebraMap_toUnitsSmoothHom_eq_map
    (ξ : GroupLieAlgebra (Matrix.specialUnitaryGroup.model n ℝ)
      (Matrix.specialOrthogonalGroup n ℝ)) :
    ((Matrix.specialUnitaryGroup.toUnitsSmoothHom n ℝ).toMonoidHom.groupLieAlgebraMap
        (Matrix.specialUnitaryGroup.model n ℝ) 𝓘(ℝ, Matrix n n ℝ) ξ : Matrix n n ℝ) =
      (specialOrthogonalLieAlgebraMap n ξ : Matrix n n ℝ) := by
  have hφ : MDifferentiableAt (Matrix.specialUnitaryGroup.model n ℝ) 𝓘(ℝ, Matrix n n ℝ)
      (Matrix.specialUnitaryGroup.toUnitsSmoothHom n ℝ) 1 :=
    (Matrix.specialUnitaryGroup.toUnitsSmoothHom n ℝ).contMDiff_toFun.mdifferentiableAt (by simp)
  have hcomp : (Subtype.val : Matrix.specialOrthogonalGroup n ℝ → Matrix n n ℝ) =
      (Units.val : (Matrix n n ℝ)ˣ → Matrix n n ℝ) ∘
        Matrix.specialUnitaryGroup.toUnitsSmoothHom n ℝ :=
    funext fun g ↦ (Matrix.specialUnitaryGroup.val_toUnitsSmoothHom_apply g).symm
  rw [coe_specialOrthogonalLieAlgebraMap_apply, mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
    NormedSpace.fromTangentSpace_apply, hcomp,
    mfderiv_comp 1 ((Units.hasMFDerivAt_val (𝕜 := ℝ) _).mdifferentiableAt) hφ,
    (Units.hasMFDerivAt_val (𝕜 := ℝ) _).mfderiv, MonoidHom.groupLieAlgebraMap_apply]
  rfl

private theorem specialOrthogonalLieAlgebraMap_lie
    (ξ η : GroupLieAlgebra (Matrix.specialUnitaryGroup.model n ℝ)
      (Matrix.specialOrthogonalGroup n ℝ)) :
    specialOrthogonalLieAlgebraMap n ⁅ξ, η⁆ =
      ⁅specialOrthogonalLieAlgebraMap n ξ, specialOrthogonalLieAlgebraMap n η⁆ := by
  refine Subtype.ext ?_
  have h := Lie.groupLieAlgebra_units_ad_apply (R := Matrix n n ℝ)
    ((Matrix.specialUnitaryGroup.toUnitsSmoothHom n ℝ).toMonoidHom.groupLieAlgebraMap
      (Matrix.specialUnitaryGroup.model n ℝ) 𝓘(ℝ, Matrix n n ℝ) ξ)
    ((Matrix.specialUnitaryGroup.toUnitsSmoothHom n ℝ).toMonoidHom.groupLieAlgebraMap
      (Matrix.specialUnitaryGroup.model n ℝ) 𝓘(ℝ, Matrix n n ℝ) η)
  rw [_root_.LieAlgebra.ad_apply, ← ContMDiffMonoidMorphism.groupLieAlgebraMap_lie,
    groupLieAlgebraMap_toUnitsSmoothHom_eq_map, groupLieAlgebraMap_toUnitsSmoothHom_eq_map,
    groupLieAlgebraMap_toUnitsSmoothHom_eq_map] at h
  rw [LieSubalgebra.coe_bracket, Ring.lie_def]
  exact h

/-- Canonical Lie-algebra isomorphism identifying the tangent Lie algebra `GroupLieAlgebra` of
`Matrix.specialOrthogonalGroup n ℝ` with `LieAlgebra.Orthogonal.so n ℝ`. -/
def specialOrthogonalGroupLieAlgebraLieEquivSo :
    GroupLieAlgebra (Matrix.specialUnitaryGroup.model n ℝ)
        (Matrix.specialOrthogonalGroup n ℝ) ≃ₗ⁅ℝ⁆
      _root_.LieAlgebra.Orthogonal.so n ℝ :=
  LieEquiv.ofBijective
    { specialOrthogonalLieAlgebraMap n with map_lie' := specialOrthogonalLieAlgebraMap_lie n _ _ }
    (bijective_specialOrthogonalLieAlgebraMap n)

/-- Underlying matrix value of `Matrix.specialOrthogonalGroupLieAlgebraLieEquivSo`. -/
@[simp]
theorem coe_specialOrthogonalGroupLieAlgebraLieEquivSo_apply
    (ξ : GroupLieAlgebra (Matrix.specialUnitaryGroup.model n ℝ)
      (Matrix.specialOrthogonalGroup n ℝ)) :
    (specialOrthogonalGroupLieAlgebraLieEquivSo n ξ : Matrix n n ℝ) =
      mvfderiv (Matrix.specialUnitaryGroup.model n ℝ)
        (Subtype.val : Matrix.specialOrthogonalGroup n ℝ → Matrix n n ℝ) 1 ξ := by
  rw [specialOrthogonalGroupLieAlgebraLieEquivSo, ← LieEquiv.coe_toLinearEquiv,
    LieEquiv.toLinearEquiv_ofBijective, LinearEquiv.ofBijective_apply,
    coe_specialOrthogonalLieAlgebraMap_apply]

/-- Canonical Lie-algebra isomorphism identifying left-invariant derivations on
`Matrix.specialOrthogonalGroup n ℝ` with `LieAlgebra.Orthogonal.so n ℝ`. -/
def specialOrthogonalLieEquivSo :
    LeftInvariantDerivation (Matrix.specialUnitaryGroup.model n ℝ)
        (Matrix.specialOrthogonalGroup n ℝ) ≃ₗ⁅ℝ⁆
      _root_.LieAlgebra.Orthogonal.so n ℝ :=
  (leftInvariantDerivationLieEquivGroupLieAlgebra
    (I := Matrix.specialUnitaryGroup.model n ℝ) (G := Matrix.specialOrthogonalGroup n ℝ)
    BoundarylessManifold.isInteriorPoint).trans (specialOrthogonalGroupLieAlgebraLieEquivSo n)

/-- Underlying matrix value of `Matrix.specialOrthogonalLieEquivSo`. -/
@[simp]
theorem coe_specialOrthogonalLieEquivSo_apply
    (X : LeftInvariantDerivation (Matrix.specialUnitaryGroup.model n ℝ)
      (Matrix.specialOrthogonalGroup n ℝ)) :
    (specialOrthogonalLieEquivSo n X : Matrix n n ℝ) =
      (specialOrthogonalGroupLieAlgebraLieEquivSo n
        (leftInvariantDerivationLieEquivGroupLieAlgebra
          (I := Matrix.specialUnitaryGroup.model n ℝ) (G := Matrix.specialOrthogonalGroup n ℝ)
          BoundarylessManifold.isInteriorPoint X) : Matrix n n ℝ) := by
  simp only [specialOrthogonalLieEquivSo, LieEquiv.trans_apply]

private theorem groupLieAlgebraMap_toUnitsSmoothHom
    (ξ : GroupLieAlgebra (Matrix.specialUnitaryGroup.model n ℝ)
      (Matrix.specialOrthogonalGroup n ℝ)) :
    ((Matrix.specialUnitaryGroup.toUnitsSmoothHom n ℝ).toMonoidHom.groupLieAlgebraMap
        (Matrix.specialUnitaryGroup.model n ℝ) 𝓘(ℝ, Matrix n n ℝ) ξ : Matrix n n ℝ) =
      (specialOrthogonalGroupLieAlgebraLieEquivSo n ξ : Matrix n n ℝ) := by
  rw [coe_specialOrthogonalGroupLieAlgebraLieEquivSo_apply,
    ← coe_specialOrthogonalLieAlgebraMap_apply]
  exact groupLieAlgebraMap_toUnitsSmoothHom_eq_map n ξ

private theorem coe_mulInvariantExp_units (A : Matrix n n ℝ) :
    ((mulInvariantExp (I := 𝓘(ℝ, Matrix n n ℝ)) (G := (Matrix n n ℝ)ˣ) A : (Matrix n n ℝ)ˣ) :
        Matrix n n ℝ) =
      NormedSpace.exp A := by
  have h := congrArg
    (fun φ : ContinuousMonoidHom (Multiplicative ℝ) (Matrix n n ℝ)ˣ ↦
      ((φ (Multiplicative.ofAdd (1 : ℝ)) : (Matrix n n ℝ)ˣ) : Matrix n n ℝ))
    (mulInvariantOneParameterSubgroup_eq_expUnitHom A)
  have h1 := mulInvariantOneParameterSubgroup_apply
    (I := 𝓘(ℝ, Matrix n n ℝ)) (G := (Matrix n n ℝ)ˣ) A (1 : ℝ)
  have h2 := mulInvariantExp_eq_mulInvariantIntegralCurve
    (I := 𝓘(ℝ, Matrix n n ℝ)) (G := (Matrix n n ℝ)ˣ) A
  rw [← h2] at h1
  rw [h1] at h
  simpa only [TauCeti.expUnitHom_apply, one_smul, TauCeti.expUnit_coe] using h

/-- Coercing `mulInvariantExp (t • v)` on `Matrix.specialOrthogonalGroup n ℝ` gives
`NormedSpace.exp` of its scaled `so n ℝ` coordinate. -/
theorem coe_mulInvariantExp_specialOrthogonal_smul
    (v : GroupLieAlgebra (Matrix.specialUnitaryGroup.model n ℝ)
      (Matrix.specialOrthogonalGroup n ℝ)) (t : ℝ) :
    ((mulInvariantExp (I := Matrix.specialUnitaryGroup.model n ℝ) (t • v) :
        Matrix.specialOrthogonalGroup n ℝ) : Matrix n n ℝ) =
      NormedSpace.exp (t • (specialOrthogonalGroupLieAlgebraLieEquivSo n v : Matrix n n ℝ)) := by
  let φ := Matrix.specialUnitaryGroup.toUnitsSmoothHom n ℝ
  have h := congrArg Units.val (φ.map_mulInvariantExp (t • v))
  rw [Matrix.specialUnitaryGroup.val_toUnitsSmoothHom_apply] at h
  have hsmul :
      (φ.toMonoidHom.groupLieAlgebraMap (Matrix.specialUnitaryGroup.model n ℝ)
          𝓘(ℝ, Matrix n n ℝ) (t • v) : Matrix n n ℝ) =
        t • (specialOrthogonalGroupLieAlgebraLieEquivSo n v : Matrix n n ℝ) := by
    rw [map_smul]
    exact congrArg (t • ·) (groupLieAlgebraMap_toUnitsSmoothHom n v)
  exact h.trans ((coe_mulInvariantExp_units n _).trans (congrArg NormedSpace.exp hsmul))

/-- Coercing `mulInvariantExp v` on `Matrix.specialOrthogonalGroup n ℝ` gives `NormedSpace.exp` of
its `so n ℝ` coordinate. -/
theorem coe_mulInvariantExp_specialOrthogonal
    (v : GroupLieAlgebra (Matrix.specialUnitaryGroup.model n ℝ)
      (Matrix.specialOrthogonalGroup n ℝ)) :
    ((mulInvariantExp (I := Matrix.specialUnitaryGroup.model n ℝ) v :
        Matrix.specialOrthogonalGroup n ℝ) : Matrix n n ℝ) =
      NormedSpace.exp (specialOrthogonalGroupLieAlgebraLieEquivSo n v : Matrix n n ℝ) := by
  simpa only [one_smul] using coe_mulInvariantExp_specialOrthogonal_smul n v 1

/-- Evaluating `mulInvariantExp` on `(specialOrthogonalGroupLieAlgebraLieEquivSo n).symm A` yields
the matrix exponential `NormedSpace.exp A`. -/
theorem coe_mulInvariantExp_specialOrthogonalGroupLieAlgebraLieEquivSo_symm
    (A : _root_.LieAlgebra.Orthogonal.so n ℝ) :
    ((mulInvariantExp (I := Matrix.specialUnitaryGroup.model n ℝ)
        ((specialOrthogonalGroupLieAlgebraLieEquivSo n).symm A) :
        Matrix.specialOrthogonalGroup n ℝ) : Matrix n n ℝ) =
      NormedSpace.exp (A : Matrix n n ℝ) := by
  rw [coe_mulInvariantExp_specialOrthogonal, LieEquiv.apply_symm_apply]

/-- Coercing the Lie-group exponential `lieExp (t • X)` of `Matrix.specialOrthogonalGroup n ℝ`
recovers the matrix exponential `NormedSpace.exp (t • A)` of its `so n ℝ` coordinate `A`. -/
theorem coe_lieExp_specialOrthogonal_smul
    (X : LeftInvariantDerivation (Matrix.specialUnitaryGroup.model n ℝ)
      (Matrix.specialOrthogonalGroup n ℝ)) (t : ℝ) :
    ((lieExp (t • X) : Matrix.specialOrthogonalGroup n ℝ) : Matrix n n ℝ) =
      NormedSpace.exp (t • (specialOrthogonalLieEquivSo n X : Matrix n n ℝ)) := by
  rw [lieExp_eq_mulInvariantExp,
    ← leftInvariantDerivationLieEquivGroupLieAlgebra_apply BoundarylessManifold.isInteriorPoint,
    map_smul, coe_mulInvariantExp_specialOrthogonal_smul, coe_specialOrthogonalLieEquivSo_apply]

/-- Coercing `lieExp X` in `Matrix.specialOrthogonalGroup n ℝ` gives `NormedSpace.exp` of its
`so n ℝ` coordinate. -/
theorem coe_lieExp_specialOrthogonal
    (X : LeftInvariantDerivation (Matrix.specialUnitaryGroup.model n ℝ)
      (Matrix.specialOrthogonalGroup n ℝ)) :
    ((lieExp X : Matrix.specialOrthogonalGroup n ℝ) : Matrix n n ℝ) =
      NormedSpace.exp (specialOrthogonalLieEquivSo n X : Matrix n n ℝ) := by
  simpa only [one_smul] using coe_lieExp_specialOrthogonal_smul n X 1

/-- Evaluating `lieExp` on `(specialOrthogonalLieEquivSo n).symm A` yields the matrix exponential
`NormedSpace.exp A`. -/
theorem coe_lieExp_specialOrthogonalLieEquivSo_symm (A : _root_.LieAlgebra.Orthogonal.so n ℝ) :
    ((lieExp ((specialOrthogonalLieEquivSo n).symm A) : Matrix.specialOrthogonalGroup n ℝ) :
        Matrix n n ℝ) =
      NormedSpace.exp (A : Matrix n n ℝ) := by
  rw [coe_lieExp_specialOrthogonal, LieEquiv.apply_symm_apply]

/-- Vector-valued manifold differential at `1 ∈ SO(n)` of coerced left translation
`h ↦ (g * h : Matrix n n ℝ)` equals left matrix multiplication `(g : Matrix n n ℝ) * A`. -/
theorem coe_mvfderiv_mul_left_one_specialOrthogonal
    (g : Matrix.specialOrthogonalGroup n ℝ)
    (v : GroupLieAlgebra (Matrix.specialUnitaryGroup.model n ℝ)
      (Matrix.specialOrthogonalGroup n ℝ)) :
    mvfderiv (Matrix.specialUnitaryGroup.model n ℝ)
        (fun h : Matrix.specialOrthogonalGroup n ℝ ↦ ((g * h : Matrix.specialOrthogonalGroup n ℝ) :
          Matrix n n ℝ)) 1 v =
      (g : Matrix n n ℝ) * (specialOrthogonalGroupLieAlgebraLieEquivSo n v : Matrix n n ℝ) := by
  let L : Matrix n n ℝ →L[ℝ] Matrix n n ℝ :=
    ContinuousLinearMap.mul ℝ (Matrix n n ℝ) (g : Matrix n n ℝ)
  have hfun :
      (fun h : Matrix.specialOrthogonalGroup n ℝ ↦
          ((g * h : Matrix.specialOrthogonalGroup n ℝ) : Matrix n n ℝ)) =
        L ∘ (Subtype.val : Matrix.specialOrthogonalGroup n ℝ → Matrix n n ℝ) := by
    funext h
    rfl
  rw [hfun,
    L.mvfderiv_comp_apply (Matrix.specialUnitaryGroup.contMDiff_val.mdifferentiableAt (by simp)) v,
    ← coe_specialOrthogonalGroupLieAlgebraLieEquivSo_apply]
  rfl

/-- Vector-valued manifold differential of ambient matrix coercion
`Subtype.val : SO(n) → Matrix n n ℝ` along a left-invariant vector field
`mulInvariantVectorField v g` equals left matrix multiplication `(g : Matrix n n ℝ) * A` by the
skew-symmetric coordinate `A` of `v`. -/
theorem coe_mvfderiv_subtypeVal_specialOrthogonal
    (g : Matrix.specialOrthogonalGroup n ℝ)
    (v : GroupLieAlgebra (Matrix.specialUnitaryGroup.model n ℝ)
      (Matrix.specialOrthogonalGroup n ℝ)) :
    mvfderiv (Matrix.specialUnitaryGroup.model n ℝ)
        (Subtype.val : Matrix.specialOrthogonalGroup n ℝ → Matrix n n ℝ) g
        (mulInvariantVectorField v g) =
      (g : Matrix n n ℝ) * (specialOrthogonalGroupLieAlgebraLieEquivSo n v : Matrix n n ℝ) := by
  have hmul : MDifferentiableAt (Matrix.specialUnitaryGroup.model n ℝ)
      (Matrix.specialUnitaryGroup.model n ℝ)
      (fun h : Matrix.specialOrthogonalGroup n ℝ ↦ g * h) 1 :=
    (contMDiff_mul_left (I := Matrix.specialUnitaryGroup.model n ℝ)
      (G := Matrix.specialOrthogonalGroup n ℝ) (n := ∞)).mdifferentiableAt (by simp)
  have hval : MDifferentiableAt (Matrix.specialUnitaryGroup.model n ℝ) 𝓘(ℝ, Matrix n n ℝ)
      (Subtype.val : Matrix.specialOrthogonalGroup n ℝ → Matrix n n ℝ) g :=
    Matrix.specialUnitaryGroup.contMDiff_val.mdifferentiableAt (by simp)
  have hcomp := mvfderiv_comp_apply_of_eq (I := Matrix.specialUnitaryGroup.model n ℝ)
    (I' := Matrix.specialUnitaryGroup.model n ℝ) (x := (1 : Matrix.specialOrthogonalGroup n ℝ))
    hval hmul (mul_one g) v
  rw [← GroupLieAlgebra.mulInvariantVectorField_apply] at hcomp
  exact hcomp.symm.trans (coe_mvfderiv_mul_left_one_specialOrthogonal n g v)

/-- Directional derivative along a left-invariant vector field `mulInvariantVectorField v g` of the
restriction `R ↦ Φ R.1` of a differentiable ambient map `Φ : Matrix n n ℝ → E` to `SO(n)`. -/
theorem mvfderiv_comp_subtypeVal_specialOrthogonal
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : Matrix n n ℝ → E} (g : Matrix.specialOrthogonalGroup n ℝ)
    (hΦ : DifferentiableAt ℝ Φ (g : Matrix n n ℝ))
    (v : GroupLieAlgebra (Matrix.specialUnitaryGroup.model n ℝ)
      (Matrix.specialOrthogonalGroup n ℝ)) :
    mvfderiv (Matrix.specialUnitaryGroup.model n ℝ)
        (fun R : Matrix.specialOrthogonalGroup n ℝ ↦ Φ R.val) g (mulInvariantVectorField v g) =
      fderiv ℝ Φ (g : Matrix n n ℝ)
        ((g : Matrix n n ℝ) * (specialOrthogonalGroupLieAlgebraLieEquivSo n v : Matrix n n ℝ)) := by
  rw [show (fun R : Matrix.specialOrthogonalGroup n ℝ ↦ Φ R.val) = Φ ∘ Subtype.val from rfl,
    TauCeti.mvfderiv_comp_apply_of_differentiableAt hΦ
      (Matrix.specialUnitaryGroup.contMDiff_val.mdifferentiableAt (by simp)),
    coe_mvfderiv_subtypeVal_specialOrthogonal]

/-- Directional derivative along the left-invariant vector field generated by `A : so n ℝ` of the
restriction `R ↦ Φ R.1` of a differentiable ambient map `Φ : Matrix n n ℝ → E` to `SO(n)`. -/
theorem mvfderiv_comp_subtypeVal_symm_specialOrthogonal
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : Matrix n n ℝ → E} (g : Matrix.specialOrthogonalGroup n ℝ)
    (hΦ : DifferentiableAt ℝ Φ (g : Matrix n n ℝ))
    (A : _root_.LieAlgebra.Orthogonal.so n ℝ) :
    mvfderiv (Matrix.specialUnitaryGroup.model n ℝ)
        (fun R : Matrix.specialOrthogonalGroup n ℝ ↦ Φ R.val) g
        (mulInvariantVectorField
          ((specialOrthogonalGroupLieAlgebraLieEquivSo n).symm A) g) =
      fderiv ℝ Φ (g : Matrix n n ℝ) ((g : Matrix n n ℝ) * (A : Matrix n n ℝ)) := by
  rw [mvfderiv_comp_subtypeVal_specialOrthogonal n g hΦ, LieEquiv.apply_symm_apply]

/-- The tangent adjoint action `tangentAd g v` on `GroupLieAlgebra` of
`Matrix.specialOrthogonalGroup n ℝ` corresponds in `so n ℝ` to orthogonal matrix conjugation
`g * A * gᵀ`. -/
theorem coe_specialOrthogonalGroupLieAlgebraLieEquivSo_tangentAd
    (g : Matrix.specialOrthogonalGroup n ℝ)
    (v : GroupLieAlgebra (Matrix.specialUnitaryGroup.model n ℝ)
      (Matrix.specialOrthogonalGroup n ℝ)) :
    (specialOrthogonalGroupLieAlgebraLieEquivSo n (tangentAd g v) : Matrix n n ℝ) =
      (g : Matrix n n ℝ) * (specialOrthogonalGroupLieAlgebraLieEquivSo n v : Matrix n n ℝ) *
        (g : Matrix n n ℝ)ᵀ := by
  rw [← groupLieAlgebraMap_toUnitsSmoothHom, ← groupLieAlgebraMap_toUnitsSmoothHom,
    tangentAd_apply, MonoidHom.groupLieAlgebraMap_adjointContinuousLinearMap,
    ← tangentAd_apply]
  refine (Lie.tangentAd_units _ _).trans ?_
  rw [← map_inv, ContMDiffMonoidMorphism.coe_toMonoidHom,
    Matrix.specialUnitaryGroup.val_toUnitsSmoothHom_apply,
    Matrix.specialUnitaryGroup.val_toUnitsSmoothHom_apply, ← Matrix.star_eq_inv,
    Matrix.specialUnitaryGroup.coe_star, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial]

/-- The continuous-linear adjoint operator `adjointContinuousLinearMap g v` on `GroupLieAlgebra` of
`Matrix.specialOrthogonalGroup n ℝ` corresponds in `so n ℝ` to `g * A * gᵀ`. -/
theorem coe_specialOrthogonalGroupLieAlgebraLieEquivSo_adjointContinuousLinearMap
    (g : Matrix.specialOrthogonalGroup n ℝ)
    (v : GroupLieAlgebra (Matrix.specialUnitaryGroup.model n ℝ)
      (Matrix.specialOrthogonalGroup n ℝ)) :
    (specialOrthogonalGroupLieAlgebraLieEquivSo n
        (adjointContinuousLinearMap (I := Matrix.specialUnitaryGroup.model n ℝ) g v) :
        Matrix n n ℝ) =
      (g : Matrix n n ℝ) * (specialOrthogonalGroupLieAlgebraLieEquivSo n v : Matrix n n ℝ) *
        (g : Matrix n n ℝ)ᵀ := by
  rw [← tangentAd_apply, coe_specialOrthogonalGroupLieAlgebraLieEquivSo_tangentAd]

/-- The group adjoint action `Ad g X` on `Matrix.specialOrthogonalGroup n ℝ` corresponds in
`so n ℝ` to orthogonal matrix conjugation `g * A * gᵀ`. -/
theorem coe_specialOrthogonalLieEquivSo_Ad
    (g : Matrix.specialOrthogonalGroup n ℝ)
    (X : LeftInvariantDerivation (Matrix.specialUnitaryGroup.model n ℝ)
      (Matrix.specialOrthogonalGroup n ℝ)) :
    (specialOrthogonalLieEquivSo n (Ad g X) : Matrix n n ℝ) =
      (g : Matrix n n ℝ) * (specialOrthogonalLieEquivSo n X : Matrix n n ℝ) *
        (g : Matrix n n ℝ)ᵀ := by
  rw [coe_specialOrthogonalLieEquivSo_apply, coe_specialOrthogonalLieEquivSo_apply,
    leftInvariantDerivationLieEquivGroupLieAlgebra_Ad,
    coe_specialOrthogonalGroupLieAlgebraLieEquivSo_tangentAd]

/-- Dimension of the Lie algebra `LeftInvariantDerivation` of
`Matrix.specialOrthogonalGroup n ℝ`. -/
theorem finrank_leftInvariantDerivation_specialOrthogonalGroup :
    Module.finrank ℝ
        (LeftInvariantDerivation (Matrix.specialUnitaryGroup.model n ℝ)
          (Matrix.specialOrthogonalGroup n ℝ)) =
      (Fintype.card n).choose 2 := by
  rw [(specialOrthogonalLieEquivSo n).toLinearEquiv.finrank_eq]
  exact PaperLib.LieAlgebra.Orthogonal.finrank_so_of_isUnit_two (IsUnit.mk0 (2 : ℝ) two_ne_zero)

/-- Dimension of the tangent Lie algebra `GroupLieAlgebra` of
`Matrix.specialOrthogonalGroup n ℝ`. -/
theorem finrank_groupLieAlgebra_specialOrthogonalGroup :
    Module.finrank ℝ
        (GroupLieAlgebra (Matrix.specialUnitaryGroup.model n ℝ)
          (Matrix.specialOrthogonalGroup n ℝ)) =
      (Fintype.card n).choose 2 := by
  rw [(specialOrthogonalGroupLieAlgebraLieEquivSo n).toLinearEquiv.finrank_eq]
  exact PaperLib.LieAlgebra.Orthogonal.finrank_so_of_isUnit_two (IsUnit.mk0 (2 : ℝ) two_ne_zero)

/-- Explicit formula for the Killing form on `LeftInvariantDerivation` of `SO(n)`. -/
theorem killingForm_leftInvariantDerivation_specialOrthogonalGroup
    (X Y : LeftInvariantDerivation (Matrix.specialUnitaryGroup.model n ℝ)
      (Matrix.specialOrthogonalGroup n ℝ)) :
    killingForm ℝ
        (LeftInvariantDerivation (Matrix.specialUnitaryGroup.model n ℝ)
          (Matrix.specialOrthogonalGroup n ℝ)) X Y =
      ((Fintype.card n : ℝ) - 2) *
        ((specialOrthogonalLieEquivSo n X : Matrix n n ℝ) *
          (specialOrthogonalLieEquivSo n Y : Matrix n n ℝ)).trace := by
  have htr : killingForm ℝ (_root_.LieAlgebra.Orthogonal.so n ℝ)
      (specialOrthogonalLieEquivSo n X) (specialOrthogonalLieEquivSo n Y) =
      killingForm ℝ (LeftInvariantDerivation (Matrix.specialUnitaryGroup.model n ℝ)
        (Matrix.specialOrthogonalGroup n ℝ)) X Y :=
    _root_.LieAlgebra.killingForm_of_equiv_apply (specialOrthogonalLieEquivSo n) X Y
  rw [← htr]
  exact TauCeti.killingForm_so_apply (specialOrthogonalLieEquivSo n X)
    (specialOrthogonalLieEquivSo n Y)

/-- Explicit formula for the Killing form on `GroupLieAlgebra` of `SO(n)`. -/
theorem killingForm_groupLieAlgebra_specialOrthogonalGroup
    (u v : GroupLieAlgebra (Matrix.specialUnitaryGroup.model n ℝ)
      (Matrix.specialOrthogonalGroup n ℝ)) :
    killingForm ℝ
        (GroupLieAlgebra (Matrix.specialUnitaryGroup.model n ℝ)
          (Matrix.specialOrthogonalGroup n ℝ)) u v =
      ((Fintype.card n : ℝ) - 2) *
        ((specialOrthogonalGroupLieAlgebraLieEquivSo n u : Matrix n n ℝ) *
          (specialOrthogonalGroupLieAlgebraLieEquivSo n v : Matrix n n ℝ)).trace := by
  have htr : killingForm ℝ (_root_.LieAlgebra.Orthogonal.so n ℝ)
      (specialOrthogonalGroupLieAlgebraLieEquivSo n u)
      (specialOrthogonalGroupLieAlgebraLieEquivSo n v) =
      killingForm ℝ (GroupLieAlgebra (Matrix.specialUnitaryGroup.model n ℝ)
        (Matrix.specialOrthogonalGroup n ℝ)) u v :=
    _root_.LieAlgebra.killingForm_of_equiv_apply (specialOrthogonalGroupLieAlgebraLieEquivSo n) u v
  rw [← htr]
  exact TauCeti.killingForm_so_apply (specialOrthogonalGroupLieAlgebraLieEquivSo n u)
    (specialOrthogonalGroupLieAlgebraLieEquivSo n v)

/-- For `3 ≤ Fintype.card n`, the Killing form on `LeftInvariantDerivation` of `SO(n)` is strictly
negative-definite. -/
theorem killingForm_specialOrthogonal_self_neg (hn : 3 ≤ Fintype.card n)
    (X : LeftInvariantDerivation (Matrix.specialUnitaryGroup.model n ℝ)
      (Matrix.specialOrthogonalGroup n ℝ)) (hX : X ≠ 0) :
    killingForm ℝ
        (LeftInvariantDerivation (Matrix.specialUnitaryGroup.model n ℝ)
          (Matrix.specialOrthogonalGroup n ℝ)) X X < 0 := by
  rw [killingForm_leftInvariantDerivation_specialOrthogonalGroup]
  set A := specialOrthogonalLieEquivSo n X
  have hA_ne : (A : Matrix n n ℝ) ≠ 0 := by
    intro h0
    apply hX
    apply (specialOrthogonalLieEquivSo n).injective
    rw [map_zero]
    exact Subtype.ext h0
  have hskew : (A : Matrix n n ℝ)ᵀ = -(A : Matrix n n ℝ) :=
    (_root_.LieAlgebra.Orthogonal.mem_so n ℝ _).mp A.property
  have htr : ((A : Matrix n n ℝ) * (A : Matrix n n ℝ)).trace =
      -((A : Matrix n n ℝ)ᵀ * (A : Matrix n n ℝ)).trace := by
    calc
      ((A : Matrix n n ℝ) * (A : Matrix n n ℝ)).trace
          = (-((A : Matrix n n ℝ)ᵀ * (A : Matrix n n ℝ))).trace := by
            rw [hskew, neg_mul, neg_neg]
      _ = -((A : Matrix n n ℝ)ᵀ * (A : Matrix n n ℝ)).trace := trace_neg _
  rw [htr]
  have hpos1 : 0 < (Fintype.card n : ℝ) - 2 := by
    have : (3 : ℝ) ≤ Fintype.card n := by exact_mod_cast hn
    linarith
  have hpos2 : 0 < ((A : Matrix n n ℝ)ᵀ * (A : Matrix n n ℝ)).trace :=
    trace_transpose_mul_self_pos hA_ne
  nlinarith

/-- For `3 ≤ Fintype.card n`, the Killing form on `GroupLieAlgebra` of `SO(n)` is strictly
negative-definite. -/
theorem killingForm_groupLieAlgebra_specialOrthogonal_self_neg (hn : 3 ≤ Fintype.card n)
    (v : GroupLieAlgebra (Matrix.specialUnitaryGroup.model n ℝ)
      (Matrix.specialOrthogonalGroup n ℝ)) (hv : v ≠ 0) :
    killingForm ℝ
        (GroupLieAlgebra (Matrix.specialUnitaryGroup.model n ℝ)
          (Matrix.specialOrthogonalGroup n ℝ)) v v < 0 := by
  let e := leftInvariantDerivationLieEquivGroupLieAlgebra
    (I := Matrix.specialUnitaryGroup.model n ℝ) (G := Matrix.specialOrthogonalGroup n ℝ)
    BoundarylessManifold.isInteriorPoint
  have htr : killingForm ℝ (GroupLieAlgebra (Matrix.specialUnitaryGroup.model n ℝ)
      (Matrix.specialOrthogonalGroup n ℝ)) (e (e.symm v)) (e (e.symm v)) =
      killingForm ℝ (LeftInvariantDerivation (Matrix.specialUnitaryGroup.model n ℝ)
        (Matrix.specialOrthogonalGroup n ℝ)) (e.symm v) (e.symm v) :=
    _root_.LieAlgebra.killingForm_of_equiv_apply e (e.symm v) (e.symm v)
  rw [e.apply_symm_apply] at htr
  rw [htr]
  exact killingForm_specialOrthogonal_self_neg n hn (e.symm v)
    ((map_ne_zero_iff e.symm e.symm.injective).mpr hv)

/-- For `3 ≤ Fintype.card n`, the Lie algebra of `Matrix.specialOrthogonalGroup n ℝ` has
nondegenerate Killing form (`IsKilling`). -/
theorem isKilling_leftInvariantDerivation_specialOrthogonalGroup (hn : 3 ≤ Fintype.card n) :
    _root_.LieAlgebra.IsKilling ℝ
      (LeftInvariantDerivation (Matrix.specialUnitaryGroup.model n ℝ)
        (Matrix.specialOrthogonalGroup n ℝ)) := by
  rw [TauCeti.isKilling_iff_killingForm_nondegenerate]
  refine ⟨fun X hX ↦ ?_, fun X hX ↦ ?_⟩
  · by_contra hne
    linarith [killingForm_specialOrthogonal_self_neg n hn X hne, hX X]
  · by_contra hne
    linarith [killingForm_specialOrthogonal_self_neg n hn X hne, hX X]

/-- For `3 ≤ Fintype.card n`, the Lie algebra of `Matrix.specialOrthogonalGroup n ℝ` has trivial
solvable radical. -/
theorem hasTrivialRadical_leftInvariantDerivation_specialOrthogonalGroup
    (hn : 3 ≤ Fintype.card n) :
    _root_.LieAlgebra.HasTrivialRadical ℝ
      (LeftInvariantDerivation (Matrix.specialUnitaryGroup.model n ℝ)
        (Matrix.specialOrthogonalGroup n ℝ)) := by
  have _ : Module.Finite ℝ (LeftInvariantDerivation (Matrix.specialUnitaryGroup.model n ℝ)
      (Matrix.specialOrthogonalGroup n ℝ)) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  have _ := isKilling_leftInvariantDerivation_specialOrthogonalGroup n hn
  infer_instance

/-- For `3 ≤ Fintype.card n`, the Lie algebra of `Matrix.specialOrthogonalGroup n ℝ` is
semisimple. -/
theorem isSemisimple_leftInvariantDerivation_specialOrthogonalGroup (hn : 3 ≤ Fintype.card n) :
    _root_.LieAlgebra.IsSemisimple ℝ
      (LeftInvariantDerivation (Matrix.specialUnitaryGroup.model n ℝ)
        (Matrix.specialOrthogonalGroup n ℝ)) := by
  have _ : Module.Finite ℝ (LeftInvariantDerivation (Matrix.specialUnitaryGroup.model n ℝ)
      (Matrix.specialOrthogonalGroup n ℝ)) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  have _ := isKilling_leftInvariantDerivation_specialOrthogonalGroup n hn
  infer_instance

/-- For `3 ≤ Fintype.card n`, the Lie algebra of `Matrix.specialOrthogonalGroup n ℝ` has trivial
center. -/
theorem center_leftInvariantDerivation_specialOrthogonalGroup_eq_bot (hn : 3 ≤ Fintype.card n) :
    _root_.LieAlgebra.center ℝ
        (LeftInvariantDerivation (Matrix.specialUnitaryGroup.model n ℝ)
          (Matrix.specialOrthogonalGroup n ℝ)) = ⊥ := by
  rw [LieSubmodule.eq_bot_iff]
  intro X hX
  by_contra hne
  have hneg := killingForm_specialOrthogonal_self_neg n hn X hne
  have had0 : (_root_.LieAlgebra.ad ℝ
      (LeftInvariantDerivation (Matrix.specialUnitaryGroup.model n ℝ)
        (Matrix.specialOrthogonalGroup n ℝ)) X :
      Module.End ℝ (LeftInvariantDerivation (Matrix.specialUnitaryGroup.model n ℝ)
        (Matrix.specialOrthogonalGroup n ℝ))) = 0 := by
    ext Y
    simp only [_root_.LieAlgebra.ad_apply, LinearMap.zero_apply]
    rw [← lie_skew, hX Y, neg_zero]
  have h0 : killingForm ℝ
      (LeftInvariantDerivation (Matrix.specialUnitaryGroup.model n ℝ)
        (Matrix.specialOrthogonalGroup n ℝ)) X X = 0 := by
    rw [killingForm_apply_apply, had0, LinearMap.zero_comp, map_zero]
  linarith

/-- For `3 ≤ Fintype.card n`, `Matrix.specialOrthogonalGroup n ℝ` has finite center. -/
theorem finite_center_specialOrthogonalGroup (hn : 3 ≤ Fintype.card n) :
    Finite (Subgroup.center (Matrix.specialOrthogonalGroup n ℝ)) :=
  finite_center_of_center_eq_bot
    (center_leftInvariantDerivation_specialOrthogonalGroup_eq_bot n hn)

/-- Concrete base case `n = Fin 2`: the Lie algebra of `SO(2)` has dimension `1`. -/
theorem finrank_groupLieAlgebra_specialOrthogonalGroup_fin_two :
    Module.finrank ℝ
        (GroupLieAlgebra (Matrix.specialUnitaryGroup.model (Fin 2) ℝ)
          (Matrix.specialOrthogonalGroup (Fin 2) ℝ)) = 1 := by
  rw [finrank_groupLieAlgebra_specialOrthogonalGroup, Fintype.card_fin]
  decide

/-- Sharpness at `n = Fin 2`: `SO(2)` is commutative (`IsMulCommutative`). -/
theorem isMulCommutative_specialOrthogonalGroup_fin_two :
    IsMulCommutative (Matrix.specialOrthogonalGroup (Fin 2) ℝ) := by
  let e : Matrix.specialOrthogonalGroup (Fin 2) ℝ ≃ₜ* Circle :=
    (QuadraticMap.matrixSpecialOrthogonalContinuousMulEquivRealCliffordForm 2).trans
      _root_.CliffordAlgebra.realCliffordSpecialOrthogonalTwoContinuousMulEquivCircle
  exact ⟨⟨fun a b ↦ e.injective (by rw [map_mul, map_mul, mul_comm])⟩⟩

/-- Sharpness at `n = Fin 2`: the Killing form on `Lie(SO(2))` vanishes identically despite
`finrank = 1`, showing that `3 ≤ Fintype.card n` in `killingForm_specialOrthogonal_self_neg`
cannot be relaxed to `2 ≤ Fintype.card n`. -/
theorem killingForm_specialOrthogonal_fin_two_eq_zero
    (X Y : LeftInvariantDerivation (Matrix.specialUnitaryGroup.model (Fin 2) ℝ)
      (Matrix.specialOrthogonalGroup (Fin 2) ℝ)) :
    killingForm ℝ
        (LeftInvariantDerivation (Matrix.specialUnitaryGroup.model (Fin 2) ℝ)
          (Matrix.specialOrthogonalGroup (Fin 2) ℝ)) X Y = 0 := by
  rw [killingForm_leftInvariantDerivation_specialOrthogonalGroup, Fintype.card_fin]
  norm_num

/-- Sharpness at `n = Fin 2`: `-1` is a non-identity central element of `SO(2)`. -/
theorem neg_one_mem_center_specialOrthogonal_fin_two :
    ∃ g : Matrix.specialOrthogonalGroup (Fin 2) ℝ,
      g ∈ Subgroup.center (Matrix.specialOrthogonalGroup (Fin 2) ℝ) ∧ g ≠ 1 := by
  have hmem : (-1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := by
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
    simp [Matrix.det_neg]
  let g : Matrix.specialOrthogonalGroup (Fin 2) ℝ := ⟨-1, hmem⟩
  refine ⟨g, ?_, ?_⟩
  · rw [Subgroup.mem_center_iff]
    intro h
    exact Subtype.ext (by simp [g])
  · intro h
    have h00 := congrArg (fun x : Matrix.specialOrthogonalGroup (Fin 2) ℝ ↦
      (x : Matrix (Fin 2) (Fin 2) ℝ) 0 0) h
    simp [g] at h00
    linarith

/-- Concrete `SO(3)` base case: the Lie algebra of `SO(3)` has dimension `3`. -/
theorem finrank_groupLieAlgebra_specialOrthogonalGroup_fin_three :
    Module.finrank ℝ
        (GroupLieAlgebra (Matrix.specialUnitaryGroup.model (Fin 3) ℝ)
          (Matrix.specialOrthogonalGroup (Fin 3) ℝ)) = 3 := by
  rw [finrank_groupLieAlgebra_specialOrthogonalGroup, Fintype.card_fin]
  decide

/-- Concrete `SO(3)` evaluation witness: on the nonzero generator corresponding to
`PaperLib.LieAlgebra.Orthogonal.skewSingle 0 1 ∈ so (Fin 3) ℝ`, the Killing form evaluates to
`-2 < 0`. -/
theorem killingForm_specialOrthogonal_fin_three_skewSingle :
    let X := (specialOrthogonalLieEquivSo (Fin 3)).symm
      (PaperLib.LieAlgebra.Orthogonal.skewSingle (0 : Fin 3) 1)
    X ≠ 0 ∧
      killingForm ℝ
          (LeftInvariantDerivation (Matrix.specialUnitaryGroup.model (Fin 3) ℝ)
            (Matrix.specialOrthogonalGroup (Fin 3) ℝ)) X X = -2 := by
  intro X
  have hskew_ne : PaperLib.LieAlgebra.Orthogonal.skewSingle (R := ℝ) (0 : Fin 3) 1 ≠ 0 := by
    intro h0
    have h01 := congrArg (fun M : _root_.LieAlgebra.Orthogonal.so (Fin 3) ℝ ↦
      (M : Matrix (Fin 3) (Fin 3) ℝ) 0 1) h0
    simp [PaperLib.LieAlgebra.Orthogonal.skewSingle_apply] at h01
  have hX_ne : X ≠ 0 :=
    (map_ne_zero_iff (specialOrthogonalLieEquivSo (Fin 3)).symm
      (specialOrthogonalLieEquivSo (Fin 3)).symm.injective).mpr hskew_ne
  refine ⟨hX_ne, ?_⟩
  rw [killingForm_leftInvariantDerivation_specialOrthogonalGroup, Fintype.card_fin]
  dsimp [X]
  rw [LieEquiv.apply_symm_apply, PaperLib.LieAlgebra.Orthogonal.val_skewSingle]
  simp [Matrix.trace, Fin.sum_univ_three, Matrix.mul_apply, Matrix.single]
  norm_num

end SpecialOrthogonalLieAlgebra

end Matrix
