module

public import PaperLib.Geometry.Lie.Exponential.Basic
public import TauCeti.Geometry.Lie.Exponential.Derivative.Formula
public import TauCeti.Geometry.Lie.Exponential.LocalInverse
public import TauCeti.Geometry.Lie.RightInvariantVectorField
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic

/-!
# Differentials of `lieExp`, `lieLog`, and the Local BCH Product

This module establishes the right-trivialized differential of `lieExp`, left and right
Maurer--Cartan pullback formulas, the local diffeomorphism criterion `‖adCLM X‖ < Real.log 2`,
and the derivatives of `lieLog` and the local Baker--Campbell--Hausdorff product near the identity
under standard Lean axioms.

## Main declarations

* `LeftInvariantDerivation.hasMFDerivAt_lieExp_left`,
  `LeftInvariantDerivation.mfderiv_lieExp_left_apply`: left-trivialized differential of `lieExp`.
* `LeftInvariantDerivation.hasMFDerivAt_lieExp_right`,
  `LeftInvariantDerivation.mfderiv_lieExp_right_apply`: right-trivialized differential of `lieExp`.
* `LeftInvariantDerivation.mfderiv_inv_mul_mfderiv_lieExp`,
  `LeftInvariantDerivation.mfderiv_mul_inv_mfderiv_lieExp`: left and right Maurer--Cartan
  pullback identities.
* `LeftInvariantDerivation.isLocalDiffeomorphAt_lieExp_of_isUnit_leftDexp`,
  `LeftInvariantDerivation.isLocalDiffeomorphAt_lieExp_of_norm_lt_log_two`: local
  diffeomorphism criteria for `lieExp` away from `0`.
* `LeftInvariantDerivation.eventually_contMDiffAt_lieLog`,
  `LeftInvariantDerivation.eventually_mfderiv_lieLog_left_mulInvariantVectorField`,
  `LeftInvariantDerivation.eventually_mfderiv_lieLog_right_mulRightInvariantVectorField`:
  smoothness and differentials of `lieLog` near `1`.
* `LeftInvariantDerivation.eventually_hasDerivAt_lieLog_lieExp_smul_mul_lieExp`,
  `LeftInvariantDerivation.eventually_hasDerivAt_lieLog_lieExp_mul_lieExp_smul`: derivatives of
  the local BCH product at `0`.

## References

* Minghang Du, François Gay-Balmaz, Tianzhi Li, Donghua Shi, *Stochastic Geometrically Exact
  Beams: Continuous-Time Geometric Principles and Variational Discretizations*, arXiv:2610.14717
  (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Manifold Topology
open scoped ContDiff Manifold

namespace LeftInvariantDerivation

open NormedSpace TauCeti TauCeti.Lie

section Differentials

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [FiniteDimensional ℝ E] [LieGroup I ∞ G] [T2Space G] [BoundarylessManifold I G]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

local instance instFiniteDimensionalLeftInvDerivExpDiff :
    FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
  finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint

local instance instCompleteSpaceLeftInvDerivExpDiff :
    CompleteSpace (LeftInvariantDerivation I G) :=
  FiniteDimensional.completeSpace ℝ _

/-- Left-trivialized `HasMFDerivAt` of `lieExp` at `X`. -/
theorem hasMFDerivAt_lieExp_left (X : LeftInvariantDerivation I G) :
    HasMFDerivAt 𝓘(ℝ, LeftInvariantDerivation I G) I (lieExp (I := I) (G := G)) X
      ((mfderiv I I (lieExp (I := I) X * ·) (1 : G)).comp
        ((leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
          BoundarylessManifold.isInteriorPoint).toLinearMap.toContinuousLinearMap.comp
          ((leftDexp X).comp
            (NormedSpace.fromTangentSpace (𝕜 := ℝ) X).toContinuousLinearMap))) := by
  simpa only [leftDexp_def, adCLM_eq] using LeftInvariantDerivation.hasMFDerivAt_lieExp X

/-- Pointwise left-trivialized formula for `mfderiv` of `lieExp` at `X`. -/
theorem mfderiv_lieExp_left_apply (X Y : LeftInvariantDerivation I G) :
    mfderiv 𝓘(ℝ, LeftInvariantDerivation I G) I (lieExp (I := I) (G := G)) X
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) X).symm Y) =
      mulInvariantVectorField
        (leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
          BoundarylessManifold.isInteriorPoint (leftDexp X Y))
        (lieExp (I := I) X) := by
  simpa only [leftDexp_def, adCLM_eq] using LeftInvariantDerivation.mfderiv_lieExp_apply X Y

private lemma mfderiv_mul_right_one_eq_mulInvariantVectorField
    (g : G) (Z : LeftInvariantDerivation I G) :
    mfderiv I I (· * g) (1 : G)
        (leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
          BoundarylessManifold.isInteriorPoint Z) =
      mulInvariantVectorField
        (leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
          BoundarylessManifold.isInteriorPoint (AdCLM I g⁻¹ Z))
        g := by
  have h := TauCeti.Lie.mfderiv_mul_right_mulInvariantVectorField g (1 : G)
    (leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
      BoundarylessManifold.isInteriorPoint Z)
  rw [mulInvariantVectorField_one, one_mul] at h
  refine h.trans (congrArg (fun w ↦ mulInvariantVectorField w g) ?_)
  rw [AdCLM_apply, ← TauCeti.Lie.tangentAd_apply,
    ← _root_.leftInvariantDerivationLieEquivGroupLieAlgebra_apply,
    ← TauCeti.Lie.leftInvariantDerivationLieEquivGroupLieAlgebra_Ad g⁻¹ Z,
    _root_.leftInvariantDerivationLieEquivGroupLieAlgebra_apply]

/-- Pointwise right-trivialized formula for `mfderiv` of `lieExp` at `X`:
`d(lieExp)_X(Y) = (rightDexp X Y)^R (lieExp X)`. -/
theorem mfderiv_lieExp_right_apply (X Y : LeftInvariantDerivation I G) :
    mfderiv 𝓘(ℝ, LeftInvariantDerivation I G) I (lieExp (I := I) (G := G)) X
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) X).symm Y) =
      mulRightInvariantVectorField
        (leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
          BoundarylessManifold.isInteriorPoint (rightDexp X Y))
        (lieExp (I := I) X) := by
  rw [mfderiv_lieExp_left_apply, mulRightInvariantVectorField_apply,
    mfderiv_mul_right_one_eq_mulInvariantVectorField]
  congr 2
  have h : (AdCLM I (lieExp (I := I) X)⁻¹).comp (rightDexp X) = leftDexp X := by
    have hinv : (lieExp (I := I) X)⁻¹ = lieExp (I := I) (-X) := (lieExp_neg X).symm
    rw [hinv]
    exact AdCLM_lieExp_neg_comp_rightDexp X
  exact (DFunLike.congr_fun h Y).symm

/-- Right-trivialized `HasMFDerivAt` of `lieExp` at `X`. -/
theorem hasMFDerivAt_lieExp_right (X : LeftInvariantDerivation I G) :
    HasMFDerivAt 𝓘(ℝ, LeftInvariantDerivation I G) I (lieExp (I := I) (G := G)) X
      ((mfderiv I I (· * lieExp (I := I) X) (1 : G)).comp
        ((leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
          BoundarylessManifold.isInteriorPoint).toLinearMap.toContinuousLinearMap.comp
          ((rightDexp X).comp
            (NormedSpace.fromTangentSpace (𝕜 := ℝ) X).toContinuousLinearMap))) := by
  have hd := (contMDiff_lieExp (I := I) (G := G)).mdifferentiableAt (x := X) (by simp)
  apply hd.hasMFDerivAt.congr_mfderiv
  ext v
  set Y := NormedSpace.fromTangentSpace (𝕜 := ℝ) X v
  have hv : v = (NormedSpace.fromTangentSpace (𝕜 := ℝ) X).symm Y :=
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) X).symm_apply_apply v).symm
  rw [hv]
  have hr := mfderiv_lieExp_right_apply X Y
  rw [mulRightInvariantVectorField_apply] at hr
  exact hr

/-- Left Maurer--Cartan pullback of `d(lieExp)_X` equals `leftDexp X`. -/
theorem mfderiv_inv_mul_mfderiv_lieExp (X Y : LeftInvariantDerivation I G) :
    mfderiv I I ((lieExp (I := I) X)⁻¹ * ·) (lieExp (I := I) X)
        (mfderiv 𝓘(ℝ, LeftInvariantDerivation I G) I (lieExp (I := I) (G := G)) X
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) X).symm Y)) =
      leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint (leftDexp X Y) := by
  rw [mfderiv_lieExp_left_apply]
  exact TauCeti.mfderiv_inv_mul_mulInvariantVectorField _ (lieExp (I := I) X)

/-- Right Maurer--Cartan pullback of `d(lieExp)_X` equals `rightDexp X`. -/
theorem mfderiv_mul_inv_mfderiv_lieExp (X Y : LeftInvariantDerivation I G) :
    mfderiv I I (· * (lieExp (I := I) X)⁻¹) (lieExp (I := I) X)
        (mfderiv 𝓘(ℝ, LeftInvariantDerivation I G) I (lieExp (I := I) (G := G)) X
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) X).symm Y)) =
      leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint (rightDexp X Y) := by
  rw [mfderiv_lieExp_right_apply, mulRightInvariantVectorField_apply]
  have hcomp := mfderiv_comp_apply_of_eq (I := I) (I' := I) (I'' := I) (1 : G)
    (g := fun y : G ↦ y * (lieExp (I := I) X)⁻¹)
    (f := fun y : G ↦ y * lieExp (I := I) X)
    ((contMDiff_mul_right (I := I) (n := ∞)).contMDiffAt.mdifferentiableAt (by simp))
    ((contMDiff_mul_right (I := I) (n := ∞)).contMDiffAt.mdifferentiableAt (by simp))
    (one_mul (lieExp (I := I) X))
    (leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
      BoundarylessManifold.isInteriorPoint (rightDexp X Y))
  have hid : (fun y : G ↦ y * (lieExp (I := I) X)⁻¹) ∘
      (fun y : G ↦ y * lieExp (I := I) X) = id := by
    ext y; simp
  rw [← hcomp, hid, mfderiv_id]
  rfl

/-- `lieExp` is a `C^∞` local diffeomorphism at any `X` where `leftDexp X` is a unit. -/
theorem isLocalDiffeomorphAt_lieExp_of_isUnit_leftDexp {X : LeftInvariantDerivation I G}
    (h : IsUnit (leftDexp X)) :
    IsLocalDiffeomorphAt 𝓘(ℝ, LeftInvariantDerivation I G) I ∞ (lieExp (I := I) (G := G)) X := by
  let g := lieExp (I := I) X
  let eL : LeftInvariantDerivation I G ≃L[ℝ] LeftInvariantDerivation I G :=
    ContinuousLinearEquiv.ofContinuousLinearMap (leftDexp X) (leftDexpInv X)
      (ContinuousLinearMap.ext fun Y ↦ leftDexp_leftDexpInv_apply h Y)
      (ContinuousLinearMap.ext fun Y ↦ leftDexpInv_leftDexp_apply h Y)
  let eAlg : LeftInvariantDerivation I G ≃L[ℝ] TangentSpace I (1 : G) :=
    (leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
      BoundarylessManifold.isInteriorPoint).toContinuousLinearEquiv
  let eMul : TangentSpace I (1 : G) ≃L[ℝ] TangentSpace I g :=
    ContinuousLinearEquiv.ofContinuousLinearMap (mfderiv I I (g * ·) (1 : G))
      (mfderiv I I (g⁻¹ * ·) g)
      (ContinuousLinearMap.ext fun v ↦ TauCeti.mulInvariantVectorField_mfderiv_inv_mul v)
      (ContinuousLinearMap.ext fun v ↦ TauCeti.mfderiv_inv_mul_mulInvariantVectorField v g)
  let eTotal : TangentSpace 𝓘(ℝ, LeftInvariantDerivation I G) X ≃L[ℝ] TangentSpace I g :=
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) X).trans eL).trans (eAlg.trans eMul)
  refine TauCeti.isLocalDiffeomorphAt_of_mfderiv_eq (contMDiff_lieExp (I := I) (G := G)).contMDiffOn
    isOpen_univ (Set.mem_univ X) BoundarylessManifold.isInteriorPoint (by simp) (e := eTotal) ?_
  rw [(hasMFDerivAt_lieExp_left X).mfderiv]
  ext v
  rfl

/-- `lieExp` is a `C^∞` local diffeomorphism at any `X` with `‖adCLM X‖ < Real.log 2`. -/
theorem isLocalDiffeomorphAt_lieExp_of_norm_lt_log_two {X : LeftInvariantDerivation I G}
    (hX : ‖adCLM I G X‖ < Real.log 2) :
    IsLocalDiffeomorphAt 𝓘(ℝ, LeftInvariantDerivation I G) I ∞ (lieExp (I := I) (G := G)) X :=
  isLocalDiffeomorphAt_lieExp_of_isUnit_leftDexp (isUnit_leftDexp_of_norm_lt_log_two hX)

/-- `lieLog` is `C^∞` on a neighborhood of `1`. -/
theorem eventually_contMDiffAt_lieLog :
    ∀ᶠ g in 𝓝 (1 : G), ContMDiffAt I 𝓘(ℝ, LeftInvariantDerivation I G) ∞
      (lieLog (I := I) (G := G)) g := by
  have hd := isLocalDiffeomorphAt_lieExp_zero (I := I) (G := G)
  have h1 : (1 : G) ∈ hd.localInverse.source := by
    simpa only [lieExp_zero] using hd.localInverse_mem_source
  have hloc : ∀ᶠ g in 𝓝 (1 : G), lieLog (I := I) (G := G) g = hd.localInverse g := by
    have htend :
        Tendsto (hd.localInverse : G → LeftInvariantDerivation I G) (𝓝 (1 : G)) (𝓝 0) := by
      have hcat : ContinuousAt (hd.localInverse : G → LeftInvariantDerivation I G) (1 : G) := by
        simpa only [lieExp_zero] using hd.continuousAt_localInverse
      have hval : (hd.localInverse : G → LeftInvariantDerivation I G) (1 : G) = 0 := by
        simpa only [lieExp_zero] using hd.localInverse_left_inv hd.localInverse_mem_target
      simpa only [hval] using hcat.tendsto
    have hevR : (lieExp (I := I) (G := G) ∘ hd.localInverse) =ᶠ[𝓝 (1 : G)] id := by
      simpa only [lieExp_zero] using hd.localInverse_eventuallyEq_right
    filter_upwards [hevR, htend.eventually (eventually_lieLog_lieExp (I := I) (G := G))]
      with g hg hlog
    have hge : lieExp (I := I) (hd.localInverse g) = g := hg
    rw [← hlog, hge]
  filter_upwards [hd.localInverse_open_source.mem_nhds h1,
    Eventually.eventually_nhds hloc] with g hg heq
  exact (hd.contMDiffOn_localInverse.contMDiffAt
    (hd.localInverse_open_source.mem_nhds hg)).congr_of_eventuallyEq heq

/-- Near `0`, the differential of `lieLog` at `lieExp X` evaluates on a left-invariant vector field
`Y^L(lieExp X)` to `leftDexpInv X Y`. -/
theorem eventually_mfderiv_lieLog_left_mulInvariantVectorField :
    ∀ᶠ X in 𝓝 (0 : LeftInvariantDerivation I G),
      ∀ Y : LeftInvariantDerivation I G,
        mfderiv I 𝓘(ℝ, LeftInvariantDerivation I G) (lieLog (I := I) (G := G))
            (lieExp (I := I) X)
            (mulInvariantVectorField
              (leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
                BoundarylessManifold.isInteriorPoint Y)
              (lieExp (I := I) X)) =
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) (lieLog (I := I) (lieExp (I := I) X))).symm
            (leftDexpInv X Y) := by
  have hexp0 : Tendsto (lieExp (I := I) (G := G)) (𝓝 0) (𝓝 1) := by
    simpa only [lieExp_zero] using (contMDiff_lieExp (I := I) (G := G)).continuous.tendsto 0
  have hlog : ∀ᶠ X in 𝓝 (0 : LeftInvariantDerivation I G),
      ContMDiffAt I 𝓘(ℝ, LeftInvariantDerivation I G) ∞
        (lieLog (I := I) (G := G)) (lieExp (I := I) X) :=
    hexp0.eventually eventually_contMDiffAt_lieLog
  have hnorm : ∀ᶠ X in 𝓝 (0 : LeftInvariantDerivation I G), ‖adCLM I G X‖ < Real.log 2 := by
    have hcont : ContinuousAt (fun X : LeftInvariantDerivation I G ↦ ‖adCLM I G X‖) 0 :=
      (adCLM I G).continuous.norm.continuousAt
    exact hcont.tendsto.eventually
      (gt_mem_nhds (by simpa using Real.log_pos one_lt_two))
  filter_upwards [hlog, (eventually_lieLog_lieExp (I := I) (G := G)).eventually_nhds,
    hnorm] with X hlogX hevX hX Y
  have hunit : IsUnit (leftDexp X) := isUnit_leftDexp_of_norm_lt_log_two hX
  have hcomp : mfderiv 𝓘(ℝ, LeftInvariantDerivation I G) 𝓘(ℝ, LeftInvariantDerivation I G)
      (lieLog (I := I) (G := G) ∘ lieExp (I := I) (G := G)) X =
      (mfderiv I 𝓘(ℝ, LeftInvariantDerivation I G) (lieLog (I := I) (G := G))
        (lieExp (I := I) X)).comp
        (mfderiv 𝓘(ℝ, LeftInvariantDerivation I G) I (lieExp (I := I) (G := G)) X) :=
    mfderiv_comp (I := 𝓘(ℝ, LeftInvariantDerivation I G)) (I' := I)
      (I'' := 𝓘(ℝ, LeftInvariantDerivation I G)) X
      (hlogX.mdifferentiableAt (by simp))
      ((contMDiff_lieExp (I := I) (G := G)).mdifferentiableAt (x := X) (by simp))
  have hid : mfderiv 𝓘(ℝ, LeftInvariantDerivation I G) 𝓘(ℝ, LeftInvariantDerivation I G)
      (lieLog (I := I) (G := G) ∘ lieExp (I := I) (G := G)) X =
      ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, LeftInvariantDerivation I G) X) := by
    have hcongr : (lieLog (I := I) (G := G) ∘ lieExp (I := I) (G := G)) =ᶠ[𝓝 X] id := hevX
    rw [hcongr.mfderiv_eq]
    exact mfderiv_id
  have hpt := DFunLike.congr_fun (hid.symm.trans hcomp)
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) X).symm (leftDexpInv X Y))
  rw [ContinuousLinearMap.comp_apply, mfderiv_lieExp_left_apply,
    leftDexp_leftDexpInv_apply hunit Y] at hpt
  exact hpt.symm

/-- Near `0`, the differential of `lieLog` at `lieExp X` evaluates on a right-invariant vector
field `Y^R(lieExp X)` to `rightDexpInv X Y`. -/
theorem eventually_mfderiv_lieLog_right_mulRightInvariantVectorField :
    ∀ᶠ X in 𝓝 (0 : LeftInvariantDerivation I G),
      ∀ Y : LeftInvariantDerivation I G,
        mfderiv I 𝓘(ℝ, LeftInvariantDerivation I G) (lieLog (I := I) (G := G))
            (lieExp (I := I) X)
            (mulRightInvariantVectorField
              (leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
                BoundarylessManifold.isInteriorPoint Y)
              (lieExp (I := I) X)) =
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) (lieLog (I := I) (lieExp (I := I) X))).symm
            (rightDexpInv X Y) := by
  filter_upwards [eventually_mfderiv_lieLog_left_mulInvariantVectorField
    (I := I) (G := G)] with X hX Y
  have hvec : mulRightInvariantVectorField
      (leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint Y)
      (lieExp (I := I) X) =
      mulInvariantVectorField
        (leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
          BoundarylessManifold.isInteriorPoint (AdCLM I (lieExp (I := I) X)⁻¹ Y))
        (lieExp (I := I) X) := by
    rw [mulRightInvariantVectorField_apply]
    exact mfderiv_mul_right_one_eq_mulInvariantVectorField (lieExp (I := I) X) Y
  rw [hvec, hX]
  congr 1
  have heq : leftDexpInv X (AdCLM I (lieExp (I := I) X)⁻¹ Y) = rightDexpInv X Y := by
    rw [← lieExp_neg]
    exact DFunLike.congr_fun (leftDexpInv_mul_AdCLM_lieExp_neg X) Y
  rw [heq]

/-- Near `0`, `s ↦ lieLog (lieExp (s • X) * lieExp Y)` has derivative `rightDexpInv Y X` at `0`.
-/
theorem eventually_hasDerivAt_lieLog_lieExp_smul_mul_lieExp :
    ∀ᶠ Y in 𝓝 (0 : LeftInvariantDerivation I G),
      ∀ X : LeftInvariantDerivation I G,
        HasDerivAt (fun s : ℝ ↦ lieLog (I := I) (lieExp (I := I) (s • X) * lieExp (I := I) Y))
          (rightDexpInv Y X) 0 := by
  have hexp0 : Tendsto (lieExp (I := I) (G := G)) (𝓝 0) (𝓝 1) := by
    simpa only [lieExp_zero] using (contMDiff_lieExp (I := I) (G := G)).continuous.tendsto 0
  have hlog : ∀ᶠ Y in 𝓝 (0 : LeftInvariantDerivation I G),
      ContMDiffAt I 𝓘(ℝ, LeftInvariantDerivation I G) ∞
        (lieLog (I := I) (G := G)) (lieExp (I := I) Y) :=
    hexp0.eventually eventually_contMDiffAt_lieLog
  filter_upwards [hlog,
    eventually_mfderiv_lieLog_right_mulRightInvariantVectorField (I := I) (G := G)]
    with Y hlogY hmfY X
  let Xalg : GroupLieAlgebra I G := leftInvariantDerivationEquivGroupLieAlgebra
    (I := I) (G := G) BoundarylessManifold.isInteriorPoint X
  let curve : ℝ → G := fun s ↦ mulInvariantExp (I := I) (G := G) (s • Xalg)
  let h : ℝ → G := fun s ↦ curve s * lieExp (I := I) Y
  have hcurve_eq (s : ℝ) : lieExp (I := I) (s • X) = curve s := by
    simp only [curve, Xalg, lieExp_eq_mulInvariantExp, map_smul]
  have hh_eq : (fun s : ℝ ↦ lieLog (I := I) (lieExp (I := I) (s • X) * lieExp (I := I) Y)) =
      lieLog (I := I) (G := G) ∘ h := by
    funext s
    simp only [Function.comp_apply, h, hcurve_eq]
  have hcurve_md : MDifferentiableAt 𝓘(ℝ) I curve 0 :=
    (hasMFDerivAt_mulInvariantExp_smul_zero (I := I) (G := G) Xalg).mdifferentiableAt
  have hmulR_md : MDifferentiableAt I I (· * lieExp (I := I) Y) (curve 0) :=
    (contMDiff_mul_right (I := I) (n := ∞)).contMDiffAt.mdifferentiableAt (by simp)
  have hh0 : h 0 = lieExp (I := I) Y := by
    simp only [h, curve, zero_smul, mulInvariantExp_zero, one_mul]
  have hh_md : MDifferentiableAt 𝓘(ℝ) I h 0 := hmulR_md.comp 0 hcurve_md
  have hlog_md : MDifferentiableAt I 𝓘(ℝ, LeftInvariantDerivation I G)
      (lieLog (I := I) (G := G)) (h 0) := by
    rw [hh0]
    exact hlogY.mdifferentiableAt (by simp)
  have hcomp_md : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, LeftInvariantDerivation I G)
      (lieLog (I := I) (G := G) ∘ h) 0 := hlog_md.comp 0 hh_md
  have hdiff : DifferentiableAt ℝ (lieLog (I := I) (G := G) ∘ h) 0 :=
    mdifferentiableAt_iff_differentiableAt.mp hcomp_md
  rw [hh_eq]
  refine hdiff.hasFDerivAt.hasDerivAt.congr_deriv ?_
  let v₀ : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ) := (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ)).symm 1
  have hfderiv : fderiv ℝ (lieLog (I := I) (G := G) ∘ h) 0 1 =
      mvfderiv 𝓘(ℝ) (lieLog (I := I) (G := G) ∘ h) 0 v₀ := by
    rw [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply]
  have hcomp_mvf : mvfderiv 𝓘(ℝ) (lieLog (I := I) (G := G) ∘ h) 0 v₀ =
      mvfderiv I (lieLog (I := I) (G := G)) (lieExp (I := I) Y) (mfderiv 𝓘(ℝ) I h 0 v₀) :=
    mvfderiv_comp_apply_of_eq 0 (hlogY.mdifferentiableAt (by simp)) hh_md hh0 v₀
  have hmf_h : mfderiv 𝓘(ℝ) I h 0 v₀ =
      mulRightInvariantVectorField Xalg (lieExp (I := I) Y) := by
    have h1 : mfderiv 𝓘(ℝ) I ((· * lieExp (I := I) Y) ∘ curve) 0 v₀ =
        mfderiv I I (· * lieExp (I := I) Y) 1 (mfderiv 𝓘(ℝ) I curve 0 v₀) :=
      mfderiv_comp_apply_of_eq 0
        ((contMDiff_mul_right (I := I) (n := ∞)).contMDiffAt.mdifferentiableAt (by simp))
        hcurve_md (by simp [curve]) v₀
    have hcurve_mf : mfderiv 𝓘(ℝ) I curve 0 v₀ = Xalg := by
      have hmf := DFunLike.congr_fun
        (hasMFDerivAt_mulInvariantExp_smul_zero (I := I) (G := G) Xalg).mfderiv v₀
      refine hmf.trans ?_
      change ((1 : ℝ →L[ℝ] ℝ) v₀) • Xalg = Xalg
      have hv1 : (1 : ℝ →L[ℝ] ℝ) v₀ = 1 := NormedSpace.fromTangentSpace_symm_apply (0 : ℝ) 1
      rw [hv1, one_smul]
    change mfderiv 𝓘(ℝ) I ((· * lieExp (I := I) Y) ∘ curve) 0 v₀ = _
    rw [h1, hcurve_mf, ← mulRightInvariantVectorField_apply]
  rw [hfderiv, hcomp_mvf, hmf_h, mvfderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, hmfY X, ContinuousLinearEquiv.apply_symm_apply]

/-- Near `0`, `s ↦ lieLog (lieExp X * lieExp (s • Y))` has derivative `leftDexpInv X Y` at `0`. -/
theorem eventually_hasDerivAt_lieLog_lieExp_mul_lieExp_smul :
    ∀ᶠ X in 𝓝 (0 : LeftInvariantDerivation I G),
      ∀ Y : LeftInvariantDerivation I G,
        HasDerivAt (fun s : ℝ ↦ lieLog (I := I) (lieExp (I := I) X * lieExp (I := I) (s • Y)))
          (leftDexpInv X Y) 0 := by
  have hexp0 : Tendsto (lieExp (I := I) (G := G)) (𝓝 0) (𝓝 1) := by
    simpa only [lieExp_zero] using (contMDiff_lieExp (I := I) (G := G)).continuous.tendsto 0
  have hlog : ∀ᶠ X in 𝓝 (0 : LeftInvariantDerivation I G),
      ContMDiffAt I 𝓘(ℝ, LeftInvariantDerivation I G) ∞
        (lieLog (I := I) (G := G)) (lieExp (I := I) X) :=
    hexp0.eventually eventually_contMDiffAt_lieLog
  filter_upwards [hlog,
    eventually_mfderiv_lieLog_left_mulInvariantVectorField (I := I) (G := G)]
    with X hlogX hmfX Y
  let Yalg : GroupLieAlgebra I G := leftInvariantDerivationEquivGroupLieAlgebra
    (I := I) (G := G) BoundarylessManifold.isInteriorPoint Y
  let curve : ℝ → G := fun s ↦ mulInvariantExp (I := I) (G := G) (s • Yalg)
  let h : ℝ → G := fun s ↦ lieExp (I := I) X * curve s
  have hcurve_eq (s : ℝ) : lieExp (I := I) (s • Y) = curve s := by
    simp only [curve, Yalg, lieExp_eq_mulInvariantExp, map_smul]
  have hh_eq : (fun s : ℝ ↦ lieLog (I := I) (lieExp (I := I) X * lieExp (I := I) (s • Y))) =
      lieLog (I := I) (G := G) ∘ h := by
    funext s
    simp only [Function.comp_apply, h, hcurve_eq]
  have hcurve_md : MDifferentiableAt 𝓘(ℝ) I curve 0 :=
    (hasMFDerivAt_mulInvariantExp_smul_zero (I := I) (G := G) Yalg).mdifferentiableAt
  have hmulL_md : MDifferentiableAt I I (lieExp (I := I) X * ·) (curve 0) :=
    (contMDiff_mul_left (I := I) (n := ∞)).contMDiffAt.mdifferentiableAt (by simp)
  have hh0 : h 0 = lieExp (I := I) X := by
    simp only [h, curve, zero_smul, mulInvariantExp_zero, mul_one]
  have hh_md : MDifferentiableAt 𝓘(ℝ) I h 0 := hmulL_md.comp 0 hcurve_md
  have hlog_md : MDifferentiableAt I 𝓘(ℝ, LeftInvariantDerivation I G)
      (lieLog (I := I) (G := G)) (h 0) := by
    rw [hh0]
    exact hlogX.mdifferentiableAt (by simp)
  have hcomp_md : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, LeftInvariantDerivation I G)
      (lieLog (I := I) (G := G) ∘ h) 0 := hlog_md.comp 0 hh_md
  have hdiff : DifferentiableAt ℝ (lieLog (I := I) (G := G) ∘ h) 0 :=
    mdifferentiableAt_iff_differentiableAt.mp hcomp_md
  rw [hh_eq]
  refine hdiff.hasFDerivAt.hasDerivAt.congr_deriv ?_
  let v₀ : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ) := (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ)).symm 1
  have hfderiv : fderiv ℝ (lieLog (I := I) (G := G) ∘ h) 0 1 =
      mvfderiv 𝓘(ℝ) (lieLog (I := I) (G := G) ∘ h) 0 v₀ := by
    rw [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply]
  have hcomp_mvf : mvfderiv 𝓘(ℝ) (lieLog (I := I) (G := G) ∘ h) 0 v₀ =
      mvfderiv I (lieLog (I := I) (G := G)) (lieExp (I := I) X) (mfderiv 𝓘(ℝ) I h 0 v₀) :=
    mvfderiv_comp_apply_of_eq 0 (hlogX.mdifferentiableAt (by simp)) hh_md hh0 v₀
  have hmf_h : mfderiv 𝓘(ℝ) I h 0 v₀ =
      mulInvariantVectorField Yalg (lieExp (I := I) X) := by
    have h1 : mfderiv 𝓘(ℝ) I ((lieExp (I := I) X * ·) ∘ curve) 0 v₀ =
        mfderiv I I (lieExp (I := I) X * ·) 1 (mfderiv 𝓘(ℝ) I curve 0 v₀) :=
      mfderiv_comp_apply_of_eq 0
        ((contMDiff_mul_left (I := I) (n := ∞)).contMDiffAt.mdifferentiableAt (by simp))
        hcurve_md (by simp [curve]) v₀
    have hcurve_mf : mfderiv 𝓘(ℝ) I curve 0 v₀ = Yalg := by
      have hmf := DFunLike.congr_fun
        (hasMFDerivAt_mulInvariantExp_smul_zero (I := I) (G := G) Yalg).mfderiv v₀
      refine hmf.trans ?_
      change ((1 : ℝ →L[ℝ] ℝ) v₀) • Yalg = Yalg
      have hv1 : (1 : ℝ →L[ℝ] ℝ) v₀ = 1 := NormedSpace.fromTangentSpace_symm_apply (0 : ℝ) 1
      rw [hv1, one_smul]
    change mfderiv 𝓘(ℝ) I ((lieExp (I := I) X * ·) ∘ curve) 0 v₀ = _
    rw [h1, hcurve_mf, ← GroupLieAlgebra.mulInvariantVectorField_apply]
  rw [hfderiv, hcomp_mvf, hmf_h, mvfderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, hmfX Y, ContinuousLinearEquiv.apply_symm_apply]

end Differentials

end LeftInvariantDerivation
