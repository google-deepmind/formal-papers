/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.MetricLieGroup.SolvableSemidirect
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Geometry.Manifold.Algebra.Monoid
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.Instances.Sphere

import Mathlib.Topology.Covering.Quotient
import TauCeti.Geometry.Lie.Exponential.Circle
import TauCeti.Geometry.Lie.Functor
import TauCeti.Geometry.Manifold.DeRham.SimplyConnected
import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Topology.Homotopy.Covering

/-!
# Global Lie Group Integration into Solvable Semidirect Products `E' ⋊_A ℝ`

This module proves global Lie group integration of Lie algebra homomorphisms from any
finite-dimensional simply connected smooth Hausdorff real Lie group `G` into any Banach solvable
semidirect product `TauCeti.SemidirectProdR A` (`E' ⋊_A ℝ`), together with the covering-theoretic
upgrade to a global smooth Lie group isomorphism when `E'` is finite-dimensional and the
infinitesimal map is bijective, and positive and sharpness witnesses — all under standard Lean
axioms.

## Main declarations

* `LieGroup.existsUnique_contMDiffMonoidMorphism_semidirectProdR`: every Lie algebra homomorphism
  `ψ : GroupLieAlgebra I G →ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, E' × ℝ) (TauCeti.SemidirectProdR A)` lifts
  uniquely to a smooth Lie group homomorphism
  `Φ : ContMDiffMonoidMorphism I 𝓘(ℝ, E' × ℝ) ∞ G (TauCeti.SemidirectProdR A)` with
  `mfderiv I 𝓘(ℝ, E' × ℝ) Φ 1 = ψ`.
* `LieGroup.existsUnique_diffeomorph_semidirectProdR`: when `E'` is finite-dimensional and `ψ` is
  bijective, the unique smooth Lie group lift upgrades to a global `C^∞` diffeomorphism
  `Φ : G ≃ₘ^∞⟮I, 𝓘(ℝ, E' × ℝ)⟯ TauCeti.SemidirectProdR A` that is a group isomorphism, uniquely
  determined among all smooth monoid morphisms by its differential at `1`.
* `LieGroup.exists_nontrivial_automorphism_semidirectProdR_fin2`: positive witness exhibiting an
  explicit nonlinear smooth Lie group automorphism of `ℝ² ⋊_Id ℝ` lifting a nontrivial Lie algebra
  automorphism.
* `LieGroup.vert_eq_zero_of_continuous_hom_circle`,
  `LieGroup.exists_circle_lieHom_no_contMDiffMonoidMorphism_lift`: sharpness witnesses showing that
  simple connectedness cannot be dropped (every continuous group homomorphism
  `Circle →* TauCeti.SemidirectProdR A` has identically vanishing vertical coordinate, so a nonzero
  Lie algebra homomorphism `Lie(Circle) → Lie(E' ⋊_A ℝ)` with nontrivial vertical part admits no
  smooth lift).

## References

* Mohamed Boucetta, *Kenmotsu LIe groups*, arXiv:2407.16506 (2024) (source licensed under CC BY
  4.0).
-/

public section

open Bundle Manifold Set Filter
open scoped ContDiff Manifold

noncomputable section

namespace LieGroup

/-! ### 1. Global Integration into `TauCeti.SemidirectProdR A` -/

section GlobalIntegration

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]

private lemma contMDiffAt_mfderiv_inv_mul_comp_symmL (x₀ : G) :
    ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E) ∞
      (fun y : G ↦ (show E →L[ℝ] E from (mfderiv I I (y⁻¹ * ·) y).comp
        ((trivializationAt E (TangentSpace I) x₀).symmL ℝ y))) x₀ := by
  refine (ContMDiffAt.mfderiv (I := I) (I' := I) (J := I) (m := ∞) (n := ∞)
    (fun x y : G ↦ x⁻¹ * y) (fun x : G ↦ x)
    (((contMDiff_inv (I := I) (n := ∞)).comp contMDiff_fst).mul contMDiff_snd).contMDiffAt
    contMDiffAt_id (by simp) (x₀ := x₀)).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
  ext v
  simp only [inTangentCoordinates, ContinuousLinearMap.inCoordinates,
    ContinuousLinearMap.comp_apply]
  have hid : (trivializationAt E (TangentSpace I) (x₀⁻¹ * x₀)).continuousLinearMapAt ℝ (y⁻¹ * y) =
      ContinuousLinearMap.id ℝ E := by
    rw [inv_mul_cancel, inv_mul_cancel]
    ext w
    rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core (mem_chart_source H (1 : G))]
    exact (tangentBundleCore I G).coordChange_self _ _ (mem_chart_source H (1 : G)) w
  exact (DFunLike.congr_fun hid _).symm

private lemma mlieBracket_mulInvariant_apply [CompleteSpace E]
    (g : G) (X Y : GroupLieAlgebra I G) :
    VectorField.mlieBracket I (mulInvariantVectorField X) (mulInvariantVectorField Y) g =
      mulInvariantVectorField ⁅X, Y⁆ g := by
  rw [GroupLieAlgebra.bracket_def, ← mulInvariantVectorField_mlieBracket,
    mulInvariantVectorField_one]

private lemma mfderiv_inv_mul_comp_mul_left (g h : G) (w : TangentSpace I h) :
    mfderiv I I ((g * h)⁻¹ * ·) (g * h) (mfderiv I I (g * ·) h w) =
      mfderiv I I (h⁻¹ * ·) h w := by
  have hcomp : ((fun y : G ↦ (g * h)⁻¹ * y) ∘ (fun y : G ↦ g * y)) = (fun y : G ↦ h⁻¹ * y) := by
    funext y; simp [mul_assoc]
  have h1 := mfderiv_comp (I := I) (I' := I) (I'' := I) h
    (contMDiff_mul_left (a := (g * h)⁻¹) (I := I) (n := ∞) |>.mdifferentiable (by simp) (g * h))
    (contMDiff_mul_left (a := g) (I := I) (n := ∞) |>.mdifferentiable (by simp) h)
  rw [hcomp] at h1
  exact (DFunLike.congr_fun h1 w).symm

omit [LieGroup I ∞ G] in
private lemma mfderiv_one_inv_mul_apply (v : GroupLieAlgebra I G) :
    mfderiv I I ((1 : G)⁻¹ * ·) (1 : G) v = v := by
  have h : (fun y : G ↦ (1 : G)⁻¹ * y) = id := by funext y; simp
  rw [h, mfderiv_id]; rfl

private lemma exists_smooth_primitive_at_one [FiniteDimensional ℝ E] [T2Space G]
    [SimplyConnectedSpace G] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (φ : TauCeti.SmoothForm I G F 1) (hclosed : TauCeti.mextDeriv φ.val = 0) :
    ∃ f : G → F, ContMDiff I 𝓘(ℝ, F) ∞ f ∧ f 1 = 0 ∧
      ∀ (g : G) (w : TangentSpace I g), mfderiv I 𝓘(ℝ, F) f g w = φ.val g ![w] := by
  obtain ⟨η, hη_smooth, hη_deriv⟩ :=
    TauCeti.exists_mextDeriv_eq_of_simplyConnectedSpace (I := I) (M := G) (F := F)
      (r := ⊤) le_top φ.isSmoothForm hclosed
  let f₀ : G → F := fun g ↦ η g 0
  have hη_eq : η = TauCeti.RoughForm.ofFunction I f₀ := by
    funext g; ext v
    rw [TauCeti.RoughForm.ofFunction_apply]
    exact congrArg (η g) (Subsingleton.elim v 0)
  have hf₀_smooth : ContMDiff I 𝓘(ℝ, F) ∞ f₀ := by
    rw [hη_eq, TauCeti.isSmoothForm_ofFunction_iff] at hη_smooth
    exact hη_smooth
  let f : G → F := fun g ↦ f₀ g - f₀ 1
  refine ⟨f, hf₀_smooth.sub contMDiff_const, sub_self _, fun g w ↦ ?_⟩
  have hhas : HasMFDerivAt I 𝓘(ℝ, F) f g
      (show TangentSpace I g →L[ℝ] F from mfderiv I 𝓘(ℝ, F) f₀ g) := by
    have h1 := (hf₀_smooth.mdifferentiable (by simp) g).hasMFDerivAt.sub
      (hasMFDerivAt_const (I := I) (I' := 𝓘(ℝ, F)) (f₀ 1) g)
    have h0 : (show TangentSpace I g →L[ℝ] F from mfderiv I 𝓘(ℝ, F) f₀ g) - 0 =
        (show TangentSpace I g →L[ℝ] F from mfderiv I 𝓘(ℝ, F) f₀ g) := sub_zero _
    exact h0 ▸ h1
  have hval : mfderiv I 𝓘(ℝ, F) f g w = mfderiv I 𝓘(ℝ, F) f₀ g w :=
    DFunLike.congr_fun hhas.mfderiv w
  rw [hval, ← TauCeti.mextDeriv_ofFunction_apply, ← hη_eq, hη_deriv]

private lemma mextDeriv_eq_zero_of_mulInvariant
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (φ : TauCeti.SmoothForm I G F 1)
    (h : ∀ (g : G) (X Y : GroupLieAlgebra I G),
      TauCeti.mextDeriv φ.val g
        ![mulInvariantVectorField X g, mulInvariantVectorField Y g] = 0) :
    TauCeti.mextDeriv φ.val = 0 := by
  funext g; ext v
  obtain ⟨X, hX⟩ := TauCeti.exists_mulInvariantVectorField_eq (v 0)
  obtain ⟨Y, hY⟩ := TauCeti.exists_mulInvariantVectorField_eq (v 1)
  have hv : v = ![mulInvariantVectorField X g, mulInvariantVectorField Y g] :=
    funext fun i ↦ by fin_cases i <;> simp [hX, hY]
  rw [hv, h g X Y]; rfl

omit [Group G] [LieGroup I ∞ G] in
private lemma mvfderiv_eq_mfderiv_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : G → F) (g : G) (v : TangentSpace I g) :
    mvfderiv I f g v = mfderiv I 𝓘(ℝ, F) f g v := rfl

omit [Group G] [LieGroup I ∞ G] in
private lemma contMDiff_semidirectProdR_of_components {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {A : E' →L[ℝ] E'}
    {v : G → E'} {t : G → ℝ}
    (hv : ContMDiff I 𝓘(ℝ, E') ∞ v) (ht : ContMDiff I 𝓘(ℝ, ℝ) ∞ t) :
    ContMDiff I 𝓘(ℝ, E' × ℝ) ∞ (fun g : G ↦ TauCeti.SemidirectProdR.mk (A := A) (v g) (t g)) := by
  have hcomp : (fun g : G ↦ TauCeti.SemidirectProdR.mk (A := A) (v g) (t g)) =
      (TauCeti.SemidirectProdR.toProdDiffeomorph A).symm ∘ (fun g : G ↦ (v g, t g)) :=
    funext fun g ↦ by
      simp only [Function.comp_apply, TauCeti.SemidirectProdR.coe_toProdDiffeomorph_symm,
        TauCeti.SemidirectProdR.toProd_symm_apply]
  rw [hcomp]
  exact ((TauCeti.SemidirectProdR.toProdDiffeomorph A).symm.contMDiff.of_le (by simp)).comp
    (hv.prodMk_space ht)

omit [Group G] [LieGroup I ∞ G] in
private lemma mfderiv_semidirectProdR_of_components {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {A : E' →L[ℝ] E'}
    {v : G → E'} {t : G → ℝ} {g : G}
    (hv : MDifferentiableAt I 𝓘(ℝ, E') v g) (ht : MDifferentiableAt I 𝓘(ℝ, ℝ) t g)
    (w : TangentSpace I g) :
    tangentSpaceCastModel 𝓘(ℝ, E' × ℝ) (TauCeti.SemidirectProdR.mk (A := A) (v g) (t g))
        (mfderiv I 𝓘(ℝ, E' × ℝ)
          (fun y : G ↦ TauCeti.SemidirectProdR.mk (A := A) (v y) (t y)) g w) =
      (mfderiv I 𝓘(ℝ, E') v g w, mfderiv I 𝓘(ℝ, ℝ) t g w) := by
  let dv : TangentSpace I g →L[ℝ] E' := mfderiv I 𝓘(ℝ, E') v g
  let dt : TangentSpace I g →L[ℝ] ℝ := mfderiv I 𝓘(ℝ, ℝ) t g
  have hpair : HasMFDerivAt I 𝓘(ℝ, E' × ℝ) (fun y : G ↦ (v y, t y)) g (dv.prod dt) :=
    hv.hasMFDerivAt.prodMk ht.hasMFDerivAt
  have hcomp : (fun y : G ↦ TauCeti.SemidirectProdR.mk (A := A) (v y) (t y)) =
      (TauCeti.SemidirectProdR.toProdDiffeomorph A).symm ∘ (fun y : G ↦ (v y, t y)) :=
    funext fun y ↦ by
      simp only [Function.comp_apply, TauCeti.SemidirectProdR.coe_toProdDiffeomorph_symm,
        TauCeti.SemidirectProdR.toProd_symm_apply]
  have htot : HasMFDerivAt I 𝓘(ℝ, E' × ℝ)
      ((TauCeti.SemidirectProdR.toProdDiffeomorph A).symm ∘ (fun y : G ↦ (v y, t y))) g
      ((mfderiv 𝓘(ℝ, E' × ℝ) 𝓘(ℝ, E' × ℝ) (TauCeti.SemidirectProdR.toProdDiffeomorph A).symm
        (v g, t g)).comp (dv.prod dt)) :=
    (((TauCeti.SemidirectProdR.toProdDiffeomorph A).symm.contMDiff.mdifferentiable
      (by simp) (v g, t g)).hasMFDerivAt).comp g hpair
  have hmf : tangentSpaceCastModel 𝓘(ℝ, E' × ℝ)
        (((TauCeti.SemidirectProdR.toProdDiffeomorph A).symm ∘ (fun y : G ↦ (v y, t y))) g)
        (mfderiv I 𝓘(ℝ, E' × ℝ)
          ((TauCeti.SemidirectProdR.toProdDiffeomorph A).symm ∘ (fun y : G ↦ (v y, t y))) g w) =
      (dv w, dt w) := by
    rw [htot.mfderiv]
    exact TauCeti.SemidirectProdR.tangentSpaceCastModel_mfderiv_toProdDiffeomorph_symm (A := A)
      (v g, t g) (dv.prod dt w)
  have hgen : ∀ f : G → TauCeti.SemidirectProdR A,
      f = (TauCeti.SemidirectProdR.toProdDiffeomorph A).symm ∘ (fun y : G ↦ (v y, t y)) →
      tangentSpaceCastModel 𝓘(ℝ, E' × ℝ) (f g) (mfderiv I 𝓘(ℝ, E' × ℝ) f g w) =
        (dv w, dt w) := by
    rintro _ rfl; exact hmf
  exact hgen _ hcomp

private lemma mfderiv_horiz_vert_of_hom {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E'] {A : E' →L[ℝ] E'}
    (Φ : ContMDiffMonoidMorphism I 𝓘(ℝ, E' × ℝ) ∞ G (TauCeti.SemidirectProdR A))
    (g : G) (w : TangentSpace I g) :
    mfderiv I 𝓘(ℝ, E') (fun y ↦ (Φ y).horiz) g w =
        TauCeti.SemidirectProdR.expOp A (Φ g).vert
          ((TauCeti.SemidirectProdR.ofProd A).symm
            (mfderiv I 𝓘(ℝ, E' × ℝ) Φ 1 (mfderiv I I (g⁻¹ * ·) g w))).1 ∧
      mfderiv I 𝓘(ℝ, ℝ) (fun y ↦ (Φ y).vert) g w =
        ((TauCeti.SemidirectProdR.ofProd A).symm
          (mfderiv I 𝓘(ℝ, E' × ℝ) Φ 1 (mfderiv I I (g⁻¹ * ·) g w))).2 := by
  have hΦd : MDifferentiable I 𝓘(ℝ, E' × ℝ) Φ := Φ.contMDiff_toFun.mdifferentiable (by simp)
  let ξ : GroupLieAlgebra I G := mfderiv I I (g⁻¹ * ·) g w
  have hξ : mulInvariantVectorField ξ g = w := TauCeti.mulInvariantVectorField_mfderiv_inv_mul w
  have hdiff1 : mfderiv I 𝓘(ℝ, E' × ℝ) Φ g w =
      mfderiv 𝓘(ℝ, E' × ℝ) 𝓘(ℝ, E' × ℝ) (Φ g * ·) 1 (mfderiv I 𝓘(ℝ, E' × ℝ) Φ 1 ξ) := by
    have hlhs : HasMFDerivAt I 𝓘(ℝ, E' × ℝ) (fun y : G ↦ Φ (g * y)) 1
        ((mfderiv I 𝓘(ℝ, E' × ℝ) Φ (g * 1)).comp (mfderiv I I (g * ·) 1)) :=
      (hΦd (g * 1)).hasMFDerivAt.comp (1 : G)
        ((contMDiff_mul_left (a := g) (I := I) (n := ∞)).mdifferentiable (by simp) 1).hasMFDerivAt
    have hrhs : HasMFDerivAt I 𝓘(ℝ, E' × ℝ) (fun y : G ↦ Φ g * Φ y) 1
        ((mfderiv 𝓘(ℝ, E' × ℝ) 𝓘(ℝ, E' × ℝ) (Φ g * ·) (Φ 1)).comp
          (mfderiv I 𝓘(ℝ, E' × ℝ) Φ 1)) :=
      ((contMDiff_mul_left (a := Φ g) (I := 𝓘(ℝ, E' × ℝ)) (n := ω)).mdifferentiable
        (by simp) (Φ 1)).hasMFDerivAt.comp (1 : G) (hΦd 1).hasMFDerivAt
    have hfun : (fun y : G ↦ Φ (g * y)) = (fun y : G ↦ Φ g * Φ y) := funext fun y ↦ map_mul Φ g y
    have hEq := hasMFDerivAt_unique hlhs (hfun ▸ hrhs)
    have hval := DFunLike.congr_fun hEq ξ
    have hLval : ((mfderiv I 𝓘(ℝ, E' × ℝ) Φ (g * 1)).comp (mfderiv I I (g * ·) 1)) ξ =
        mfderiv I 𝓘(ℝ, E' × ℝ) Φ g w := by
      rw [ContinuousLinearMap.comp_apply]
      have h1 : ∀ a : G, a = g →
          mfderiv I 𝓘(ℝ, E' × ℝ) Φ a (mfderiv I I (g * ·) 1 ξ) =
            mfderiv I 𝓘(ℝ, E' × ℝ) Φ g w := by
        rintro _ rfl
        rw [← GroupLieAlgebra.mulInvariantVectorField_apply, hξ]
      exact h1 (g * 1) (mul_one g)
    have hRval : ((mfderiv 𝓘(ℝ, E' × ℝ) 𝓘(ℝ, E' × ℝ) (Φ g * ·) (Φ 1)).comp
        (mfderiv I 𝓘(ℝ, E' × ℝ) Φ 1)) ξ =
        mfderiv 𝓘(ℝ, E' × ℝ) 𝓘(ℝ, E' × ℝ) (Φ g * ·) 1 (mfderiv I 𝓘(ℝ, E' × ℝ) Φ 1 ξ) := by
      have h1 : ∀ b : TauCeti.SemidirectProdR A, b = 1 →
          ((mfderiv 𝓘(ℝ, E' × ℝ) 𝓘(ℝ, E' × ℝ) (Φ g * ·) b).comp
            (mfderiv I 𝓘(ℝ, E' × ℝ) Φ 1)) ξ =
            mfderiv 𝓘(ℝ, E' × ℝ) 𝓘(ℝ, E' × ℝ) (Φ g * ·) 1 (mfderiv I 𝓘(ℝ, E' × ℝ) Φ 1 ξ) := by
        rintro _ rfl; rfl
      exact h1 (Φ 1) (map_one Φ)
    exact hLval.symm.trans (hval.trans hRval)
  have hcast := congrArg (tangentSpaceCastModel 𝓘(ℝ, E' × ℝ) (Φ g)) hdiff1
  have hcast_rhs :
      tangentSpaceCastModel 𝓘(ℝ, E' × ℝ) (Φ g)
          (mfderiv 𝓘(ℝ, E' × ℝ) 𝓘(ℝ, E' × ℝ) (Φ g * ·) 1 (mfderiv I 𝓘(ℝ, E' × ℝ) Φ 1 ξ)) =
        (TauCeti.SemidirectProdR.expOp A (Φ g).vert
            ((TauCeti.SemidirectProdR.ofProd A).symm (mfderiv I 𝓘(ℝ, E' × ℝ) Φ 1 ξ)).1,
          ((TauCeti.SemidirectProdR.ofProd A).symm (mfderiv I 𝓘(ℝ, E' × ℝ) Φ 1 ξ)).2) := by
    have h1 := TauCeti.SemidirectProdR.mfderiv_mul_left_apply (A := A) (Φ g) 1
      (mfderiv I 𝓘(ℝ, E' × ℝ) Φ 1 ξ)
    rw [mul_one, ← TauCeti.SemidirectProdR.ofProd_symm_eq] at h1
    exact h1
  have hfun_prod : (fun y : G ↦ TauCeti.SemidirectProdR.toProd A (Φ y)) =
      (TauCeti.SemidirectProdR.toProdDiffeomorph A) ∘ Φ :=
    funext fun y ↦ by simp only [Function.comp_apply, TauCeti.SemidirectProdR.coe_toProdDiffeomorph]
  have hhas_prod : HasMFDerivAt I 𝓘(ℝ, E' × ℝ)
      (fun y : G ↦ TauCeti.SemidirectProdR.toProd A (Φ y)) g
      ((show TangentSpace 𝓘(ℝ, E' × ℝ) (Φ g) →L[ℝ] E' × ℝ from
        mfderiv 𝓘(ℝ, E' × ℝ) 𝓘(ℝ, E' × ℝ) (TauCeti.SemidirectProdR.toProdDiffeomorph A) (Φ g)).comp
        (mfderiv I 𝓘(ℝ, E' × ℝ) Φ g)) := by
    rw [hfun_prod]
    exact ((TauCeti.SemidirectProdR.toProdDiffeomorph A).contMDiff.mdifferentiable
      (by simp) (Φ g)).hasMFDerivAt.comp g (hΦd g).hasMFDerivAt
  have htoProd :
      mfderiv I 𝓘(ℝ, E' × ℝ) (fun y ↦ TauCeti.SemidirectProdR.toProd A (Φ y)) g w =
        tangentSpaceCastModel 𝓘(ℝ, E' × ℝ) (Φ g) (mfderiv I 𝓘(ℝ, E' × ℝ) Φ g w) := by
    rw [DFunLike.congr_fun hhas_prod.mfderiv w]
    exact TauCeti.SemidirectProdR.mfderiv_toProdDiffeomorph (Φ g) (mfderiv I 𝓘(ℝ, E' × ℝ) Φ g w)
  have hprod_eq :
      mfderiv I 𝓘(ℝ, E' × ℝ) (fun y ↦ TauCeti.SemidirectProdR.toProd A (Φ y)) g w =
        (TauCeti.SemidirectProdR.expOp A (Φ g).vert
            ((TauCeti.SemidirectProdR.ofProd A).symm (mfderiv I 𝓘(ℝ, E' × ℝ) Φ 1 ξ)).1,
          ((TauCeti.SemidirectProdR.ofProd A).symm (mfderiv I 𝓘(ℝ, E' × ℝ) Φ 1 ξ)).2) :=
    htoProd.trans (hcast.trans hcast_rhs)
  have h1 : mfderiv I 𝓘(ℝ, E') (fun y ↦ (Φ y).horiz) g w =
      (mfderiv I 𝓘(ℝ, E' × ℝ) (fun y ↦ TauCeti.SemidirectProdR.toProd A (Φ y)) g w).1 := by
    have hfun : (fun y : G ↦ (Φ y).horiz) =
        (ContinuousLinearMap.fst ℝ E' ℝ) ∘ (fun y ↦ TauCeti.SemidirectProdR.toProd A (Φ y)) :=
      funext fun y ↦ by simp only [Function.comp_apply, ContinuousLinearMap.coe_fst',
        TauCeti.SemidirectProdR.horiz_def]
    have hhas := (ContinuousLinearMap.fst ℝ E' ℝ).hasMFDerivAt.comp g
      hhas_prod.mdifferentiableAt.hasMFDerivAt
    have hmf : mfderiv I 𝓘(ℝ, E')
        ((ContinuousLinearMap.fst ℝ E' ℝ) ∘ (fun y ↦ TauCeti.SemidirectProdR.toProd A (Φ y))) g =
        (ContinuousLinearMap.fst ℝ E' ℝ).comp
          (mfderiv I 𝓘(ℝ, E' × ℝ) (fun y ↦ TauCeti.SemidirectProdR.toProd A (Φ y)) g) :=
      hhas.mfderiv
    rw [hfun]
    exact DFunLike.congr_fun hmf w
  have h2 : mfderiv I 𝓘(ℝ, ℝ) (fun y ↦ (Φ y).vert) g w =
      (mfderiv I 𝓘(ℝ, E' × ℝ) (fun y ↦ TauCeti.SemidirectProdR.toProd A (Φ y)) g w).2 := by
    have hfun : (fun y : G ↦ (Φ y).vert) =
        (ContinuousLinearMap.snd ℝ E' ℝ) ∘ (fun y ↦ TauCeti.SemidirectProdR.toProd A (Φ y)) :=
      funext fun y ↦ by simp only [Function.comp_apply, ContinuousLinearMap.coe_snd',
        TauCeti.SemidirectProdR.vert_def]
    have hhas := (ContinuousLinearMap.snd ℝ E' ℝ).hasMFDerivAt.comp g
      hhas_prod.mdifferentiableAt.hasMFDerivAt
    have hmf : mfderiv I 𝓘(ℝ, ℝ)
        ((ContinuousLinearMap.snd ℝ E' ℝ) ∘ (fun y ↦ TauCeti.SemidirectProdR.toProd A (Φ y))) g =
        (ContinuousLinearMap.snd ℝ E' ℝ).comp
          (mfderiv I 𝓘(ℝ, E' × ℝ) (fun y ↦ TauCeti.SemidirectProdR.toProd A (Φ y)) g) :=
      hhas.mfderiv
    rw [hfun]
    exact DFunLike.congr_fun hmf w
  have h2' := congrArg Prod.snd hprod_eq
  exact ⟨h1.trans (congrArg Prod.fst hprod_eq), h2.trans h2'⟩

/-- Global Lie group integration into a Banach solvable semidirect product `E' ⋊_A ℝ`:
every Lie algebra homomorphism `ψ : 𝔤 → 𝔤_A` from a finite-dimensional simply connected smooth
Hausdorff real Lie group `G` lifts uniquely to a smooth Lie group homomorphism
`Φ : G → E' ⋊_A ℝ` with `dΦ₁ = ψ`. -/
theorem existsUnique_contMDiffMonoidMorphism_semidirectProdR
    [FiniteDimensional ℝ E] [T2Space G] [SimplyConnectedSpace G]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
    {A : E' →L[ℝ] E'}
    (ψ : GroupLieAlgebra I G →ₗ⁅ℝ⁆
      GroupLieAlgebra 𝓘(ℝ, E' × ℝ) (TauCeti.SemidirectProdR A)) :
    ∃! Φ : ContMDiffMonoidMorphism I 𝓘(ℝ, E' × ℝ) ∞ G (TauCeti.SemidirectProdR A),
      ∀ v : GroupLieAlgebra I G, mfderiv I 𝓘(ℝ, E' × ℝ) Φ 1 v = ψ v := by
  let ψProd : E →ₗ[ℝ] E' × ℝ :=
    (TauCeti.SemidirectProdR.ofProd A).symm.toLinearMap.comp ψ.toLinearMap
  let ψ1 : E →L[ℝ] E' :=
    LinearMap.toContinuousLinearMap ((LinearMap.fst ℝ E' ℝ).comp ψProd)
  let ψ0 : E →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap ((LinearMap.snd ℝ E' ℝ).comp ψProd)
  have hψ1_apply (ξ : GroupLieAlgebra I G) :
      ψ1 ξ = ((TauCeti.SemidirectProdR.ofProd A).symm (ψ ξ)).1 := rfl
  have hψ0_apply (ξ : GroupLieAlgebra I G) :
      ψ0 ξ = ((TauCeti.SemidirectProdR.ofProd A).symm (ψ ξ)).2 := rfl
  have hbr0 (ξ η : GroupLieAlgebra I G) : ψ0 (⁅ξ, η⁆ : GroupLieAlgebra I G) = 0 := by
    rw [hψ0_apply ⁅ξ, η⁆, ψ.map_lie, TauCeti.SemidirectProdR.ofProd_symm_bracket]
  have hbr1 (ξ η : GroupLieAlgebra I G) :
      ψ1 (⁅ξ, η⁆ : GroupLieAlgebra I G) = ψ0 ξ • A (ψ1 η) - ψ0 η • A (ψ1 ξ) := by
    rw [hψ1_apply ⁅ξ, η⁆, ψ.map_lie, TauCeti.SemidirectProdR.ofProd_symm_bracket]; rfl
  -- Step 1: closed left-invariant scalar 1-form θ₀ and its primitive t : G → ℝ
  let θ0 : TauCeti.SmoothForm I G ℝ 1 :=
    ⟨fun g ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I g) ℝ (0 : Fin 1)
        (ψ0.comp (mfderiv I I (g⁻¹ * ·) g)), by
      refine TauCeti.IsSmoothForm.mem_smoothBundleForms <|
        TauCeti.isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply.mpr fun x₀ v ↦ ?_
      have hfun : (fun y : G ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I y) ℝ
          (0 : Fin 1) (ψ0.comp (mfderiv I I (y⁻¹ * ·) y))
          ((trivializationAt E (TangentSpace I) x₀).symmL ℝ y ∘ v)) =
          fun y : G ↦ ψ0 (((mfderiv I I (y⁻¹ * ·) y).comp
            ((trivializationAt E (TangentSpace I) x₀).symmL ℝ y)) (v 0)) := rfl
      rw [hfun]
      exact (ψ0.contDiff (n := ∞)).comp_contMDiffAt
        (((ContinuousLinearMap.apply ℝ E (v 0)).contDiff (n := ∞)).comp_contMDiffAt
          (contMDiffAt_mfderiv_inv_mul_comp_symmL (I := I) (G := G) x₀))⟩
  have hθ0_apply (g : G) (w : TangentSpace I g) :
      θ0.val g ![w] = ψ0 (mfderiv I I (g⁻¹ * ·) g w) := rfl
  have hθ0_closed : TauCeti.mextDeriv θ0.val = 0 := by
    refine mextDeriv_eq_zero_of_mulInvariant θ0 fun g X Y ↦ ?_
    rw [TauCeti.SmoothForm.mextDeriv_apply_one
      ((contMDiff_mulInvariantVectorField_infty X).mdifferentiable (by simp) g)
      ((contMDiff_mulInvariantVectorField_infty Y).mdifferentiable (by simp) g)]
    have hconst (Z : GroupLieAlgebra I G) :
        (fun y : G ↦ θ0.val y ![mulInvariantVectorField Z y]) = fun _ ↦ ψ0 Z := funext fun y ↦ by
      rw [hθ0_apply, TauCeti.mfderiv_inv_mul_mulInvariantVectorField]
    rw [hconst Y, hconst X, mvfderiv_const, mvfderiv_const, zero_apply, zero_apply, sub_zero,
      zero_sub, mlieBracket_mulInvariant_apply, hθ0_apply,
      TauCeti.mfderiv_inv_mul_mulInvariantVectorField, hbr0, neg_zero]
  obtain ⟨t, ht_smooth, ht1, hdt⟩ := exists_smooth_primitive_at_one θ0 hθ0_closed
  -- Step 2: closed E'-valued 1-form ωForm and its primitive v : G → E'
  have hω_smooth : TauCeti.IsSmoothForm I ∞
      (fun g : G ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I g) E' (0 : Fin 1)
        (((TauCeti.SemidirectProdR.expOp A (t g)).comp ψ1).comp (mfderiv I I (g⁻¹ * ·) g))) := by
    refine TauCeti.isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply.mpr fun x₀ v ↦ ?_
    have hfun : (fun y : G ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I y) E'
        (0 : Fin 1)
        (((TauCeti.SemidirectProdR.expOp A (t y)).comp ψ1).comp (mfderiv I I (y⁻¹ * ·) y))
        ((trivializationAt E (TangentSpace I) x₀).symmL ℝ y ∘ v)) =
        fun y : G ↦ TauCeti.SemidirectProdR.expOp A (t y)
          (ψ1 (((mfderiv I I (y⁻¹ * ·) y).comp
            ((trivializationAt E (TangentSpace I) x₀).symmL ℝ y)) (v 0))) := rfl
    rw [hfun]
    have hexp : ContMDiffAt I 𝓘(ℝ, E' →L[ℝ] E') ∞
        (fun y : G ↦ TauCeti.SemidirectProdR.expOp A (t y)) x₀ :=
      ((TauCeti.SemidirectProdR.contDiff_expOp A).of_le
        (show (∞ : ℕ∞ω) ≤ ω from le_top)).comp_contMDiffAt ht_smooth.contMDiffAt
    have hvec : ContMDiffAt I 𝓘(ℝ, E') ∞
        (fun y : G ↦ ψ1 (((mfderiv I I (y⁻¹ * ·) y).comp
          ((trivializationAt E (TangentSpace I) x₀).symmL ℝ y)) (v 0))) x₀ :=
      (ψ1.contDiff (n := ∞)).comp_contMDiffAt
        (((ContinuousLinearMap.apply ℝ E (v 0)).contDiff (n := ∞)).comp_contMDiffAt
          (contMDiffAt_mfderiv_inv_mul_comp_symmL (I := I) (G := G) x₀))
    exact hexp.clm_apply hvec
  let ωForm : TauCeti.SmoothForm I G E' 1 := ⟨_, hω_smooth.mem_smoothBundleForms⟩
  have hω_apply (g : G) (w : TangentSpace I g) :
      ωForm.val g ![w] =
          TauCeti.SemidirectProdR.expOp A (t g) (ψ1 (mfderiv I I (g⁻¹ * ·) g w)) := rfl
  have hω_closed : TauCeti.mextDeriv ωForm.val = 0 := by
    refine mextDeriv_eq_zero_of_mulInvariant ωForm fun g X Y ↦ ?_
    rw [TauCeti.SmoothForm.mextDeriv_apply_one
      ((contMDiff_mulInvariantVectorField_infty X).mdifferentiable (by simp) g)
      ((contMDiff_mulInvariantVectorField_infty Y).mdifferentiable (by simp) g)]
    have hderiv (Z W : GroupLieAlgebra I G) :
        mvfderiv I (fun y : G ↦ ωForm.val y ![mulInvariantVectorField W y]) g
            (mulInvariantVectorField Z g) =
          ψ0 Z • TauCeti.SemidirectProdR.expOp A (t g) (A (ψ1 W)) := by
      have hfun : (fun y : G ↦ ωForm.val y ![mulInvariantVectorField W y]) =
          (fun s : ℝ ↦ TauCeti.SemidirectProdR.expOp A s (ψ1 W)) ∘ t := funext fun y ↦ by
        rw [hω_apply, TauCeti.mfderiv_inv_mul_mulInvariantVectorField]; rfl
      rw [mvfderiv_eq_mfderiv_apply, hfun]
      have hd1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E')
          (fun s : ℝ ↦ TauCeti.SemidirectProdR.expOp A s (ψ1 W)) (t g)
          (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
            (TauCeti.SemidirectProdR.expOp A (t g) (A (ψ1 W)))) :=
        (TauCeti.SemidirectProdR.hasDerivAt_expOp_apply A (ψ1 W) (t g)).hasFDerivAt.hasMFDerivAt
      have hcomp := (hd1.comp g (ht_smooth.mdifferentiable (by simp) g).hasMFDerivAt).mfderiv
      rw [hcomp]
      change ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          (TauCeti.SemidirectProdR.expOp A (t g) (A (ψ1 W)))
          (mfderiv I 𝓘(ℝ, ℝ) t g (mulInvariantVectorField Z g)) =
        ψ0 Z • TauCeti.SemidirectProdR.expOp A (t g) (A (ψ1 W))
      rw [hdt g (mulInvariantVectorField Z g), hθ0_apply,
        TauCeti.mfderiv_inv_mul_mulInvariantVectorField]
      simp
    rw [hderiv X Y, hderiv Y X, mlieBracket_mulInvariant_apply, hω_apply,
      TauCeti.mfderiv_inv_mul_mulInvariantVectorField, hbr1, map_sub, map_smul, map_smul, sub_self]
  obtain ⟨v, hv_smooth, hv1, hdv⟩ := exists_smooth_primitive_at_one ωForm hω_closed
  -- Step 3: assemble Φ(g) = (v(g), t(g)) and prove multiplicativity via constancy
  have ht_mul (g h : G) : t (g * h) = t g + t h := by
    let f0 : G → ℝ := fun y ↦ t (g * y) - t y
    have hf0_diff : MDifferentiable I 𝓘(ℝ, ℝ) f0 :=
      (ht_smooth.comp (contMDiff_mul_left (a := g) (I := I) (n := ∞)) |>.sub ht_smooth
        |>.mdifferentiable (by simp))
    have hf0_zero (y : G) : mfderiv I 𝓘(ℝ, ℝ) f0 y = 0 := by
      have hhas :=
        ((ht_smooth.mdifferentiable (by simp) (g * y)).hasMFDerivAt.comp y
          ((contMDiff_mul_left (a := g) (I := I) (n := ∞)).mdifferentiable
            (by simp) y).hasMFDerivAt).sub (ht_smooth.mdifferentiable (by simp) y).hasMFDerivAt
      have hfun : f0 = t ∘ (g * ·) - t := rfl
      rw [hfun, hhas.mfderiv]
      ext w
      change (show ℝ from mfderiv I 𝓘(ℝ, ℝ) t (g * y) (mfderiv I I (g * ·) y w)) -
          (show ℝ from mfderiv I 𝓘(ℝ, ℝ) t y w) = 0
      rw [hdt (g * y), hdt y, hθ0_apply, hθ0_apply, mfderiv_inv_mul_comp_mul_left, sub_self]
    have hconst := hf0_diff.apply_eq_of_mfderiv_eq_zero hf0_zero h 1
    dsimp [f0] at hconst
    rw [mul_one, ht1, sub_zero] at hconst
    linarith
  have hv_mul (g h : G) :
      v (g * h) = v g + TauCeti.SemidirectProdR.expOp A (t g) (v h) := by
    let f1 : G → E' := fun y ↦ v (g * y) - TauCeti.SemidirectProdR.expOp A (t g) (v y)
    have hf1_smooth : ContMDiff I 𝓘(ℝ, E') ∞ f1 :=
      (hv_smooth.comp (contMDiff_mul_left (a := g) (I := I) (n := ∞))).sub
        (((TauCeti.SemidirectProdR.expOp A (t g)).contDiff (n := ∞)).comp_contMDiff hv_smooth)
    have hf1_zero (y : G) : mfderiv I 𝓘(ℝ, E') f1 y = 0 := by
      have hhas :=
        ((hv_smooth.mdifferentiable (by simp) (g * y)).hasMFDerivAt.comp y
          ((contMDiff_mul_left (a := g) (I := I) (n := ∞)).mdifferentiable
            (by simp) y).hasMFDerivAt).sub
          ((TauCeti.SemidirectProdR.expOp A (t g)).hasMFDerivAt.comp y
            (hv_smooth.mdifferentiable (by simp) y).hasMFDerivAt)
      have hfun : f1 = v ∘ (g * ·) - (TauCeti.SemidirectProdR.expOp A (t g)) ∘ v := rfl
      rw [hfun, hhas.mfderiv]
      ext w
      change (show E' from mfderiv I 𝓘(ℝ, E') v (g * y) (mfderiv I I (g * ·) y w)) -
          TauCeti.SemidirectProdR.expOp A (t g) (mfderiv I 𝓘(ℝ, E') v y w) = 0
      rw [hdv (g * y), hdv y, hω_apply, hω_apply, ht_mul g y, mfderiv_inv_mul_comp_mul_left,
        TauCeti.SemidirectProdR.expOp_apply_add, sub_self]
    have hconst := (hf1_smooth.mdifferentiable (by simp)).apply_eq_of_mfderiv_eq_zero hf1_zero h 1
    dsimp [f1] at hconst
    rw [mul_one, hv1, map_zero, sub_zero] at hconst
    exact eq_add_of_sub_eq hconst
  let Φ : ContMDiffMonoidMorphism I 𝓘(ℝ, E' × ℝ) ∞ G (TauCeti.SemidirectProdR A) :=
    { toFun := fun g ↦ TauCeti.SemidirectProdR.mk (A := A) (v g) (t g)
      map_one' := by
        ext
        · simp [hv1]
        · simp [ht1]
      map_mul' := fun g h ↦ by
        ext
        · simp [hv_mul g h]
        · simp [ht_mul g h]
      contMDiff_toFun := contMDiff_semidirectProdR_of_components hv_smooth ht_smooth }
  refine ⟨Φ, fun w ↦ ?_, fun Ψ hΨ ↦ ?_⟩
  · apply (TauCeti.SemidirectProdR.ofProd A).symm.injective
    have hcast := mfderiv_semidirectProdR_of_components (A := A)
      (hv_smooth.mdifferentiable (by simp) 1) (ht_smooth.mdifferentiable (by simp) 1) w
    have hΦ1 : TauCeti.SemidirectProdR.mk (A := A) (v 1) (t 1) = 1 := by
      ext <;> simp [hv1, ht1]
    have hcast1 :
        (TauCeti.SemidirectProdR.ofProd A).symm (mfderiv I 𝓘(ℝ, E' × ℝ) Φ 1 w) =
          (mfderiv I 𝓘(ℝ, E') v 1 w, mfderiv I 𝓘(ℝ, ℝ) t 1 w) := by
      rw [TauCeti.SemidirectProdR.ofProd_symm_eq]
      have hcast' : ∀ p : TauCeti.SemidirectProdR A,
          p = TauCeti.SemidirectProdR.mk (A := A) (v 1) (t 1) →
          tangentSpaceCastModel 𝓘(ℝ, E' × ℝ) p
            (mfderiv I 𝓘(ℝ, E' × ℝ) Φ 1 w) =
            (mfderiv I 𝓘(ℝ, E') v 1 w, mfderiv I 𝓘(ℝ, ℝ) t 1 w) := by
        rintro _ rfl
        exact hcast
      exact hcast' 1 hΦ1.symm
    rw [hcast1, hdv 1 w, hdt 1 w, hω_apply, hθ0_apply, ht1, TauCeti.SemidirectProdR.expOp_zero,
      one_apply_eq_self, mfderiv_one_inv_mul_apply]
    exact Prod.ext (hψ1_apply w) (hψ0_apply w)
  · -- Step 4: uniqueness among all smooth monoid morphisms with dΨ₁ = ψ
    apply DFunLike.ext
    intro g
    have hΨ_prod : ContMDiff I 𝓘(ℝ, E' × ℝ) ∞
        (fun y ↦ TauCeti.SemidirectProdR.toProd A (Ψ y)) := by
      have hfun : (fun y ↦ TauCeti.SemidirectProdR.toProd A (Ψ y)) =
          (TauCeti.SemidirectProdR.toProdDiffeomorph A) ∘ Ψ :=
        funext fun y ↦ by simp only [Function.comp_apply,
          TauCeti.SemidirectProdR.coe_toProdDiffeomorph]
      rw [hfun]
      exact ((TauCeti.SemidirectProdR.toProdDiffeomorph A).contMDiff.of_le (by simp)).comp
        Ψ.contMDiff_toFun
    have hΨ_horiz_diff : MDifferentiable I 𝓘(ℝ, E') (fun y ↦ (Ψ y).horiz) := by
      have hfun : (fun y ↦ (Ψ y).horiz) =
          (ContinuousLinearMap.fst ℝ E' ℝ) ∘ (fun y ↦ TauCeti.SemidirectProdR.toProd A (Ψ y)) :=
        funext fun y ↦ by simp only [Function.comp_apply, ContinuousLinearMap.coe_fst',
          TauCeti.SemidirectProdR.horiz_def]
      rw [hfun]
      exact (((ContinuousLinearMap.fst ℝ E' ℝ).contDiff (n := ∞)).comp_contMDiff
        hΨ_prod).mdifferentiable (by simp)
    have hΨ_vert_diff : MDifferentiable I 𝓘(ℝ, ℝ) (fun y ↦ (Ψ y).vert) := by
      have hfun : (fun y ↦ (Ψ y).vert) =
          (ContinuousLinearMap.snd ℝ E' ℝ) ∘ (fun y ↦ TauCeti.SemidirectProdR.toProd A (Ψ y)) :=
        funext fun y ↦ by simp only [Function.comp_apply, ContinuousLinearMap.coe_snd',
          TauCeti.SemidirectProdR.vert_def]
      rw [hfun]
      exact (((ContinuousLinearMap.snd ℝ E' ℝ).contDiff (n := ∞)).comp_contMDiff
        hΨ_prod).mdifferentiable (by simp)
    have hteq : ∀ y : G, (Ψ y).vert = t y := by
      have hdiff_zero : ∀ y : G, mfderiv I 𝓘(ℝ, ℝ) ((fun z ↦ (Ψ z).vert) - t) y = 0 := fun y ↦ by
        have hhas := (hΨ_vert_diff y).hasMFDerivAt.sub
          (ht_smooth.mdifferentiable (by simp) y).hasMFDerivAt
        rw [hhas.mfderiv]
        ext w
        let ξ : GroupLieAlgebra I G := mfderiv I I (y⁻¹ * ·) y w
        have h1 : (mfderiv I 𝓘(ℝ, ℝ) (fun z ↦ (Ψ z).vert) y w : ℝ) =
            ((TauCeti.SemidirectProdR.ofProd A).symm (mfderiv I 𝓘(ℝ, E' × ℝ) Ψ 1 ξ)).2 :=
          (mfderiv_horiz_vert_of_hom Ψ y w).2
        have h2 : (mfderiv I 𝓘(ℝ, ℝ) t y w : ℝ) =
            ((TauCeti.SemidirectProdR.ofProd A).symm (ψ ξ)).2 := by
          rw [hdt y w, hθ0_apply, ← hψ0_apply]
        change (show ℝ from mfderiv I 𝓘(ℝ, ℝ) (fun z ↦ (Ψ z).vert) y w) -
            (show ℝ from mfderiv I 𝓘(ℝ, ℝ) t y w) = 0
        rw [h1, hΨ ξ, h2, sub_self]
      have hconst := (hΨ_vert_diff.sub (ht_smooth.mdifferentiable (by simp)))
        |>.apply_eq_of_mfderiv_eq_zero hdiff_zero
      intro y
      have hy : (Ψ y).vert - t y = (Ψ 1).vert - t 1 := hconst y 1
      rw [map_one, TauCeti.SemidirectProdR.vert_one, ht1, sub_self] at hy
      exact sub_eq_zero.mp hy
    have hveq : ∀ y : G, (Ψ y).horiz = v y := by
      have hdiff_zero : ∀ y : G, mfderiv I 𝓘(ℝ, E') ((fun z ↦ (Ψ z).horiz) - v) y = 0 := fun y ↦ by
        have hhas := (hΨ_horiz_diff y).hasMFDerivAt.sub
          (hv_smooth.mdifferentiable (by simp) y).hasMFDerivAt
        rw [hhas.mfderiv]
        ext w
        let ξ : GroupLieAlgebra I G := mfderiv I I (y⁻¹ * ·) y w
        have h1 : (mfderiv I 𝓘(ℝ, E') (fun z ↦ (Ψ z).horiz) y w : E') =
            TauCeti.SemidirectProdR.expOp A (Ψ y).vert
              ((TauCeti.SemidirectProdR.ofProd A).symm (mfderiv I 𝓘(ℝ, E' × ℝ) Ψ 1 ξ)).1 :=
          (mfderiv_horiz_vert_of_hom Ψ y w).1
        have h2 : (mfderiv I 𝓘(ℝ, E') v y w : E') =
            TauCeti.SemidirectProdR.expOp A (t y)
              ((TauCeti.SemidirectProdR.ofProd A).symm (ψ ξ)).1 := by
          rw [hdv y w, hω_apply, ← hψ1_apply]
        change (show E' from mfderiv I 𝓘(ℝ, E') (fun z ↦ (Ψ z).horiz) y w) -
            (show E' from mfderiv I 𝓘(ℝ, E') v y w) = 0
        rw [h1, hΨ ξ, hteq y, h2, sub_self]
      have hconst := (hΨ_horiz_diff.sub (hv_smooth.mdifferentiable (by simp)))
        |>.apply_eq_of_mfderiv_eq_zero hdiff_zero
      intro y
      have hy : (Ψ y).horiz - v y = (Ψ 1).horiz - v 1 := hconst y 1
      rw [map_one, TauCeti.SemidirectProdR.horiz_one, hv1, sub_self] at hy
      exact sub_eq_zero.mp hy
    apply TauCeti.SemidirectProdR.ext
    · change (Ψ g).horiz = (TauCeti.SemidirectProdR.mk (A := A) (v g) (t g)).horiz
      rw [TauCeti.SemidirectProdR.horiz_mk]
      exact hveq g
    · change (Ψ g).vert = (TauCeti.SemidirectProdR.mk (A := A) (v g) (t g)).vert
      rw [TauCeti.SemidirectProdR.vert_mk]
      exact hteq g

/-- Covering-theoretic upgrade of global integration to a global smooth Lie group isomorphism:
when `E'` is finite-dimensional and `ψ : 𝔤 → 𝔤_A` is bijective, the unique smooth lift
`Φ : G → E' ⋊_A ℝ` is a global `C^∞` diffeomorphism and group isomorphism. -/
theorem existsUnique_diffeomorph_semidirectProdR
    [FiniteDimensional ℝ E] [T2Space G] [SimplyConnectedSpace G]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {A : E' →L[ℝ] E'}
    (ψ : GroupLieAlgebra I G →ₗ⁅ℝ⁆
      GroupLieAlgebra 𝓘(ℝ, E' × ℝ) (TauCeti.SemidirectProdR A))
    (hψ : Function.Bijective ψ) :
    ∃ Φ : G ≃ₘ^∞⟮I, 𝓘(ℝ, E' × ℝ)⟯ TauCeti.SemidirectProdR A,
      (∀ g h : G, Φ (g * h) = Φ g * Φ h) ∧
      (∀ v : GroupLieAlgebra I G, mfderiv I 𝓘(ℝ, E' × ℝ) Φ 1 v = ψ v) ∧
      ∀ Ψ : ContMDiffMonoidMorphism I 𝓘(ℝ, E' × ℝ) ∞ G (TauCeti.SemidirectProdR A),
        (∀ v : GroupLieAlgebra I G, mfderiv I 𝓘(ℝ, E' × ℝ) Ψ 1 v = ψ v) →
          ∀ g : G, Ψ g = Φ g := by
  obtain ⟨Φ₀, hΦ₀, huniq⟩ := existsUnique_contMDiffMonoidMorphism_semidirectProdR (I := I)
    (G := G) (A := A) ψ
  have hlie_bij : Function.Bijective (lieMap Φ₀) := by
    let eG := leftInvariantDerivationLieEquivGroupLieAlgebra
      (ContMDiffMul.isInteriorPoint (I := I) (G := G) (n := ∞) (by simp) (1 : G))
    let eH := leftInvariantDerivationLieEquivGroupLieAlgebra
      (ContMDiffMul.isInteriorPoint (I := 𝓘(ℝ, E' × ℝ)) (G := TauCeti.SemidirectProdR A)
        (n := ∞) (by simp) (1 : TauCeti.SemidirectProdR A))
    have hcomm : (eH ∘ lieMap Φ₀) = (ψ ∘ eG) := funext fun D ↦ by
      simp only [Function.comp_apply]
      exact (leftInvariantDerivationLieEquivGroupLieAlgebra_lieMap Φ₀ D).trans (hΦ₀ (eG D))
    have hcomp_bij : Function.Bijective (eH ∘ lieMap Φ₀) := by
      rw [hcomm]
      exact hψ.comp eG.bijective
    exact (Function.Bijective.of_comp_iff' eH.bijective (lieMap Φ₀)).mp hcomp_bij
  have hlocal : IsLocalDiffeomorph I 𝓘(ℝ, E' × ℝ) ∞ Φ₀ :=
    Φ₀.isLocalDiffeomorph_of_lieMap_bijective hlie_bij
  have hbij : Function.Bijective Φ₀ := by
    have : ContinuousMul G := ⟨(contMDiff_mul I ∞).continuous⟩
    have : ContinuousInv G := ⟨(contMDiff_inv (I := I) (n := ∞)).continuous⟩
    have : IsTopologicalGroup G := {}
    have : ContinuousMul (TauCeti.SemidirectProdR A) :=
      ⟨(contMDiff_mul 𝓘(ℝ, E' × ℝ) ω).continuous⟩
    have hlocH : IsLocalHomeomorph Φ₀ := hlocal.isLocalHomeomorph
    have hopen : IsOpen (Φ₀.toMonoidHom.range : Set (TauCeti.SemidirectProdR A)) := by
      rw [MonoidHom.coe_range]
      exact hlocH.isOpenMap.isOpen_range
    have hclopen : IsClopen (Φ₀.toMonoidHom.range : Set (TauCeti.SemidirectProdR A)) :=
      ⟨Φ₀.toMonoidHom.range.isClosed_of_isOpen hopen, hopen⟩
    have hrange : (Φ₀.toMonoidHom.range : Set (TauCeti.SemidirectProdR A)) = Set.univ :=
      hclopen.eq_univ ⟨1, Φ₀.toMonoidHom.range.one_mem⟩
    have hsurj : Function.Surjective Φ₀ := by
      rw [MonoidHom.coe_range] at hrange
      exact Set.range_eq_univ.mp hrange
    have hquot : Topology.IsQuotientMap Φ₀ :=
      hlocH.isOpenMap.isQuotientMap hlocH.continuous hsurj
    have hdisc : IsDiscrete (Φ₀.toMonoidHom.ker : Set G) :=
      isDiscrete_iff_forall_mem_exists_isOpen.mpr fun g hg ↦ by
        obtain ⟨U, hU_open, hgU, hU_inj⟩ := hlocH.isLocallyInjective g
        refine ⟨U, hU_open, Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr ⟨hgU, hg⟩)⟩
        rintro x ⟨hxU, hxker⟩
        exact hU_inj hxU hgU (hxker.trans hg.symm)
    have hcov : IsCoveringMap Φ₀ :=
      (hquot.isQuotientCoveringMap_of_isDiscrete_ker_monoidHom
        (f := Φ₀.toMonoidHom) hdisc).isCoveringMap
    exact ⟨hcov.injective, hsurj⟩
  let Φ : G ≃ₘ^∞⟮I, 𝓘(ℝ, E' × ℝ)⟯ TauCeti.SemidirectProdR A :=
    hlocal.diffeomorphOfBijective hbij
  have hcoe : ⇑Φ = ⇑Φ₀ := hlocal.coe_diffeomorphOfBijective hbij
  refine ⟨Φ, fun g h ↦ ?_, fun v ↦ ?_, fun Ψ hΨ g ↦ ?_⟩
  · rw [hcoe]; exact map_mul Φ₀ g h
  · rw [hcoe]; exact hΦ₀ v
  · rw [hcoe]; exact congrArg (fun f : ContMDiffMonoidMorphism I 𝓘(ℝ, E' × ℝ) ∞ G
      (TauCeti.SemidirectProdR A) ↦ f g) (huniq Ψ hΨ)

end GlobalIntegration

/-! ### 2. Positive and Non-Simply-Connected Sharpness Witnesses -/

section Witnesses

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-- Positive witness: on `ℝ² ⋊_Id ℝ`, the nontrivial Lie algebra automorphism
`ψ(u, τ) = (u + τ • e₀, τ)` (`ψ ≠ id`) lifts uniquely to the explicit nonlinear smooth Lie group
automorphism `Φ(x, s) = (x + (exp s - 1) • e₀, s)` (`Φ ≠ id`). -/
theorem exists_nontrivial_automorphism_semidirectProdR_fin2 :
    let E₂ := EuclideanSpace ℝ (Fin 2)
    let A : E₂ →L[ℝ] E₂ := ContinuousLinearMap.id ℝ E₂
    let G := TauCeti.SemidirectProdR A
    let b : E₂ := EuclideanSpace.single 0 1
    ∃ (ψ : GroupLieAlgebra 𝓘(ℝ, E₂ × ℝ) G →ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, E₂ × ℝ) G)
      (Φ : G ≃ₘ^∞⟮𝓘(ℝ, E₂ × ℝ), 𝓘(ℝ, E₂ × ℝ)⟯ G),
      Function.Bijective ψ ∧
      (∃ v, ψ v ≠ v) ∧
      (∃ g, Φ g ≠ g) ∧
      (∀ g h : G, Φ (g * h) = Φ g * Φ h) ∧
      (∀ v, mfderiv 𝓘(ℝ, E₂ × ℝ) 𝓘(ℝ, E₂ × ℝ) Φ 1 v = ψ v) ∧
      (∀ x : E₂, ∀ s : ℝ,
        Φ (TauCeti.SemidirectProdR.mk x s) =
          TauCeti.SemidirectProdR.mk (x + (Real.exp s - 1) • b) s) := by
  intro E₂ A G b
  let L : (E₂ × ℝ) →ₗ[ℝ] (E₂ × ℝ) :=
    { toFun := fun p ↦ (p.1 + p.2 • b, p.2)
      map_add' := fun p q ↦ by ext <;> simp [add_smul]; abel_nf
      map_smul' := fun c p ↦ by ext <;> simp [smul_add, mul_smul] }
  let L_inv : (E₂ × ℝ) →ₗ[ℝ] (E₂ × ℝ) :=
    { toFun := fun p ↦ (p.1 - p.2 • b, p.2)
      map_add' := fun p q ↦ by ext <;> simp [add_smul]; abel_nf
      map_smul' := fun c p ↦ by ext <;> simp [smul_sub, mul_smul] }
  let e := TauCeti.SemidirectProdR.ofProd A
  let ψ : GroupLieAlgebra 𝓘(ℝ, E₂ × ℝ) G →ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, E₂ × ℝ) G :=
    { toLinearMap := e.toLinearMap.comp (L.comp e.symm.toLinearMap)
      map_lie' := by
        intro x y
        apply e.symm.injective
        change e.symm (e (L (e.symm ⁅x, y⁆))) = e.symm ⁅e (L (e.symm x)), e (L (e.symm y))⁆
        rw [e.symm_apply_apply, TauCeti.SemidirectProdR.ofProd_symm_bracket,
          TauCeti.SemidirectProdR.ofProd_symm_bracket]
        simp only [e, ContinuousLinearEquiv.symm_apply_apply,
          L, LinearMap.coe_mk, AddHom.coe_mk, zero_smul, add_zero]
        apply Prod.ext
        · simp only [A, ContinuousLinearMap.id_apply, smul_add, smul_smul]
          rw [mul_comm ((TauCeti.SemidirectProdR.ofProd (ContinuousLinearMap.id ℝ E₂)).symm x).2
            ((TauCeti.SemidirectProdR.ofProd (ContinuousLinearMap.id ℝ E₂)).symm y).2]
          abel
        · rfl }
  have hψ_apply (x : GroupLieAlgebra 𝓘(ℝ, E₂ × ℝ) G) : ψ x = e (L (e.symm x)) := rfl
  have hψ_bij : Function.Bijective ψ := by
    refine Function.bijective_iff_has_inverse.mpr
      ⟨fun x ↦ e (L_inv (e.symm x)), fun x ↦ ?_, fun x ↦ ?_⟩
    · apply e.symm.injective
      rw [hψ_apply]
      simp only [ContinuousLinearEquiv.symm_apply_apply]
      ext <;> simp [L, L_inv]
    · apply e.symm.injective
      rw [hψ_apply]
      simp only [ContinuousLinearEquiv.symm_apply_apply]
      ext <;> simp [L, L_inv]
  obtain ⟨Φ, hΦ_mul, hΦ_deriv, hΦ_uniq⟩ :=
    existsUnique_diffeomorph_semidirectProdR (I := 𝓘(ℝ, E₂ × ℝ)) (G := G) (A := A) ψ hψ_bij
  have hexp_id (s : ℝ) (u : E₂) :
      TauCeti.SemidirectProdR.expOp A s u = Real.exp s • u := by
    rw [TauCeti.SemidirectProdR.expOp_def]
    have hsmul : s • A = algebraMap ℝ (E₂ →L[ℝ] E₂) s := by
      ext v; simp [A, Algebra.algebraMap_eq_smul_one]
    rw [hsmul, ← NormedSpace.algebraMap_exp_comm (𝕂 := ℝ) (𝔸 := E₂ →L[ℝ] E₂) s]
    simp [Algebra.algebraMap_eq_smul_one, Real.exp_eq_exp_ℝ]
  let Φexp_fun : G → G := fun p ↦
    TauCeti.SemidirectProdR.mk (A := A) (p.horiz + (Real.exp p.vert - 1) • b) p.vert
  have hΦexp_smooth : ContMDiff 𝓘(ℝ, E₂ × ℝ) 𝓘(ℝ, E₂ × ℝ) ∞ Φexp_fun := by
    have hhoriz : ContMDiff 𝓘(ℝ, E₂ × ℝ) 𝓘(ℝ, E₂) ∞ (fun p : G ↦ p.horiz) := by
      have hfun : (fun p : G ↦ p.horiz) =
          (ContinuousLinearMap.fst ℝ E₂ ℝ) ∘ (TauCeti.SemidirectProdR.toProdDiffeomorph A) :=
        funext fun p ↦ by simp only [Function.comp_apply, ContinuousLinearMap.coe_fst',
          TauCeti.SemidirectProdR.coe_toProdDiffeomorph, TauCeti.SemidirectProdR.horiz_def]
      rw [hfun]
      exact ((ContinuousLinearMap.fst ℝ E₂ ℝ).contDiff (n := ∞)).comp_contMDiff
        ((TauCeti.SemidirectProdR.toProdDiffeomorph A).contMDiff.of_le (by simp))
    have hvert : ContMDiff 𝓘(ℝ, E₂ × ℝ) 𝓘(ℝ, ℝ) ∞ (fun p : G ↦ p.vert) := by
      have hfun : (fun p : G ↦ p.vert) =
          (ContinuousLinearMap.snd ℝ E₂ ℝ) ∘ (TauCeti.SemidirectProdR.toProdDiffeomorph A) :=
        funext fun p ↦ by simp only [Function.comp_apply, ContinuousLinearMap.coe_snd',
          TauCeti.SemidirectProdR.coe_toProdDiffeomorph, TauCeti.SemidirectProdR.vert_def]
      rw [hfun]
      exact ((ContinuousLinearMap.snd ℝ E₂ ℝ).contDiff (n := ∞)).comp_contMDiff
        ((TauCeti.SemidirectProdR.toProdDiffeomorph A).contMDiff.of_le (by simp))
    have hshift : ContMDiff 𝓘(ℝ, E₂ × ℝ) 𝓘(ℝ, E₂) ∞
        (fun p : G ↦ (Real.exp p.vert - 1) • b) :=
      ((Real.contDiff_exp.sub contDiff_const).smul contDiff_const).comp_contMDiff hvert
    exact contMDiff_semidirectProdR_of_components (hhoriz.add hshift) hvert
  let Φexp : ContMDiffMonoidMorphism 𝓘(ℝ, E₂ × ℝ) 𝓘(ℝ, E₂ × ℝ) ∞ G G :=
    { toFun := Φexp_fun
      map_one' := by
        ext
        · simp [Φexp_fun]
        · simp [Φexp_fun]
      map_mul' := fun p q ↦ by
        apply TauCeti.SemidirectProdR.ext
        · dsimp only [Φexp_fun]
          rw [TauCeti.SemidirectProdR.horiz_mk, TauCeti.SemidirectProdR.horiz_mul,
            TauCeti.SemidirectProdR.horiz_mul, TauCeti.SemidirectProdR.horiz_mk,
            TauCeti.SemidirectProdR.horiz_mk, TauCeti.SemidirectProdR.vert_mul,
            TauCeti.SemidirectProdR.vert_mk, hexp_id, hexp_id, Real.exp_add]
          rw [smul_add, smul_smul, mul_sub, mul_one, sub_smul, sub_smul, sub_smul, one_smul]
          abel
        · dsimp only [Φexp_fun]
          rw [TauCeti.SemidirectProdR.vert_mk, TauCeti.SemidirectProdR.vert_mul,
            TauCeti.SemidirectProdR.vert_mul, TauCeti.SemidirectProdR.vert_mk,
            TauCeti.SemidirectProdR.vert_mk]
      contMDiff_toFun := hΦexp_smooth }
  have hΦexp_deriv (w : GroupLieAlgebra 𝓘(ℝ, E₂ × ℝ) G) :
      mfderiv 𝓘(ℝ, E₂ × ℝ) 𝓘(ℝ, E₂ × ℝ) Φexp 1 w = ψ w := by
    apply e.symm.injective
    have h1 : HasFDerivAt (fun p : E₂ × ℝ ↦ (p.1 + (Real.exp p.2 - 1) • b, p.2))
        ((ContinuousLinearMap.fst ℝ E₂ ℝ +
          (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) b).comp
            (ContinuousLinearMap.snd ℝ E₂ ℝ)).prod (ContinuousLinearMap.snd ℝ E₂ ℝ))
        (0 : E₂ × ℝ) := by
      have hexp0 : HasDerivAt (fun s : ℝ ↦ Real.exp s - 1) 1 0 := by
        simpa using (Real.hasDerivAt_exp 0).sub_const 1
      have hsc_deriv : HasDerivAt (fun s : ℝ ↦ (Real.exp s - 1) • b) b 0 := by
        simpa using hexp0.smul_const b
      have hsc : HasFDerivAt (fun p : E₂ × ℝ ↦ (Real.exp p.2 - 1) • b)
          ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) b).comp
            (ContinuousLinearMap.snd ℝ E₂ ℝ)) (0 : E₂ × ℝ) := by
        have hcomp := hsc_deriv.hasFDerivAt.comp (0 : E₂ × ℝ)
          (ContinuousLinearMap.snd ℝ E₂ ℝ).hasFDerivAt
        have heq : (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) b).comp
            (ContinuousLinearMap.snd ℝ E₂ ℝ) =
            (ContinuousLinearMap.toSpanSingleton ℝ b).comp (ContinuousLinearMap.snd ℝ E₂ ℝ) := by
          ext x <;> simp
        rwa [heq]
      exact ((ContinuousLinearMap.fst ℝ E₂ ℝ).hasFDerivAt.add hsc).prodMk
        (ContinuousLinearMap.snd ℝ E₂ ℝ).hasFDerivAt
    have hcomp_eq :
        (⇑(TauCeti.SemidirectProdR.toProdDiffeomorph A) ∘ ⇑Φexp) =
          (fun p : E₂ × ℝ ↦ (p.1 + (Real.exp p.2 - 1) • b, p.2)) ∘
            ⇑(TauCeti.SemidirectProdR.toProdDiffeomorph A) := funext fun p ↦ by
      simp only [Function.comp_apply, TauCeti.SemidirectProdR.coe_toProdDiffeomorph]
      change TauCeti.SemidirectProdR.toProd A (Φexp_fun p) = _
      simp only [Φexp_fun, TauCeti.SemidirectProdR.toProd_mk,
        TauCeti.SemidirectProdR.horiz_def, TauCeti.SemidirectProdR.vert_def]
    have hmf1 : HasMFDerivAt 𝓘(ℝ, E₂ × ℝ) 𝓘(ℝ, E₂ × ℝ)
        (⇑(TauCeti.SemidirectProdR.toProdDiffeomorph A) ∘ ⇑Φexp) (1 : G)
        ((mfderiv 𝓘(ℝ, E₂ × ℝ) 𝓘(ℝ, E₂ × ℝ) (TauCeti.SemidirectProdR.toProdDiffeomorph A)
          (Φexp 1)).comp (mfderiv 𝓘(ℝ, E₂ × ℝ) 𝓘(ℝ, E₂ × ℝ) Φexp 1)) :=
      ((TauCeti.SemidirectProdR.toProdDiffeomorph A).contMDiff.mdifferentiable
        (by simp) (Φexp 1)).hasMFDerivAt.comp (1 : G)
        (Φexp.contMDiff_toFun.mdifferentiable (by simp) 1).hasMFDerivAt
    let dProd1 : TangentSpace 𝓘(ℝ, E₂ × ℝ) (1 : G) →L[ℝ] E₂ × ℝ :=
      mfderiv 𝓘(ℝ, E₂ × ℝ) 𝓘(ℝ, E₂ × ℝ) (TauCeti.SemidirectProdR.toProdDiffeomorph A) 1
    have hmf2 : HasMFDerivAt 𝓘(ℝ, E₂ × ℝ) 𝓘(ℝ, E₂ × ℝ)
        ((fun p : E₂ × ℝ ↦ (p.1 + (Real.exp p.2 - 1) • b, p.2)) ∘
          ⇑(TauCeti.SemidirectProdR.toProdDiffeomorph A)) (1 : G)
        ((((ContinuousLinearMap.fst ℝ E₂ ℝ +
          (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) b).comp
            (ContinuousLinearMap.snd ℝ E₂ ℝ)).prod (ContinuousLinearMap.snd ℝ E₂ ℝ))).comp
          dProd1) := by
      have h0 : (TauCeti.SemidirectProdR.toProdDiffeomorph A) (1 : G) = (0 : E₂ × ℝ) := by
        simp only [TauCeti.SemidirectProdR.coe_toProdDiffeomorph,
          TauCeti.SemidirectProdR.toProd_one]
      exact (h0 ▸ h1.hasMFDerivAt).comp (1 : G)
        ((TauCeti.SemidirectProdR.toProdDiffeomorph A).contMDiff.mdifferentiable
          (by simp) 1).hasMFDerivAt
    have hEq := hasMFDerivAt_unique hmf1 (hcomp_eq ▸ hmf2)
    have heq := DFunLike.congr_fun hEq w
    have hLval :
        ((mfderiv 𝓘(ℝ, E₂ × ℝ) 𝓘(ℝ, E₂ × ℝ) (TauCeti.SemidirectProdR.toProdDiffeomorph A)
          (Φexp 1)).comp (mfderiv 𝓘(ℝ, E₂ × ℝ) 𝓘(ℝ, E₂ × ℝ) Φexp 1)) w =
          tangentSpaceCastModel 𝓘(ℝ, E₂ × ℝ) (1 : G)
            (mfderiv 𝓘(ℝ, E₂ × ℝ) 𝓘(ℝ, E₂ × ℝ) Φexp 1 w) := by
      have h1 : mfderiv 𝓘(ℝ, E₂ × ℝ) 𝓘(ℝ, E₂ × ℝ)
          (TauCeti.SemidirectProdR.toProdDiffeomorph A) (Φexp 1)
          (mfderiv 𝓘(ℝ, E₂ × ℝ) 𝓘(ℝ, E₂ × ℝ) Φexp 1 w) =
          tangentSpaceCastModel 𝓘(ℝ, E₂ × ℝ) (Φexp 1)
            (mfderiv 𝓘(ℝ, E₂ × ℝ) 𝓘(ℝ, E₂ × ℝ) Φexp 1 w) :=
        TauCeti.SemidirectProdR.mfderiv_toProdDiffeomorph (Φexp 1) _
      exact h1
    have hRval :
        ((((ContinuousLinearMap.fst ℝ E₂ ℝ +
          (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) b).comp
            (ContinuousLinearMap.snd ℝ E₂ ℝ)).prod (ContinuousLinearMap.snd ℝ E₂ ℝ))).comp
          dProd1) w =
          ((ContinuousLinearMap.fst ℝ E₂ ℝ +
            (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) b).comp
              (ContinuousLinearMap.snd ℝ E₂ ℝ)).prod (ContinuousLinearMap.snd ℝ E₂ ℝ))
            (tangentSpaceCastModel 𝓘(ℝ, E₂ × ℝ) (1 : G) w) := by
      rw [ContinuousLinearMap.comp_apply]
      congr 1
      exact TauCeti.SemidirectProdR.mfderiv_toProdDiffeomorph (1 : G) w
    have heq1 := hLval.symm.trans (heq.trans hRval)
    rw [hψ_apply, ContinuousLinearEquiv.symm_apply_apply]
    rw [show e.symm = tangentSpaceCastModel 𝓘(ℝ, E₂ × ℝ) (1 : G) from
      TauCeti.SemidirectProdR.ofProd_symm_eq A, heq1]
    ext <;> simp [L]
  have hΦ_eq : ∀ g : G, Φ g = Φexp g := fun g ↦ (hΦ_uniq Φexp hΦexp_deriv g).symm
  have hb_ne : b ≠ 0 := by
    intro h0
    have := congrArg (fun v : E₂ ↦ v 0) h0
    simp [b] at this
  refine ⟨ψ, Φ, hψ_bij, ?_, ?_, hΦ_mul, hΦ_deriv, fun x s ↦ ?_⟩
  · refine ⟨e (0, 1), fun h ↦ hb_ne ?_⟩
    have h1 := congrArg (fun v ↦ (e.symm v).1) h
    rw [hψ_apply] at h1
    simpa [L, e] using h1
  · refine ⟨TauCeti.SemidirectProdR.mk 0 1, fun h ↦ hb_ne ?_⟩
    rw [hΦ_eq] at h
    have h1 := congrArg TauCeti.SemidirectProdR.horiz h
    change (Φexp_fun (TauCeti.SemidirectProdR.mk 0 1)).horiz =
      (TauCeti.SemidirectProdR.mk (A := A) 0 1).horiz at h1
    simp only [Φexp_fun, TauCeti.SemidirectProdR.horiz_mk, TauCeti.SemidirectProdR.vert_mk,
      zero_add] at h1
    have hpos : Real.exp 1 - 1 ≠ 0 := sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr one_pos).ne'
    exact (smul_eq_zero.mp h1).resolve_left hpos
  · rw [hΦ_eq]
    change Φexp_fun (TauCeti.SemidirectProdR.mk x s) = _
    simp only [Φexp_fun, TauCeti.SemidirectProdR.horiz_mk, TauCeti.SemidirectProdR.vert_mk]

/-- Sharpness (compactness obstruction): every continuous group homomorphism from the circle
`Circle` into any Banach solvable semidirect product `TauCeti.SemidirectProdR A` has identically
vanishing vertical coordinate. -/
theorem vert_eq_zero_of_continuous_hom_circle
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
    {A : E' →L[ℝ] E'}
    (Φ : Circle →* TauCeti.SemidirectProdR A) (hΦ : Continuous Φ) (z : Circle) :
    (Φ z).vert = 0 := by
  let t : Circle → ℝ := fun w ↦ (Φ w).vert
  have ht_cont : Continuous t := by
    have hfun : t = Prod.snd ∘ ⇑(TauCeti.SemidirectProdR.toProdDiffeomorph A) ∘ ⇑Φ :=
      funext fun w ↦ by simp only [t, Function.comp_apply,
        TauCeti.SemidirectProdR.coe_toProdDiffeomorph, TauCeti.SemidirectProdR.vert_def]
    rw [hfun]
    exact continuous_snd.comp ((TauCeti.SemidirectProdR.toProdDiffeomorph A).continuous.comp hΦ)
  have ht_mul (w₁ w₂ : Circle) : t (w₁ * w₂) = t w₁ + t w₂ := by
    change (Φ (w₁ * w₂)).vert = (Φ w₁).vert + (Φ w₂).vert
    rw [map_mul, TauCeti.SemidirectProdR.vert_mul]
  have ht_pow (n : ℕ) : t (z ^ n) = (n : ℝ) * t z := by
    induction n with
    | zero =>
      change (Φ 1).vert = (0 : ℕ) * t z
      rw [map_one, TauCeti.SemidirectProdR.vert_one]; simp
    | succ n ih =>
      rw [pow_succ, ht_mul, ih, Nat.cast_succ]; ring
  have hbdd : Bornology.IsBounded (Set.range t) := (isCompact_range ht_cont).isBounded
  obtain ⟨C, hC⟩ := Metric.isBounded_iff_subset_closedBall (0 : ℝ) |>.mp hbdd
  by_contra htz
  have hpos : 0 < |t z| := abs_pos.mpr htz
  obtain ⟨n, hn⟩ := exists_nat_gt (C / |t z|)
  have hmem : t (z ^ n) ∈ Metric.closedBall (0 : ℝ) C := hC ⟨z ^ n, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, ht_pow, abs_mul,
    Nat.abs_cast] at hmem
  have hlt : C < (n : ℝ) * |t z| := (div_lt_iff₀ hpos).mp hn
  linarith

/-- Sharpness of simple connectedness: on `Circle` (which is compact and not simply connected),
there exists a nonzero Lie algebra homomorphism
`ψ : GroupLieAlgebra (𝓡 1) Circle →ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, E' × ℝ) (TauCeti.SemidirectProdR A)`
with nontrivial vertical component that admits no smooth Lie group homomorphism lift
`Φ : ContMDiffMonoidMorphism (𝓡 1) 𝓘(ℝ, E' × ℝ) ∞ Circle (TauCeti.SemidirectProdR A)`. -/
theorem exists_circle_lieHom_no_contMDiffMonoidMorphism_lift
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
    (A : E' →L[ℝ] E') :
    ∃ ψ : GroupLieAlgebra (𝓡 1) Circle →ₗ⁅ℝ⁆
        GroupLieAlgebra 𝓘(ℝ, E' × ℝ) (TauCeti.SemidirectProdR A),
      ψ ≠ 0 ∧
      ¬ ∃ Φ : ContMDiffMonoidMorphism (𝓡 1) 𝓘(ℝ, E' × ℝ) ∞ Circle (TauCeti.SemidirectProdR A),
        ∀ v : GroupLieAlgebra (𝓡 1) Circle, mfderiv (𝓡 1) 𝓘(ℝ, E' × ℝ) Φ 1 v = ψ v := by
  let eC : LeftInvariantDerivation (𝓡 1) Circle ≃ₗ⁅ℝ⁆ GroupLieAlgebra (𝓡 1) Circle :=
    leftInvariantDerivationLieEquivGroupLieAlgebra
      (ContMDiffMul.isInteriorPoint (I := 𝓡 1) (G := Circle) (n := ∞) (by simp) (1 : Circle))
  let α : GroupLieAlgebra (𝓡 1) Circle →ₗ[ℝ] ℝ :=
    circleLieAlgebraEquiv.toLinearMap.comp eC.symm.toLinearMap
  let gen : GroupLieAlgebra (𝓡 1) Circle := eC circleExpGenerator
  have hα_gen : α gen = 1 := by
    change circleLieAlgebraEquiv (eC.symm (eC circleExpGenerator)) = 1
    rw [eC.symm_apply_apply, circleLieAlgebraEquiv_apply_generator]
  let ψ : GroupLieAlgebra (𝓡 1) Circle →ₗ⁅ℝ⁆
      GroupLieAlgebra 𝓘(ℝ, E' × ℝ) (TauCeti.SemidirectProdR A) :=
    { toLinearMap := LinearMap.smulRight α (TauCeti.SemidirectProdR.reebLie A)
      map_lie' := by
        intro x y
        have hrepr (u : GroupLieAlgebra (𝓡 1) Circle) : u = α u • gen := by
          apply eC.symm.injective
          apply circleLieAlgebraEquiv.injective
          change circleLieAlgebraEquiv (eC.symm u) =
            circleLieAlgebraEquiv (eC.symm (α u • eC circleExpGenerator))
          rw [map_smul, map_smul, eC.symm_apply_apply, circleLieAlgebraEquiv_apply_generator,
            smul_eq_mul, mul_one]; rfl
        have hbrC : ⁅x, y⁆ = 0 := by
          rw [hrepr x, hrepr y, smul_lie, lie_smul, lie_self, smul_zero, smul_zero]
        simp only [LinearMap.toFun_eq_coe, hbrC, map_zero, LinearMap.smulRight_apply]
        rw [smul_lie, lie_smul, TauCeti.SemidirectProdR.bracket_reebLie_reebLie,
          smul_zero, smul_zero] }
  have hψ_apply (u : GroupLieAlgebra (𝓡 1) Circle) :
      ψ u = α u • TauCeti.SemidirectProdR.reebLie A := rfl
  refine ⟨ψ, ?_, ?_⟩
  · intro h0
    have hval := DFunLike.congr_fun h0 gen
    rw [hψ_apply, hα_gen, one_smul] at hval
    exact TauCeti.SemidirectProdR.reebLie_ne_zero A hval
  · rintro ⟨Φ, hΦ⟩
    have hvert_zero : (fun z : Circle ↦ (Φ z).vert) = fun _ ↦ (0 : ℝ) :=
      funext fun z ↦ vert_eq_zero_of_continuous_hom_circle Φ.toMonoidHom
        Φ.contMDiff_toFun.continuous z
    have hfun_vert : (fun z : Circle ↦ (Φ z).vert) =
        ((ContinuousLinearMap.snd ℝ E' ℝ) ∘ ⇑(TauCeti.SemidirectProdR.toProdDiffeomorph A)) ∘
          ⇑Φ := funext fun z ↦ by
      simp only [Function.comp_apply, ContinuousLinearMap.coe_snd',
        TauCeti.SemidirectProdR.coe_toProdDiffeomorph, TauCeti.SemidirectProdR.vert_def]
    have hhas1 : HasMFDerivAt (𝓡 1) 𝓘(ℝ, ℝ) (fun z : Circle ↦ (Φ z).vert) 1 (0 : _ →L[ℝ] _) := by
      rw [hvert_zero]; exact hasMFDerivAt_const (0 : ℝ) (1 : Circle)
    let Lvert : TangentSpace 𝓘(ℝ, E' × ℝ) (Φ 1) →L[ℝ] ℝ :=
      (ContinuousLinearMap.snd ℝ E' ℝ).comp
        (show TangentSpace 𝓘(ℝ, E' × ℝ) (Φ 1) →L[ℝ] E' × ℝ from
          mfderiv 𝓘(ℝ, E' × ℝ) 𝓘(ℝ, E' × ℝ) (TauCeti.SemidirectProdR.toProdDiffeomorph A) (Φ 1))
    have hhas2 : HasMFDerivAt (𝓡 1) 𝓘(ℝ, ℝ) (fun z : Circle ↦ (Φ z).vert) 1
        (Lvert.comp (mfderiv (𝓡 1) 𝓘(ℝ, E' × ℝ) Φ 1)) := by
      rw [hfun_vert]
      exact ((ContinuousLinearMap.snd ℝ E' ℝ).hasMFDerivAt.comp (Φ 1)
        ((TauCeti.SemidirectProdR.toProdDiffeomorph A).contMDiff.mdifferentiable
          (by simp) (Φ 1)).hasMFDerivAt).comp (1 : Circle)
        (Φ.contMDiff_toFun.mdifferentiable (by simp) 1).hasMFDerivAt
    have hEq := hasMFDerivAt_unique hhas2 hhas1
    have h0 : Lvert (mfderiv (𝓡 1) 𝓘(ℝ, E' × ℝ) Φ 1 gen) = 0 := DFunLike.congr_fun hEq gen
    have hLval : Lvert (mfderiv (𝓡 1) 𝓘(ℝ, E' × ℝ) Φ 1 gen) =
        (tangentSpaceCastModel 𝓘(ℝ, E' × ℝ) (Φ 1) (mfderiv (𝓡 1) 𝓘(ℝ, E' × ℝ) Φ 1 gen)).2 :=
      congrArg Prod.snd
        (TauCeti.SemidirectProdR.mfderiv_toProdDiffeomorph (Φ 1)
          (mfderiv (𝓡 1) 𝓘(ℝ, E' × ℝ) Φ 1 gen))
    have h0' :
        (tangentSpaceCastModel 𝓘(ℝ, E' × ℝ) (1 : TauCeti.SemidirectProdR A)
          (mfderiv (𝓡 1) 𝓘(ℝ, E' × ℝ) Φ 1 gen)).2 = 0 := hLval.symm.trans h0
    rw [← TauCeti.SemidirectProdR.ofProd_symm_eq, hΦ gen, hψ_apply, hα_gen, one_smul,
      TauCeti.SemidirectProdR.ofProd_symm_reebLie] at h0'
    exact one_ne_zero h0'

end Witnesses

end LieGroup

end
