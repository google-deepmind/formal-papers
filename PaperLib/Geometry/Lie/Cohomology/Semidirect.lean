/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Lie.Cohomology.CrossedHom
public import Mathlib.Algebra.Lie.SemiDirect
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import TauCeti.Geometry.Manifold.Algebra.TypeTags

import TauCeti.Geometry.Lie.Adjoint.Representation.Differential
import TauCeti.Geometry.Lie.Exponential.Circle
import TauCeti.Geometry.Lie.InvariantVectorField.Distribution
import TauCeti.Geometry.Lie.Prod
import TauCeti.Geometry.Lie.Subgroup.Commutative
import TauCeti.Geometry.Manifold.Distribution.FlatChart
import TauCeti.Geometry.Manifold.Distribution.IntegralManifold.Topology
import TauCeti.Geometry.Manifold.Immersion.Interior
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.Topology
import TauCeti.Topology.Algebra.Group.Preconnected
import TauCeti.Topology.Homotopy.Covering

/-!
# Semidirect Product Lie Groups, Crossed-Homomorphism Differentials, and Lie's Second Theorem

This module constructs the semidirect product Lie group $H \rtimes_{\Theta} G$ associated to a
smooth automorphism action $\Theta \colon G \to \mathrm{Aut}(H)$, identifies its Lie algebra with
the semidirect sum $\mathfrak{h} \rtimes_{\theta} \mathfrak{g}$, develops the graph correspondence
for smooth crossed homomorphisms together with their induced adjoint representations $\Theta_D$,
and proves Lie's Second Theorem and the integration of Lie algebra crossed homomorphisms under
standard Lean axioms.

## Main declarations

- `LieCohomology.SemidirectLieGroup`: semidirect product Lie group $H \rtimes_{\Theta} G$ with
  `Group`, `ChartedSpace`, `LieGroup`, canonical homomorphisms `inl`/`inr`/`snd`, and `lieEquiv`.
- `LieCohomology.SmoothCrossedHom.{graphHom,ofSectionHom,lieCrossedHom,eq_of_lieCrossedHom_eq}`:
  graph correspondence, identity differential, and uniqueness on preconnected Lie groups.
- `LieCohomology.SmoothCrossedHom.{twistedRep,contMDiff_twistedRep,twistedRep_differential}`:
  induced adjoint representation $\Theta_D$ and its differential $\theta_{\mathfrak{d}}$.
- `LieCohomology.existsUnique_contMDiffMonoidMorphism_of_lieHom`,
  `LieCohomology.SmoothCrossedHom.existsUnique_of_lieCrossedHom`: Lie's Second Theorem and
  integration of Lie algebra crossed homomorphisms.
- `LieCohomology.existsUnique_contMDiffMonoidMorphism_multiplicative_of_linearMap`,
  `LieCohomology.continuousMonoidHom_circle_multiplicative_eq_one`,
  `LieCohomology.exists_lieHom_circle_multiplicative_not_integrable`: Euclidean additive base case
  and $S^1 \to \mathbb{R}$ sharpness counterexample.

## References

* Jun Jiang, *Deformations of crossed homomorphisms on Lie groups*, arXiv:2512.12973 (2025)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Function Manifold Set Topology TauCeti TauCeti.Lie
open scoped ContDiff Manifold Topology

namespace LieCohomology

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-! ### 1. Semidirect product Lie groups -/

section SemidirectBase

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {M' : Type*} [TopologicalSpace M'] {J : ModelWithCorners ℝ E' M'}
  {H : Type*} [TopologicalSpace H] [ChartedSpace M' H] [Group H]

/-- Type synonym for `H × G` carrying the semidirect product Lie group structure
$H \rtimes_{\Theta} G$ determined by a smooth automorphism action `Θ : SmoothAutHom I G J H`. -/
@[expose] def SemidirectLieGroup (_Θ : SmoothAutHom I G J H) : Type _ := H × G

namespace SemidirectLieGroup

variable (Θ : SmoothAutHom I G J H)

/-- Canonical underlying bijection identifying `SemidirectLieGroup Θ` with `H × G`. -/
@[expose] def toProdEquiv : SemidirectLieGroup Θ ≃ H × G := Equiv.refl (H × G)

theorem toProdEquiv_apply (x : SemidirectLieGroup Θ) : toProdEquiv Θ x = x := rfl

theorem toProdEquiv_symm_apply (p : H × G) : (toProdEquiv Θ).symm p = p := rfl

/-- Extensionality for elements of `SemidirectLieGroup Θ`. -/
@[ext]
theorem ext {x y : SemidirectLieGroup Θ}
    (h₁ : (toProdEquiv Θ x).1 = (toProdEquiv Θ y).1)
    (h₂ : (toProdEquiv Θ x).2 = (toProdEquiv Θ y).2) : x = y :=
  (toProdEquiv Θ).injective (Prod.ext h₁ h₂)

/-- Product topology on the semidirect product Lie group `SemidirectLieGroup Θ`. -/
instance instTopologicalSpace : TopologicalSpace (SemidirectLieGroup Θ) :=
  inferInstanceAs (TopologicalSpace (H × G))

/-- Product charted-space structure on `SemidirectLieGroup Θ`. -/
instance instChartedSpace : ChartedSpace (ModelProd M' M) (SemidirectLieGroup Θ) :=
  inferInstanceAs (ChartedSpace (ModelProd M' M) (H × G))

/-- Product smooth manifold structure on `SemidirectLieGroup Θ`. -/
instance instIsManifold [IsManifold I ∞ G] [IsManifold J ∞ H] :
    IsManifold (J.prod I) ∞ (SemidirectLieGroup Θ) :=
  inferInstanceAs (IsManifold (J.prod I) ∞ (H × G))

/-- Hausdorffness of `SemidirectLieGroup Θ` inherited from `H` and `G`. -/
instance instT2Space [T2Space G] [T2Space H] : T2Space (SemidirectLieGroup Θ) :=
  inferInstanceAs (T2Space (H × G))

/-- Group structure on `SemidirectLieGroup Θ` with multiplication
`(h₁, a₁) * (h₂, a₂) = (h₁ * Θ a₁ h₂, a₁ * a₂)` and inverse
`(h, a)⁻¹ = ((Θ a).symm h⁻¹, a⁻¹)`. -/
instance instGroup : Group (SemidirectLieGroup Θ) where
  mul x y := (toProdEquiv Θ).symm
    ((toProdEquiv Θ x).1 * Θ (toProdEquiv Θ x).2 (toProdEquiv Θ y).1,
     (toProdEquiv Θ x).2 * (toProdEquiv Θ y).2)
  one := (toProdEquiv Θ).symm (1, 1)
  inv x := (toProdEquiv Θ).symm
    ((Θ (toProdEquiv Θ x).2).symm (toProdEquiv Θ x).1⁻¹, (toProdEquiv Θ x).2⁻¹)
  mul_assoc x y z := ext Θ (by
    change ((toProdEquiv Θ x).1 * Θ (toProdEquiv Θ x).2 (toProdEquiv Θ y).1) *
        Θ ((toProdEquiv Θ x).2 * (toProdEquiv Θ y).2) (toProdEquiv Θ z).1 =
      (toProdEquiv Θ x).1 * Θ (toProdEquiv Θ x).2
        ((toProdEquiv Θ y).1 * Θ (toProdEquiv Θ y).2 (toProdEquiv Θ z).1)
    rw [map_mul, MulAut.mul_apply, map_mul, mul_assoc]) (mul_assoc _ _ _)
  one_mul x := ext Θ (by
    change 1 * Θ 1 (toProdEquiv Θ x).1 = (toProdEquiv Θ x).1
    rw [map_one, MulAut.one_apply, one_mul]) (one_mul _)
  mul_one x := ext Θ (by
    change (toProdEquiv Θ x).1 * Θ (toProdEquiv Θ x).2 1 = (toProdEquiv Θ x).1
    rw [map_one, mul_one]) (mul_one _)
  inv_mul_cancel x := ext Θ (by
    change (Θ (toProdEquiv Θ x).2).symm (toProdEquiv Θ x).1⁻¹ *
        Θ (toProdEquiv Θ x).2⁻¹ (toProdEquiv Θ x).1 = 1
    rw [show Θ (toProdEquiv Θ x).2⁻¹ = (Θ (toProdEquiv Θ x).2).symm by rw [map_inv]; rfl,
      ← map_mul, inv_mul_cancel, map_one]) (inv_mul_cancel _)

@[simp, grind =] theorem toProdEquiv_one : toProdEquiv Θ 1 = (1, 1) := rfl

@[simp, grind =]
theorem toProdEquiv_mul (x y : SemidirectLieGroup Θ) :
    toProdEquiv Θ (x * y) =
      ((toProdEquiv Θ x).1 * Θ (toProdEquiv Θ x).2 (toProdEquiv Θ y).1,
       (toProdEquiv Θ x).2 * (toProdEquiv Θ y).2) := rfl

@[simp, grind =]
theorem toProdEquiv_inv (x : SemidirectLieGroup Θ) :
    toProdEquiv Θ x⁻¹ =
      ((Θ (toProdEquiv Θ x).2).symm (toProdEquiv Θ x).1⁻¹, (toProdEquiv Θ x).2⁻¹) := rfl

/-- Smooth multiplication on `SemidirectLieGroup Θ`. -/
instance instContMDiffMul [LieGroup I ∞ G] [LieGroup J ∞ H] :
    ContMDiffMul (J.prod I) ∞ (SemidirectLieGroup Θ) where
  contMDiff_mul := by
    have h1 : ContMDiff ((J.prod I).prod (J.prod I)) J ∞
        (fun p : (H × G) × (H × G) ↦ p.1.1 * Θ p.1.2 p.2.1) :=
      (contMDiff_fst.comp contMDiff_fst).mul
        (Θ.contMDiff_eval.comp
          ((contMDiff_snd.comp contMDiff_fst).prodMk (contMDiff_fst.comp contMDiff_snd)))
    have h2 : ContMDiff ((J.prod I).prod (J.prod I)) I ∞
        (fun p : (H × G) × (H × G) ↦ p.1.2 * p.2.2) :=
      (contMDiff_snd.comp contMDiff_fst).mul (contMDiff_snd.comp contMDiff_snd)
    exact h1.prodMk h2

/-- Smooth Lie group structure on `SemidirectLieGroup Θ`. -/
instance instLieGroup [LieGroup I ∞ G] [LieGroup J ∞ H] :
    LieGroup (J.prod I) ∞ (SemidirectLieGroup Θ) where
  contMDiff_inv := by
    have h1 : ContMDiff (J.prod I) J ∞ (fun x : H × G ↦ (Θ x.2).symm x.1⁻¹) :=
      Θ.contMDiff_symm_eval.comp (contMDiff_snd.prodMk ((contMDiff_inv J ∞).comp contMDiff_fst))
    have h2 : ContMDiff (J.prod I) I ∞ (fun x : H × G ↦ x.2⁻¹) :=
      (contMDiff_inv I ∞).comp contMDiff_snd
    exact h1.prodMk h2

section Morphisms

/-- Canonical smooth inclusion `H → H ⋊_Θ G`, `h ↦ (h, 1)`. -/
@[expose] def inl : ContMDiffMonoidMorphism J (J.prod I) ∞ H (SemidirectLieGroup Θ) where
  toFun h := (toProdEquiv Θ).symm (h, 1)
  map_one' := rfl
  map_mul' _ _ := by apply ext Θ <;> simp
  contMDiff_toFun := contMDiff_id.prodMk contMDiff_const

@[simp, grind =] theorem toProdEquiv_inl (h : H) : toProdEquiv Θ (inl Θ h) = (h, 1) := rfl

/-- Canonical smooth inclusion `G → H ⋊_Θ G`, `a ↦ (1, a)`. -/
@[expose] def inr : ContMDiffMonoidMorphism I (J.prod I) ∞ G (SemidirectLieGroup Θ) where
  toFun a := (toProdEquiv Θ).symm (1, a)
  map_one' := rfl
  map_mul' _ _ := by apply ext Θ <;> simp
  contMDiff_toFun := contMDiff_const.prodMk contMDiff_id

@[simp, grind =] theorem toProdEquiv_inr (a : G) : toProdEquiv Θ (inr Θ a) = (1, a) := rfl

/-- Canonical smooth projection `H ⋊_Θ G → G`, `(h, a) ↦ a`. -/
@[expose] def snd : ContMDiffMonoidMorphism (J.prod I) I ∞ (SemidirectLieGroup Θ) G where
  toFun x := (toProdEquiv Θ x).2
  map_one' := rfl
  map_mul' _ _ := rfl
  contMDiff_toFun := contMDiff_snd

@[simp, grind =] theorem snd_apply (x : SemidirectLieGroup Θ) : snd Θ x = (toProdEquiv Θ x).2 := rfl

@[simp] theorem snd_inl (h : H) : snd Θ (inl Θ h) = 1 := rfl

@[simp] theorem snd_inr (a : G) : snd Θ (inr Θ a) = a := rfl

@[simp] theorem snd_comp_inr : (snd Θ).comp (inr Θ) = ContMDiffMonoidMorphism.id :=
  DFunLike.coe_injective <| funext fun _ ↦ by
    simp [ContMDiffMonoidMorphism.coe_comp, ContMDiffMonoidMorphism.coe_id]

end Morphisms

/-! ### 2. Lie algebra of a semidirect product Lie group -/

section LieAlgebraEquiv

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
  [LieGroup I ∞ G] [LieGroup J ∞ H]

private lemma mfderiv_Ad_comp_hom_one
    {E₁ M₁ G₁ E₂ M₂ G₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace M₁]
    {I₁ : ModelWithCorners ℝ E₁ M₁} [TopologicalSpace G₁] [ChartedSpace M₁ G₁] [Group G₁]
    [FiniteDimensional ℝ E₁] [LieGroup I₁ ∞ G₁] [T2Space G₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace M₂]
    {I₂ : ModelWithCorners ℝ E₂ M₂} [TopologicalSpace G₂] [ChartedSpace M₂ G₂] [Group G₂]
    [FiniteDimensional ℝ E₂] [LieGroup I₂ ∞ G₂] [T2Space G₂]
    (φ : ContMDiffMonoidMorphism I₁ I₂ ∞ G₁ G₂)
    (X : LeftInvariantDerivation I₁ G₁) (u : LeftInvariantDerivation I₂ G₂) :
    (show LeftInvariantDerivation I₂ G₂ from
      mfderiv I₁ 𝓘(ℝ, LeftInvariantDerivation I₂ G₂)
        (fun a : G₁ ↦ Ad (I := I₂) (φ a) u) 1
        (pointDerivationEquivTangentSpace (I := I₁) 1
          BoundarylessManifold.isInteriorPoint (LeftInvariantDerivation.evalAt 1 X))) =
      ⁅lieMap φ X, u⁆ := by
  let vX : TangentSpace I₁ (1 : G₁) :=
    pointDerivationEquivTangentSpace (I := I₁) 1
      BoundarylessManifold.isInteriorPoint (LeftInvariantDerivation.evalAt 1 X)
  have hAd_sm : ContMDiff I₂ 𝓘(ℝ, LeftInvariantDerivation I₂ G₂) ∞
      (fun x : G₂ ↦ Ad (I := I₂) x u) :=
    (contMDiff_Ad_apply (I := I₂) (G := G₂)).comp (contMDiff_id.prodMk contMDiff_const)
  have hcomp := mfderiv_comp_apply_of_eq (I := I₁) (I' := I₂)
    (I'' := 𝓘(ℝ, LeftInvariantDerivation I₂ G₂)) (f := (⇑φ : G₁ → G₂))
    (g := fun x : G₂ ↦ Ad (I := I₂) x u) (1 : G₁)
    (hAd_sm.mdifferentiable (by simp) 1) (φ.contMDiff_toFun.mdifferentiable (by simp) 1)
    (_root_.map_one φ) vX
  have hv_φ : mfderiv I₁ I₂ (⇑φ) 1 vX =
      pointDerivationEquivTangentSpace (I := I₂) 1
        BoundarylessManifold.isInteriorPoint (LeftInvariantDerivation.evalAt 1 (lieMap φ X)) := by
    have hlm := leftInvariantDerivationLieEquivGroupLieAlgebra_lieMap φ X
    rw [leftInvariantDerivationLieEquivGroupLieAlgebra_apply,
      leftInvariantDerivationLieEquivGroupLieAlgebra_apply,
      leftInvariantDerivationEquivGroupLieAlgebra_apply,
      leftInvariantDerivationEquivGroupLieAlgebra_apply] at hlm
    exact hlm.symm
  have hAd1 := mfderiv_Ad_apply_one (I := I₂) (G := G₂) (lieMap φ X) u
  dsimp only at hAd1
  rw [LieAlgebra.ad_apply] at hAd1
  exact hcomp.trans (by rw [hv_φ]; exact hAd1)

private def evalG : LeftInvariantDerivation I G ≃ₗ[ℝ] E :=
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  leftInvariantDerivationLinearIsometryEquivModelVectorSpace.toLinearEquiv

private def evalH : LeftInvariantDerivation J H ≃ₗ[ℝ] E' :=
  let _ : T2Space H := J.t2Space_of_lieGroup ∞
  leftInvariantDerivationLinearIsometryEquivModelVectorSpace.toLinearEquiv

private def evalSD : LeftInvariantDerivation (J.prod I) (SemidirectLieGroup Θ) ≃ₗ[ℝ] E' × E :=
  let _ : T2Space (SemidirectLieGroup Θ) := (J.prod I).t2Space_of_lieGroup ∞
  leftInvariantDerivationLinearIsometryEquivModelVectorSpace.toLinearEquiv

private lemma evalSD_lieMap_inl (u : LeftInvariantDerivation J H) :
    evalSD Θ (lieMap (inl Θ) u) = (evalH u, 0) := by
  let _ : T2Space H := J.t2Space_of_lieGroup ∞
  let _ : T2Space (SemidirectLieGroup Θ) := (J.prod I).t2Space_of_lieGroup ∞
  have h := leftInvariantDerivationLinearIsometryEquivModelVectorSpace_lieMap (inl Θ) u
  dsimp only at h
  change _ = mfderiv J (J.prod I) (fun h : H ↦ (h, (1 : G))) (1 : H) _ at h
  rwa [mfderiv_prod_left] at h

private lemma evalSD_lieMap_inr (X : LeftInvariantDerivation I G) :
    evalSD Θ (lieMap (inr Θ) X) = (0, evalG X) := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ : T2Space (SemidirectLieGroup Θ) := (J.prod I).t2Space_of_lieGroup ∞
  have h := leftInvariantDerivationLinearIsometryEquivModelVectorSpace_lieMap (inr Θ) X
  dsimp only at h
  change _ = mfderiv I (J.prod I) (fun a : G ↦ ((1 : H), a)) (1 : G) _ at h
  rwa [mfderiv_prod_right] at h

private lemma evalG_lieMap_snd
    (Z : LeftInvariantDerivation (J.prod I) (SemidirectLieGroup Θ)) :
    evalG (lieMap (snd Θ) Z) = (evalSD Θ Z).2 := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ : T2Space (SemidirectLieGroup Θ) := (J.prod I).t2Space_of_lieGroup ∞
  have h := leftInvariantDerivationLinearIsometryEquivModelVectorSpace_lieMap (snd Θ) Z
  dsimp only at h
  change _ = mfderiv (J.prod I) I (@Prod.snd H G) ((1 : H), (1 : G)) _ at h
  rwa [mfderiv_snd] at h

/-- Conjugation by `(h, a)` in `SemidirectLieGroup Θ` restricts on `H` to `k ↦ h * Θ a k * h⁻¹`,
so `Ad (h, a)` acts on `lieMap (inl Θ) u` via `Ad h (Θ.tilde a u)`. -/
theorem Ad_lieMap_inl (x : SemidirectLieGroup Θ) (u : LeftInvariantDerivation J H) :
    Ad (I := J.prod I) x (lieMap (inl Θ) u) =
      lieMap (inl Θ) (Ad (I := J) (toProdEquiv Θ x).1 (Θ.tilde (toProdEquiv Θ x).2 u)) := by
  let _ : T2Space H := J.t2Space_of_lieGroup ∞
  let _ : T2Space (SemidirectLieGroup Θ) := (J.prod I).t2Space_of_lieGroup ∞
  let cX := (SmoothAutHom.conj (I := J.prod I) (G := SemidirectLieGroup Θ))
    |>.toContMDiffMonoidMorphism x
  let cH := (SmoothAutHom.conj (I := J) (G := H)).toContMDiffMonoidMorphism (toProdEquiv Θ x).1
  let θa := Θ.toContMDiffMonoidMorphism (toProdEquiv Θ x).2
  have hcomp : cX.comp (inl Θ) = (inl Θ).comp (cH.comp θa) := DFunLike.coe_injective <|
    funext fun k ↦ ext Θ
      (by simp only [cX, cH, θa, ContMDiffMonoidMorphism.coe_comp, Function.comp_apply,
        SmoothAutHom.coe_toContMDiffMonoidMorphism, SmoothAutHom.conj_apply, toProdEquiv_mul,
        toProdEquiv_inv, toProdEquiv_inl, mul_one, MulEquiv.apply_symm_apply])
      (by simp only [cX, cH, θa, ContMDiffMonoidMorphism.coe_comp, Function.comp_apply,
        SmoothAutHom.coe_toContMDiffMonoidMorphism, SmoothAutHom.conj_apply, toProdEquiv_mul,
        toProdEquiv_inv, toProdEquiv_inl, mul_one, mul_inv_cancel])
  have hlie := congrArg (fun φ ↦ lieMap φ u) hcomp
  rw [lieMap_comp, lieMap_comp, lieMap_comp] at hlie
  simp only [LieHom.comp_apply] at hlie
  have hL : lieMap cX (lieMap (inl Θ) u) = Ad (I := J.prod I) x (lieMap (inl Θ) u) :=
    SmoothAutHom.toContRepresentation_conj_apply x (lieMap (inl Θ) u)
  have hR : lieMap cH (lieMap θa u) =
      Ad (I := J) (toProdEquiv Θ x).1 (Θ.tilde (toProdEquiv Θ x).2 u) :=
    SmoothAutHom.toContRepresentation_conj_apply (toProdEquiv Θ x).1
      (Θ.tilde (toProdEquiv Θ x).2 u)
  rwa [← hL, ← hR]

/-- The mixed bracket in `Lie(H ⋊_Θ G)` implements the infinitesimal derivation action
`Θ.toLieDerivationHom`:
`⁅lieMap (inr Θ) X, lieMap (inl Θ) u⁆ = lieMap (inl Θ) (Θ.toLieDerivationHom X u)`. -/
theorem lie_lieMap_inr_lieMap_inl
    (X : LeftInvariantDerivation I G) (u : LeftInvariantDerivation J H) :
    ⁅lieMap (inr Θ) X, lieMap (inl Θ) u⁆ = lieMap (inl Θ) (Θ.toLieDerivationHom X u) := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ : T2Space H := J.t2Space_of_lieGroup ∞
  let _ : T2Space (SemidirectLieGroup Θ) := (J.prod I).t2Space_of_lieGroup ∞
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation J H) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation (J.prod I) (SemidirectLieGroup Θ)) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let inlL : LeftInvariantDerivation J H →L[ℝ]
      LeftInvariantDerivation (J.prod I) (SemidirectLieGroup Θ) :=
    LinearMap.toContinuousLinearMap (lieMap (inl Θ)).toLinearMap
  have hf_eq : (fun a : G ↦ Ad (I := J.prod I) (inr Θ a) (lieMap (inl Θ) u)) =
      fun a ↦ inlL (Θ.toContRepresentation a u) := funext fun a ↦ by
    rw [Ad_lieMap_inl Θ (inr Θ a) u, toProdEquiv_inr]
    dsimp only
    rw [_root_.map_one, one_apply_eq_self]; rfl
  let vX : TangentSpace I (1 : G) :=
    pointDerivationEquivTangentSpace (I := I) 1
      BoundarylessManifold.isInteriorPoint (LeftInvariantDerivation.evalAt 1 X)
  have hLHS := mfderiv_Ad_comp_hom_one (inr Θ) X (lieMap (inl Θ) u)
  have hrep_sm : ContMDiff I 𝓘(ℝ, LeftInvariantDerivation J H) ∞
      (fun a : G ↦ Θ.toContRepresentation a u) :=
    Θ.contMDiff_toContRepresentation_eval.comp (contMDiff_id.prodMk contMDiff_const)
  have hRHS := mfderiv_comp_apply (I := I) (I' := 𝓘(ℝ, LeftInvariantDerivation J H))
    (I'' := 𝓘(ℝ, LeftInvariantDerivation (J.prod I) (SemidirectLieGroup Θ))) (1 : G)
    inlL.mdifferentiableAt (hrep_sm.mdifferentiable (by simp) 1) vX
  rw [inlL.hasMFDerivAt.mfderiv] at hRHS
  rw [← hLHS, hf_eq]
  exact hRHS.trans (congrArg inlL (Θ.toLieDerivationHom_apply_eval X u).symm)

private def semiDirectSumToLieHom :
    LieAlgebra.SemiDirectSum (LeftInvariantDerivation J H) (LeftInvariantDerivation I G)
        Θ.toLieDerivationHom →ₗ⁅ℝ⁆
      LeftInvariantDerivation (J.prod I) (SemidirectLieGroup Θ) where
  toFun p := lieMap (inl Θ) p.left + lieMap (inr Θ) p.right
  map_add' p q := by simp only [LieAlgebra.SemiDirectSum.add_eq_mk, map_add]; abel
  map_smul' r p := by
    simp only [LieAlgebra.SemiDirectSum.smul_eq_mk, map_smul, smul_add, RingHom.id_apply]
  map_lie' {p q} := by
    rw [LieAlgebra.SemiDirectSum.lie_eq_mk]; dsimp only
    rw [add_lie, lie_add, lie_add, ← LieHom.map_lie (lieMap (inl Θ)),
      ← LieHom.map_lie (lieMap (inr Θ)), lie_lieMap_inr_lieMap_inl Θ p.right q.left,
      ← lie_skew (lieMap (inl Θ) p.left) (lieMap (inr Θ) q.right),
      lie_lieMap_inr_lieMap_inl Θ q.right p.left]
    simp only [map_add, map_sub]; abel

/-- Canonical Lie algebra equivalence identifying `Lie(H ⋊_Θ G)` with the semidirect sum
$\mathfrak{h} \rtimes_{\theta} \mathfrak{g}$, intertwining `lieMap (inl Θ)`, `lieMap (inr Θ)`,
and `lieMap (snd Θ)` with `SemiDirectSum.inl`, `SemiDirectSum.inr`, and `SemiDirectSum.projr`. -/
def lieEquiv :
    LeftInvariantDerivation (J.prod I) (SemidirectLieGroup Θ) ≃ₗ⁅ℝ⁆
      LieAlgebra.SemiDirectSum (LeftInvariantDerivation J H) (LeftInvariantDerivation I G)
        Θ.toLieDerivationHom :=
  (LieEquiv.ofBijective (semiDirectSumToLieHom Θ)
    ⟨fun p q hpq ↦ by
      have hev := congrArg (evalSD Θ) hpq
      simp only [semiDirectSumToLieHom, LieHom.coe_mk, map_add, evalSD_lieMap_inl,
        evalSD_lieMap_inr, Prod.mk_add_mk, add_zero, zero_add] at hev
      exact LieAlgebra.SemiDirectSum.ext
        (evalH.injective (congrArg Prod.fst hev)) (evalG.injective (congrArg Prod.snd hev)),
    fun Z ↦ ⟨⟨evalH.symm (evalSD Θ Z).1, evalG.symm (evalSD Θ Z).2⟩, (evalSD Θ).injective <| by
      simp only [semiDirectSumToLieHom, LieHom.coe_mk, map_add, evalSD_lieMap_inl,
        evalSD_lieMap_inr, LinearEquiv.apply_symm_apply, Prod.mk_add_mk, add_zero, zero_add]⟩⟩).symm

@[simp] theorem lieEquiv_symm_apply
    (p : LieAlgebra.SemiDirectSum (LeftInvariantDerivation J H) (LeftInvariantDerivation I G)
      Θ.toLieDerivationHom) :
    (lieEquiv Θ).symm p = lieMap (inl Θ) p.left + lieMap (inr Θ) p.right := by rfl

@[simp] theorem lieEquiv_lieMap_inl (u : LeftInvariantDerivation J H) :
    lieEquiv Θ (lieMap (inl Θ) u) = LieAlgebra.SemiDirectSum.inl Θ.toLieDerivationHom u :=
  (lieEquiv Θ).symm.injective (by simp)

@[simp] theorem lieEquiv_lieMap_inr (X : LeftInvariantDerivation I G) :
    lieEquiv Θ (lieMap (inr Θ) X) = LieAlgebra.SemiDirectSum.inr Θ.toLieDerivationHom X :=
  (lieEquiv Θ).symm.injective (by simp)

@[simp] theorem lieEquiv_right (Z : LeftInvariantDerivation (J.prod I) (SemidirectLieGroup Θ)) :
    (lieEquiv Θ Z).right = lieMap (snd Θ) Z := by
  have hZ : Z = lieMap (inl Θ) (lieEquiv Θ Z).left + lieMap (inr Θ) (lieEquiv Θ Z).right :=
    ((lieEquiv Θ).symm_apply_apply Z).symm
  apply evalG.injective; rw [evalG_lieMap_snd]; conv_rhs => rw [hZ]
  simp only [map_add, evalSD_lieMap_inl, evalSD_lieMap_inr, Prod.snd_add, zero_add]

theorem projr_lieEquiv (Z : LeftInvariantDerivation (J.prod I) (SemidirectLieGroup Θ)) :
    LieAlgebra.SemiDirectSum.projr Θ.toLieDerivationHom (lieEquiv Θ Z) = lieMap (snd Θ) Z :=
  lieEquiv_right Θ Z

/-- In tangent-space coordinates at the identity, the left component of `lieEquiv Θ Z` is the
first coordinate of `Z`. -/
theorem eval_lieEquiv_left (Z : LeftInvariantDerivation (J.prod I) (SemidirectLieGroup Θ)) :
    (show E' from leftInvariantDerivationLieEquivGroupLieAlgebra (I := J) (G := H)
        BoundarylessManifold.isInteriorPoint (lieEquiv Θ Z).left) =
      (show E' × E from leftInvariantDerivationLieEquivGroupLieAlgebra
        (I := J.prod I) (G := SemidirectLieGroup Θ) BoundarylessManifold.isInteriorPoint Z).1 := by
  let _ : T2Space H := J.t2Space_of_lieGroup ∞
  let _ : T2Space (SemidirectLieGroup Θ) := (J.prod I).t2Space_of_lieGroup ∞
  have hZ : Z = lieMap (inl Θ) (lieEquiv Θ Z).left + lieMap (inr Θ) (lieEquiv Θ Z).right :=
    ((lieEquiv Θ).symm_apply_apply Z).symm
  have h1 := leftInvariantDerivationLinearIsometryEquivModelVectorSpace_apply_eq_lieEquiv_apply
    (I := J) (G := H) (lieEquiv Θ Z).left
  have h2 := leftInvariantDerivationLinearIsometryEquivModelVectorSpace_apply_eq_lieEquiv_apply
    (I := J.prod I) (G := SemidirectLieGroup Θ) Z
  dsimp only at h1 h2
  rw [← h1, ← h2]
  change evalH (lieEquiv Θ Z).left = (evalSD Θ Z).1
  conv_rhs => rw [hZ]
  simp only [map_add, evalSD_lieMap_inl, evalSD_lieMap_inr, Prod.fst_add, add_zero]

end LieAlgebraEquiv

end SemidirectLieGroup

/-! ### 3. Graph correspondence, differentials, and uniqueness of crossed homomorphisms -/

namespace SmoothCrossedHom

section GraphAndDiff

variable {Θ : SmoothAutHom I G J H}

section GraphHom

/-- The graph homomorphism $\Gamma_D \colon G \to H \rtimes_{\Theta} G$, $a \mapsto (D(a), a)$,
associated to a smooth crossed homomorphism `D : SmoothCrossedHom Θ`. -/
@[expose] def graphHom (D : SmoothCrossedHom Θ) :
    ContMDiffMonoidMorphism I (J.prod I) ∞ G (SemidirectLieGroup Θ) where
  toFun a := (SemidirectLieGroup.toProdEquiv Θ).symm (D a, a)
  map_one' := SemidirectLieGroup.ext Θ D.map_one rfl
  map_mul' a b := SemidirectLieGroup.ext Θ (D.map_mul a b) rfl
  contMDiff_toFun := D.contMDiff.prodMk contMDiff_id

@[simp, grind =]
theorem toProdEquiv_graphHom (D : SmoothCrossedHom Θ) (a : G) :
    SemidirectLieGroup.toProdEquiv Θ (D.graphHom a) = (D a, a) := rfl

@[simp]
theorem snd_graphHom (D : SmoothCrossedHom Θ) (a : G) :
    SemidirectLieGroup.snd Θ (D.graphHom a) = a := rfl

@[simp]
theorem snd_comp_graphHom (D : SmoothCrossedHom Θ) :
    (SemidirectLieGroup.snd Θ).comp D.graphHom = ContMDiffMonoidMorphism.id :=
  DFunLike.coe_injective <| funext fun a ↦ by
    simp [ContMDiffMonoidMorphism.coe_comp, ContMDiffMonoidMorphism.coe_id]

/-- Recovering a smooth crossed homomorphism from a smooth section homomorphism
$\Phi \colon G \to H \rtimes_{\Theta} G$ satisfying $\mathrm{pr}_2 \circ \Phi = \mathrm{id}_G$. -/
@[expose] def ofSectionHom
    (Φ : ContMDiffMonoidMorphism I (J.prod I) ∞ G (SemidirectLieGroup Θ))
    (hΦ : ∀ a : G, SemidirectLieGroup.snd Θ (Φ a) = a) : SmoothCrossedHom Θ where
  toFun a := (SemidirectLieGroup.toProdEquiv Θ (Φ a)).1
  contMDiff_toFun := contMDiff_fst.comp Φ.contMDiff_toFun
  map_mul' a b := by
    have hmul := congrArg (fun x ↦ (SemidirectLieGroup.toProdEquiv Θ x).1) (_root_.map_mul Φ a b)
    dsimp only [SemidirectLieGroup.toProdEquiv_mul] at hmul
    rwa [show (SemidirectLieGroup.toProdEquiv Θ (Φ a)).2 = a from hΦ a] at hmul

@[simp, grind =]
theorem ofSectionHom_apply
    (Φ : ContMDiffMonoidMorphism I (J.prod I) ∞ G (SemidirectLieGroup Θ))
    (hΦ : ∀ a : G, SemidirectLieGroup.snd Θ (Φ a) = a) (a : G) :
    ofSectionHom Φ hΦ a = (SemidirectLieGroup.toProdEquiv Θ (Φ a)).1 := rfl

@[simp]
theorem ofSectionHom_graphHom (D : SmoothCrossedHom Θ) :
    ofSectionHom D.graphHom (snd_graphHom D) = D := by ext a; rfl

@[simp]
theorem graphHom_ofSectionHom
    (Φ : ContMDiffMonoidMorphism I (J.prod I) ∞ G (SemidirectLieGroup Θ))
    (hΦ : ∀ a : G, SemidirectLieGroup.snd Θ (Φ a) = a) :
    (ofSectionHom Φ hΦ).graphHom = Φ :=
  DFunLike.coe_injective <| funext fun a ↦ SemidirectLieGroup.ext Θ rfl (hΦ a).symm

end GraphHom

section Differential

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
  [LieGroup I ∞ G] [LieGroup J ∞ H]

/-- The Lie algebra crossed homomorphism $\mathfrak{d} \colon \mathfrak{g} \to \mathfrak{h}$
associated to a smooth crossed homomorphism `D : SmoothCrossedHom Θ`, defined as the left
component of `SemidirectLieGroup.lieEquiv Θ (lieMap D.graphHom X)`. -/
def lieCrossedHom (D : SmoothCrossedHom Θ) : LieCrossedHom Θ.toLieDerivationHom where
  toLinearMap :=
    (LieAlgebra.SemiDirectSum.projl Θ.toLieDerivationHom).comp
      (((SemidirectLieGroup.lieEquiv Θ).toLieHom.comp (lieMap D.graphHom)).toLinearMap)
  map_lie' X Y := by
    let φ := (SemidirectLieGroup.lieEquiv Θ).toLieHom.comp (lieMap D.graphHom)
    have hright (Z : LeftInvariantDerivation I G) : (φ Z).right = Z := by
      change (SemidirectLieGroup.lieEquiv Θ (lieMap D.graphHom Z)).right = Z
      rw [SemidirectLieGroup.lieEquiv_right, ← LieHom.comp_apply, ← lieMap_comp,
        snd_comp_graphHom, lieMap_id]
      rfl
    have hlie := congrArg LieAlgebra.SemiDirectSum.left (φ.map_lie (x := X) (y := Y))
    rw [LieAlgebra.SemiDirectSum.lie_eq_mk] at hlie; dsimp only at hlie
    rw [hright X, hright Y] at hlie
    change (φ ⁅X, Y⁆).left = Θ.toLieDerivationHom X (φ Y).left -
      Θ.toLieDerivationHom Y (φ X).left + ⁅(φ X).left, (φ Y).left⁆
    rw [hlie]; abel

theorem lieCrossedHom_apply (D : SmoothCrossedHom Θ) (X : LeftInvariantDerivation I G) :
    D.lieCrossedHom X = (SemidirectLieGroup.lieEquiv Θ (lieMap D.graphHom X)).left := by rfl

/-- Under `SemidirectLieGroup.lieEquiv Θ`, `lieMap D.graphHom X` is `(D.lieCrossedHom X, X)`. -/
@[simp]
theorem lieEquiv_lieMap_graphHom (D : SmoothCrossedHom Θ) (X : LeftInvariantDerivation I G) :
    SemidirectLieGroup.lieEquiv Θ (lieMap D.graphHom X) = ⟨D.lieCrossedHom X, X⟩ :=
  LieAlgebra.SemiDirectSum.ext rfl <| by
    rw [SemidirectLieGroup.lieEquiv_right, ← LieHom.comp_apply, ← lieMap_comp,
      snd_comp_graphHom, lieMap_id]; rfl

/-- In tangent-space coordinates at the identity, `D.lieCrossedHom X` equals the differential
`mfderiv I J D 1` applied to `X`. -/
theorem lieCrossedHom_apply_eval (D : SmoothCrossedHom Θ) (X : LeftInvariantDerivation I G) :
    (show E' from leftInvariantDerivationLieEquivGroupLieAlgebra (I := J) (G := H)
        BoundarylessManifold.isInteriorPoint (D.lieCrossedHom X)) =
      mfderiv I J D 1
        (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
          BoundarylessManifold.isInteriorPoint X) := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ : T2Space H := J.t2Space_of_lieGroup ∞
  let _ : T2Space (SemidirectLieGroup Θ) := (J.prod I).t2Space_of_lieGroup ∞
  rw [lieCrossedHom_apply, SemidirectLieGroup.eval_lieEquiv_left Θ (lieMap D.graphHom X)]
  have h1 := leftInvariantDerivationLinearIsometryEquivModelVectorSpace_apply_eq_lieEquiv_apply
    (I := J.prod I) (G := SemidirectLieGroup Θ) (lieMap D.graphHom X)
  have h2 := leftInvariantDerivationLinearIsometryEquivModelVectorSpace_apply_eq_lieEquiv_apply
    (I := I) (G := G) X
  dsimp only at h1 h2
  rw [← h1]
  have hlm := leftInvariantDerivationLinearIsometryEquivModelVectorSpace_lieMap D.graphHom X
  dsimp only at hlm; rw [hlm]
  have hD : MDifferentiableAt I J D 1 := D.contMDiff.mdifferentiable (by simp) 1
  have hprod := hD.mfderiv_prod (mdifferentiableAt_id (I := I) (x := (1 : G)))
  rw [mfderiv_id] at hprod
  let v : TangentSpace I (1 : G) :=
    leftInvariantDerivationLinearIsometryEquivModelVectorSpace (I := I) (G := G) X
  change (show E' × E from mfderiv I (J.prod I) (fun a : G ↦ (D a, id a)) 1 v).1 =
    (show E' from mfderiv I J D 1 (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
      BoundarylessManifold.isInteriorPoint X))
  have hfst : (show E' × E from mfderiv I (J.prod I) (fun a : G ↦ (D a, id a)) 1 v).1 =
      (show E' from mfderiv I J D 1 v) := by
    rw [hprod]; rfl
  rw [hfst]
  exact congrArg (fun z : E ↦ show E' from mfderiv I J D 1 (z : TangentSpace I (1 : G))) h2

/-- Two smooth crossed homomorphisms on a preconnected finite-dimensional real Lie group with
equal Lie crossed homomorphisms are equal. -/
theorem eq_of_lieCrossedHom_eq [PreconnectedSpace G] {D₁ D₂ : SmoothCrossedHom Θ}
    (h : D₁.lieCrossedHom = D₂.lieCrossedHom) : D₁ = D₂ := by
  have hlie : lieMap D₁.graphHom = lieMap D₂.graphHom := LieHom.ext fun X ↦
    (SemidirectLieGroup.lieEquiv Θ).injective <| by
      simp only [LieEquiv.coe_toLieHom, lieEquiv_lieMap_graphHom, h]
  have hgraph : D₁.graphHom = D₂.graphHom := lieMap_injective hlie
  ext a
  exact congrArg (fun φ : ContMDiffMonoidMorphism I (J.prod I) ∞ G (SemidirectLieGroup Θ) ↦
    (SemidirectLieGroup.toProdEquiv Θ (φ a)).1) hgraph

end Differential

/-! ### 4. Induced adjoint representation `Θ_D` and its differential -/

section TwistedRep

variable [FiniteDimensional ℝ E'] [LieGroup J ∞ H] [T2Space H]

/-- The induced adjoint representation $\Theta_D \colon G \to \mathrm{GL}(\mathfrak{h})$ of a
smooth crossed homomorphism `D : SmoothCrossedHom Θ`, acting by
`D.twistedRep a u = Ad (D a) (Θ.tilde a u)`. -/
@[expose] def twistedRep (D : SmoothCrossedHom Θ) :
    ContRepresentation ℝ G (LeftInvariantDerivation J H) :=
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation J H) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  .ofMonoidHom
    { toFun := fun a ↦
        (continuousAdjointRepresentation (I := J) (D a)).comp (Θ.toContRepresentation a)
      map_one' := ContinuousLinearMap.ext fun u ↦ by simp [D.map_one]
      map_mul' := fun a b ↦ ContinuousLinearMap.ext fun u ↦ by
        simp only [ContinuousLinearMap.comp_apply, continuousAdjointRepresentation_apply,
          SmoothAutHom.toContRepresentation_apply, mul_apply_eq_comp,
          D.map_mul, _root_.map_mul (Ad (I := J)), SmoothAutHom.tilde_mul, LieEquiv.trans_apply]
        congr 1
        let c₁ := (SmoothAutHom.conj (I := J) (G := H)).toContMDiffMonoidMorphism (Θ a (D b))
        let c₂ := (SmoothAutHom.conj (I := J) (G := H)).toContMDiffMonoidMorphism (D b)
        let θa := Θ.toContMDiffMonoidMorphism a
        have hconj : c₁.comp θa = θa.comp c₂ := DFunLike.coe_injective <| funext fun k ↦ by
          simp [c₁, c₂, θa, ContMDiffMonoidMorphism.coe_comp, SmoothAutHom.conj_apply]
        have hlie := congrArg (fun φ ↦ lieMap φ (Θ.tilde b u)) hconj
        rw [lieMap_comp, lieMap_comp] at hlie
        simp only [LieHom.comp_apply] at hlie
        have hL : lieMap c₁ (Θ.tilde a (Θ.tilde b u)) =
            Ad (I := J) (Θ a (D b)) (Θ.tilde a (Θ.tilde b u)) :=
          SmoothAutHom.toContRepresentation_conj_apply (Θ a (D b)) (Θ.tilde a (Θ.tilde b u))
        have hR : lieMap c₂ (Θ.tilde b u) = Ad (I := J) (D b) (Θ.tilde b u) :=
          SmoothAutHom.toContRepresentation_conj_apply (D b) (Θ.tilde b u)
        rw [← hL]
        exact hlie.trans (congrArg (Θ.tilde a) hR) }

@[simp]
theorem twistedRep_apply (D : SmoothCrossedHom Θ) (a : G) (u : LeftInvariantDerivation J H) :
    D.twistedRep a u = Ad (I := J) (D a) (Θ.tilde a u) := by
  change continuousAdjointRepresentation (I := J) (D a) (Θ.toContRepresentation a u) = _
  rw [continuousAdjointRepresentation_apply, SmoothAutHom.toContRepresentation_apply]

/-- Inverse formula for the induced adjoint representation:
`D.twistedRep a⁻¹ u = (Θ.tilde a).symm (Ad (D a)⁻¹ u)`. -/
theorem twistedRep_inv_apply (D : SmoothCrossedHom Θ) (a : G) (u : LeftInvariantDerivation J H) :
    D.twistedRep a⁻¹ u = (Θ.tilde a).symm (Ad (I := J) (D a)⁻¹ u) := by
  have hmul := congrArg
    (fun f : LeftInvariantDerivation J H →L[ℝ] LeftInvariantDerivation J H ↦ f u)
    (_root_.map_mul D.twistedRep a a⁻¹)
  rw [mul_inv_cancel, _root_.map_one] at hmul
  have h1 : Ad (I := J) (D a) (Θ.tilde a (D.twistedRep a⁻¹ u)) = u := by
    simpa [mul_apply_eq_comp, twistedRep_apply] using hmul.symm
  have h2 := congrArg (fun v ↦ (Θ.tilde a).symm (Ad (I := J) (D a)⁻¹ v)) h1
  simpa only [_root_.map_inv, LieEquiv.inv_eq_symm, LieEquiv.symm_apply_apply] using h2

/-- Under `lieMap (SemidirectLieGroup.inl Θ)`, `D.twistedRep a` coincides with the restriction of
`Ad (D.graphHom a)` on `SemidirectLieGroup Θ`. -/
theorem lieMap_inl_twistedRep [FiniteDimensional ℝ E] [LieGroup I ∞ G]
    (D : SmoothCrossedHom Θ) (a : G) (u : LeftInvariantDerivation J H) :
    lieMap (SemidirectLieGroup.inl Θ) (D.twistedRep a u) =
      Ad (I := J.prod I) (D.graphHom a) (lieMap (SemidirectLieGroup.inl Θ) u) := by
  rw [twistedRep_apply]
  exact (SemidirectLieGroup.Ad_lieMap_inl Θ (D.graphHom a) u).symm

/-- The operator-valued induced adjoint representation `D.twistedRep` is smooth. -/
theorem contMDiff_twistedRep [IsManifold I ∞ G] (D : SmoothCrossedHom Θ) :
    ContMDiff I 𝓘(ℝ, LeftInvariantDerivation J H →L[ℝ] LeftInvariantDerivation J H) ∞
      D.twistedRep := by
  have hfun : ⇑D.twistedRep = fun a : G ↦
      (continuousAdjointRepresentation (I := J) (D a)).comp (Θ.toContRepresentation a) := rfl
  rw [hfun]
  exact ((contMDiff_continuousAdjointRepresentation (I := J) (G := H)).comp
    D.contMDiff).clm_comp Θ.contMDiff_toContRepresentation

/-- Evaluation of `D.twistedRep` is jointly smooth on `G × 𝔥`. -/
theorem contMDiff_twistedRep_eval [IsManifold I ∞ G] (D : SmoothCrossedHom Θ) :
    ContMDiff (I.prod 𝓘(ℝ, LeftInvariantDerivation J H)) 𝓘(ℝ, LeftInvariantDerivation J H) ∞
      (fun p : G × LeftInvariantDerivation J H ↦ D.twistedRep p.1 p.2) :=
  (D.contMDiff_twistedRep.comp contMDiff_fst).clm_apply contMDiff_snd

/-- The differential of `a ↦ D.twistedRep a u` at `1` in direction `X` is the twisted
representation `D.lieCrossedHom.ad X u = Θ.toLieDerivationHom X u + ⁅D.lieCrossedHom X, u⁆`. -/
theorem twistedRep_differential [FiniteDimensional ℝ E] [LieGroup I ∞ G]
    (D : SmoothCrossedHom Θ) (X : LeftInvariantDerivation I G)
    (u : LeftInvariantDerivation J H) :
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    (show LeftInvariantDerivation J H from
      mfderiv I 𝓘(ℝ, LeftInvariantDerivation J H) (fun a : G ↦ D.twistedRep a u) 1
        (pointDerivationEquivTangentSpace (I := I) 1
          BoundarylessManifold.isInteriorPoint (LeftInvariantDerivation.evalAt 1 X))) =
      D.lieCrossedHom.ad X u := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  dsimp only
  let _ : T2Space (SemidirectLieGroup Θ) := (J.prod I).t2Space_of_lieGroup ∞
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation J H) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation (J.prod I) (SemidirectLieGroup Θ)) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let inlL : LeftInvariantDerivation J H →L[ℝ]
      LeftInvariantDerivation (J.prod I) (SemidirectLieGroup Θ) :=
    LinearMap.toContinuousLinearMap (lieMap (SemidirectLieGroup.inl Θ)).toLinearMap
  let vX : TangentSpace I (1 : G) :=
    pointDerivationEquivTangentSpace (I := I) 1
      BoundarylessManifold.isInteriorPoint (LeftInvariantDerivation.evalAt 1 X)
  have hfun : (fun a : G ↦ inlL (D.twistedRep a u)) =
      fun a : G ↦ Ad (I := J.prod I) (D.graphHom a) (lieMap (SemidirectLieGroup.inl Θ) u) :=
    funext fun a ↦ D.lieMap_inl_twistedRep a u
  have hrep_sm : ContMDiff I 𝓘(ℝ, LeftInvariantDerivation J H) ∞
      (fun a : G ↦ D.twistedRep a u) :=
    D.contMDiff_twistedRep_eval.comp (contMDiff_id.prodMk contMDiff_const)
  have hL := mfderiv_comp_apply (I := I) (I' := 𝓘(ℝ, LeftInvariantDerivation J H))
    (I'' := 𝓘(ℝ, LeftInvariantDerivation (J.prod I) (SemidirectLieGroup Θ))) (1 : G)
    inlL.mdifferentiableAt (hrep_sm.mdifferentiable (by simp) 1) vX
  rw [inlL.hasMFDerivAt.mfderiv] at hL
  have hR := SemidirectLieGroup.mfderiv_Ad_comp_hom_one D.graphHom X
    (lieMap (SemidirectLieGroup.inl Θ) u)
  have heq : lieMap (SemidirectLieGroup.inl Θ)
      (show LeftInvariantDerivation J H from
        mfderiv I 𝓘(ℝ, LeftInvariantDerivation J H) (fun a : G ↦ D.twistedRep a u) 1 vX) =
      ⁅lieMap D.graphHom X, lieMap (SemidirectLieGroup.inl Θ) u⁆ := by
    rw [← hR, ← hfun]; exact hL.symm
  have heq' := congrArg (fun Z ↦ (SemidirectLieGroup.lieEquiv Θ Z).left) heq
  rw [SemidirectLieGroup.lieEquiv_lieMap_inl, LieEquiv.map_lie,
    lieEquiv_lieMap_graphHom, SemidirectLieGroup.lieEquiv_lieMap_inl,
    LieAlgebra.SemiDirectSum.inl_eq_mk, LieAlgebra.SemiDirectSum.lie_eq_mk] at heq'
  simp only [LieAlgebra.SemiDirectSum.inl_eq_mk, map_zero, LieDerivation.zero_apply, sub_zero]
    at heq'
  rw [heq', LieCrossedHom.ad_apply, add_comm]

end TwistedRep

end GraphAndDiff

/-- For the conjugation action `SmoothAutHom.conj`, `D.twistedRep a` acts by `Ad (D a * a)`. -/
theorem twistedRep_conj_apply [FiniteDimensional ℝ E] [LieGroup I ∞ G] [T2Space G]
    (D : SmoothCrossedHom (SmoothAutHom.conj (I := I) (G := G)))
    (a : G) (u : LeftInvariantDerivation I G) :
    D.twistedRep a u = Ad (I := I) (D a * a) u := by
  rw [twistedRep_apply, _root_.map_mul, mul_apply_eq_comp]
  exact congrArg (Ad (I := I) (D a)) (SmoothAutHom.toContRepresentation_conj_apply a u)

end SmoothCrossedHom

end SemidirectBase

/-! ### 5. Lie's Second Theorem -/

section LieSecondTheorem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {M' : Type*} [TopologicalSpace M'] {J : ModelWithCorners ℝ E' M'}
  {K : Type*} [TopologicalSpace K] [ChartedSpace M' K] [Group K]

private def graphTangentSubmodule [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    [LieGroup I ∞ G] [LieGroup J ∞ K]
    (φ : LeftInvariantDerivation I G →ₗ⁅ℝ⁆ LeftInvariantDerivation J K) :
    Submodule ℝ (GroupLieAlgebra (I.prod J) (G × K)) :=
  let eProd := leftInvariantDerivationLieEquivGroupLieAlgebra
    (I := I.prod J) (G := G × K) BoundarylessManifold.isInteriorPoint
  let ι : LeftInvariantDerivation I G →ₗ⁅ℝ⁆ LeftInvariantDerivation (I.prod J) (G × K) :=
    (prodLieEquiv (I := I) (I' := J) (G := G) (G' := K)).symm.toLieHom.comp (LieHom.id.prod φ)
  (ι.range.map eProd.toLieHom).toSubmodule

private lemma graphTangentSubmodule_mem_iff [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    [LieGroup I ∞ G] [LieGroup J ∞ K]
    (φ : LeftInvariantDerivation I G →ₗ⁅ℝ⁆ LeftInvariantDerivation J K)
    (v : GroupLieAlgebra (I.prod J) (G × K)) :
    v ∈ graphTangentSubmodule (I := I) (J := J) φ ↔
      ∃ X : LeftInvariantDerivation I G,
        v = leftInvariantDerivationLieEquivGroupLieAlgebra (I := I.prod J) (G := G × K)
          BoundarylessManifold.isInteriorPoint
          ((prodLieEquiv (I := I) (I' := J) (G := G) (G' := K)).symm (X, φ X)) := by
  let eProd := leftInvariantDerivationLieEquivGroupLieAlgebra
    (I := I.prod J) (G := G × K) BoundarylessManifold.isInteriorPoint
  let ι : LeftInvariantDerivation I G →ₗ⁅ℝ⁆ LeftInvariantDerivation (I.prod J) (G × K) :=
    (prodLieEquiv (I := I) (I' := J) (G := G) (G' := K)).symm.toLieHom.comp (LieHom.id.prod φ)
  change v ∈ (ι.range.map eProd.toLieHom : LieSubalgebra ℝ _) ↔ _
  simp only [LieSubalgebra.mem_map, LieHom.mem_range, ι, LieHom.comp_apply, LieHom.prod_apply,
    LieHom.id_apply, LieEquiv.coe_toLieHom]
  exact ⟨fun ⟨_, ⟨X, hX⟩, hv⟩ ↦ ⟨X, hv.symm.trans (congrArg eProd hX.symm)⟩,
    fun ⟨X, hv⟩ ↦ ⟨_, ⟨X, rfl⟩, hv.symm⟩⟩

private lemma graphTangentSubmodule_lie_mem [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    [LieGroup I ∞ G] [LieGroup J ∞ K]
    (φ : LeftInvariantDerivation I G →ₗ⁅ℝ⁆ LeftInvariantDerivation J K)
    {v w : GroupLieAlgebra (I.prod J) (G × K)}
    (hv : v ∈ graphTangentSubmodule (I := I) (J := J) φ)
    (hw : w ∈ graphTangentSubmodule (I := I) (J := J) φ) :
    ⁅v, w⁆ ∈ graphTangentSubmodule (I := I) (J := J) φ := by
  obtain ⟨X, rfl⟩ := (graphTangentSubmodule_mem_iff φ _).mp hv
  obtain ⟨Y, rfl⟩ := (graphTangentSubmodule_mem_iff φ _).mp hw
  refine (graphTangentSubmodule_mem_iff φ _).mpr ⟨⁅X, Y⁆, ?_⟩
  rw [← LieEquiv.map_lie, ← LieEquiv.map_lie, LieHom.map_lie]; rfl

private lemma graphTangentSubmodule_fst_bijective [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    [LieGroup I ∞ G] [LieGroup J ∞ K]
    (φ : LeftInvariantDerivation I G →ₗ⁅ℝ⁆ LeftInvariantDerivation J K) :
    Bijective (fun v : graphTangentSubmodule (I := I) (J := J) φ ↦
      mfderiv (I.prod J) I (@Prod.fst G K) (1 : G × K) v.val) := by
  let eG := leftInvariantDerivationLieEquivGroupLieAlgebra
    (I := I) (G := G) BoundarylessManifold.isInteriorPoint
  let eProd := leftInvariantDerivationLieEquivGroupLieAlgebra
    (I := I.prod J) (G := G × K) BoundarylessManifold.isInteriorPoint
  have hfst_eq (X : LeftInvariantDerivation I G) :
      mfderiv (I.prod J) I (@Prod.fst G K) (1 : G × K)
        (eProd ((prodLieEquiv (I := I) (I' := J) (G := G) (G' := K)).symm (X, φ X))) = eG X := by
    have h := leftInvariantDerivationLieEquivGroupLieAlgebra_lieMap
      (ContMDiffMonoidMorphism.fst (I := I) (I' := J) (G := G) (G' := K))
      ((prodLieEquiv (I := I) (I' := J) (G := G) (G' := K)).symm (X, φ X))
    rw [lieMap_fst_prodLieEquiv_symm, ContMDiffMonoidMorphism.coe_fst] at h; exact h.symm
  refine ⟨fun ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ heq ↦ ?_, fun w ↦ ?_⟩
  · obtain ⟨X₁, rfl⟩ := (graphTangentSubmodule_mem_iff φ v₁).mp hv₁
    obtain ⟨X₂, rfl⟩ := (graphTangentSubmodule_mem_iff φ v₂).mp hv₂
    dsimp only at heq; rw [hfst_eq X₁, hfst_eq X₂] at heq
    have hX : X₁ = X₂ := eG.injective heq; subst hX; rfl
  · let X : LeftInvariantDerivation I G := eG.symm w
    refine ⟨⟨eProd ((prodLieEquiv (I := I) (I' := J) (G := G) (G' := K)).symm (X, φ X)),
      (graphTangentSubmodule_mem_iff φ _).mpr ⟨X, rfl⟩⟩, ?_⟩
    dsimp only; rw [hfst_eq X, eG.apply_symm_apply]

private lemma finrank_graphTangentSubmodule [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    [LieGroup I ∞ G] [LieGroup J ∞ K]
    (φ : LeftInvariantDerivation I G →ₗ⁅ℝ⁆ LeftInvariantDerivation J K) :
    Module.finrank ℝ (graphTangentSubmodule (I := I) (J := J) φ) = Module.finrank ℝ E :=
  (LinearEquiv.ofBijective
    ((mfderiv (I.prod J) I (@Prod.fst G K) (1 : G × K)).toLinearMap.comp
      (graphTangentSubmodule (I := I) (J := J) φ).subtype)
    (graphTangentSubmodule_fst_bijective φ)).finrank_eq

private lemma exists_localIntegral_of_involutive
    {E₀ H₀ M₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
    [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀}
    [TopologicalSpace M₀] [ChartedSpace H₀ M₀] [IsManifold I₀ ∞ M₀] [BoundarylessManifold I₀ M₀]
    {k : ℕ} (hk : 0 < k) {D : ∀ x : M₀, Submodule ℝ (TangentSpace I₀ x)}
    (hinv : IsInvolutiveDistribution I₀ D) (hD : IsContMDiffDistribution I₀ ((⊤ : ℕ∞) : ℕ∞ω) k D)
    (x : M₀) :
    ∃ (W : Submodule ℝ E₀) (U : TopologicalSpace.Opens W) (u : U) (f : U → M₀),
      Module.finrank ℝ W = k ∧ f u = x ∧ Injective f ∧
        IsIntegralManifold 𝓘(ℝ, W) ((⊤ : ℕ∞) : ℕ∞ω) D f := by
  have hm : (1 : ℕ∞) ≤ ⊤ := le_top
  have hmr : ((⊤ : ℕ∞) : ℕ∞ω) + 1 ≤ ∞ := by simp
  obtain ⟨e, W, he, hx, hW, hflat⟩ :=
    hinv.exists_flatChart (m := ⊤) (n := ∞) (x := x) hm hmr hD BoundarylessManifold.isInteriorPoint
  have hW_nontriv : Nontrivial W := Module.nontrivial_of_finrank_pos (hW.symm ▸ hk)
  let e' : OpenPartialHomeomorph M₀ E₀ := e.trans I₀.interiorChart
  have hx_int : I₀ (e x) ∈ interior (range I₀) := by
    have hiff := (e.isLocalDiffeomorphAt_of_mem_maximalAtlas he hx).isInteriorPoint_iff (by simp)
    have hIntH : I₀.IsInteriorPoint (e x) := hiff.mp BoundarylessManifold.isInteriorPoint
    simpa [ModelWithCorners.isInteriorPoint_iff, extChartAt_model_space_eq_id] using hIntH
  have hxe' : x ∈ e'.source := by
    simpa only [e', OpenPartialHomeomorph.trans_source, ModelWithCorners.interiorChart_source,
      mem_inter_iff, mem_preimage] using ⟨hx, hx_int⟩
  have he'_src : ∀ y ∈ e'.source, y ∈ e.source ∧ I₀ (e y) ∈ interior (range I₀) := fun y hy ↦ by
    simpa only [e', OpenPartialHomeomorph.trans_source, ModelWithCorners.interiorChart_source,
      mem_inter_iff, mem_preimage] using hy
  have he'_coe : (⇑e' : M₀ → E₀) = I₀ ∘ e := funext fun y ↦ by
    simp [e', OpenPartialHomeomorph.coe_trans, ModelWithCorners.interiorChart_coe]
  have he'_symm_coe : (⇑e'.symm : E₀ → M₀) = e.symm ∘ I₀.symm := funext fun z ↦ by
    simp [e', OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      OpenPartialHomeomorph.coe_trans, ModelWithCorners.interiorChart_coe_symm]
  have hcont_to : ContMDiffOn I₀ 𝓘(ℝ, E₀) ∞ e' e'.source := by
    rw [he'_coe]
    exact (e.contMDiffOn_extend he).mono fun y hy ↦ (he'_src y hy).1
  have hcont_inv : ContMDiffOn 𝓘(ℝ, E₀) I₀ ∞ e'.symm e'.target := by
    have hsub : e'.target ⊆ I₀ '' e.target := fun z hz ↦ by
      have hz' : z ∈ interior (range I₀) ∧ I₀.symm z ∈ e.target := by
        simpa only [e', OpenPartialHomeomorph.trans_target, ModelWithCorners.interiorChart_target,
          ModelWithCorners.interiorChart_coe_symm, mem_inter_iff, mem_preimage] using hz
      exact ⟨I₀.symm z, hz'.2, I₀.right_inv (interior_subset hz'.1)⟩
    rw [he'_symm_coe]
    exact (contMDiffOn_extend_symm he).mono hsub
  let Φ : PartialDiffeomorph I₀ 𝓘(ℝ, E₀) M₀ E₀ ∞ :=
    { e'.toPartialEquiv with
      open_source := e'.open_source
      open_target := e'.open_target
      contMDiffOn_toFun := hcont_to
      contMDiffOn_invFun := hcont_inv }
  let p : W → E₀ := fun w ↦ Φ x + (w : E₀)
  have hp : ContMDiff 𝓘(ℝ, W) 𝓘(ℝ, E₀) ∞ p := (contDiff_const.add W.subtypeL.contDiff).contMDiff
  let U : TopologicalSpace.Opens W := ⟨p ⁻¹' Φ.target, Φ.open_target.preimage hp.continuous⟩
  let u : U := ⟨0, by simpa [U, p] using Φ.map_source hxe'⟩
  let f : U → M₀ := fun w ↦ Φ.symm (p w)
  have hf_sm : ContMDiff 𝓘(ℝ, W) I₀ ∞ f :=
    Φ.symm.contMDiffOn.comp_contMDiff (hp.comp contMDiff_subtypeVal) fun w ↦ w.property
  have hfx (w : U) : f w ∈ Φ.source := Φ.map_target w.property
  have hcomp : (Φ ∘ f : U → E₀) = p ∘ (Subtype.val : U → W) := funext fun w ↦ Φ.right_inv w.property
  have hchain (w : U) :
      (mfderiv I₀ 𝓘(ℝ, E₀) Φ (f w)).comp (mfderiv 𝓘(ℝ, W) I₀ f w) = W.subtypeL := by
    rw [← mfderiv_comp w (Φ.mdifferentiableAt (by simp) (hfx w))
      ((hf_sm w).mdifferentiableAt (by simp)), hcomp]
    ext v
    have hdp : fderiv ℝ p (w : W) = W.subtypeL := (W.subtypeL.hasFDerivAt.const_add (Φ x)).fderiv
    have h1 := TauCeti.Manifold.mfderiv_comp_subtype_val_apply (I := 𝓘(ℝ, E₀)) (J := 𝓘(ℝ, W))
      (U := U) (f := p) (x := w) v
    rw [h1, mfderiv_eq_fderiv, hdp]
    rfl
  have hf_imm : IsImmersion 𝓘(ℝ, W) I₀ ∞ f :=
    isImmersion_iff_forall_isImmersionAt.mpr fun w ↦
      hf_sm.contMDiffOn.isImmersionAt_of_injective_mfderiv_of_isInteriorPoint isOpen_univ
        (mem_univ w) (by simp) BoundarylessManifold.isInteriorPoint
        BoundarylessManifold.isInteriorPoint fun a b hab ↦ by
          have h := congrArg (mfderiv I₀ 𝓘(ℝ, E₀) Φ (f w)) hab
          rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, hchain] at h
          exact Subtype.ext h
  refine ⟨W, U, u, f, hW, ?_, ?_, ?_⟩
  · simpa only [f, p, u, ZeroMemClass.coe_zero, add_zero, PartialDiffeomorph.symm_toPartialEquiv]
      using Φ.left_inv hxe'
  · intro w₁ w₂ hw
    have h := congrArg Φ hw
    have h1 : Φ (f w₁) = p w₁ := Φ.toPartialEquiv.right_inv w₁.property
    have h2 : Φ (f w₂) = p w₂ := Φ.toPartialEquiv.right_inv w₂.property
    rw [h1, h2] at h; exact Subtype.ext (Subtype.ext (add_left_cancel h))
  · rw [isIntegralManifold_iff]
    refine ⟨⟨u⟩, hf_imm, fun w ↦ ?_⟩
    apply Submodule.map_injective_of_injective
      ((Φ.isLocalDiffeomorphAt I₀ 𝓘(ℝ, E₀) ∞ (hfx w)).isInvertible_mfderiv (by simp)).injective
    have hflat' : (D (f w)).map (mfderiv I₀ 𝓘(ℝ, E₀) Φ (f w)).toLinearMap = W := by
      rw [show (⇑Φ : M₀ → E₀) = I₀ ∘ e from he'_coe]
      exact hflat (f w) (he'_src (f w) (hfx w)).1
    rw [hflat', ← LinearMap.range_comp, ← ContinuousLinearMap.toLinearMap_comp, hchain]
    exact Submodule.range_subtype _

/-- Covering-map criterion for a surjective local-homeomorphism homomorphism out of a group whose
left translations are homeomorphisms. -/
private lemma isCoveringMap_of_leftMulHomeo {X B : Type*}
    [Group X] [TopologicalSpace X] [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    (p : X →* B) (xMulHomeo : X → X ≃ₜ X)
    (hxMul : ∀ x y : X, xMulHomeo x y = x * y)
    (hp_loc : IsLocalHomeomorph p) (hp_surj : Surjective p) : IsCoveringMap p := by
  intro g₀
  obtain ⟨x₀, hx₀⟩ := hp_surj g₀
  obtain ⟨e, h1e, he_eq⟩ := hp_loc 1
  have he_on (v : X) : p v = e v := congrFun he_eq v
  let W₀ : Set B := (g₀ * ·) '' e.target
  have hW₀_open : IsOpen W₀ := (Homeomorph.mulLeft g₀).isOpenMap _ e.open_target
  have hg₀W₀ : g₀ ∈ W₀ := ⟨1, by simpa [← he_on 1] using e.map_source h1e, mul_one g₀⟩
  have hsheet_open (k : p.ker) : IsOpen (xMulHomeo (x₀ * k.val) '' e.source) :=
    (xMulHomeo (x₀ * k.val)).isOpenMap _ e.open_source
  have hsheet_sub (k : p.ker) : xMulHomeo (x₀ * k.val) '' e.source ⊆ p ⁻¹' W₀ := by
    rintro _ ⟨v, hv, rfl⟩
    have hk : p k.val = 1 := k.property
    exact ⟨p v, (he_on v).symm ▸ e.map_source hv, by simp [hxMul, hx₀, hk]⟩
  have hpre_eq : p ⁻¹' W₀ = ⋃ k : p.ker, xMulHomeo (x₀ * k.val) '' e.source := by
    refine Subset.antisymm (fun y hy ↦ ?_) (iUnion_subset hsheet_sub)
    rcases hy with ⟨w, hw, hgw⟩
    let v : X := e.symm w
    have hv : v ∈ e.source := e.map_target hw
    have hpv : p v = w := (he_on v).trans (e.right_inv hw)
    have hk : x₀⁻¹ * y * v⁻¹ ∈ p.ker := by simp [MonoidHom.mem_ker, hx₀, ← hgw, hpv]
    refine mem_iUnion.mpr ⟨⟨x₀⁻¹ * y * v⁻¹, hk⟩, v, hv, ?_⟩
    rw [hxMul]; group
  have hpre_open : IsOpen (p ⁻¹' W₀) := hpre_eq ▸ isOpen_iUnion hsheet_open
  let _ : TopologicalSpace p.ker := ⊥
  have hdisc : DiscreteTopology p.ker := ⟨rfl⟩
  let Φ : (W₀ × p.ker) → (p ⁻¹' W₀) := fun wk ↦
    ⟨x₀ * wk.2.val * e.symm (g₀⁻¹ * wk.1.val), by
      rcases wk.1.property with ⟨w, hw, hgw⟩
      rw [show g₀⁻¹ * wk.1.val = w by rw [← hgw, inv_mul_cancel_left], ← hxMul]
      exact hsheet_sub wk.2 ⟨e.symm w, e.map_target hw, rfl⟩⟩
  have hΦ_bij : Bijective Φ := by
    refine ⟨fun ⟨⟨w₁, hw₁⟩, k₁⟩ ⟨⟨w₂, hw₂⟩, k₂⟩ heq ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
    · have hval : x₀ * k₁.val * e.symm (g₀⁻¹ * w₁) = x₀ * k₂.val * e.symm (g₀⁻¹ * w₂) :=
        congrArg Subtype.val heq
      have hpval := congrArg p hval
      rcases hw₁ with ⟨u₁, hu₁, rfl⟩; rcases hw₂ with ⟨u₂, hu₂, rfl⟩
      simp only [inv_mul_cancel_left] at hval hpval
      have he₁ : p (e.symm u₁) = u₁ := (he_on _).trans (e.right_inv hu₁)
      have he₂ : p (e.symm u₂) = u₂ := (he_on _).trans (e.right_inv hu₂)
      have hk₁ : p k₁.val = 1 := k₁.property; have hk₂ : p k₂.val = 1 := k₂.property
      simp only [map_mul, hx₀, hk₁, hk₂, mul_one, he₁, he₂] at hpval
      have hu : u₁ = u₂ := mul_left_cancel hpval; subst hu
      exact Prod.ext rfl (Subtype.ext (mul_left_cancel (mul_right_cancel hval)))
    · have hy' := hy; rw [hpre_eq, mem_iUnion] at hy'
      rcases hy' with ⟨k, v, hv, rfl⟩
      refine ⟨(⟨p (xMulHomeo (x₀ * k.val) v), hy⟩, k), Subtype.ext ?_⟩
      have hk : p k.val = 1 := k.property
      have hgv : g₀⁻¹ * p (xMulHomeo (x₀ * k.val) v) = p v := by simp [hxMul, hx₀, hk]
      dsimp only [Φ]; rw [hgv, he_on v, e.left_inv hv, hxMul]
  have hΦ_cont : Continuous Φ := continuous_iff_continuousAt.mpr fun ⟨⟨w, hw⟩, k⟩ ↦ by
    have hconst : ∀ᶠ z : W₀ × p.ker in 𝓝 (⟨w, hw⟩, k), z.2 = k :=
      ((isOpen_discrete ({k} : Set p.ker)).preimage continuous_snd).mem_nhds rfl
    have hsingle : Continuous (fun w' : W₀ ↦ Φ (w', k)) := continuous_induced_rng.mpr <| by
      have h1 : Continuous (fun w' : W₀ ↦ g₀⁻¹ * w'.val) :=
        continuous_const.mul continuous_subtypeVal
      have h2 : Continuous (fun w' : W₀ ↦ e.symm (g₀⁻¹ * w'.val)) :=
        e.continuousOn_symm.comp_continuous h1 fun w' ↦ by
          rcases w'.property with ⟨u, hu, hgu⟩; simpa [← hgu] using hu
      have hfun : (Subtype.val ∘ fun w' : W₀ ↦ Φ (w', k)) =
          fun w' ↦ xMulHomeo (x₀ * k.val) (e.symm (g₀⁻¹ * w'.val)) :=
            funext fun _ ↦ (hxMul _ _).symm
      rw [hfun]; exact (xMulHomeo (x₀ * k.val)).continuous.comp h2
    have hcomp : ContinuousAt (fun z : W₀ × p.ker ↦ Φ (z.1, k)) (⟨w, hw⟩, k) :=
      (hsingle.comp continuous_fst).continuousAt
    exact hcomp.congr (hconst.mono fun z hz ↦ congrArg Φ (Prod.ext rfl hz.symm))
  have hΦ_open : IsOpenMap Φ := fun s hs ↦ isOpen_induced_iff.mpr <| by
    refine ⟨Subtype.val '' (Φ '' s), ?_, by ext ⟨y, hy⟩; simp⟩
    have hEq : Subtype.val '' (Φ '' s) =
        ⋃ k : p.ker, xMulHomeo (x₀ * k.val) ''
          (e.symm '' ((g₀⁻¹ * ·) '' (Subtype.val '' {w : W₀ | (w, k) ∈ s}))) := by
      ext y
      constructor
      · rintro ⟨_, ⟨⟨⟨w, hw⟩, k⟩, hwk, rfl⟩, rfl⟩
        exact mem_iUnion.mpr ⟨k, e.symm (g₀⁻¹ * w),
          ⟨g₀⁻¹ * w, ⟨w, ⟨⟨w, hw⟩, hwk, rfl⟩, rfl⟩, rfl⟩, hxMul _ _⟩
      · intro hy
        rcases mem_iUnion.mp hy with ⟨k, _, ⟨_, ⟨_, ⟨⟨w, hw⟩, hwk, rfl⟩, rfl⟩, rfl⟩, hyeq⟩
        exact ⟨Φ (⟨w, hw⟩, k), ⟨(⟨w, hw⟩, k), hwk, rfl⟩, (hxMul _ _).symm.trans hyeq⟩
    rw [hEq]
    refine isOpen_iUnion fun k ↦ (xMulHomeo (x₀ * k.val)).isOpenMap _ ?_
    have hs_k : IsOpen {w : W₀ | (w, k) ∈ s} := hs.preimage (continuous_id.prodMk continuous_const)
    have hmul_k : IsOpen ((g₀⁻¹ * ·) '' (Subtype.val '' {w : W₀ | (w, k) ∈ s})) :=
      (Homeomorph.mulLeft g₀⁻¹).isOpenMap _ (hW₀_open.isOpenMap_subtypeVal _ hs_k)
    have hsub_t : (g₀⁻¹ * ·) '' (Subtype.val '' {w : W₀ | (w, k) ∈ s}) ⊆ e.target := by
      rintro _ ⟨_, ⟨⟨_, ⟨u, hu, rfl⟩⟩, _, rfl⟩, rfl⟩; simpa [inv_mul_cancel_left] using hu
    exact e.isOpen_image_symm_of_subset_target hmul_k hsub_t
  have hΦ_homeo : IsHomeomorph Φ := ⟨hΦ_cont, hΦ_open, hΦ_bij⟩
  let H := (hΦ_homeo.homeomorph Φ).symm
  have hH_proj : ∀ y : p ⁻¹' W₀, (H y).1.val = p y.val := by
    intro y
    have hΦH : Φ (H y) = y := (hΦ_homeo.homeomorph Φ).apply_symm_apply y
    have hval : p (Φ (H y)).val = p y.val := congrArg (fun z : p ⁻¹' W₀ ↦ p z.val) hΦH
    rcases (H y).1.property with ⟨u, hu, hgu⟩
    have heu : p (e.symm u) = u := (he_on _).trans (e.right_inv hu)
    have hk : p (H y).2.val = 1 := (H y).2.property
    have hΦval : (Φ (H y)).val = x₀ * (H y).2.val * e.symm (g₀⁻¹ * (H y).1.val) := rfl
    rw [hΦval, show g₀⁻¹ * (H y).1.val = u by rw [← hgu, inv_mul_cancel_left]] at hval
    simp only [map_mul, hx₀, hk, mul_one, heu, hgu] at hval
    exact hval
  exact IsEvenlyCovered.to_isEvenlyCovered_preimage
    ⟨hdisc, W₀, hg₀W₀, hW₀_open, hpre_open, H, hH_proj⟩

/-- **Lie's Second Theorem.** Let `G` and `K` be finite-dimensional smooth real Lie
groups with `G` connected and simply connected. Then every Lie algebra homomorphism
`φ : LeftInvariantDerivation I G →ₗ⁅ℝ⁆ LeftInvariantDerivation J K` integrates to a unique
smooth Lie group homomorphism `Φ : ContMDiffMonoidMorphism I J ∞ G K` with `lieMap Φ = φ`. -/
theorem existsUnique_contMDiffMonoidMorphism_of_lieHom
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    [LieGroup I ∞ G] [LieGroup J ∞ K]
    [ConnectedSpace G] [SimplyConnectedSpace G]
    (φ : LeftInvariantDerivation I G →ₗ⁅ℝ⁆ LeftInvariantDerivation J K) :
    ∃! Φ : ContMDiffMonoidMorphism I J ∞ G K, lieMap Φ = φ := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ : T2Space K := J.t2Space_of_lieGroup ∞
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let _ : CompleteSpace E' := FiniteDimensional.completeSpace ℝ E'
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let _ : IsTopologicalGroup K := topologicalGroup_of_lieGroup J ∞
  by_cases hdim0 : Module.finrank ℝ E = 0
  · have hEsub : Subsingleton E := Module.finrank_zero_iff.mp hdim0
    have hLsub : Subsingleton (LeftInvariantDerivation I G) :=
      (leftInvariantDerivationLinearIsometryEquivModelVectorSpace (I := I) (G := G)).toEquiv
        |>.subsingleton
    let Φ₁ : ContMDiffMonoidMorphism I J ∞ G K :=
      { toFun := fun _ ↦ 1
        map_one' := rfl
        map_mul' := fun _ _ ↦ (mul_one 1).symm
        contMDiff_toFun := contMDiff_const }
    have hlie₁ : lieMap Φ₁ = φ := LieHom.ext fun X ↦ by
      rw [Subsingleton.elim X 0, map_zero, map_zero]
    exact ⟨Φ₁, hlie₁, fun Ψ hΨ ↦ lieMap_injective (hΨ.trans hlie₁.symm)⟩
  have hdim_pos : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero hdim0
  let S : Submodule ℝ (GroupLieAlgebra (I.prod J) (G × K)) :=
    graphTangentSubmodule (I := I) (J := J) φ
  let D : ∀ z : G × K, Submodule ℝ (TangentSpace (I.prod J) z) := mulInvariantDistribution S
  have hD : IsContMDiffDistribution (I.prod J) ((⊤ : ℕ∞) : ℕ∞ω) (Module.finrank ℝ E) D := by
    rw [← finrank_graphTangentSubmodule (I := I) (J := J) φ]
    exact isContMDiffDistribution_mulInvariantDistribution (I := I.prod J) (G := G × K)
      (S := S) (m := ((⊤ : ℕ∞) : ℕ∞ω)) (n := ∞) (by simp)
  have hinv : IsInvolutiveDistribution (I.prod J) D :=
    isInvolutiveDistribution_mulInvariantDistribution (I := I.prod J) (G := G × K) (S := S)
      (fun _ hv _ hw ↦ graphTangentSubmodule_lie_mem (I := I) (J := J) φ hv hw)
  obtain ⟨W, U, u₀, f₀, hWdim, hf₀_u₀, hf₀_inj, hf₀_int⟩ :=
    exists_localIntegral_of_involutive (I₀ := I.prod J) (M₀ := G × K) hdim_pos hinv hD (1 : G × K)
  let fam : (G × K) → U → G × K := fun g u ↦ g * f₀ u
  have hfam_inj : ∀ g : G × K, Injective (fam g) := fun g ↦ (mul_right_injective g).comp hf₀_inj
  have hfam_int : ∀ g : G × K, IsIntegralManifold 𝓘(ℝ, W) ((⊤ : ℕ∞) : ℕ∞ω) D (fam g) := by
    intro g; rw [isIntegralManifold_iff]
    refine ⟨⟨u₀⟩, hf₀_int.isImmersion.comp_diffeomorph
      (Diffeomorph.smul (I.prod J) (I.prod J) ∞ g), fun u ↦ ?_⟩
    have hcomp := mfderiv_comp (I := 𝓘(ℝ, W)) (I' := I.prod J) (I'' := I.prod J) u
      (mdifferentiableAt_mul_left (I := I.prod J) (a := g) (b := f₀ u))
      (hf₀_int.contMDiff.mdifferentiable (by simp) u)
    change LinearMap.range
      (mfderiv 𝓘(ℝ, W) (I.prod J) ((fun z : G × K ↦ g * z) ∘ f₀) u).toLinearMap = D (g * f₀ u)
    rw [hcomp, ContinuousLinearMap.toLinearMap_comp, LinearMap.range_comp, hf₀_int.range_mfderiv u]
    exact map_mfderiv_mul_left_mulInvariantDistribution (I := I.prod J) (S := S) g (f₀ u)
  have hcover : ∀ x : G × K, ∃ g : G × K, ∃ u : U, fam g u = x :=
    fun x ↦ ⟨x, u₀, by simp [fam, hf₀_u₀]⟩
  let tGK : TopologicalSpace (G × K) := inferInstance
  let t : TopologicalSpace (G × K) := ⨆ g : G × K, TopologicalSpace.coinduced (fam g) inferInstance
  let : TopologicalSpace (G × K) := tGK
  let _ : ChartedSpace W (WithTopology (G × K) t) :=
    chartedSpaceOfIntegralManifolds (I := I.prod J) (J := 𝓘(ℝ, W)) (m := (⊤ : ℕ∞)) (r := ∞)
      hfam_int le_top (by simp) hinv hD hfam_inj hcover
  have hmanL : IsManifold 𝓘(ℝ, W) ((⊤ : ℕ∞) : ℕ∞ω) (WithTopology (G × K) t) :=
    isManifold_chartedSpaceOfIntegralManifolds (I := I.prod J) (J := 𝓘(ℝ, W))
      (m := (⊤ : ℕ∞)) (r := ∞) hfam_int le_top (by simp) hinv hD hfam_inj hcover
  have hofTop_int : IsIntegralManifold (I := I.prod J) 𝓘(ℝ, W) ((⊤ : ℕ∞) : ℕ∞ω) D
      (WithTopology.ofTopology (t := t)) :=
    isIntegralManifold_ofTopology (I := I.prod J) (J := 𝓘(ℝ, W)) (m := (⊤ : ℕ∞)) (r := ∞)
      hfam_int le_top (by simp) hinv hD hfam_inj hcover
  have hmulL_cont (x : G × K) : Continuous (fun y : WithTopology (G × K) t ↦
      WithTopology.toTopology t (x * WithTopology.ofTopology y)) := by
    rw [continuous_def]; intro s hs
    rw [WithTopology.isOpen_iff, isOpen_iSup_iff] at hs ⊢; intro g
    change IsOpen ((fam g) ⁻¹' (WithTopology.toTopology t ⁻¹'
      ((fun y : WithTopology (G × K) t ↦
        WithTopology.toTopology t (x * WithTopology.ofTopology y)) ⁻¹' s)))
    have hpre : (fam g) ⁻¹' (WithTopology.toTopology t ⁻¹'
        ((fun y : WithTopology (G × K) t ↦
          WithTopology.toTopology t (x * WithTopology.ofTopology y)) ⁻¹' s)) =
        (fam (x * g)) ⁻¹' (WithTopology.toTopology t ⁻¹' s) := by
      ext u; simp [fam, mul_assoc]
    rw [hpre]; exact hs (x * g)
  let leftMulHomeo (x : G × K) : WithTopology (G × K) t ≃ₜ WithTopology (G × K) t :=
    { toFun := fun y ↦ WithTopology.toTopology t (x * WithTopology.ofTopology y)
      invFun := fun y ↦ WithTopology.toTopology t (x⁻¹ * WithTopology.ofTopology y)
      left_inv := fun y ↦ by simp
      right_inv := fun y ↦ by simp
      continuous_toFun := hmulL_cont x
      continuous_invFun := hmulL_cont x⁻¹ }
  let _ : LocallyPathConnectedSpace (WithTopology (G × K) t) :=
    𝓘(ℝ, W).locallyPathConnectedSpace_of_chartedSpace (WithTopology (G × K) t)
  let C : Set (WithTopology (G × K) t) := connectedComponent (WithTopology.toTopology t (1 : G × K))
  have hC_one : WithTopology.toTopology t (1 : G × K) ∈ C := mem_connectedComponent
  have hC_conn : IsConnected C := isConnected_connectedComponent
  have hC_mul_left (x : G × K) (hx : WithTopology.toTopology t x ∈ C) :
      leftMulHomeo x '' C = C := by
    have hsub : leftMulHomeo x '' C ⊆ C := by
      have h1 : leftMulHomeo x '' C ⊆ connectedComponent (WithTopology.toTopology t x) :=
        (hC_conn.image _ (leftMulHomeo x).continuous.continuousOn).subset_connectedComponent
          ⟨WithTopology.toTopology t 1, hC_one, by simp [leftMulHomeo]⟩
      rwa [(connectedComponent_eq hx).symm] at h1
    refine Subset.antisymm hsub fun y hy ↦
      ⟨(leftMulHomeo x).symm y, ?_, (leftMulHomeo x).apply_symm_apply y⟩
    exact (hC_conn.image _ (leftMulHomeo x).symm.continuous.continuousOn).subset_connectedComponent
      ⟨WithTopology.toTopology t x, hx, by simp [leftMulHomeo]⟩ ⟨y, hy, rfl⟩
  let X : TopologicalSpace.Opens (WithTopology (G × K) t) := ⟨C, isOpen_connectedComponent⟩
  have hX_mul_mem {x y : X} :
      WithTopology.toTopology t
        (WithTopology.ofTopology x.val * WithTopology.ofTopology y.val) ∈ C := by
    rw [← hC_mul_left (WithTopology.ofTopology x.val) x.property]; exact ⟨y.val, y.property, rfl⟩
  have hX_inv_mem {x : X} :
      WithTopology.toTopology t (WithTopology.ofTopology x.val)⁻¹ ∈ C := by
    have h1 : WithTopology.toTopology t (1 : G × K) ∈
        leftMulHomeo (WithTopology.ofTopology x.val) '' C :=
      (hC_mul_left (WithTopology.ofTopology x.val) x.property).symm ▸ hC_one
    rcases h1 with ⟨z, hz, hxz⟩
    have hz_eq : z = WithTopology.toTopology t (WithTopology.ofTopology x.val)⁻¹ := by
      simpa [leftMulHomeo] using congrArg (leftMulHomeo (WithTopology.ofTopology x.val)).symm hxz
    exact hz_eq ▸ hz
  let _ : Group X :=
    { mul := fun x y ↦ ⟨WithTopology.toTopology t
          (WithTopology.ofTopology x.val * WithTopology.ofTopology y.val), hX_mul_mem⟩
      one := ⟨WithTopology.toTopology t (1 : G × K), hC_one⟩
      inv := fun x ↦ ⟨WithTopology.toTopology t (WithTopology.ofTopology x.val)⁻¹, hX_inv_mem⟩
      mul_assoc := fun a b c ↦ Subtype.ext <| by
        change WithTopology.toTopology t ((WithTopology.ofTopology a.val *
          WithTopology.ofTopology b.val) * WithTopology.ofTopology c.val) =
          WithTopology.toTopology t (WithTopology.ofTopology a.val *
            (WithTopology.ofTopology b.val * WithTopology.ofTopology c.val))
        simp only [mul_assoc]
      one_mul := fun a ↦ Subtype.ext <| by
        change WithTopology.toTopology t ((1 : G × K) * WithTopology.ofTopology a.val) = a.val
        simp only [one_mul, WithTopology.toTopology_ofTopology]
      mul_one := fun a ↦ Subtype.ext <| by
        change WithTopology.toTopology t (WithTopology.ofTopology a.val * (1 : G × K)) = a.val
        simp only [mul_one, WithTopology.toTopology_ofTopology]
      inv_mul_cancel := fun a ↦ Subtype.ext <| by
        change WithTopology.toTopology t ((WithTopology.ofTopology a.val)⁻¹ *
          WithTopology.ofTopology a.val) = WithTopology.toTopology t (1 : G × K)
        simp only [inv_mul_cancel] }
  have hX_path : PathConnectedSpace X := by
    have hpc : IsPathConnected (connectedComponent (WithTopology.toTopology t (1 : G × K))) := by
      rw [← pathComponent_eq_connectedComponent]; exact isPathConnected_pathComponent
    exact isPathConnected_iff_pathConnectedSpace.mp hpc
  let p : X →* G :=
    { toFun := fun x ↦ (WithTopology.ofTopology x.val).1
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  have hp_sm : ContMDiff 𝓘(ℝ, W) I ∞ p :=
    contMDiff_fst.comp (hofTop_int.contMDiff.comp contMDiff_subtypeVal)
  have hp_mfderiv_inj (x : X) : Injective (mfderiv 𝓘(ℝ, W) I p x) := by
    intro v₁ v₂ hv
    have hsub_md : MDifferentiableAt 𝓘(ℝ, W) 𝓘(ℝ, W) (Subtype.val : X → WithTopology (G × K) t) x :=
      (contMDiff_subtypeVal (n := ∞)).mdifferentiable (by simp) x
    have hof_md : MDifferentiableAt 𝓘(ℝ, W) (I.prod J) (WithTopology.ofTopology (t := t)) x.val :=
      hofTop_int.contMDiff.mdifferentiable (by simp) x.val
    have hsub_inj :
        Injective (mfderiv 𝓘(ℝ, W) 𝓘(ℝ, W) (Subtype.val : X → WithTopology (G × K) t) x) :=
      ((isLocalDiffeomorph_subtype_val (I := 𝓘(ℝ, W)) (n := ∞) (U := X) x).isInvertible_mfderiv
        (by simp)).injective
    have hval_inj : Injective (mfderiv 𝓘(ℝ, W) (I.prod J)
        (WithTopology.ofTopology ∘ (Subtype.val : X → WithTopology (G × K) t)) x) := by
      rw [mfderiv_comp x hof_md hsub_md]
      exact (hofTop_int.isImmersion.mfderiv_injective (by simp) x.val).comp hsub_inj
    apply hval_inj
    let g := WithTopology.ofTopology x.val
    let w₁ := mfderiv 𝓘(ℝ, W) (I.prod J)
      (WithTopology.ofTopology ∘ (Subtype.val : X → WithTopology (G × K) t)) x v₁
    let w₂ := mfderiv 𝓘(ℝ, W) (I.prod J)
      (WithTopology.ofTopology ∘ (Subtype.val : X → WithTopology (G × K) t)) x v₂
    have hw_mem (v : TangentSpace 𝓘(ℝ, W) x) :
        mfderiv 𝓘(ℝ, W) (I.prod J)
          (WithTopology.ofTopology ∘ (Subtype.val : X → WithTopology (G × K) t)) x v ∈ D g := by
      rw [mfderiv_comp x hof_md hsub_md, ContinuousLinearMap.comp_apply,
        ← hofTop_int.range_mfderiv x.val]
      exact LinearMap.mem_range_self _ _
    have hcomp_p (v : TangentSpace 𝓘(ℝ, W) x) :
        mfderiv 𝓘(ℝ, W) I p x v = mfderiv (I.prod J) I (@Prod.fst G K) g
          (mfderiv 𝓘(ℝ, W) (I.prod J)
            (WithTopology.ofTopology ∘ (Subtype.val : X → WithTopology (G × K) t)) x v) :=
      mfderiv_comp_apply (I := 𝓘(ℝ, W)) (I' := I.prod J) (I'' := I) (g := @Prod.fst G K)
        (f := WithTopology.ofTopology ∘ (Subtype.val : X → WithTopology (G × K) t)) x
        ((contMDiff_fst (n := ∞)).mdifferentiable (by simp) g) (hof_md.comp x hsub_md) v
    have hfst_w : mfderiv (I.prod J) I (@Prod.fst G K) g w₁ =
        mfderiv (I.prod J) I (@Prod.fst G K) g w₂ := by rw [← hcomp_p v₁, ← hcomp_p v₂, hv]
    have hcomm (w : TangentSpace (I.prod J) g) :
        mfderiv (I.prod J) I (@Prod.fst G K) (1 : G × K)
            (mfderiv (I.prod J) (I.prod J) (g⁻¹ * ·) g w) =
          mfderiv I I (g.1⁻¹ * ·) g.1 (mfderiv (I.prod J) I (@Prod.fst G K) g w) := by
      have hfun : (@Prod.fst G K) ∘ (fun z : G × K ↦ g⁻¹ * z) =
          (fun a : G ↦ g.1⁻¹ * a) ∘ (@Prod.fst G K) := funext fun _ ↦ rfl
      have hL := mfderiv_comp_apply_of_eq (I := I.prod J) (I' := I.prod J) (I'' := I) g
        ((contMDiff_fst (n := ∞)).mdifferentiable (by simp) 1)
        (mdifferentiableAt_mul_left (I := I.prod J) (a := g⁻¹) (b := g)) (inv_mul_cancel g) w
      have hR := mfderiv_comp_apply (I := I.prod J) (I' := I) (I'' := I) g
        (mdifferentiableAt_mul_left (I := I) (a := g.1⁻¹) (b := g.1))
        ((contMDiff_fst (n := ∞)).mdifferentiable (by simp) g) w
      rw [← hL, hfun, hR]
    have hS_eq : mfderiv (I.prod J) (I.prod J) (g⁻¹ * ·) g w₁ =
        mfderiv (I.prod J) (I.prod J) (g⁻¹ * ·) g w₂ := by
      have h1 : (⟨mfderiv (I.prod J) (I.prod J) (g⁻¹ * ·) g w₁,
            (mem_mulInvariantDistribution_iff (I := I.prod J) (S := S)).mp (hw_mem v₁)⟩ : S) =
          ⟨mfderiv (I.prod J) (I.prod J) (g⁻¹ * ·) g w₂,
            (mem_mulInvariantDistribution_iff (I := I.prod J) (S := S)).mp (hw_mem v₂)⟩ := by
        apply (graphTangentSubmodule_fst_bijective (I := I) (J := J) φ).1
        dsimp only; rw [hcomm w₁, hcomm w₂, hfst_w]
      exact congrArg Subtype.val h1
    have hL_diffeo := (Diffeomorph.smul (I.prod J) (I.prod J) ∞ g⁻¹).isLocalDiffeomorph g
    exact (hL_diffeo.isInvertible_mfderiv (by simp)).injective hS_eq
  have hp_locDiffeo : IsLocalDiffeomorph 𝓘(ℝ, W) I ∞ p := fun x ↦
    isLocalDiffeomorphAt_of_injective_mfderiv hp_sm.contMDiffOn isOpen_univ (mem_univ x)
      BoundarylessManifold.isInteriorPoint (by simp) (hp_mfderiv_inj x) hWdim
  have hp_surj : Surjective p := p.surjective_of_isOpenMap hp_locDiffeo.isLocalHomeomorph.isOpenMap
  let xMulHomeo (x₀ : X) : X ≃ₜ X :=
    { toFun := fun y ↦ x₀ * y
      invFun := fun y ↦ x₀⁻¹ * y
      left_inv := inv_mul_cancel_left x₀
      right_inv := mul_inv_cancel_left x₀
      continuous_toFun := continuous_induced_rng.mpr
        ((leftMulHomeo (WithTopology.ofTopology x₀.val)).continuous.comp continuous_subtypeVal)
      continuous_invFun := continuous_induced_rng.mpr
        ((leftMulHomeo (WithTopology.ofTopology x₀.val)⁻¹).continuous.comp continuous_subtypeVal) }
  have hp_cov : IsCoveringMap p :=
    isCoveringMap_of_leftMulHomeo p xMulHomeo (fun _ _ ↦ rfl) hp_locDiffeo.isLocalHomeomorph hp_surj
  have hp_bij : Bijective p := ⟨hp_cov.injective, hp_surj⟩
  let pDiffeo : Diffeomorph 𝓘(ℝ, W) I X G ∞ := hp_locDiffeo.diffeomorphOfBijective hp_bij
  let Γ : G → X := pDiffeo.symm
  have hpΓ (g : G) : p (Γ g) = g := by
    have h := pDiffeo.apply_symm_apply g
    rwa [hp_locDiffeo.coe_diffeomorphOfBijective hp_bij] at h
  have hΓ_sm : ContMDiff I 𝓘(ℝ, W) ∞ Γ := pDiffeo.symm.contMDiff
  have hΓ_mul (a b : G) : Γ (a * b) = Γ a * Γ b := hp_bij.1 (by rw [map_mul, hpΓ, hpΓ, hpΓ])
  have hΓ_one : Γ 1 = 1 := hp_bij.1 (by rw [map_one, hpΓ])
  let Φ : ContMDiffMonoidMorphism I J ∞ G K :=
    { toFun := fun g ↦ (WithTopology.ofTopology (Γ g).val).2
      map_one' := by change (WithTopology.ofTopology (Γ 1).val).2 = 1; rw [hΓ_one]; rfl
      map_mul' := fun a b ↦ by rw [hΓ_mul]; rfl
      contMDiff_toFun :=
        contMDiff_snd.comp (hofTop_int.contMDiff.comp (contMDiff_subtypeVal.comp hΓ_sm)) }
  have hlie_Φ : lieMap Φ = φ := by
    let ψ : ContMDiffMonoidMorphism I (I.prod J) ∞ G (G × K) :=
      { toFun := fun g ↦ (g, Φ g)
        map_one' := Prod.ext rfl (_root_.map_one Φ)
        map_mul' := fun a b ↦ Prod.ext rfl (_root_.map_mul Φ a b)
        contMDiff_toFun := contMDiff_id.prodMk Φ.contMDiff_toFun }
    have hψ_eq : (⇑ψ : G → G × K) = WithTopology.ofTopology ∘ Subtype.val ∘ Γ :=
      funext fun g ↦ Prod.ext (hpΓ g).symm rfl
    apply LieHom.ext; intro X₀
    let eG := leftInvariantDerivationLieEquivGroupLieAlgebra
      (I := I) (G := G) BoundarylessManifold.isInteriorPoint
    let eProd := leftInvariantDerivationLieEquivGroupLieAlgebra
      (I := I.prod J) (G := G × K) BoundarylessManifold.isInteriorPoint
    have hmemS : eProd (lieMap ψ X₀) ∈ S := by
      rw [leftInvariantDerivationLieEquivGroupLieAlgebra_lieMap ψ X₀, hψ_eq]
      have h1 := mfderiv_comp_apply_of_eq (I := I) (I' := 𝓘(ℝ, W)) (I'' := I.prod J) (1 : G)
        (hofTop_int.contMDiff.mdifferentiable (by simp) (WithTopology.toTopology t (1 : G × K)))
        ((contMDiff_subtypeVal.comp hΓ_sm).mdifferentiable (by simp) 1)
        (show (Subtype.val ∘ Γ) 1 = WithTopology.toTopology t (1 : G × K) from
          congrArg Subtype.val hΓ_one) (eG X₀)
      have hmemD : mfderiv 𝓘(ℝ, W) (I.prod J) WithTopology.ofTopology
          (WithTopology.toTopology t (1 : G × K))
          (mfderiv I 𝓘(ℝ, W) (Subtype.val ∘ Γ) 1 (eG X₀)) ∈
          D (WithTopology.ofTopology (WithTopology.toTopology t (1 : G × K))) := by
        rw [← hofTop_int.range_mfderiv (WithTopology.toTopology t (1 : G × K))]
        exact LinearMap.mem_range_self _ _
      change mfderiv I (I.prod J) (WithTopology.ofTopology ∘ (Subtype.val ∘ Γ)) 1 (eG X₀) ∈ S
      rw [h1]; rw [WithTopology.ofTopology_toTopology] at hmemD
      rwa [show D (1 : G × K) = S from mulInvariantDistribution_one] at hmemD
    obtain ⟨Y₀, hY₀⟩ := (graphTangentSubmodule_mem_iff (I := I) (J := J) φ _).mp hmemS
    have hψY : lieMap ψ X₀ = (prodLieEquiv (I := I) (I' := J) (G := G) (G' := K)).symm (Y₀, φ Y₀) :=
      eProd.injective hY₀
    have hfst : lieMap ContMDiffMonoidMorphism.fst (lieMap ψ X₀) = X₀ := by
      rw [← LieHom.comp_apply, ← lieMap_comp]
      have hcomp : (ContMDiffMonoidMorphism.fst (I := I) (I' := J) (G := G) (G' := K)).comp ψ =
          ContMDiffMonoidMorphism.id := DFunLike.coe_injective <| funext fun _ ↦ by
        rw [ContMDiffMonoidMorphism.coe_comp, ContMDiffMonoidMorphism.coe_fst,
          ContMDiffMonoidMorphism.coe_id]; rfl
      rw [hcomp, lieMap_id]; rfl
    have hsnd : lieMap ContMDiffMonoidMorphism.snd (lieMap ψ X₀) = lieMap Φ X₀ := by
      rw [← LieHom.comp_apply, ← lieMap_comp]
      have hcomp : (ContMDiffMonoidMorphism.snd (I := I) (I' := J) (G := G) (G' := K)).comp ψ =
          Φ := DFunLike.coe_injective <| funext fun _ ↦ by
        rw [ContMDiffMonoidMorphism.coe_comp, ContMDiffMonoidMorphism.coe_snd]; rfl
      rw [hcomp]
    rw [hψY, lieMap_fst_prodLieEquiv_symm] at hfst
    rw [hψY, lieMap_snd_prodLieEquiv_symm] at hsnd
    dsimp only at hfst hsnd; rw [← hsnd, hfst]
  exact ⟨Φ, hlie_Φ, fun Ψ hΨ ↦ lieMap_injective (hΨ.trans hlie_Φ.symm)⟩

end LieSecondTheorem

/-! ### 6. integration of Lie algebra crossed homomorphisms -/

namespace SmoothCrossedHom

section Integration

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {M' : Type*} [TopologicalSpace M'] {J : ModelWithCorners ℝ E' M'}
  {H : Type*} [TopologicalSpace H] [ChartedSpace M' H] [Group H]

/-- **Integration of Lie algebra crossed homomorphisms.** For finite-dimensional smooth
real Lie groups `G` and `H` with `G` connected and simply connected, every Lie algebra crossed
homomorphism `d : LieCrossedHom Θ.toLieDerivationHom` integrates to a unique smooth crossed
homomorphism `D : SmoothCrossedHom Θ` with `D.lieCrossedHom = d`. -/
theorem existsUnique_of_lieCrossedHom
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    [LieGroup I ∞ G] [LieGroup J ∞ H]
    [ConnectedSpace G] [SimplyConnectedSpace G]
    (Θ : SmoothAutHom I G J H) (d : LieCrossedHom Θ.toLieDerivationHom) :
    ∃! D : SmoothCrossedHom Θ, D.lieCrossedHom = d := by
  let ψ : LeftInvariantDerivation I G →ₗ⁅ℝ⁆
      LieAlgebra.SemiDirectSum (LeftInvariantDerivation J H) (LeftInvariantDerivation I G)
        Θ.toLieDerivationHom :=
    { toFun := fun X ↦ ⟨d X, X⟩
      map_add' := fun X Y ↦ by apply LieAlgebra.SemiDirectSum.ext <;> simp [map_add]
      map_smul' := fun r X ↦ by apply LieAlgebra.SemiDirectSum.ext <;> simp [map_smul]
      map_lie' := fun {X Y} ↦ by
        apply LieAlgebra.SemiDirectSum.ext
        · change d ⁅X, Y⁆ =
            ⁅d X, d Y⁆ + Θ.toLieDerivationHom X (d Y) - Θ.toLieDerivationHom Y (d X)
          rw [d.map_lie]; abel
        · rfl }
  let φ : LeftInvariantDerivation I G →ₗ⁅ℝ⁆
      LeftInvariantDerivation (J.prod I) (SemidirectLieGroup Θ) :=
    (SemidirectLieGroup.lieEquiv Θ).symm.toLieHom.comp ψ
  obtain ⟨Φ, hΦ_lie, _⟩ :=
    existsUnique_contMDiffMonoidMorphism_of_lieHom (I := I) (J := J.prod I) φ
  have hsnd_lie : lieMap ((SemidirectLieGroup.snd Θ).comp Φ) =
      lieMap (ContMDiffMonoidMorphism.id (I := I) (G := G)) := by
    rw [lieMap_comp, hΦ_lie, lieMap_id]
    apply LieHom.ext; intro X
    change lieMap (SemidirectLieGroup.snd Θ) ((SemidirectLieGroup.lieEquiv Θ).symm ⟨d X, X⟩) = X
    rw [← SemidirectLieGroup.lieEquiv_right, LieEquiv.apply_symm_apply]
  have hsnd : ∀ a : G, SemidirectLieGroup.snd Θ (Φ a) = a := fun a ↦ by
    simpa [ContMDiffMonoidMorphism.coe_comp, ContMDiffMonoidMorphism.coe_id] using
      DFunLike.congr_fun (lieMap_injective hsnd_lie) a
  let D : SmoothCrossedHom Θ := ofSectionHom Φ hsnd
  have hD_lie : D.lieCrossedHom = d := LieCrossedHom.ext fun X ↦ by
    rw [lieCrossedHom_apply, graphHom_ofSectionHom, hΦ_lie]
    change (SemidirectLieGroup.lieEquiv Θ
      ((SemidirectLieGroup.lieEquiv Θ).symm ⟨d X, X⟩)).left = d X
    rw [LieEquiv.apply_symm_apply]
  exact ⟨D, hD_lie, fun D' hD' ↦ eq_of_lieCrossedHom_eq (hD'.trans hD_lie.symm)⟩

end Integration

end SmoothCrossedHom

/-! ### 7. Base cases and sharpness witnesses for Lie integration -/

section Witnesses

/-- **Euclidean additive base case.** For finite-dimensional real normed spaces `E` and
`F`, every linear map `T : E →ₗ[ℝ] F` integrates uniquely to a smooth Lie group homomorphism
`Multiplicative E → Multiplicative F` whose differential at the identity is `T`. -/
theorem existsUnique_contMDiffMonoidMorphism_multiplicative_of_linearMap
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (T : E →ₗ[ℝ] F) :
    ∃! Φ : ContMDiffMonoidMorphism 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ (Multiplicative E) (Multiplicative F),
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) Φ (1 : Multiplicative E) = LinearMap.toContinuousLinearMap T := by
  let _ : PreconnectedSpace (Multiplicative E) := inferInstanceAs (PreconnectedSpace E)
  let _ : T2Space (Multiplicative F) := inferInstanceAs (T2Space F)
  let TL : E →L[ℝ] F := LinearMap.toContinuousLinearMap T
  let Φ₀ : ContMDiffMonoidMorphism 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ (Multiplicative E) (Multiplicative F) :=
    { toFun := fun x ↦ Multiplicative.ofAdd (T (Multiplicative.toAdd x))
      map_one' := by simp
      map_mul' := fun x y ↦ by simp [map_add]
      contMDiff_toFun := TL.contDiff.contMDiff }
  have hmf₀ : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) Φ₀ (1 : Multiplicative E) = TL := TL.hasMFDerivAt.mfderiv
  refine ⟨Φ₀, hmf₀, fun Ψ hΨ ↦ lieMap_injective <| LieHom.ext fun X ↦ ?_⟩
  apply (leftInvariantDerivationLinearIsometryEquivModelVectorSpace
    (I := 𝓘(ℝ, F)) (G := Multiplicative F)).injective
  rw [leftInvariantDerivationLinearIsometryEquivModelVectorSpace_lieMap Ψ X,
    leftInvariantDerivationLinearIsometryEquivModelVectorSpace_lieMap Φ₀ X, hΨ, hmf₀]; rfl

/-- Every continuous group homomorphism from the compact circle group `Circle` to the additive
Lie group `Multiplicative ℝ` is trivial. -/
theorem continuousMonoidHom_circle_multiplicative_eq_one
    (Φ : ContinuousMonoidHom Circle (Multiplicative ℝ)) (z : Circle) :
    Φ z = 1 := by
  let f : Circle → ℝ := fun w ↦ Multiplicative.toAdd (Φ w)
  have hf_pow (w : Circle) (n : ℕ) : f (w ^ n) = n * f w := by
    induction n with
    | zero => simp [f]
    | succ n ih =>
      rw [pow_succ, show f (w ^ n * w) = f (w ^ n) + f w from by simp [f], ih]; push_cast; ring
  have hf_cont : Continuous f := Φ.continuous
  obtain ⟨r, hr⟩ :=
    (Metric.isBounded_iff_subset_ball (0 : ℝ)).mp (isCompact_range hf_cont).isBounded
  have hzero : f z = 0 := by
    by_contra hne
    have hpos : 0 < |f z| := abs_pos.mpr hne
    obtain ⟨n, hn⟩ := exists_nat_gt (|r| / |f z|)
    have hmem : f (z ^ n) ∈ Metric.ball (0 : ℝ) r := hr (mem_range_self (z ^ n))
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, hf_pow, abs_mul, Nat.abs_cast] at hmem
    have hle : |r| < (n : ℝ) * |f z| := (div_lt_iff₀ hpos).mp hn
    linarith [le_abs_self r]
  exact Multiplicative.toAdd.injective (by simpa [f] using hzero)

/-- **Sharpness of simple connectivity in Lie's Second Theorem.** There exists a
nonzero Lie algebra homomorphism `Lie(Circle) →ₗ⁅ℝ⁆ Lie(Multiplicative ℝ)` that cannot be
integrated to any smooth Lie group homomorphism `Circle → Multiplicative ℝ`. -/
theorem exists_lieHom_circle_multiplicative_not_integrable :
    ∃ φ : LeftInvariantDerivation (𝓡 1) Circle →ₗ⁅ℝ⁆
        LeftInvariantDerivation 𝓘(ℝ, ℝ) (Multiplicative ℝ),
      φ ≠ 0 ∧ ∀ Φ : ContMDiffMonoidMorphism (𝓡 1) 𝓘(ℝ, ℝ) ∞ Circle (Multiplicative ℝ),
        lieMap Φ ≠ φ := by
  let _ : T2Space (Multiplicative ℝ) := inferInstanceAs (T2Space ℝ)
  let _ : IsLieAbelian (LeftInvariantDerivation (𝓡 1) Circle) :=
    isLieAbelian_of_isMulCommutative (I := 𝓡 1) (G := Circle)
  let _ : IsLieAbelian (LeftInvariantDerivation 𝓘(ℝ, ℝ) (Multiplicative ℝ)) :=
    isLieAbelian_of_isMulCommutative (I := 𝓘(ℝ, ℝ)) (G := Multiplicative ℝ)
  let eR : LeftInvariantDerivation 𝓘(ℝ, ℝ) (Multiplicative ℝ) ≃ₗ[ℝ] ℝ :=
    leftInvariantDerivationLinearIsometryEquivModelVectorSpace.toLinearEquiv
  let φ : LeftInvariantDerivation (𝓡 1) Circle →ₗ⁅ℝ⁆
      LeftInvariantDerivation 𝓘(ℝ, ℝ) (Multiplicative ℝ) :=
    { toLinearMap := eR.symm.toLinearMap.comp circleLieAlgebraEquiv.toLinearMap
      map_lie' := fun {X Y} ↦ by
        rw [trivial_lie_zero (x := X) (m := Y), trivial_lie_zero]
        exact map_zero (eR.symm.toLinearMap.comp circleLieAlgebraEquiv.toLinearMap) }
  have hφ_gen : eR (φ circleExpGenerator) = 1 := by
    change eR (eR.symm (circleLieAlgebraEquiv circleExpGenerator)) = 1
    rw [eR.apply_symm_apply, circleLieAlgebraEquiv_apply_generator]
  refine ⟨φ, fun h0 ↦ ?_, fun Φ hΦ ↦ ?_⟩
  · have h1 := congrArg (fun ψ ↦ eR (ψ circleExpGenerator)) h0; rw [hφ_gen] at h1; simp at h1
  · have htriv : ∀ z : Circle, Φ z = 1 :=
      continuousMonoidHom_circle_multiplicative_eq_one ⟨Φ.toMonoidHom, Φ.contMDiff_toFun.continuous⟩
    have hΦ0 : lieMap Φ = 0 := LieHom.ext fun X ↦ eR.injective <| by
      have hlm := leftInvariantDerivationLinearIsometryEquivModelVectorSpace_lieMap Φ X
      dsimp only at hlm
      rw [show (⇑Φ : Circle → Multiplicative ℝ) = fun _ ↦ 1 from funext htriv, mfderiv_const] at hlm
      change eR (lieMap Φ X) = eR 0; rw [map_zero]; exact hlm
    rw [hΦ0] at hΦ
    have h1 := congrArg (fun ψ ↦ eR (ψ circleExpGenerator)) hΦ.symm; rw [hφ_gen] at h1; simp at h1

end Witnesses

end LieCohomology
