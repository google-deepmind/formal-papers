/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.Sphere.Degree
public import PaperLib.Analysis.BrouwerDegree.Basic

import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Ulift
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
import Mathlib.Topology.Category.TopCat.ULift
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Basic
import TauCeti.AlgebraicTopology.Singular.ReducedRelative
import TauCeti.AlgebraicTopology.Singular.Sphere
import TauCeti.Topology.Homotopy.Punctured.StarConvex

/-!
# Sphere Mapping Degree and Radial Extension Formula for Brouwer Degree

This module connects the homological sphere mapping degree `ContinuousMap.sphereDegree` from
`PaperLib.AlgebraicTopology.Sphere.Degree` to the Euclidean Brouwer degree
`TauCeti.brouwerDegree` via the 1-homogeneous radial extension formula and the large-ball
asymptotic degree theorem. It establishes universe-lift invariance of `TopCat.Hom.sphereDegree`,
the radial extension identity
`brouwerDegree (fun x ↦ ‖x‖ • φ (‖x‖⁻¹ • x)) (ball 0 R) 0 =
(sphereMapOfMapsTo φ hcont hmap).sphereDegree` on any positive-finite-dimensional real normed
space `E`, and its uniform asymptotic perturbation theorem on large balls.

## Main declarations

* `BrouwerDegree.sphereMapOfMapsTo`: bundle a map `φ : E → E` that is continuous on and preserves
  `Metric.sphere (0 : E) 1` as `C(sphere (0 : E) 1, sphere (0 : E) 1)`.
* `BrouwerDegree.brouwerDegree_radial_eq_sphereDegree`: for `0 < R` and `0 < Module.finrank ℝ E`,
  the Brouwer degree of `fun x ↦ ‖x‖ • φ (‖x‖⁻¹ • x)` on `Metric.ball 0 R` at `0` equals
  `(sphereMapOfMapsTo φ hcont hmap).sphereDegree`.
* `BrouwerDegree.brouwerDegree_ball_eq_sphereDegree_of_norm_normalized_sub_lt` and
  `BrouwerDegree.brouwerDegree_largeBall_ne_zero_of_sphereDegree`: on large balls, a vector field
  whose radial normalization converges uniformly on `S^{d-1}` to `φ` inherits
  `brouwerDegree = (sphereMapOfMapsTo φ hcont hmap).sphereDegree ≠ 0`.

## References

* ALzaki Fadlallah, *Linear elliptic system with nonlinear boundary conditions without
  Landesman-Lazer conditions*, arXiv:1411.3184 (2014) (source licensed under CC BY 3.0).
-/

public section

noncomputable section

open AlgebraicTopology CategoryTheory CategoryTheory.Limits Filter Metric Module Set TauCeti
  TopologicalSpace Topology
open scoped Simplicial

namespace BrouwerDegree

section SphereHelpers

/-- Bundle an ambient map `φ : E → E` that is continuous on and maps `Metric.sphere (0 : E) 1` into
itself as a continuous self-map of `Metric.sphere (0 : E) 1`. -/
@[expose] def sphereMapOfMapsTo {E : Type*} [NormedAddCommGroup E]
    (φ : E → E) (hcont : ContinuousOn φ (sphere (0 : E) 1))
    (hmap : MapsTo φ (sphere (0 : E) 1) (sphere (0 : E) 1)) :
    C(sphere (0 : E) 1, sphere (0 : E) 1) :=
  ⟨fun x ↦ ⟨φ x.val, hmap x.property⟩,
    (hcont.comp_continuous continuous_subtypeVal fun x ↦ x.property).subtype_mk _⟩

@[simp]
theorem coe_sphereMapOfMapsTo_apply {E : Type*} [NormedAddCommGroup E]
    (φ : E → E) (hcont : ContinuousOn φ (sphere (0 : E) 1))
    (hmap : MapsTo φ (sphere (0 : E) 1) (sphere (0 : E) 1))
    (x : sphere (0 : E) 1) :
    (sphereMapOfMapsTo φ hcont hmap x : E) = φ x.val := rfl

private def sphereHomeomorphOfCLE {E : Type*} {F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E ≃L[ℝ] F) :
    sphere (0 : E) 1 ≃ₜ sphere (0 : F) 1 where
  toFun x := ⟨‖L x.val‖⁻¹ • L x.val, by
    have hx : x.val ≠ 0 := ne_zero_of_mem_unit_sphere x
    have hLx : L x.val ≠ 0 := L.map_ne_zero_iff.mpr hx
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hLx)]⟩
  invFun y := ⟨‖L.symm y.val‖⁻¹ • L.symm y.val, by
    have hy : y.val ≠ 0 := ne_zero_of_mem_unit_sphere y
    have hLy : L.symm y.val ≠ 0 := L.symm.map_ne_zero_iff.mpr hy
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hLy)]⟩
  left_inv x := by
    apply Subtype.ext
    dsimp only
    have hx : x.val ≠ 0 := ne_zero_of_mem_unit_sphere x
    have hLx : L x.val ≠ 0 := L.map_ne_zero_iff.mpr hx
    have hnorm : ‖x.val‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
    rw [map_smul, L.symm_apply_apply, norm_smul, norm_inv, norm_norm, hnorm, mul_one, inv_inv,
      smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hLx), one_smul]
  right_inv y := by
    apply Subtype.ext
    dsimp only
    have hy : y.val ≠ 0 := ne_zero_of_mem_unit_sphere y
    have hLy : L.symm y.val ≠ 0 := L.symm.map_ne_zero_iff.mpr hy
    have hnorm : ‖y.val‖ = 1 := mem_sphere_zero_iff_norm.mp y.property
    rw [map_smul, L.apply_symm_apply, norm_smul, norm_inv, norm_norm, hnorm, mul_one, inv_inv,
      smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hLy), one_smul]
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine Continuous.smul ?_ (L.continuous.comp continuous_subtypeVal)
    exact (L.continuous.comp continuous_subtypeVal).norm.inv₀ fun x ↦
      norm_ne_zero_iff.mpr (L.map_ne_zero_iff.mpr (ne_zero_of_mem_unit_sphere x))
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    refine Continuous.smul ?_ (L.symm.continuous.comp continuous_subtypeVal)
    exact (L.symm.continuous.comp continuous_subtypeVal).norm.inv₀ fun y ↦
      norm_ne_zero_iff.mpr (L.symm.map_ne_zero_iff.mpr (ne_zero_of_mem_unit_sphere y))

private def topCatSphereHom {n : ℕ} (ψ : C(TopCat.sphere.{0} n, TopCat.sphere.{0} n)) :
    TopCat.sphere.{0} n ⟶ TopCat.sphere.{0} n :=
  TopCat.ofHom (X := TopCat.sphere.{0} n) (Y := TopCat.sphere.{0} n) ψ

private def topCatSphereDegree {n : ℕ} (ψ : C(TopCat.sphere.{0} n, TopCat.sphere.{0} n)) : ℤ :=
  TopCat.Hom.sphereDegree (topCatSphereHom ψ)

end SphereHelpers

section ULiftSphereDegreeInvariance

universe w

private def sphereUliftEquiv (n : ℕ) :
    TopCat.uliftFunctor.{w, 0}.obj (TopCat.sphere.{0} n) ≃ₜ TopCat.sphere.{w} n :=
  (Homeomorph.ulift.trans Homeomorph.ulift).trans Homeomorph.ulift.symm

private def simplexUliftEquiv (X : TopCat.{0}) (k : ℕ) :
    (TopCat.toSSet.obj X) _⦋k⦌ ≃
      (TopCat.toSSet.obj (TopCat.uliftFunctor.{w, 0}.obj X)) _⦋k⦌ :=
  (TopCat.toSSetObjEquiv X (Opposite.op ⦋k⦌)).trans
    (((Homeomorph.refl _).continuousMapCongr Homeomorph.ulift.{w, 0}.symm).trans
      (TopCat.toSSetObjEquiv (TopCat.uliftFunctor.{w, 0}.obj X) (Opposite.op ⦋k⦌)).symm)

private lemma simplexUliftEquiv_δ (X : TopCat.{0}) {k : ℕ} (i : Fin (k + 2))
    (σ : (TopCat.toSSet.{0}.obj X) _⦋k + 1⦌) :
    simplexUliftEquiv.{w} X k ((TopCat.toSSet.{0}.obj X).δ i σ) =
      (TopCat.toSSet.{w}.obj (TopCat.uliftFunctor.{w, 0}.obj X)).δ i
        (simplexUliftEquiv.{w} X (k + 1) σ) := by
  apply (TopCat.toSSetObjEquiv (TopCat.uliftFunctor.{w, 0}.obj X) (Opposite.op ⦋k⦌)).injective
  ext1 z
  dsimp only [simplexUliftEquiv, Equiv.trans_apply]
  simp only [TopCat.toSSetObjEquiv_δ_apply]
  rfl

private lemma simplexUliftEquiv_naturality {X Y : TopCat.{0}} (f : X ⟶ Y) (k : ℕ)
    (σ : (TopCat.toSSet.{0}.obj X) _⦋k⦌) :
    simplexUliftEquiv.{w} Y k ((TopCat.toSSet.{0}.map f).app _ σ) =
      (TopCat.toSSet.{w}.map (TopCat.uliftFunctor.{w, 0}.map f)).app _
        (simplexUliftEquiv.{w} X k σ) := by
  apply (TopCat.toSSetObjEquiv (TopCat.uliftFunctor.{w, 0}.obj Y) (Opposite.op ⦋k⦌)).injective
  ext1 z
  rfl

private def uliftZModIso :
    (ModuleCat.uliftFunctor.{w, 0} ℤ).obj (ModuleCat.of ℤ (ULift.{0} ℤ)) ≅
      ModuleCat.of ℤ (ULift.{w} ℤ) :=
  LinearEquiv.toModuleIso
    { toFun := fun x ↦ ULift.up x.down.down
      invFun := fun y ↦ ULift.up (ULift.up y.down)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private def chainDegIso (X : TopCat.{0}) (k : ℕ) :
    ((TopCat.toSSet.{w}.obj (TopCat.uliftFunctor.{w, 0}.obj X)).chainComplex
        (ModuleCat.of ℤ (ULift.{w} ℤ))).X k ≅
      (ModuleCat.uliftFunctor.{w, 0} ℤ).obj
        (((TopCat.toSSet.{0}.obj X).chainComplex (ModuleCat.of ℤ (ULift.{0} ℤ))).X k) :=
  let L := ModuleCat.uliftFunctor.{w, 0} ℤ
  let R₀ := ModuleCat.of ℤ (ULift.{0} ℤ)
  let Rw := ModuleCat.of ℤ (ULift.{w} ℤ)
  let I₀ := (TopCat.toSSet.{0}.obj X) _⦋k⦌
  let Iw := (TopCat.toSSet.{w}.obj (TopCat.uliftFunctor.{w, 0}.obj X)) _⦋k⦌
  let isoW :=
    ((TopCat.toSSet.{w}.obj (TopCat.uliftFunctor.{w, 0}.obj X)).isColimitChainComplexXCofan
      Rw k).coconePointUniqueUpToIso (ModuleCat.finsuppCoconeIsColimit ℤ (ULift.{w} ℤ) Iw)
  let iso0 := ((TopCat.toSSet.{0}.obj X).isColimitChainComplexXCofan R₀ k).coconePointUniqueUpToIso
    (ModuleCat.finsuppCoconeIsColimit ℤ (ULift.{0} ℤ) I₀)
  let rLin : ULift.{w} ℤ ≃ₗ[ℤ] ULift.{0} ℤ :=
    { toFun := fun x ↦ ULift.up x.down
      invFun := fun y ↦ ULift.up y.down
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let midEquiv : (Iw →₀ ULift.{w} ℤ) ≃ₗ[ℤ] ULift.{w} (I₀ →₀ ULift.{0} ℤ) :=
    (Finsupp.domLCongr (simplexUliftEquiv.{w} X k).symm).trans
      ((Finsupp.mapRange.linearEquiv rLin).trans ULift.moduleEquiv.symm)
  isoW ≪≫ midEquiv.toModuleIso ≪≫ (L.mapIso iso0).symm

private lemma ιChainComplex_chainDegIso_hom (X : TopCat.{0}) (k : ℕ)
    (σ : (TopCat.toSSet.{0}.obj X) _⦋k⦌) :
    (TopCat.toSSet.{w}.obj (TopCat.uliftFunctor.{w, 0}.obj X)).ιChainComplex
        (simplexUliftEquiv.{w} X k σ) ≫ (chainDegIso.{w} X k).hom =
      uliftZModIso.{w}.inv ≫
        (ModuleCat.uliftFunctor.{w, 0} ℤ).map ((TopCat.toSSet.{0}.obj X).ιChainComplex σ) := by
  have hw := IsColimit.comp_coconePointUniqueUpToIso_hom
    ((TopCat.toSSet.{w}.obj (TopCat.uliftFunctor.{w, 0}.obj X)).isColimitChainComplexXCofan
      (ModuleCat.of ℤ (ULift.{w} ℤ)) k)
    (ModuleCat.finsuppCoconeIsColimit ℤ (ULift.{w} ℤ) _)
    ⟨simplexUliftEquiv.{w} X k σ⟩
  let R₀ := ModuleCat.of ℤ (ULift.{0} ℤ)
  let Rw := ModuleCat.of ℤ (ULift.{w} ℤ)
  let I₀ := (TopCat.toSSet.{0}.obj X) _⦋k⦌
  let Iw := (TopCat.toSSet.{w}.obj (TopCat.uliftFunctor.{w, 0}.obj X)) _⦋k⦌
  let isoW :=
    ((TopCat.toSSet.{w}.obj (TopCat.uliftFunctor.{w, 0}.obj X)).isColimitChainComplexXCofan
      Rw k).coconePointUniqueUpToIso (ModuleCat.finsuppCoconeIsColimit ℤ (ULift.{w} ℤ) Iw)
  let iso0 := ((TopCat.toSSet.{0}.obj X).isColimitChainComplexXCofan R₀ k).coconePointUniqueUpToIso
    (ModuleCat.finsuppCoconeIsColimit ℤ (ULift.{0} ℤ) I₀)
  let rLin : ULift.{w} ℤ ≃ₗ[ℤ] ULift.{0} ℤ :=
    { toFun := fun x ↦ ULift.up x.down
      invFun := fun y ↦ ULift.up y.down
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let midEquiv : (Iw →₀ ULift.{w} ℤ) ≃ₗ[ℤ] ULift.{w} (I₀ →₀ ULift.{0} ℤ) :=
    (Finsupp.domLCongr (simplexUliftEquiv.{w} X k).symm).trans
      ((Finsupp.mapRange.linearEquiv rLin).trans ULift.moduleEquiv.symm)
  have hw' : (TopCat.toSSet.{w}.obj (TopCat.uliftFunctor.{w, 0}.obj X)).ιChainComplex
        (simplexUliftEquiv.{w} X k σ) ≫ isoW.hom =
      (ModuleCat.finsuppCocone ℤ (ULift.{w} ℤ) Iw).ι.app ⟨simplexUliftEquiv.{w} X k σ⟩ := hw
  change (TopCat.toSSet.{w}.obj (TopCat.uliftFunctor.{w, 0}.obj X)).ιChainComplex
      (simplexUliftEquiv.{w} X k σ) ≫
    (isoW.hom ≫ midEquiv.toModuleIso.hom ≫
      ((ModuleCat.uliftFunctor.{w, 0} ℤ).mapIso iso0).symm.hom) = _
  erw [← Category.assoc, hw']
  ext z
  have h0 := IsColimit.comp_coconePointUniqueUpToIso_inv
    ((TopCat.toSSet.{0}.obj X).isColimitChainComplexXCofan R₀ k)
    (ModuleCat.finsuppCoconeIsColimit ℤ (ULift.{0} ℤ) I₀)
    ⟨σ⟩
  have hcomp := congrArg (fun f ↦ f (ULift.up z.down)) (congrArg ModuleCat.Hom.hom h0)
  dsimp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.finsuppCocone,
    Cofan.mk_ι_app, ModuleCat.hom_ofHom] at hcomp
  rw [Finsupp.lsingle_apply] at hcomp
  apply ULift.ext
  dsimp only [midEquiv, rLin, uliftZModIso, LinearEquiv.toModuleIso, Iso.symm_hom,
    ModuleCat.finsuppCocone, Cofan.mk_pt, Cofan.mk_ι_app]
  erw [ModuleCat.hom_comp, ModuleCat.hom_comp]
  simp only [LinearMap.comp_apply, ModuleCat.hom_ofHom, Finsupp.lsingle_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply, Finsupp.domLCongr_single,
    Equiv.symm_apply_apply, Finsupp.mapRange.linearEquiv_apply, Finsupp.mapRange_single,
    ULift.moduleEquiv_symm_apply, LinearEquiv.coe_mk]
  exact hcomp

private lemma ιChainComplex_chainDegIso_hom_tau (X : TopCat.{0}) (k : ℕ)
    (τ : (TopCat.toSSet.{w}.obj (TopCat.uliftFunctor.{w, 0}.obj X)) _⦋k⦌) :
    (TopCat.toSSet.{w}.obj (TopCat.uliftFunctor.{w, 0}.obj X)).ιChainComplex τ ≫
        (chainDegIso.{w} X k).hom =
      uliftZModIso.{w}.inv ≫
        (ModuleCat.uliftFunctor.{w, 0} ℤ).map
          ((TopCat.toSSet.{0}.obj X).ιChainComplex ((simplexUliftEquiv.{w} X k).symm τ)) := by
  have h := ιChainComplex_chainDegIso_hom.{w} X k ((simplexUliftEquiv.{w} X k).symm τ)
  rwa [Equiv.apply_symm_apply] at h

private def chainComplexUliftIso (X : TopCat.{0}) :
    (TopCat.toSSet.{w}.obj (TopCat.uliftFunctor.{w, 0}.obj X)).chainComplex
        (ModuleCat.of ℤ (ULift.{w} ℤ)) ≅
      ((ModuleCat.uliftFunctor.{w, 0} ℤ).mapHomologicalComplex (ComplexShape.down ℕ)).obj
        ((TopCat.toSSet.{0}.obj X).chainComplex (ModuleCat.of ℤ (ULift.{0} ℤ))) :=
  HomologicalComplex.Hom.isoOfComponents (fun k ↦ chainDegIso.{w} X k) fun k j hk ↦ by
    have hkj : j + 1 = k := by simp at hk; omega
    subst hkj
    refine SSet.chainComplex_hom_ext fun τ ↦ ?_
    dsimp only [Functor.mapHomologicalComplex_obj_d]
    rw [← Category.assoc, ιChainComplex_chainDegIso_hom_tau, Category.assoc,
      SSet.ιChainComplex_d_assoc]
    rw [← Functor.map_comp, SSet.ιChainComplex_d, Functor.map_sum, Preadditive.comp_sum,
      Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Preadditive.zsmul_comp, ιChainComplex_chainDegIso_hom_tau, Functor.map_zsmul,
      Preadditive.comp_zsmul]
    congr 4

private lemma chainComplexUliftIso_naturality {X Y : TopCat.{0}} (f : X ⟶ Y) :
    SSet.chainComplexMap (TopCat.toSSet.{w}.map (TopCat.uliftFunctor.{w, 0}.map f))
        (ModuleCat.of ℤ (ULift.{w} ℤ)) ≫ (chainComplexUliftIso.{w} Y).hom =
      (chainComplexUliftIso.{w} X).hom ≫
        ((ModuleCat.uliftFunctor.{w, 0} ℤ).mapHomologicalComplex (ComplexShape.down ℕ)).map
          (SSet.chainComplexMap (TopCat.toSSet.{0}.map f) (ModuleCat.of ℤ (ULift.{0} ℤ))) := by
  ext k : 1
  dsimp only [HomologicalComplex.comp_f, HomologicalComplex.Hom.isoOfComponents_hom_f,
    Functor.mapHomologicalComplex_map_f, chainComplexUliftIso]
  refine SSet.chainComplex_hom_ext (R := ModuleCat.of ℤ (ULift.{w} ℤ)) fun τ ↦ ?_
  rw [SSet.ι_chainComplexMap_f_assoc, ιChainComplex_chainDegIso_hom_tau,
    ← Category.assoc _ ((chainDegIso.{w} X k).hom), ιChainComplex_chainDegIso_hom_tau,
    Category.assoc, ← Functor.map_comp, SSet.ι_chainComplexMap_f]
  congr 3

private lemma singularHomologyMap_ulift_nat {X : TopCat.{0}} (f : X ⟶ X) (n : ℕ) :
    ∃ e : ((singularHomologyFunctor (ModuleCat.{w} ℤ) n).obj (ModuleCat.of ℤ (ULift.{w} ℤ))).obj
        (TopCat.uliftFunctor.{w, 0}.obj X) ≅
      (ModuleCat.uliftFunctor.{w, 0} ℤ).obj
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj X),
    ((singularHomologyFunctor (ModuleCat.{w} ℤ) n).obj (ModuleCat.of ℤ (ULift.{w} ℤ))).map
        (TopCat.uliftFunctor.{w, 0}.map f) ≫ e.hom =
      e.hom ≫ (ModuleCat.uliftFunctor.{w, 0} ℤ).map
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).map f) := by
  let L := ModuleCat.uliftFunctor.{w, 0} ℤ
  let Cw := (TopCat.toSSet.{w}.obj (TopCat.uliftFunctor.{w, 0}.obj X)).chainComplex
    (ModuleCat.of ℤ (ULift.{w} ℤ))
  let C0 := (TopCat.toSSet.{0}.obj X).chainComplex (ModuleCat.of ℤ (ULift.{0} ℤ))
  let eK := chainComplexUliftIso.{w} X
  let iso1 : Cw.homology n ≅
      ((L.mapHomologicalComplex (ComplexShape.down ℕ)).obj C0).homology n :=
    (HomologicalComplex.homologyFunctor (ModuleCat.{w} ℤ) (ComplexShape.down ℕ) n).mapIso eK
  let iso2 : ((L.mapHomologicalComplex (ComplexShape.down ℕ)).obj C0).homology n ≅
      L.obj (C0.homology n) :=
    (C0.sc n).mapHomologyIso L
  refine ⟨iso1 ≪≫ iso2, ?_⟩
  let φw := SSet.chainComplexMap (TopCat.toSSet.{w}.map (TopCat.uliftFunctor.{w, 0}.map f))
    (ModuleCat.of ℤ (ULift.{w} ℤ))
  let φ0 := SSet.chainComplexMap (TopCat.toSSet.{0}.map f) (ModuleCat.of ℤ (ULift.{0} ℤ))
  have h1 : HomologicalComplex.homologyMap φw n ≫ iso1.hom =
      iso1.hom ≫ HomologicalComplex.homologyMap
        ((L.mapHomologicalComplex (ComplexShape.down ℕ)).map φ0) n := by
    change HomologicalComplex.homologyMap φw n ≫ HomologicalComplex.homologyMap eK.hom n =
      HomologicalComplex.homologyMap eK.hom n ≫
        HomologicalComplex.homologyMap ((L.mapHomologicalComplex _).map φ0) n
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
      chainComplexUliftIso_naturality.{w} f]
  have h2 : HomologicalComplex.homologyMap
      ((L.mapHomologicalComplex (ComplexShape.down ℕ)).map φ0) n ≫ iso2.hom =
      iso2.hom ≫ L.map (HomologicalComplex.homologyMap φ0 n) :=
    ShortComplex.mapHomologyIso_hom_naturality
      ((HomologicalComplex.shortComplexFunctor _ _ n).map φ0) L
  change HomologicalComplex.homologyMap φw n ≫ (iso1.hom ≫ iso2.hom) =
    (iso1.hom ≫ iso2.hom) ≫ L.map (HomologicalComplex.homologyMap φ0 n)
  rw [← Category.assoc, h1, Category.assoc, h2, Category.assoc]

private lemma topCatSphereDegree_zero_ulift
    (ψ : C(TopCat.sphere.{0} 0, TopCat.sphere.{0} 0)) :
    TopCat.Hom.sphereDegree ((TopCat.isoOfHomeo (sphereUliftEquiv.{w} 0)).inv ≫
      TopCat.uliftFunctor.{w, 0}.map (topCatSphereHom ψ) ≫
      (TopCat.isoOfHomeo (sphereUliftEquiv.{w} 0)).hom) =
      topCatSphereDegree ψ := by
  classical
  let R₀ := ModuleCat.of ℤ (ULift.{0} ℤ)
  let Rw := ModuleCat.of ℤ (ULift.{w} ℤ)
  let F₀ := EuclideanSpace ℝ (ULift.{0} (Fin 1))
  let Fw := EuclideanSpace ℝ (ULift.{w} (Fin 1))
  have hF₀ : finrank ℝ F₀ = 1 := TauCeti.finrank_euclideanSpace_ulift_fin.{0} 1
  have hFw : finrank ℝ Fw = 1 := TauCeti.finrank_euclideanSpace_ulift_fin.{w} 1
  let d₀ := diskBoundaryHomeomorph.{0} 1
  let dw := diskBoundaryHomeomorph.{w} 1
  let e_U := sphereUliftEquiv.{w} 0
  let ψw : TopCat.sphere.{w} 0 ⟶ TopCat.sphere.{w} 0 :=
    (TopCat.isoOfHomeo e_U).inv ≫ TopCat.uliftFunctor.{w, 0}.map (topCatSphereHom ψ) ≫
      (TopCat.isoOfHomeo e_U).hom
  let pF₀ : sphere (0 : F₀) 1 := ⟨EuclideanSpace.single (ULift.up 0) 1, by
    rw [mem_sphere_zero_iff_norm, PiLp.norm_single]
    norm_num⟩
  let pFw : sphere (0 : Fw) 1 := ⟨EuclideanSpace.single (ULift.up 0) 1, by
    rw [mem_sphere_zero_iff_norm, PiLp.norm_single]
    norm_num⟩
  let p₀ : TopCat.sphere.{0} 0 := d₀.symm pF₀
  let q₀ : TopCat.sphere.{0} 0 := d₀.symm (-pF₀)
  let pw : TopCat.sphere.{w} 0 := dw.symm pFw
  let qw : TopCat.sphere.{w} 0 := dw.symm (-pFw)
  let up₀ (u : TopCat.sphere.{0} 0) :
      TopCat.uliftFunctor.{w, 0}.obj (TopCat.sphere.{0} 0) :=
    ULift.up u
  have he_p : e_U (up₀ p₀) = pw := by
    apply ULift.ext; apply Subtype.ext; ext i; fin_cases i
    change ((d₀.symm pF₀).down : EuclideanSpace ℝ (Fin 1)) 0 =
      ((dw.symm pFw).down : EuclideanSpace ℝ (Fin 1)) 0
    exact (diskBoundaryHomeomorph_symm_apply_down_apply pF₀ 0).trans
      (diskBoundaryHomeomorph_symm_apply_down_apply pFw 0).symm
  have he_neg : e_U (up₀ q₀) = qw := by
    apply ULift.ext; apply Subtype.ext; ext i; fin_cases i
    change ((d₀.symm (-pF₀)).down : EuclideanSpace ℝ (Fin 1)) 0 =
      ((dw.symm (-pFw)).down : EuclideanSpace ℝ (Fin 1)) 0
    exact (diskBoundaryHomeomorph_symm_apply_down_apply (-pF₀) 0).trans
      (diskBoundaryHomeomorph_symm_apply_down_apply (-pFw) 0).symm
  have he_p' : e_U.symm pw = up₀ p₀ := e_U.symm_apply_eq.mpr he_p.symm
  have he_neg' : e_U.symm qw = up₀ q₀ := e_U.symm_apply_eq.mpr he_neg.symm
  have hψw_p : ψw pw = e_U (up₀ (topCatSphereHom ψ p₀)) := by
    change e_U (up₀ (topCatSphereHom ψ (e_U.symm pw).down)) =
      e_U (up₀ (topCatSphereHom ψ p₀))
    rw [he_p']
  have hψw_neg : ψw qw = e_U (up₀ (topCatSphereHom ψ q₀)) := by
    change e_U (up₀ (topCatSphereHom ψ (e_U.symm qw).down)) =
      e_U (up₀ (topCatSphereHom ψ q₀))
    rw [he_neg']
  let coord₀ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj R₀).obj
      (TopCat.sphere.{0} 0) ⟶ R₀ :=
    (TopCat.singularHomology₀Iso (TopCat.sphere.{0} 0) R₀).hom ≫
      Sigma.desc fun z ↦ if z = ZerothHomotopy.mk p₀ then 𝟙 R₀ else 0
  let coordw : ((singularHomologyFunctor (ModuleCat.{w} ℤ) 0).obj Rw).obj
      (TopCat.sphere.{w} 0) ⟶ Rw :=
    (TopCat.singularHomology₀Iso (TopCat.sphere.{w} 0) Rw).hom ≫
      Sigma.desc fun z ↦ if z = ZerothHomotopy.mk pw then 𝟙 Rw else 0
  have hcoord₀ (u : TopCat.sphere.{0} 0) :
      singularHomology₀Section R₀ u ≫ coord₀ =
        if ZerothHomotopy.mk u = ZerothHomotopy.mk p₀ then 𝟙 R₀ else 0 := by
    dsimp only [coord₀]
    rw [singularHomology₀Section_singularHomology₀Iso_hom_assoc, Sigma.ι_comp_desc]
  have hcoordw (u : TopCat.sphere.{w} 0) :
      singularHomology₀Section Rw u ≫ coordw =
        if ZerothHomotopy.mk u = ZerothHomotopy.mk pw then 𝟙 Rw else 0 := by
    dsimp only [coordw]
    rw [singularHomology₀Section_singularHomology₀Iso_hom_assoc, Sigma.ι_comp_desc]
  have hdisc0 : DiscreteTopology (TopCat.sphere.{0} 0) :=
    have := TauCeti.discreteTopology_sphere_of_finrank_eq_one hF₀
    d₀.symm.discreteTopology
  have hdiscw : DiscreteTopology (TopCat.sphere.{w} 0) :=
    have := TauCeti.discreteTopology_sphere_of_finrank_eq_one hFw
    dw.symm.discreteTopology
  have hmk_eq_iff {u v : TopCat.sphere.{0} 0} :
      ZerothHomotopy.mk u = ZerothHomotopy.mk v ↔ u = v :=
    ⟨fun h ↦ ZerothHomotopy.mk_injective_of_totallyDisconnectedSpace h, fun h ↦ h ▸ rfl⟩
  have hmk_eq_iff_w {u v : TopCat.sphere.{w} 0} :
      ZerothHomotopy.mk u = ZerothHomotopy.mk v ↔ u = v :=
    ⟨fun h ↦ ZerothHomotopy.mk_injective_of_totallyDisconnectedSpace h, fun h ↦ h ▸ rfl⟩
  have hp₀_ne : q₀ ≠ p₀ := fun h ↦ by
    have h' := congrArg d₀ h
    change d₀ (d₀.symm (-pF₀)) = d₀ (d₀.symm pF₀) at h'
    rw [d₀.apply_symm_apply, d₀.apply_symm_apply] at h'
    exact ne_neg_of_mem_unit_sphere ℝ pF₀ h'.symm
  have hpw_ne : qw ≠ pw := fun h ↦ by
    have h' := congrArg dw h
    change dw (dw.symm (-pFw)) = dw (dw.symm pFw) at h'
    rw [dw.apply_symm_apply, dw.apply_symm_apply] at h'
    exact ne_neg_of_mem_unit_sphere ℝ pFw h'.symm
  have heval0 : -topCatSphereDegree ψ =
      (if topCatSphereHom ψ q₀ = p₀ then (1 : ℤ) else 0) -
        (if topCatSphereHom ψ p₀ = p₀ then 1 else 0) := by
    let gen0 := reducedSingularHomologySphereZeroIso R₀ hF₀ pF₀
    let i₀ : TopCat.sphere.{0} 0 ≅ TopCat.of (sphere (0 : F₀) 1) := TopCat.isoOfHomeo d₀
    let iso0 : (reducedSingularHomologyFunctor R₀ 0).obj (TopCat.sphere.{0} 0) ≅ R₀ :=
      (reducedSingularHomologyFunctor R₀ 0).mapIso i₀ ≪≫ gen0
    have hlhs_iso : iso0.inv ≫ (reducedSingularHomologyι R₀ 0).app (TopCat.sphere.{0} 0) =
        singularHomology₀Section R₀ (X := TopCat.sphere.{0} 0) q₀ -
          singularHomology₀Section R₀ (X := TopCat.sphere.{0} 0) p₀ := by
      dsimp only [iso0, Iso.trans_inv, Functor.mapIso_inv]
      rw [Category.assoc, (reducedSingularHomologyι R₀ 0).naturality, ← Category.assoc,
        reducedSingularHomologySphereZeroIso_inv_ι, Preadditive.sub_comp,
        singularHomology₀Section_naturality, singularHomology₀Section_naturality]
      rfl
    have hact := TopCat.Hom.reducedSingularHomologyFunctor_map_eq_sphereDegree_smul
      (topCatSphereHom ψ) (n := 0)
    have hcomp := congrArg (fun f ↦
      (((iso0.inv ≫ (f ≫ (reducedSingularHomologyι R₀ 0).app (TopCat.sphere.{0} 0)) ≫
        coord₀).hom (ULift.up (1 : ℤ))).down)) hact
    have hlhs : ((iso0.inv ≫
        ((reducedSingularHomologyFunctor R₀ 0).map (topCatSphereHom ψ) ≫
          (reducedSingularHomologyι R₀ 0).app (TopCat.sphere.{0} 0)) ≫ coord₀).hom
        (ULift.up (1 : ℤ))).down =
        (if topCatSphereHom ψ q₀ = p₀ then (1 : ℤ) else 0) -
          (if topCatSphereHom ψ p₀ = p₀ then 1 else 0) := by
      rw [(reducedSingularHomologyι R₀ 0).naturality, Category.assoc,
        ← Category.assoc iso0.inv ((reducedSingularHomologyι R₀ 0).app _), hlhs_iso,
        Preadditive.sub_comp,
        ← Category.assoc, singularHomology₀Section_naturality, hcoord₀,
        ← Category.assoc, singularHomology₀Section_naturality, hcoord₀,
        hmk_eq_iff, hmk_eq_iff]
      split_ifs <;> rfl
    have hrhs : ((iso0.inv ≫ ((topCatSphereDegree ψ • 𝟙 _) ≫
        (reducedSingularHomologyι R₀ 0).app (TopCat.sphere.{0} 0)) ≫ coord₀).hom
        (ULift.up (1 : ℤ))).down = -topCatSphereDegree ψ := by
      rw [Preadditive.zsmul_comp, Category.id_comp, Preadditive.zsmul_comp, Preadditive.comp_zsmul,
        ← Category.assoc iso0.inv ((reducedSingularHomologyι R₀ 0).app _), hlhs_iso,
        Preadditive.sub_comp, hcoord₀, hcoord₀, hmk_eq_iff, hmk_eq_iff,
        ite_eq_right hp₀_ne, ite_eq_left rfl, zero_sub]
      simp only [ModuleCat.hom_zsmul, ModuleCat.hom_neg, ModuleCat.hom_id,
        LinearMap.smul_apply, LinearMap.neg_apply, LinearMap.id_apply]
      change topCatSphereDegree ψ * (-1) = -topCatSphereDegree ψ
      ring
    exact (hrhs.symm.trans hcomp.symm).trans hlhs
  have hevalw : -TopCat.Hom.sphereDegree ψw =
      (if ψw qw = pw then (1 : ℤ) else 0) -
        (if ψw pw = pw then 1 else 0) := by
    let genw := reducedSingularHomologySphereZeroIso Rw hFw pFw
    let iw : TopCat.sphere.{w} 0 ≅ TopCat.of (sphere (0 : Fw) 1) := TopCat.isoOfHomeo dw
    let isow : (reducedSingularHomologyFunctor Rw 0).obj (TopCat.sphere.{w} 0) ≅ Rw :=
      (reducedSingularHomologyFunctor Rw 0).mapIso iw ≪≫ genw
    have hlhs_iso : isow.inv ≫ (reducedSingularHomologyι Rw 0).app (TopCat.sphere.{w} 0) =
        singularHomology₀Section Rw (X := TopCat.sphere.{w} 0) qw -
          singularHomology₀Section Rw (X := TopCat.sphere.{w} 0) pw := by
      dsimp only [isow, Iso.trans_inv, Functor.mapIso_inv]
      rw [Category.assoc, (reducedSingularHomologyι Rw 0).naturality, ← Category.assoc,
        reducedSingularHomologySphereZeroIso_inv_ι, Preadditive.sub_comp,
        singularHomology₀Section_naturality, singularHomology₀Section_naturality]
      rfl
    have hact := TopCat.Hom.reducedSingularHomologyFunctor_map_eq_sphereDegree_smul ψw (n := 0)
    have hcomp := congrArg (fun f ↦
      (((isow.inv ≫ (f ≫ (reducedSingularHomologyι Rw 0).app (TopCat.sphere.{w} 0)) ≫
        coordw).hom (ULift.up (1 : ℤ))).down)) hact
    have hlhs : ((isow.inv ≫
        ((reducedSingularHomologyFunctor Rw 0).map ψw ≫
          (reducedSingularHomologyι Rw 0).app (TopCat.sphere.{w} 0)) ≫ coordw).hom
        (ULift.up (1 : ℤ))).down =
        (if ψw qw = pw then (1 : ℤ) else 0) - (if ψw pw = pw then 1 else 0) := by
      rw [(reducedSingularHomologyι Rw 0).naturality, Category.assoc,
        ← Category.assoc isow.inv ((reducedSingularHomologyι Rw 0).app _), hlhs_iso,
        Preadditive.sub_comp,
        ← Category.assoc, singularHomology₀Section_naturality, hcoordw,
        ← Category.assoc, singularHomology₀Section_naturality, hcoordw,
        hmk_eq_iff_w, hmk_eq_iff_w]
      split_ifs <;> rfl
    have hrhs : ((isow.inv ≫ ((TopCat.Hom.sphereDegree ψw • 𝟙 _) ≫
        (reducedSingularHomologyι Rw 0).app (TopCat.sphere.{w} 0)) ≫ coordw).hom
        (ULift.up (1 : ℤ))).down = -TopCat.Hom.sphereDegree ψw := by
      rw [Preadditive.zsmul_comp, Category.id_comp, Preadditive.zsmul_comp, Preadditive.comp_zsmul,
        ← Category.assoc isow.inv ((reducedSingularHomologyι Rw 0).app _), hlhs_iso,
        Preadditive.sub_comp, hcoordw, hcoordw, hmk_eq_iff_w, hmk_eq_iff_w,
        ite_eq_right hpw_ne, ite_eq_left rfl, zero_sub]
      simp only [ModuleCat.hom_zsmul, ModuleCat.hom_neg, ModuleCat.hom_id,
        LinearMap.smul_apply, LinearMap.neg_apply, LinearMap.id_apply]
      change TopCat.Hom.sphereDegree ψw * (-1) = -TopCat.Hom.sphereDegree ψw
      ring
    exact (hrhs.symm.trans hcomp.symm).trans hlhs
  have he_u_inj {u v : TopCat.sphere.{0} 0} : e_U (up₀ u) = e_U (up₀ v) ↔ u = v :=
    ⟨fun h ↦ ULift.up.inj (e_U.injective h), fun h ↦ h ▸ rfl⟩
  have h1 : (ψw qw = pw) ↔ (topCatSphereHom ψ q₀ = p₀) := by
    rw [hψw_neg, ← he_p]
    exact he_u_inj
  have h2 : (ψw pw = pw) ↔ (topCatSphereHom ψ p₀ = p₀) := by
    rw [hψw_p, ← he_p]
    exact he_u_inj
  have hdiff : -TopCat.Hom.sphereDegree ψw = -topCatSphereDegree ψ := by
    rw [hevalw, heval0]
    simp only [h1, h2]
  change TopCat.Hom.sphereDegree ψw = topCatSphereDegree ψ
  omega

private lemma topCatSphereDegree_succ_ulift (m : ℕ)
    (ψ : C(TopCat.sphere.{0} (m + 1), TopCat.sphere.{0} (m + 1))) :
    TopCat.Hom.sphereDegree ((TopCat.isoOfHomeo (sphereUliftEquiv.{w} (m + 1))).inv ≫
      TopCat.uliftFunctor.{w, 0}.map (topCatSphereHom ψ) ≫
      (TopCat.isoOfHomeo (sphereUliftEquiv.{w} (m + 1))).hom) =
      topCatSphereDegree ψ := by
  let R₀ := ModuleCat.of ℤ (ULift.{0} ℤ)
  let Rw := ModuleCat.of ℤ (ULift.{w} ℤ)
  let L := ModuleCat.uliftFunctor.{w, 0} ℤ
  let d : ℤ := topCatSphereDegree ψ
  let e_U := sphereUliftEquiv.{w} (m + 1)
  let ψw : TopCat.sphere.{w} (m + 1) ⟶ TopCat.sphere.{w} (m + 1) :=
    (TopCat.isoOfHomeo e_U).inv ≫ TopCat.uliftFunctor.{w, 0}.map (topCatSphereHom ψ) ≫
      (TopCat.isoOfHomeo e_U).hom
  have hred₀ : (reducedSingularHomologyFunctor R₀ (m + 1)).map (topCatSphereHom ψ) = d • 𝟙 _ :=
    TopCat.Hom.reducedSingularHomologyFunctor_map_eq_sphereDegree_smul (topCatSphereHom ψ)
  let sIso := (reducedSingularHomologySuccIso R₀ m).app (TopCat.sphere.{0} (m + 1))
  have hsing₀ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) (m + 1)).obj R₀).map
      (topCatSphereHom ψ) = d • 𝟙 _ := by
    have hnat := (reducedSingularHomologySuccIso R₀ m).hom.naturality (topCatSphereHom ψ)
    rw [hred₀, Preadditive.zsmul_comp, Category.id_comp] at hnat
    rw [← cancel_epi sIso.hom]
    exact hnat.symm.trans (by rw [Iso.app_hom, Preadditive.comp_zsmul, Category.comp_id])
  obtain ⟨e, he⟩ := singularHomologyMap_ulift_nat.{w} (topCatSphereHom ψ) (m + 1)
  have hL : L.map (d • (𝟙 (((singularHomologyFunctor (ModuleCat.{0} ℤ) (m + 1)).obj R₀).obj
      (TopCat.sphere.{0} (m + 1))))) = d • 𝟙 _ := by
    rw [Functor.map_zsmul, CategoryTheory.Functor.map_id]
  have hsing_ulift : ((singularHomologyFunctor (ModuleCat.{w} ℤ) (m + 1)).obj Rw).map
      (TopCat.uliftFunctor.{w, 0}.map (topCatSphereHom ψ)) = d • 𝟙 _ := by
    rw [hsing₀, hL, Preadditive.comp_zsmul, Category.comp_id] at he
    rw [← cancel_mono e.hom, he, Preadditive.zsmul_comp, Category.id_comp]
  have hsingw : ((singularHomologyFunctor (ModuleCat.{w} ℤ) (m + 1)).obj Rw).map ψw = d • 𝟙 _ := by
    dsimp only [ψw]
    rw [Functor.map_comp, Functor.map_comp, hsing_ulift, Preadditive.zsmul_comp, Category.id_comp,
      Preadditive.comp_zsmul, ← Functor.map_comp, (TopCat.isoOfHomeo e_U).inv_hom_id,
      CategoryTheory.Functor.map_id]
  let sIsoW := (reducedSingularHomologySuccIso Rw m).app (TopCat.sphere.{w} (m + 1))
  have hredw : (reducedSingularHomologyFunctor Rw (m + 1)).map ψw = d • 𝟙 _ := by
    have hnat := (reducedSingularHomologySuccIso Rw m).hom.naturality ψw
    rw [hsingw, Preadditive.comp_zsmul, Category.comp_id] at hnat
    rw [← cancel_mono sIsoW.hom]
    exact hnat.trans (by rw [Iso.app_hom, Preadditive.zsmul_comp, Category.id_comp])
  exact (TopCat.Hom.sphereDegree_eq_iff ψw).mpr hredw

private lemma topCatSphereDegree_ulift (n : ℕ)
    (ψ : C(TopCat.sphere.{0} n, TopCat.sphere.{0} n)) :
    TopCat.Hom.sphereDegree ((TopCat.isoOfHomeo (sphereUliftEquiv.{w} n)).inv ≫
      TopCat.uliftFunctor.{w, 0}.map (topCatSphereHom ψ) ≫
      (TopCat.isoOfHomeo (sphereUliftEquiv.{w} n)).hom) =
      topCatSphereDegree ψ := by
  cases n with
  | zero => exact topCatSphereDegree_zero_ulift ψ
  | succ m => exact topCatSphereDegree_succ_ulift m ψ

private theorem sphereDegree_conj_homeomorph_univ {E : Type w} {F : Type 0}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [Nontrivial F]
    (h : sphere (0 : E) 1 ≃ₜ sphere (0 : F) 1)
    (φ : C(sphere (0 : E) 1, sphere (0 : E) 1)) :
    (ContinuousMap.comp ⟨h, h.continuous⟩
      (φ.comp ⟨h.symm, h.symm.continuous⟩)).sphereDegree = φ.sphereDegree := by
  have hEF : finrank ℝ E = finrank ℝ F := h.finrank_eq_of_sphere
  set n := finrank ℝ E - 1
  have hEn : finrank ℝ E = n + 1 := (Nat.sub_add_cancel (finrank_pos (R := ℝ) (M := E))).symm
  have hEw : finrank ℝ (EuclideanSpace ℝ (ULift.{w} (Fin (n + 1)))) = n + 1 :=
    TauCeti.finrank_euclideanSpace_ulift_fin.{w} (n + 1)
  have : Nontrivial (EuclideanSpace ℝ (ULift.{w} (Fin (n + 1)))) :=
    Module.nontrivial_of_finrank_eq_succ hEw
  let hEw_sph : sphere (0 : E) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (ULift.{w} (Fin (n + 1)))) 1 :=
    TauCeti.sphereHomeomorphOfFinrankEq (hEn.trans hEw.symm)
  let dw := diskBoundaryHomeomorph.{w} (n + 1)
  let e₀ : sphere (0 : E) 1 ≃ₜ TopCat.sphere.{w} n := hEw_sph.trans dw.symm
  let e₁ : TopCat.sphere.{0} n ≃ₜ TopCat.sphere.{w} n :=
    Homeomorph.ulift.trans Homeomorph.ulift.symm
  let k : TopCat.sphere.{0} n ≃ₜ sphere (0 : E) 1 := e₁.trans e₀.symm
  let ψ₀ : C(TopCat.sphere.{0} n, TopCat.sphere.{0} n) :=
    ContinuousMap.comp ⟨k.symm, k.symm.continuous⟩
      (φ.comp ⟨k, k.continuous⟩)
  let e_U := sphereUliftEquiv.{w} n
  let ψw : TopCat.sphere.{w} n ⟶ TopCat.sphere.{w} n :=
    (TopCat.isoOfHomeo e_U).inv ≫ TopCat.uliftFunctor.{w, 0}.map (topCatSphereHom ψ₀) ≫
      (TopCat.isoOfHomeo e_U).hom
  have hdeg_ulift : TopCat.Hom.sphereDegree ψw = topCatSphereDegree ψ₀ :=
    topCatSphereDegree_ulift n ψ₀
  let φEw : TopCat.sphere.{w} n ⟶ TopCat.sphere.{w} n :=
    TopCat.ofHom (ContinuousMap.comp ⟨e₀, e₀.continuous⟩ (φ.comp ⟨e₀.symm, e₀.symm.continuous⟩))
  have hψw_eq : ψw = φEw := by
    ext z
    apply ULift.ext
    change (e_U (ULift.up (ψ₀ (e_U.symm z).down))).down = (e₀ (φ (e₀.symm z))).down
    have hke : k (e_U.symm z).down = e₀.symm z := by
      apply Subtype.ext
      have hu : e₁ (e_U.symm z).down = z := by apply ULift.ext; rfl
      change (e₀.symm (e₁ (e_U.symm z).down) : E) = (e₀.symm z : E)
      rw [hu]
    have hksym (w' : sphere (0 : E) 1) : e_U (ULift.up (k.symm w')) = e₀ w' := by
      apply ULift.ext
      have hkk : e₁ (e₁.symm (e₀ w')) = e₀ w' := e₁.apply_symm_apply _
      exact congrArg ULift.down hkk
    change (e_U (ULift.up (k.symm (φ (k (e_U.symm z).down))))).down = (e₀ (φ (e₀.symm z))).down
    rw [hksym, hke]
  have hdeg_w : TopCat.Hom.sphereDegree ψw = φ.sphereDegree := by
    rw [hψw_eq, TopCat.Hom.sphereDegree_eq_sphereDegree_conj_diskBoundaryHomeomorph φEw]
    have hsimp : ContinuousMap.comp ⟨dw, dw.continuous⟩
        (φEw.hom.comp ⟨dw.symm, dw.symm.continuous⟩) =
        ContinuousMap.comp ⟨hEw_sph, hEw_sph.continuous⟩
          (φ.comp ⟨hEw_sph.symm, hEw_sph.symm.continuous⟩) := by
      ext1 y
      apply Subtype.ext
      dsimp only [φEw, TopCat.hom_ofHom, ContinuousMap.comp_apply, ContinuousMap.coe_mk, e₀,
        Homeomorph.trans_apply, Homeomorph.symm_trans_apply]
      change (dw (dw.symm (hEw_sph (φ (hEw_sph.symm (dw (dw.symm y))))))).val = _
      simp only [Homeomorph.apply_symm_apply]
    rw [hsimp]
    exact φ.sphereDegree_conj_homeomorph hEw_sph
  let hkF : TopCat.sphere.{0} n ≃ₜ sphere (0 : F) 1 := k.trans h
  let d0 := diskBoundaryHomeomorph.{0} (n + 1)
  have hdeg_0 : topCatSphereDegree ψ₀ =
      (ContinuousMap.comp ⟨h, h.continuous⟩
        (φ.comp ⟨h.symm, h.symm.continuous⟩)).sphereDegree := by
    dsimp only [topCatSphereDegree]
    rw [TopCat.Hom.sphereDegree_eq_sphereDegree_conj_diskBoundaryHomeomorph]
    let e0F : sphere (0 : EuclideanSpace ℝ (ULift.{0} (Fin (n + 1)))) 1 ≃ₜ sphere (0 : F) 1 :=
      d0.symm.trans hkF
    have hconj0 : ContinuousMap.comp ⟨d0, d0.continuous⟩
        ((topCatSphereHom ψ₀).hom.comp ⟨d0.symm, d0.symm.continuous⟩) =
        ContinuousMap.comp ⟨e0F.symm, e0F.symm.continuous⟩
          ((ContinuousMap.comp ⟨h, h.continuous⟩
            (φ.comp ⟨h.symm, h.symm.continuous⟩)).comp ⟨e0F, e0F.continuous⟩) := by
      ext1 y
      apply Subtype.ext
      dsimp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, topCatSphereHom, ψ₀, e0F, hkF,
        TopCat.hom_ofHom]
      change (d0 (k.symm (φ (k (d0.symm y))))).val =
        (d0 (k.symm (h.symm (h (φ (h.symm (h (k (d0.symm y))))))))).val
      simp only [Homeomorph.symm_apply_apply]
    have hFn : finrank ℝ (EuclideanSpace ℝ (ULift.{0} (Fin (n + 1)))) = n + 1 :=
      TauCeti.finrank_euclideanSpace_ulift_fin.{0} (n + 1)
    have : Nontrivial (EuclideanSpace ℝ (ULift.{0} (Fin (n + 1)))) :=
      Module.nontrivial_of_finrank_eq_succ hFn
    rw [hconj0]
    exact ContinuousMap.sphereDegree_conj_homeomorph _ e0F.symm
  exact hdeg_0.symm.trans (hdeg_ulift.symm.trans hdeg_w)

end ULiftSphereDegreeInvariance

section RadialAndLargeBall

private lemma continuous_radialCone {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → E} (hcont : ContinuousOn φ (sphere (0 : E) 1))
    (hmap : MapsTo φ (sphere (0 : E) 1) (sphere (0 : E) 1)) :
    Continuous (fun x : E ↦ ‖x‖ • φ (‖x‖⁻¹ • x)) := by
  have hnorm_id : ∀ x : E, ‖‖x‖ • φ (‖x‖⁻¹ • x)‖ = ‖x‖ := fun x ↦ by
    by_cases hx : x = 0
    · simp [hx]
    · have hS : ‖x‖⁻¹ • x ∈ sphere (0 : E) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
      have hφ1 : ‖φ (‖x‖⁻¹ • x)‖ = 1 := mem_sphere_zero_iff_norm.mp (hmap hS)
      rw [norm_smul, norm_norm, hφ1, mul_one]
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    rw [ContinuousAt, norm_zero, zero_smul, tendsto_iff_norm_sub_tendsto_zero]
    simpa only [sub_zero, hnorm_id, norm_zero] using
      (continuous_norm.continuousAt (x := (0 : E))).tendsto
  · have hnorm_ne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    have hunit_cont : ContinuousAt (fun y : E ↦ ‖y‖⁻¹ • y) x :=
      ((continuous_norm.continuousAt (x := x)).inv₀ hnorm_ne).smul continuousAt_id
    have hmem : ∀ᶠ y in 𝓝 x, ‖y‖⁻¹ • y ∈ sphere (0 : E) 1 := by
      filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hx] with y hy
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]
    have hφ_at : ContinuousAt (fun y : E ↦ φ (‖y‖⁻¹ • y)) x := by
      rw [ContinuousAt]
      have hS_x : ‖x‖⁻¹ • x ∈ sphere (0 : E) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnorm_ne]
      have ht := (hcont (‖x‖⁻¹ • x) hS_x).tendsto
      exact ht.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hunit_cont.tendsto hmem)
    exact (continuous_norm.continuousAt (x := x)).smul hφ_at

private lemma brouwerDegree_radial_eq_sphereDegree_fin_zero
    (φ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
    (hcont : ContinuousOn φ (sphere (0 : EuclideanSpace ℝ (Fin 1)) 1))
    (hmap : MapsTo φ (sphere (0 : EuclideanSpace ℝ (Fin 1)) 1)
      (sphere (0 : EuclideanSpace ℝ (Fin 1)) 1)) :
    brouwerDegree (fun x ↦ ‖x‖ • φ (‖x‖⁻¹ • x)) (ball 0 1) 0 =
      (sphereMapOfMapsTo φ hcont hmap).sphereDegree := by
  let E := EuclideanSpace ℝ (Fin 1)
  have hdim : finrank ℝ E = 1 := finrank_euclideanSpace_fin
  let e₀ : E := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by
    dsimp only [e₀]
    rw [PiLp.norm_single]
    norm_num
  let e₀S : sphere (0 : E) 1 := ⟨e₀, by rw [mem_sphere_zero_iff_norm]; exact he₀_norm⟩
  have hpair : ∀ z : sphere (0 : E) 1, z = e₀S ∨ z = -e₀S := fun z ↦ by
    have hz := (TauCeti.sphere_eq_pair_of_finrank_eq_one hdim e₀S.property).subset z.property
    rcases hz with h1 | h2
    · exact Or.inl (Subtype.ext h1)
    · exact Or.inr (Subtype.ext h2)
  have hx_e₀ (x : E) : x = x 0 • e₀ := by
    ext i; fin_cases i
    change x.ofLp 0 = x.ofLp 0 * e₀.ofLp 0
    simp [e₀]
  have hnorm_x (x : E) : ‖x‖ = |x 0| := by
    conv_lhs => rw [hx_e₀ x]
    rw [norm_smul, he₀_norm, mul_one, Real.norm_eq_abs]
  let ψ := sphereMapOfMapsTo φ hcont hmap
  have hdeg_psi : (sphereMapOfMapsTo φ hcont hmap).sphereDegree = ψ.sphereDegree := rfl
  have hψ_e₀ := hpair (ψ e₀S)
  have hψ_ne₀ := hpair (ψ (-e₀S))
  have hr_eq : ∀ x : E, ‖x‖ • φ (‖x‖⁻¹ • x) =
      if x 0 = 0 then 0 else if 0 < x 0 then x 0 • φ e₀ else (-x 0) • φ (-e₀) := fun x ↦ by
    by_cases hx0 : x 0 = 0
    · have hx : x = 0 := by rw [hx_e₀ x, hx0, zero_smul]
      simp [hx]
    · have hlt_gt := lt_or_gt_of_ne hx0
      rcases hlt_gt with hneg | hpos
      · have hax : ‖x‖ = -x 0 := (hnorm_x x).trans (abs_of_neg hneg)
        have hunit : ‖x‖⁻¹ • x = -e₀ := by
          calc ‖x‖⁻¹ • x = (-x 0)⁻¹ • (x 0 • e₀) := by rw [hax, ← hx_e₀ x]
            _ = ((-x 0)⁻¹ * x 0) • e₀ := smul_smul _ _ _
            _ = (-1 : ℝ) • e₀ := by rw [← neg_inv, neg_mul, inv_mul_cancel₀ hx0]
            _ = -e₀ := neg_one_smul ℝ e₀
        rw [ite_eq_right hx0, ite_eq_right (not_lt_of_gt hneg), hunit, hax]
      · have hax : ‖x‖ = x 0 := (hnorm_x x).trans (abs_of_pos hpos)
        have hunit : ‖x‖⁻¹ • x = e₀ := by
          calc ‖x‖⁻¹ • x = (x 0)⁻¹ • (x 0 • e₀) := by rw [hax, ← hx_e₀ x]
            _ = ((x 0)⁻¹ * x 0) • e₀ := smul_smul _ _ _
            _ = (1 : ℝ) • e₀ := by rw [inv_mul_cancel₀ hx0]
            _ = e₀ := one_smul ℝ e₀
        rw [ite_eq_right hx0, ite_eq_left hpos, hunit, hax]
  rcases hψ_e₀ with h1 | h1 <;> rcases hψ_ne₀ with h2 | h2
  · have hψ_const : ψ = ContinuousMap.const _ e₀S := by
      ext1 z
      rcases hpair z with rfl | rfl <;> [exact h1; exact h2]
    have hfun_const : (fun x : E ↦ ‖x‖ • φ (‖x‖⁻¹ • x)) = fun x ↦ ‖x‖ • e₀ := by
      ext x
      have hφ1 : φ e₀ = e₀ := congrArg Subtype.val h1
      have hφ2 : φ (-e₀) = e₀ := congrArg Subtype.val h2
      rw [hr_eq x, hφ1, hφ2, hnorm_x x]
      split_ifs with hx0 hpos
      · simp [hx0]
      · rw [abs_of_pos hpos]
      · rw [abs_of_nonpos (not_lt.mp hpos)]
    rw [hdeg_psi, hψ_const, ContinuousMap.sphereDegree_const, hfun_const]
    have hc1 : ContinuousOn (fun x : E ↦ ‖x‖ • e₀) (closure (ball (0 : E) 1)) :=
      (continuous_norm.smul continuous_const).continuousOn
    have hc2 : ContinuousOn (fun _ : E ↦ e₀) (closure (ball (0 : E) 1)) := continuousOn_const
    rw [brouwerDegree_eq_of_segment_ne isOpen_ball isBounded_ball hc1 hc2 fun t ht x hx heq ↦ ?_]
    · exact brouwerDegree_eq_zero_of_forall_ne fun _ _ h0 ↦
        by simpa [e₀] using congrArg (fun v : E ↦ v 0) h0
    · have hnx : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp (frontier_ball_subset_sphere hx)
      rw [hnx, one_smul, ← add_smul, sub_add_cancel, one_smul] at heq
      have : (1 : ℝ) = 0 := by simpa [e₀] using congrArg (fun v : E ↦ v 0) heq
      norm_num at this
  · have hψ_id : ψ = ContinuousMap.id _ := by
      ext1 z
      rcases hpair z with rfl | rfl <;> [exact h1; exact h2]
    have hfun_id : (fun x : E ↦ ‖x‖ • φ (‖x‖⁻¹ • x)) = id := by
      ext1 x
      have hφ1 : φ e₀ = e₀ := congrArg Subtype.val h1
      have hφ2 : φ (-e₀) = -e₀ := congrArg Subtype.val h2
      rw [hr_eq x]
      split_ifs with hx0 hpos
      · exact (by rw [hx_e₀ x, hx0, zero_smul] : (0 : E) = x)
      · rw [hφ1, ← hx_e₀ x]; rfl
      · rw [hφ2, neg_smul, smul_neg, neg_neg, ← hx_e₀ x]; rfl
    rw [hdeg_psi, hψ_id, ContinuousMap.sphereDegree_id, hfun_id]
    exact brouwerDegree_id_of_mem isOpen_ball (mem_ball_self zero_lt_one)
  · have hψ_neg : ψ = ContinuousMap.sphereAntipodal E := by
      ext1 z
      rw [ContinuousMap.sphereAntipodal_apply]
      rcases hpair z with rfl | rfl
      · exact h1
      · exact h2.trans (neg_neg e₀S).symm
    have hfun_neg : (fun x : E ↦ ‖x‖ • φ (‖x‖⁻¹ • x)) = fun x ↦ -x := by
      ext1 x
      have hφ1 : φ e₀ = -e₀ := congrArg Subtype.val h1
      have hφ2 : φ (-e₀) = e₀ := congrArg Subtype.val h2
      rw [hr_eq x]
      split_ifs with hx0 hpos
      · rw [hx_e₀ x, hx0, zero_smul, neg_zero]
      · rw [hφ1, smul_neg, ← hx_e₀ x]
      · rw [hφ2, neg_smul, ← hx_e₀ x]
    rw [hdeg_psi, hψ_neg, ContinuousMap.sphereDegree_sphereAntipodal, hdim, pow_one, hfun_neg]
    let f' : E →L[ℝ] E := -ContinuousLinearMap.id ℝ E
    have hdet : f'.det = -1 := by
      have hsmul : (f'.toLinearMap : E →ₗ[ℝ] E) = (-1 : ℝ) • LinearMap.id := by
        ext x; simp [f']
      rw [ContinuousLinearMap.det, hsmul, LinearMap.det_smul, hdim, LinearMap.det_id]
      norm_num
    have h := brouwerDegree_eq_sign_det_of_unique isOpen_ball isBounded_ball
      continuous_neg.continuousOn (mem_ball_self zero_lt_one) neg_zero
      (fun x _ hx ↦ neg_eq_zero.mp hx) (hasFDerivAt_id 0).neg (by rw [hdet]; norm_num)
    rw [h, hdet]
    norm_num
  · have hψ_const : ψ = ContinuousMap.const _ (-e₀S) := by
      ext1 z
      rcases hpair z with rfl | rfl <;> [exact h1; exact h2]
    have hfun_const : (fun x : E ↦ ‖x‖ • φ (‖x‖⁻¹ • x)) = fun x ↦ ‖x‖ • (-e₀) := by
      ext x
      have hφ1 : φ e₀ = -e₀ := congrArg Subtype.val h1
      have hφ2 : φ (-e₀) = -e₀ := congrArg Subtype.val h2
      rw [hr_eq x, hφ1, hφ2, hnorm_x x]
      split_ifs with hx0 hpos
      · simp [hx0]
      · rw [abs_of_pos hpos]
      · rw [abs_of_nonpos (not_lt.mp hpos)]
    rw [hdeg_psi, hψ_const, ContinuousMap.sphereDegree_const, hfun_const]
    have hc1 : ContinuousOn (fun x : E ↦ ‖x‖ • (-e₀)) (closure (ball (0 : E) 1)) :=
      (continuous_norm.smul continuous_const).continuousOn
    have hc2 : ContinuousOn (fun _ : E ↦ -e₀) (closure (ball (0 : E) 1)) := continuousOn_const
    rw [brouwerDegree_eq_of_segment_ne isOpen_ball isBounded_ball hc1 hc2 fun t ht x hx heq ↦ ?_]
    · exact brouwerDegree_eq_zero_of_forall_ne fun _ _ h0 ↦ by
        have h : (-1 : ℝ) = 0 := congrArg (fun v : E ↦ v.ofLp 0) h0
        norm_num at h
    · have hnx : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp (frontier_ball_subset_sphere hx)
      rw [hnx, one_smul, ← add_smul, sub_add_cancel, one_smul] at heq
      have h : (-1 : ℝ) = 0 := congrArg (fun v : E ↦ v.ofLp 0) heq
      norm_num at h

private lemma brouwerDegree_radial_eq_sphereDegree_fin_succ (m : ℕ)
    (φ : EuclideanSpace ℝ (Fin (m + 2)) → EuclideanSpace ℝ (Fin (m + 2)))
    (hcont : ContinuousOn φ (sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1))
    (hmap : MapsTo φ (sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1)
      (sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1)) :
    brouwerDegree (fun x ↦ ‖x‖ • φ (‖x‖⁻¹ • x)) (ball 0 1) 0 =
      (sphereMapOfMapsTo φ hcont hmap).sphereDegree := by
  let E := EuclideanSpace ℝ (Fin (m + 2))
  have hd : finrank ℝ E = m + 2 := finrank_euclideanSpace_fin
  let R := ModuleCat.of ℤ (ULift.{0} ℤ)
  let o : HomologicalOrientation E E (m + 2) :=
    (HomologicalOrientation.nonempty_of_simplyConnectedSpace (M := E) hd).some
  let g₀ : E → E := fun x ↦ ‖x‖ • φ (‖x‖⁻¹ • x)
  have hg₀_norm (x : E) : ‖g₀ x‖ = ‖x‖ := by
    by_cases hx : x = 0
    · simp [g₀, hx]
    · have hS : ‖x‖⁻¹ • x ∈ sphere (0 : E) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
      have hφ1 : ‖φ (‖x‖⁻¹ • x)‖ = 1 := mem_sphere_zero_iff_norm.mp (hmap hS)
      dsimp only [g₀]
      rw [norm_smul, norm_norm, hφ1, mul_one]
  have hg₀_cont : Continuous g₀ := continuous_radialCone hcont hmap
  let g : C(E, E) := ⟨g₀, hg₀_cont⟩
  have hg_pre : g ⁻¹' {0} = {0} := by
    ext x
    rw [mem_preimage, mem_singleton_iff, ContinuousMap.coe_mk]
    change g₀ x = 0 ↔ x = 0
    rw [← norm_eq_zero, hg₀_norm, norm_eq_zero]
  have hg_compl : MapsTo (TopCat.ofHom g) ({0}ᶜ : Set (TopCat.of E)) ({0}ᶜ : Set (TopCat.of E)) :=
    fun x hx hgx ↦ hx (by
      change g₀ x = 0 at hgx
      rwa [← norm_eq_zero, hg₀_norm, norm_eq_zero] at hgx)
  let U : Opens E := ⟨ball 0 1, isOpen_ball⟩
  let gU : C(U, E) := ⟨fun x : U ↦ g₀ x.val,
    hg₀_cont.continuousOn.comp_continuous continuous_subtypeVal fun x ↦ x.property⟩
  have hdeg_local : brouwerDegree g₀ (ball 0 1) 0 = o.localDegree o hd g 0 := by
    rw [brouwerDegree_euclideanSpace_eq_localDegree o isOpen_ball hg₀_cont.continuousOn 0]
    let j : C(U, E) := ⟨Subtype.val, continuous_subtypeVal⟩
    have hj : IsOpenEmbedding j := U.isOpenEmbedding'
    have hgc : IsCompact (g ⁻¹' {0}) := hg_pre.symm ▸ isCompact_singleton
    have hj_range : g ⁻¹' {0} ⊆ range j :=
      hg_pre.subset.trans (singleton_subset_iff.2 ⟨⟨0, mem_ball_self zero_lt_one⟩, rfl⟩)
    have hfc := localHomologyMap_fundamentalClassOn_comap hd o j hj hgc hj_range
    have hcU : IsCompact (gU ⁻¹' {0}) :=
      isCompact_preimage_of_isOpenEmbedding_subset_range hj hgc hj_range
    change (o.comap hj).localDegree o hd gU 0 = o.localDegree o hd g 0
    apply o.zsmul_left_injective hd 0
    dsimp only
    rw [← (o.comap hj).localHomologyMap_fundamentalClassOn_preimage_singleton o hd gU hcU,
      ← o.localHomologyMap_fundamentalClassOn_preimage_singleton o hd g hgc,
      ← hfc, ← ConcreteCategory.comp_apply, localHomologyMap_comp]
    rfl
  let ψ := sphereMapOfMapsTo φ hcont hmap
  let G : TopPair.ofSubset ({0}ᶜ : Set (TopCat.of E)) ⟶
      TopPair.ofSubset ({0}ᶜ : Set (TopCat.of E)) :=
    TopPair.ofSubsetMap (TopCat.ofHom g) hg_compl
  let ρ := complSingletonHomotopyEquivSphere (0 : E)
  have hsq : TopPair.Hom.snd G ≫ TopCat.ofHom ρ.toFun =
      TopCat.ofHom ρ.toFun ≫ TopCat.ofHom ψ := by
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    have hx : (x.val : E) ≠ 0 := x.property
    have hsnd : TopPair.Hom.snd G x = ⟨g₀ x.val, hg_compl x.property⟩ :=
      Subtype.ext (TopPair.ofSubsetMap_snd_apply (TopCat.ofHom g) hg_compl x)
    have hlhs : ((TopPair.Hom.snd G ≫ TopCat.ofHom ρ.toFun) x : E) =
        ‖g₀ x.val - 0‖⁻¹ • (g₀ x.val - 0) := by
      change (ρ.toFun (TopPair.Hom.snd G x) : E) = _
      rw [hsnd, coe_complSingletonHomotopyEquivSphere_apply]
    have hrhs : ((TopCat.ofHom ρ.toFun ≫ TopCat.ofHom ψ) x : E) =
        φ (‖x.val - 0‖⁻¹ • (x.val - 0)) := by
      change φ (ρ.toFun ⟨x.val, hx⟩ : E) = _
      rw [coe_complSingletonHomotopyEquivSphere_apply]
    change ((TopPair.Hom.snd G ≫ TopCat.ofHom ρ.toFun) x : E) =
      ((TopCat.ofHom ρ.toFun ≫ TopCat.ofHom ψ) x : E)
    rw [hlhs, hrhs, sub_zero, sub_zero, hg₀_norm]
    change ‖x.val‖⁻¹ • (‖x.val‖ • φ (‖x.val‖⁻¹ • x.val)) = φ (‖x.val‖⁻¹ • x.val)
    rw [smul_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]
  have hred_G : (reducedSingularHomologyFunctor R (m + 1)).map (TopPair.Hom.snd G) =
      ψ.sphereDegree • 𝟙 _ := by
    have hψ_act := ψ.reducedSingularHomologyFunctor_map_eq_sphereDegree_smul (n := m + 1) hd
    have hfunc := congrArg (reducedSingularHomologyFunctor R (m + 1)).map hsq
    erw [Functor.map_comp, Functor.map_comp] at hfunc
    rw [hψ_act, Preadditive.comp_zsmul, Category.comp_id] at hfunc
    have hiso : IsIso ((reducedSingularHomologyFunctor R (m + 1)).map (TopCat.ofHom ρ.toFun)) := by
      rw [← ContinuousMap.HomotopyEquiv.reducedSingularHomologyIso_hom]
      infer_instance
    refine (cancel_mono
      ((reducedSingularHomologyFunctor R (m + 1)).map (TopCat.ofHom ρ.toFun))).mp ?_
    erw [hfunc, Preadditive.zsmul_comp, Category.id_comp]
  have hsing_G : TopPair.singularHomologyMap G R (m + 2) = ψ.sphereDegree • 𝟙 _ := by
    have hδ := TopPair.reducedSingularHomologyδ_naturality R G (m + 1)
    have : IsIso ((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of E))).reducedSingularHomologyδ
        R (m + 1)) :=
      @TopPair.isIso_reducedSingularHomologyδ_of_contractibleSpace _ _ _ _
        (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of E))) R
        (inferInstanceAs (ContractibleSpace E)) (m + 1)
    rw [hred_G, Preadditive.comp_zsmul, Category.comp_id] at hδ
    rw [← cancel_mono
      ((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of E))).reducedSingularHomologyδ R (m + 1)),
      ← hδ, Preadditive.zsmul_comp, Category.id_comp]
  have hlocal_eq : o.localDegree o hd g 0 = ψ.sphereDegree := by
    have hgc : IsCompact (g ⁻¹' {0}) := hg_pre.symm ▸ isCompact_singleton
    have hfun : ∀ {A : Set E} (hA : IsCompact A) (hsub : g ⁻¹' {0} ⊆ A), A = {0} →
        localHomologyMap R g hsub (m + 2) (o.fundamentalClassOn hd hA) =
          (TopPair.singularHomologyMap G R (m + 2)).hom (o 0).val := by
      intro A hA hsub hA0
      subst hA0
      rw [o.fundamentalClassOn_singleton hd 0 hA, localHomologyMap_def]
    have h1 := o.localHomologyMap_fundamentalClassOn_preimage_singleton o hd g hgc
    rw [hfun hgc (subset_refl _) hg_pre] at h1
    have h2 : (TopPair.singularHomologyMap G R (m + 2)).hom (o 0).val =
        ψ.sphereDegree • (o 0).val := by
      rw [hsing_G]
      rfl
    exact o.zsmul_left_injective hd 0 (h1.symm.trans h2)
  exact hdeg_local.trans hlocal_eq

/-- **Radial extension degree formula**: for any positive-finite-dimensional real normed space `E`,
`R > 0`, and continuous map `φ : S(E) → S(E)`, the 1-homogeneous radial extension
`x ↦ ‖x‖ • φ (‖x‖⁻¹ • x)` has Brouwer degree on `Metric.ball 0 R` at `0` equal to
`(sphereMapOfMapsTo φ hcont hmap).sphereDegree`. -/
theorem brouwerDegree_radial_eq_sphereDegree {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] (φ : E → E)
    (hcont : ContinuousOn φ (sphere (0 : E) 1))
    (hmap : MapsTo φ (sphere (0 : E) 1) (sphere (0 : E) 1))
    {R : ℝ} (hR : 0 < R) :
    brouwerDegree (fun x ↦ ‖x‖ • φ (‖x‖⁻¹ • x)) (ball 0 R) 0 =
      (sphereMapOfMapsTo φ hcont hmap).sphereDegree := by
  obtain ⟨n, hn⟩ : ∃ n, finrank ℝ E = n + 1 :=
    Nat.exists_eq_succ_of_ne_zero (finrank_pos (R := ℝ) (M := E)).ne'
  let F := EuclideanSpace ℝ (Fin (n + 1))
  let L : E ≃L[ℝ] F :=
    ((Module.finBasisOfFinrankEq ℝ E hn).equivFun.trans
      (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm.toLinearEquiv).toContinuousLinearEquiv
  have hF : finrank ℝ F = n + 1 := finrank_euclideanSpace_fin
  have : Nontrivial F := Module.nontrivial_of_finrank_eq_succ hF
  let hsph : sphere (0 : E) 1 ≃ₜ sphere (0 : F) 1 := sphereHomeomorphOfCLE L
  let φF : F → F := fun y ↦
    ‖L (φ (‖L.symm y‖⁻¹ • L.symm y))‖⁻¹ • L (φ (‖L.symm y‖⁻¹ • L.symm y))
  have hφF_cont : ContinuousOn φF (sphere (0 : F) 1) := by
    have hpre : ContinuousOn (fun y : F ↦ ‖L.symm y‖⁻¹ • L.symm y) (sphere (0 : F) 1) := by
      refine ContinuousOn.smul ?_ L.symm.continuous.continuousOn
      exact (L.symm.continuous.continuousOn.norm.inv₀ fun y hy ↦ by
        have hy0 : y ≠ 0 := ne_zero_of_mem_unit_sphere ⟨y, hy⟩
        exact norm_ne_zero_iff.mpr (L.symm.map_ne_zero_iff.mpr hy0)).congr
        fun _ _ ↦ rfl
    have hmaps : MapsTo (fun y : F ↦ ‖L.symm y‖⁻¹ • L.symm y)
        (sphere (0 : F) 1) (sphere (0 : E) 1) :=
      fun y hy ↦ by
        have hy0 : y ≠ 0 := ne_zero_of_mem_unit_sphere ⟨y, hy⟩
        have hLy0 : L.symm y ≠ 0 := L.symm.map_ne_zero_iff.mpr hy0
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hLy0)]
    have hcomp : ContinuousOn (fun y : F ↦ L (φ (‖L.symm y‖⁻¹ • L.symm y))) (sphere (0 : F) 1) :=
      L.continuous.continuousOn.comp (hcont.comp hpre hmaps) (mapsTo_univ _ _)
    exact (hcomp.norm.inv₀ fun y hy ↦
      norm_ne_zero_iff.mpr
        (L.map_ne_zero_iff.mpr (ne_zero_of_mem_unit_sphere ⟨_, hmap (hmaps hy)⟩))).smul hcomp
  have hφF_map : MapsTo φF (sphere (0 : F) 1) (sphere (0 : F) 1) := fun y hy ↦ by
    have hy0 : y ≠ 0 := ne_zero_of_mem_unit_sphere ⟨y, hy⟩
    have hLy0 : L.symm y ≠ 0 := L.symm.map_ne_zero_iff.mpr hy0
    have hmaps : ‖L.symm y‖⁻¹ • L.symm y ∈ sphere (0 : E) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hLy0)]
    have hLne : L (φ (‖L.symm y‖⁻¹ • L.symm y)) ≠ 0 :=
      L.map_ne_zero_iff.mpr (ne_zero_of_mem_unit_sphere ⟨_, hmap hmaps⟩)
    dsimp only [φF]
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hLne)]
  let fE : E → E := fun x ↦ ‖x‖ • φ (‖x‖⁻¹ • x)
  let gF : F → F := fun y ↦ ‖y‖ • φF (‖y‖⁻¹ • y)
  have hfE_cont : Continuous fE := continuous_radialCone hcont hmap
  have hgF_cont : Continuous gF := continuous_radialCone hφF_cont hφF_map
  have hconj : brouwerDegree fE (ball 0 R) 0 =
      brouwerDegree (L ∘ fE ∘ L.symm) (L '' ball 0 R) 0 := by
    have h1 := brouwerDegree_conj_continuousLinearEquiv L fE (ball 0 R) 0
    rw [map_zero] at h1
    exact h1.symm
  have hU_open : IsOpen (L '' ball (0 : E) R) := L.toHomeomorph.isOpen_image.2 isOpen_ball
  have hU_bdd : Bornology.IsBounded (L '' ball (0 : E) R) := by
    rw [isBounded_iff_subset_ball (0 : F)]
    refine ⟨‖(L : E →L[ℝ] F)‖ * R + 1, fun y hy ↦ ?_⟩
    rcases hy with ⟨x, hx, rfl⟩
    rw [mem_ball, dist_zero_right] at hx ⊢
    calc ‖L x‖ ≤ ‖(L : E →L[ℝ] F)‖ * ‖x‖ := (L : E →L[ℝ] F).le_opNorm x
      _ ≤ ‖(L : E →L[ℝ] F)‖ * R := mul_le_mul_of_nonneg_left hx.le (norm_nonneg _)
      _ < ‖(L : E →L[ℝ] F)‖ * R + 1 := lt_add_one _
  have hhom : brouwerDegree (L ∘ fE ∘ L.symm) (L '' ball 0 R) 0 =
      brouwerDegree gF (L '' ball 0 R) 0 := by
    refine brouwerDegree_eq_of_segment_ne hU_open hU_bdd
      (L.continuous.comp (hfE_cont.comp L.symm.continuous)).continuousOn hgF_cont.continuousOn
      fun t ht y hy heq ↦ ?_
    have hy0 : y ≠ 0 := by
      rintro rfl
      rw [hU_open.frontier_eq] at hy
      exact hy.2 ⟨0, mem_ball_self hR, map_zero L⟩
    have hLy0 : L.symm y ≠ 0 := L.symm.map_ne_zero_iff.mpr hy0
    have hunit : ‖L.symm (‖y‖⁻¹ • y)‖⁻¹ • L.symm (‖y‖⁻¹ • y) = ‖L.symm y‖⁻¹ • L.symm y := by
      have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hyn.le), mul_inv, inv_inv,
        smul_smul]
      congr 1
      field_simp [hyn.ne', norm_ne_zero_iff.mpr hLy0]
    have hS : ‖L.symm y‖⁻¹ • L.symm y ∈ sphere (0 : E) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hLy0)]
    have hLφ_ne : L (φ (‖L.symm y‖⁻¹ • L.symm y)) ≠ 0 :=
      L.map_ne_zero_iff.mpr (ne_zero_of_mem_unit_sphere ⟨_, hmap hS⟩)
    have hφF_eq : φF (‖y‖⁻¹ • y) =
        ‖L (φ (‖L.symm y‖⁻¹ • L.symm y))‖⁻¹ • L (φ (‖L.symm y‖⁻¹ • L.symm y)) := by
      dsimp only [φF]
      rw [hunit]
    let v : F := φF (‖y‖⁻¹ • y)
    let c₁ : ℝ := ‖L.symm y‖ * ‖L (φ (‖L.symm y‖⁻¹ • L.symm y))‖
    have hc₁_pos : 0 < c₁ := mul_pos (norm_pos_iff.mpr hLy0) (norm_pos_iff.mpr hLφ_ne)
    have hL_eq : (L ∘ fE ∘ L.symm) y = c₁ • v := by
      let w : F := L (φ (‖L.symm y‖⁻¹ • L.symm y))
      have hw_ne : w ≠ 0 := hLφ_ne
      have hv_eq : v = ‖w‖⁻¹ • w := hφF_eq
      calc (L ∘ fE ∘ L.symm) y = ‖L.symm y‖ • w := by
            dsimp only [Function.comp_apply, fE, w]; rw [map_smul]
        _ = (‖L.symm y‖ * (‖w‖ * ‖w‖⁻¹)) • w := by
            rw [mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw_ne), mul_one]
        _ = (‖L.symm y‖ * ‖w‖) • (‖w‖⁻¹ • w) := by
            rw [← mul_assoc, mul_smul]
        _ = c₁ • v := by rw [← hv_eq]
    have hg_eq : gF y = ‖y‖ • v := rfl
    have hv_ne : v ≠ 0 := by
      change φF (‖y‖⁻¹ • y) ≠ 0
      rw [hφF_eq]
      exact smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hLφ_ne)) hLφ_ne
    have hsum : ((1 - t) * c₁ + t * ‖y‖) • v = 0 := by
      calc ((1 - t) * c₁ + t * ‖y‖) • v = (1 - t) • (c₁ • v) + t • (‖y‖ • v) := by
            rw [add_smul, mul_smul (1 - t) c₁ v, mul_smul t ‖y‖ v]
        _ = (1 - t) • (L ∘ fE ∘ L.symm) y + t • gF y := by rw [← hL_eq, ← hg_eq]
        _ = 0 := heq
    have hcoeff_pos : 0 < (1 - t) * c₁ + t * ‖y‖ := by
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · linarith
      · have h1 : 0 ≤ (1 - t) * c₁ := mul_nonneg (sub_nonneg.mpr ht.2) hc₁_pos.le
        have h2 : 0 < t * ‖y‖ := mul_pos ht_pos (norm_pos_iff.mpr hy0)
        linarith
    exact (smul_eq_zero.mp hsum).elim (fun h0 ↦ hcoeff_pos.ne' h0) hv_ne
  have hexc : brouwerDegree gF (L '' ball 0 R) 0 = brouwerDegree gF (ball 0 1) 0 := by
    let R_big : ℝ := max 1 (‖(L : E →L[ℝ] F)‖ * R + 1) + 1
    have hU_sub : L '' ball (0 : E) R ⊆ ball (0 : F) R_big := by
      rintro _ ⟨x, hx, rfl⟩
      rw [mem_ball, dist_zero_right] at hx ⊢
      calc ‖L x‖ ≤ ‖(L : E →L[ℝ] F)‖ * ‖x‖ := (L : E →L[ℝ] F).le_opNorm x
        _ ≤ ‖(L : E →L[ℝ] F)‖ * R := mul_le_mul_of_nonneg_left hx.le (norm_nonneg _)
        _ < ‖(L : E →L[ℝ] F)‖ * R + 1 := lt_add_one _
        _ ≤ max 1 (‖(L : E →L[ℝ] F)‖ * R + 1) := le_max_right _ _
        _ < R_big := lt_add_one _
    have hB_sub : ball (0 : F) 1 ⊆ ball (0 : F) R_big := ball_subset_ball (by
      have : (1 : ℝ) ≤ max 1 (‖(L : E →L[ℝ] F)‖ * R + 1) := le_max_left _ _
      linarith)
    have hgF_zero : ∀ y : F, gF y = 0 → y = 0 := fun y hy ↦ by
      have hn : ‖gF y‖ = 0 := by rw [hy, norm_zero]
      by_contra hy0
      have hS : ‖y‖⁻¹ • y ∈ sphere (0 : F) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy0)]
      have hφ1 : ‖φF (‖y‖⁻¹ • y)‖ = 1 := mem_sphere_zero_iff_norm.mp (hφF_map hS)
      dsimp only [gF] at hn
      rw [norm_smul, norm_norm, hφ1, mul_one, norm_eq_zero] at hn
      exact hy0 hn
    have h1 := brouwerDegree_subset_of_zeros_subset hU_open isOpen_ball hU_sub isBounded_ball
      hgF_cont.continuousOn fun y _ hy ↦ by
        rw [hgF_zero y hy]; exact ⟨0, mem_ball_self hR, map_zero L⟩
    have h2 := brouwerDegree_subset_of_zeros_subset isOpen_ball isOpen_ball hB_sub isBounded_ball
      hgF_cont.continuousOn fun y _ hy ↦ by rw [hgF_zero y hy]; exact mem_ball_self zero_lt_one
    exact h1.trans h2.symm
  have hfin : brouwerDegree gF (ball 0 1) 0 =
      (sphereMapOfMapsTo φF hφF_cont hφF_map).sphereDegree := by
    cases n with
    | zero => exact brouwerDegree_radial_eq_sphereDegree_fin_zero φF hφF_cont hφF_map
    | succ m => exact brouwerDegree_radial_eq_sphereDegree_fin_succ m φF hφF_cont hφF_map
  have hconj_sph : (sphereMapOfMapsTo φF hφF_cont hφF_map).sphereDegree =
      (sphereMapOfMapsTo φ hcont hmap).sphereDegree := by
    have heq_map : sphereMapOfMapsTo φF hφF_cont hφF_map =
        ContinuousMap.comp ⟨hsph, hsph.continuous⟩
          ((sphereMapOfMapsTo φ hcont hmap).comp ⟨hsph.symm, hsph.symm.continuous⟩) := by
      ext1 y
      apply Subtype.ext
      rfl
    rw [heq_map]
    exact sphereDegree_conj_homeomorph_univ hsph (sphereMapOfMapsTo φ hcont hmap)
  exact hconj.trans (hhom.trans (hexc.trans (hfin.trans hconj_sph)))

/-- **Sphere-comparison Brouwer degree on a ball**: if `f` is continuous on `closure (ball 0 R)`
(`R > 0`), vanishes nowhere on `sphere 0 R`, and its radial normalization satisfies
`‖‖f x‖⁻¹ • f x - φ (‖x‖⁻¹ • x)‖ < 2` everywhere on `sphere 0 R`, then
`brouwerDegree f (ball 0 R) 0 = (sphereMapOfMapsTo φ hφ_cont hφ_map).sphereDegree`. -/
theorem brouwerDegree_ball_eq_sphereDegree_of_norm_normalized_sub_lt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    {f φ : E → E} {R : ℝ} (hR : 0 < R)
    (hf_cont : ContinuousOn f (closure (ball 0 R)))
    (hf_ne : ∀ x ∈ sphere (0 : E) R, f x ≠ 0)
    (hφ_cont : ContinuousOn φ (sphere (0 : E) 1))
    (hφ_map : MapsTo φ (sphere (0 : E) 1) (sphere (0 : E) 1))
    (hclose : ∀ x ∈ sphere (0 : E) R, ‖‖f x‖⁻¹ • f x - φ (‖x‖⁻¹ • x)‖ < 2) :
    brouwerDegree f (ball 0 R) 0 = (sphereMapOfMapsTo φ hφ_cont hφ_map).sphereDegree := by
  let g : E → E := fun x ↦ ‖x‖ • φ (‖x‖⁻¹ • x)
  have hg_cont : Continuous g := continuous_radialCone hφ_cont hφ_map
  rw [← brouwerDegree_radial_eq_sphereDegree φ hφ_cont hφ_map hR]
  refine brouwerDegree_eq_of_segment_ne isOpen_ball isBounded_ball hf_cont hg_cont.continuousOn
    fun t ht x hx heq ↦ ?_
  have hxS : x ∈ sphere (0 : E) R := frontier_ball_subset_sphere hx
  have hfx_ne : f x ≠ 0 := hf_ne x hxS
  have hfx_pos : 0 < ‖f x‖ := norm_pos_iff.mpr hfx_ne
  have hnx : ‖x‖ = R := mem_sphere_zero_iff_norm.mp hxS
  have hx0 : x ≠ 0 := fun h0 ↦ hR.ne' (by simpa [h0] using hnx.symm)
  let u : E := ‖f x‖⁻¹ • f x
  let v : E := φ (‖x‖⁻¹ • x)
  have hu_norm : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hfx_pos.ne']
  have hv_norm : ‖v‖ = 1 := by
    have hinv : ‖x‖⁻¹ • x ∈ sphere (0 : E) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0)]
    exact mem_sphere_zero_iff_norm.mp (hφ_map hinv)
  let a : ℝ := (1 - t) * ‖f x‖
  let b : ℝ := t * ‖x‖
  have ha_nn : 0 ≤ a := mul_nonneg (sub_nonneg.mpr ht.2) hfx_pos.le
  have hb_nn : 0 ≤ b := mul_nonneg ht.1 (norm_nonneg _)
  have hab_pos : 0 < a + b := by
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simp [a, b, hfx_pos]
    · have : 0 < b := mul_pos ht_pos (by linarith)
      linarith
  have hab_eq : a • u + b • v = 0 := by
    have hfx_eq : f x = ‖f x‖ • u := by
      dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hfx_pos.ne', one_smul]
    calc a • u + b • v = (1 - t) • (‖f x‖ • u) + t • (‖x‖ • v) := by
          simp only [a, b, smul_smul]
      _ = (1 - t) • f x + t • g x := by rw [← hfx_eq]
      _ = 0 := heq
  have hnorm_eq : a = b := by
    have h1 : a • u = -(b • v) := eq_neg_of_add_eq_zero_left hab_eq
    have h2 := congrArg norm h1
    rw [norm_neg] at h2
    calc a = ‖a‖ * ‖u‖ := by rw [Real.norm_of_nonneg ha_nn, hu_norm, mul_one]
      _ = ‖a • u‖ := (norm_smul a u).symm
      _ = ‖b • v‖ := h2
      _ = ‖b‖ * ‖v‖ := norm_smul b v
      _ = b := by rw [Real.norm_of_nonneg hb_nn, hv_norm, mul_one]
  have ha_pos : 0 < a := by linarith
  have huv : u = -v := by
    have h1 : a • (u + v) = 0 := by
      calc a • (u + v) = a • u + a • v := smul_add a u v
        _ = a • u + b • v := by rw [hnorm_eq]
        _ = 0 := hab_eq
    have h2 : u + v = 0 := (smul_eq_zero.mp h1).resolve_left ha_pos.ne'
    exact eq_neg_of_add_eq_zero_left h2
  have hdist2 : ‖u - v‖ = 2 := by
    rw [huv, show -v - v = (-2 : ℝ) • v by module, norm_smul, hv_norm, mul_one,
      Real.norm_eq_abs]
    norm_num
  exact (hclose x hxS).ne hdist2

/-- **Asymptotic large-ball nonvanishing**: if `g : E → E` is continuous, nonzero on spheres of
all sufficiently large radii, and satisfies uniform radial convergence
`‖‖g (r • z)‖⁻¹ • g (r • z) - φ z‖ → 0` (`r → +∞`) for `z ∈ S(E)` with `deg(φ) ≠ 0`, then
`brouwerDegree g (Metric.ball 0 R) 0 ≠ 0` for all sufficiently large `R`. -/
theorem brouwerDegree_largeBall_ne_zero_of_sphereDegree {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    {g φ : E → E} (hg : Continuous g)
    (hlarge : ∀ᶠ R in atTop, ∀ x ∈ sphere (0 : E) R, g x ≠ 0)
    (hφ_cont : ContinuousOn φ (sphere (0 : E) 1))
    (hφ_map : MapsTo φ (sphere (0 : E) 1) (sphere (0 : E) 1))
    (hdeg : (sphereMapOfMapsTo φ hφ_cont hφ_map).sphereDegree ≠ 0)
    (hlim : ∀ ε > 0, ∃ R₀ : ℝ, ∀ r ≥ R₀, ∀ z ∈ sphere (0 : E) 1,
      ‖‖g (r • z)‖⁻¹ • g (r • z) - φ z‖ < ε) :
    ∀ᶠ R in atTop, brouwerDegree g (ball 0 R) 0 ≠ 0 := by
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp hlarge
  obtain ⟨R₂, hR₂⟩ := hlim 1 zero_lt_one
  refine eventually_atTop.mpr ⟨max (max R₁ R₂) 1, fun R hR ↦ ?_⟩
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hR)
  have hRR₁ : R₁ ≤ R := ((le_max_left R₁ R₂).trans (le_max_left _ _)).trans hR
  have hRR₂ : R₂ ≤ R := ((le_max_right R₁ R₂).trans (le_max_left _ _)).trans hR
  have hclose : ∀ x ∈ sphere (0 : E) R, ‖‖g x‖⁻¹ • g x - φ (‖x‖⁻¹ • x)‖ < 2 := by
    intro x hx
    have hnx : ‖x‖ = R := mem_sphere_zero_iff_norm.mp hx
    have hx0 : x ≠ 0 := fun h0 ↦ hR_pos.ne' (by simpa [h0] using hnx.symm)
    let z : E := ‖x‖⁻¹ • x
    have hzS : z ∈ sphere (0 : E) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0)]
    have hrx : R • z = x := by
      dsimp only [z]
      rw [← hnx, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx0), one_smul]
    have hlt := hR₂ R hRR₂ z hzS
    rw [hrx] at hlt
    exact hlt.trans (by norm_num)
  rw [brouwerDegree_ball_eq_sphereDegree_of_norm_normalized_sub_lt hR_pos hg.continuousOn
    (hR₁ R hRR₁) hφ_cont hφ_map hclose]
  exact hdeg

end RadialAndLargeBall

end BrouwerDegree

end
