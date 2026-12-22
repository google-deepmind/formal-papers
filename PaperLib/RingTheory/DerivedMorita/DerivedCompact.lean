module

public import PaperLib.RingTheory.DerivedMorita.PerfectEquivalence
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.Products
public import TauCeti.Algebra.Category.ModuleCat.AB
public import TauCeti.Algebra.Homology.DerivedCategory.Coproduct
public import TauCeti.Algebra.Homology.ModuleCat.KInjective

import Mathlib.Algebra.FiveLemma
import TauCeti.Algebra.Category.ModuleCat.ForgetCorepresentable
import TauCeti.Algebra.Homology.DerivedCategory.HomFromProjective.Basic

/-!
# Compactness of Perfect Complexes in `D(Mod-C)`

This module defines compactness in `DerivedCategory (ModuleCat.{u} C)` with respect to
`Type u`-indexed coproducts and proves that every perfect complex in `D(Mod-C)` is compact,
using TauCeti's upstream representability `TauCeti.homFromProjectiveSingleAddEquiv` /
`TauCeti.moduleCatPreadditiveCoyonedaRingIso` and coproduct preservation of derived homology
(`TauCeti.Algebra.Homology.DerivedCategory.Coproduct`).

## Main declarations

* `TauCeti.DGDerivedCompare.coproductHomMap`, `TauCeti.DGDerivedCompare.IsCompactDerived`:
  compactness predicate in `D(Mod-C)` with respect to `Type u`-indexed coproducts.
* `TauCeti.DGDerivedCompare.isCompactDerived_single_regular`: `C[0]` is compact in `D(Mod-C)`.
* `TauCeti.DGDerivedCompare.isCompact_of_isPerfect`: every perfect complex in `D(Mod-C)` is
  compact.

## References

* Yanbo Li, Zeren Zheng, *Derivations and Hochschild cohomology of zigzag algebras*,
  arXiv:2303.00349 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
  CategoryTheory.Triangulated ZeroObject
open scoped DirectSum

namespace TauCeti.DGDerivedCompare

universe u w

variable (C : Type u) [Ring C] [HasDerivedCategory.{w} (ModuleCat.{u} C)]

/-- Componentwise additive equivalence of direct sums. -/
private noncomputable def directSumCongrAddEquiv {J : Type*} {A B : J → Type*}
    [∀ j, AddCommGroup (A j)] [∀ j, AddCommGroup (B j)] (e : ∀ j, A j ≃+ B j) :
    (⨁ j, A j) ≃+ (⨁ j, B j) where
  toFun := DirectSum.map fun j ↦ (e j).toAddMonoidHom
  invFun := DirectSum.map fun j ↦ (e j).symm.toAddMonoidHom
  left_inv v := by
    classical
    induction v using DirectSum.induction_on with
    | zero => simp
    | of j a => simp
    | add v₁ v₂ h₁ h₂ => simp only [map_add]; rw [h₁, h₂]
  right_inv v := by
    classical
    induction v using DirectSum.induction_on with
    | zero => simp
    | of j b => simp
    | add v₁ v₂ h₁ h₂ => simp only [map_add]; rw [h₁, h₂]
  map_add' := map_add _

/-- Canonical map `⨁ j, (P ⟶ W j) →+ (P ⟶ ∐ W)` in any preadditive category with coproducts. -/
noncomputable def coproductHomMap {D : Type*} [Category* D] [Preadditive D]
    (P : D) {J : Type*} [DecidableEq J] (W : J → D) [HasCoproduct W] :
    (⨁ j : J, (P ⟶ W j)) →+ (P ⟶ ∐ W) :=
  DirectSum.toAddMonoid fun j ↦ Preadditive.rightComp P (Sigma.ι W j)

@[simp]
theorem coproductHomMap_of {D : Type*} [Category* D] [Preadditive D]
    (P : D) {J : Type*} [DecidableEq J] (W : J → D) [HasCoproduct W] (j : J) (f : P ⟶ W j) :
    coproductHomMap P W (DirectSum.of (fun j ↦ P ⟶ W j) j f) = f ≫ Sigma.ι W j := by
  simp [coproductHomMap, Preadditive.rightComp]

private theorem directSum_finset_sum_apply {J ι : Type*} {M : J → Type*}
    [∀ j, AddCommMonoid (M j)] (s : Finset ι) (f : ι → ⨁ j, M j) (j : J) :
    (∑ i ∈ s, f i) j = ∑ i ∈ s, f i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- `DirectSum.map` preserves exactness of additive homomorphisms. -/
private theorem directSum_map_exact {J : Type*} {A B C' : J → Type*}
    [∀ j, AddCommGroup (A j)] [∀ j, AddCommGroup (B j)] [∀ j, AddCommGroup (C' j)]
    (f : ∀ j, A j →+ B j) (g : ∀ j, B j →+ C' j) (hex : ∀ j, Function.Exact (f j) (g j)) :
    Function.Exact (DirectSum.map f) (DirectSum.map g) := by
  classical
  intro b
  constructor
  · intro hb
    have hbj : ∀ j, g j (b j) = 0 := fun j ↦ by
      have h := congrArg (fun v : ⨁ k, C' k ↦ v j) hb
      simpa only [DirectSum.map_apply, DirectSum.zero_apply] using h
    choose a ha using fun j ↦ (hex j (b j)).mp (hbj j)
    refine ⟨∑ j ∈ b.support, DirectSum.of A j (a j), ?_⟩
    ext j
    rw [map_sum, directSum_finset_sum_apply]
    by_cases hj : j ∈ b.support
    · rw [Finset.sum_eq_single j]
      · simp [ha j]
      · intro k _ hkj; simp [DirectSum.of_eq_of_ne _ _ _ hkj.symm]
      · intro h; exact absurd hj h
    · rw [DFinsupp.notMem_support_iff.mp hj, Finset.sum_eq_zero]
      intro k hk
      have hjk : j ≠ k := fun h ↦ hj (h ▸ hk)
      simp [DirectSum.of_eq_of_ne _ _ _ hjk]
  · rintro ⟨a, rfl⟩
    ext j
    simp only [DirectSum.map_apply, DirectSum.zero_apply]
    exact (hex j (f j (a j))).mpr ⟨a j, rfl⟩

/-- Compactness property in `DerivedCategory (ModuleCat.{u} C)` with respect to
`Type u`-coproducts. -/
def IsCompactDerived : ObjectProperty (DerivedCategory (ModuleCat.{u} C)) :=
  fun P ↦ ∀ (J : Type u) [DecidableEq J] (W : J → DerivedCategory (ModuleCat.{u} C))
    [HasCoproduct W], Function.Bijective (coproductHomMap P W)

private theorem isCompactDerived_of_iso {P Q : DerivedCategory (ModuleCat.{u} C)} (e : P ≅ Q)
    (hP : IsCompactDerived C P) : IsCompactDerived C Q := by
  intro J _ W _
  let e1 : (⨁ j : J, (Q ⟶ W j)) ≃+ (⨁ j : J, (P ⟶ W j)) :=
    directSumCongrAddEquiv fun j ↦
      { toFun := fun f ↦ e.hom ≫ f
        invFun := fun f ↦ e.inv ≫ f
        left_inv := fun f ↦ by simp
        right_inv := fun f ↦ by simp
        map_add' := fun f g ↦ Preadditive.comp_add _ _ _ _ _ _ }
  let e2 : (P ⟶ ∐ W) ≃+ (Q ⟶ ∐ W) :=
    { toFun := fun f ↦ e.inv ≫ f
      invFun := fun f ↦ e.hom ≫ f
      left_inv := fun f ↦ by simp
      right_inv := fun f ↦ by simp
      map_add' := fun f g ↦ Preadditive.comp_add _ _ _ _ _ _ }
  have hcomp : coproductHomMap Q W = e2 ∘ coproductHomMap P W ∘ e1 := by
    ext v
    induction v using DirectSum.induction_on with
    | zero => simp
    | of j f =>
      simp [e1, e2, directSumCongrAddEquiv, coproductHomMap_of, Category.assoc]
    | add v₁ v₂ h₁ h₂ => simp [map_add, h₁, h₂]
  rw [hcomp]
  exact e2.bijective.comp ((hP J W).comp e1.bijective)

private theorem isCompactDerived_shift (n : ℤ) (P : DerivedCategory (ModuleCat.{u} C))
    (hP : IsCompactDerived C P) : IsCompactDerived C (P⟦n⟧) := by
  intro J _ W _
  have : AB4OfSize.{u} (ModuleCat.{u} C) := TauCeti.moduleCat_ab4OfSize.{u, u} C
  have : HasExactColimitsOfShape (Discrete J) (ModuleCat.{u} C) := AB4OfSize.ofShape J
  let eqv := shiftEquiv (DerivedCategory (ModuleCat.{u} C)) n
  have : eqv.inverse.Additive :=
    inferInstanceAs ((shiftFunctor (DerivedCategory (ModuleCat.{u} C)) (-n)).Additive)
  let W' : J → DerivedCategory (ModuleCat.{u} C) := fun j ↦ eqv.inverse.obj (W j)
  let eCop : eqv.inverse.obj (∐ W) ≅ ∐ W' := PreservesCoproduct.iso eqv.inverse W
  let eShift (X : DerivedCategory (ModuleCat.{u} C)) :
      (eqv.functor.obj P ⟶ X) ≃+ (P ⟶ eqv.inverse.obj X) :=
    { toFun := fun f ↦ eqv.unit.app P ≫ eqv.inverse.map f
      invFun := fun g ↦ eqv.functor.map g ≫ eqv.counit.app X
      left_inv := fun f ↦ by
        dsimp only
        rw [Functor.map_comp, Category.assoc]
        have hnat := eqv.counit.naturality f
        dsimp only [Functor.comp_map, Functor.id_map] at hnat
        rw [hnat, ← Category.assoc, eqv.functor_unit_comp, Category.id_comp]
      right_inv := fun g ↦ by
        dsimp only
        rw [Functor.map_comp, ← Category.assoc]
        have hnat := eqv.unit.naturality g
        dsimp only [Functor.comp_map, Functor.id_map] at hnat
        rw [← hnat, Category.assoc, eqv.unit_inverse_comp]
        exact Category.comp_id g
      map_add' := fun f₁ f₂ ↦ by rw [Functor.map_add, Preadditive.comp_add] }
  let e1 : (⨁ j : J, (eqv.functor.obj P ⟶ W j)) ≃+ (⨁ j : J, (P ⟶ W' j)) :=
    directSumCongrAddEquiv fun j ↦ eShift (W j)
  let e2 : (P ⟶ ∐ W') ≃+ (eqv.functor.obj P ⟶ ∐ W) :=
    ({ toFun := fun g ↦ g ≫ eCop.inv
       invFun := fun g ↦ g ≫ eCop.hom
       left_inv := fun g ↦ by simp
       right_inv := fun g ↦ by simp
       map_add' := fun g₁ g₂ ↦ Preadditive.add_comp _ _ _ _ _ _ } :
      (P ⟶ ∐ W') ≃+ (P ⟶ eqv.inverse.obj (∐ W))).trans (eShift (∐ W)).symm
  have hcomp : coproductHomMap (eqv.functor.obj P) W = e2 ∘ coproductHomMap P W' ∘ e1 := by
    ext v
    induction v using DirectSum.induction_on with
    | zero => simp
    | of j f =>
      apply (eShift (∐ W)).injective
      simp only [Function.comp_apply, e2, AddEquiv.trans_apply, AddEquiv.apply_symm_apply,
        AddEquiv.coe_mk, Equiv.coe_fn_mk, coproductHomMap_of, e1, directSumCongrAddEquiv,
        DirectSum.map_of, AddEquiv.coe_toAddMonoidHom]
      dsimp only [eShift, AddEquiv.coe_mk, Equiv.coe_fn_mk]
      rw [Functor.map_comp, Category.assoc, Category.assoc]
      congr 2
      have hι : Sigma.ι W' j ≫ eCop.inv = eqv.inverse.map (Sigma.ι W j) := by
        dsimp only [eCop]
        rw [PreservesCoproduct.iso_inv, sigmaComparison, Sigma.ι_comp_desc]
      exact hι.symm
    | add v₁ v₂ h₁ h₂ => simp [map_add, h₁, h₂]
  change Function.Bijective (coproductHomMap (eqv.functor.obj P) W)
  rw [hcomp]
  exact e2.bijective.comp ((hP J W').comp e1.bijective)

private theorem isCompactDerived_retract {P Q : DerivedCategory (ModuleCat.{u} C)}
    (r : Retract P Q) (hQ : IsCompactDerived C Q) : IsCompactDerived C P := by
  intro J _ W _
  let s1 : (⨁ j : J, (P ⟶ W j)) →+ (⨁ j : J, (Q ⟶ W j)) :=
    DirectSum.map fun j ↦ Preadditive.leftComp (W j) r.r
  let p1 : (⨁ j : J, (Q ⟶ W j)) →+ (⨁ j : J, (P ⟶ W j)) :=
    DirectSum.map fun j ↦ Preadditive.leftComp (W j) r.i
  have hp1s1 : ∀ v, p1 (s1 v) = v := fun v ↦ by
    induction v using DirectSum.induction_on with
    | zero => simp
    | of j f => simp [s1, p1, Preadditive.leftComp, ← Category.assoc, r.retract]
    | add v₁ v₂ h₁ h₂ => simp [map_add, h₁, h₂]
  have hcomm1 : ∀ v, coproductHomMap Q W (s1 v) = r.r ≫ coproductHomMap P W v := fun v ↦ by
    induction v using DirectSum.induction_on with
    | zero => simp
    | of j f => simp [s1, Preadditive.leftComp, coproductHomMap_of, Category.assoc]
    | add v₁ v₂ h₁ h₂ => simp [map_add, Preadditive.comp_add, h₁, h₂]
  have hcomm2 : ∀ w, coproductHomMap P W (p1 w) = r.i ≫ coproductHomMap Q W w := fun w ↦ by
    induction w using DirectSum.induction_on with
    | zero => simp
    | of j f => simp [p1, Preadditive.leftComp, coproductHomMap_of, Category.assoc]
    | add w₁ w₂ h₁ h₂ => simp [map_add, Preadditive.comp_add, h₁, h₂]
  constructor
  · intro v₁ v₂ hv
    have hs : s1 v₁ = s1 v₂ := (hQ J W).injective (by rw [hcomm1, hcomm1, hv])
    rw [← hp1s1 v₁, ← hp1s1 v₂, hs]
  · intro f
    obtain ⟨w, hw⟩ := (hQ J W).surjective (r.r ≫ f)
    refine ⟨p1 w, ?_⟩
    rw [hcomm2, hw, ← Category.assoc, r.retract, Category.id_comp]

private theorem exact_precomp_distTriang {D : Type*} [Category* D] [HasZeroObject D]
    [HasShift D ℤ] [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    (Y : D) (T : Triangle D) (hT : T ∈ distTriang D) :
    Function.Exact (Preadditive.leftComp Y T.mor₂) (Preadditive.leftComp Y T.mor₁) := by
  intro f
  change (T.mor₁ ≫ f = 0) ↔ ∃ g : T.obj₃ ⟶ Y, T.mor₂ ≫ g = f
  refine ⟨fun hf ↦ ?_, fun ⟨g, hg⟩ ↦ by
    rw [← hg, ← Category.assoc, comp_distTriang_mor_zero₁₂ _ hT, Limits.zero_comp]⟩
  obtain ⟨g, rfl⟩ := T.yoneda_exact₂ hT f hf
  exact ⟨g, rfl⟩

/-- `IsCompactDerived C` is closed under isomorphisms. -/
instance : (IsCompactDerived C).IsClosedUnderIsomorphisms :=
  ⟨fun e h ↦ isCompactDerived_of_iso C e h⟩

/-- `IsCompactDerived C` contains zero objects. -/
instance : (IsCompactDerived C).ContainsZero where
  exists_zero := ⟨0, Limits.isZero_zero _, fun J _ W _ ↦ by
    have hsub1 : Subsingleton (⨁ j : J, ((0 : DerivedCategory (ModuleCat.{u} C)) ⟶ W j)) :=
      ⟨fun x y ↦ DFinsupp.ext fun j ↦ (Limits.isZero_zero _).eq_of_src (x j) (y j)⟩
    have hsub2 : Subsingleton ((0 : DerivedCategory (ModuleCat.{u} C)) ⟶ ∐ W) :=
      ⟨fun x y ↦ (Limits.isZero_zero _).eq_of_src x y⟩
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun g ↦ ⟨0, Subsingleton.elim _ _⟩⟩⟩

/-- `IsCompactDerived C` is stable under shifts. -/
instance : (IsCompactDerived C).IsStableUnderShift ℤ :=
  ⟨fun n ↦ ⟨fun P hP ↦ isCompactDerived_shift C n P hP⟩⟩

/-- `IsCompactDerived C` is stable under retracts. -/
instance : (IsCompactDerived C).IsStableUnderRetracts :=
  ⟨fun r hQ ↦ isCompactDerived_retract C r hQ⟩

/-- `IsCompactDerived C` is closed under extensions in distinguished triangles. -/
instance : (IsCompactDerived C).IsTriangulatedClosed₂ :=
  ObjectProperty.IsTriangulatedClosed₂.mk' fun T hT h₁ h₃ J _ W _ ↦ by
    have hTR : T.rotate ∈ distTriang _ := rot_of_distTriang T hT
    have hTI : T.invRotate ∈ distTriang _ := inv_rot_of_distTriang T hT
    have hcomm (X Y : DerivedCategory (ModuleCat.{u} C)) (u : X ⟶ Y) :
        (coproductHomMap X W).comp (DirectSum.map fun j ↦ Preadditive.leftComp (W j) u) =
          (Preadditive.leftComp (∐ W) u).comp (coproductHomMap Y W) := by
      apply DirectSum.addHom_ext; intro j f
      simp [Preadditive.leftComp, coproductHomMap_of, Category.assoc]
    exact AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
      (DirectSum.map fun j ↦ Preadditive.leftComp (W j) T.mor₃)
      (DirectSum.map fun j ↦ Preadditive.leftComp (W j) T.mor₂)
      (DirectSum.map fun j ↦ Preadditive.leftComp (W j) T.mor₁)
      (DirectSum.map fun j ↦ Preadditive.leftComp (W j) T.invRotate.mor₁)
      (Preadditive.leftComp (∐ W) T.mor₃)
      (Preadditive.leftComp (∐ W) T.mor₂)
      (Preadditive.leftComp (∐ W) T.mor₁)
      (Preadditive.leftComp (∐ W) T.invRotate.mor₁)
      (coproductHomMap (T.obj₁⟦(1 : ℤ)⟧) W)
      (coproductHomMap T.obj₃ W)
      (coproductHomMap T.obj₂ W)
      (coproductHomMap T.obj₁ W)
      (coproductHomMap (T.obj₃⟦(-1 : ℤ)⟧) W)
      (hcomm _ _ T.mor₃).symm (hcomm _ _ T.mor₂).symm
      (hcomm _ _ T.mor₁).symm (hcomm _ _ T.invRotate.mor₁).symm
      (directSum_map_exact _ _ fun j ↦ exact_precomp_distTriang (W j) T.rotate hTR)
      (directSum_map_exact _ _ fun j ↦ exact_precomp_distTriang (W j) T hT)
      (directSum_map_exact _ _ fun j ↦ exact_precomp_distTriang (W j) T.invRotate hTI)
      (exact_precomp_distTriang (∐ W) T.rotate hTR)
      (exact_precomp_distTriang (∐ W) T hT)
      (exact_precomp_distTriang (∐ W) T.invRotate hTI)
      (isCompactDerived_shift C 1 T.obj₁ h₁ J W).surjective
      (h₃ J W) (h₁ J W)
      (isCompactDerived_shift C (-1) T.obj₃ h₃ J W).injective

instance : (IsCompactDerived C).IsTriangulated := ⟨⟩

/-- `C[0]` is compact in `DerivedCategory (ModuleCat.{u} C)`. -/
theorem isCompactDerived_single_regular :
    IsCompactDerived C
      ((DerivedCategory.singleFunctor (ModuleCat.{u} C) 0).obj (ModuleCat.of C C)) := by
  intro J _ W _
  let H0 := DerivedCategory.homologyFunctor (ModuleCat.{u} C) 0
  have : AB4OfSize.{u} (ModuleCat.{u} C) := TauCeti.moduleCat_ab4OfSize.{u, u} C
  have : HasExactColimitsOfShape (Discrete J) (ModuleCat.{u} C) := AB4OfSize.ofShape J
  let regEquiv (X : DerivedCategory (ModuleCat.{u} C)) :
      ((DerivedCategory.singleFunctor (ModuleCat.{u} C) 0).obj (ModuleCat.of C C) ⟶ X) ≃+
        H0.obj X :=
    (TauCeti.homFromProjectiveSingleAddEquiv (ModuleCat.of C C) X 0).trans
      ((TauCeti.moduleCatPreadditiveCoyonedaRingIso C).app (H0.obj X)).addCommGroupIsoToAddEquiv
  have hreg_apply (X : DerivedCategory (ModuleCat.{u} C))
      (f : (DerivedCategory.singleFunctor (ModuleCat.{u} C) 0).obj (ModuleCat.of C C) ⟶ X) :
      regEquiv X f =
        ((DerivedCategory.singleFunctorCompHomologyFunctorIso (ModuleCat.{u} C) 0).inv.app
          (ModuleCat.of C C) ≫ H0.map f).hom (1 : C) := by
    exact (ModuleCat.moduleCatPreadditiveCoyonedaRingIso_hom_app_apply (H0.obj X)
      (TauCeti.homFromProjectiveSingleAddEquiv (ModuleCat.of C C) X 0 f)).trans
      (congrArg (fun g : ModuleCat.of C C ⟶ H0.obj X ↦ g.hom (1 : C))
        (TauCeti.homFromProjectiveSingleAddEquiv_apply (ModuleCat.of C C) X 0 f))
  let e1 : (⨁ j : J, ((DerivedCategory.singleFunctor (ModuleCat.{u} C) 0).obj
      (ModuleCat.of C C) ⟶ W j)) ≃+ (⨁ j : J, H0.obj (W j)) :=
    directSumCongrAddEquiv fun j ↦ regEquiv (W j)
  let eCop : (ModuleCat.of C (⨁ j : J, H0.obj (W j))) ≅ H0.obj (∐ W) :=
    (ModuleCat.coprodIsoDirectSum (fun j ↦ H0.obj (W j))).symm ≪≫
      (PreservesCoproduct.iso H0 W).symm
  let e2 : (⨁ j : J, H0.obj (W j)) ≃+
      ((DerivedCategory.singleFunctor (ModuleCat.{u} C) 0).obj (ModuleCat.of C C) ⟶ ∐ W) :=
    eCop.toLinearEquiv.toAddEquiv.trans (regEquiv (∐ W)).symm
  have hcomp : coproductHomMap
      ((DerivedCategory.singleFunctor (ModuleCat.{u} C) 0).obj (ModuleCat.of C C)) W =
      e2 ∘ e1 := by
    ext v
    induction v using DirectSum.induction_on with
    | zero => simp
    | of j f =>
      apply (regEquiv (∐ W)).injective
      simp only [Function.comp_apply, e2, AddEquiv.trans_apply, AddEquiv.apply_symm_apply,
        LinearEquiv.coe_toAddEquiv, coproductHomMap_of, e1, directSumCongrAddEquiv,
        AddEquiv.coe_mk, Equiv.coe_fn_mk, DirectSum.map_of, AddEquiv.coe_toAddMonoidHom]
      have hcomp_reg : regEquiv (∐ W) (f ≫ Sigma.ι W j) =
          (H0.map (Sigma.ι W j)).hom (regEquiv (W j) f) := by
        rw [hreg_apply, hreg_apply, Functor.map_comp, ← Category.assoc, ModuleCat.hom_comp,
          LinearMap.comp_apply]
      rw [hcomp_reg]
      change (H0.map (Sigma.ι W j)).hom (regEquiv (W j) f) =
        eCop.hom.hom (DirectSum.of (fun j ↦ H0.obj (W j)) j (regEquiv (W j) f))
      have hlof : ModuleCat.ofHom (DirectSum.lof C J (fun j ↦ H0.obj (W j)) j) ≫ eCop.hom =
          H0.map (Sigma.ι W j) := by
        dsimp only [eCop]
        rw [Iso.trans_hom, ← Category.assoc, Iso.symm_hom, ModuleCat.lof_coprodIsoDirectSum_inv,
          Iso.symm_hom, PreservesCoproduct.iso_inv, sigmaComparison, Sigma.ι_comp_desc]
      have h' := ConcreteCategory.congr_hom hlof (regEquiv (W j) f)
      simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
        DirectSum.lof_eq_of] using h'.symm
    | add v₁ v₂ h₁ h₂ => simp [map_add, h₁, h₂]
  rw [hcomp]
  exact e2.bijective.comp e1.bijective

/-- **Compactness of Perfect Complexes**: every perfect object `P ∈ Perf(C)` is compact in
`DerivedCategory (ModuleCat.{u} C)` with respect to `Type u`-indexed coproducts. -/
theorem isCompact_of_isPerfect {P : DerivedCategory (ModuleCat.{u} C)}
    (hP : DerivedDeRham.IsPerfect C P) : IsCompactDerived C P := by
  have hle : DerivedDeRham.IsPerfect C ≤ IsCompactDerived C := by
    rw [TauCeti.isPerfect_eq_triangEnvelope_single_regular, ObjectProperty.triangEnvelope_le_iff]
    intro X hX
    obtain rfl := (ObjectProperty.singleton_iff _ X).mp hX
    exact isCompactDerived_single_regular C
  exact hle P hP

end TauCeti.DGDerivedCompare
