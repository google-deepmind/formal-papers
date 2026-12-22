module

public import PaperLib.CategoryTheory.RegularCategory.Protomodular
public import PaperLib.CategoryTheory.SemiAbelian.AlgebraicallyCoherent

import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.EqToHom
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts

/-!
# Unital Categories and Strong Points

This module introduces Bourn unital categories (`PaperLib.CategoryTheory.IsUnitalCategory`)
together with strong points (`PaperLib.CategoryTheory.IsStrongPoint`) and stably strong points
(`PaperLib.CategoryTheory.IsStablyStrongPoint`) in categories of points `CategoryTheory.PtCat`:

1. **Unital categories**: A pointed category `C` with binary products is unital if for all objects
   `X, Y : C`, the canonical product injections `⟨𝟙 X, 0⟩ : X ⟶ X ⨯ Y` and
   `⟨0, 𝟙 Y⟩ : Y ⟶ X ⨯ Y` are jointly strongly epimorphic. We establish invariance under
   category equivalences (`PaperLib.CategoryTheory.IsUnitalCategory.of_equivalence`) and show that
   every preadditive category with binary products is unital
   (`PaperLib.CategoryTheory.isUnitalCategory_of_preadditive`).
2. **Strong and stably strong points**: A point `P = (A, p, s)` over `X` is strong if
   `(kernel.ι P.p, P.s)` is jointly strongly epimorphic, and stably strong if every base-change
   pullback `(PtCat.pullback g).obj P` is strong. We establish independence of the chosen kernel
   fork (`PaperLib.CategoryTheory.isStrongPoint_iff_of_isKernel`), isomorphism invariance in
   `PtCat X` (`PaperLib.CategoryTheory.IsStrongPoint.of_iso`,
   `PaperLib.CategoryTheory.IsStablyStrongPoint.of_iso`), strongness of all points over zero
   objects (`PaperLib.CategoryTheory.IsStrongPoint.of_isZero`), joint epimorphy
   (`PaperLib.CategoryTheory.IsStrongPoint.hom_ext`), and stability under pullback
   (`PaperLib.CategoryTheory.IsStablyStrongPoint.isStrongPoint`,
   `PaperLib.CategoryTheory.IsStablyStrongPoint.pullback`).

## Main definitions

- `PaperLib.CategoryTheory.IsUnitalCategory`, `PaperLib.CategoryTheory.isUnitalCategory_def`,
  `PaperLib.CategoryTheory.isUnitalCategory_iff`: Bourn unital categories.
- `PaperLib.CategoryTheory.IsStrongPoint`, `PaperLib.CategoryTheory.isStrongPoint_def`,
  `PaperLib.CategoryTheory.isStrongPoint_iff`: strong points in `PtCat X`.
- `PaperLib.CategoryTheory.IsStablyStrongPoint`, `PaperLib.CategoryTheory.isStablyStrongPoint_def`,
  `PaperLib.CategoryTheory.isStablyStrongPoint_iff`: stably strong points in `PtCat X`.

## Main results

- `PaperLib.CategoryTheory.IsUnitalCategory.of_equivalence`,
  `PaperLib.CategoryTheory.isUnitalCategory_of_preadditive`: equivalence invariance and
  preadditive unitality.
- `PaperLib.CategoryTheory.isStrongPoint_iff_of_isKernel`,
  `PaperLib.CategoryTheory.IsStrongPoint.of_iso`,
  `PaperLib.CategoryTheory.IsStrongPoint.of_isZero`,
  `PaperLib.CategoryTheory.IsStrongPoint.hom_ext`: structural properties of strong points.
- `PaperLib.CategoryTheory.IsStablyStrongPoint.isStrongPoint`,
  `PaperLib.CategoryTheory.IsStablyStrongPoint.pullback`,
  `PaperLib.CategoryTheory.IsStablyStrongPoint.of_iso`: pullback and isomorphism stability of
  stably strong points.

## References

* Dominique Bourn, *Normalization equivalence, kernel equivalence and affine categories*, Lecture
  Notes in Mathematics **1488**, Springer, 1991, doi:10.1007/bfb0084212.
* Dominique Bourn, *Mal'cev categories and fibration of pointed objects*, Applied Categorical
  Structures **4** (1996), 307–327, doi:10.1007/bf00122259.
* Francis Borceux, *Handbook of Categorical Algebra*, Cambridge University Press, 1994,
  doi:10.1017/cbo9780511525858.
* Francis Borceux and Dominique Bourn, *Mal'cev, Protomodular, Homological and Semi-Abelian
  Categories*, Mathematics and its Applications **566**, Springer, 2004,
  doi:10.1007/978-1-4020-1962-3.
* Xabier García-Martínez, Andrea Montoli, Diana Rodelo, Tim Van der Linden, *A comparison
  between weakly protomodular and protomodular objects in unital categories*, arXiv:2409.19076
  (2024) (source licensed under CC BY 4.0).
-/

public section

open _root_.CategoryTheory _root_.CategoryTheory.Category _root_.CategoryTheory.Limits

namespace PaperLib.CategoryTheory
universe v u

attribute [local simp] pullback.lift_fst pullback.lift_snd pullback.lift_fst_assoc
  pullback.lift_snd_assoc kernel.lift_ι kernel.lift_ι_assoc

section UnitalCategories
variable {C : Type u} [Category.{v} C]

variable (C) in
/-- A pointed category `C` with binary products is unital in the sense of Bourn if for all
objects `X, Y : C`, the canonical product injections `prod.lift (𝟙 X) (0 : X ⟶ Y)` and
`prod.lift (0 : Y ⟶ X) (𝟙 Y)` are jointly strongly epimorphic. -/
@[expose] def IsUnitalCategory [HasZeroMorphisms C] [HasBinaryProducts C] : Prop :=
  ∀ X Y : C, IsJointlyStronglyEpi (prod.lift (𝟙 X) (0 : X ⟶ Y)) (prod.lift (0 : Y ⟶ X) (𝟙 Y))

/-- Definitional unfolding of `PaperLib.CategoryTheory.IsUnitalCategory`. -/
lemma isUnitalCategory_def [HasZeroMorphisms C] [HasBinaryProducts C] :
    IsUnitalCategory C =
      ∀ X Y : C,
        IsJointlyStronglyEpi (prod.lift (𝟙 X) (0 : X ⟶ Y)) (prod.lift (0 : Y ⟶ X) (𝟙 Y)) :=
  rfl

/-- Characterization of `PaperLib.CategoryTheory.IsUnitalCategory`. -/
@[grind =]
lemma isUnitalCategory_iff [HasZeroMorphisms C] [HasBinaryProducts C] :
    IsUnitalCategory C ↔
      ∀ X Y : C,
        IsJointlyStronglyEpi (prod.lift (𝟙 X) (0 : X ⟶ Y)) (prod.lift (0 : Y ⟶ X) (𝟙 Y)) :=
  Iff.rfl

/-- Being a unital category is invariant under equivalence of categories. -/
lemma IsUnitalCategory.of_equivalence {D : Type*} [Category* D]
    [HasZeroMorphisms C] [HasBinaryProducts C]
    [HasZeroMorphisms D] [HasBinaryProducts D]
    (F : C ⥤ D) [F.IsEquivalence] (hC : IsUnitalCategory C) : IsUnitalCategory D := by
  rw [isUnitalCategory_iff]
  intro X' Y'
  let X : C := F.objPreimage X'
  let Y : C := F.objPreimage Y'
  let eX : F.obj X ≅ X' := F.objObjPreimageIso X'
  let eY : F.obj Y ≅ Y' := F.objObjPreimageIso Y'
  have : PreservesLimitsOfSize.{0, 0} F := inferInstance
  let eProd : F.obj (X ⨯ Y) ≅ X' ⨯ Y' := PreservesLimitPair.iso F X Y ≪≫ prod.mapIso eX eY
  have hMap := ((hC X Y).map_of_isEquivalence F).of_iso_target eProd |>.of_iso_source
    eX.symm eY.symm
  have hInl : eX.symm.hom ≫ F.map (prod.lift (𝟙 X) (0 : X ⟶ Y)) ≫ eProd.hom =
      prod.lift (𝟙 X') (0 : X' ⟶ Y') := by
    refine prod.hom_ext ?_ ?_
    · dsimp [eProd]
      rw [assoc, assoc, prod.mapIso_hom, assoc, prod.map_fst, prodComparison_fst_assoc,
        ← F.map_comp_assoc, prod.lift_fst, F.map_id, id_comp, eX.inv_hom_id, prod.lift_fst]
    · dsimp [eProd]
      rw [assoc, assoc, prod.mapIso_hom, assoc, prod.map_snd, prodComparison_snd_assoc,
        ← F.map_comp_assoc, prod.lift_snd, F.map_zero, zero_comp, comp_zero, prod.lift_snd]
  have hInr : eY.symm.hom ≫ F.map (prod.lift (0 : Y ⟶ X) (𝟙 Y)) ≫ eProd.hom =
      prod.lift (0 : Y' ⟶ X') (𝟙 Y') := by
    refine prod.hom_ext ?_ ?_
    · dsimp [eProd]
      rw [assoc, assoc, prod.mapIso_hom, assoc, prod.map_fst, prodComparison_fst_assoc,
        ← F.map_comp_assoc, prod.lift_fst, F.map_zero, zero_comp, comp_zero, prod.lift_fst]
    · dsimp [eProd]
      rw [assoc, assoc, prod.mapIso_hom, assoc, prod.map_snd, prodComparison_snd_assoc,
        ← F.map_comp_assoc, prod.lift_snd, F.map_id, id_comp, eY.inv_hom_id, prod.lift_snd]
  rwa [hInl, hInr] at hMap

variable (C) in
/-- Every preadditive category with binary products is unital. -/
lemma isUnitalCategory_of_preadditive [Preadditive C] [HasBinaryProducts C] :
    IsUnitalCategory C := by
  rw [isUnitalCategory_iff]
  intro X Y M m _ ⟨u, hu⟩ ⟨v, hv⟩
  have hrm : (prod.fst ≫ u + prod.snd ≫ v) ≫ m = 𝟙 (X ⨯ Y) := by
    rw [Preadditive.add_comp, assoc, hu, assoc, hv]
    exact prod.hom_ext
      (by rw [Preadditive.add_comp, assoc, prod.lift_fst, assoc, prod.lift_fst, comp_id,
        comp_zero, add_zero, id_comp])
      (by rw [Preadditive.add_comp, assoc, prod.lift_snd, assoc, prod.lift_snd, comp_zero,
        comp_id, zero_add, id_comp])
  exact ⟨⟨prod.fst ≫ u + prod.snd ≫ v,
    (cancel_mono m).mp (by rw [assoc, hrm, comp_id, id_comp]), hrm⟩⟩

end UnitalCategories

section StrongPoints
variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasKernels C]

/-- A point `P : PtCat X` in a category with zero morphisms and kernels is a strong point if
`kernel.ι P.p` and `P.s` are jointly strongly epimorphic. -/
@[expose] def IsStrongPoint {X : C} (P : PtCat X) : Prop :=
  IsJointlyStronglyEpi (kernel.ι P.p) P.s

/-- Definitional unfolding of `PaperLib.CategoryTheory.IsStrongPoint`. -/
lemma isStrongPoint_def {X : C} (P : PtCat X) :
    IsStrongPoint P = IsJointlyStronglyEpi (kernel.ι P.p) P.s :=
  rfl

/-- Characterization of `PaperLib.CategoryTheory.IsStrongPoint`. -/
@[grind =]
lemma isStrongPoint_iff {X : C} (P : PtCat X) :
    IsStrongPoint P ↔ IsJointlyStronglyEpi (kernel.ι P.p) P.s :=
  Iff.rfl

/-- A point `P : PtCat X` is a strong point if and only if any kernel morphism `k : K ⟶ P.obj`
of `P.p` and the section `P.s` are jointly strongly epimorphic. -/
lemma isStrongPoint_iff_of_isKernel {X : C} (P : PtCat X) {K : C} {k : K ⟶ P.obj}
    {w : k ≫ P.p = 0} (hk : IsLimit (KernelFork.ofι k w)) :
    IsStrongPoint P ↔ IsJointlyStronglyEpi k P.s := by
  let e : kernel P.p ≅ K := IsLimit.conePointUniqueUpToIso (kernelIsKernel P.p) hk
  have heHom : e.hom ≫ k = kernel.ι P.p :=
    IsLimit.conePointUniqueUpToIso_hom_comp (kernelIsKernel P.p) hk WalkingParallelPair.zero
  have heInv : e.inv ≫ kernel.ι P.p = k :=
    IsLimit.conePointUniqueUpToIso_inv_comp (kernelIsKernel P.p) hk WalkingParallelPair.zero
  refine ⟨fun hP ↦ ?_, fun hkP ↦ ?_⟩
  · have hRes := hP.of_iso_source e.symm (Iso.refl X)
    rwa [Iso.symm_hom, heInv, Iso.refl_hom, id_comp] at hRes
  · have hRes := hkP.of_iso_source e (Iso.refl X)
    rwa [heHom, Iso.refl_hom, id_comp] at hRes

/-- Being a strong point is invariant under isomorphism in `PtCat X`. -/
lemma IsStrongPoint.of_iso {X : C} {P Q : PtCat X} (e : P ≅ Q) (hP : IsStrongPoint P) :
    IsStrongPoint Q := by
  have h12 : e.hom.hom ≫ e.inv.hom = 𝟙 P.obj := congrArg PtCat.Hom.hom e.hom_inv_id
  have h21 : e.inv.hom ≫ e.hom.hom = 𝟙 Q.obj := congrArg PtCat.Hom.hom e.inv_hom_id
  let eObj : P.obj ≅ Q.obj := ⟨e.hom.hom, e.inv.hom, h12, h21⟩
  let eKer : kernel P.p ≅ kernel Q.p :=
    { hom := kernel.lift Q.p (kernel.ι P.p ≫ e.hom.hom) (by rw [assoc, e.hom.w_p, kernel.condition])
      inv := kernel.lift P.p (kernel.ι Q.p ≫ e.inv.hom) (by rw [assoc, e.inv.w_p, kernel.condition])
      hom_inv_id := equalizer.hom_ext (by
        rw [assoc, kernel.lift_ι, kernel.lift_ι_assoc, assoc, h12, comp_id, id_comp])
      inv_hom_id := equalizer.hom_ext (by
        rw [assoc, kernel.lift_ι, kernel.lift_ι_assoc, assoc, h21, comp_id, id_comp]) }
  have hRes := (hP.of_iso_target eObj).of_iso_source eKer.symm (Iso.refl X)
  have hKer : eKer.symm.hom ≫ kernel.ι P.p ≫ eObj.hom = kernel.ι Q.p := by
    dsimp [eKer, eObj]
    rw [kernel.lift_ι_assoc, assoc, h21, comp_id]
  have hSec : (Iso.refl X).hom ≫ P.s ≫ eObj.hom = Q.s := by
    dsimp [eObj]
    rw [id_comp, e.hom.w_s]
  rwa [hKer, hSec] at hRes

/-- Every point over a zero object is a strong point. -/
lemma IsStrongPoint.of_isZero {X : C} (hX : IsZero X) (P : PtCat X) : IsStrongPoint P := by
  intro M m _ ⟨u, hu⟩ _
  let kLift : P.obj ⟶ kernel P.p := kernel.lift P.p (𝟙 P.obj) (hX.eq_of_tgt (𝟙 P.obj ≫ P.p) 0)
  have hrm : (kLift ≫ u) ≫ m = 𝟙 P.obj := by
    rw [assoc, hu, kernel.lift_ι]
  exact ⟨⟨kLift ≫ u, (cancel_mono m).mp (by rw [assoc, hrm, comp_id, id_comp]), hrm⟩⟩

/-- In a category with equalizers, for any strong point `P : PtCat X`, the kernel inclusion
`kernel.ι P.p` and the section `P.s` are jointly epimorphic. -/
lemma IsStrongPoint.hom_ext [HasEqualizers C] {X : C} {P : PtCat X} (hP : IsStrongPoint P)
    {Z : C} {g₁ g₂ : P.obj ⟶ Z} (hk : kernel.ι P.p ≫ g₁ = kernel.ι P.p ≫ g₂)
    (hs : P.s ≫ g₁ = P.s ≫ g₂) : g₁ = g₂ :=
  IsJointlyStronglyEpi.hom_ext hP hk hs

end StrongPoints

section StablyStrongPoints
variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasKernels C] [HasPullbacks C]

omit [HasZeroMorphisms C] [HasKernels C] in
private lemma ptPullback_hom_ext {E X : C} (g : E ⟶ X) (P : PtCat X)
    (e : ((PtCat.pullback g).obj P).obj ≅ Limits.pullback P.p g)
    {W : C} {u v : W ⟶ ((PtCat.pullback g).obj P).obj}
    (hfst : u ≫ e.hom ≫ pullback.fst P.p g = v ≫ e.hom ≫ pullback.fst P.p g)
    (hsnd : u ≫ e.hom ≫ pullback.snd P.p g = v ≫ e.hom ≫ pullback.snd P.p g) :
    u = v :=
  (cancel_mono e.hom).mp
    (pullback.hom_ext (by simpa [assoc] using hfst) (by simpa [assoc] using hsnd))

private noncomputable def pullbackIdIso {X : C} (P : PtCat X) :
    (PtCat.pullback (𝟙 X)).obj P ≅ P :=
  let Q := (PtCat.pullback (𝟙 X)).obj P
  let eObj : Q.obj ≅ Limits.pullback P.p (𝟙 X) := eqToIso (PtCat.pullback_obj_obj (𝟙 X) P)
  let fst : Q.obj ⟶ P.obj := eObj.hom ≫ pullback.fst P.p (𝟙 X)
  let inv : P.obj ⟶ Q.obj := pullback.lift (𝟙 P.obj) P.p (by rw [id_comp, comp_id]) ≫ eObj.inv
  have hSnd : eObj.hom ≫ pullback.snd P.p (𝟙 X) = Q.p :=
    eq_of_heq ((eqToHom_comp_heq (pullback.snd P.p (𝟙 X)) (PtCat.pullback_obj_obj (𝟙 X) P)).trans
      (heq_of_eq (PtCat.pullback_obj_p (𝟙 X) P).symm))
  have hFstP : fst ≫ P.p = Q.p := by
    dsimp [fst]
    rw [assoc, pullback.condition, comp_id, hSnd]
  have hSFst : Q.s ≫ fst = P.s := by
    have hs : Q.s ≫ eObj.hom = pullback.lift (𝟙 X ≫ P.s) (𝟙 X) (by simp) :=
      eq_of_heq ((comp_eqToHom_heq Q.s (PtCat.pullback_obj_obj (𝟙 X) P)).trans
        (heq_of_eq (PtCat.pullback_obj_s (𝟙 X) P).symm))
    dsimp [fst]
    rw [← assoc, hs, pullback.lift_fst, id_comp]
  have hInvP : inv ≫ Q.p = P.p := by
    dsimp [inv]
    rw [assoc, ← hSnd, Iso.inv_hom_id_assoc, pullback.lift_snd]
  have hSInv : P.s ≫ inv = Q.s := by
    refine ptPullback_hom_ext (𝟙 X) P eObj ?_ ?_
    · dsimp [inv]
      rw [assoc, assoc, Iso.inv_hom_id_assoc, pullback.lift_fst, comp_id, ← hSFst, ← assoc]
    · dsimp [inv]
      rw [assoc, assoc, Iso.inv_hom_id_assoc, pullback.lift_snd, P.sec, hSnd, Q.sec]
  have hHomInv : fst ≫ inv = 𝟙 Q.obj := by
    refine ptPullback_hom_ext (𝟙 X) P eObj ?_ ?_
    · dsimp [fst, inv]
      rw [assoc, assoc, assoc, Iso.inv_hom_id_assoc, pullback.lift_fst, comp_id, id_comp]
    · dsimp [fst, inv]
      rw [assoc, assoc, assoc, Iso.inv_hom_id_assoc, pullback.lift_snd, id_comp,
        pullback.condition, comp_id]
  have hInvHom : inv ≫ fst = 𝟙 P.obj := by
    dsimp [fst, inv]
    rw [assoc, Iso.inv_hom_id_assoc, pullback.lift_fst]
  { hom := ⟨fst, hFstP, hSFst⟩
    inv := ⟨inv, hInvP, hSInv⟩
    hom_inv_id := PtCat.hom_ext hHomInv
    inv_hom_id := PtCat.hom_ext hInvHom }

private noncomputable def pullbackCompIso {E' E X : C} (f : E' ⟶ E) (g : E ⟶ X) (P : PtCat X) :
    (PtCat.pullback f).obj ((PtCat.pullback g).obj P) ≅ (PtCat.pullback (f ≫ g)).obj P :=
  let Q := (PtCat.pullback g).obj P
  let PQ := (PtCat.pullback f).obj Q
  let R := (PtCat.pullback (f ≫ g)).obj P
  let eQ : Q.obj ≅ Limits.pullback P.p g := eqToIso (PtCat.pullback_obj_obj g P)
  let ePQ : PQ.obj ≅ Limits.pullback Q.p f := eqToIso (PtCat.pullback_obj_obj f Q)
  let eR : R.obj ≅ Limits.pullback P.p (f ≫ g) := eqToIso (PtCat.pullback_obj_obj (f ≫ g) P)
  have hQp : eQ.hom ≫ pullback.snd P.p g = Q.p :=
    eq_of_heq ((eqToHom_comp_heq (pullback.snd P.p g) (PtCat.pullback_obj_obj g P)).trans
      (heq_of_eq (PtCat.pullback_obj_p g P).symm))
  have hPQp : ePQ.hom ≫ pullback.snd Q.p f = PQ.p :=
    eq_of_heq ((eqToHom_comp_heq (pullback.snd Q.p f) (PtCat.pullback_obj_obj f Q)).trans
      (heq_of_eq (PtCat.pullback_obj_p f Q).symm))
  have hRp : eR.hom ≫ pullback.snd P.p (f ≫ g) = R.p :=
    eq_of_heq ((eqToHom_comp_heq (pullback.snd P.p (f ≫ g))
      (PtCat.pullback_obj_obj (f ≫ g) P)).trans
      (heq_of_eq (PtCat.pullback_obj_p (f ≫ g) P).symm))
  have hQs : Q.s ≫ eQ.hom = pullback.lift (g ≫ P.s) (𝟙 E) (by simp) :=
    eq_of_heq ((comp_eqToHom_heq Q.s (PtCat.pullback_obj_obj g P)).trans
      (heq_of_eq (PtCat.pullback_obj_s g P).symm))
  have hPQs : PQ.s ≫ ePQ.hom = pullback.lift (f ≫ Q.s) (𝟙 E') (by simp) :=
    eq_of_heq ((comp_eqToHom_heq PQ.s (PtCat.pullback_obj_obj f Q)).trans
      (heq_of_eq (PtCat.pullback_obj_s f Q).symm))
  have hRs : R.s ≫ eR.hom = pullback.lift ((f ≫ g) ≫ P.s) (𝟙 E') (by simp) :=
    eq_of_heq ((comp_eqToHom_heq R.s (PtCat.pullback_obj_obj (f ≫ g) P)).trans
      (heq_of_eq (PtCat.pullback_obj_s (f ≫ g) P).symm))
  let h0 : Limits.pullback Q.p f ⟶ Limits.pullback P.p (f ≫ g) :=
    pullback.lift (pullback.fst Q.p f ≫ eQ.hom ≫ pullback.fst P.p g) (pullback.snd Q.p f)
      (by
        rw [assoc, assoc, pullback.condition, ← assoc, ← assoc, assoc _ eQ.hom, hQp,
          pullback.condition, assoc])
  let hom0 : PQ.obj ⟶ R.obj := ePQ.hom ≫ h0 ≫ eR.inv
  let k1 : Limits.pullback P.p (f ≫ g) ⟶ Limits.pullback P.p g :=
    pullback.lift (pullback.fst P.p (f ≫ g)) (pullback.snd P.p (f ≫ g) ≫ f)
      (by rw [pullback.condition, assoc])
  let k2 : Limits.pullback P.p (f ≫ g) ⟶ Q.obj := k1 ≫ eQ.inv
  have hk2p : k2 ≫ Q.p = pullback.snd P.p (f ≫ g) ≫ f := by
    dsimp [k2, k1]
    rw [assoc, ← hQp, Iso.inv_hom_id_assoc, pullback.lift_snd]
  let i0 : Limits.pullback P.p (f ≫ g) ⟶ Limits.pullback Q.p f :=
    pullback.lift k2 (pullback.snd P.p (f ≫ g)) hk2p
  let inv0 : R.obj ⟶ PQ.obj := eR.hom ≫ i0 ≫ ePQ.inv
  have hh0i0 : h0 ≫ i0 = 𝟙 _ := by
    refine pullback.hom_ext ?_ ?_
    · rw [assoc, pullback.lift_fst, id_comp]
      have hk1 : h0 ≫ k1 = pullback.fst Q.p f ≫ eQ.hom := by
        refine pullback.hom_ext ?_ ?_
        · rw [assoc, pullback.lift_fst, pullback.lift_fst, assoc]
        · rw [assoc, pullback.lift_snd, pullback.lift_snd_assoc, ← pullback.condition, assoc, hQp]
      dsimp [k2]
      rw [← assoc, hk1, assoc, eQ.hom_inv_id, comp_id]
    · rw [assoc, pullback.lift_snd, pullback.lift_snd, id_comp]
  have hi0h0 : i0 ≫ h0 = 𝟙 _ := by
    refine pullback.hom_ext ?_ ?_
    · rw [assoc, pullback.lift_fst, pullback.lift_fst_assoc, id_comp]
      dsimp [k2, k1]
      rw [assoc, Iso.inv_hom_id_assoc, pullback.lift_fst]
    · rw [assoc, pullback.lift_snd, pullback.lift_snd, id_comp]
  have hHomP : hom0 ≫ R.p = PQ.p := by
    dsimp [hom0]
    rw [assoc, assoc, ← hRp, Iso.inv_hom_id_assoc, pullback.lift_snd, hPQp]
  have hHomS : PQ.s ≫ hom0 = R.s := by
    refine ptPullback_hom_ext (f ≫ g) P eR ?_ ?_
    · dsimp [hom0]
      rw [assoc, assoc, assoc, Iso.inv_hom_id_assoc, pullback.lift_fst, ← assoc, ← assoc, hPQs,
        pullback.lift_fst, assoc, ← assoc Q.s, hQs, pullback.lift_fst, ← assoc f g P.s]
      have hRfst : R.s ≫ eR.hom ≫ pullback.fst P.p (f ≫ g) = (f ≫ g) ≫ P.s := by
        rw [← assoc, hRs, pullback.lift_fst]
      exact hRfst.symm
    · dsimp [hom0]
      rw [assoc, assoc, assoc, Iso.inv_hom_id_assoc, pullback.lift_snd, ← assoc, hPQs,
        pullback.lift_snd]
      have hRsnd : R.s ≫ eR.hom ≫ pullback.snd P.p (f ≫ g) = 𝟙 E' := by
        rw [← assoc, hRs, pullback.lift_snd]
      exact hRsnd.symm
  have hInvP : inv0 ≫ PQ.p = R.p := by
    dsimp [inv0]
    rw [assoc, assoc, ← hPQp, Iso.inv_hom_id_assoc, pullback.lift_snd, hRp]
  have hInvS : R.s ≫ inv0 = PQ.s := by
    refine ptPullback_hom_ext f Q ePQ ?_ ?_
    · dsimp [inv0]
      rw [assoc, assoc, assoc, Iso.inv_hom_id_assoc, pullback.lift_fst, ← assoc, ← assoc, hRs]
      have hPQfst : PQ.s ≫ ePQ.hom ≫ pullback.fst Q.p f = f ≫ Q.s := by
        rw [← assoc, hPQs, pullback.lift_fst]
      rw [hPQfst]
      refine ptPullback_hom_ext g P eQ ?_ ?_
      · dsimp [k2, k1]
        rw [assoc, assoc, Iso.inv_hom_id_assoc, pullback.lift_fst, pullback.lift_fst, assoc,
          assoc f Q.s, ← assoc Q.s, hQs, pullback.lift_fst]
      · dsimp [k2, k1]
        rw [assoc, assoc, Iso.inv_hom_id_assoc, pullback.lift_snd, pullback.lift_snd_assoc,
          id_comp, assoc, ← assoc Q.s, hQs, pullback.lift_snd, comp_id]
    · dsimp [inv0]
      rw [assoc, assoc, assoc, Iso.inv_hom_id_assoc, pullback.lift_snd, ← assoc, hRs,
        pullback.lift_snd]
      have hPQsnd : PQ.s ≫ ePQ.hom ≫ pullback.snd Q.p f = 𝟙 E' := by
        rw [← assoc, hPQs, pullback.lift_snd]
      exact hPQsnd.symm
  have hHomInv : hom0 ≫ inv0 = 𝟙 PQ.obj := by
    dsimp [hom0, inv0]
    rw [assoc, assoc, ← assoc eR.inv, eR.inv_hom_id, id_comp, ← assoc h0, hh0i0, id_comp,
      ePQ.hom_inv_id]
  have hInvHom : inv0 ≫ hom0 = 𝟙 R.obj := by
    dsimp [hom0, inv0]
    rw [assoc, assoc, ← assoc ePQ.inv, ePQ.inv_hom_id, id_comp, ← assoc i0, hi0h0, id_comp,
      eR.hom_inv_id]
  { hom := ⟨hom0, hHomP, hHomS⟩
    inv := ⟨inv0, hInvP, hInvS⟩
    hom_inv_id := PtCat.hom_ext hHomInv
    inv_hom_id := PtCat.hom_ext hInvHom }

/-- A point `P : PtCat X` is a stably strong point if every pullback `(PtCat.pullback g).obj P`
along any morphism `g : E ⟶ X` is a strong point. -/
@[expose] def IsStablyStrongPoint {X : C} (P : PtCat X) : Prop :=
  ∀ ⦃E : C⦄ (g : E ⟶ X), IsStrongPoint ((PtCat.pullback g).obj P)

/-- Definitional unfolding of `PaperLib.CategoryTheory.IsStablyStrongPoint`. -/
lemma isStablyStrongPoint_def {X : C} (P : PtCat X) :
    IsStablyStrongPoint P = ∀ ⦃E : C⦄ (g : E ⟶ X), IsStrongPoint ((PtCat.pullback g).obj P) :=
  rfl

/-- Characterization of `PaperLib.CategoryTheory.IsStablyStrongPoint`. -/
@[grind =]
lemma isStablyStrongPoint_iff {X : C} (P : PtCat X) :
    IsStablyStrongPoint P ↔ ∀ ⦃E : C⦄ (g : E ⟶ X), IsStrongPoint ((PtCat.pullback g).obj P) :=
  Iff.rfl

/-- Every stably strong point `P : PtCat X` is a strong point. -/
lemma IsStablyStrongPoint.isStrongPoint {X : C} {P : PtCat X} (hP : IsStablyStrongPoint P) :
    IsStrongPoint P :=
  (hP (𝟙 X)).of_iso (pullbackIdIso P)

/-- Pulling back a stably strong point `P : PtCat X` along `g : E ⟶ X` yields a stably strong
point over `E`. -/
lemma IsStablyStrongPoint.pullback {X E : C} {P : PtCat X} (hP : IsStablyStrongPoint P)
    (g : E ⟶ X) : IsStablyStrongPoint ((PtCat.pullback g).obj P) :=
  fun _ f ↦ (hP (f ≫ g)).of_iso (pullbackCompIso f g P).symm

/-- Being a stably strong point is invariant under isomorphism in `PtCat X`. -/
lemma IsStablyStrongPoint.of_iso {X : C} {P Q : PtCat X} (e : P ≅ Q)
    (hP : IsStablyStrongPoint P) : IsStablyStrongPoint Q :=
  fun _ g ↦ (hP g).of_iso ((PtCat.pullback g).mapIso e)

end StablyStrongPoints

end PaperLib.CategoryTheory
