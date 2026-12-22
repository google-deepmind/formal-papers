module

public import PaperLib.RingTheory.DerivedMorita.BoundedFgDerived.Center
public import PaperLib.RingTheory.DerivedMorita.TiltingDGModel

import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.Linear
import Mathlib.CategoryTheory.Triangulated.Subcategory
import TauCeti.Algebra.Category.ModuleCat.ForgetCorepresentable
import TauCeti.Algebra.Homology.DerivedCategory.HomFromProjective.Basic
import TauCeti.Algebra.Homology.ModuleCat.Basic
import TauCeti.CategoryTheory.Linear.LinearFunctor

/-!
# Proof of Rickard–Keller Derived Category Equivalences from a Tilting Complex

Given a tilting complex `T ∈ K^b(proj-B)` and an `R`-algebra isomorphism `φ : A ≃ₐ[R] (End T)ᵐᵒᵖ`
over an arbitrary commutative ring `R : Type w`, this module proves all three derived-category
equivalences of Rickard–Keller:

1. **Unbounded derived equivalence** (`D(Mod-A) ≌ D(Mod-B)`): transferred from
   `unboundedEquivOfTiltingBase` over the center `R₀ := Subring.center B : Type u` to
   `R`-linearity via the canonical central homomorphism `R → R₀`.
2. **Bounded derived equivalence** (`D^b(Mod-A) ≌ D^b(Mod-B)`): proved by characterizing bounded
   complexes via boundedness of shifted Hom-groups from `C[0]` (and hence from any perfect
   complex) and restricting the unbounded equivalence along `DerivedCategory.TStructure.t.bounded`.
3. **Bounded finitely generated derived equivalence** (`D^b_{fg}(Mod-A) ≌ D^b_{fg}(Mod-B)` when
   `A` and `B` are left Noetherian): proved by finite perfect approximation of objects in
   `D^b_{fg}(Mod-C)` (using finite generation of cohomology, finite biproducts of shifted `C[0]`,
   and the octahedral axiom) together with upper Hom-amplitude of perfect complexes.

## Main declarations

* `TauCeti.RickardTilting.unboundedEquivOfTilting`,
  `TauCeti.RickardTilting.unboundedEquivOfTiltingRegularIso`: the `R`-linear triangulated
  unbounded derived equivalence `D(Mod-A) ≌ D(Mod-B)` sending `A[0]` to `T`.
* `TauCeti.RickardTilting.restrictLinearTriangulatedEquivalence`: generic full-subcategory
  restriction of an `R`-linear triangulated equivalence.
* `TauCeti.RickardTilting.rickardKeller_derivedCategoryEquivalences_of_tilting_proof`: complete
  proof under standard Lean axioms of
  `TauCeti.rickardKeller_derivedCategoryEquivalences_of_tilting`.

## References

* Yanbo Li, Zeren Zheng, *Derivations and Hochschild cohomology of zigzag algebras*,
  arXiv:2303.00349 (2023) (source licensed under CC BY 4.0).
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
  CategoryTheory.Triangulated MulOpposite ZeroObject
open PaperLib.Triangulated (LinearTriangulatedEquivalence)
open scoped ModuleCat.Algebra

namespace TauCeti.RickardTilting
open PaperLib.RingTheory.Morita

universe w w₁ w₂ u u₁ u₂ v₁ v₂

/-! ### Section 1: Scalar Transfer from `Subring.center B` to Arbitrary `R : Type w` -/

section ScalarTransfer

@[instance_reducible]
private def algebraOfSubringCenter (B : Type u) [Ring B] : Algebra (Subring.center B) B where
  algebraMap := (Subring.center B).subtype
  commutes' z b := (Subring.mem_center_iff.mp z.property b).symm
  smul_def' _ _ := rfl

private lemma algebraMap_end_eq_subringCenter_apply
    {Z : Type w} [CommRing Z] {B : Type u} [Ring B] [Algebra Z B]
    (T : HomotopyCategory.Bounded (finiteProjectiveModules B).FullSubcategory) (z : Z) :
    algebraMap Z (End T) z =
      (subringCenterToBoundedProjectiveEndCenterRingHom B T
        ⟨algebraMap Z B z, Subring.mem_center_iff.mpr fun b ↦ (Algebra.commutes z b).symm⟩ :
        End T) := by
  apply End.ext
  rw [subringCenterToBoundedProjectiveEndCenterRingHom_coe_apply_asHom,
    centerToBoundedProjectiveCatCenterRingHom_apply_app, Algebra.algebraMap_eq_smul_one,
    End.smul_asHom, End.one_asHom]
  apply ObjectProperty.hom_ext
  let c : Subring.center B :=
    ⟨algebraMap Z B z, Subring.mem_center_iff.mpr fun b ↦ (Algebra.commutes z b).symm⟩
  change z • (HomotopyCategory.quotient _ _).map (𝟙 T.obj.as) =
    c • (HomotopyCategory.quotient _ _).map (𝟙 T.obj.as)
  have hcm : z • 𝟙 T.obj.as = c • 𝟙 T.obj.as := by
    apply HomologicalComplex.hom_ext; intro n; apply ObjectProperty.hom_ext
    exact ModuleCat.hom_ext <| LinearMap.ext fun x ↦ (algebraMap_smul B z x).symm
  rw [← CategoryTheory.Functor.map_smul, ← CategoryTheory.Functor.map_smul, hcm]

private lemma algebraMap_endOp_eq_op_subringCenter_apply
    {Z : Type w} [CommRing Z] {B : Type u} [Ring B] [Algebra Z B]
    (T : HomotopyCategory.Bounded (finiteProjectiveModules B).FullSubcategory) (z : Z) :
    algebraMap Z (End T)ᵐᵒᵖ z =
      MulOpposite.op (subringCenterToBoundedProjectiveEndCenterRingHom B T
        ⟨algebraMap Z B z, Subring.mem_center_iff.mpr fun b ↦ (Algebra.commutes z b).symm⟩ :
        End T) :=
  MulOpposite.unop_injective (by simpa using algebraMap_end_eq_subringCenter_apply T z)

@[instance_reducible]
private noncomputable def algebraCenterOnDomain
    (R : Type w) [CommRing R] {A B : Type u} [Ring A] [Ring B] [Algebra R A] [Algebra R B]
    (T : HomotopyCategory.Bounded (finiteProjectiveModules B).FullSubcategory)
    (φ : A ≃ₐ[R] (End T)ᵐᵒᵖ) :
    Algebra (Subring.center B) A :=
  let _ : Algebra (Subring.center B) B := algebraOfSubringCenter B
  let f : Subring.center B →+* A :=
    φ.symm.toRingHom.comp (algebraMap (Subring.center B) (End T)ᵐᵒᵖ)
  { toSMul := ⟨fun z a ↦ f z * a⟩
    algebraMap := f
    commutes' := fun z a ↦ φ.injective (by
      rw [map_mul, map_mul]
      change φ (φ.symm (algebraMap (Subring.center B) (End T)ᵐᵒᵖ z)) * φ a =
        φ a * φ (φ.symm (algebraMap (Subring.center B) (End T)ᵐᵒᵖ z))
      rw [φ.apply_symm_apply]
      exact Algebra.commutes z (φ a))
    smul_def' := fun _ _ ↦ rfl }

private noncomputable def tiltingAlgEquivCenter
    (R : Type w) [CommRing R] {A B : Type u} [Ring A] [Ring B] [Algebra R A] [Algebra R B]
    (T : HomotopyCategory.Bounded (finiteProjectiveModules B).FullSubcategory)
    (φ : A ≃ₐ[R] (End T)ᵐᵒᵖ) :
    let _ : Algebra (Subring.center B) B := algebraOfSubringCenter B
    let _ : Algebra (Subring.center B) A := algebraCenterOnDomain R T φ
    A ≃ₐ[Subring.center B] (End T)ᵐᵒᵖ :=
  let _ : Algebra (Subring.center B) B := algebraOfSubringCenter B
  let _ : Algebra (Subring.center B) A := algebraCenterOnDomain R T φ
  AlgEquiv.ofCommutes φ.toRingEquiv fun z ↦
    φ.apply_symm_apply (algebraMap (Subring.center B) (End T)ᵐᵒᵖ z)

private lemma smul_derivedCategory_eq_of_algebraMap
    {R : Type w} [CommRing R] {R₀ : Type u} [CommRing R₀]
    {C : Type u} [Ring C] [Algebra R C] [Algebra R₀ C]
    [HasDerivedCategory.{w₁} (ModuleCat.{u} C)]
    (r : R) (r₀ : R₀) (hr : algebraMap R C r = algebraMap R₀ C r₀)
    {X Y : DerivedCategory (ModuleCat.{u} C)} (f : X ⟶ Y) :
    r • f = r₀ • f := by
  have hid : r • 𝟙 X = r₀ • 𝟙 X := by
    let K := DerivedCategory.Q.objPreimage X
    let e : DerivedCategory.Q.obj K ≅ X := DerivedCategory.Q.objObjPreimageIso X
    have hK : r • 𝟙 K = r₀ • 𝟙 K := by
      apply HomologicalComplex.hom_ext; intro n
      exact ModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
        change r • x = r₀ • x
        rw [← algebraMap_smul C r x, ← algebraMap_smul C r₀ x, hr]
    have hQK : r • 𝟙 (DerivedCategory.Q.obj K) = r₀ • 𝟙 (DerivedCategory.Q.obj K) := by
      rw [← DerivedCategory.Q.map_id, ← Functor.map_smul, ← Functor.map_smul, hK]
    calc
      r • 𝟙 X = r • (e.inv ≫ 𝟙 (DerivedCategory.Q.obj K) ≫ e.hom) := by
          rw [Category.id_comp, Iso.inv_hom_id]
      _ = e.inv ≫ (r • 𝟙 (DerivedCategory.Q.obj K)) ≫ e.hom := by
          rw [← Linear.comp_smul, ← Linear.smul_comp]
      _ = e.inv ≫ (r₀ • 𝟙 (DerivedCategory.Q.obj K)) ≫ e.hom := by rw [hQK]
      _ = r₀ • (e.inv ≫ 𝟙 (DerivedCategory.Q.obj K) ≫ e.hom) := by
          rw [Linear.smul_comp, Linear.comp_smul]
      _ = r₀ • 𝟙 X := by rw [Category.id_comp, Iso.inv_hom_id]
  calc
    r • f = r • (𝟙 X ≫ f) := by rw [Category.id_comp]
    _ = (r • 𝟙 X) ≫ f := by rw [Linear.smul_comp]
    _ = (r₀ • 𝟙 X) ≫ f := by rw [hid]
    _ = r₀ • (𝟙 X ≫ f) := by rw [Linear.smul_comp]
    _ = r₀ • f := by rw [Category.id_comp]

section DerivedTensorEquiv

attribute [local implicit_reducible] ForgetEnrichment dgClosedToHomotopy
  DGHomotopyCategory.of DGHomotopyCategory.underlying

private theorem iso_conj_trans₃ {𝒞 : Type*} [Category* 𝒞] {W X Y Z : 𝒞}
    (e0 : W ≅ X) (e1 : X ≅ Y) (e2 : Y ≅ Z) (u : W ⟶ W) :
    (e0 ≪≫ e1 ≪≫ e2).inv ≫ u ≫ (e0 ≪≫ e1 ≪≫ e2).hom =
      e2.inv ≫ (e1.inv ≫ (e0.inv ≫ u ≫ e0.hom) ≫ e1.hom) ≫ e2.hom := by
  simp only [Iso.trans_inv, Iso.trans_hom, Category.assoc]

private theorem functor_map_comp₃ {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟] (F : 𝒞 ⥤ 𝒟)
    {W X Y Z : 𝒞} (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) :
    F.map f ≫ F.map g ≫ F.map h = F.map (f ≫ g ≫ h) := by
  simp only [Functor.map_comp]

private lemma closedHom_freeTensorBimoduleClosedIso_conj_eq
    {R₀ : Type u} [CommRing R₀] {Γ C : Type u} [Ring Γ] [Algebra R₀ Γ]
    {𝒢 : ℤ → Submodule R₀ Γ} [GradedAlgebra 𝒢] {dΓ : Γ →ₗ[R₀] Γ} (hΓ : IsDGAlgebra 𝒢 dΓ)
    [Ring C] [Algebra R₀ C]
    (X : DGBimoduleCat.{u, u, u, u} hΓ (DGDerivedCompare.trivialOpDGAlgebra R₀ C))
    (z : (DGKProjective.freeObj hΓ).toDG.isDGRightModule.cyclesDeg 0)
    {u v : X} (huv : u = v) :
    CurvedDGRightModuleCat.closedHom
        ((DGKeller.freeTensorBimoduleClosedIso X).inv ≫
          (DGKeller.tensorBimoduleClosedFunctor X).map
            (DGKProjective.closedHomFromFree hΓ (DGKProjective.freeObj hΓ) z) ≫
          (DGKeller.freeTensorBimoduleClosedIso X).hom) u =
      @SMul.smul Γ X X.moduleLeft.toSMul z.val.val v := by
  subst huv
  exact DGKeller.closedHom_freeTensorBimoduleClosedIso_conj X z u

private lemma cochain_comp₃_f_hom_apply {C : Type u} [Ring C]
    {K L M N : CochainComplex (ModuleCat.{u} C) ℤ}
    (f : K ⟶ L) (g : L ⟶ M) (h : M ⟶ N) (p : ℤ) (x : K.X p) :
    (((f ≫ g ≫ h).f p).hom x) = (h.f p).hom ((g.f p).hom ((f.f p).hom x)) := by
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, ModuleCat.hom_comp,
    ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply]

private lemma dgEndActLinearMap_of_mem_grading_zero
    {R₀ : Type u} [CommRing R₀] {B : Type u} [Ring B] [Algebra R₀ B]
    (P : CochainComplex (ModuleCat.{u} B) ℤ)
    (g : DGEnd R₀ P) (hg : g ∈ DGEnd.grading R₀ P 0)
    (p : ℤ) (x : P.X p) :
    (DGTilting.dgEndActLinearMap (R₀ := R₀) P g
      (DirectSum.of (fun r ↦ DGDerivedCompare.AsOpRight R₀ B (P.X r)) p ⟨x⟩) p).val =
      ((g 0 : CochainComplex.HomComplex.Cochain P P 0).v p p (add_zero p)).hom x := by
  obtain ⟨f₀, hf₀_eq⟩ := DGEnd.mem_grading_iff.mp hg
  rw [← hf₀_eq, DGTilting.dgEndActLinearMap_lof_of P 0 p f₀ ⟨x⟩,
    DirectSum.lof_eq_of, DirectSum.of_eq_same]
  have hval : ∀ (r : ℤ) (hr : r = p) (hpr : p + 0 = r),
      ((DirectSum.of (fun n ↦ DGDerivedCompare.AsOpRight R₀ B (P.X n)) r
        ⟨((f₀ : CochainComplex.HomComplex.Cochain P P 0).v p r hpr).hom x⟩) p).val =
      ((f₀ : CochainComplex.HomComplex.Cochain P P 0).v p p (add_zero p)).hom x := by
    intro r hr hpr; subst hr; rw [DirectSum.of_eq_same]
  exact hval (p + 0) (add_zero p) rfl

private lemma derivedTensorBimoduleP_smul_eq
    {R₀ : Type u} [CommRing R₀] {B : Type u} [Ring B] [Algebra R₀ B]
    (T : HomotopyCategory.Bounded (finiteProjectiveModules B).FullSubcategory)
    (z : (DGKProjective.freeObj
      (DGTilting.tiltingDGEnd_isDGAlgebra R₀ T)).toDG.isDGRightModule.cyclesDeg 0)
    (p : ℤ) (x : (DGTilting.tiltingRepComplex T).X p) :
    let X := DGTilting.tiltingBimoduleP (R₀ := R₀) T
    let P := DGTilting.tiltingRepComplex T
    (DGDerivedCompare.ofCochainCarrier P
      (@SMul.smul (DGTilting.tiltingDGEnd R₀ T) X X.moduleLeft.toSMul z.val.val
        (DirectSum.of (fun r ↦ DGDerivedCompare.AsOpRight R₀ B (P.X r)) p ⟨x⟩ : X)) p).val =
      ((DGTilting.tiltingDGEndDegreeZeroHom (R₀ := R₀) z.val.val).f p).hom x := by
  intro X P
  let hΓ := DGTilting.tiltingDGEnd_isDGAlgebra R₀ T
  have hz_deg : (z.val.val : DGEnd R₀ P) ∈ DGEnd.grading R₀ P 0 :=
    (Subalgebra.mem_grading_iff _ _).mp (DGTilting.freeObj_cyclesDeg_zero_mem_grading hΓ z)
  refine (dgEndActLinearMap_of_mem_grading_zero P (z.val.val : DGEnd R₀ P) hz_deg p x).trans ?_
  exact (congrArg (fun φ ↦ φ.hom x)
    (cochainHomLinearEquivDGCycles_symm_apply_f R₀
      ⟨(z.val.val : DGEnd R₀ P) 0,
        DGTilting.tiltingDGEnd_coeff_zero_mem_dgCycles z.val.val⟩ p)).symm

private lemma derivedTensorBimoduleP_cochain_eq
    {R₀ : Type u} [CommRing R₀] {B : Type u} [Ring B] [Algebra R₀ B]
    (T : HomotopyCategory.Bounded (finiteProjectiveModules B).FullSubcategory)
    (z : (DGKProjective.freeObj
      (DGTilting.tiltingDGEnd_isDGAlgebra R₀ T)).toDG.isDGRightModule.cyclesDeg 0) :
    let hΓ := DGTilting.tiltingDGEnd_isDGAlgebra R₀ T
    let X := DGTilting.tiltingBimoduleP (R₀ := R₀) T
    let P := DGTilting.tiltingRepComplex T
    let isoP : DGDerivedCompare.toCochainObj X.toDGRightModuleCat.toCurved ≅ P :=
      DGDerivedCompare.toCochainObjOfCochainObjIso (R₀ := R₀) P
    let ψ := (DGKeller.freeTensorBimoduleClosedIso X).inv ≫
      (DGKeller.tensorBimoduleClosedFunctor X).map
        (DGKProjective.closedHomFromFree hΓ (DGKProjective.freeObj hΓ) z) ≫
      (DGKeller.freeTensorBimoduleClosedIso X).hom
    isoP.inv ≫ DGDerivedCompare.toCochainMap ψ ≫ isoP.hom =
      DGTilting.tiltingDGEndDegreeZeroHom (R₀ := R₀) z.val.val := by
  intro hΓ X P isoP ψ
  apply HomologicalComplex.hom_ext; intro p
  refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
  refine (cochain_comp₃_f_hom_apply isoP.inv (DGDerivedCompare.toCochainMap ψ) isoP.hom
    p x).trans ?_
  have hhom : ∀ y : (DGDerivedCompare.toCochainObj X.toDGRightModuleCat.toCurved).X p,
      (isoP.hom.f p).hom y =
        (DGDerivedCompare.ofCochainCarrier P (DGDerivedCompare.toCochainVal y) p).val :=
    fun _ ↦ rfl
  have hinv : (DGDerivedCompare.toCochainVal ((isoP.inv.f p).hom x) : X) =
      (DirectSum.of (fun r ↦ DGDerivedCompare.AsOpRight R₀ B (P.X r)) p ⟨x⟩ : X) :=
    DGTilting.toCochainVal_toCochainObjOfCochainObjIso_inv P p x
  have h1 : (isoP.hom.f p).hom
        (((DGDerivedCompare.toCochainMap ψ).f p).hom ((isoP.inv.f p).hom x)) =
      (DGDerivedCompare.ofCochainCarrier P
        (CurvedDGRightModuleCat.closedHom ψ
          (DGDerivedCompare.toCochainVal ((isoP.inv.f p).hom x))) p).val :=
    (hhom _).trans (congrArg (fun u ↦ (DGDerivedCompare.ofCochainCarrier P u p).val)
      (DGDerivedCompare.toCochainVal_toCochainMap ψ p ((isoP.inv.f p).hom x)))
  have h2 : CurvedDGRightModuleCat.closedHom ψ
        (DGDerivedCompare.toCochainVal ((isoP.inv.f p).hom x)) =
      @SMul.smul (DGTilting.tiltingDGEnd R₀ T) X X.moduleLeft.toSMul z.val.val
        (DirectSum.of (fun r ↦ DGDerivedCompare.AsOpRight R₀ B (P.X r)) p ⟨x⟩ : X) :=
    closedHom_freeTensorBimoduleClosedIso_conj_eq hΓ X z hinv
  exact h1.trans ((congrArg (fun u ↦ (DGDerivedCompare.ofCochainCarrier P u p).val) h2).trans
    (derivedTensorBimoduleP_smul_eq T z p x))

private lemma derivedTensorBimoduleP_map_conj
    {R₀ : Type u} [CommRing R₀] {B : Type u} [Ring B] [Algebra R₀ B]
    [HasDerivedCategory.{w₂} (ModuleCat.{u} B)]
    (T : HomotopyCategory.Bounded (finiteProjectiveModules B).FullSubcategory)
    (z : (DGKProjective.freeObj
      (DGTilting.tiltingDGEnd_isDGAlgebra R₀ T)).toDG.isDGRightModule.cyclesDeg 0) :
    let hΓ := DGTilting.tiltingDGEnd_isDGAlgebra R₀ T
    let X := DGTilting.tiltingBimoduleP (R₀ := R₀) T
    let F := DGKeller.derivedTensorFunctor X
    let G := DGKProjective.freeKProjectiveObj hΓ
    let eFG : F.obj G ≅ (boundedProjectiveToDerived B).obj T :=
      DGTilting.derivedTensorBimodulePFreeIso (R₀ := R₀) T
    eFG.inv ≫
        F.map (ObjectProperty.homMk (X := G) (Y := G) ((dgClosedToHomotopy R₀).map
          (DGKProjective.closedHomFromFree hΓ (DGKProjective.freeObj hΓ) z))) ≫
        eFG.hom =
      (boundedProjectiveToDerived B).map
        (DGTilting.tiltingDGEndToEndAlgHom R₀ T z.val.val).asHom := by
  intro hΓ X F G eFG
  rw [DGTilting.boundedProjectiveToDerived_map_tiltingDGEndToEndAlgHom]
  let P := DGTilting.tiltingRepComplex T
  let isoP : DGDerivedCompare.toCochainObj X.toDGRightModuleCat.toCurved ≅ P :=
    DGDerivedCompare.toCochainObjOfCochainObjIso (R₀ := R₀) P
  let e0 : F.obj G ≅ (DGDerivedCompare.toCochainFunctor R₀ B ⋙ DerivedCategory.Q).obj
      (ForgetEnrichment.of _ X.toDGRightModuleCat.toCurved) :=
    DGKeller.derivedTensorFunctorFreeIso X ≪≫
      (DGDerivedCompare.dgClosedCompToDerivedIso R₀ B).app
        (ForgetEnrichment.of _ X.toDGRightModuleCat.toCurved)
  let eC : (DGDerivedCompare.toCochainFunctor R₀ B ⋙ DerivedCategory.Q).obj
      (ForgetEnrichment.of _ X.toDGRightModuleCat.toCurved) ≅ DerivedCategory.Q.obj P :=
    DerivedCategory.Q.mapIso isoP
  have heFG_eq : eFG = e0 ≪≫ eC ≪≫ DGTilting.tiltingRepDerivedIso T :=
    Iso.ext (by
      change (DGKeller.derivedTensorFunctorFreeIso X).hom ≫
          ((DGDerivedCompare.dgClosedCompToDerivedIso R₀ B).hom.app _ ≫
            (eC.hom ≫ (DGTilting.tiltingRepDerivedIso T).hom)) = _
      exact (Category.assoc _ _ _).symm)
  refine (congrArg (fun e : F.obj G ≅ (boundedProjectiveToDerived B).obj T ↦
    e.inv ≫ F.map _ ≫ e.hom) heFG_eq).trans
    ((iso_conj_trans₃ e0 eC (DGTilting.tiltingRepDerivedIso T) _).trans ?_)
  refine congrArg (fun u ↦ (DGTilting.tiltingRepDerivedIso T).inv ≫ u ≫
    (DGTilting.tiltingRepDerivedIso T).hom) ?_
  let ψ := (DGKeller.freeTensorBimoduleClosedIso X).inv ≫
    (DGKeller.tensorBimoduleClosedFunctor X).map
      (DGKProjective.closedHomFromFree hΓ (DGKProjective.freeObj hΓ) z) ≫
    (DGKeller.freeTensorBimoduleClosedIso X).hom
  have hconj : e0.inv ≫ F.map (ObjectProperty.homMk (X := G) (Y := G)
        ((dgClosedToHomotopy R₀).map
          (DGKProjective.closedHomFromFree hΓ (DGKProjective.freeObj hΓ) z))) ≫ e0.hom =
      DerivedCategory.Q.map (DGDerivedCompare.toCochainMap ψ) :=
    DGTilting.derivedTensorFunctor_map_freeEnd_conj X
      (DGKProjective.closedHomFromFree hΓ (DGKProjective.freeObj hΓ) z)
  refine (congrArg (fun u ↦ eC.inv ≫ u ≫ eC.hom) hconj).trans ?_
  change DerivedCategory.Q.map isoP.inv ≫
    DerivedCategory.Q.map (DGDerivedCompare.toCochainMap ψ) ≫
    DerivedCategory.Q.map isoP.hom = _
  exact (functor_map_comp₃ DerivedCategory.Q isoP.inv
    (DGDerivedCompare.toCochainMap ψ) isoP.hom).trans
    (congrArg DerivedCategory.Q.map (derivedTensorBimoduleP_cochain_eq T z))

private theorem isEquivalence_derivedTensorBimoduleP
    {R₀ : Type u} [CommRing R₀] {B : Type u} [Ring B] [Algebra R₀ B]
    [HasDerivedCategory.{w₂} (ModuleCat.{u} B)]
    (T : HomotopyCategory.Bounded (finiteProjectiveModules B).FullSubcategory)
    (hT : IsTilting T) :
    (DGKeller.derivedTensorFunctor (DGTilting.tiltingBimoduleP (R₀ := R₀) T)).IsEquivalence := by
  let hΓ := DGTilting.tiltingDGEnd_isDGAlgebra R₀ T
  let X := DGTilting.tiltingBimoduleP (R₀ := R₀) T
  let F := DGKeller.derivedTensorFunctor X
  let G := DGKProjective.freeKProjectiveObj hΓ
  let eFG : F.obj G ≅ (boundedProjectiveToDerived B).obj T :=
    DGTilting.derivedTensorBimodulePFreeIso (R₀ := R₀) T
  have hPreG : IsPretilting G :=
    DGKProjective.isPretilting_freeKProjectiveObj hΓ fun p hp ↦
      DGTilting.cohomologyGrading_tiltingDGEnd_eq_bot_of_ne_zero T hT.isPretilting hp
  have hPreFG : IsPretilting (F.obj G) := by
    rw [isPretilting_iff_of_iso eFG]
    exact (isPretilting_map_iff (boundedProjectiveToDerived B) T).mpr hT.isPretilting
  have h0Bij : Function.Bijective (F.map : (G ⟶ G) → (F.obj G ⟶ F.obj G)) := by
    let eEnd : (G ⟶ G) ≃ End T := DGTilting.freeKProjectiveEndEquivEnd (R₀ := R₀) T
    let eTar : (F.obj G ⟶ F.obj G) ≃
        ((boundedProjectiveToDerived B).obj T ⟶ (boundedProjectiveToDerived B).obj T) :=
      Iso.homCongr eFG eFG
    let eMap : End T →
        ((boundedProjectiveToDerived B).obj T ⟶ (boundedProjectiveToDerived B).obj T) :=
      fun e ↦ (boundedProjectiveToDerived B).map e.asHom
    have heMap_bij : Function.Bijective eMap :=
      (boundedProjectiveToDerived_map_bijective T T).comp
        ⟨fun _ _ h ↦ End.ext h, fun f ↦ ⟨End.of f, rfl⟩⟩
    have hsq : eTar ∘ (F.map : (G ⟶ G) → (F.obj G ⟶ F.obj G)) = eMap ∘ eEnd := by
      ext f
      obtain ⟨z, hf_eq⟩ := DGTilting.freeKProjective_hom_eq_closedHomFromFree hΓ f
      refine (congrArg (fun g ↦ eTar (F.map g)) hf_eq).trans ?_
      refine (derivedTensorBimoduleP_map_conj T z).trans ?_
      exact congrArg eMap
        ((DGTilting.freeKProjectiveEndEquivEnd_closedHomFromFree (R₀ := R₀) T z).symm.trans
          (congrArg eEnd hf_eq.symm))
    exact (Function.Bijective.of_comp_iff' eTar.bijective _).mp
      (by rw [hsq]; exact heMap_bij.comp eEnd.bijective)
  have hHom : F.IsShiftedHomBijective G G :=
    (F.isShiftedHomBijective_iff_map_bijective_of_isPretilting hPreG hPreFG).mpr h0Bij
  have hPerf : DerivedDeRham.IsPerfect B (F.obj G) :=
    ObjectProperty.prop_of_iso (DerivedDeRham.IsPerfect B) eFG.symm
      (boundedProjectiveToDerived_obj_mem_isPerfect B T)
  have hGen : (ObjectProperty.singleton (F.obj G)).triangEnvelope
      ((DerivedCategory.singleFunctor (ModuleCat.{u} B) 0).obj (ModuleCat.of B B)) := by
    let Q_env : ObjectProperty
        (HomotopyCategory.Bounded (finiteProjectiveModules B).FullSubcategory) :=
      (ObjectProperty.singleton (F.obj G)).triangEnvelope.inverseImage
        (boundedProjectiveToDerived B)
    have : (ObjectProperty.singleton (F.obj G)).Nonempty :=
      ⟨F.obj G, (ObjectProperty.singleton_iff _ _).mpr rfl⟩
    have : Q_env.IsStableUnderRetracts := ⟨fun r hY ↦
      (ObjectProperty.singleton (F.obj G)).triangEnvelope.prop_of_retract
        (r.map (boundedProjectiveToDerived B)) hY⟩
    have hTop : (⊤ : ObjectProperty _) ≤ Q_env := by
      have hG_T := hT.generates
      rw [ObjectProperty.isClassicalTriangulatedGenerator_iff] at hG_T
      rw [← hG_T, ObjectProperty.triangEnvelope_le_iff]
      intro Y hY
      obtain rfl := (ObjectProperty.singleton_iff T Y).mp hY
      exact (ObjectProperty.singleton (F.obj G)).triangEnvelope.prop_of_iso eFG
        ((ObjectProperty.singleton (F.obj G)).le_triangEnvelope (F.obj G)
          ((ObjectProperty.singleton_iff _ _).mpr rfl))
    have hReg : Q_env (boundedProjectiveRegularGenerator B) := hTop _ trivial
    exact (ObjectProperty.singleton (F.obj G)).triangEnvelope.prop_of_iso
      ((boundedProjectiveSingleToDerivedIso B 0).app (finiteProjectiveRegularObj B)) hReg
  exact DGKeller.isEquivalence_derivedTensorFunctor X hHom hPerf hGen

private lemma derivedTensorBimoduleA_cochain_eq
    {R₀ : Type u} [CommRing R₀] {A B : Type u} [Ring A] [Ring B] [Algebra R₀ A] [Algebra R₀ B]
    (T : HomotopyCategory.Bounded (finiteProjectiveModules B).FullSubcategory)
    (φ₀ : A ≃ₐ[R₀] (End T)ᵐᵒᵖ)
    (z : (DGKProjective.freeObj
      (DGTilting.tiltingDGEnd_isDGAlgebra R₀ T)).toDG.isDGRightModule.cyclesDeg 0) :
    let hΓ := DGTilting.tiltingDGEnd_isDGAlgebra R₀ T
    let X := DGTilting.tiltingBimoduleA (R₀ := R₀) T φ₀
    let isoA : DGDerivedCompare.toCochainObj X.toDGRightModuleCat.toCurved ≅
        (CochainComplex.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A) :=
      DGDerivedCompare.toCochainObjFreeObjIso R₀ A
    let ψ := (DGKeller.freeTensorBimoduleClosedIso X).inv ≫
      (DGKeller.tensorBimoduleClosedFunctor X).map
        (DGKProjective.closedHomFromFree hΓ (DGKProjective.freeObj hΓ) z) ≫
      (DGKeller.freeTensorBimoduleClosedIso X).hom
    let a : A := φ₀.symm (op (DGTilting.tiltingDGEndToEndAlgHom R₀ T z.val.val))
    isoA.inv ≫ DGDerivedCompare.toCochainMap ψ ≫ isoA.hom =
      (CochainComplex.singleFunctor (ModuleCat.{u} A) 0).map
        (ModuleCat.ofHom (LinearMap.mulRight A a)) := by
  intro hΓ X isoA ψ a
  apply HomologicalComplex.hom_ext; intro p
  refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
  by_cases hp : p = 0
  · subst hp
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, ModuleCat.hom_comp,
      ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply]
    let eSelf := HomologicalComplex.singleObjXSelf (.up ℤ) 0 (ModuleCat.of A A)
    let c : A := eSelf.hom.hom x
    rw [show x = eSelf.inv.hom c by simp [c, eSelf]]
    have hhom : ∀ y : (DGDerivedCompare.toCochainObj X.toDGRightModuleCat.toCurved).X 0,
        (isoA.hom.f 0).hom y = eSelf.inv.hom (unop (DGDerivedCompare.toCochainVal y)) :=
      fun _ ↦ rfl
    have hinv : DGDerivedCompare.toCochainVal ((isoA.inv.f 0).hom (eSelf.inv.hom c)) =
        (op c : X.toDGRightModuleCat.toCurved.carrier) := by
      have h1 := hhom ((isoA.inv.f 0).hom (eSelf.inv.hom c))
      have h2 : (isoA.hom.f 0).hom ((isoA.inv.f 0).hom (eSelf.inv.hom c)) = eSelf.inv.hom c := by
        have h := congrArg (fun φ ↦ (φ.f 0).hom (eSelf.inv.hom c)) isoA.inv_hom_id
        simpa only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
          HomologicalComplex.id_f, ModuleCat.hom_id, LinearMap.id_apply] using h
      have h3 := congrArg eSelf.hom.hom (h1.symm.trans h2)
      have h4 : ∀ a' : A, eSelf.hom.hom (eSelf.inv.hom a') = a' :=
        LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp eSelf.inv_hom_id)
      rw [h4, h4] at h3
      exact (MulOpposite.op_unop _).symm.trans (congrArg op h3)
    have h1 : (isoA.hom.f 0).hom (((DGDerivedCompare.toCochainMap ψ).f 0).hom
          ((isoA.inv.f 0).hom (eSelf.inv.hom c))) =
        eSelf.inv.hom (unop (CurvedDGRightModuleCat.closedHom ψ
          (DGDerivedCompare.toCochainVal ((isoA.inv.f 0).hom (eSelf.inv.hom c))))) :=
      (hhom _).trans (congrArg (fun u ↦ eSelf.inv.hom (unop u))
        (DGDerivedCompare.toCochainVal_toCochainMap ψ 0 ((isoA.inv.f 0).hom (eSelf.inv.hom c))))
    have h2 : CurvedDGRightModuleCat.closedHom ψ
          (DGDerivedCompare.toCochainVal ((isoA.inv.f 0).hom (eSelf.inv.hom c))) =
        @SMul.smul (DGTilting.tiltingDGEnd R₀ T) X X.moduleLeft.toSMul z.val.val (op c : X) :=
      closedHom_freeTensorBimoduleClosedIso_conj_eq hΓ X z hinv
    have hact : unop ((@SMul.smul (DGTilting.tiltingDGEnd R₀ T) X X.moduleLeft.toSMul z.val.val
          (op c : X) : X) : Aᵐᵒᵖ) = c * a := by
      change unop (op a * op c) = c * a; rw [← op_mul]; rfl
    refine h1.trans ((congrArg (fun u ↦ eSelf.inv.hom (unop u)) h2).trans ?_)
    rw [hact]
    have h := congrArg (fun φ ↦ φ.hom (eSelf.inv.hom c))
      (HomologicalComplex.single_map_f_self (.up ℤ) 0
        (ModuleCat.ofHom (LinearMap.mulRight A a)))
    exact (by simpa [eSelf] using h : _ = eSelf.inv.hom (c * a)).symm
  · exact (ModuleCat.subsingleton_of_isZero
      (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 (ModuleCat.of A A) p hp)).elim _ _

private theorem isEquivalence_derivedTensorBimoduleA
    {R₀ : Type u} [CommRing R₀] {A B : Type u} [Ring A] [Ring B] [Algebra R₀ A] [Algebra R₀ B]
    [HasDerivedCategory.{w₁} (ModuleCat.{u} A)]
    (T : HomotopyCategory.Bounded (finiteProjectiveModules B).FullSubcategory)
    (hT : IsPretilting T) (φ₀ : A ≃ₐ[R₀] (End T)ᵐᵒᵖ) :
    (DGKeller.derivedTensorFunctor (DGTilting.tiltingBimoduleA (R₀ := R₀) T φ₀)).IsEquivalence := by
  let hΓ := DGTilting.tiltingDGEnd_isDGAlgebra R₀ T
  let X := DGTilting.tiltingBimoduleA (R₀ := R₀) T φ₀
  let F := DGKeller.derivedTensorFunctor X
  let G := DGKProjective.freeKProjectiveObj hΓ
  let A0 := (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A)
  let eFG : F.obj G ≅ A0 := DGTilting.derivedTensorBimoduleAFreeIso (R₀ := R₀) T φ₀
  have hPreG : IsPretilting G :=
    DGKProjective.isPretilting_freeKProjectiveObj hΓ fun p hp ↦
      DGTilting.cohomologyGrading_tiltingDGEnd_eq_bot_of_ne_zero T hT hp
  have hPreA0 : IsPretilting A0 :=
    (isPretilting_map_iff (ObjectProperty.ι (DerivedDeRham.IsPerfect A))
      (perfectRegularGenerator A)).mpr (isPretilting_perfectRegularGenerator A)
  have hPreFG : IsPretilting (F.obj G) := (isPretilting_iff_of_iso eFG).mpr hPreA0
  have h0Bij : Function.Bijective (F.map : (G ⟶ G) → (F.obj G ⟶ F.obj G)) := by
    let eEndA : End T ≃ A :=
      ⟨fun e ↦ φ₀.symm (op e), fun a ↦ unop (φ₀ a), fun e ↦ by simp, fun a ↦ by simp⟩
    let eSrc : (G ⟶ G) ≃ A := (DGTilting.freeKProjectiveEndEquivEnd (R₀ := R₀) T).trans eEndA
    let eTar : (F.obj G ⟶ F.obj G) ≃ (A0 ⟶ A0) := Iso.homCongr eFG eFG
    let eMul : A → (A0 ⟶ A0) := fun a ↦
      (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).map
        (ModuleCat.ofHom (LinearMap.mulRight A a))
    have heMul_bij : Function.Bijective eMul := by
      let ff := Functor.FullyFaithful.ofFullyFaithful
        (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0)
      let eR : A ≃ (ModuleCat.of A A ⟶ ModuleCat.of A A) :=
        { toFun := fun a ↦ ModuleCat.ofHom (LinearMap.mulRight A a)
          invFun := fun f ↦ f.hom 1
          left_inv := fun a ↦ one_mul a
          right_inv := fun f ↦ ModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
            change x * f.hom 1 = f.hom x
            rw [← smul_eq_mul, ← LinearMap.map_smul, smul_eq_mul, mul_one] }
      exact (ff.homEquiv.trans (Equiv.refl _)).bijective.comp eR.bijective
    have hsq : eTar ∘ (F.map : (G ⟶ G) → (F.obj G ⟶ F.obj G)) = eMul ∘ eSrc := by
      ext f
      obtain ⟨z, hf_eq⟩ := DGTilting.freeKProjective_hom_eq_closedHomFromFree hΓ f
      rw [Function.comp_apply, Function.comp_apply, hf_eq,
        show eSrc _ = φ₀.symm (op (DGTilting.tiltingDGEndToEndAlgHom R₀ T z.val.val)) from
          congrArg eEndA (DGTilting.freeKProjectiveEndEquivEnd_closedHomFromFree (R₀ := R₀) T z)]
      let a : A := φ₀.symm (op (DGTilting.tiltingDGEndToEndAlgHom R₀ T z.val.val))
      let isoA : DGDerivedCompare.toCochainObj X.toDGRightModuleCat.toCurved ≅
          (CochainComplex.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A) :=
        DGDerivedCompare.toCochainObjFreeObjIso R₀ A
      let e0 : F.obj G ≅ (DGDerivedCompare.toCochainFunctor R₀ A ⋙ DerivedCategory.Q).obj
          (ForgetEnrichment.of _ X.toDGRightModuleCat.toCurved) :=
        DGKeller.derivedTensorFunctorFreeIso X ≪≫
          (DGDerivedCompare.dgClosedCompToDerivedIso R₀ A).app
            (ForgetEnrichment.of _ X.toDGRightModuleCat.toCurved)
      let eC : (DGDerivedCompare.toCochainFunctor R₀ A ⋙ DerivedCategory.Q).obj
          (ForgetEnrichment.of _ X.toDGRightModuleCat.toCurved) ≅
          DerivedCategory.Q.obj ((CochainComplex.singleFunctor (ModuleCat.{u} A) 0).obj
            (ModuleCat.of A A)) :=
        DerivedCategory.Q.mapIso isoA
      let eS : DerivedCategory.Q.obj ((CochainComplex.singleFunctor (ModuleCat.{u} A) 0).obj
          (ModuleCat.of A A)) ≅ A0 :=
        (DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{u} A) 0).symm.app (ModuleCat.of A A)
      have heFG_eq : eFG = e0 ≪≫ eC ≪≫ eS :=
        Iso.ext (by
          change (DGKeller.derivedTensorFunctorFreeIso X).hom ≫
              ((DGDerivedCompare.dgClosedCompToDerivedIso R₀ A).hom.app _ ≫ (eC.hom ≫ eS.hom)) = _
          exact (Category.assoc _ _ _).symm)
      change eFG.inv ≫ F.map _ ≫ eFG.hom =
        (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).map
          (ModuleCat.ofHom (LinearMap.mulRight A a))
      have hS_nat : eS.inv ≫
          DerivedCategory.Q.map ((CochainComplex.singleFunctor (ModuleCat.{u} A) 0).map
            (ModuleCat.ofHom (LinearMap.mulRight A a))) ≫ eS.hom =
        (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).map
          (ModuleCat.ofHom (LinearMap.mulRight A a)) := by
        have hnat := (DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{u} A) 0).inv.naturality
          (ModuleCat.ofHom (LinearMap.mulRight A a))
        dsimp only [Functor.comp_map] at hnat
        rw [Iso.inv_comp_eq]; simpa [eS] using hnat
      rw [← hS_nat]
      refine (congrArg (fun e : F.obj G ≅ A0 ↦ e.inv ≫ F.map _ ≫ e.hom) heFG_eq).trans
        ((iso_conj_trans₃ e0 eC eS _).trans ?_)
      refine congrArg (fun u ↦ eS.inv ≫ u ≫ eS.hom) ?_
      let ψ := (DGKeller.freeTensorBimoduleClosedIso X).inv ≫
        (DGKeller.tensorBimoduleClosedFunctor X).map
          (DGKProjective.closedHomFromFree hΓ (DGKProjective.freeObj hΓ) z) ≫
        (DGKeller.freeTensorBimoduleClosedIso X).hom
      have hconj : e0.inv ≫ F.map (ObjectProperty.homMk (X := G) (Y := G)
            ((dgClosedToHomotopy R₀).map
              (DGKProjective.closedHomFromFree hΓ (DGKProjective.freeObj hΓ) z))) ≫ e0.hom =
          DerivedCategory.Q.map (DGDerivedCompare.toCochainMap ψ) :=
        DGTilting.derivedTensorFunctor_map_freeEnd_conj X
          (DGKProjective.closedHomFromFree hΓ (DGKProjective.freeObj hΓ) z)
      refine (congrArg (fun u ↦ eC.inv ≫ u ≫ eC.hom) hconj).trans ?_
      change DerivedCategory.Q.map isoA.inv ≫
        DerivedCategory.Q.map (DGDerivedCompare.toCochainMap ψ) ≫
        DerivedCategory.Q.map isoA.hom = _
      exact (functor_map_comp₃ DerivedCategory.Q isoA.inv
        (DGDerivedCompare.toCochainMap ψ) isoA.hom).trans
        (congrArg DerivedCategory.Q.map (derivedTensorBimoduleA_cochain_eq T φ₀ z))
    exact (Function.Bijective.of_comp_iff' eTar.bijective _).mp
      (by rw [hsq]; exact heMul_bij.comp eSrc.bijective)
  have hHom : F.IsShiftedHomBijective G G :=
    (F.isShiftedHomBijective_iff_map_bijective_of_isPretilting hPreG hPreFG).mpr h0Bij
  have hPerf : DerivedDeRham.IsPerfect A (F.obj G) :=
    ObjectProperty.prop_of_iso (DerivedDeRham.IsPerfect A) eFG.symm (by
      rw [isPerfect_eq_triangEnvelope_single_regular A]
      exact (ObjectProperty.singleton A0).le_triangEnvelope A0
        ((ObjectProperty.singleton_iff _ _).mpr rfl))
  have hGen : (ObjectProperty.singleton (F.obj G)).triangEnvelope A0 :=
    (ObjectProperty.singleton (F.obj G)).triangEnvelope.prop_of_iso eFG
      ((ObjectProperty.singleton (F.obj G)).le_triangEnvelope (F.obj G)
        ((ObjectProperty.singleton_iff _ _).mpr rfl))
  exact DGKeller.isEquivalence_derivedTensorFunctor X hHom hPerf hGen

end DerivedTensorEquiv

/-- **Keller Unbounded Derived Equivalence over `R₀ : Type u`**: a tilting complex `T ∈ K^b(proj-B)`
with `φ₀ : A ≃ₐ[R₀] (End T)ᵐᵒᵖ` induces an `R₀`-linear triangulated equivalence
`D(Mod-A) ≌ D(Mod-B)`. -/
noncomputable def unboundedEquivOfTiltingBase
    {R₀ : Type u} [CommRing R₀] {A B : Type u} [Ring A] [Ring B] [Algebra R₀ A] [Algebra R₀ B]
    [HasDerivedCategory.{w₁} (ModuleCat.{u} A)] [HasDerivedCategory.{w₂} (ModuleCat.{u} B)]
    (T : HomotopyCategory.Bounded (finiteProjectiveModules B).FullSubcategory)
    (hT : IsTilting T) (φ₀ : A ≃ₐ[R₀] (End T)ᵐᵒᵖ) :
    LinearTriangulatedEquivalence R₀
      (DerivedCategory (ModuleCat.{u} A)) (DerivedCategory (ModuleCat.{u} B)) :=
  let EA : LinearTriangulatedEquivalence R₀
      (DGKProjective.KProjectiveCat (DGTilting.tiltingDGEnd_isDGAlgebra R₀ T))
      (DerivedCategory (ModuleCat.{u} A)) :=
    { eqv := @Functor.asEquivalence _ _ _ _
        (DGKeller.derivedTensorFunctor (DGTilting.tiltingBimoduleA (R₀ := R₀) T φ₀))
        (isEquivalence_derivedTensorBimoduleA T hT.isPretilting φ₀) }
  let EP : LinearTriangulatedEquivalence R₀
      (DGKProjective.KProjectiveCat (DGTilting.tiltingDGEnd_isDGAlgebra R₀ T))
      (DerivedCategory (ModuleCat.{u} B)) :=
    { eqv := @Functor.asEquivalence _ _ _ _
        (DGKeller.derivedTensorFunctor (DGTilting.tiltingBimoduleP (R₀ := R₀) T))
        (isEquivalence_derivedTensorBimoduleP T hT) }
  EA.symm.trans EP

/-- Under `unboundedEquivOfTiltingBase`, the regular module `A[0]` maps to
`(boundedProjectiveToDerived B).obj T`. -/
noncomputable def unboundedEquivOfTiltingBaseRegularIso
    {R₀ : Type u} [CommRing R₀] {A B : Type u} [Ring A] [Ring B] [Algebra R₀ A] [Algebra R₀ B]
    [HasDerivedCategory.{w₁} (ModuleCat.{u} A)] [HasDerivedCategory.{w₂} (ModuleCat.{u} B)]
    (T : HomotopyCategory.Bounded (finiteProjectiveModules B).FullSubcategory)
    (hT : IsTilting T) (φ₀ : A ≃ₐ[R₀] (End T)ᵐᵒᵖ) :
    (unboundedEquivOfTiltingBase T hT φ₀).eqv.functor.obj
        ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A)) ≅
      (boundedProjectiveToDerived B).obj T :=
  let eqA := @Functor.asEquivalence _ _ _ _
    (DGKeller.derivedTensorFunctor (DGTilting.tiltingBimoduleA (R₀ := R₀) T φ₀))
    (isEquivalence_derivedTensorBimoduleA T hT.isPretilting φ₀)
  let G := DGKProjective.freeKProjectiveObj (DGTilting.tiltingDGEnd_isDGAlgebra R₀ T)
  (DGKeller.derivedTensorFunctor (DGTilting.tiltingBimoduleP (R₀ := R₀) T)).mapIso
      (eqA.inverse.mapIso (DGTilting.derivedTensorBimoduleAFreeIso T φ₀).symm ≪≫
        (eqA.unitIso.app G).symm) ≪≫
    DGTilting.derivedTensorBimodulePFreeIso T

/-- **Unbounded Derived Equivalence from a Tilting Complex over Arbitrary `R : Type w`**:
lifts `unboundedEquivOfTiltingBase` from `Subring.center B : Type u` to an
`R`-linear triangulated equivalence `D(Mod-A) ≌ D(Mod-B)`. -/
noncomputable def unboundedEquivOfTilting
    (R : Type w) [CommRing R] {A B : Type u} [Ring A] [Ring B] [Algebra R A] [Algebra R B]
    [HasDerivedCategory.{w₁} (ModuleCat.{u} A)] [HasDerivedCategory.{w₂} (ModuleCat.{u} B)]
    (T : HomotopyCategory.Bounded (finiteProjectiveModules B).FullSubcategory)
    (hT : IsTilting T) (φ : A ≃ₐ[R] (End T)ᵐᵒᵖ) :
    LinearTriangulatedEquivalence R
      (DerivedCategory (ModuleCat.{u} A)) (DerivedCategory (ModuleCat.{u} B)) :=
  let _ : Algebra (Subring.center B) B := algebraOfSubringCenter B
  let _ : Algebra (Subring.center B) A := algebraCenterOnDomain R T φ
  let φ₀ : A ≃ₐ[Subring.center B] (End T)ᵐᵒᵖ := tiltingAlgEquivCenter R T φ
  let E₀ := unboundedEquivOfTiltingBase (R₀ := Subring.center B) T hT φ₀
  { eqv := E₀.eqv
    commShift := E₀.commShift
    isTriangulated := E₀.isTriangulated
    linear :=
      { map_smul := fun {X Y} f r ↦ by
          let c : Subring.center B :=
            ⟨algebraMap R B r, Subring.mem_center_iff.mpr fun b ↦ (Algebra.commutes r b).symm⟩
          have hB : algebraMap R B r = algebraMap (Subring.center B) B c := rfl
          have hA : algebraMap R A r = algebraMap (Subring.center B) A c := φ.injective (by
            rw [φ.commutes r]
            change algebraMap R (End T)ᵐᵒᵖ r =
              φ (φ.symm (algebraMap (Subring.center B) (End T)ᵐᵒᵖ c))
            rw [φ.apply_symm_apply, algebraMap_endOp_eq_op_subringCenter_apply T r,
              algebraMap_endOp_eq_op_subringCenter_apply T c]
            rfl)
          rw [smul_derivedCategory_eq_of_algebraMap r c hA f,
            smul_derivedCategory_eq_of_algebraMap r c hB (E₀.eqv.functor.map f)]
          exact E₀.eqv.functor.map_smul c f } }

/-- Under `unboundedEquivOfTilting R T hT φ`, the regular module `A[0]` maps to
`(boundedProjectiveToDerived B).obj T`. -/
noncomputable def unboundedEquivOfTiltingRegularIso
    (R : Type w) [CommRing R] {A B : Type u} [Ring A] [Ring B] [Algebra R A] [Algebra R B]
    [HasDerivedCategory.{w₁} (ModuleCat.{u} A)] [HasDerivedCategory.{w₂} (ModuleCat.{u} B)]
    (T : HomotopyCategory.Bounded (finiteProjectiveModules B).FullSubcategory)
    (hT : IsTilting T) (φ : A ≃ₐ[R] (End T)ᵐᵒᵖ) :
    (unboundedEquivOfTilting R T hT φ).eqv.functor.obj
        ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A)) ≅
      (boundedProjectiveToDerived B).obj T :=
  let _ : Algebra (Subring.center B) B := algebraOfSubringCenter B
  let _ : Algebra (Subring.center B) A := algebraCenterOnDomain R T φ
  unboundedEquivOfTiltingBaseRegularIso (R₀ := Subring.center B) T hT
    (tiltingAlgEquivCenter R T φ)

end ScalarTransfer

/-! ### Section 2: Full-Subcategory Restriction of Linear Triangulated Equivalences -/

section Restriction

/-- Restrict an `R`-linear triangulated equivalence `E : C ≌ D` along triangulated shift-stable
full subcategories `P ⊆ C` and `Q ⊆ D` with `Q.inverseImage E.eqv.functor = P`. -/
@[expose]
noncomputable def restrictLinearTriangulatedEquivalence
    {R : Type w} [CommSemiring R]
    {C : Type u₁} [Category.{v₁} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Linear R C]
    {D : Type u₂} [Category.{v₂} D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [Linear R D]
    (E : LinearTriangulatedEquivalence R C D)
    (P : ObjectProperty C) [P.IsTriangulated]
    (Q : ObjectProperty D) [Q.IsTriangulated] [Q.IsClosedUnderIsomorphisms]
    (hPQ : Q.inverseImage E.eqv.functor = P) :
    LinearTriangulatedEquivalence R P.FullSubcategory Q.FullSubcategory :=
  let eqv := E.eqv.congrFullSubcategory hPQ
  let isoι : eqv.functor ⋙ Q.ι ≅ P.ι ⋙ E.eqv.functor :=
    ObjectProperty.liftCompιIso Q (P.ι ⋙ E.eqv.functor) _
  let _ : eqv.functor.CommShift ℤ := Functor.CommShift.ofComp isoι ℤ
  let _ : NatTrans.CommShift isoι.hom ℤ := Functor.CommShift.ofComp_compatibility _ _
  { eqv := eqv
    commShift := inferInstance
    isTriangulated := by rw [Functor.isTriangulated_iff_comp_right isoι]; infer_instance
    linear := by
      have : E.eqv.functor.Linear R := E.linear
      have : (eqv.functor ⋙ Q.ι).Linear R := Functor.linear_of_iso R isoι.symm
      exact Functor.linear_of_comp_faithful R _ Q.ι }

/-- The underlying equivalence of `restrictLinearTriangulatedEquivalence` is
`congrFullSubcategory`. -/
@[simp]
theorem restrictLinearTriangulatedEquivalence_eqv
    {R : Type w} [CommSemiring R]
    {C : Type u₁} [Category.{v₁} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Linear R C]
    {D : Type u₂} [Category.{v₂} D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [Linear R D]
    (E : LinearTriangulatedEquivalence R C D)
    (P : ObjectProperty C) [P.IsTriangulated]
    (Q : ObjectProperty D) [Q.IsTriangulated] [Q.IsClosedUnderIsomorphisms]
    (hPQ : Q.inverseImage E.eqv.functor = P) :
    (restrictLinearTriangulatedEquivalence E P Q hPQ).eqv = E.eqv.congrFullSubcategory hPQ :=
  rfl

end Restriction

/-! ### Section 3: Bounded Derived Equivalence (`D^b(Mod-A) ≌ D^b(Mod-B)`) -/

section BoundedRestriction

private lemma isZero_homology_iff_subsingleton_hom
    (C : Type u) [Ring C] [HasDerivedCategory.{w₁} (ModuleCat.{u} C)]
    (X : DerivedCategory (ModuleCat.{u} C)) (n : ℤ) :
    IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} C) n).obj X) ↔
      Subsingleton ((DerivedCategory.singleFunctor (ModuleCat.{u} C) 0).obj (ModuleCat.of C C) ⟶
        X⟦n⟧) := by
  let H0X := (DerivedCategory.homologyFunctor (ModuleCat.{u} C) 0).obj (X⟦n⟧)
  let e1 := homFromProjectiveSingleAddEquiv (ModuleCat.of C C) (X⟦n⟧) 0
  let eR : (ModuleCat.of C C ⟶ H0X) ≃+ H0X :=
    ((moduleCatPreadditiveCoyonedaRingIso C).app H0X).addCommGroupIsoToAddEquiv
  let e2 := (((DerivedCategory.homologyFunctor (ModuleCat.{u} C) 0).shiftIso
    n 0 n (add_zero n)).app X).toLinearEquiv.toAddEquiv
  let e := e1.trans (eR.trans e2)
  constructor
  · intro hz
    have : Subsingleton (((DerivedCategory.homologyFunctor (ModuleCat.{u} C) 0).shift n).obj X) :=
      ModuleCat.subsingleton_of_isZero hz
    exact e.toEquiv.subsingleton
  · intro hsub
    have : Subsingleton ((DerivedCategory.homologyFunctor (ModuleCat.{u} C) n).obj X) :=
      e.symm.toEquiv.subsingleton
    exact ModuleCat.isZero_of_subsingleton _

private lemma shiftHom_equiv_of_equiv
    {R : Type w} [CommRing R] {A B : Type u} [Ring A] [Ring B] [Algebra R A] [Algebra R B]
    [HasDerivedCategory.{w₁} (ModuleCat.{u} A)] [HasDerivedCategory.{w₂} (ModuleCat.{u} B)]
    (E : LinearTriangulatedEquivalence R
      (DerivedCategory (ModuleCat.{u} A)) (DerivedCategory (ModuleCat.{u} B)))
    (P : DerivedCategory (ModuleCat.{u} B)) (X : DerivedCategory (ModuleCat.{u} A)) (n : ℤ) :
    Nonempty ((P ⟶ (E.eqv.functor.obj X)⟦n⟧) ≃ (E.eqv.inverse.obj P ⟶ X⟦n⟧)) := by
  let eShift : (E.eqv.functor.obj X)⟦n⟧ ≅ E.eqv.functor.obj (X⟦n⟧) :=
    ((E.eqv.functor.commShiftIso n).app X).symm
  let e1 : (P ⟶ (E.eqv.functor.obj X)⟦n⟧) ≃ (P ⟶ E.eqv.functor.obj (X⟦n⟧)) :=
    Iso.homCongr (Iso.refl P) eShift
  let e2 : (P ⟶ E.eqv.functor.obj (X⟦n⟧)) ≃ (E.eqv.inverse.obj P ⟶ X⟦n⟧) :=
    (E.eqv.symm.toAdjunction.homEquiv P (X⟦n⟧)).symm
  exact ⟨e1.trans e2⟩

private def boundedShiftHomProp
    (C : Type u) [Ring C] [HasDerivedCategory.{w₁} (ModuleCat.{u} C)]
    (X : DerivedCategory (ModuleCat.{u} C)) :
    ObjectProperty (DerivedCategory (ModuleCat.{u} C)) :=
  fun P ↦ ∃ a b : ℤ, ∀ n : ℤ, (n < a ∨ b < n) → Subsingleton (P ⟶ X⟦n⟧)

private instance instIsClosedUnderIsoBoundedShiftHom
    (C : Type u) [Ring C] [HasDerivedCategory.{w₁} (ModuleCat.{u} C)]
    (X : DerivedCategory (ModuleCat.{u} C)) :
    (boundedShiftHomProp C X).IsClosedUnderIsomorphisms where
  of_iso e := fun ⟨a, b, h⟩ ↦ ⟨a, b, fun n hn ↦ by
    have : Subsingleton (_ ⟶ X⟦n⟧) := h n hn
    exact (Iso.homCongr e (Iso.refl (X⟦n⟧))).symm.subsingleton⟩

private instance instIsStableUnderRetractsBoundedShiftHom
    (C : Type u) [Ring C] [HasDerivedCategory.{w₁} (ModuleCat.{u} C)]
    (X : DerivedCategory (ModuleCat.{u} C)) :
    (boundedShiftHomProp C X).IsStableUnderRetracts where
  of_retract r := fun ⟨a, b, h⟩ ↦ ⟨a, b, fun n hn ↦ by
    have hsub := h n hn
    exact ⟨fun f g ↦ by
      have hfg : r.r ≫ f = r.r ≫ g := hsub.elim _ _
      calc
        f = 𝟙 _ ≫ f := (Category.id_comp f).symm
        _ = (r.i ≫ r.r) ≫ f := by rw [r.retract]
        _ = r.i ≫ (r.r ≫ f) := Category.assoc _ _ _
        _ = r.i ≫ (r.r ≫ g) := by rw [hfg]
        _ = (r.i ≫ r.r) ≫ g := (Category.assoc _ _ _).symm
        _ = 𝟙 _ ≫ g := by rw [r.retract]
        _ = g := Category.id_comp g⟩⟩

private instance instContainsZeroBoundedShiftHom
    (C : Type u) [Ring C] [HasDerivedCategory.{w₁} (ModuleCat.{u} C)]
    (X : DerivedCategory (ModuleCat.{u} C)) :
    (boundedShiftHomProp C X).ContainsZero where
  exists_zero := ⟨0, Limits.isZero_zero _, ⟨0, 0, fun _ _ ↦ inferInstance⟩⟩

private instance instIsStableUnderShiftBoundedShiftHom
    (C : Type u) [Ring C] [HasDerivedCategory.{w₁} (ModuleCat.{u} C)]
    (X : DerivedCategory (ModuleCat.{u} C)) :
    (boundedShiftHomProp C X).IsStableUnderShift ℤ where
  isStableUnderShiftBy s :=
    { le_shift := fun P ⟨a, b, h⟩ ↦ ⟨a + s, b + s, fun n hn ↦ by
        have hsub : Subsingleton (P ⟶ X⟦n - s⟧) := h (n - s) (by omega)
        let e1 : (P⟦s⟧ ⟶ X⟦n⟧) ≃ (P⟦s⟧⟦-s⟧ ⟶ X⟦n⟧⟦-s⟧) :=
          (shiftEquiv' (DerivedCategory (ModuleCat.{u} C)) (-s) s
            (neg_add_cancel s)).fullyFaithfulFunctor.homEquiv
        let e2 : (P⟦s⟧⟦-s⟧ ⟶ X⟦n⟧⟦-s⟧) ≃ (P ⟶ X⟦n - s⟧) :=
          Iso.homCongr ((shiftFunctorCompIsoId (DerivedCategory (ModuleCat.{u} C)) s (-s)
            (add_neg_cancel s)).app P)
            ((shiftFunctorAdd' (DerivedCategory (ModuleCat.{u} C)) n (-s) (n - s)
              (sub_eq_add_neg n s).symm).symm.app X)
        exact (e1.trans e2).subsingleton⟩ }

private instance instIsTriangulatedClosed₂BoundedShiftHom
    (C : Type u) [Ring C] [HasDerivedCategory.{w₁} (ModuleCat.{u} C)]
    (X : DerivedCategory (ModuleCat.{u} C)) :
    (boundedShiftHomProp C X).IsTriangulatedClosed₂ :=
  ObjectProperty.IsTriangulatedClosed₂.mk' fun T hT ⟨a₁, b₁, h₁⟩ ⟨a₃, b₃, h₃⟩ ↦
    ⟨min a₁ a₃, max b₁ b₃, fun n hn ↦ by
      have hs₁ : Subsingleton (T.obj₁ ⟶ X⟦n⟧) := h₁ n (by omega)
      have hs₃ : Subsingleton (T.obj₃ ⟶ X⟦n⟧) := h₃ n (by omega)
      refine ⟨fun f g ↦ ?_⟩
      have hcomp : T.mor₁ ≫ (f - g) = 0 := hs₁.elim _ _
      obtain ⟨q, hq⟩ := T.yoneda_exact₂ hT (f - g) hcomp
      have hq0 : q = 0 := hs₃.elim _ _
      rw [hq0, comp_zero] at hq
      exact sub_eq_zero.mp hq⟩

private instance instIsTriangulatedBoundedShiftHom
    (C : Type u) [Ring C] [HasDerivedCategory.{w₁} (ModuleCat.{u} C)]
    (X : DerivedCategory (ModuleCat.{u} C)) :
    (boundedShiftHomProp C X).IsTriangulated where

private lemma boundedShiftHomProp_of_bounded_of_isPerfect
    (C : Type u) [Ring C] [HasDerivedCategory.{w₁} (ModuleCat.{u} C)]
    {X P : DerivedCategory (ModuleCat.{u} C)}
    (hX : DerivedCategory.TStructure.t.bounded X) (hP : DerivedDeRham.IsPerfect C P) :
    boundedShiftHomProp C X P := by
  rw [isPerfect_eq_triangEnvelope_single_regular C] at hP
  have hle : (ObjectProperty.singleton
      ((DerivedCategory.singleFunctor (ModuleCat.{u} C) 0).obj (ModuleCat.of C C))).triangEnvelope ≤
      boundedShiftHomProp C X := by
    rw [ObjectProperty.triangEnvelope_le_iff]
    intro Z hZ
    obtain rfl := (ObjectProperty.singleton_iff _ Z).mp hZ
    rcases hX with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    refine ⟨a, b, fun n hn ↦ ?_⟩
    rw [← isZero_homology_iff_subsingleton_hom C X n]
    rcases hn with hlt | hgt
    · exact (DerivedCategory.isGE_iff X a).mp ha n hlt
    · exact (DerivedCategory.isLE_iff X b).mp hb n hgt
  exact hle P hP

private lemma isPerfect_single_regular
    (C : Type u) [Ring C] [HasDerivedCategory.{w₁} (ModuleCat.{u} C)] :
    DerivedDeRham.IsPerfect C
      ((DerivedCategory.singleFunctor (ModuleCat.{u} C) 0).obj (ModuleCat.of C C)) := by
  rw [isPerfect_eq_triangEnvelope_single_regular C]
  exact (ObjectProperty.singleton _).le_triangEnvelope _
    ((ObjectProperty.singleton_iff _ _).mpr rfl)

private lemma bounded_iff_boundedShiftHom_single
    (C : Type u) [Ring C] [HasDerivedCategory.{w₁} (ModuleCat.{u} C)]
    (X : DerivedCategory (ModuleCat.{u} C)) :
    DerivedCategory.TStructure.t.bounded X ↔
      boundedShiftHomProp C X
        ((DerivedCategory.singleFunctor (ModuleCat.{u} C) 0).obj (ModuleCat.of C C)) := by
  constructor
  · intro hX
    exact boundedShiftHomProp_of_bounded_of_isPerfect C hX (isPerfect_single_regular C)
  · rintro ⟨a, b, h⟩
    exact ⟨⟨a, (DerivedCategory.isGE_iff X a).mpr fun n hn ↦
        (isZero_homology_iff_subsingleton_hom C X n).mpr (h n (Or.inl hn))⟩,
      ⟨b, (DerivedCategory.isLE_iff X b).mpr fun n hn ↦
        (isZero_homology_iff_subsingleton_hom C X n).mpr (h n (Or.inr hn))⟩⟩

private lemma isPerfect_map_of_tilting
    {R : Type w} [CommRing R] {A B : Type u} [Ring A] [Ring B] [Algebra R A] [Algebra R B]
    [HasDerivedCategory.{w₁} (ModuleCat.{u} A)] [HasDerivedCategory.{w₂} (ModuleCat.{u} B)]
    (T : HomotopyCategory.Bounded (finiteProjectiveModules B).FullSubcategory)
    (hT : IsTilting T) (φ : A ≃ₐ[R] (End T)ᵐᵒᵖ)
    {P : DerivedCategory (ModuleCat.{u} A)} (hP : DerivedDeRham.IsPerfect A P) :
    DerivedDeRham.IsPerfect B ((unboundedEquivOfTilting R T hT φ).eqv.functor.obj P) := by
  let E := unboundedEquivOfTilting R T hT φ
  let Q : ObjectProperty (DerivedCategory (ModuleCat.{u} A)) :=
    ObjectProperty.inverseImage (DerivedDeRham.IsPerfect B) E.eqv.functor
  have : Q.IsStableUnderRetracts :=
    ⟨fun r hY ↦ ObjectProperty.prop_of_retract (DerivedDeRham.IsPerfect B)
      (r.map E.eqv.functor) hY⟩
  rw [isPerfect_eq_triangEnvelope_single_regular A] at hP
  have hle : (ObjectProperty.singleton
      ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A))).triangEnvelope ≤
      Q := by
    rw [ObjectProperty.triangEnvelope_le_iff]
    intro Z hZ
    obtain rfl := (ObjectProperty.singleton_iff _ Z).mp hZ
    exact ObjectProperty.prop_of_iso (DerivedDeRham.IsPerfect B)
      (unboundedEquivOfTiltingRegularIso R T hT φ).symm
      (boundedProjectiveToDerived_obj_mem_isPerfect B T)
  exact hle P hP

private lemma isPerfect_inverse_map_of_tilting
    {R : Type w} [CommRing R] {A B : Type u} [Ring A] [Ring B] [Algebra R A] [Algebra R B]
    [HasDerivedCategory.{w₁} (ModuleCat.{u} A)] [HasDerivedCategory.{w₂} (ModuleCat.{u} B)]
    (T : HomotopyCategory.Bounded (finiteProjectiveModules B).FullSubcategory)
    (hT : IsTilting T) (φ : A ≃ₐ[R] (End T)ᵐᵒᵖ)
    {P : DerivedCategory (ModuleCat.{u} B)} (hP : DerivedDeRham.IsPerfect B P) :
    DerivedDeRham.IsPerfect A ((unboundedEquivOfTilting R T hT φ).eqv.inverse.obj P) := by
  let E := unboundedEquivOfTilting R T hT φ
  let Q : ObjectProperty (DerivedCategory (ModuleCat.{u} B)) :=
    ObjectProperty.inverseImage (DerivedDeRham.IsPerfect A) E.eqv.inverse
  have : Q.IsStableUnderRetracts :=
    ⟨fun r hY ↦ ObjectProperty.prop_of_retract (DerivedDeRham.IsPerfect A)
      (r.map E.eqv.inverse) hY⟩
  have hT_in : Q ((boundedProjectiveToDerived B).obj T) := by
    let eT : E.eqv.inverse.obj ((boundedProjectiveToDerived B).obj T) ≅
        (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A) :=
      E.eqv.inverse.mapIso (unboundedEquivOfTiltingRegularIso R T hT φ).symm ≪≫
        (E.eqv.unitIso.app _).symm
    exact ObjectProperty.prop_of_iso (DerivedDeRham.IsPerfect A) eT.symm
      (isPerfect_single_regular A)
  have hB0_in : Q ((DerivedCategory.singleFunctor (ModuleCat.{u} B) 0).obj (ModuleCat.of B B)) := by
    let QK : ObjectProperty
        (HomotopyCategory.Bounded (finiteProjectiveModules B).FullSubcategory) :=
      Q.inverseImage (boundedProjectiveToDerived B)
    have : QK.IsStableUnderRetracts :=
      ⟨fun r hY ↦ Q.prop_of_retract (r.map (boundedProjectiveToDerived B)) hY⟩
    have hGen := hT.generates
    rw [ObjectProperty.isClassicalTriangulatedGenerator_iff] at hGen
    have hle : (⊤ : ObjectProperty _) ≤ QK := by
      rw [← hGen, ObjectProperty.triangEnvelope_le_iff]
      intro Z hZ
      obtain rfl := (ObjectProperty.singleton_iff _ Z).mp hZ
      exact hT_in
    exact Q.prop_of_iso
      ((boundedProjectiveSingleToDerivedIso B 0).app (finiteProjectiveRegularObj B))
      (hle (boundedProjectiveRegularGenerator B) trivial)
  rw [isPerfect_eq_triangEnvelope_single_regular B] at hP
  have hle : (ObjectProperty.singleton
      ((DerivedCategory.singleFunctor (ModuleCat.{u} B) 0).obj (ModuleCat.of B B))).triangEnvelope ≤
      Q := by
    rw [ObjectProperty.triangEnvelope_le_iff]
    intro Z hZ
    obtain rfl := (ObjectProperty.singleton_iff _ Z).mp hZ
    exact hB0_in
  exact hle P hP

private lemma bounded_map_of_isPerfect_inverse_single
    {R : Type w} [CommRing R] {A B : Type u} [Ring A] [Ring B] [Algebra R A] [Algebra R B]
    [HasDerivedCategory.{w₁} (ModuleCat.{u} A)] [HasDerivedCategory.{w₂} (ModuleCat.{u} B)]
    (E : LinearTriangulatedEquivalence R
      (DerivedCategory (ModuleCat.{u} A)) (DerivedCategory (ModuleCat.{u} B)))
    (hInvB : DerivedDeRham.IsPerfect A
      (E.eqv.inverse.obj ((DerivedCategory.singleFunctor (ModuleCat.{u} B) 0).obj
        (ModuleCat.of B B))))
    {X : DerivedCategory (ModuleCat.{u} A)}
    (hX : DerivedCategory.TStructure.t.bounded X) :
    DerivedCategory.TStructure.t.bounded (E.eqv.functor.obj X) := by
  rw [bounded_iff_boundedShiftHom_single B]
  obtain ⟨a, b, h⟩ := boundedShiftHomProp_of_bounded_of_isPerfect A hX hInvB
  refine ⟨a, b, fun n hn ↦ ?_⟩
  have hsub := h n hn
  obtain ⟨e⟩ := shiftHom_equiv_of_equiv E
    ((DerivedCategory.singleFunctor (ModuleCat.{u} B) 0).obj (ModuleCat.of B B)) X n
  exact e.subsingleton

private lemma bounded_inverseImage_of_tilting
    {R : Type w} [CommRing R] {A B : Type u} [Ring A] [Ring B] [Algebra R A] [Algebra R B]
    [HasDerivedCategory.{w₁} (ModuleCat.{u} A)] [HasDerivedCategory.{w₂} (ModuleCat.{u} B)]
    (T : HomotopyCategory.Bounded (finiteProjectiveModules B).FullSubcategory)
    (hT : IsTilting T) (φ : A ≃ₐ[R] (End T)ᵐᵒᵖ) :
    DerivedCategory.TStructure.t.bounded.inverseImage
        (unboundedEquivOfTilting R T hT φ).eqv.functor =
      DerivedCategory.TStructure.t.bounded := by
  let E := unboundedEquivOfTilting R T hT φ
  have hInvB : DerivedDeRham.IsPerfect A
      (E.eqv.inverse.obj ((DerivedCategory.singleFunctor (ModuleCat.{u} B) 0).obj
        (ModuleCat.of B B))) :=
    isPerfect_inverse_map_of_tilting T hT φ (isPerfect_single_regular B)
  have hFwdA : DerivedDeRham.IsPerfect B
      (E.eqv.functor.obj ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj
        (ModuleCat.of A A))) :=
    isPerfect_map_of_tilting T hT φ (isPerfect_single_regular A)
  ext X
  simp only [ObjectProperty.prop_inverseImage_iff]
  constructor
  · intro hEX
    exact DerivedCategory.TStructure.t.bounded.prop_of_iso (E.eqv.unitIso.app X).symm
      (bounded_map_of_isPerfect_inverse_single E.symm hFwdA hEX)
  · exact bounded_map_of_isPerfect_inverse_single E hInvB

end BoundedRestriction

/-! ### Section 4: Bounded Finitely Generated Derived Equivalence (`D^b_{fg}`) -/

section BoundedFgRestriction

private def upperHomAmplitudeProp
    (C : Type u) [Ring C] [HasDerivedCategory.{w₁} (ModuleCat.{u} C)] :
    ObjectProperty (DerivedCategory (ModuleCat.{u} C)) :=
  fun P ↦ ∃ d₀ : ℤ, ∀ (Q : DerivedCategory (ModuleCat.{u} C)) (m : ℤ),
    (∀ k : ℤ, m ≤ k → IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} C) k).obj Q)) →
    ∀ j : ℤ, m + d₀ ≤ j → Subsingleton (P ⟶ Q⟦j⟧)

private instance instIsClosedUnderIsoUpperHomAmplitude
    (C : Type u) [Ring C] [HasDerivedCategory.{w₁} (ModuleCat.{u} C)] :
    (upperHomAmplitudeProp C).IsClosedUnderIsomorphisms where
  of_iso e := fun ⟨d₀, h⟩ ↦ ⟨d₀, fun Q m hQ j hj ↦ by
    have : Subsingleton (_ ⟶ Q⟦j⟧) := h Q m hQ j hj
    exact (Iso.homCongr e (Iso.refl (Q⟦j⟧))).symm.subsingleton⟩

private instance instIsStableUnderRetractsUpperHomAmplitude
    (C : Type u) [Ring C] [HasDerivedCategory.{w₁} (ModuleCat.{u} C)] :
    (upperHomAmplitudeProp C).IsStableUnderRetracts where
  of_retract r := fun ⟨d₀, h⟩ ↦ ⟨d₀, fun Q m hQ j hj ↦ by
    have hsub := h Q m hQ j hj
    exact ⟨fun f g ↦ by
      have hfg : r.r ≫ f = r.r ≫ g := hsub.elim _ _
      calc
        f = 𝟙 _ ≫ f := (Category.id_comp f).symm
        _ = (r.i ≫ r.r) ≫ f := by rw [r.retract]
        _ = r.i ≫ (r.r ≫ f) := Category.assoc _ _ _
        _ = r.i ≫ (r.r ≫ g) := by rw [hfg]
        _ = (r.i ≫ r.r) ≫ g := (Category.assoc _ _ _).symm
        _ = 𝟙 _ ≫ g := by rw [r.retract]
        _ = g := Category.id_comp g⟩⟩

private instance instContainsZeroUpperHomAmplitude
    (C : Type u) [Ring C] [HasDerivedCategory.{w₁} (ModuleCat.{u} C)] :
    (upperHomAmplitudeProp C).ContainsZero where
  exists_zero := ⟨0, Limits.isZero_zero _, ⟨0, fun _ _ _ _ _ ↦ inferInstance⟩⟩

private instance instIsStableUnderShiftUpperHomAmplitude
    (C : Type u) [Ring C] [HasDerivedCategory.{w₁} (ModuleCat.{u} C)] :
    (upperHomAmplitudeProp C).IsStableUnderShift ℤ where
  isStableUnderShiftBy s :=
    { le_shift := fun P ⟨d₀, h⟩ ↦ ⟨d₀ + s, fun Q m hQ j hj ↦ by
        have hsub : Subsingleton (P ⟶ Q⟦j - s⟧) := h Q m hQ (j - s) (by omega)
        let e1 : (P⟦s⟧ ⟶ Q⟦j⟧) ≃ (P⟦s⟧⟦-s⟧ ⟶ Q⟦j⟧⟦-s⟧) :=
          (shiftEquiv' (DerivedCategory (ModuleCat.{u} C)) (-s) s
            (neg_add_cancel s)).fullyFaithfulFunctor.homEquiv
        let e2 : (P⟦s⟧⟦-s⟧ ⟶ Q⟦j⟧⟦-s⟧) ≃ (P ⟶ Q⟦j - s⟧) :=
          Iso.homCongr ((shiftFunctorCompIsoId (DerivedCategory (ModuleCat.{u} C)) s (-s)
            (add_neg_cancel s)).app P)
            ((shiftFunctorAdd' (DerivedCategory (ModuleCat.{u} C)) j (-s) (j - s)
              (sub_eq_add_neg j s).symm).symm.app Q)
        exact (e1.trans e2).subsingleton⟩ }

private instance instIsTriangulatedClosed₂UpperHomAmplitude
    (C : Type u) [Ring C] [HasDerivedCategory.{w₁} (ModuleCat.{u} C)] :
    (upperHomAmplitudeProp C).IsTriangulatedClosed₂ :=
  ObjectProperty.IsTriangulatedClosed₂.mk' fun T hT ⟨d₁, h₁⟩ ⟨d₃, h₃⟩ ↦
    ⟨max d₁ d₃, fun Q m hQ j hj ↦ by
      have hs₁ : Subsingleton (T.obj₁ ⟶ Q⟦j⟧) := h₁ Q m hQ j (by omega)
      have hs₃ : Subsingleton (T.obj₃ ⟶ Q⟦j⟧) := h₃ Q m hQ j (by omega)
      refine ⟨fun f g ↦ ?_⟩
      have hcomp : T.mor₁ ≫ (f - g) = 0 := hs₁.elim _ _
      obtain ⟨q, hq⟩ := T.yoneda_exact₂ hT (f - g) hcomp
      have hq0 : q = 0 := hs₃.elim _ _
      rw [hq0, comp_zero] at hq
      exact sub_eq_zero.mp hq⟩

private instance instIsTriangulatedUpperHomAmplitude
    (C : Type u) [Ring C] [HasDerivedCategory.{w₁} (ModuleCat.{u} C)] :
    (upperHomAmplitudeProp C).IsTriangulated where

private lemma upperHomAmplitude_of_isPerfect
    (C : Type u) [Ring C] [HasDerivedCategory.{w₁} (ModuleCat.{u} C)]
    {P : DerivedCategory (ModuleCat.{u} C)} (hP : DerivedDeRham.IsPerfect C P) :
    upperHomAmplitudeProp C P := by
  rw [isPerfect_eq_triangEnvelope_single_regular C] at hP
  have hle : (ObjectProperty.singleton
      ((DerivedCategory.singleFunctor (ModuleCat.{u} C) 0).obj (ModuleCat.of C C))).triangEnvelope ≤
      upperHomAmplitudeProp C := by
    rw [ObjectProperty.triangEnvelope_le_iff]
    intro Z hZ
    obtain rfl := (ObjectProperty.singleton_iff _ Z).mp hZ
    refine ⟨0, fun Q m hQ j hj ↦ ?_⟩
    rw [← isZero_homology_iff_subsingleton_hom C Q j]
    exact hQ j (by omega)
  exact hle P hP

private lemma isBoundedFgDerived_of_isPerfect
    (C : Type u) [Ring C] [IsNoetherianRing C] [HasDerivedCategory.{w₁} (ModuleCat.{u} C)]
    {P : DerivedCategory (ModuleCat.{u} C)} (hP : DerivedDeRham.IsPerfect C P) :
    isBoundedFgDerived C P := by
  rw [isPerfect_eq_triangEnvelope_single_regular C] at hP
  have hle : (ObjectProperty.singleton
      ((DerivedCategory.singleFunctor (ModuleCat.{u} C) 0).obj (ModuleCat.of C C))).triangEnvelope ≤
      isBoundedFgDerived C := by
    rw [ObjectProperty.triangEnvelope_le_iff]
    intro Z hZ
    obtain rfl := (ObjectProperty.singleton_iff _ Z).mp hZ
    exact isBoundedFgDerived_single_zero C (ModuleCat.of C C)
  exact hle P hP

private lemma isZero_homology_single_regular_shift
    (C : Type u) [Ring C] [HasDerivedCategory.{w₁} (ModuleCat.{u} C)]
    (r k : ℤ) (h : k ≠ r) :
    IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} C) k).obj
      (((DerivedCategory.singleFunctor (ModuleCat.{u} C) 0).obj (ModuleCat.of C C))⟦-r⟧)) := by
  let C0 := (DerivedCategory.singleFunctor (ModuleCat.{u} C) 0).obj (ModuleCat.of C C)
  let e : (DerivedCategory.homologyFunctor (ModuleCat.{u} C) k).obj (C0⟦-r⟧) ≅
      (DerivedCategory.homologyFunctor (ModuleCat.{u} C) (k - r)).obj C0 :=
    ((DerivedCategory.homologyFunctor (ModuleCat.{u} C) 0).shiftIso (-r) k (k - r)
      (by omega)).app C0
  have h0 : IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} C) (k - r)).obj C0) :=
    (HomologicalComplex.exactAt_single_obj (ComplexShape.up ℤ) 0 (ModuleCat.of C C)
      (k - r) (by omega)).isZero_homology.of_iso
      (((DerivedCategory.homologyFunctor (ModuleCat.{u} C) (k - r)).mapIso
        ((DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{u} C) 0).app (ModuleCat.of C C))) ≪≫
        ((DerivedCategory.homologyFunctorFactors (ModuleCat.{u} C) (k - r)).app _))
  exact h0.of_iso e

private lemma exists_shift_hom_hitting_homology
    (C : Type u) [Ring C] [HasDerivedCategory.{w₁} (ModuleCat.{u} C)]
    (X : DerivedCategory (ModuleCat.{u} C)) (r : ℤ)
    (y : (DerivedCategory.homologyFunctor (ModuleCat.{u} C) r).obj X) :
    ∃ (f : ((DerivedCategory.singleFunctor (ModuleCat.{u} C) 0).obj (ModuleCat.of C C))⟦-r⟧ ⟶ X)
      (c : (DerivedCategory.homologyFunctor (ModuleCat.{u} C) r).obj
        (((DerivedCategory.singleFunctor (ModuleCat.{u} C) 0).obj (ModuleCat.of C C))⟦-r⟧)),
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} C) r).map f).hom c = y := by
  let C0 := (DerivedCategory.singleFunctor (ModuleCat.{u} C) 0).obj (ModuleCat.of C C)
  let H0 := DerivedCategory.homologyFunctor (ModuleCat.{u} C) 0
  let Hr := DerivedCategory.homologyFunctor (ModuleCat.{u} C) r
  let shIso := H0.shiftIso r 0 r (add_zero r)
  let y₀ : H0.obj (X⟦r⟧) := (shIso.inv.app X).hom y
  let g : C0 ⟶ X⟦r⟧ :=
    (homFromProjectiveSingleAddEquiv (ModuleCat.of C C) (X⟦r⟧) 0).symm
      (ModuleCat.ofHom (LinearMap.toSpanSingleton C (H0.obj (X⟦r⟧)) y₀))
  have hg : ((DerivedCategory.singleFunctorCompHomologyFunctorIso (ModuleCat.{u} C) 0).inv.app
      (ModuleCat.of C C) ≫ H0.map g).hom (1 : C) = y₀ := by
    have h := congrArg (fun φ ↦ φ.hom (1 : C))
      ((homFromProjectiveSingleAddEquiv_apply (ModuleCat.of C C) (X⟦r⟧) 0 g).symm.trans
        ((homFromProjectiveSingleAddEquiv (ModuleCat.of C C) (X⟦r⟧) 0).apply_symm_apply _))
    simpa only [ModuleCat.hom_ofHom, LinearMap.toSpanSingleton_apply, one_smul] using h
  let eC : C0⟦-r⟧⟦r⟧ ≅ C0 :=
    (shiftFunctorCompIsoId (DerivedCategory (ModuleCat.{u} C)) (-r) r (neg_add_cancel r)).app C0
  let eX : X⟦r⟧⟦-r⟧ ≅ X :=
    (shiftFunctorCompIsoId (DerivedCategory (ModuleCat.{u} C)) r (-r) (add_neg_cancel r)).app X
  let f : C0⟦-r⟧ ⟶ X := g⟦-r⟧' ≫ eX.hom
  have hf_shift : f⟦r⟧' = eC.hom ≫ g := by
    have hEq : f⟦r⟧' = (g⟦-r⟧')⟦r⟧' ≫ eX.hom⟦r⟧' := Functor.map_comp _ _ _
    have hC0 : (shiftFunctor (DerivedCategory (ModuleCat.{u} C)) r).map (g⟦-r⟧') ≫
        (shiftFunctor (DerivedCategory (ModuleCat.{u} C)) r).map eX.hom = eC.hom ≫ g := by
      have hcomm :
          (shiftFunctor (DerivedCategory (ModuleCat.{u} C)) r).map eX.hom =
            ((shiftFunctorCompIsoId (DerivedCategory (ModuleCat.{u} C)) (-r) r
              (neg_add_cancel r)).hom.app (X⟦r⟧)) :=
        shift_shiftFunctorCompIsoId_hom_app r (-r) (add_neg_cancel r) X
      rw [hcomm]
      exact (shiftFunctorCompIsoId (DerivedCategory (ModuleCat.{u} C)) (-r) r
        (neg_add_cancel r)).hom.naturality g
    exact hEq.trans hC0
  let one₀ : H0.obj C0 :=
    ((DerivedCategory.singleFunctorCompHomologyFunctorIso (ModuleCat.{u} C) 0).inv.app
      (ModuleCat.of C C)).hom (1 : C)
  let c : Hr.obj (C0⟦-r⟧) := (shIso.hom.app (C0⟦-r⟧)).hom ((H0.map eC.inv).hom one₀)
  refine ⟨f, c, ?_⟩
  have hnat : ((H0.shift r).map f).hom
        ((shIso.hom.app (C0⟦-r⟧)).hom ((H0.map eC.inv).hom one₀)) =
      (shIso.hom.app X).hom ((H0.map (f⟦r⟧')).hom ((H0.map eC.inv).hom one₀)) :=
    LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp (shIso.hom.naturality f).symm)
      ((H0.map eC.inv).hom one₀)
  change ((H0.shift r).map f).hom ((shIso.hom.app (C0⟦-r⟧)).hom ((H0.map eC.inv).hom one₀)) = y
  rw [hnat, hf_shift, Functor.map_comp]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  have hinv : (H0.map eC.hom).hom ((H0.map eC.inv).hom one₀) = one₀ := by
    have h := congrArg (fun φ ↦ φ.hom one₀) (by
      rw [← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id] :
        H0.map eC.inv ≫ H0.map eC.hom = 𝟙 (H0.obj C0))
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id,
      LinearMap.id_apply] using h
  rw [hinv]
  have hval : (H0.map g).hom one₀ = y₀ := by
    simpa only [one₀, ModuleCat.hom_comp, LinearMap.comp_apply] using hg
  rw [hval]
  exact LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp (Iso.inv_hom_id_app shIso X)) y

private lemma exists_perfect_approx_of_isBoundedFgDerived
    (C : Type u) [Ring C] [IsNoetherianRing C] [HasDerivedCategory.{w₁} (ModuleCat.{u} C)]
    (X : DerivedCategory (ModuleCat.{u} C)) (hX : isBoundedFgDerived C X) (m : ℤ) :
    ∃ (P Q : DerivedCategory (ModuleCat.{u} C)),
      DerivedDeRham.IsPerfect C P ∧
      (∀ k : ℤ, m ≤ k → IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} C) k).obj Q)) ∧
      ∃ (u : P ⟶ X) (v : X ⟶ Q) (w : Q ⟶ P⟦(1 : ℤ)⟧),
        Triangle.mk u v w ∈ distTriang (DerivedCategory (ModuleCat.{u} C)) := by
  have hInd : ∀ (N : ℕ) (X : DerivedCategory (ModuleCat.{u} C)),
      isBoundedFgDerived C X →
      (∀ k : ℤ, m + (N : ℤ) ≤ k →
        IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} C) k).obj X)) →
      ∃ (P Q : DerivedCategory (ModuleCat.{u} C)),
        DerivedDeRham.IsPerfect C P ∧
        (∀ k : ℤ, m ≤ k →
          IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} C) k).obj Q)) ∧
        ∃ (u : P ⟶ X) (v : X ⟶ Q) (w : Q ⟶ P⟦(1 : ℤ)⟧),
          Triangle.mk u v w ∈ distTriang (DerivedCategory (ModuleCat.{u} C)) := by
    intro N
    induction N with
    | zero =>
      intro X _ hvan
      obtain ⟨Q, v, w, hT⟩ := distinguished_cocone_triangle (0 : (0 : _) ⟶ X)
      refine ⟨0, Q, ObjectProperty.prop_zero _, fun k hk ↦ ?_, 0, v, w, hT⟩
      have hex := (DerivedCategory.homologyFunctor (ModuleCat.{u} C) k).map_distinguished_exact
        _ (rot_of_distTriang _ hT)
      have hXk : IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} C) k).obj X) :=
        hvan k (by omega)
      have h0k : IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} C) k).obj
          ((0 : DerivedCategory (ModuleCat.{u} C))⟦(1 : ℤ)⟧)) :=
        (DerivedCategory.homologyFunctor (ModuleCat.{u} C) k).map_isZero
          ((shiftFunctor _ (1 : ℤ)).map_isZero (Limits.isZero_zero _))
      have : Subsingleton ((DerivedCategory.homologyFunctor (ModuleCat.{u} C) k).obj Q) :=
        ⟨fun x y ↦ by
          have hsub0 : Subsingleton ((DerivedCategory.homologyFunctor (ModuleCat.{u} C) k).obj
              ((0 : DerivedCategory (ModuleCat.{u} C))⟦(1 : ℤ)⟧)) :=
            ModuleCat.subsingleton_of_isZero h0k
          have hsubX : Subsingleton ((DerivedCategory.homologyFunctor (ModuleCat.{u} C) k).obj X) :=
            ModuleCat.subsingleton_of_isZero hXk
          have hxy :
              ((DerivedCategory.homologyFunctor (ModuleCat.{u} C) k).map w).hom (x - y) = 0 :=
            hsub0.elim _ _
          obtain ⟨z, hz⟩ := (ShortComplex.moduleCat_exact_iff _).mp hex (x - y) hxy
          have hz0 : z = 0 := hsubX.elim _ _
          rw [hz0, map_zero] at hz
          exact sub_eq_zero.mp hz.symm⟩
      exact ModuleCat.isZero_of_subsingleton _
    | succ N ih =>
      intro X hX hvan
      let r : ℤ := m + (N : ℤ)
      let C0 := (DerivedCategory.singleFunctor (ModuleCat.{u} C) 0).obj (ModuleCat.of C C)
      have : Module.Finite C ((DerivedCategory.homologyFunctor (ModuleCat.{u} C) r).obj X) :=
        hX.2 r
      obtain ⟨d, gen, hgen⟩ := Module.Finite.exists_fin
        (R := C) (M := (DerivedCategory.homologyFunctor (ModuleCat.{u} C) r).obj X)
      choose f c hfc using fun i : Fin d ↦ exists_shift_hom_hitting_homology C X r (gen i)
      let F : DerivedCategory (ModuleCat.{u} C) := ⨁ fun _ : Fin d ↦ C0⟦-r⟧
      let α : F ⟶ X := biproduct.desc f
      have hFPerf : DerivedDeRham.IsPerfect C F := by
        have hC0Shift : DerivedDeRham.IsPerfect C (C0⟦-r⟧) :=
          ObjectProperty.le_shift (DerivedDeRham.IsPerfect C) (-r) C0 (isPerfect_single_regular C)
        exact ObjectProperty.prop_of_isLimit (DerivedDeRham.IsPerfect C)
          (biproduct.isLimit (fun _ : Fin d ↦ C0⟦-r⟧)) fun _ ↦ hC0Shift
      have hFvan : ∀ k : ℤ, k ≠ r →
          IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} C) k).obj F) := by
        intro k hk
        let Hk := DerivedCategory.homologyFunctor (ModuleCat.{u} C) k
        refine (IsZero.iff_id_eq_zero _).mpr ?_
        rw [← Hk.map_id, ← biproduct.total, Hk.map_sum]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [Hk.map_comp]
        have hz : IsZero (Hk.obj (C0⟦-r⟧)) := isZero_homology_single_regular_shift C r k hk
        rw [hz.eq_of_tgt (Hk.map (biproduct.π (fun _ : Fin d ↦ C0⟦-r⟧) i)) 0, zero_comp]
      have hα_surj : Function.Surjective
          ((DerivedCategory.homologyFunctor (ModuleCat.{u} C) r).map α).hom := by
        let Hr := DerivedCategory.homologyFunctor (ModuleCat.{u} C) r
        have hle : (⊤ : Submodule C (Hr.obj X)) ≤ LinearMap.range (Hr.map α).hom := by
          rw [← hgen, Submodule.span_le]
          rintro _ ⟨i, rfl⟩
          refine ⟨(Hr.map (biproduct.ι (fun _ : Fin d ↦ C0⟦-r⟧) i)).hom (c i), ?_⟩
          have hcomp : Hr.map (biproduct.ι (fun _ : Fin d ↦ C0⟦-r⟧) i) ≫ Hr.map α =
              Hr.map (f i) := by
            rw [← Hr.map_comp, biproduct.ι_desc]
          have hval := congrArg (fun φ ↦ φ.hom (c i)) hcomp
          simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hval
          exact hval.trans (hfc i)
        intro y
        exact hle Submodule.mem_top
      obtain ⟨Y, u₁₂, w₁₂, h₁₂⟩ := distinguished_cocone_triangle α
      have hYfg : isBoundedFgDerived C Y :=
        (isBoundedFgDerived C).ext_of_isTriangulatedClosed₃ (Triangle.mk α u₁₂ w₁₂) h₁₂
          (isBoundedFgDerived_of_isPerfect C hFPerf) hX
      have hYvan : ∀ k : ℤ, m + (N : ℤ) ≤ k →
          IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} C) k).obj Y) := by
        intro k hk
        let Hk := DerivedCategory.homologyFunctor (ModuleCat.{u} C) k
        have hF1 : IsZero (Hk.obj (F⟦(1 : ℤ)⟧)) := by
          let eF1 : Hk.obj (F⟦(1 : ℤ)⟧) ≅
              (DerivedCategory.homologyFunctor (ModuleCat.{u} C) (k + 1)).obj F :=
            ((DerivedCategory.homologyFunctor (ModuleCat.{u} C) 0).shiftIso 1 k (k + 1)
              (add_comm 1 k)).app F
          exact (hFvan (k + 1) (by omega)).of_iso eF1
        have hex := Hk.map_distinguished_exact _ (rot_of_distTriang _ h₁₂)
        have hsub : Subsingleton (Hk.obj Y) := ⟨fun y₁ y₂ ↦ by
          have hsubF1 : Subsingleton (Hk.obj (F⟦(1 : ℤ)⟧)) :=
            ModuleCat.subsingleton_of_isZero hF1
          have hw : (Hk.map w₁₂).hom (y₁ - y₂) = 0 := hsubF1.elim _ _
          obtain ⟨x, hx⟩ := (ShortComplex.moduleCat_exact_iff _).mp hex (y₁ - y₂) hw
          by_cases hkr : k = r
          · subst hkr
            obtain ⟨z, rfl⟩ := hα_surj x
            have h0 : (Hk.map α ≫ Hk.map u₁₂) = 0 := by
              have hαu : α ≫ u₁₂ = 0 := comp_distTriang_mor_zero₁₂ _ h₁₂
              rw [← Hk.map_comp, hαu, Hk.map_zero]
            have hval := congrArg (fun φ ↦ φ.hom z) h0
            simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
              LinearMap.zero_apply] at hval
            change (Hk.map u₁₂).hom ((Hk.map α).hom z) = y₁ - y₂ at hx
            rw [hval] at hx
            exact sub_eq_zero.mp hx.symm
          · have hXk : IsZero (Hk.obj X) := hvan k (by omega)
            have hsubX : Subsingleton (Hk.obj X) := ModuleCat.subsingleton_of_isZero hXk
            have hx0 : x = 0 := hsubX.elim _ _
            rw [hx0, map_zero] at hx
            exact sub_eq_zero.mp hx.symm⟩
        exact ModuleCat.isZero_of_subsingleton _
      obtain ⟨P₁, Q, hP₁Perf, hQvan, v₂₃, u₂₃, w₂₃, h₂₃⟩ := ih Y hYfg hYvan
      obtain ⟨P, v₁₃, w₁₃, h₁₃⟩ := distinguished_cocone_triangle₁ (u₁₂ ≫ u₂₃)
      let oct := Triangulated.someOctahedron' (rfl : u₁₂ ≫ u₂₃ = u₁₂ ≫ u₂₃) h₁₂ h₂₃ h₁₃
      have hPPerf : DerivedDeRham.IsPerfect C P :=
        ObjectProperty.ext_of_isTriangulatedClosed₂ (DerivedDeRham.IsPerfect C) _
          oct.mem hFPerf hP₁Perf
      exact ⟨P, Q, hPPerf, hQvan, v₁₃, u₁₂ ≫ u₂₃, w₁₃, h₁₃⟩
  rcases hX.1.2 with ⟨b, hb⟩
  let N : ℕ := (max (b + 1 - m) 0).toNat
  refine hInd N X hX fun k hk ↦ (DerivedCategory.isLE_iff X b).mp hb k ?_
  omega

private lemma isFgCohomology_map_of_tilting_general
    {R : Type w} [CommRing R] {A B : Type u} [Ring A] [Ring B] [Algebra R A] [Algebra R B]
    [IsNoetherianRing A] [IsNoetherianRing B]
    [HasDerivedCategory.{w₁} (ModuleCat.{u} A)] [HasDerivedCategory.{w₂} (ModuleCat.{u} B)]
    (E : LinearTriangulatedEquivalence R
      (DerivedCategory (ModuleCat.{u} A)) (DerivedCategory (ModuleCat.{u} B)))
    (hPerfMap : ∀ P, DerivedDeRham.IsPerfect A P →
      DerivedDeRham.IsPerfect B (E.eqv.functor.obj P))
    (hInvB : DerivedDeRham.IsPerfect A
      (E.eqv.inverse.obj ((DerivedCategory.singleFunctor (ModuleCat.{u} B) 0).obj
        (ModuleCat.of B B))))
    {X : DerivedCategory (ModuleCat.{u} A)} (hX : isBoundedFgDerived A X) :
    isFgCohomology B (E.eqv.functor.obj X) := fun j ↦ by
  obtain ⟨d₀, hd₀⟩ := upperHomAmplitude_of_isPerfect A hInvB
  obtain ⟨P, Q, hPPerf, hQvan, u, v, w, hT⟩ :=
    exists_perfect_approx_of_isBoundedFgDerived A X hX (j - d₀)
  have hEQ : IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} B) j).obj
      (E.eqv.functor.obj Q)) := by
    rw [isZero_homology_iff_subsingleton_hom B (E.eqv.functor.obj Q) j]
    obtain ⟨e⟩ := shiftHom_equiv_of_equiv E
      ((DerivedCategory.singleFunctor (ModuleCat.{u} B) 0).obj (ModuleCat.of B B)) Q j
    have : Subsingleton _ := hd₀ Q (j - d₀) hQvan j (by omega)
    exact e.subsingleton
  have hex := (DerivedCategory.homologyFunctor (ModuleCat.{u} B) j).map_distinguished_exact
    _ (E.eqv.functor.map_distinguished _ hT)
  have hsurj : Function.Surjective
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} B) j).map (E.eqv.functor.map u)).hom := by
    intro y
    have hsub : Subsingleton ((DerivedCategory.homologyFunctor (ModuleCat.{u} B) j).obj
        (E.eqv.functor.obj Q)) := ModuleCat.subsingleton_of_isZero hEQ
    have hv : ((DerivedCategory.homologyFunctor (ModuleCat.{u} B) j).map
        (E.eqv.functor.map v)).hom y = 0 := hsub.elim _ _
    exact (ShortComplex.moduleCat_exact_iff _).mp hex y hv
  have : Module.Finite B ((DerivedCategory.homologyFunctor (ModuleCat.{u} B) j).obj
      (E.eqv.functor.obj P)) :=
    (isBoundedFgDerived_of_isPerfect B (hPerfMap P hPPerf)).2 j
  exact Module.Finite.of_surjective _ hsurj

private lemma isBoundedFgDerived_inverseImage_of_tilting
    {R : Type w} [CommRing R] {A B : Type u} [Ring A] [Ring B] [Algebra R A] [Algebra R B]
    [IsNoetherianRing A] [IsNoetherianRing B]
    [HasDerivedCategory.{w₁} (ModuleCat.{u} A)] [HasDerivedCategory.{w₂} (ModuleCat.{u} B)]
    (T : HomotopyCategory.Bounded (finiteProjectiveModules B).FullSubcategory)
    (hT : IsTilting T) (φ : A ≃ₐ[R] (End T)ᵐᵒᵖ) :
    (isBoundedFgDerived B).inverseImage (unboundedEquivOfTilting R T hT φ).eqv.functor =
      isBoundedFgDerived A := by
  let E := unboundedEquivOfTilting R T hT φ
  have hBnd := bounded_inverseImage_of_tilting T hT φ
  ext X
  simp only [ObjectProperty.prop_inverseImage_iff, isBoundedFgDerived_iff]
  have hBndX : DerivedCategory.TStructure.t.bounded (E.eqv.functor.obj X) ↔
      DerivedCategory.TStructure.t.bounded X :=
    iff_of_eq (by
      have := congrArg (fun P : ObjectProperty (DerivedCategory (ModuleCat.{u} A)) ↦ P X) hBnd
      simpa only [ObjectProperty.prop_inverseImage_iff] using this)
  constructor
  · intro ⟨hEXbnd, hEXfg⟩
    refine ⟨hBndX.mp hEXbnd, ?_⟩
    have hInvFg : isFgCohomology A (E.eqv.inverse.obj (E.eqv.functor.obj X)) :=
      isFgCohomology_map_of_tilting_general E.symm
        (fun P hP ↦ isPerfect_inverse_map_of_tilting T hT φ hP)
        (isPerfect_map_of_tilting T hT φ (isPerfect_single_regular A))
        ⟨hEXbnd, hEXfg⟩
    exact (isFgCohomology A).prop_of_iso (E.eqv.unitIso.app X).symm hInvFg
  · intro ⟨hXbnd, hXfg⟩
    exact ⟨hBndX.mpr hXbnd,
      isFgCohomology_map_of_tilting_general E
        (fun P hP ↦ isPerfect_map_of_tilting T hT φ hP)
        (isPerfect_inverse_map_of_tilting T hT φ (isPerfect_single_regular B))
        ⟨hXbnd, hXfg⟩⟩

end BoundedFgRestriction

/-! ### Section 5: Proof of the Canonical Rickard–Keller Theorem -/

/-- Complete proof under standard Lean axioms of
`TauCeti.rickardKeller_derivedCategoryEquivalences_of_tilting`:
a tilting complex `T ∈ K^b(proj-B)` with `φ : A ≃ₐ[R] (End T)ᵐᵒᵖ` induces `R`-linear
triangulated equivalences on `D(Mod-A) ≌ D(Mod-B)`, on `D^b(Mod-A) ≌ D^b(Mod-B)`, and (when
`A` and `B` are left Noetherian) on `D^b_{fg}(Mod-A) ≌ D^b_{fg}(Mod-B)`. -/
theorem rickardKeller_derivedCategoryEquivalences_of_tilting_proof
    (R : Type w) [CommRing R] {A B : Type u} [Ring A] [Ring B]
    [Algebra R A] [Algebra R B]
    [HasDerivedCategory.{w₁} (ModuleCat.{u} A)]
    [HasDerivedCategory.{w₂} (ModuleCat.{u} B)]
    (T : HomotopyCategory.Bounded (finiteProjectiveModules B).FullSubcategory)
    (hT : IsTilting T) (φ : A ≃ₐ[R] (End T)ᵐᵒᵖ) :
    IsUnboundedDerivedEquivalent R A B ∧
      IsBoundedDerivedEquivalent R A B ∧
      (∀ [IsNoetherianRing A] [IsNoetherianRing B], IsBoundedFgDerivedEquivalent R A B) := by
  let E := unboundedEquivOfTilting R T hT φ
  refine ⟨⟨E⟩, ?_, ?_⟩
  · exact ⟨restrictLinearTriangulatedEquivalence E
      DerivedCategory.TStructure.t.bounded DerivedCategory.TStructure.t.bounded
      (bounded_inverseImage_of_tilting T hT φ)⟩
  · intro _ _
    exact ⟨restrictLinearTriangulatedEquivalence E
      (isBoundedFgDerived A) (isBoundedFgDerived B)
      (isBoundedFgDerived_inverseImage_of_tilting T hT φ)⟩

end TauCeti.RickardTilting
